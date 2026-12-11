import Model.SufCma

namespace Shrincs.Security.Machine

/-- Four byte registers. Initially key holds the public key, coins holds the
    fixed-width private tape, and the other registers are empty. -/
inductive Reg where | key | coins | a | b deriving DecidableEq, Repr
abbrev Registers := Reg → Bytes
private def put (regs : Registers) (dst : Reg) (v : Bytes) : Registers :=
  fun r => if r = dst then v else regs r

/-- Closed code. The only SHA instruction emits a metered game request.
    Instructions may branch backward; every executed instruction spends fuel. -/
inductive Op where
  | literal (dst : Reg) (bytes : Bytes)
  | append (dst x y : Reg)
  | slice (dst src : Reg) (start length : Nat)
  | branchEq (x y : Reg) (ifEqual otherwise : Nat)
  | hash (dst input : Reg)
  | sign (dst ctx msg : Reg) (reserve : Bool) (randomness : Option Reg)
  | finish (ctx msg sig : Reg)

/-- Size in bytes of an explicit encoding with one byte per opcode, register,
    flag or option tag. Integer fields use a length-prefixed unary encoding. -/
def Op.size : Op → Nat
  | .literal _ bs => 3+2*bs.length
  | .append .. => 4
  | .slice _ _ i n => 5+i+n
  | .branchEq _ _ i j => 5+i+j
  | .hash .. => 3
  | .sign _ _ _ _ r => 6+r.isSome.toNat
  | .finish .. => 4

def codeSize (code : List Op) := (code.map Op.size).sum

structure Limits where
  adviceBytes : Nat
  instructions : Nat
  registerBytes : Nat

def stopped : Program := .finish ⟨[],[],[]⟩

/-- Budgets bound advice size, local instruction count and the width of every
    register. Empty bytes encode a signing error (successful wire signatures
    have nonzero size). An invalid randomness register aborts the program. -/
def execute (code : List Op) (width : Nat) : Nat → Nat → Registers → Program
  | 0,_,_ => stopped
  | fuel+1,pc,regs =>
    let forward := fun dst (v : Bytes) =>
      if v.length ≤ width then execute code width fuel (pc+1) (put regs dst v) else stopped
    match code[pc]? with
    | none => stopped
    | some (.literal dst v) => forward dst v
    | some (.append dst x y) => forward dst (regs x ++ regs y)
    | some (.slice dst src i n) => forward dst (((regs src).drop i).take n)
    | some (.branchEq x y yes no) => execute code width fuel (if regs x = regs y then yes else no) regs
    | some (.hash dst src) => .hash (regs src) fun d => forward dst d.val
    | some (.sign dst ctx msg reserve rand) =>
      let issue := fun r => Program.sign ⟨regs ctx,regs msg,reserve,r⟩ fun result =>
        forward dst (match result with | .ok sig => sig | .error _ => [])
      match rand with
      | none => issue none
      | some source => match sized 16 (regs source) with
        | .ok r => issue (some r)
        | .error _ => stopped
    | some (.finish ctx msg sig) => .finish ⟨regs ctx,regs msg,regs sig⟩

def adversary (code : List Op) (budget : Limits) : Adversary n := fun coin pk =>
  let coinBytes := (n.log2+8)/8
  if codeSize code > budget.adviceBytes || pk.length > budget.registerBytes || coinBytes > budget.registerBytes
  then stopped
  else execute code budget.registerBytes budget.instructions 0 fun r =>
    match r with | .key => pk | .coins => beBytes coinBytes coin.val | .a | .b => []

/-- Uniformly over every possible oracle response, at most this many further
    oracle interactions are possible. The outer SUF-CMA game separately charges
    each actual signing attempt and direct hash's cold compression count. -/
def Bounded : Nat → Program → Prop
  | _,.finish _ => True
  | 0,_ => False
  | n+1,.hash _ f => ∀ d, Bounded n (f d)
  | n+1,.sign _ f => ∀ result, Bounded n (f result)

private theorem stopped_bounded (n : Nat) : Bounded n stopped := by cases n <;> trivial

private theorem weaken {fuel p} (h : Bounded fuel p) : Bounded (fuel+1) p := by
  induction fuel generalizing p with
  | zero => cases p <;> simp_all [Bounded]
  | succ n ih => cases p <;> simp_all [Bounded]

theorem execute_bounded (code width fuel pc regs) :
    Bounded fuel (execute code width fuel pc regs) := by
  induction fuel generalizing pc regs with
  | zero => trivial
  | succ n ih =>
    simp only [execute]
    split <;> try trivial
    case h_2 | h_3 | h_4 => split <;> first | apply weaken; apply ih | trivial
    case h_5 => exact weaken (ih ..)
    case h_6 => intro d; dsimp only; split <;> first | apply ih | apply stopped_bounded
    case h_7 =>
      split
      · intro result; cases result <;> dsimp only <;> split <;> first | apply ih | apply stopped_bounded
      · split
        · intro result; cases result <;> dsimp only <;> split <;> first | apply ih | apply stopped_bounded
        · trivial

theorem adversary_bounded (code lim) (coin : Fin n) (pk : Bytes) :
    Bounded lim.instructions (adversary code lim coin pk) := by
  simp only [adversary]
  split
  · cases lim.instructions <;> trivial
  · apply execute_bounded

end Shrincs.Security.Machine
