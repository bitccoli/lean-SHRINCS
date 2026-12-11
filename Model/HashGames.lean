import Model.VerificationTree
import Proofs.TranscriptBinding

namespace Shrincs.Security

variable [HashSemantics]

structure Record where
  triple : Triple
  opening : Opening

def records (pk : StatefulPublicKey) (t : Transcript) : List Record :=
  t.issued.filterMap fun x => (checked pk x).map (Record.mk x)

def book (pk : StatefulPublicKey) (t : Transcript) :=
  (records pk t).flatMap fun r => (r.opening.tree.eval pk.seed).calls

def sameDescriptor (x : Triple) (o : Opening) (r : Record) :=
  x.context = r.triple.context ∧ x.message = r.triple.message ∧ o.header = r.opening.header

inductive Risk where
  | target | collision | chains | statefulDigest | forestCoverage
  deriving DecidableEq

/-- Primitive witnesses for the proposed opening, before the verifier compares roots.
    The targets and comparison calls come only from the public key and issued responses. -/
def witnessOn (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (o : Opening)
    (candidate logged : List Call) : Risk → Prop
  | .target => ∃ c ∈ candidate,
      Exposed [pk.sfRoot,pk.slRoot] (book pk t) (c.output pk.seed) ∧
      ∀ r ∈ book pk t, (c.block pk.seed).bytes pk.seed ≠ (r.block pk.seed).bytes pk.seed
  | .collision => ∃ c ∈ candidate, ∃ r ∈ logged,
      Binding.Collision ((c.block pk.seed).bytes pk.seed) ((r.block pk.seed).bytes pk.seed)
  | .chains => ∃ k w vs z ws, Call.chains k w vs ∈ candidate ∧
      Call.chains k z ws ∈ logged ∧ (w,vs) ≠ (z,ws) ∧
      WotsC.endpoints (k.step pk.seed) 0 (k.digits w) vs =
        WotsC.endpoints (k.step pk.seed) 0 (k.digits z) ws
  | .statefulDigest => (∀ r ∈ records pk t, ¬ sameDescriptor x o r) ∧
      match o.header, o.challenge with
      | .sf p .., .inl w => ∃ vs, Call.chains (.sf p) w vs ∈ book pk t
      | _, _ => False
  | .forestCoverage => (∀ r ∈ records pk t, ¬ sameDescriptor x o r) ∧
      match o.header, o.challenge with
      | .sl _, .inr addresses => ∀ a ∈ addresses, ∃ v, Call.raw ⟨a,[v]⟩ ∈ book pk t
      | _, _ => False

def witness (pk : StatefulPublicKey) (t : Transcript) (x : Triple) (o : Opening) :=
  witnessOn pk t x o (o.tree.eval pk.seed).calls (book pk t)

/-- The reduction uses the same adaptive adversary, shared key, and budgets in every game. -/
noncomputable def hashEvent (b : Budget) (kind : Risk) (k : StatefulSecretKey)
    (t : Transcript) (x : Triple) : Bool := by
  classical
  exact within b k.publicKey t x && match opening k.publicKey x with
    | none => false
    | some o => decide (witness k.publicKey t x o kind)

def samples (coins : Nat) := 2^384 * coins

omit [HashSemantics] in
theorem sample_count (coins : Nat) : (tapes coins).length = samples coins := by
  have productLength {α β : Type} (xs : List α) (ys : List β) :
      (xs.flatMap fun x => ys.map (x,·)).length = xs.length * ys.length := by
    simp [List.length_flatMap,List.map_const']
  rw [tapes,productLength,List.length_finRange,List.length_finRange,samples]

/-- A common positive denominator permits exact integer probability inequalities. -/
structure HashBounds where
  scale : Nat
  positive : 0 < scale
  losses : Budget → Risk → Nat

def HashAssumptions (l : Layout) (b : Budget) (A : Adversary coins) (H : HashBounds) :=
  ∀ risk, countRuns l b A (hashEvent b risk) * H.scale ≤ samples coins * H.losses b risk

def totalLoss (H : HashBounds) (b : Budget) :=
  H.losses b .target + H.losses b .collision + H.losses b .chains +
    H.losses b .statefulDigest + H.losses b .forestCoverage

end Shrincs.Security
