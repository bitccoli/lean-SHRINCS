import Proofs.ZeroSfRoot
import Proofs.ZeroSfKeyOnly
import Statements.ProfileArithmetic
import Statements.BitcoinProfiles

namespace Shrincs.Security.ROM.ZeroSfRoot
open Shared Replay DigestSpace FirstHidden Grinding
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
attribute [local irreducible] domain Grinding.draws

/-- Packaged domain-separation invariant for `sf_root = 0^16`: every
    `paddedSeed`-prefixed stateful domain is disjoint from every stateless
    domain, every stateless HMAC pad (`0x36`/`0x5c`), and (for `goodSeedConst`
    public seeds) both stateless selection-hash inputs (`FND-000853`). -/
theorem zeroSf_paddedSeed_domain_disjoint
    {seed prf r slRoot : Node} (hgood : goodSeedConst seed)
    (p q : Position) (sr : StatefulRole) (slr : StatelessRole)
    {xorByte : UInt8} (hxor : xorByte = 0x36 ∨ xorByte = 0x5c)
    (inner : Digest) (a b tail framed : Bytes) :
    paddedSeed seed ++ addressBytes p sr ++ a ≠
        paddedSeed seed ++ statelessAddressBytes q slr ++ b ∧
      paddedSeed seed ++ addressBytes p sr ++ a ≠
        ((prf.val ++ List.replicate 48 (0 : UInt8)).map (· ^^^ xorByte)) ++ tail ∧
      paddedSeed seed ++ addressBytes p sr ++ a ≠
        r.val ++ seed.val ++ slRoot.val ++ framed ∧
      paddedSeed seed ++ addressBytes p sr ++ a ≠
        r.val ++ inner.val ++ [0, 0, 0, 0] :=
  ⟨stateful_ne_stateless_domain seed p q sr slr a b,
   stateful_ne_slHmac_domain seed prf p sr hxor a tail,
   stateful_ne_slSelectInner_domain hgood p sr a framed,
   stateful_ne_slSelectOuter_domain seed r inner p sr a⟩

/-- Sampled win predicate for the `sf_root = 0^16` game (either branch). -/
noncomputable def zeroSfWin (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) : Bool := by
  classical
  exact match (zeroSfGame l b A w.1 w.2.1).sample ⟨[], w.2.2⟩ with
    | some (out, _, last) =>
      match out.2 with
      | some (t, x, true) => @within (world last) b out.1 t x && t.fresh x
      | _ => false
    | none => false

/-- Sampled stateless (`0xff :: body`) win predicate for `zeroSfGame`. -/
noncomputable def zeroSfStatelessWin (l : Layout) (b : Budget) (A : Adversary n)
    (w : Trial n) : Bool := by
  classical
  exact match (zeroSfGame l b A w.1 w.2.1).sample ⟨[], w.2.2⟩ with
    | some (out, _, last) =>
      match out.2 with
      | some (t, x, true) =>
        @within (world last) b out.1 t x && t.fresh x && decide (x.signature.head? = some 255)
      | _ => false
    | none => false

theorem zeroSfWin_split (l : Layout) (b : Budget) (A : Adversary n) (w : Trial n) :
    zeroSfWin l b A w = (zeroSfStatefulWin l b A w || zeroSfStatelessWin l b A w) := by
  classical
  unfold zeroSfWin zeroSfStatefulWin zeroSfStatelessWin
  cases (zeroSfGame l b A w.1 w.2.1).sample ⟨[], w.2.2⟩ with
  | none => rfl
  | some res =>
    rcases res with ⟨out, tr, last⟩
    dsimp only []
    cases out.2 with
    | none => rfl
    | some val =>
      rcases val with ⟨t, x, ok⟩
      cases ok with
      | false => rfl
      | true =>
        dsimp only []
        cases @within (world last) b out.1 t x && t.fresh x <;>
          by_cases htag : x.signature.head? = some 255 <;>
          simp [htag]

private theorem countP_or_le (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

private theorem countP_split_filter (xs : List α) (p k : α → Bool) :
    xs.countP p ≤ xs.countP (fun x => p x && !k x) + xs.countP k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hk : k x <;> simp <;> omega

/-- Every sampled `zeroSfGame` win is either:
    1) a stateless `0xff`-tagged win under a `goodSeedConst` public seed,
    2) a win on one of the five exceptional public seeds (`≤ 5 * 2^128`), or
    3) an open stateful-branch win under `sf_root = 0^16` (`≤ q * 2^128`). -/
theorem zeroSf_stateful_and_badSeed_bound
    (l : Layout) (b : Budget) (A : Adversary coins) (q : Nat) :
    (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length ≤
      (jointWorlds coins q).countP
        (fun w => zeroSfStatelessWin l b A w && !badPubSeed w.1) * domain.length +
        total coins q * ((5 + q) * 2^128) := by
  have hsplit :
      (jointWorlds coins q).countP (zeroSfWin l b A) ≤
        (jointWorlds coins q).countP (zeroSfStatefulWin l b A) +
          (jointWorlds coins q).countP (zeroSfStatelessWin l b A) := by
    have hcongr : (jointWorlds coins q).countP (zeroSfWin l b A) =
        (jointWorlds coins q).countP
          (fun w => zeroSfStatefulWin l b A w || zeroSfStatelessWin l b A w) :=
      List.countP_congr (fun w _ => by simp only [zeroSfWin_split])
    rw [hcongr]
    exact countP_or_le _ _ _
  have hsl :
      (jointWorlds coins q).countP (zeroSfStatelessWin l b A) ≤
        (jointWorlds coins q).countP
          (fun w => zeroSfStatelessWin l b A w && !badPubSeed w.1) +
          (jointWorlds coins q).countP (fun w => badPubSeed w.1) :=
    countP_split_filter _ _ _
  have hmul := Nat.mul_le_mul_right domain.length (Nat.le_trans hsplit (Nat.add_le_add_left hsl _))
  simp only [Nat.add_mul] at hmul
  have hsf := zeroSf_stateful_branch_bound l b A q
  have hbad := bad_public_seed_joint coins q
  have hreorg : ∀ X T K : Nat,
      T * (q * K) + (X + T * (5 * K)) = X + T * ((5 + q) * K) := by
    intro X T K
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  apply Nat.le_trans hmul
  rw [← hreorg _ (total coins q) (2^128)]
  exact Nat.add_le_add hsf (Nat.add_le_add_left hbad _)

/-- Concrete `zeroSf` security exponent for `.statelessOnly` when `sf_root = 0^16`:
    the `(5 + q) * 2^128` stateful-branch + bad-seed budget stays strictly
    below `2^256` even at the full `2^83` (and up to `2^106`) margin. -/
theorem zeroSf_profile_bits_valid (shape : TreeShape) :
    let q := (Profiles.certificate shape .statelessOnly).1
    (5 + q) * 2^128 * 2^106 < 2^256 ∧
      (5 + q) * 2^128 * 2^(jointProfileBitsFull shape .statelessOnly) < 2^256 := by
  cases shape <;> decide

/-- Concrete (SHA-256) win count for the `sf_root = 0^16` game. -/
def zeroSfWinsCount [HashSemantics] (l : Layout) (b : Budget) (A : Adversary coins) : Nat :=
  (tapes coins).countP fun (e, r) =>
    let k := zeroSfKeyFromTape l e
    match run k b (b.stateful + b.stateless + b.hash + 1) {} (A r k.publicKey.bytes) with
    | some (t, x) => wins b k.publicKey t x
    | none => false

/-- Whole-game concrete-SHA comparison hypothesis for `zeroSfGame`, mirroring
    `SHAComparison` on the same `(e, r)` entropy and private-coin space. -/
def zeroSfSHAComparison [HashSemantics] (l : Layout) (b : Budget)
    (code : List Machine.Op) (limits : Machine.Limits) (coins slack : Nat) : Prop :=
  let A := Machine.adversary (n := coins) code limits
  let q := Work.drawCap l b
  zeroSfWinsCount l b A * domain.length^q * domain.length ≤
    (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length +
      total coins q * slack

/-- `FND-000853` stateless-only (`sf_root = 0^16`) profile reduction:
    discharging both the five exceptional public seeds and the open stateful
    verification branch leaves only the `goodSeedConst` stateless `0xff`-branch
    allowance `S` plus concrete `slack`. -/
theorem zeroSf_statelessOnly_of_stateless_branch [HashSemantics]
    (shape : TreeShape) (coins : Nat) (code : List Machine.Op) (S slack : Nat)
    (statelessBound :
      (jointWorlds coins (Profiles.certificate shape .statelessOnly).1).countP
          (fun w =>
            zeroSfStatelessWin (Profiles.layout shape)
              (Profiles.budget .statelessOnly)
              (Machine.adversary (n := coins) code Profiles.limits) w &&
            !badPubSeed w.1) * domain.length ≤
        total coins (Profiles.certificate shape .statelessOnly).1 * S)
    (sha :
      zeroSfSHAComparison (Profiles.layout shape) (Profiles.budget .statelessOnly)
        code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := Profiles.budget .statelessOnly
    let q := (Profiles.certificate shape .statelessOnly).1
    zeroSfWinsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins * (S + (5 + q) * 2^128 + slack) := by
  let l := Profiles.layout shape
  let b := Profiles.budget .statelessOnly
  let q := (Profiles.certificate shape .statelessOnly).1
  let A := Machine.adversary (n := coins) code Profiles.limits
  have hcap : Work.drawCap l b = q := by
    cases shape <;> decide
  have hsha : zeroSfWinsCount l b A * domain.length^q * domain.length ≤
      (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length +
        total coins q * slack := by
    have hsha0 := sha
    dsimp only [zeroSfSHAComparison] at hsha0
    change zeroSfWinsCount l b A * domain.length^(Work.drawCap l b) * domain.length ≤
      (jointWorlds coins (Work.drawCap l b)).countP (zeroSfWin l b A) * domain.length +
        total coins (Work.drawCap l b) * slack at hsha0
    rw [hcap] at hsha0
    exact hsha0
  have hideal :=
    Nat.le_trans (zeroSf_stateful_and_badSeed_bound l b A q)
      (Nat.add_le_add_right statelessBound _)
  have hsum := Nat.le_trans hsha (Nat.add_le_add_right hideal _)
  have hpos : 0 < domain.length^q := Nat.pow_pos (by rw [domain_length]; decide)
  have hreorg2 : ∀ s d a b c e : Nat,
      (s * d * a + s * d * b) + s * d * c = s * (a + b + c) * d := by
    intro s d a b c e
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right (c := domain.length^q) _ hpos
  calc
    zeroSfWinsCount l b A * 2^256 * domain.length^q
        = zeroSfWinsCount l b A * domain.length^q * domain.length := by
          rw [domain_length, Nat.mul_right_comm]
    _ ≤ (total coins q * S + total coins q * ((5 + q) * 2^128)) + total coins q * slack := by
          simpa only [Nat.add_assoc] using hsum
    _ = samples coins * (S + (5 + q) * 2^128 + slack) * domain.length^q := by
          unfold total
          exact hreorg2 (samples coins) (domain.length^q) S ((5 + q) * 2^128) slack 0

attribute [local irreducible] Wallet.reserve List.finRange

/-- Ideal-oracle allowance for the unconditional zero-signing-query (`b = ⟨0, 0, 65536⟩`)
    `sf_root = 0^16` security bound. -/
def zeroSfZeroQueryAllowance (l : Layout) (b : Budget) : Nat :=
  let q := Work.drawCap l b
  let m := b.hash + 134659
  (q + (q - Work.topTreeDraws) + Work.topTreeDraws * m) * 2^128

/-- Unconditional ideal-oracle bound for `zeroSfGame` when `b.stateful = 0` and
    `b.stateless = 0`: every stateful win hits `0^16`, and every stateless win
    must recover `pk.slRoot` (`ds[287742]`) via tail collision, secret-key
    collision, or prefix-draw collision. -/
theorem zeroSf_zeroQuery_ideal_bound [HashSemantics]
    (l : Layout) (b : Budget) (hbSf : b.stateful = 0) (hbSl : b.stateless = 0)
    (A : Adversary coins) (q : Nat) (hcap : q = Work.drawCap l b)
    (hle : Work.topTreeDraws ≤ q) :
    (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length ≤
      total coins q * zeroSfZeroQueryAllowance l b := by
  have hsplit :
      (jointWorlds coins q).countP (zeroSfWin l b A) ≤
        (jointWorlds coins q).countP (zeroSfStatefulWin l b A) +
          (jointWorlds coins q).countP (zeroSfStatelessWin l b A) := by
    have hcongr : (jointWorlds coins q).countP (zeroSfWin l b A) =
        (jointWorlds coins q).countP
          (fun w => zeroSfStatefulWin l b A w || zeroSfStatelessWin l b A w) :=
      List.countP_congr (fun w _ => by simp only [zeroSfWin_split])
    rw [hcongr]
    exact countP_or_le _ _ _
  have hsl :
      (jointWorlds coins q).countP (zeroSfStatelessWin l b A) ≤
        (jointWorlds coins q).countP (fun w => zeroSfTailEvent w.2.2) +
          ((jointWorlds coins q).countP (zeroSfSkEvent l b A) +
            (jointWorlds coins q).countP (zeroSfPrefixEvent l b A)) := by
    have hle1 : (jointWorlds coins q).countP (zeroSfStatelessWin l b A) ≤
        (jointWorlds coins q).countP
          (fun w => zeroSfTailEvent w.2.2 ||
            (zeroSfSkEvent l b A w || zeroSfPrefixEvent l b A w)) := by
      refine List.countP_mono_left ?_
      intro w hw hwin
      have hwLen : Work.topTreeDraws ≤ w.2.2.length := by
        rw [mem_jointWorlds_draws_len hw]
        exact hle
      classical
      unfold zeroSfStatelessWin at hwin
      cases hgs : (zeroSfGame l b A w.1 w.2.1).sample ⟨[], w.2.2⟩ with
      | none =>
          rw [hgs] at hwin
          exact False.elim (Bool.false_ne_true hwin)
      | some res =>
        rcases res with ⟨⟨pk, mres⟩, tr, last⟩
        rw [hgs] at hwin
        dsimp only [] at hwin
        cases mres with
        | none => exact False.elim (Bool.false_ne_true hwin)
        | some val =>
          rcases val with ⟨t, x, ok⟩
          cases ok with
          | false => exact False.elim (Bool.false_ne_true hwin)
          | true =>
            dsimp only [] at hwin
            have h1 : @within (world last) b pk t x = true := by
              cases hA : @within (world last) b pk t x
              · simp [hA] at hwin
              · rfl
            have htag : x.signature.head? = some 255 := by
              by_cases ht : x.signature.head? = some 255
              · exact ht
              · simp [ht] at hwin
            obtain ⟨dMid, hdMid, hcases⟩ :=
              zeroSf_zeroQuery_win_cases hbSf hbSl hwLen hgs h1 htag
            rcases hcases with htail | hsk | hpref
            · have htTrue : zeroSfTailEvent w.2.2 = true := by
                unfold zeroSfTailEvent
                rw [hdMid]
                exact List.any_eq_true.mpr (by
                  obtain ⟨d, hd, htr⟩ := htail
                  exact ⟨d, hd, decide_eq_true htr⟩)
              simp only [htTrue, Bool.true_or]
            · have hskTrue : zeroSfSkEvent l b A w = true := by
                unfold zeroSfSkEvent
                rw [hdMid]
                exact List.any_eq_true.mpr (by
                  obtain ⟨a, ha, heq⟩ := hsk
                  exact ⟨a, ha, decide_eq_true heq⟩)
              simp only [hskTrue, Bool.true_or, Bool.or_true]
            · have hprTrue : zeroSfPrefixEvent l b A w = true := by
                unfold zeroSfPrefixEvent
                rw [hdMid]
                exact List.any_eq_true.mpr (by
                  obtain ⟨d, hd, a, ha, heq⟩ := hpref
                  exact ⟨d, hd, List.any_eq_true.mpr ⟨a, ha, decide_eq_true heq⟩⟩)
              simp only [hprTrue, Bool.or_true]
    exact Nat.le_trans hle1
      (Nat.le_trans (countP_or_le _ _ _)
        (Nat.add_le_add_left (countP_or_le _ _ _) _))
  have hmul :
      (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length ≤
        (jointWorlds coins q).countP (zeroSfStatefulWin l b A) * domain.length +
          ((jointWorlds coins q).countP (fun w => zeroSfTailEvent w.2.2) * domain.length +
            ((jointWorlds coins q).countP (zeroSfSkEvent l b A) * domain.length +
              (jointWorlds coins q).countP (zeroSfPrefixEvent l b A) * domain.length)) := by
    have hcount := Nat.le_trans hsplit (Nat.add_le_add_left hsl _)
    have hm := Nat.mul_le_mul_right domain.length hcount
    simpa only [Nat.add_mul] using hm
  have hsf := zeroSf_stateful_branch_bound (coins := coins) l b A q
  have htl := hitTail_bound coins q hle
  have hsk := hitSk_bound l b A q hle
  have hpr := hitPrefix_bound l b A q hle
  have hsum :
      (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length ≤
        total coins q * (q * 2^128) +
          (total coins q * ((q - Work.topTreeDraws) * 2^128) +
            (total coins q * ((b.hash + 134659) * 2^128) +
              total coins q * (287742 * ((b.hash + 134659) * 2^128)))) :=
    Nat.le_trans hmul
      (Nat.add_le_add hsf (Nat.add_le_add htl (Nat.add_le_add hsk hpr)))
  refine Nat.le_trans hsum ?_
  apply Nat.le_of_eq
  subst hcap
  unfold zeroSfZeroQueryAllowance
  let T := total coins (Work.drawCap l b)
  let q0 := Work.drawCap l b
  let m := b.hash + 134659
  change T * (q0 * 2^128) + (T * ((q0 - Work.topTreeDraws) * 2^128) +
      (T * (m * 2^128) + T * (287742 * (m * 2^128)))) =
    T * ((q0 + (q0 - Work.topTreeDraws) + Work.topTreeDraws * m) * 2^128)
  have h1m : m * 2^128 + 287742 * (m * 2^128) = Work.topTreeDraws * m * 2^128 := by
    calc m * 2^128 + 287742 * (m * 2^128)
        = 1 * (m * 2^128) + 287742 * (m * 2^128) := by rw [Nat.one_mul]
      _ = (1 + 287742) * (m * 2^128) := (Nat.add_mul 1 287742 (m * 2^128)).symm
      _ = Work.topTreeDraws * m * 2^128 := by
          rw [show (1 + 287742 : Nat) = Work.topTreeDraws from rfl, Nat.mul_assoc]
  rw [← Nat.mul_add T (m * 2^128) (287742 * (m * 2^128)), h1m,
    ← Nat.mul_add, ← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_assoc]

/-- Concrete-parameter check: for both depth-8 layouts under `zeroQueryBudget`,
    the unconditional zero-query allowance fits below `2^165` (`* 2^91 < 2^256`,
    giving > 91 bits of security). -/
theorem zeroSf_zero_query_bits_valid (shape : TreeShape) :
    zeroSfZeroQueryAllowance (Profiles.layout shape) zeroQueryBudget * 2^91 < 2^256 := by
  cases shape <;> decide

/-- Unconditional ideal-oracle and concrete SHA-256 ROM theorem for the
    `FND-000853` zero-signing-query (`b = ⟨0, 0, 65536⟩`, `sf_root = 0^16`) case,
    taking only `zeroSfSHAComparison` as a hypothesis. -/
theorem zeroSf_zero_query_rom_closed [HashSemantics]
    (shape : TreeShape) (coins : Nat) (code : List Machine.Op) (slack : Nat)
    (sha :
      zeroSfSHAComparison (Profiles.layout shape) zeroQueryBudget
        code Profiles.limits coins slack) :
    let l := Profiles.layout shape
    let b := zeroQueryBudget
    zeroSfWinsCount l b (Machine.adversary (n := coins) code Profiles.limits) * 2^256 ≤
      samples coins * (zeroSfZeroQueryAllowance l b + slack) := by
  let l := Profiles.layout shape
  let b := zeroQueryBudget
  let q := Work.drawCap l b
  let A := Machine.adversary (n := coins) code Profiles.limits
  have hle : Work.topTreeDraws ≤ q := by
    cases shape <;> decide
  have hsha : zeroSfWinsCount l b A * domain.length^q * domain.length ≤
      (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length +
        total coins q * slack := by
    exact sha
  have hideal : (jointWorlds coins q).countP (zeroSfWin l b A) * domain.length ≤
      total coins q * zeroSfZeroQueryAllowance l b :=
    zeroSf_zeroQuery_ideal_bound l b rfl rfl A q rfl hle
  have hsum := Nat.le_trans hsha (Nat.add_le_add_right hideal _)
  have hpos : 0 < domain.length^q := Nat.pow_pos (by rw [domain_length]; decide)
  have hreorg : ∀ s d a c : Nat, s * d * a + s * d * c = s * (a + c) * d := by
    intro s d a c
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right (c := domain.length^q) _ hpos
  calc
    zeroSfWinsCount l b A * 2^256 * domain.length^q
        = zeroSfWinsCount l b A * domain.length^q * domain.length := by
          rw [domain_length, Nat.mul_right_comm]
    _ ≤ total coins q * zeroSfZeroQueryAllowance l b + total coins q * slack := hsum
    _ = samples coins * (zeroSfZeroQueryAllowance l b + slack) * domain.length^q := by
          unfold total
          exact hreorg (samples coins) (domain.length^q) (zeroSfZeroQueryAllowance l b) slack

end Shrincs.Security.ROM.ZeroSfRoot
