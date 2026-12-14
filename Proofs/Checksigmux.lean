import Model.Checksigmux

namespace Shrincs.Checksigmux
set_option maxHeartbeats 1000000

/-- Reserved key flags (`reg flag = none`) succeed unconditionally on `OP_CHECKSIG`
    whenever `sig` is non-empty, pushing `[0x01]` with zero sigops budget debit
    (`FND-018344`). -/
theorem reserved_flag_checksig_succeeds
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (pkData sig : Bytes) (rest : List Bytes) (budget : Int)
    (hres : reg flag = none) (hsig : sig ≠ []) :
    execChecksig reg sighashFn { stack := (flag :: pkData) :: sig :: rest, budget := budget } =
      some { stack := [0x01] :: rest, budget := budget } := by
  have hne : sig.isEmpty = false := by cases sig with | nil => exact False.elim (hsig rfl) | cons _ _ => rfl
  simp [execChecksig, parsePubkey, hne, hres, pure]

/-- Reserved key flags succeed unconditionally on `OP_CHECKSIGVERIFY` whenever
    `sig` is non-empty, popping the result with zero sigops budget debit
    (`FND-018344`). -/
theorem reserved_flag_checksigVerify_succeeds
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (pkData sig : Bytes) (rest : List Bytes) (budget : Int)
    (hres : reg flag = none) (hsig : sig ≠ []) :
    execChecksigVerify reg sighashFn { stack := (flag :: pkData) :: sig :: rest, budget := budget } =
      some { stack := rest, budget := budget } := by
  have h1 := reserved_flag_checksig_succeeds reg sighashFn flag pkData sig rest budget hres hsig
  simp [execChecksigVerify, h1, pure]

/-- Reserved key flags succeed unconditionally on `OP_CHECKSIGADD` whenever
    `sig` is non-empty and `nBytes` decodes as a ≤4-byte `CScriptNum`,
    incrementing `n` with zero sigops budget debit (`FND-018344`). -/
theorem reserved_flag_checksigAdd_succeeds
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (pkData nBytes sig : Bytes) (n : Int) (rest : List Bytes) (budget : Int)
    (hres : reg flag = none) (hn : decodeCScriptNum4 nBytes = some n) (hsig : sig ≠ []) :
    execChecksigAdd reg sighashFn
        { stack := (flag :: pkData) :: nBytes :: sig :: rest, budget := budget } =
      some { stack := encodeCScriptNum (n + 1) :: rest, budget := budget } := by
  have hne : sig.isEmpty = false := by cases sig with | nil => exact False.elim (hsig rfl) | cons _ _ => rfl
  simp [execChecksigAdd, parsePubkey, hne, hn, hres, pure]

/-- Packaged `FND-018344` soft-fork reserved-flag property across all three `0xc2`
    signature-checking opcodes. -/
theorem reserved_flag_checks_succeed
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (pkData nBytes sig : Bytes) (n : Int) (rest : List Bytes) (budget : Int)
    (hres : reg flag = none) (hn : decodeCScriptNum4 nBytes = some n) (hsig : sig ≠ []) :
    execChecksig reg sighashFn { stack := (flag :: pkData) :: sig :: rest, budget := budget } =
        some { stack := [0x01] :: rest, budget := budget } ∧
      execChecksigVerify reg sighashFn { stack := (flag :: pkData) :: sig :: rest, budget := budget } =
        some { stack := rest, budget := budget } ∧
      execChecksigAdd reg sighashFn
          { stack := (flag :: pkData) :: nBytes :: sig :: rest, budget := budget } =
        some { stack := encodeCScriptNum (n + 1) :: rest, budget := budget } :=
  ⟨reserved_flag_checksig_succeeds reg sighashFn flag pkData sig rest budget hres hsig,
   reserved_flag_checksigVerify_succeeds reg sighashFn flag pkData sig rest budget hres hsig,
   reserved_flag_checksigAdd_succeeds reg sighashFn flag pkData nBytes sig n rest budget hres hn hsig⟩

/-- Any non-empty signature against a defined `0xc2` scheme handler requires
    valid hash type parsing, handler verification success, and sufficient
    sigops budget, strictly decreasing `budget` upon success. -/
theorem defined_flag_requires_verify_and_budget
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (handler : SchemeHandler)
    (pkData sig : Bytes) (rest : List Bytes) (budget : Int)
    (hdef : reg flag = some handler) (hsig : sig ≠ [])
    {st' : ExecState}
    (hok : execChecksig reg sighashFn { stack := (flag :: pkData) :: sig :: rest, budget := budget } = some st') :
    ∃ sigData ht,
      parseSignature sig = some (sigData, ht) ∧
      handler.verify pkData sigData (sighashFn flag ht) = true ∧
      (handler.cost pkData sigData (sighashFn flag ht) : Int) ≤ budget ∧
      st' = { stack := [0x01] :: rest,
              budget := budget - (handler.cost pkData sigData (sighashFn flag ht) : Int) } ∧
      st'.budget < budget := by
  have hne : sig.isEmpty = false := by cases sig with | nil => exact False.elim (hsig rfl) | cons _ _ => rfl
  simp only [execChecksig, parsePubkey, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    hne, Option.bind_eq_bind, Option.bind_some, hdef, pure] at hok
  cases hps : parseSignature sig with
  | none => simp [hps] at hok
  | some p =>
    rcases p with ⟨sigData, ht⟩
    simp only [hps, Option.bind_some] at hok
    by_cases hneg : budget - (handler.cost pkData sigData (sighashFn flag ht) : Int) < 0
    · simp [hneg] at hok
    · by_cases hvis : (!handler.verify pkData sigData (sighashFn flag ht)) = true
      · simp [hneg, hvis] at hok
      · simp only [hneg, hvis, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hok
        have hpos := handler.cost_pos pkData sigData (sighashFn flag ht)
        have hv : handler.verify pkData sigData (sighashFn flag ht) = true := by
          simpa using hvis
        refine ⟨sigData, ht, rfl, hv, ?_, hok.symm, ?_⟩
        · omega
        · rw [← hok]
          dsimp only
          omega

/-- Same strict budget decrease for `OP_CHECKSIGVERIFY` on any defined flag. -/
theorem execChecksigVerify_budget_strict_decrease
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (handler : SchemeHandler)
    (pkData sig : Bytes) (rest : List Bytes) (budget : Int)
    (hdef : reg flag = some handler) (hsig : sig ≠ [])
    {st' : ExecState}
    (hok : execChecksigVerify reg sighashFn
      { stack := (flag :: pkData) :: sig :: rest, budget := budget } = some st') :
    st'.budget < budget := by
  simp only [execChecksigVerify, Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨stMid, hcs, hrem⟩ := hok
  obtain ⟨_, _, _, _, _, rfl, hlt⟩ :=
    defined_flag_requires_verify_and_budget reg sighashFn flag handler pkData sig rest budget hdef hsig hcs
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq] at hrem
  rw [← hrem]
  exact hlt

/-- Strict budget decrease for `OP_CHECKSIGADD` on any defined flag with non-empty sig. -/
theorem execChecksigAdd_budget_strict_decrease
    (reg : Registry) (sighashFn : UInt8 → UInt8 → Bytes)
    (flag : UInt8) (handler : SchemeHandler)
    (pkData nBytes sig : Bytes) (rest : List Bytes) (budget : Int)
    (hdef : reg flag = some handler) (hsig : sig ≠ [])
    {st' : ExecState}
    (hok : execChecksigAdd reg sighashFn
      { stack := (flag :: pkData) :: nBytes :: sig :: rest, budget := budget } = some st') :
    st'.budget < budget := by
  have hne : sig.isEmpty = false := by cases sig with | nil => exact False.elim (hsig rfl) | cons _ _ => rfl
  cases hdn : decodeCScriptNum4 nBytes with
  | none => simp [execChecksigAdd, hdn] at hok
  | some n =>
    simp only [execChecksigAdd, parsePubkey, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      hne, hdn, Option.bind_eq_bind, Option.bind_some, hdef, pure] at hok
    cases hps : parseSignature sig with
    | none => simp [hps] at hok
    | some p =>
      rcases p with ⟨sigData, ht⟩
      simp only [hps, Option.bind_some] at hok
      by_cases hneg : budget - (handler.cost pkData sigData (sighashFn flag ht) : Int) < 0
      · simp [hneg] at hok
      · by_cases hvis : (!handler.verify pkData sigData (sighashFn flag ht)) = true
        · simp [hneg, hvis] at hok
        · simp only [hneg, hvis, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hok
          have hpos := handler.cost_pos pkData sigData (sighashFn flag ht)
          rw [← hok]
          dsimp only
          omega

/-- `SIGHASH_DEFAULT (0x00)` is invalid in tapscript `0xc2` (`parseSignature` rejects it). -/
theorem sighash_default_rejected (body : Bytes) :
    validHashType 0x00 = false ∧ parseSignature (body ++ [0x00]) = none := by
  refine ⟨rfl, ?_⟩
  have hlast : (body ++ [0x00]).getLast? = some (0x00 : UInt8) := by
    induction body with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append]
      cases xs with
      | nil => exact ih
      | cons y ys => simpa [List.getLast?] using ih
  simp [parseSignature, hlast, validHashType]

/-- Both minimal stateful (548 B + 1 B hash type) and depth-8 stateless (5778 B + 1 B
    hash type) SHRINCS signatures fit inside `0xc2`'s raised 6,000-byte stack element
    limit, whereas both exceed legacy `0xc0`'s 520-byte stack limit. -/
theorem shrincs_fits_0xc2_not_0xc0 :
    legacyMaxStackElementSize < 548 + 1 ∧
      548 + 1 ≤ maxStackElementSize ∧
      legacyMaxStackElementSize < 5778 + 1 ∧
      5778 + 1 ≤ maxStackElementSize := by
  decide

/-- Normative `ctx` separation in `shrincsHandler`: distinct context strings never
    collide at `boundMessage` even under identical `sfRoot` and `sighash` (`FND-000005`). -/
theorem shrincs_ctx_separation {ctx₁ ctx₂ : Bytes} {root : Node} {sighash f : Bytes}
    (hne : ctx₁ ≠ ctx₂)
    (hok₁ : boundMessage ctx₁ root sighash = Except.ok f)
    (hok₂ : boundMessage ctx₂ root sighash = Except.ok f) : False :=
  hne (Binding.frame_injective hok₁ hok₂).1

private theorem div_two_le_2766 {a : Nat} (h : a ≤ 5533) : a / 2 ≤ 2766 := by omega

private theorem div_two_le_503 {a : Nat} (h : a ≤ 1006) : a / 2 ≤ 503 := by omega

/-- Cold SHA-256 sigops cost bounds for `shrincsHandler` directly via `Cost.cold_ranges`
    (`FND-000006`): bounded by `2,766` (stateless) / `503` (stateful) at `costPerUnit = 2`
    and both strictly positive. -/
theorem shrincs_0xc2_cold_cost
    (ctx : Bytes) (hctx : ctx.length = 0)
    (pkData sigData sighash : Bytes) (hsig : sighash.length = 32) :
    let h := shrincsHandler ctx .cold 2
    0 < h.cost pkData sigData sighash ∧
      h.cost pkData sigData sighash ≤
        if sigData.head? == some 255 then 2766 else 503 := by
  intro h
  refine ⟨h.cost_pos pkData sigData sighash, ?_⟩
  have hcr := (Cost.cold_ranges (msg := sighash) (sig := sigData) (ctx := ctx) (key := pkData)
    hsig hctx).1
  dsimp only [h, shrincsHandler]
  by_cases hsl : (sigData.head? == some 255) = true
  · simp only [hsl, ↓reduceIte] at hcr ⊢
    exact Nat.max_le.mpr ⟨by decide, div_two_le_2766 hcr⟩
  · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hcr ⊢
    exact Nat.max_le.mpr ⟨by decide, div_two_le_503 hcr⟩

end Shrincs.Checksigmux
