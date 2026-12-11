import Proofs.ResidualSplit
import Proofs.UxReleaseSeparation

namespace Shrincs.Security.ROM.FirstHidden
open Shared Replay Work

section
variable [HashSemantics]

/-- A released keygen-shaped operand must come from replaying a completed
    signature. The rejected grinding-counter branch has a distinct address. -/
theorem released_keygen_input_replay (pk : StatefulPublicKey)
    (events : Schedule) (past : Trace) (a : Bytes)
    (keygen : IsKeygenInput a)
    (known : released pk events past a = true) :
    ∃ ev ∈ events, ev.1 ≤ past.length ∧
      ∃ z, signed ev = some z ∧ a ∈ inputs evalHash (inspect pk z) := by
  obtain ⟨ev,member,clock,z,signedZ,source⟩ :=
    (released_iff pk events past a).mp known
  refine ⟨ev,member,clock,z,signedZ,?_⟩
  rcases source with replay | grind
  · exact replay
  · exact False.elim ((publicGrind_not_keygen pk z a grind) keygen)

end

end Shrincs.Security.ROM.FirstHidden
