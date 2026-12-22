import Melitz.Definitions

/-! # Theorem 4: the cutoff -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- **Theorem 4a.** Exactly one `φd > 0` satisfies `fd * J(φd) = fe`. -/
theorem existsUnique_cutoff : ∃! φd : ℝ, 0 < φd ∧ E.fd * E.J φd = E.fe := by
  sorry

/-- **Theorem 4b.** The cutoff does not depend on `L`: replacing `L` by any `L' > 0` gives the
same solution. -/
theorem cutoff_independent_of_L {L' φd φd' : ℝ} (hL' : 0 < L')
    (hφd : 0 < φd) (h : E.fd * E.J φd = E.fe)
    (hφd' : 0 < φd')
    (h' : (E.withLabour L' hL').fd * (E.withLabour L' hL').J φd' = (E.withLabour L' hL').fe) :
    φd' = φd := by
  sorry

/-- **Theorem 4c.** The same at the level of equilibria: two economies that differ only in `L`
have the same equilibrium cutoff. -/
theorem equilibrium_cutoff_independent_of_L {L' A φd Me A' φd' Me' : ℝ} (hL' : 0 < L')
    (h : E.IsEquilibrium A φd Me) (h' : (E.withLabour L' hL').IsEquilibrium A' φd' Me') :
    φd' = φd := by
  sorry

end Economy

end Melitz
