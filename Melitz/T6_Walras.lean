import Melitz.Definitions

/-! # Theorem 6: Walras check -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- **Theorem 6.** In equilibrium, `A = P^(σ-1)` with `P` the CES price index, which is
positive. -/
theorem walras {A φd Me : ℝ} (h : E.IsEquilibrium A φd Me) :
    0 < E.priceIndex φd Me ∧ A = E.priceIndex φd Me ^ (E.σ - 1) := by
  sorry

end Economy

end Melitz
