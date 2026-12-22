import Melitz.Definitions

/-! # Supplement: every integral in the definitions converges -/

open MeasureTheory Set Filter Topology

namespace Melitz

/-- **Supplement (closed economy).** Lean gives a divergent integral the value `0`. This shows
that none of the integrals in the closed-economy definitions diverges. -/
theorem Economy.integrals_converge (E : Economy) {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    IntegrableOn E.g (Ioi 0) ∧
    IntegrableOn (fun φ => max (E.maxProfit A φ) 0 * E.g φ) (Ioi 0) ∧
    IntegrableOn (fun φ => E.labour φ (E.demand A (E.price φ)) * E.g φ) (Ioi x) ∧
    IntegrableOn (fun φ => ((φ / x) ^ (E.σ - 1) - 1) * E.g φ) (Ioi x) ∧
    IntegrableOn (fun φ => E.price φ ^ (1 - E.σ) * E.g φ) (Ioi x) := by
  sorry

/-- **Supplement (open economy).** The same for the open-economy free-entry integral. -/
theorem OpenEconomy.integral_converges (E : OpenEconomy) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun φ => max (E.totalProfit A φ) 0 * E.g φ) (Ioi 0) := by
  sorry

end Melitz
