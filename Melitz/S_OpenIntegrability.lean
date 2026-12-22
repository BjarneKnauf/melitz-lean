import Melitz.OpenDefinitions

/-! # Supplement: the new open-economy integrals converge -/

open MeasureTheory Set

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- **Supplement.** The integrals over exporters in labour market clearing and in the price index
converge. The integrals over home sales are covered by `Economy.integrals_converge`. -/
theorem export_integrals_converge {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    IntegrableOn (fun φ => E.exportLabour φ (E.demand A (E.exportPrice φ)) * E.g φ) (Ioi x) ∧
    IntegrableOn (fun φ => E.exportPrice φ ^ (1 - E.σ) * E.g φ) (Ioi x) := by
  sorry

end OpenEconomy

end Melitz
