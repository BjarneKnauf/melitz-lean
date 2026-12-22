import Melitz.T10_OpenWalras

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
  have hmom := E.integrable_moment' hx.le
  have hLA : 0 < E.L * A := mul_pos E.L_pos hA
  constructor
  · refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2
      (((E.integrable_g' hx.le).const_mul E.fx).add (hmom.const_mul ((E.σ - 1) * E.Bx A)))
    rw [E.exportLabour_at_price (hx.trans hφ), Pi.add_apply]
    ring
  · refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2
      (hmom.const_mul (E.σ * E.Bx A / (E.L * A)))
    have h := E.exportRevenue_at_price (A := A) (hx.trans hφ)
    rw [eq_div_of_mul_eq hLA.ne' ((mul_comm _ _).trans h)]
    ring

end OpenEconomy

end Melitz
