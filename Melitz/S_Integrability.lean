import Melitz.T6_Walras
import Melitz.T8_OpenEconomy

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
  have hmom := E.integrable_moment' hx.le
  have hLA : 0 < E.L * A := mul_pos E.L_pos hA
  refine ⟨E.integrable_g, ?_, ?_, E.J_integrable hx, ?_⟩
  · refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2
      (E.integrable_posPart (E.B A) E.fd)
    rw [E.maxProfit_eq hA hφ]
  · refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2
      (((E.integrable_g' hx.le).const_mul E.fd).add (hmom.const_mul ((E.σ - 1) * E.B A)))
    rw [E.labour_at_price (hx.trans hφ), Pi.add_apply]
    ring
  · refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2
      (hmom.const_mul (E.σ * E.B A / (E.L * A)))
    have h := E.revenue_at_price (A := A) (hx.trans hφ)
    rw [eq_div_of_mul_eq hLA.ne' ((mul_comm _ _).trans h)]
    ring

/-- **Supplement (open economy).** The same for the open-economy free-entry integral. -/
theorem OpenEconomy.integral_converges (E : OpenEconomy) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun φ => max (E.totalProfit A φ) 0 * E.g φ) (Ioi 0) := by
  have hn := E.n_pos
  -- total profit times `g` is integrable, hence so is its positive part
  have h : IntegrableOn (fun φ => E.B A * (φ ^ (E.σ - 1) * E.g φ) - E.fd * E.g φ
      + E.n * (max (E.Bx A * φ ^ (E.σ - 1) - E.fx) 0 * E.g φ)) (Ioi 0) :=
    ((E.density.integrable_moment.const_mul _).sub (E.integrable_g.const_mul _)).add
      ((E.integrable_posPart _ _).const_mul _)
  refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2 h.pos_part
  rw [max_mul_of_nonneg _ _ (E.density.nonneg φ hφ), zero_mul]
  unfold totalProfit
  rw [E.maxProfit_eq hA hφ, E.maxExportProfit_eq hA hφ]
  congr 1
  ring

end Melitz
