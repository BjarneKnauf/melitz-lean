import Melitz.Definitions

/-! # Theorem 7: Pareto productivity -/

open MeasureTheory Set Filter Topology

namespace Melitz

/-- **Theorem 7a.** The Pareto density with `k > σ-1` and `φmin > 0` satisfies every assumption
on `g`. -/
theorem pareto_isProductivityDensity {σ k φmin : ℝ} (hσ : 1 < σ) (hk : σ - 1 < k)
    (hφmin : 0 < φmin) : IsProductivityDensity σ (paretoDensity k φmin) := by
  sorry

namespace Economy

variable (E : Economy)

/-- **Theorem 7b.** With Pareto productivity, `J(x) = (φmin/x)^k (σ-1)/(k-σ+1)` for
`x ≥ φmin`. -/
theorem pareto_J {k φmin x : ℝ} (hk : E.σ - 1 < k) (hφmin : 0 < φmin)
    (hg : E.g = paretoDensity k φmin) (hx : φmin ≤ x) :
    E.J x = (φmin / x) ^ k * ((E.σ - 1) / (k - E.σ + 1)) := by
  sorry

/-- **Theorem 7c.** With Pareto productivity, `φd ≥ φmin` exactly when
`fe (k-σ+1) ≤ fd (σ-1)`. -/
theorem pareto_cutoff_ge_iff {k φmin φd : ℝ} (hk : E.σ - 1 < k) (hφmin : 0 < φmin)
    (hg : E.g = paretoDensity k φmin) (hφd : 0 < φd) (h : E.fd * E.J φd = E.fe) :
    φmin ≤ φd ↔ E.fe * (k - E.σ + 1) ≤ E.fd * (E.σ - 1) := by
  sorry

/-- **Theorem 7d.** In that case `φd = φmin (fd (σ-1) / (fe (k-σ+1)))^(1/k)`. -/
theorem pareto_cutoff_eq {k φmin φd : ℝ} (hk : E.σ - 1 < k) (hφmin : 0 < φmin)
    (hg : E.g = paretoDensity k φmin) (hφd : 0 < φd) (h : E.fd * E.J φd = E.fe)
    (hcond : E.fe * (k - E.σ + 1) ≤ E.fd * (E.σ - 1)) :
    φd = φmin * (E.fd * (E.σ - 1) / (E.fe * (k - E.σ + 1))) ^ (1 / k) := by
  sorry

end Economy

end Melitz
