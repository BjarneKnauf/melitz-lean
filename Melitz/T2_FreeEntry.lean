import Melitz.Definitions

/-! # Theorem 2: zero cutoff profit and free entry -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- **Theorem 2.** Zero cutoff profit and free entry imply `fd * J(φd) = fe`. -/
theorem fd_mul_J_eq_fe {A φd : ℝ} (hA : 0 < A) (hφd : 0 < φd)
    (hZCP : E.ZeroCutoffProfit A φd) (hFE : E.FreeEntry A) :
    E.fd * E.J φd = E.fe := by
  sorry

/-- **Theorem 2, supplement (selection).** Under zero cutoff profit at `φd`, a firm can at least
break even exactly when `φ ≥ φd`. -/
theorem produces_iff {A φd φ : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hφ : 0 < φ)
    (hZCP : E.ZeroCutoffProfit A φd) :
    0 ≤ E.maxProfit A φ ↔ φd ≤ φ := by
  sorry

end Economy

end Melitz
