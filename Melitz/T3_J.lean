import Melitz.Definitions

/-! # Theorem 3: properties of J -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- **Theorem 3a.** `J` is continuous on `(0,∞)`. -/
theorem J_continuousOn : ContinuousOn E.J (Ioi 0) := by
  sorry

/-- **Theorem 3b.** `J(x) → ∞` as `x → 0+`. -/
theorem J_tendsto_atTop : Tendsto E.J (𝓝[>] 0) atTop := by
  sorry

/-- **Theorem 3c.** `J(x) → 0` as `x → ∞`. -/
theorem J_tendsto_zero : Tendsto E.J atTop (𝓝 0) := by
  sorry

/-- **Theorem 3d.** `J` is strictly decreasing wherever it is positive: moving right from any
point `x` with `J(x) > 0` strictly lowers `J`. -/
theorem J_strictly_decreasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hJ : 0 < E.J x) :
    E.J y < E.J x := by
  sorry

end Economy

end Melitz
