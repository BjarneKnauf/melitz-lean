import Melitz.Definitions

/-! # Theorem 1: pricing -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- **Theorem 1.** The price `σ/((σ-1)φ)` is the unique maximizer of profit over `p > 0`, and
maximized profit is `B φ^(σ-1) - fd`. -/
theorem pricing {A φ : ℝ} (hA : 0 < A) (hφ : 0 < φ) :
    0 < E.price φ ∧
    (∀ p, 0 < p → p ≠ E.price φ → E.profit A φ p < E.profit A φ (E.price φ)) ∧
    E.maxProfit A φ = E.profit A φ (E.price φ) ∧
    E.maxProfit A φ = E.B A * φ ^ (E.σ - 1) - E.fd := by
  sorry

end Economy

end Melitz
