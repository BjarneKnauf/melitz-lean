import Melitz.T6_Walras
import Melitz.T9_OpenEquilibrium

/-! # Theorem 10: Walras check in the open economy -/

open MeasureTheory Set

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- Export revenue is `σ` times variable export profit. -/
theorem exportRevenue_at_price {A φ : ℝ} (hφ : 0 < φ) :
    E.L * A * E.exportPrice φ ^ (1 - E.σ) = E.σ * (E.Bx A * φ ^ (E.σ - 1)) := by
  have hs := E.s_pos
  have hσ := E.σ_pos
  have hP := E.exportPrice_pos hφ
  have h : E.exportPrice φ - E.τ / φ = E.exportPrice φ / E.σ := by
    rw [E.exportPrice_eq]; field_simp; ring
  rw [← E.variable_exportProfit hφ, h, show 1 - E.σ = -E.σ + 1 by ring,
    Real.rpow_add_one hP.ne']
  field_simp

/-- **Theorem 10.** In an open-economy equilibrium, `A = P^(σ-1)` with `P` the CES price index over
home and imported varieties, which is positive. -/
theorem open_walras {A φd φx Me : ℝ} (h : E.IsOpenEquilibrium A φd φx Me) :
    0 < E.openPriceIndex φd φx Me ∧ A = E.openPriceIndex φd φx Me ^ (E.σ - 1) := by
  obtain ⟨hf, hLMC⟩ := h
  have hA := hf.A_pos
  have hs := E.s_pos
  unfold OpenLabourMarketClearing at hLMC
  rw [E.open_labour_per_entrant hf, ← E.open_moments hf] at hLMC
  have h1 : E.L * A * ∫ φ in Ioi φd, E.price φ ^ (1 - E.σ) * E.g φ =
      E.σ * (E.B A * ∫ φ in Ioi φd, φ ^ (E.σ - 1) * E.g φ) := by
    rw [← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ hφ => ?_
    rw [← mul_assoc, E.revenue_at_price (hf.φd_pos.trans hφ)]; ring
  have h2 : E.L * A * ∫ φ in Ioi φx, E.exportPrice φ ^ (1 - E.σ) * E.g φ =
      E.σ * (E.Bx A * ∫ φ in Ioi φx, φ ^ (E.σ - 1) * E.g φ) := by
    rw [← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ hφ => ?_
    rw [← mul_assoc, E.exportRevenue_at_price (hf.φx_pos.trans hφ)]; ring
  have hX : Me * ((∫ φ in Ioi φd, E.price φ ^ (1 - E.σ) * E.g φ)
      + E.n * ∫ φ in Ioi φx, E.exportPrice φ ^ (1 - E.σ) * E.g φ) = A⁻¹ := by
    apply mul_left_cancel₀ (mul_pos E.L_pos hA).ne'
    rw [mul_assoc E.L A A⁻¹, mul_inv_cancel₀ hA.ne', mul_one]
    linear_combination hLMC + Me * h1 + Me * E.n * h2
  have hP : E.openPriceIndex φd φx Me = A⁻¹ ^ (1 / (1 - E.σ)) := by
    unfold openPriceIndex; rw [hX]
  have hA' : 0 < A⁻¹ := inv_pos.2 hA
  rw [hP]
  refine ⟨Real.rpow_pos_of_pos hA' _, ?_⟩
  have hexp : 1 / (1 - E.σ) * (E.σ - 1) = -1 := by
    have : 1 - E.σ ≠ 0 := by linarith
    field_simp
    ring
  rw [← Real.rpow_mul hA'.le, hexp, Real.rpow_neg_one, inv_inv]

end OpenEconomy

end Melitz
