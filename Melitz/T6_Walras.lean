import Melitz.T5_Equilibrium

/-! # Theorem 6: Walras check -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- Revenue is `σ` times variable profit: `L A p(φ)^(1-σ) = σ B φ^(σ-1)`. -/
theorem revenue_at_price {A φ : ℝ} (hφ : 0 < φ) :
    E.L * A * E.price φ ^ (1 - E.σ) = E.σ * (E.B A * φ ^ (E.σ - 1)) := by
  have hs := E.s_pos
  have hσ := E.σ_pos
  have hP : 0 < E.price φ := by unfold price; positivity
  have h : E.price φ - φ⁻¹ = E.price φ / E.σ := by unfold price; field_simp; ring
  rw [← E.variable_profit hφ, h, show 1 - E.σ = -E.σ + 1 by ring, Real.rpow_add_one hP.ne']
  field_simp

/-- **Theorem 6.** In equilibrium, `A = P^(σ-1)` with `P` the CES price index, which is
positive. -/
theorem walras {A φd Me : ℝ} (h : E.IsEquilibrium A φd Me) :
    0 < E.priceIndex φd Me ∧ A = E.priceIndex φd Me ^ (E.σ - 1) := by
  obtain ⟨hMe, hMe0, -, -⟩ := E.equilibrium_masses h
  obtain ⟨hA, hφd, hZCP, hFE, hLMC⟩ := h
  have hs := E.s_pos
  unfold LabourMarketClearing at hLMC
  rw [E.labour_per_entrant hA hφd hZCP hFE, ← E.B_mul_moment hA hφd hZCP hFE] at hLMC
  have hint : E.L * A * ∫ φ in Ioi φd, E.price φ ^ (1 - E.σ) * E.g φ =
      E.σ * (E.B A * ∫ φ in Ioi φd, φ ^ (E.σ - 1) * E.g φ) := by
    rw [← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ hφ => ?_
    rw [← mul_assoc, E.revenue_at_price (hφd.trans hφ)]; ring
  have hX : Me * ∫ φ in Ioi φd, E.price φ ^ (1 - E.σ) * E.g φ = A⁻¹ := by
    rw [← hint] at hLMC
    have hL := E.L_pos
    apply mul_left_cancel₀ (mul_pos hL hA).ne'
    rw [mul_assoc E.L A A⁻¹, mul_inv_cancel₀ hA.ne', mul_one]
    linarith
  have hP : E.priceIndex φd Me = A⁻¹ ^ (1 / (1 - E.σ)) := by unfold priceIndex; rw [hX]
  have hA' : 0 < A⁻¹ := inv_pos.2 hA
  rw [hP]
  refine ⟨Real.rpow_pos_of_pos hA' _, ?_⟩
  have hexp : 1 / (1 - E.σ) * (E.σ - 1) = -1 := by
    have : 1 - E.σ ≠ 0 := by linarith
    field_simp
    ring
  rw [← Real.rpow_mul hA'.le, hexp, Real.rpow_neg_one, inv_inv]

end Economy

end Melitz
