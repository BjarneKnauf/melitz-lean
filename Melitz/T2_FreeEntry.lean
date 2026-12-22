import Melitz.T1_Pricing

/-! # Theorem 2: zero cutoff profit and free entry -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

theorem maxProfit_eq {A φ : ℝ} (hA : 0 < A) (hφ : 0 < φ) :
    E.maxProfit A φ = E.B A * φ ^ (E.σ - 1) - E.fd := (E.pricing hA hφ).2.2.2

/-- Zero cutoff profit in closed form: `B φd^(σ-1) = fd`. -/
theorem B_mul_cutoff {A φd : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hZCP : E.ZeroCutoffProfit A φd) :
    E.B A * φd ^ (E.σ - 1) = E.fd := by
  have h : E.maxProfit A φd = 0 := hZCP
  rw [E.maxProfit_eq hA hφd] at h
  linarith

/-- For any level `f` of the fixed cost and `b x^(σ-1) = f`, the expected value of
`max(b φ^(σ-1) - f, 0)` is `f J(x)`. -/
theorem integral_posPart {b f x : ℝ} (hb : 0 < b) (hx : 0 < x) (h : b * x ^ (E.σ - 1) = f) :
    ∫ φ in Ioi 0, max (b * φ ^ (E.σ - 1) - f) 0 * E.g φ = f * E.J x := by
  have hs := E.s_pos
  have hxs : 0 < x ^ (E.σ - 1) := Real.rpow_pos_of_pos hx _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi hx.le)]
  · unfold J
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun φ hφ => ?_
    have hφ' : x < φ := hφ
    have hφ0 : 0 < φ := hx.trans hφ'
    have hle : x ^ (E.σ - 1) ≤ φ ^ (E.σ - 1) := Real.rpow_le_rpow hx.le hφ'.le hs.le
    rw [max_eq_left (by nlinarith), Real.div_rpow hφ0.le hx.le, ← h]
    field_simp
  · rintro φ ⟨hφ, hφx⟩
    have hφ0 : 0 < φ := hφ
    have hle : φ ^ (E.σ - 1) ≤ x ^ (E.σ - 1) :=
      Real.rpow_le_rpow hφ0.le (not_lt.1 hφx) hs.le
    rw [max_eq_right (by nlinarith), zero_mul]

/-- Under zero cutoff profit, the expected value of entry is `fd J(φd)`. -/
theorem integral_maxProfit {A φd : ℝ} (hA : 0 < A) (hφd : 0 < φd)
    (hZCP : E.ZeroCutoffProfit A φd) :
    ∫ φ in Ioi 0, max (E.maxProfit A φ) 0 * E.g φ = E.fd * E.J φd := by
  rw [← E.integral_posPart (E.B_pos hA) hφd (E.B_mul_cutoff hA hφd hZCP)]
  exact setIntegral_congr_fun measurableSet_Ioi fun φ hφ => by
    rw [E.maxProfit_eq hA hφ]

/-- **Theorem 2.** Zero cutoff profit and free entry imply `fd * J(φd) = fe`. -/
theorem fd_mul_J_eq_fe {A φd : ℝ} (hA : 0 < A) (hφd : 0 < φd)
    (hZCP : E.ZeroCutoffProfit A φd) (hFE : E.FreeEntry A) :
    E.fd * E.J φd = E.fe := by
  rw [← E.integral_maxProfit hA hφd hZCP]
  exact hFE

/-- **Theorem 2, supplement (selection).** Under zero cutoff profit at `φd`, a firm can at least
break even exactly when `φ ≥ φd`. -/
theorem produces_iff {A φd φ : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hφ : 0 < φ)
    (hZCP : E.ZeroCutoffProfit A φd) :
    0 ≤ E.maxProfit A φ ↔ φd ≤ φ := by
  rw [E.maxProfit_eq hA hφ, ← E.B_mul_cutoff hA hφd hZCP, sub_nonneg,
    mul_le_mul_iff_right₀ (E.B_pos hA), Real.rpow_le_rpow_iff hφd.le hφ.le E.s_pos]

end Economy

end Melitz
