import Melitz.T4_Cutoff

/-! # Theorem 5: closing the model -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- `B` is linear in `A`, so it determines `A`. -/
theorem B_injective {A A' : ℝ} (h : E.B A = E.B A') : A = A' := by
  have h1 : 0 < E.L * (E.σ ^ (-E.σ) * (E.σ - 1) ^ (E.σ - 1)) := by
    have := E.L_pos; have := E.σ_pos; have := E.s_pos; positivity
  unfold B at h
  exact mul_left_cancel₀ h1.ne' (by linarith)

/-- For every `b > 0` some `A > 0` gives `B = b`. -/
theorem exists_B_eq {b : ℝ} (hb : 0 < b) : ∃ A, 0 < A ∧ E.B A = b := by
  have hL := E.L_pos; have := E.σ_pos; have := E.s_pos
  have h1 : 0 < E.σ ^ (-E.σ) := by positivity
  have h2 : 0 < (E.σ - 1) ^ (E.σ - 1) := by positivity
  refine ⟨b / (E.L * E.σ ^ (-E.σ) * (E.σ - 1) ^ (E.σ - 1)), by positivity, ?_⟩
  unfold B
  field_simp

theorem price_eq {φ : ℝ} : E.price φ = E.σ * φ⁻¹ / (E.σ - 1) := by
  unfold price; field_simp

/-- `L A p(φ)^(-σ) (p(φ) - 1/φ) = B φ^(σ-1)`: variable profit at the optimal price. -/
theorem variable_profit {A φ : ℝ} (hφ : 0 < φ) :
    E.L * A * (E.price φ ^ (-E.σ) * (E.price φ - φ⁻¹)) = E.B A * φ ^ (E.σ - 1) := by
  rw [E.price_eq, markup_value E.one_lt_σ (inv_pos.2 hφ), Real.inv_rpow hφ.le,
    ← Real.rpow_neg hφ.le, neg_sub]
  unfold B; ring

/-- Labour used by an active firm: `fd + (σ-1) B φ^(σ-1)`. -/
theorem labour_at_price {A φ : ℝ} (hφ : 0 < φ) :
    E.labour φ (E.demand A (E.price φ)) = E.fd + (E.σ - 1) * (E.B A * φ ^ (E.σ - 1)) := by
  have hs := E.s_pos
  have h : E.price φ - φ⁻¹ = φ⁻¹ / (E.σ - 1) := by unfold price; field_simp; ring
  rw [← E.variable_profit hφ, h]
  unfold labour demand
  field_simp

/-- With zero cutoff profit and free entry, `B ∫_{φ > φd} φ^(σ-1) g = fe + fd (1 - G(φd))`. -/
theorem B_mul_moment {A φd : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hZCP : E.ZeroCutoffProfit A φd)
    (hFE : E.FreeEntry A) :
    E.B A * ∫ φ in Ioi φd, φ ^ (E.σ - 1) * E.g φ = E.fe + E.fd * (1 - E.G φd) := by
  have h1 := E.fd_mul_J_eq_fe hA hφd hZCP hFE
  have h2 := E.B_mul_cutoff hA hφd hZCP
  have h3 : 0 < φd ^ (E.σ - 1) := Real.rpow_pos_of_pos hφd _
  rw [E.J_eq hφd, E.integral_Ioi_g hφd.le] at h1
  rw [← h1, ← h2]
  field_simp
  ring

/-- Labour per entrant is `σ (fe + fd (1 - G(φd)))`. -/
theorem labour_per_entrant {A φd : ℝ} (hA : 0 < A) (hφd : 0 < φd)
    (hZCP : E.ZeroCutoffProfit A φd) (hFE : E.FreeEntry A) :
    E.fe + ∫ φ in Ioi φd, E.labour φ (E.demand A (E.price φ)) * E.g φ =
      E.σ * (E.fe + E.fd * (1 - E.G φd)) := by
  have h : ∫ φ in Ioi φd, E.labour φ (E.demand A (E.price φ)) * E.g φ =
      ∫ φ in Ioi φd, (E.fd * E.g φ + (E.σ - 1) * E.B A * (φ ^ (E.σ - 1) * E.g φ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun φ hφ => by
      rw [E.labour_at_price (hφd.trans hφ)]; ring
  rw [h, integral_add ((E.integrable_g' hφd.le).const_mul _)
    ((E.integrable_moment' hφd.le).const_mul _), integral_const_mul, integral_const_mul,
    mul_assoc, E.B_mul_moment hA hφd hZCP hFE, E.integral_Ioi_g hφd.le]
  ring

theorem one_sub_G_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - E.G x := by
  rw [← E.integral_Ioi_g hx]
  exact setIntegral_nonneg measurableSet_Ioi fun φ hφ =>
    E.density.nonneg φ (lt_of_le_of_lt hx hφ)

/-- Where `J` is positive, a positive mass of productivities lies above. -/
theorem one_sub_G_pos {x : ℝ} (hx : 0 < x) (hJ : 0 < E.J x) : 0 < 1 - E.G x := by
  refine lt_of_le_of_ne (E.one_sub_G_nonneg hx.le) fun h0 => hJ.ne' ?_
  rw [← E.integral_Ioi_g hx.le] at h0
  have hae : 0 ≤ᵐ[volume.restrict (Ioi x)] E.g :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun φ hφ =>
      E.density.nonneg φ (hx.trans hφ))
  have hg := (integral_eq_zero_iff_of_nonneg_ae hae (E.integrable_g' hx.le)).1 h0.symm
  unfold J
  rw [integral_eq_zero_of_ae]
  filter_upwards [hg] with φ hφ
  simp [hφ]

/-- **Theorem 5a.** An equilibrium exists and is unique. -/
theorem exists_unique_equilibrium :
    ∃ A φd Me : ℝ, E.IsEquilibrium A φd Me ∧
      ∀ A' φd' Me' : ℝ, E.IsEquilibrium A' φd' Me' → A' = A ∧ φd' = φd ∧ Me' = Me := by
  obtain ⟨φd, ⟨hφd, hcut⟩, huniq⟩ := E.existsUnique_cutoff
  have hpow : 0 < φd ^ (E.σ - 1) := Real.rpow_pos_of_pos hφd _
  obtain ⟨A, hA, hBA⟩ := E.exists_B_eq (div_pos E.fd_pos hpow)
  have hZCP : E.ZeroCutoffProfit A φd := by
    unfold ZeroCutoffProfit
    rw [E.maxProfit_eq hA hφd, hBA]
    field_simp
    ring
  have hFE : E.FreeEntry A := by
    unfold FreeEntry
    rw [E.integral_maxProfit hA hφd hZCP, hcut]
  have hD : 0 < E.σ * (E.fe + E.fd * (1 - E.G φd)) :=
    mul_pos E.σ_pos (add_pos_of_pos_of_nonneg E.fe_pos
      (mul_nonneg E.fd_pos.le (E.one_sub_G_nonneg hφd.le)))
  have hlab := E.labour_per_entrant hA hφd hZCP hFE
  refine ⟨A, φd, E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd))), ⟨hA, hφd, hZCP, hFE, ?_⟩, ?_⟩
  · unfold LabourMarketClearing
    rw [hlab, div_mul_cancel₀ _ hD.ne']
  · rintro A' φd' Me' ⟨hA', hφd', hZCP', hFE', hLMC'⟩
    obtain rfl : φd' = φd := huniq φd' ⟨hφd', E.fd_mul_J_eq_fe hA' hφd' hZCP' hFE'⟩
    refine ⟨E.B_injective ?_, rfl, ?_⟩
    · exact mul_right_cancel₀ hpow.ne'
        ((E.B_mul_cutoff hA' hφd' hZCP').trans (E.B_mul_cutoff hA hφd hZCP).symm)
    · unfold LabourMarketClearing at hLMC'
      rw [E.labour_per_entrant hA' hφd' hZCP' hFE'] at hLMC'
      rw [eq_div_iff hD.ne', hLMC']

/-- **Theorem 5b.** In equilibrium, `Me = L / (σ (fe + fd (1 - G(φd))))`, which is positive, and
`M = (1 - G(φd)) Me`, which is also positive. -/
theorem equilibrium_masses {A φd Me : ℝ} (h : E.IsEquilibrium A φd Me) :
    Me = E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd))) ∧
    0 < Me ∧
    E.massOfFirms φd Me = (1 - E.G φd) * Me ∧
    0 < E.massOfFirms φd Me := by
  obtain ⟨hA, hφd, hZCP, hFE, hLMC⟩ := h
  have hJ : 0 < E.J φd := by
    have h1 := E.fd_mul_J_eq_fe hA hφd hZCP hFE
    exact pos_of_mul_pos_right (h1 ▸ E.fe_pos) E.fd_pos.le
  have hG := E.one_sub_G_pos hφd hJ
  have hD : 0 < E.σ * (E.fe + E.fd * (1 - E.G φd)) :=
    mul_pos E.σ_pos (add_pos E.fe_pos (mul_pos E.fd_pos hG))
  unfold LabourMarketClearing at hLMC
  rw [E.labour_per_entrant hA hφd hZCP hFE] at hLMC
  have hMe : Me = E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd))) := by
    rw [eq_div_iff hD.ne', hLMC]
  have hMe0 : 0 < Me := hMe ▸ div_pos E.L_pos hD
  have hM : E.massOfFirms φd Me = (1 - E.G φd) * Me := by
    unfold massOfFirms
    rw [E.integral_Ioi_g hφd.le, mul_comm]
  exact ⟨hMe, hMe0, hM, hM ▸ mul_pos hG hMe0⟩

end Economy

end Melitz
