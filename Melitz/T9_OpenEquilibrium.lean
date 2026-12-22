import Melitz.OpenDefinitions
import Melitz.T8_OpenEconomy

/-! # Theorem 9: closing the open economy -/

open MeasureTheory Set

namespace Melitz

namespace Economy

variable (E : Economy)

/-- If `b x^(σ-1) = f`, then `b ∫_{φ > x} φ^(σ-1) g = f J(x) + f (1 - G(x))`. -/
theorem mul_moment_eq {b f x : ℝ} (hx : 0 < x) (h : b * x ^ (E.σ - 1) = f) :
    b * ∫ φ in Ioi x, φ ^ (E.σ - 1) * E.g φ = f * E.J x + f * (1 - E.G x) := by
  have hxs : 0 < x ^ (E.σ - 1) := Real.rpow_pos_of_pos hx _
  rw [E.J_eq hx, E.integral_Ioi_g hx.le, ← h]
  field_simp
  ring

/-- A positive mass of productivities lies above `x` exactly when `J(x) > 0`. -/
theorem one_sub_G_pos_iff {x : ℝ} (hx : 0 < x) : 0 < 1 - E.G x ↔ 0 < E.J x := by
  refine ⟨fun hG => ?_, E.one_sub_G_pos hx⟩
  refine lt_of_le_of_ne (E.J_nonneg hx) fun h0 => hG.ne' ?_
  have hfac : ∀ φ ∈ Ioi x, 0 < (φ / x) ^ (E.σ - 1) - 1 := fun φ hφ =>
    sub_pos.2 (Real.one_lt_rpow ((one_lt_div hx).2 hφ) E.s_pos)
  have hnn : ∀ φ ∈ Ioi x, 0 ≤ ((φ / x) ^ (E.σ - 1) - 1) * E.g φ := fun φ hφ =>
    mul_nonneg (hfac φ hφ).le (E.density.nonneg φ (hx.trans hφ))
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn) (E.J_integrable hx)).1 h0.symm
  rw [← E.integral_Ioi_g hx.le]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with φ h1 h2
  exact (mul_eq_zero.1 h1).resolve_left (hfac φ h2).ne'

end Economy

namespace OpenEconomy

variable (E : OpenEconomy)

theorem exportPrice_eq {φ : ℝ} : E.exportPrice φ = E.σ * (E.τ / φ) / (E.σ - 1) := by
  unfold exportPrice Economy.price
  field_simp

theorem exportPrice_pos {φ : ℝ} (hφ : 0 < φ) : 0 < E.exportPrice φ := by
  have := E.s_pos; have := E.σ_pos; have := E.τ_pos
  rw [E.exportPrice_eq]
  positivity

theorem exportProfit_eq (A φ p : ℝ) :
    E.exportProfit A φ p = E.L * A * (p ^ (-E.σ) * (p - E.τ / φ)) - E.fx := by
  unfold exportProfit exportLabour Economy.demand; ring

/-- Variable export profit at the optimal export price is `B τ^(1-σ) φ^(σ-1)`. -/
theorem variable_exportProfit {A φ : ℝ} (hφ : 0 < φ) :
    E.L * A * (E.exportPrice φ ^ (-E.σ) * (E.exportPrice φ - E.τ / φ)) =
      E.Bx A * φ ^ (E.σ - 1) := by
  have hc : 0 < E.τ / φ := div_pos E.τ_pos hφ
  rw [E.exportPrice_eq, markup_value E.one_lt_σ hc, show 1 - E.σ = -(E.σ - 1) by ring,
    Real.rpow_neg hc.le, Real.div_rpow E.τ_pos.le hφ.le, inv_div]
  unfold Bx Economy.B
  ring

/-- Labour an exporter uses per foreign country: `fx + (σ-1) B τ^(1-σ) φ^(σ-1)`. -/
theorem exportLabour_at_price {A φ : ℝ} (hφ : 0 < φ) :
    E.exportLabour φ (E.demand A (E.exportPrice φ)) =
      E.fx + (E.σ - 1) * (E.Bx A * φ ^ (E.σ - 1)) := by
  have hs := E.s_pos
  have h : E.exportPrice φ - E.τ / φ = E.τ / φ / (E.σ - 1) := by
    rw [E.exportPrice_eq]; field_simp; ring
  rw [← E.variable_exportProfit hφ, h]
  unfold exportLabour Economy.demand
  field_simp

/-- Variable profit per entrant is `fe + fd (1 - G(φd)) + n fx (1 - G(φx))`. -/
theorem open_moments {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    E.B A * (∫ φ in Ioi φd, φ ^ (E.σ - 1) * E.g φ)
      + E.n * (E.Bx A * ∫ φ in Ioi φx, φ ^ (E.σ - 1) * E.g φ) =
      E.fe + E.fd * (1 - E.G φd) + E.n * E.fx * (1 - E.G φx) := by
  rw [E.mul_moment_eq h.φd_pos (E.B_mul_cutoff h.A_pos h.φd_pos h.zeroCutoffProfit),
    E.mul_moment_eq h.φx_pos (E.Bx_mul_cutoff h.A_pos h.φx_pos h.zeroExportProfit),
    ← E.open_cutoff_equation h]
  ring

/-- Labour per entrant is `σ (fe + fd (1 - G(φd)) + n fx (1 - G(φx)))`. -/
theorem open_labour_per_entrant {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    E.fe + (∫ φ in Ioi φd, E.labour φ (E.demand A (E.price φ)) * E.g φ)
      + E.n * (∫ φ in Ioi φx, E.exportLabour φ (E.demand A (E.exportPrice φ)) * E.g φ) =
      E.σ * (E.fe + E.fd * (1 - E.G φd) + E.n * E.fx * (1 - E.G φx)) := by
  have hd := h.φd_pos
  have hx := h.φx_pos
  have h1 : ∫ φ in Ioi φd, E.labour φ (E.demand A (E.price φ)) * E.g φ =
      ∫ φ in Ioi φd, (E.fd * E.g φ + (E.σ - 1) * E.B A * (φ ^ (E.σ - 1) * E.g φ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun φ hφ => by
      rw [E.labour_at_price (hd.trans hφ)]; ring
  have h2 : ∫ φ in Ioi φx, E.exportLabour φ (E.demand A (E.exportPrice φ)) * E.g φ =
      ∫ φ in Ioi φx, (E.fx * E.g φ + (E.σ - 1) * E.Bx A * (φ ^ (E.σ - 1) * E.g φ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun φ hφ => by
      rw [E.exportLabour_at_price (hx.trans hφ)]; ring
  rw [h1, h2, integral_add ((E.integrable_g' hd.le).const_mul _)
      ((E.integrable_moment' hd.le).const_mul _),
    integral_add ((E.integrable_g' hx.le).const_mul _)
      ((E.integrable_moment' hx.le).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    E.integral_Ioi_g hd.le, E.integral_Ioi_g hx.le]
  linear_combination (E.σ - 1) * E.open_moments h

theorem open_denominator_pos {φd φx : ℝ} (hd : 0 < φd) (hx : 0 < φx) :
    0 < E.σ * (E.fe + E.fd * (1 - E.G φd) + E.n * E.fx * (1 - E.G φx)) :=
  mul_pos E.σ_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg E.fe_pos
    (mul_nonneg E.fd_pos.le (E.one_sub_G_nonneg hd.le)))
    (mul_nonneg (mul_pos E.n_pos E.fx_pos).le (E.one_sub_G_nonneg hx.le)))

/-- Given the firm-side conditions, labour market clearing is equivalent to the formula for
`Me`. -/
theorem openLabourMarketClearing_iff {A φd φx Me : ℝ} (h : E.IsOpenSolution A φd φx) :
    E.OpenLabourMarketClearing A φd φx Me ↔
      Me = E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd) + E.n * E.fx * (1 - E.G φx))) := by
  unfold OpenLabourMarketClearing
  rw [E.open_labour_per_entrant h, eq_div_iff (E.open_denominator_pos h.φd_pos h.φx_pos).ne']

/-- **Theorem 9a.** The price `τ σ/((σ-1)φ)` is the unique maximizer of export profit over
`p > 0`. -/
theorem export_pricing {A φ : ℝ} (hA : 0 < A) (hφ : 0 < φ) :
    0 < E.exportPrice φ ∧
    (∀ p, 0 < p → p ≠ E.exportPrice φ →
      E.exportProfit A φ p < E.exportProfit A φ (E.exportPrice φ)) ∧
    E.maxExportProfit A φ = E.exportProfit A φ (E.exportPrice φ) := by
  have hLA : 0 < E.L * A := mul_pos E.L_pos hA
  have hP := E.exportPrice_pos hφ
  have hmax : ∀ p, 0 < p → p ≠ E.exportPrice φ →
      E.exportProfit A φ p < E.exportProfit A φ (E.exportPrice φ) := by
    intro p hp hne
    rw [E.exportPrice_eq] at hne
    rw [E.exportProfit_eq, E.exportProfit_eq, E.exportPrice_eq]
    have := mul_lt_mul_of_pos_left
      (markup_strict E.one_lt_σ (div_pos E.τ_pos hφ) hp hne) hLA
    linarith
  exact ⟨hP, hmax, iSup_eq_of_max hP hmax⟩

/-- **Theorem 9b.** An open-economy equilibrium exists and is unique. -/
theorem exists_unique_open_equilibrium :
    ∃ A φd φx Me : ℝ, E.IsOpenEquilibrium A φd φx Me ∧
      ∀ A' φd' φx' Me' : ℝ, E.IsOpenEquilibrium A' φd' φx' Me' →
        A' = A ∧ φd' = φd ∧ φx' = φx ∧ Me' = Me := by
  obtain ⟨A, φd, φx, h, huniq⟩ := E.exists_unique_open_solution
  refine ⟨A, φd, φx, _, ⟨h, (E.openLabourMarketClearing_iff h).2 rfl⟩, ?_⟩
  rintro A' φd' φx' Me' ⟨h', hL'⟩
  obtain ⟨rfl, rfl, rfl⟩ := huniq A' φd' φx' h'
  exact ⟨rfl, rfl, rfl, (E.openLabourMarketClearing_iff h).1 hL'⟩

/-- **Theorem 9c.** In equilibrium,
`Me = L / (σ (fe + fd (1 - G(φd)) + n fx (1 - G(φx))))`, which is positive. -/
theorem open_mass_of_entrants {A φd φx Me : ℝ} (h : E.IsOpenEquilibrium A φd φx Me) :
    Me = E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd) + E.n * E.fx * (1 - E.G φx))) ∧
    0 < Me := by
  have hMe := (E.openLabourMarketClearing_iff h.firmSide).1 h.labourMarketClearing
  exact ⟨hMe, hMe ▸ div_pos E.L_pos
    (E.open_denominator_pos h.firmSide.φd_pos h.firmSide.φx_pos)⟩

/-- **Theorem 9d.** In equilibrium a positive mass `(1 - G(φd)) Me` of firms produces and a mass
`(1 - G(φx)) Me` exports. Some firms export exactly when `J(φx) > 0`. -/
theorem open_masses_of_firms {A φd φx Me : ℝ} (h : E.IsOpenEquilibrium A φd φx Me) :
    E.massOfFirms φd Me = (1 - E.G φd) * Me ∧
    0 < E.massOfFirms φd Me ∧
    E.massOfExporters φx Me = (1 - E.G φx) * Me ∧
    (0 < E.massOfExporters φx Me ↔ 0 < E.J φx) := by
  obtain ⟨-, hMe⟩ := E.open_mass_of_entrants h
  have hd := h.firmSide.φd_pos
  have hx := h.firmSide.φx_pos
  have hJd : 0 < E.J φd := by
    have h1 := E.open_cutoff_equation h.firmSide
    have h2 := E.J_antitone hd (E.domesticCutoff_lt_exportCutoff h.firmSide).le
    refine lt_of_le_of_ne (E.J_nonneg hd) fun h0 => E.fe_pos.ne ?_
    have h3 : E.J φx = 0 := le_antisymm (h0 ▸ h2) (E.J_nonneg hx)
    rw [← h1, ← h0, h3]
    ring
  have hM : E.massOfFirms φd Me = (1 - E.G φd) * Me := by
    unfold Economy.massOfFirms
    rw [E.integral_Ioi_g hd.le, mul_comm]
  have hMx : E.massOfExporters φx Me = (1 - E.G φx) * Me := by
    unfold massOfExporters
    rw [E.integral_Ioi_g hx.le, mul_comm]
  refine ⟨hM, hM ▸ mul_pos (E.one_sub_G_pos hd hJd) hMe, hMx, ?_⟩
  rw [hMx, mul_pos_iff_of_pos_right hMe, E.one_sub_G_pos_iff hx]

end OpenEconomy

end Melitz
