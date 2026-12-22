import Melitz.T5_Equilibrium

/-! # Theorem 8: the open economy -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- `J` is nonincreasing on `(0,∞)`. -/
theorem J_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : E.J y ≤ E.J x := by
  have hs := E.s_pos
  have hy : 0 < y := hx.trans_le hxy
  have hnonneg : ∀ φ ∈ Ioi x, 0 ≤ ((φ / x) ^ (E.σ - 1) - 1) * E.g φ := fun φ hφ => by
    have hφ' : x < φ := hφ
    refine mul_nonneg ?_ (E.density.nonneg φ (hx.trans hφ'))
    have : 1 ≤ φ / x := by rw [le_div_iff₀ hx]; linarith
    linarith [Real.one_le_rpow this hs.le]
  calc E.J y ≤ ∫ φ in Ioi y, ((φ / x) ^ (E.σ - 1) - 1) * E.g φ := by
        refine setIntegral_mono_on (E.J_integrable hy)
          ((E.J_integrable hx).mono_set (Ioi_subset_Ioi hxy)) measurableSet_Ioi fun φ hφ => ?_
        have hφ0 : 0 < φ := hy.trans hφ
        refine mul_le_mul_of_nonneg_right ?_ (E.density.nonneg φ hφ0)
        have : φ / y ≤ φ / x := div_le_div_of_nonneg_left hφ0.le hx hxy
        linarith [Real.rpow_le_rpow (by positivity) this hs.le]
    _ ≤ E.J x := by
        refine setIntegral_mono_set (E.J_integrable hx) ?_ (ae_of_all _ (Ioi_subset_Ioi hxy))
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnonneg)

/-- Integrands of the form `max(b φ^(σ-1) - f, 0) g(φ)` are integrable. -/
theorem integrable_posPart (b f : ℝ) :
    IntegrableOn (fun φ => max (b * φ ^ (E.σ - 1) - f) 0 * E.g φ) (Ioi 0) := by
  have h : IntegrableOn (fun φ => b * (φ ^ (E.σ - 1) * E.g φ) - f * E.g φ) (Ioi 0) :=
    (E.density.integrable_moment.const_mul b).sub (E.integrable_g.const_mul f)
  refine (integrableOn_congr_fun (fun φ hφ => ?_) measurableSet_Ioi).2 h.pos_part
  rw [max_mul_of_nonneg _ _ (E.density.nonneg φ hφ), zero_mul]
  congr 1
  ring

end Economy

namespace OpenEconomy

variable (E : OpenEconomy)

theorem τ_pos : 0 < E.τ := lt_of_lt_of_le one_pos E.one_le_τ

theorem n_pos : (0 : ℝ) < E.n := by
  have := E.one_le_n
  exact_mod_cast (by omega : 0 < E.n)

/-- `B τ^(1-σ)`: the coefficient of export profit. -/
noncomputable def Bx (A : ℝ) : ℝ := E.B A / E.τ ^ (E.σ - 1)

theorem Bx_pos {A : ℝ} (hA : 0 < A) : 0 < E.Bx A :=
  div_pos (E.B_pos hA) (Real.rpow_pos_of_pos E.τ_pos _)

/-- Maximized export profit is `B τ^(1-σ) φ^(σ-1) - fx`. The marginal cost is `τ/φ`. -/
theorem maxExportProfit_eq {A φ : ℝ} (hA : 0 < A) (hφ : 0 < φ) :
    E.maxExportProfit A φ = E.Bx A * φ ^ (E.σ - 1) - E.fx := by
  have hs := E.s_pos
  have hσ := E.σ_pos
  have hτ := E.τ_pos
  have hLA : 0 < E.L * A := mul_pos E.L_pos hA
  have hc : 0 < E.τ / φ := div_pos hτ hφ
  have hprof : ∀ p, E.exportProfit A φ p =
      E.L * A * (p ^ (-E.σ) * (p - E.τ / φ)) - E.fx := fun p => by
    unfold exportProfit exportLabour Economy.demand; ring
  have hP : 0 < E.σ * (E.τ / φ) / (E.σ - 1) := by positivity
  have hsup : E.maxExportProfit A φ = E.exportProfit A φ (E.σ * (E.τ / φ) / (E.σ - 1)) := by
    refine iSup_eq_of_max hP fun p hp hne => ?_
    rw [hprof, hprof]
    have := mul_lt_mul_of_pos_left (markup_strict E.one_lt_σ hc hp hne) hLA
    linarith
  rw [hsup, hprof, markup_value E.one_lt_σ hc, show 1 - E.σ = -(E.σ - 1) by ring,
    Real.rpow_neg hc.le, Real.div_rpow hτ.le hφ.le, inv_div]
  unfold Bx Economy.B
  ring

/-- Zero export profit in closed form. -/
theorem Bx_mul_cutoff {A φx : ℝ} (hA : 0 < A) (hφx : 0 < φx) (h : E.maxExportProfit A φx = 0) :
    E.Bx A * φx ^ (E.σ - 1) = E.fx := by
  rw [E.maxExportProfit_eq hA hφx] at h
  linarith

/-- The ratio `φx/φd` implied by the two zero-profit conditions. -/
noncomputable def cutoffRatio : ℝ := E.τ * (E.fx / E.fd) ^ (1 / (E.σ - 1))

theorem cutoffRatio_pos : 0 < E.cutoffRatio :=
  mul_pos E.τ_pos (Real.rpow_pos_of_pos (div_pos E.fx_pos E.fd_pos) _)

theorem cutoffRatio_rpow : E.cutoffRatio ^ (E.σ - 1) = E.τ ^ (E.σ - 1) * (E.fx / E.fd) := by
  have h := div_pos E.fx_pos E.fd_pos
  unfold cutoffRatio
  rw [Real.mul_rpow E.τ_pos.le (Real.rpow_nonneg h.le _), ← Real.rpow_mul h.le,
    one_div_mul_cancel E.s_pos.ne', Real.rpow_one]

theorem one_lt_cutoffRatio : 1 < E.cutoffRatio := by
  have h : 1 < E.cutoffRatio ^ (E.σ - 1) := by
    rw [E.cutoffRatio_rpow, ← mul_div_assoc, lt_div_iff₀ E.fd_pos, one_mul]
    exact E.selection
  by_contra hle
  exact absurd h (not_lt.2 (Real.rpow_le_one E.cutoffRatio_pos.le (not_lt.1 hle) E.s_pos.le))

/-- Given zero domestic profit at `φd`, zero export profit at `φx` means `φx = ratio * φd`. -/
theorem zeroExportProfit_iff {A φd φx : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hφx : 0 < φx)
    (hZCP : E.ZeroCutoffProfit A φd) :
    E.maxExportProfit A φx = 0 ↔ φx = E.cutoffRatio * φd := by
  have hB := E.B_pos hA
  have hfd := E.fd_pos
  have hτ : 0 < E.τ ^ (E.σ - 1) := Real.rpow_pos_of_pos E.τ_pos _
  have hd : 0 < φd ^ (E.σ - 1) := Real.rpow_pos_of_pos hφd _
  have h1 : E.Bx A * (E.cutoffRatio * φd) ^ (E.σ - 1) = E.fx := by
    rw [Real.mul_rpow E.cutoffRatio_pos.le hφd.le, E.cutoffRatio_rpow,
      ← E.B_mul_cutoff hA hφd hZCP]
    unfold Bx
    field_simp
  rw [E.maxExportProfit_eq hA hφx, sub_eq_zero]
  constructor
  · intro h
    have h2 := mul_left_cancel₀ (E.Bx_pos hA).ne' (h.trans h1.symm)
    exact (Real.rpow_left_inj hφx.le (mul_pos E.cutoffRatio_pos hφd).le E.s_pos.ne').1 h2
  · rintro rfl
    exact h1

/-- Export profit is nonnegative exactly above the export cutoff. -/
theorem exports_iff {A φx φ : ℝ} (hA : 0 < A) (hφx : 0 < φx) (hφ : 0 < φ)
    (h : E.maxExportProfit A φx = 0) : 0 ≤ E.maxExportProfit A φ ↔ φx ≤ φ := by
  rw [E.maxExportProfit_eq hA hφ, ← E.Bx_mul_cutoff hA hφx h, sub_nonneg,
    mul_le_mul_iff_right₀ (E.Bx_pos hA), Real.rpow_le_rpow_iff hφx.le hφ.le E.s_pos]

/-- When exporters are above the domestic cutoff, the value of a firm is the sum of its
domestic and export values. -/
theorem max_totalProfit {A φd φx φ : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hφx : 0 < φx)
    (hlt : φd < φx) (hZCP : E.ZeroCutoffProfit A φd) (hX : E.maxExportProfit A φx = 0)
    (hφ : 0 < φ) :
    max (E.totalProfit A φ) 0 =
      max (E.maxProfit A φ) 0 + E.n * max (E.maxExportProfit A φ) 0 := by
  unfold totalProfit
  have hn := E.n_pos
  rcases le_or_gt φd φ with h | h
  · have h1 := (E.produces_iff hA hφd hφ hZCP).2 h
    rw [max_eq_left h1, max_eq_left]
    exact add_nonneg h1 (mul_nonneg hn.le (le_max_right _ _))
  · have h1 : E.maxProfit A φ < 0 :=
      not_le.1 fun h' => not_le.2 h ((E.produces_iff hA hφd hφ hZCP).1 h')
    have h2 : E.maxExportProfit A φ < 0 :=
      not_le.1 fun h' => not_le.2 (h.trans hlt) ((E.exports_iff hA hφx hφ hX).1 h')
    rw [max_eq_right h2.le, mul_zero, add_zero, add_zero]

/-- The expected value of entry in the open economy is `fd J(φd) + n fx J(φx)`. -/
theorem integral_totalProfit {A φd φx : ℝ} (hA : 0 < A) (hφd : 0 < φd) (hφx : 0 < φx)
    (hlt : φd < φx) (hZCP : E.ZeroCutoffProfit A φd) (hX : E.maxExportProfit A φx = 0) :
    ∫ φ in Ioi 0, max (E.totalProfit A φ) 0 * E.g φ =
      E.fd * E.J φd + E.n * E.fx * E.J φx := by
  have h : ∫ φ in Ioi 0, max (E.totalProfit A φ) 0 * E.g φ =
      ∫ φ in Ioi 0, (max (E.B A * φ ^ (E.σ - 1) - E.fd) 0 * E.g φ
        + E.n * (max (E.Bx A * φ ^ (E.σ - 1) - E.fx) 0 * E.g φ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun φ hφ => by
      rw [E.max_totalProfit hA hφd hφx hlt hZCP hX hφ, E.maxProfit_eq hA hφ,
        E.maxExportProfit_eq hA hφ]
      ring
  rw [h, integral_add (E.integrable_posPart _ _) ((E.integrable_posPart _ _).const_mul _),
    integral_const_mul,
    E.integral_posPart (E.B_pos hA) hφd (E.B_mul_cutoff hA hφd hZCP),
    E.integral_posPart (E.Bx_pos hA) hφx (E.Bx_mul_cutoff hA hφx hX)]
  ring

/-- **Theorem 8a.** `φx = τ (fx/fd)^(1/(σ-1)) φd`. -/
theorem exportCutoff_eq {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    φx = E.τ * (E.fx / E.fd) ^ (1 / (E.σ - 1)) * φd := by
  exact (E.zeroExportProfit_iff h.A_pos h.φd_pos h.φx_pos h.zeroCutoffProfit).1
    h.zeroExportProfit

/-- `φd < φx`, stated before Theorem 8e because Theorem 8b uses it. -/
theorem cutoff_lt_aux {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) : φd < φx := by
  rw [E.exportCutoff_eq h]
  exact lt_mul_of_one_lt_left h.φd_pos E.one_lt_cutoffRatio

/-- **Theorem 8b.** `fd J(φd) + n fx J(φx) = fe`. -/
theorem open_cutoff_equation {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    E.fd * E.J φd + E.n * E.fx * E.J φx = E.fe := by
  rw [← E.integral_totalProfit h.A_pos h.φd_pos h.φx_pos (E.cutoff_lt_aux h) h.zeroCutoffProfit
    h.zeroExportProfit]
  exact h.freeEntry

/-- **Theorem 8c.** Exactly one `φd > 0` solves the open-economy cutoff equation, with `φx`
replaced by its expression from 8a. -/
theorem existsUnique_open_cutoff :
    ∃! φd : ℝ, 0 < φd ∧
      E.fd * E.J φd
        + E.n * E.fx * E.J (E.τ * (E.fx / E.fd) ^ (1 / (E.σ - 1)) * φd) = E.fe := by
  have hf := E.fd_pos
  have hnf : 0 < E.n * E.fx := mul_pos E.n_pos E.fx_pos
  have hc : 0 < E.cutoffRatio := E.cutoffRatio_pos
  change ∃! φd : ℝ, 0 < φd ∧ E.fd * E.J φd + E.n * E.fx * E.J (E.cutoffRatio * φd) = E.fe
  have hmaps : MapsTo (fun x => E.cutoffRatio * x) (Ioi 0) (Ioi 0) := fun x hx => mul_pos hc hx
  refine existsUnique_of_decreasing
    (H := fun x => E.fd * E.J x + E.n * E.fx * E.J (E.cutoffRatio * x)) E.fe_pos ?_ ?_ ?_ ?_
  · exact (continuousOn_const.mul E.J_continuousOn).add
      (continuousOn_const.mul (E.J_continuousOn.comp (by fun_prop) hmaps))
  · refine tendsto_atTop_mono' _ ?_ (E.J_tendsto_atTop.const_mul_atTop hf)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact le_add_of_nonneg_right (mul_nonneg hnf.le (E.J_nonneg (hmaps hx)))
  · have h1 := E.J_tendsto_zero.const_mul E.fd
    have h2 := (E.J_tendsto_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul (E.n * E.fx)
    simpa using h1.add h2
  · intro x y hx hxy hH
    have hcx : 0 < E.cutoffRatio * x := mul_pos hc hx
    have hcxy : E.cutoffRatio * x < E.cutoffRatio * y := mul_lt_mul_of_pos_left hxy hc
    have a1 := mul_le_mul_of_nonneg_left (E.J_antitone hx hxy.le) hf.le
    have a2 := mul_le_mul_of_nonneg_left (E.J_antitone hcx hcxy.le) hnf.le
    rcases (E.J_nonneg hx).lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left (E.J_strictly_decreasing hx hxy h) hf
      linarith
    · have h' : 0 < E.J (E.cutoffRatio * x) := by
        simp only [← h, mul_zero, zero_add] at hH
        exact pos_of_mul_pos_right hH hnf.le
      have := mul_lt_mul_of_pos_left (E.J_strictly_decreasing hcx hcxy h') hnf
      linarith

/-- **Theorem 8d.** The open-economy conditions themselves have exactly one solution. -/
theorem exists_unique_open_solution :
    ∃ A φd φx : ℝ, E.IsOpenSolution A φd φx ∧
      ∀ A' φd' φx' : ℝ, E.IsOpenSolution A' φd' φx' → A' = A ∧ φd' = φd ∧ φx' = φx := by
  obtain ⟨φd, ⟨hφd, hcut⟩, huniq⟩ := E.existsUnique_open_cutoff
  have hpow : 0 < φd ^ (E.σ - 1) := Real.rpow_pos_of_pos hφd _
  obtain ⟨A, hA, hBA⟩ := E.exists_B_eq (div_pos E.fd_pos hpow)
  have hZCP : E.ZeroCutoffProfit A φd := by
    unfold Economy.ZeroCutoffProfit
    rw [E.maxProfit_eq hA hφd, hBA]
    field_simp
    ring
  have hφx : 0 < E.cutoffRatio * φd := mul_pos E.cutoffRatio_pos hφd
  have hX := (E.zeroExportProfit_iff hA hφd hφx hZCP).2 rfl
  have hlt : φd < E.cutoffRatio * φd := lt_mul_of_one_lt_left hφd E.one_lt_cutoffRatio
  refine ⟨A, φd, E.cutoffRatio * φd, ⟨hA, hφd, hφx, hZCP, hX, ?_⟩, fun A' φd' φx' h' => ?_⟩
  · unfold OpenFreeEntry
    rw [E.integral_totalProfit hA hφd hφx hlt hZCP hX]
    exact hcut
  · have hx' := E.exportCutoff_eq h'
    have hcut' := E.open_cutoff_equation h'
    rw [hx'] at hcut'
    obtain rfl : φd' = φd := huniq φd' ⟨h'.φd_pos, hcut'⟩
    refine ⟨E.B_injective ?_, rfl, hx'⟩
    exact mul_right_cancel₀ hpow.ne'
      ((E.B_mul_cutoff h'.A_pos hφd h'.zeroCutoffProfit).trans (E.B_mul_cutoff hA hφd hZCP).symm)

/-- **Theorem 8e.** Exporters are more productive than the marginal producer: `φx > φd`. -/
theorem domesticCutoff_lt_exportCutoff {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    φd < φx := by
  exact E.cutoff_lt_aux h

/-- **Theorem 8f.** The open cutoff `φd` is at least the autarky cutoff `φa`, and strictly higher
exactly when `J(φx) > 0`. -/
theorem autarky_comparison {A φd φx Aa φa : ℝ} (h : E.IsOpenSolution A φd φx)
    (hAa : 0 < Aa) (hφa : 0 < φa)
    (hZCP : E.ZeroCutoffProfit Aa φa) (hFE : E.FreeEntry Aa) :
    φa ≤ φd ∧ (φa < φd ↔ 0 < E.J φx) := by
  have hf := E.fd_pos
  have hnf : 0 < E.n * E.fx := mul_pos E.n_pos E.fx_pos
  have ha := E.fd_mul_J_eq_fe hAa hφa hZCP hFE
  have ho := E.open_cutoff_equation h
  have hJa : 0 < E.J φa := pos_of_mul_pos_right (ha ▸ E.fe_pos) hf.le
  have hJx := E.J_nonneg h.φx_pos
  have hle : E.J φd ≤ E.J φa := by
    refine le_of_mul_le_mul_left ?_ hf
    linarith [mul_nonneg hnf.le hJx]
  have hφ : φa ≤ φd := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    exact absurd (E.J_strictly_decreasing h.φd_pos hlt'
      (hJa.trans_le (E.J_antitone h.φd_pos hlt'.le))) (not_lt.2 hle)
  refine ⟨hφ, fun hlt => ?_, fun hpos => lt_of_le_of_ne hφ ?_⟩
  · have h1 := mul_lt_mul_of_pos_left (E.J_strictly_decreasing hφa hlt hJa) hf
    exact pos_of_mul_pos_right (show 0 < E.n * E.fx * E.J φx by linarith) hnf.le
  · rintro rfl
    linarith [mul_pos hnf hpos]

/-- **Theorem 8, supplement (selection).** In the open economy total profit is zero at `φd`. A firm
can at least break even overall exactly when `φ ≥ φd`, and in each export market exactly when
`φ ≥ φx`. -/
theorem open_selection {A φd φx φ : ℝ} (h : E.IsOpenSolution A φd φx) (hφ : 0 < φ) :
    E.totalProfit A φd = 0 ∧
    (0 ≤ E.totalProfit A φ ↔ φd ≤ φ) ∧ (0 ≤ E.maxExportProfit A φ ↔ φx ≤ φ) := by
  have hlt := E.cutoff_lt_aux h
  obtain ⟨hA, hφd, hφx, hZCP, hX, -⟩ := h
  have hexp := fun {ψ : ℝ} (hψ : 0 < ψ) => E.exports_iff hA hφx hψ hX
  have hneg : ∀ ψ, 0 < ψ → ψ < φx → max (E.maxExportProfit A ψ) 0 = 0 := fun ψ hψ hψx =>
    max_eq_right (not_le.1 fun h' => not_le.2 hψx ((hexp hψ).1 h')).le
  refine ⟨?_, ⟨fun h0 => ?_, fun hle => ?_⟩, hexp hφ⟩
  · have hZ : E.maxProfit A φd = 0 := hZCP
    unfold totalProfit
    rw [hneg φd hφd hlt, hZ, mul_zero, add_zero]
  · by_contra hlt'
    have hφd' := not_le.1 hlt'
    unfold totalProfit at h0
    rw [hneg φ hφ (hφd'.trans hlt), mul_zero, add_zero] at h0
    exact hlt' ((E.produces_iff hA hφd hφ hZCP).1 h0)
  · exact add_nonneg ((E.produces_iff hA hφd hφ hZCP).2 hle)
      (mul_nonneg E.n_pos.le (le_max_right _ _))

end OpenEconomy

end Melitz
