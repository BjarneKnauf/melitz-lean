import Melitz.T3_J

/-! # Theorem 7: Pareto productivity -/

open MeasureTheory Set Filter Topology

namespace Melitz

/-- On `φ > x ≥ φmin` the Pareto density times a power is a multiple of a power. -/
theorem pareto_moment_eqOn {k φmin x : ℝ} (s : ℝ) (hφmin : 0 < φmin) (hx : φmin ≤ x) :
    EqOn (fun φ => φ ^ s * paretoDensity k φmin φ)
      (fun φ => k * φmin ^ k * φ ^ (s - k - 1)) (Ioi x) := by
  intro φ hφ
  have hφ' : x < φ := hφ
  have h0 : 0 < φ := by linarith
  simp only [paretoDensity, ite_eq_left (hx.trans hφ'.le)]
  rw [show s - k - 1 = s + (-k - 1) by ring, Real.rpow_add h0]
  ring

theorem pareto_moment_integrableOn {k φmin x s : ℝ} (hs : s < k) (hφmin : 0 < φmin)
    (hx : φmin ≤ x) : IntegrableOn (fun φ => φ ^ s * paretoDensity k φmin φ) (Ioi x) :=
  (integrableOn_congr_fun (pareto_moment_eqOn s hφmin hx) measurableSet_Ioi).2
    ((integrableOn_Ioi_rpow_of_lt (by linarith) (hφmin.trans_le hx)).const_mul _)

/-- Truncated moments of the Pareto density. -/
theorem pareto_moment_integral {k φmin x s : ℝ} (hs : s < k) (hφmin : 0 < φmin)
    (hx : φmin ≤ x) : ∫ φ in Ioi x, φ ^ s * paretoDensity k φmin φ =
      x ^ s * ((φmin / x) ^ k * (k / (k - s))) := by
  have hx0 : 0 < x := hφmin.trans_le hx
  have h1 : k - s ≠ 0 := by linarith
  have h2 : s - k ≠ 0 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (pareto_moment_eqOn s hφmin hx),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx0,
    show s - k - 1 + 1 = s - k by ring, Real.rpow_sub hx0, Real.div_rpow hφmin.le hx0.le,
    show s - k = -(k - s) by ring, neg_div_neg_eq]
  have := (Real.rpow_pos_of_pos hx0 k).ne'
  field_simp

/-- The Pareto density vanishes below `φmin`, so integrals over `(0,∞)` reduce to `(φmin,∞)`. -/
theorem pareto_mul_eq_indicator (k φmin : ℝ) (f : ℝ → ℝ) :
    (fun φ => f φ * paretoDensity k φmin φ) =
      (Ici φmin).indicator (fun φ => f φ * paretoDensity k φmin φ) := by
  ext φ
  by_cases h : φmin ≤ φ
  · rw [indicator_of_mem (mem_Ici.2 h)]
  · rw [indicator_of_notMem (by simpa using h)]
    simp [paretoDensity, h]

theorem pareto_measurable (k φmin : ℝ) : Measurable (paretoDensity k φmin) := by
  unfold paretoDensity
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- **Theorem 7a.** The Pareto density with `k > σ-1` and `φmin > 0` satisfies every assumption
on `g`. -/
theorem pareto_isProductivityDensity {σ k φmin : ℝ} (hσ : 1 < σ) (hk : σ - 1 < k)
    (hφmin : 0 < φmin) : IsProductivityDensity σ (paretoDensity k φmin) := by
  have hk0 : 0 < k := by linarith
  refine ⟨pareto_measurable k φmin, fun φ hφ => ?_, ?_, ?_⟩
  · unfold paretoDensity
    split_ifs <;> positivity
  · have h := pareto_moment_integral (s := 0) hk0 hφmin le_rfl
    have hi := pareto_mul_eq_indicator k φmin (fun φ => φ ^ (0 : ℝ))
    have h0 : ∫ φ in Ioi 0, φ ^ (0 : ℝ) * paretoDensity k φmin φ = 1 := by
      rw [hi, setIntegral_indicator measurableSet_Ici,
        inter_eq_right.2 (Ici_subset_Ioi.2 hφmin), integral_Ici_eq_integral_Ioi, h]
      simp [hφmin.ne', hk0.ne']
    simpa using h0
  · rw [pareto_mul_eq_indicator k φmin (fun φ => φ ^ (σ - 1))]
    refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact pareto_moment_integrableOn hk hφmin le_rfl

namespace Economy

variable (E : Economy)

/-- **Theorem 7b.** With Pareto productivity, `J(x) = (φmin/x)^k (σ-1)/(k-σ+1)` for
`x ≥ φmin`. -/
theorem pareto_J {k φmin x : ℝ} (hk : E.σ - 1 < k) (hφmin : 0 < φmin)
    (hg : E.g = paretoDensity k φmin) (hx : φmin ≤ x) :
    E.J x = (φmin / x) ^ k * ((E.σ - 1) / (k - E.σ + 1)) := by
  have hs := E.s_pos
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < x := hφmin.trans_le hx
  have h0 := pareto_moment_integral (s := 0) hk0 hφmin hx
  simp only [Real.rpow_zero, one_mul, sub_zero, div_self hk0.ne', mul_one] at h0
  rw [E.J_eq hx0, hg, pareto_moment_integral hk hφmin hx, h0,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hx0 _).ne']
  have h1 : k - (E.σ - 1) ≠ 0 := by linarith
  have h2 : k - E.σ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 7c.** With Pareto productivity, `φd ≥ φmin` exactly when
`fe (k-σ+1) ≤ fd (σ-1)`. -/
theorem pareto_cutoff_ge_iff {k φmin φd : ℝ} (hk : E.σ - 1 < k) (hφmin : 0 < φmin)
    (hg : E.g = paretoDensity k φmin) (hφd : 0 < φd) (h : E.fd * E.J φd = E.fe) :
    φmin ≤ φd ↔ E.fe * (k - E.σ + 1) ≤ E.fd * (E.σ - 1) := by
  have hd : 0 < k - E.σ + 1 := by linarith
  have hfd := E.fd_pos
  have hJm : E.J φmin * (k - E.σ + 1) = E.σ - 1 := by
    rw [E.pareto_J hk hφmin hg le_rfl, div_self hφmin.ne', Real.one_rpow, one_mul,
      div_mul_cancel₀ _ hd.ne']
  have hJd : 0 < E.J φd := by
    have := E.fe_pos
    rw [← h] at this
    exact (mul_pos_iff_of_pos_left hfd).1 this
  have hJm0 : 0 < E.J φmin := by
    have := E.s_pos
    rw [← hJm] at this
    exact (mul_pos_iff_of_pos_right hd).1 this
  rw [← h, ← hJm, mul_assoc, mul_le_mul_iff_right₀ hfd, mul_le_mul_iff_left₀ hd]
  constructor
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (E.J_strictly_decreasing hφmin hlt hJm0).le
  · intro hle
    by_contra hlt
    exact absurd (E.J_strictly_decreasing hφd (not_le.1 hlt) hJd) (not_lt.2 hle)

/-- **Theorem 7d.** In that case `φd = φmin (fd (σ-1) / (fe (k-σ+1)))^(1/k)`. -/
theorem pareto_cutoff_eq {k φmin φd : ℝ} (hk : E.σ - 1 < k) (hφmin : 0 < φmin)
    (hg : E.g = paretoDensity k φmin) (hφd : 0 < φd) (h : E.fd * E.J φd = E.fe)
    (hcond : E.fe * (k - E.σ + 1) ≤ E.fd * (E.σ - 1)) :
    φd = φmin * (E.fd * (E.σ - 1) / (E.fe * (k - E.σ + 1))) ^ (1 / k) := by
  have hs := E.s_pos
  have hk0 : 0 < k := by linarith
  have hd : 0 < k - E.σ + 1 := by linarith
  have hfd := E.fd_pos
  have hfe := E.fe_pos
  have hle := (E.pareto_cutoff_ge_iff hk hφmin hg hφd h).2 hcond
  rw [E.pareto_J hk hφmin hg hle] at h
  have hr : 0 < φmin / φd := by positivity
  have hX : E.fd * (E.σ - 1) / (E.fe * (k - E.σ + 1)) = (φd / φmin) ^ k := by
    have hp := Real.rpow_pos_of_pos hr k
    rw [← inv_div φmin φd, Real.inv_rpow hr.le, ← h]
    field_simp
  rw [hX, one_div, Real.rpow_rpow_inv (by positivity) hk0.ne']
  field_simp

end Economy

end Melitz
