import Melitz.Lemmas

/-! # Theorem 3: properties of J -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- The tail integral of an integrable function is continuous on `[0,∞)`. -/
theorem tail_continuousOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    ContinuousOn (fun x => ∫ φ in Ioi x, f φ) (Ici 0) := by
  have hF : Integrable ((Ioi (0 : ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hc : Continuous fun x : ℝ => (∫ φ in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator f φ)
      - ∫ φ in (0 : ℝ)..x, (Ioi (0 : ℝ)).indicator f φ :=
    continuous_const.sub
      (intervalIntegral.continuous_primitive (fun _ _ => hF.intervalIntegrable) 0)
  refine hc.continuousOn.congr fun x hx => ?_
  have h1 : ∫ φ in Ioi x, f φ = ∫ φ in Ioi x, (Ioi (0 : ℝ)).indicator f φ :=
    setIntegral_congr_fun measurableSet_Ioi fun φ hφ =>
      (indicator_of_mem (mem_Ioi.2 (lt_of_le_of_lt (mem_Ici.1 hx) (mem_Ioi.1 hφ))) f).symm
  simp only
  rw [h1, ← intervalIntegral.integral_Ioi_sub_Ioi hF.integrableOn hx]
  ring

/-- The `(σ-1)`-th moment is strictly positive. -/
theorem moment_pos : 0 < ∫ φ in Ioi 0, φ ^ (E.σ - 1) * E.g φ := by
  have hnn : ∀ φ ∈ Ioi (0 : ℝ), 0 ≤ φ ^ (E.σ - 1) * E.g φ := fun φ hφ =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hφ) _) (E.density.nonneg φ hφ)
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi hnn) fun h0 => ?_
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn) E.density.integrable_moment).1 h0.symm
  have hg : E.g =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with φ h1 h2
    exact (mul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos h2 _).ne'
  have h1 := E.density.integral_eq_one
  rw [integral_congr_ae hg] at h1
  simp at h1

/-- **Theorem 3a.** `J` is continuous on `(0,∞)`. -/
theorem J_continuousOn : ContinuousOn E.J (Ioi 0) := by
  have hM := (tail_continuousOn E.density.integrable_moment).mono Ioi_subset_Ici_self
  have hT := (tail_continuousOn E.integrable_g).mono Ioi_subset_Ici_self
  have hp : ContinuousOn (fun x : ℝ => (x ^ (E.σ - 1))⁻¹) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).inv₀
      fun x hx => (Real.rpow_pos_of_pos hx _).ne'
  exact ((hp.mul hM).sub hT).congr fun x hx => E.J_eq hx

/-- **Theorem 3b.** `J(x) → ∞` as `x → 0+`. -/
theorem J_tendsto_atTop : Tendsto E.J (𝓝[>] 0) atTop := by
  have hM := ((tail_continuousOn E.density.integrable_moment) 0 self_mem_Ici).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hT := ((tail_continuousOn E.integrable_g) 0 self_mem_Ici).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hp : Tendsto (fun x : ℝ => (x ^ (E.σ - 1))⁻¹) (𝓝[>] 0) atTop := by
    refine (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 E.s_pos)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.rpow_neg (le_of_lt hx) _
  refine ((hp.atTop_mul_pos E.moment_pos hM).atTop_add hT.neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [E.J_eq hx]
  exact (sub_eq_add_neg _ _).symm

/-- **Theorem 3c.** `J(x) → 0` as `x → ∞`. -/
theorem J_tendsto_zero : Tendsto E.J atTop (𝓝 0) := by
  have hM : Tendsto (fun x : ℝ => ∫ φ in Ioi x, φ ^ (E.σ - 1) * E.g φ) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hT : Tendsto (fun x : ℝ => ∫ φ in Ioi x, E.g φ) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have h := ((tendsto_rpow_atTop E.s_pos).inv_tendsto_atTop.mul hM).sub hT
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (E.J_eq hx).symm

/-- **Theorem 3d.** `J` is strictly decreasing wherever it is positive: moving right from any
point `x` with `J(x) > 0` strictly lowers `J`. -/
theorem J_strictly_decreasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hJ : 0 < E.J x) :
    E.J y < E.J x := by
  have hy : 0 < y := hx.trans hxy
  have hs := E.s_pos
  set c := (x / y) ^ (E.σ - 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hy).2 hxy) hs
  have hnn : ∀ φ ∈ Ioi x, 0 ≤ ((φ / x) ^ (E.σ - 1) - 1) * E.g φ := fun φ hφ => by
    have hφ' : x < φ := hφ
    refine mul_nonneg ?_ (E.density.nonneg φ (hx.trans hφ'))
    linarith [Real.one_le_rpow ((one_le_div hx).2 hφ'.le) hs.le]
  have h1 : E.J y ≤ ∫ φ in Ioi y, c * (((φ / x) ^ (E.σ - 1) - 1) * E.g φ) := by
    refine setIntegral_mono_on (E.J_integrable hy)
      (((E.J_integrable hx).mono_set (Ioi_subset_Ioi hxy.le)).const_mul c)
      measurableSet_Ioi fun φ hφ => ?_
    have hφ0 : 0 < φ := hy.trans hφ
    have he : (φ / y) ^ (E.σ - 1) = c * (φ / x) ^ (E.σ - 1) := by
      rw [hc, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1.le) (E.density.nonneg φ hφ0)]
  have h2 : ∫ φ in Ioi y, ((φ / x) ^ (E.σ - 1) - 1) * E.g φ ≤ E.J x :=
    setIntegral_mono_set (E.J_integrable hx) (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (ae_of_all _ (Ioi_subset_Ioi hxy.le))
  rw [integral_const_mul] at h1
  calc E.J y ≤ c * E.J x := h1.trans (mul_le_mul_of_nonneg_left h2 hc0)
    _ < E.J x := mul_lt_of_lt_one_left hJ hc1

end Economy

end Melitz
