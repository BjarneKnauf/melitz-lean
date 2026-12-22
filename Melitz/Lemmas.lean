import Melitz.Definitions

/-! # Auxiliary lemmas shared by several theorems -/

open MeasureTheory Set Filter Topology

namespace Melitz

/-- Constant-elasticity pricing at marginal cost `c`: the markup price strictly beats any other. -/
theorem markup_strict {σ c p : ℝ} (hσ : 1 < σ) (hc : 0 < c) (hp : 0 < p)
    (hne : p ≠ σ * c / (σ - 1)) :
    p ^ (-σ) * (p - c) <
      (σ * c / (σ - 1)) ^ (-σ) * (σ * c / (σ - 1) - c) := by
  have hs : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  set P := σ * c / (σ - 1) with hP
  have hP0 : 0 < P := by positivity
  have hcP : c = P * (σ - 1) / σ := by rw [hP]; field_simp
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ p = t * P := ⟨p / P, by positivity, by field_simp⟩
  have ht1 : t - 1 ≠ 0 := fun h => hne (by rw [show t = 1 by linarith, one_mul])
  have hb := one_add_mul_self_lt_rpow_one_add (by linarith : -1 ≤ t - 1) ht1 hσ
  rw [show 1 + (t - 1) = t by ring] at hb
  have htσ : 0 < t ^ σ := Real.rpow_pos_of_pos ht _
  have hPσ : 0 < P ^ (-σ) := Real.rpow_pos_of_pos hP0 _
  rw [Real.mul_rpow ht.le hP0.le, Real.rpow_neg ht.le]
  have h1 : t * P - c = P / σ * (1 + σ * (t - 1)) := by rw [hcP]; field_simp; ring
  have h2 : P - c = P / σ := by rw [hcP]; field_simp; ring
  rw [h1, h2]
  have h3 : (t ^ σ)⁻¹ * (1 + σ * (t - 1)) < 1 := by
    rw [inv_mul_lt_iff₀ htσ, mul_one]; exact hb
  calc (t ^ σ)⁻¹ * P ^ (-σ) * (P / σ * (1 + σ * (t - 1)))
      = P ^ (-σ) * (P / σ) * ((t ^ σ)⁻¹ * (1 + σ * (t - 1))) := by ring
    _ < P ^ (-σ) * (P / σ) * 1 := by
        apply mul_lt_mul_of_pos_left h3; positivity
    _ = _ := by ring

/-- Value of the markup price: `P^(-σ) (P - c) = σ^(-σ) (σ-1)^(σ-1) c^(1-σ)`. -/
theorem markup_value {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) :
    (σ * c / (σ - 1)) ^ (-σ) * (σ * c / (σ - 1) - c) =
      σ ^ (-σ) * (σ - 1) ^ (σ - 1) * c ^ (1 - σ) := by
  have hs : 0 < σ - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have h2 : σ * c / (σ - 1) - c = c / (σ - 1) := by field_simp; ring
  rw [h2, Real.div_rpow (by positivity) hs.le, Real.mul_rpow hσ0.le hc.le,
    Real.rpow_neg hs.le, Real.rpow_sub_one hs.ne',
    show 1 - σ = -σ + 1 by ring, Real.rpow_add_one hc.ne']
  have : (σ - 1) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  field_simp

/-- A supremum over `p > 0` that is attained. -/
theorem iSup_eq_of_max {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (h : ∀ p, 0 < p → p ≠ P → f p < f P) : ⨆ p : Ioi (0 : ℝ), f p = f P := by
  have hle : ∀ p : Ioi (0 : ℝ), f p ≤ f P := fun p => by
    by_cases hp : (p : ℝ) = P
    · rw [hp]
    · exact (h p p.2 hp).le
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨P, hP⟩⟩
  exact le_antisymm (ciSup_le hle)
    (le_ciSup (f := fun p : Ioi (0 : ℝ) => f p) ⟨f P, by rintro _ ⟨p, rfl⟩; exact hle p⟩ ⟨P, hP⟩)

namespace Economy

variable (E : Economy)

theorem s_pos : 0 < E.σ - 1 := by linarith [E.one_lt_σ]

theorem σ_pos : 0 < E.σ := by linarith [E.one_lt_σ]

theorem B_pos {A : ℝ} (hA : 0 < A) : 0 < E.B A := by
  have := E.L_pos; have := E.σ_pos; have := E.s_pos
  unfold B; positivity

theorem integrable_g : IntegrableOn E.g (Ioi 0) := by
  by_contra h
  have := integral_undef h
  rw [E.density.integral_eq_one] at this
  exact one_ne_zero this

theorem integrable_g' {x : ℝ} (hx : 0 ≤ x) : IntegrableOn E.g (Ioi x) :=
  E.integrable_g.mono_set (Ioi_subset_Ioi hx)

theorem integrable_moment' {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun φ => φ ^ (E.σ - 1) * E.g φ) (Ioi x) :=
  E.density.integrable_moment.mono_set (Ioi_subset_Ioi hx)

/-- On `φ > x > 0` the integrand of `J` is a combination of the two integrable functions. -/
theorem J_integrand_eqOn {x : ℝ} (hx : 0 < x) :
    EqOn (fun φ => ((φ / x) ^ (E.σ - 1) - 1) * E.g φ)
      (fun φ => (x ^ (E.σ - 1))⁻¹ * (φ ^ (E.σ - 1) * E.g φ) - E.g φ) (Ioi x) := by
  intro φ hφ
  have h : 0 < φ := hx.trans hφ
  simp only
  rw [Real.div_rpow h.le hx.le]
  ring

theorem J_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun φ => ((φ / x) ^ (E.σ - 1) - 1) * E.g φ) (Ioi x) :=
  (integrableOn_congr_fun (E.J_integrand_eqOn hx) measurableSet_Ioi).2
    (((E.integrable_moment' hx.le).const_mul _).sub (E.integrable_g' hx.le))

/-- `J(x) = x^(-(σ-1)) ∫_{φ > x} φ^(σ-1) g - ∫_{φ > x} g`. -/
theorem J_eq {x : ℝ} (hx : 0 < x) :
    E.J x = (x ^ (E.σ - 1))⁻¹ * (∫ φ in Ioi x, φ ^ (E.σ - 1) * E.g φ)
      - ∫ φ in Ioi x, E.g φ := by
  unfold J
  rw [setIntegral_congr_fun measurableSet_Ioi (E.J_integrand_eqOn hx),
    integral_sub ((E.integrable_moment' hx.le).const_mul _) (E.integrable_g' hx.le),
    integral_const_mul]

/-- `∫_{φ > x} g = 1 - G(x)`. -/
theorem integral_Ioi_g {x : ℝ} (hx : 0 ≤ x) : ∫ φ in Ioi x, E.g φ = 1 - E.G x := by
  have h := setIntegral_union (μ := volume) (f := E.g) (s := Ioc 0 x) (t := Ioi x)
    (Set.disjoint_left.2 fun a ha hb => not_lt.2 ha.2 hb) measurableSet_Ioi
    (E.integrable_g.mono_set Ioc_subset_Ioi_self) (E.integrable_g' hx)
  rw [Ioc_union_Ioi_eq_Ioi hx, E.density.integral_eq_one] at h
  unfold G; linarith

theorem J_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ E.J x := by
  refine setIntegral_nonneg measurableSet_Ioi fun φ hφ => ?_
  have hφ' : x < φ := hφ
  refine mul_nonneg ?_ (E.density.nonneg φ (hx.trans hφ'))
  have : 1 ≤ φ / x := by rw [le_div_iff₀ hx]; linarith
  linarith [Real.one_le_rpow this E.s_pos.le]

end Economy

end Melitz
