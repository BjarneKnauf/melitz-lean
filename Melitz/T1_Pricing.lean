import Melitz.Lemmas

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
  have hs := E.s_pos
  have hσ := E.σ_pos
  have hLA : 0 < E.L * A := mul_pos E.L_pos hA
  have hP : E.price φ = E.σ * φ⁻¹ / (E.σ - 1) := by unfold price; field_simp
  have hpos : 0 < E.price φ := by unfold price; positivity
  -- profit is `L A p^(-σ) (p - 1/φ) - fd`
  have hprof : ∀ p, E.profit A φ p = E.L * A * (p ^ (-E.σ) * (p - φ⁻¹)) - E.fd := fun p => by
    unfold profit labour demand; ring
  have hmax : ∀ p, 0 < p → p ≠ E.price φ → E.profit A φ p < E.profit A φ (E.price φ) := by
    intro p hp hne
    rw [hP] at hne
    rw [hprof, hprof, hP]
    have := mul_lt_mul_of_pos_left (markup_strict E.one_lt_σ (inv_pos.2 hφ) hp hne) hLA
    linarith
  have hsup : E.maxProfit A φ = E.profit A φ (E.price φ) := iSup_eq_of_max hpos hmax
  refine ⟨hpos, hmax, hsup, ?_⟩
  rw [hsup, hprof, hP, markup_value E.one_lt_σ (inv_pos.2 hφ), Real.inv_rpow hφ.le,
    ← Real.rpow_neg hφ.le, neg_sub]
  unfold B
  ring

end Economy

end Melitz
