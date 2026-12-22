import Melitz.T10_OpenWalras

/-! # Theorem 11: gains from trade -/

open MeasureTheory Set

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- The price index times the domestic cutoff is the same with and without trade. -/
theorem priceIndex_mul_cutoff {A φd φx Me Aa φa Mea : ℝ} (h : E.IsOpenEquilibrium A φd φx Me)
    (ha : E.IsEquilibrium Aa φa Mea) :
    E.openPriceIndex φd φx Me * φd = E.priceIndex φa Mea * φa := by
  obtain ⟨hP, hA⟩ := E.open_walras h
  obtain ⟨hPa, hAa⟩ := E.walras ha
  have hd := h.firmSide.φd_pos
  have hφa := ha.φd_pos
  -- both zero-cutoff-profit conditions have the same fixed cost `fd`
  have h1 := (E.B_mul_cutoff h.firmSide.A_pos hd h.firmSide.zeroCutoffProfit).trans
    (E.B_mul_cutoff ha.A_pos hφa ha.zeroCutoffProfit).symm
  have h2 : A * φd ^ (E.σ - 1) = Aa * φa ^ (E.σ - 1) := by
    have hB : ∀ a, E.B a = E.B 1 * a := fun a => by unfold Economy.B; ring
    rw [hB A, hB Aa, mul_assoc, mul_assoc] at h1
    exact mul_left_cancel₀ (E.B_pos one_pos).ne' h1
  rw [hA, hAa, ← Real.mul_rpow hP.le hd.le, ← Real.mul_rpow hPa.le hφa.le] at h2
  exact (Real.rpow_left_inj (mul_pos hP hd).le (mul_pos hPa hφa).le E.s_pos.ne').1 h2

/-- **Theorem 11a.** The real wage with trade, relative to autarky, equals the ratio of the two
domestic cutoffs. -/
theorem realWage_ratio {A φd φx Me Aa φa Mea : ℝ} (h : E.IsOpenEquilibrium A φd φx Me)
    (ha : E.IsEquilibrium Aa φa Mea) :
    E.openRealWage φd φx Me / E.realWage φa Mea = φd / φa := by
  have hP := (E.open_walras h).1
  have hPa := (E.walras ha).1
  have hφa := ha.φd_pos
  have h1 := E.priceIndex_mul_cutoff h ha
  unfold openRealWage Economy.realWage
  field_simp
  linarith

/-- **Theorem 11b.** Trade never lowers the real wage, and raises it exactly when some firms
export. -/
theorem gains_from_trade {A φd φx Me Aa φa Mea : ℝ} (h : E.IsOpenEquilibrium A φd φx Me)
    (ha : E.IsEquilibrium Aa φa Mea) :
    E.realWage φa Mea ≤ E.openRealWage φd φx Me ∧
    (E.realWage φa Mea < E.openRealWage φd φx Me ↔ 0 < E.massOfExporters φx Me) := by
  have hφa := ha.φd_pos
  have hW : 0 < E.realWage φa Mea := one_div_pos.2 (E.walras ha).1
  have hratio := E.realWage_ratio h ha
  obtain ⟨hle, hlt⟩ := E.autarky_comparison h.firmSide ha.A_pos hφa ha.zeroCutoffProfit ha.freeEntry
  rw [(E.open_masses_of_firms h).2.2.2, ← hlt, ← one_le_div hW, ← one_lt_div hW, hratio,
    one_le_div hφa, one_lt_div hφa]
  exact ⟨hle, Iff.rfl⟩

end OpenEconomy

end Melitz
