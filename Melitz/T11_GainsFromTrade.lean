import Melitz.OpenDefinitions

/-! # Theorem 11: gains from trade -/

open MeasureTheory Set

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- **Theorem 11a.** The real wage with trade, relative to autarky, equals the ratio of the two
domestic cutoffs. -/
theorem realWage_ratio {A φd φx Me Aa φa Mea : ℝ} (h : E.IsOpenEquilibrium A φd φx Me)
    (ha : E.IsEquilibrium Aa φa Mea) :
    E.openRealWage φd φx Me / E.realWage φa Mea = φd / φa := by
  sorry

/-- **Theorem 11b.** Trade never lowers the real wage, and raises it exactly when some firms
export. -/
theorem gains_from_trade {A φd φx Me Aa φa Mea : ℝ} (h : E.IsOpenEquilibrium A φd φx Me)
    (ha : E.IsEquilibrium Aa φa Mea) :
    E.realWage φa Mea ≤ E.openRealWage φd φx Me ∧
    (E.realWage φa Mea < E.openRealWage φd φx Me ↔ 0 < E.massOfExporters φx Me) := by
  sorry

end OpenEconomy

end Melitz
