import Melitz.OpenDefinitions

/-! # Theorem 10: Walras check in the open economy -/

open MeasureTheory Set

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- **Theorem 10.** In an open-economy equilibrium, `A = P^(σ-1)` with `P` the CES price index over
home and imported varieties, which is positive. -/
theorem open_walras {A φd φx Me : ℝ} (h : E.IsOpenEquilibrium A φd φx Me) :
    0 < E.openPriceIndex φd φx Me ∧ A = E.openPriceIndex φd φx Me ^ (E.σ - 1) := by
  sorry

end OpenEconomy

end Melitz
