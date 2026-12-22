import Melitz.OpenDefinitions

/-! # Theorem 9: closing the open economy -/

open MeasureTheory Set

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- **Theorem 9a.** The price `τ σ/((σ-1)φ)` is the unique maximizer of export profit over
`p > 0`. -/
theorem export_pricing {A φ : ℝ} (hA : 0 < A) (hφ : 0 < φ) :
    0 < E.exportPrice φ ∧
    (∀ p, 0 < p → p ≠ E.exportPrice φ →
      E.exportProfit A φ p < E.exportProfit A φ (E.exportPrice φ)) ∧
    E.maxExportProfit A φ = E.exportProfit A φ (E.exportPrice φ) := by
  sorry

/-- **Theorem 9b.** An open-economy equilibrium exists and is unique. -/
theorem exists_unique_open_equilibrium :
    ∃ A φd φx Me : ℝ, E.IsOpenEquilibrium A φd φx Me ∧
      ∀ A' φd' φx' Me' : ℝ, E.IsOpenEquilibrium A' φd' φx' Me' →
        A' = A ∧ φd' = φd ∧ φx' = φx ∧ Me' = Me := by
  sorry

/-- **Theorem 9c.** In equilibrium,
`Me = L / (σ (fe + fd (1 - G(φd)) + n fx (1 - G(φx))))`, which is positive. -/
theorem open_mass_of_entrants {A φd φx Me : ℝ} (h : E.IsOpenEquilibrium A φd φx Me) :
    Me = E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd) + E.n * E.fx * (1 - E.G φx))) ∧
    0 < Me := by
  sorry

/-- **Theorem 9d.** In equilibrium a positive mass `(1 - G(φd)) Me` of firms produces and a mass
`(1 - G(φx)) Me` exports. Some firms export exactly when `J(φx) > 0`. -/
theorem open_masses_of_firms {A φd φx Me : ℝ} (h : E.IsOpenEquilibrium A φd φx Me) :
    E.massOfFirms φd Me = (1 - E.G φd) * Me ∧
    0 < E.massOfFirms φd Me ∧
    E.massOfExporters φx Me = (1 - E.G φx) * Me ∧
    (0 < E.massOfExporters φx Me ↔ 0 < E.J φx) := by
  sorry

end OpenEconomy

end Melitz
