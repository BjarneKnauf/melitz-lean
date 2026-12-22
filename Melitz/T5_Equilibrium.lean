import Melitz.Definitions

/-! # Theorem 5: closing the model -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace Economy

variable (E : Economy)

/-- **Theorem 5a.** An equilibrium exists and is unique. -/
theorem exists_unique_equilibrium :
    ∃ A φd Me : ℝ, E.IsEquilibrium A φd Me ∧
      ∀ A' φd' Me' : ℝ, E.IsEquilibrium A' φd' Me' → A' = A ∧ φd' = φd ∧ Me' = Me := by
  sorry

/-- **Theorem 5b.** In equilibrium, `Me = L / (σ (fe + fd (1 - G(φd))))`, which is positive, and
`M = (1 - G(φd)) Me`, which is also positive. -/
theorem equilibrium_masses {A φd Me : ℝ} (h : E.IsEquilibrium A φd Me) :
    Me = E.L / (E.σ * (E.fe + E.fd * (1 - E.G φd))) ∧
    0 < Me ∧
    E.massOfFirms φd Me = (1 - E.G φd) * Me ∧
    0 < E.massOfFirms φd Me := by
  sorry

end Economy

end Melitz
