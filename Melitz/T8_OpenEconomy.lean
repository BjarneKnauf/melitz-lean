import Melitz.Definitions

/-! # Theorem 8: the open economy -/

open MeasureTheory Set Filter Topology

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- **Theorem 8a.** `φx = τ (fx/fd)^(1/(σ-1)) φd`. -/
theorem exportCutoff_eq {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    φx = E.τ * (E.fx / E.fd) ^ (1 / (E.σ - 1)) * φd := by
  sorry

/-- **Theorem 8b.** `fd J(φd) + n fx J(φx) = fe`. -/
theorem open_cutoff_equation {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    E.fd * E.J φd + E.n * E.fx * E.J φx = E.fe := by
  sorry

/-- **Theorem 8c.** Exactly one `φd > 0` solves the open-economy cutoff equation, with `φx`
replaced by its expression from 8a. -/
theorem existsUnique_open_cutoff :
    ∃! φd : ℝ, 0 < φd ∧
      E.fd * E.J φd
        + E.n * E.fx * E.J (E.τ * (E.fx / E.fd) ^ (1 / (E.σ - 1)) * φd) = E.fe := by
  sorry

/-- **Theorem 8d.** The open-economy conditions themselves have exactly one solution. -/
theorem exists_unique_open_solution :
    ∃ A φd φx : ℝ, E.IsOpenSolution A φd φx ∧
      ∀ A' φd' φx' : ℝ, E.IsOpenSolution A' φd' φx' → A' = A ∧ φd' = φd ∧ φx' = φx := by
  sorry

/-- **Theorem 8e.** Exporters are more productive than the marginal producer: `φx > φd`. -/
theorem domesticCutoff_lt_exportCutoff {A φd φx : ℝ} (h : E.IsOpenSolution A φd φx) :
    φd < φx := by
  sorry

/-- **Theorem 8f.** The open cutoff `φd` is at least the autarky cutoff `φa`, and strictly higher
exactly when `J(φx) > 0`. -/
theorem autarky_comparison {A φd φx Aa φa : ℝ} (h : E.IsOpenSolution A φd φx)
    (hAa : 0 < Aa) (hφa : 0 < φa)
    (hZCP : E.ZeroCutoffProfit Aa φa) (hFE : E.FreeEntry Aa) :
    φa ≤ φd ∧ (φa < φd ↔ 0 < E.J φx) := by
  sorry

/-- **Theorem 8, supplement (selection).** In the open economy total profit is zero at `φd`. A firm
can at least break even overall exactly when `φ ≥ φd`, and in each export market exactly when
`φ ≥ φx`. -/
theorem open_selection {A φd φx φ : ℝ} (h : E.IsOpenSolution A φd φx) (hφ : 0 < φ) :
    E.totalProfit A φd = 0 ∧
    (0 ≤ E.totalProfit A φ ↔ φd ≤ φ) ∧ (0 ≤ E.maxExportProfit A φ ↔ φx ≤ φ) := by
  sorry

end OpenEconomy

end Melitz
