import Melitz.Definitions

/-!
# Closing the open economy: definitions

These build on `Definitions.lean`, which is unchanged.

All countries are identical, so they share the same `A`, cutoffs, mass of entrants and wage `1`.
Conditions are therefore stated for one country only, and trade is balanced by symmetry.
-/

open MeasureTheory Set

noncomputable section

namespace Melitz

namespace OpenEconomy

variable (E : OpenEconomy)

/-- Price charged to foreign consumers: `τ` times the domestic price. Theorem 9a proves that it is
optimal. -/
def exportPrice (φ : ℝ) : ℝ := E.τ * E.price φ

/-- Labour market clearing in one country. Each of its `Me` entrants uses `fe` units of labour to
enter. Those with `φ > φd` also produce for the home market, and those with `φ > φx` also serve
each of the `n` foreign countries. The total equals `L`. -/
def OpenLabourMarketClearing (A φd φx Me : ℝ) : Prop :=
  Me * (E.fe
    + (∫ φ in Ioi φd, E.labour φ (E.demand A (E.price φ)) * E.g φ)
    + E.n * ∫ φ in Ioi φx, E.exportLabour φ (E.demand A (E.exportPrice φ)) * E.g φ) = E.L

/-- An open-economy equilibrium `(A, φd, φx, Me)`: the firm-side conditions of `IsOpenSolution`
(zero domestic profit at `φd`, zero export profit at `φx`, free entry) and labour market
clearing. -/
structure IsOpenEquilibrium (A φd φx Me : ℝ) : Prop where
  firmSide : E.IsOpenSolution A φd φx
  labourMarketClearing : E.OpenLabourMarketClearing A φd φx Me

/-- Mass of exporting firms in one country: the entrants whose draw exceeds the export cutoff. -/
def massOfExporters (φx Me : ℝ) : ℝ := Me * ∫ φ in Ioi φx, E.g φ

/-- CES price index in the open economy. Consumers buy from home firms with `φ > φd` at `price φ`,
and from the exporters (`φ > φx`) of each of the `n` foreign countries at `exportPrice φ`. By
symmetry every country has `Me` entrants. -/
def openPriceIndex (φd φx Me : ℝ) : ℝ :=
  (Me * ((∫ φ in Ioi φd, E.price φ ^ (1 - E.σ) * E.g φ)
    + E.n * ∫ φ in Ioi φx, E.exportPrice φ ^ (1 - E.σ) * E.g φ)) ^ (1 / (1 - E.σ))

/-- Real wage in the open economy: the wage `1` divided by the price index. -/
def openRealWage (φd φx Me : ℝ) : ℝ := 1 / E.openPriceIndex φd φx Me

end OpenEconomy

/-- Real wage in the closed economy: the wage `1` divided by the price index. -/
def Economy.realWage (E : Economy) (φd Me : ℝ) : ℝ := 1 / E.priceIndex φd Me

end Melitz
