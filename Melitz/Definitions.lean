import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Melitz (2003) model, static free-entry version: definitions

Labour is the numeraire, so the wage is `1` everywhere.

Reading guide:
* `∫ φ in Ioi x, F φ` is the integral of `F φ` over `φ > x`.
* `∫ φ in Ioc 0 x, F φ` is the integral over `0 < φ ≤ x`.
* `⨆ p : Ioi (0 : ℝ), F p` is the supremum of `F p` over prices `p > 0`.
* `a ^ b` is a real power.
-/

open MeasureTheory Set

noncomputable section

namespace Melitz

/-! ## Primitives -/

/-- The assumptions on the productivity density `g` on `(0,∞)`.
`g` may be zero on part of `(0,∞)`, as it is for Pareto. -/
structure IsProductivityDensity (σ : ℝ) (g : ℝ → ℝ) : Prop where
  /-- `g` is measurable. -/
  measurable : Measurable g
  /-- `g` is nonnegative on `(0,∞)`. -/
  nonneg : ∀ φ, 0 < φ → 0 ≤ g φ
  /-- `g` integrates to one on `(0,∞)`. -/
  integral_eq_one : ∫ φ in Ioi 0, g φ = 1
  /-- The `(σ-1)`-th moment is finite. -/
  integrable_moment : IntegrableOn (fun φ => φ ^ (σ - 1) * g φ) (Ioi 0)

/-- The primitives of a (closed) economy, with their assumptions. -/
structure Economy where
  /-- elasticity of substitution -/
  σ : ℝ
  /-- fixed cost of production, in labour -/
  fd : ℝ
  /-- entry cost, in labour -/
  fe : ℝ
  /-- labour endowment -/
  L : ℝ
  /-- productivity density -/
  g : ℝ → ℝ
  one_lt_σ : 1 < σ
  fd_pos : 0 < fd
  fe_pos : 0 < fe
  L_pos : 0 < L
  density : IsProductivityDensity σ g

namespace Economy

variable (E : Economy)

/-- The same economy with labour endowment `L'` instead of `L`. -/
def withLabour (L' : ℝ) (hL' : 0 < L') : Economy :=
  { E with L := L', L_pos := hL' }

/-- Productivity distribution function: `G(x) = ∫_{0 < φ ≤ x} g(φ) dφ`. -/
def G (x : ℝ) : ℝ := ∫ φ in Ioc 0 x, E.g φ

/-! ## The firm's problem -/

/-- Demand facing a firm that charges `p`: `q = L * A * p^(-σ)`. -/
def demand (A p : ℝ) : ℝ := E.L * A * p ^ (-E.σ)

/-- Labour a firm of productivity `φ` needs to produce `q`: `fd + q/φ`. -/
def labour (φ q : ℝ) : ℝ := E.fd + q / φ

/-- Profit at price `p`: revenue minus the wage bill (the wage is `1`). -/
def profit (A φ p : ℝ) : ℝ := p * E.demand A p - E.labour φ (E.demand A p)

/-- Best attainable profit: the supremum of profit over all prices `p > 0`.
This does not presuppose the pricing rule. It is used only for `A > 0` and `φ > 0`, where profit is
bounded above (Lean would assign `0` to an unbounded supremum). -/
def maxProfit (A φ : ℝ) : ℝ := ⨆ p : Ioi (0 : ℝ), E.profit A φ p

/-- The markup price `σ / ((σ-1) φ)`. Theorem 1 proves that it is optimal. -/
def price (φ : ℝ) : ℝ := E.σ / ((E.σ - 1) * φ)

/-- `B = L * A * σ^(-σ) * (σ-1)^(σ-1)`. -/
def B (A : ℝ) : ℝ := E.L * A * E.σ ^ (-E.σ) * (E.σ - 1) ^ (E.σ - 1)

/-! ## Equilibrium conditions -/

/-- Zero cutoff profit: the best a firm of productivity `φd` can do is break even. -/
def ZeroCutoffProfit (A φd : ℝ) : Prop := E.maxProfit A φd = 0

/-- Free entry. After drawing `φ`, a firm earns its best profit, or `0` by not producing.
The expected value of this equals the entry cost `fe`. -/
def FreeEntry (A : ℝ) : Prop :=
  ∫ φ in Ioi 0, max (E.maxProfit A φ) 0 * E.g φ = E.fe

/-- Labour market clearing. Each of the `Me` entrants uses `fe` units of labour to enter, and
those with `φ > φd` also use the labour needed to meet demand. The total equals `L`.
Producers charge `price φ`, which Theorem 1 proves optimal, and `produces_iff` proves that the
firms able to break even are those with `φ ≥ φd`. -/
def LabourMarketClearing (A φd Me : ℝ) : Prop :=
  Me * (E.fe + ∫ φ in Ioi φd, E.labour φ (E.demand A (E.price φ)) * E.g φ) = E.L

/-- An equilibrium `(A, φd, Me)`: demand shifter, productivity cutoff and mass of entrants. -/
structure IsEquilibrium (A φd Me : ℝ) : Prop where
  A_pos : 0 < A
  φd_pos : 0 < φd
  zeroCutoffProfit : E.ZeroCutoffProfit A φd
  freeEntry : E.FreeEntry A
  labourMarketClearing : E.LabourMarketClearing A φd Me

/-! ## Derived objects -/

/-- `J(x) = ∫_{φ > x} ((φ/x)^(σ-1) - 1) g(φ) dφ`, used for `x > 0`. -/
def J (x : ℝ) : ℝ := ∫ φ in Ioi x, ((φ / x) ^ (E.σ - 1) - 1) * E.g φ

/-- Mass of producing firms: the entrants whose draw exceeds the cutoff. -/
def massOfFirms (φd Me : ℝ) : ℝ := Me * ∫ φ in Ioi φd, E.g φ

/-- CES price index `P = (Me * ∫_{φ > φd} p(φ)^(1-σ) g(φ) dφ)^(1/(1-σ))`. -/
def priceIndex (φd Me : ℝ) : ℝ :=
  (Me * ∫ φ in Ioi φd, E.price φ ^ (1 - E.σ) * E.g φ) ^ (1 / (1 - E.σ))

end Economy

/-! ## Pareto productivity -/

/-- Pareto density with shape `k` and lower bound `φmin`:
`k * φmin^k * φ^(-k-1)` for `φ ≥ φmin`, and `0` below `φmin`. -/
def paretoDensity (k φmin φ : ℝ) : ℝ :=
  if φmin ≤ φ then k * φmin ^ k * φ ^ (-k - 1) else 0

/-! ## Open economy -/

/-- Primitives of the open economy: a home country with the primitives of `Economy`, plus `n`
foreign countries identical to it. By symmetry all countries share one `A` and wage `1`. -/
structure OpenEconomy extends Economy where
  /-- number of foreign countries -/
  n : ℕ
  /-- iceberg cost: `τ` units must be shipped for one to arrive -/
  τ : ℝ
  /-- fixed cost of exporting, per foreign country, in labour -/
  fx : ℝ
  one_le_n : 1 ≤ n
  one_le_τ : 1 ≤ τ
  fx_pos : 0 < fx
  /-- the condition under which exporters are more productive than the marginal producer -/
  selection : fd < τ ^ (σ - 1) * fx

namespace OpenEconomy

variable (E : OpenEconomy)

/-- Labour needed to deliver `q` units to one foreign country: `fx + τ q/φ`. -/
def exportLabour (φ q : ℝ) : ℝ := E.fx + E.τ * q / φ

/-- Profit from one foreign country when charging its consumers `p`. -/
def exportProfit (A φ p : ℝ) : ℝ := p * E.demand A p - E.exportLabour φ (E.demand A p)

/-- Best attainable profit from one foreign country: supremum over all prices `p > 0`. -/
def maxExportProfit (A φ : ℝ) : ℝ := ⨆ p : Ioi (0 : ℝ), E.exportProfit A φ p

/-- Total profit of a producing firm: domestic profit, plus export profit from each of the `n`
foreign countries if exporting pays. `fd` is an overhead cost, paid once by any producing firm. -/
def totalProfit (A φ : ℝ) : ℝ := E.maxProfit A φ + E.n * max (E.maxExportProfit A φ) 0

/-- Free entry in the open economy: the expected value of `max(total profit, 0)` equals `fe`. -/
def OpenFreeEntry (A : ℝ) : Prop :=
  ∫ φ in Ioi 0, max (E.totalProfit A φ) 0 * E.g φ = E.fe

/-- `(A, φd, φx)` satisfies the open-economy firm-side conditions: zero domestic profit at `φd`,
zero export profit at `φx`, and free entry. Labour market clearing is left out: it would only
determine the mass of entrants. The firm at `φd` does not export, so zero domestic profit there is
also zero total profit; see `open_selection`. -/
structure IsOpenSolution (A φd φx : ℝ) : Prop where
  A_pos : 0 < A
  φd_pos : 0 < φd
  φx_pos : 0 < φx
  zeroCutoffProfit : E.ZeroCutoffProfit A φd
  zeroExportProfit : E.maxExportProfit A φx = 0
  freeEntry : E.OpenFreeEntry A

end OpenEconomy

end Melitz
