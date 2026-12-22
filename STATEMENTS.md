# The approved statements

These statements were approved before any proof was written and have not changed since. All of them are now proved. This file is for checking that they say what the economics says.

Labour is the numeraire, so the wage is 1 throughout. The definitions are in [Melitz/Definitions.lean](Melitz/Definitions.lean).

## Reading the Lean

| Lean | Meaning |
|---|---|
| `∫ φ in Ioi x, F φ` | integral over φ > x |
| `∫ φ in Ioc 0 x, F φ` | integral over 0 < φ ≤ x |
| `⨆ p : Ioi (0 : ℝ), F p` | supremum of F(p) over p > 0 |
| `∃! x, P x` | exactly one x satisfies P |
| `Tendsto E.J (𝓝[>] 0) atTop` | J(x) → ∞ as x → 0+ |
| `Tendsto E.J atTop (𝓝 0)` | J(x) → 0 as x → ∞ |
| `{A φ : ℝ} (hA : 0 < A)` | "for all real A, φ with A > 0" |
| `E.σ`, `E.fd`, ... | the primitives of economy `E` |

## Assumptions on primitives

These are the fields of `Economy`, and every theorem about an economy `E` uses them.

| Lean name | Assumption | Reason |
|---|---|---|
| `one_lt_σ` | σ > 1 | The markup σ/(σ-1) is finite and positive, and an optimal price exists |
| `fd_pos` | fd > 0 | Without a fixed cost every firm would produce, and there would be no cutoff |
| `fe_pos` | fe > 0 | With free entry at no cost, fd·J(φd) = fe would not pin down a cutoff |
| `L_pos` | L > 0 | There is demand, and a positive mass of entrants |
| `density.measurable` | g is measurable | Integrals against g make sense |
| `density.nonneg` | g(φ) ≥ 0 for φ > 0 | g is a density. It may be zero on intervals, so Pareto is allowed |
| `density.integral_eq_one` | ∫₀^∞ g = 1 | g is a density |
| `density.integrable_moment` | φ^(σ-1)·g(φ) is integrable on (0,∞) | Average profit is finite |

The open economy (`OpenEconomy`) adds:

| Lean name | Assumption | Reason |
|---|---|---|
| `one_le_n` | n ≥ 1 | There is at least one trading partner |
| `one_le_τ` | τ ≥ 1 | Iceberg costs cannot create goods |
| `fx_pos` | fx > 0 | There is a fixed cost of exporting |
| `selection` | τ^(σ-1)·fx > fd | Some producing firms do not export (φx > φd) |

## Key definitions

| Lean | Formula | Note |
|---|---|---|
| `demand A p` | L·A·p^(-σ) | |
| `labour φ q` | fd + q/φ | |
| `profit A φ p` | p·q - labour(φ, q), with q = demand(p) | |
| `maxProfit A φ` | sup over p > 0 of profit | Does **not** assume the pricing rule. Used only for A, φ > 0, where profit is bounded above |
| `price φ` | σ/((σ-1)φ) | Just a formula until Theorem 1 proves it optimal |
| `ZeroCutoffProfit A φd` | maxProfit(φd) = 0 | |
| `FreeEntry A` | ∫₀^∞ max(maxProfit(φ), 0)·g(φ) dφ = fe | A firm may choose not to produce. Selection is not assumed |
| `LabourMarketClearing A φd Me` | Me·(fe + ∫_{φ>φd} (fd + q(φ)/φ)·g(φ) dφ) = L | q(φ) is demand at `price φ` |
| `IsEquilibrium A φd Me` | A > 0, φd > 0 and the three conditions above | The formulas for Me and M are not included |
| `J x` | ∫_{φ>x} ((φ/x)^(σ-1) - 1)·g(φ) dφ | |
| `G x` | ∫_{0<φ≤x} g(φ) dφ | |
| `massOfFirms φd Me` | Me·∫_{φ>φd} g(φ) dφ | M: the entrants that produce |
| `priceIndex φd Me` | P = (Me·∫_{φ>φd} p(φ)^(1-σ)·g(φ) dφ)^(1/(1-σ)) | The CES price index, with no reference to A |

---

## Theorem 1: pricing

**`Economy.pricing`** in [T1_Pricing.lean](Melitz/T1_Pricing.lean)

- **English:** The markup price is positive, and every other positive price gives strictly lower profit. The best attainable profit is the profit at that price, and it equals B·φ^(σ-1) - fd.
- **Maths:** p(φ) = σ/((σ-1)φ) > 0. For all p > 0 with p ≠ p(φ), π(p) < π(p(φ)). sup π = π(p(φ)) = B·φ^(σ-1) - fd, with B = L·A·σ^(-σ)·(σ-1)^(σ-1).
- **Assumptions:** `hA` A > 0 (the firm faces positive demand; with A = 0 every price gives the same profit, so uniqueness fails). `hφ` φ > 0 (marginal cost 1/φ is finite and positive).

## Theorem 2: zero cutoff profit and free entry

**`Economy.fd_mul_J_eq_fe`** in [T2_FreeEntry.lean](Melitz/T2_FreeEntry.lean)

- **English:** If the firm at φd just breaks even and expected profit from entry equals the entry cost, then fd·J(φd) = fe.
- **Maths:** maxProfit(φd) = 0 and ∫₀^∞ max(maxProfit, 0)·g = fe imply fd·J(φd) = fe.
- **Assumptions:** `hA` A > 0 (as in Theorem 1). `hφd` φd > 0 (productivities are positive, and J divides by φd). `hZCP` zero cutoff profit and `hFE` free entry (the two equilibrium conditions named in the theorem).

**`Economy.produces_iff`** (supplement)

- **English:** At the best price, a firm at least breaks even exactly when φ ≥ φd. This justifies using φ > φd as the set of producers in the definitions.
- **Maths:** 0 ≤ maxProfit(φ) ⇔ φd ≤ φ.
- **Assumptions:** `hA`, `hφd` and `hZCP` as above. `hφ` φ > 0 (it is a productivity).

## Theorem 3: properties of J

All in [T3_J.lean](Melitz/T3_J.lean). 3a to 3c need only the assumptions on primitives.

| Lean name | English | Maths |
|---|---|---|
| **`Economy.J_continuousOn`** | J is continuous on (0,∞) | J ∈ C((0,∞)) |
| **`Economy.J_tendsto_atTop`** | J blows up at zero | J(x) → ∞ as x → 0+ |
| **`Economy.J_tendsto_zero`** | J vanishes at infinity | J(x) → 0 as x → ∞ |
| **`Economy.J_strictly_decreasing`** | From any point where J is positive, moving right strictly lowers J | 0 < x < y and J(x) > 0 imply J(y) < J(x) |

- **Assumptions in the last one:** `hx` x > 0 (the domain of J). `hxy` x < y (what "moving right" means). `hJ` J(x) > 0 (needed: if g has bounded support, J is flat at 0 beyond it).
- J(y) > 0 is not required, so this is slightly stronger than "strictly decreasing on the set where J > 0".

## Theorem 4: the cutoff

All in [T4_Cutoff.lean](Melitz/T4_Cutoff.lean).

**`Economy.existsUnique_cutoff`**

- **English:** Exactly one positive φd solves the cutoff equation.
- **Maths:** ∃! φd > 0 with fd·J(φd) = fe.
- **Assumptions:** primitives only.

**`Economy.cutoff_independent_of_L`**

- **English:** Replace L by any other L' > 0 and keep everything else. The solution is the same.
- **Maths:** if φd solves the equation under L and φd' solves it under L', then φd' = φd.
- **Assumptions:** `hL'` L' > 0 (so the new economy is a valid one). `hφd`, `h`, `hφd'`, `h'` say that φd and φd' are the two positive solutions.

**`Economy.equilibrium_cutoff_independent_of_L`** (added)

- **English:** Two economies that differ only in L have the same *equilibrium* cutoff.
- **Why it is here:** the equation fd·J(φd) = fe contains no L, so the previous statement is nearly automatic. The equilibrium conditions do contain L, so this one has real content.
- **Assumptions:** `hL'` L' > 0. `h`, `h'` say that the two triples are equilibria.

## Theorem 5: closing the model

Both in [T5_Equilibrium.lean](Melitz/T5_Equilibrium.lean).

**`Economy.exists_unique_equilibrium`**

- **English:** There is an equilibrium (A, φd, Me), and any other equilibrium has the same three values.
- **Maths:** ∃! (A, φd, Me) satisfying `IsEquilibrium`.
- **Assumptions:** primitives only.

**`Economy.equilibrium_masses`**

- **English:** In equilibrium the masses of entrants and producing firms are given by the stated formulas, and both are positive.
- **Maths:** Me = L/(σ(fe + fd(1 - G(φd)))) > 0 and M = (1 - G(φd))·Me > 0.
- **Assumptions:** `h` the triple is an equilibrium. Me > 0 and M > 0 are conclusions; they are not built into the definition of equilibrium.

## Theorem 6: Walras check

**`Economy.walras`** in [T6_Walras.lean](Melitz/T6_Walras.lean)

- **English:** In equilibrium the demand shifter A is the one CES consumers with total income L would generate. The equilibrium conditions never mention P, so this is a genuine check.
- **Maths:** P > 0 and A = P^(σ-1).
- **Assumptions:** `h` the triple is an equilibrium.

## Theorem 7: Pareto

All in [T7_Pareto.lean](Melitz/T7_Pareto.lean). The density is `paretoDensity k φmin φ` = k·φmin^k·φ^(-k-1) for φ ≥ φmin, and 0 below.

**`pareto_isProductivityDensity`**

- **English:** Pareto satisfies every assumption on g.
- **Maths:** `IsProductivityDensity σ (paretoDensity k φmin)`.
- **Assumptions:** `hσ` σ > 1 (the model's assumption; stated here because no economy is given yet). `hk` k > σ-1 (otherwise the (σ-1)-th moment is infinite). `hφmin` φmin > 0 (the lower bound of a Pareto).

**`Economy.pareto_J`**

- **English:** The closed form of J above the lower bound.
- **Maths:** for x ≥ φmin, J(x) = (φmin/x)^k·(σ-1)/(k-σ+1).
- **Assumptions:** `hk`, `hφmin` as above. `hg` productivity is Pareto. `hx` x ≥ φmin (below φmin the formula is different).

**`Economy.pareto_cutoff_ge_iff`**

- **English:** The exact condition for the cutoff to lie at or above the lower bound.
- **Maths:** φd ≥ φmin ⇔ **fe·(k-σ+1) ≤ fd·(σ-1)**.
- **Assumptions:** `hk`, `hφmin`, `hg` as above. `hφd`, `h` say that φd is the positive solution of fd·J(φd) = fe.
- If the condition fails, φd < φmin and every entrant produces.

**`Economy.pareto_cutoff_eq`**

- **English:** The closed form of the cutoff in that case.
- **Maths:** φd = φmin·(fd(σ-1)/(fe(k-σ+1)))^(1/k).
- **Assumptions:** those of the previous theorem, plus `hcond`, the condition itself (without it the closed form for J does not apply at φd).

## Theorem 8: open economy

All in [T8_OpenEconomy.lean](Melitz/T8_OpenEconomy.lean).

An exporter charging foreign consumers p sells q = L·A·p^(-σ) in each foreign country, using fx + τq/φ units of labour. Definitions:

| Lean | Formula |
|---|---|
| `maxExportProfit A φ` | sup over p > 0 of p·q - (fx + τq/φ) |
| `totalProfit A φ` | maxProfit(φ) + n·max(maxExportProfit(φ), 0) |
| `OpenFreeEntry A` | ∫₀^∞ max(totalProfit(φ), 0)·g(φ) dφ = fe |
| `IsOpenSolution A φd φx` | A, φd, φx > 0, maxProfit(φd) = 0, maxExportProfit(φx) = 0 and open free entry |

In every row below, `h` says that (A, φd, φx) is an open solution. The equations for φx and J are conclusions, not part of that definition.

| Lean name | English | Maths |
|---|---|---|
| **`OpenEconomy.exportCutoff_eq`** | The export cutoff is proportional to the domestic one | φx = τ(fx/fd)^(1/(σ-1))·φd |
| **`OpenEconomy.open_cutoff_equation`** | The open-economy cutoff equation | fd·J(φd) + n·fx·J(φx) = fe |
| **`OpenEconomy.existsUnique_open_cutoff`** | The cutoff equation, with φx substituted out, has exactly one positive solution (primitives only, no `h`) | ∃! φd > 0 |
| **`OpenEconomy.exists_unique_open_solution`** | The firm-level conditions have exactly one solution, so theorems assuming `h` are not vacuous (primitives only, no `h`) | ∃! (A, φd, φx) |
| **`OpenEconomy.domesticCutoff_lt_exportCutoff`** | Exporters are more productive than the marginal producer | φd < φx |
| **`OpenEconomy.autarky_comparison`** | Trade never lowers the cutoff, and raises it exactly when J(φx) > 0 | φa ≤ φd, and φa < φd ⇔ J(φx) > 0 |
| **`OpenEconomy.open_selection`** (supplement) | Total profit is zero at φd. Firms at least break even overall exactly when φ ≥ φd, and in each export market exactly when φ ≥ φx | totalProfit(φd) = 0, 0 ≤ totalProfit(φ) ⇔ φd ≤ φ, and 0 ≤ maxExportProfit(φ) ⇔ φx ≤ φ |

- **Extra assumptions in `autarky_comparison`:** `hAa` Aa > 0, `hφa` φa > 0, `hZCP`, `hFE` say that (Aa, φa) satisfies zero cutoff profit and free entry in the same economy without trade. The autarky demand shifter Aa may differ from the open one.
- **Extra assumption in `open_selection`:** `hφ` φ > 0 (it is a productivity).

## Supplement: the integrals converge

Both in [S_Integrability.lean](Melitz/S_Integrability.lean).

Lean gives a divergent integral the value 0, which could make a definition silently meaningless. These two statements rule that out for every integral above.

- **`Economy.integrals_converge`**: g, the free-entry integrand, labour demand, J's integrand and the price-index integrand are all integrable. **Assumptions:** `hA` A > 0, `hx` x > 0 (the lower limit of integration).
- **`OpenEconomy.integral_converges`**: the open-economy free-entry integrand is integrable. **Assumption:** `hA` A > 0.

---

## Modelling choices

1. **Zero cutoff profit in the open economy uses domestic profit only.** Melitz (2003) treats fd as an overhead cost, so survival depends on total profit. `totalProfit` follows that, and `open_selection` proves that the two cutoffs coincide when τ^(σ-1)·fx > fd.
2. **Producers are φ > φd, not φ ≥ φd.** One productivity level has zero mass, so no integral changes.
3. **"Strictly higher iff J(φx) > 0" is a real qualification.** If g has bounded support and trade costs are high, nobody exports, J(φx) = 0 and the cutoff stays at its autarky level. The textbook claim of a strict increase needs some firms to export.
4. **A few hypotheses are redundant but kept for readability.** For example, free entry already forces A > 0, and `hg` already forces k > σ-1 and φmin > 0. They exclude nothing.
5. **Theorem 8 stops at the cutoffs.** Labour market clearing, the masses of firms and the price index for the open economy are in the extension, [STATEMENTS_OPEN.md](STATEMENTS_OPEN.md).
