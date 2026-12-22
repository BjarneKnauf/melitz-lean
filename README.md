# The Melitz (2003) model in Lean 4

This project formalizes the static, free-entry version of the Melitz (2003) model of
international trade with heterogeneous firms. It proves that the closed and the open
economy each have a unique equilibrium, and derives the gains from trade in the real
wage. It is written in [Lean 4](https://lean-lang.org) with the
[Mathlib](https://github.com/leanprover-community/mathlib4) library. Lean is a language
in which definitions and theorems are written precisely enough for a computer to check
the proofs.

The model: firms pay an entry cost, draw a productivity, and then decide whether
to produce and, in the open economy, whether to export. Labour is the numeraire,
so the wage is 1.

Scope: the closed-economy equilibrium, the open-economy equilibrium with identical
countries, and the gains from trade. This is not a formalization of the whole paper;
see [Not covered](#not-covered).

## Status: everything is proved

All 34 theorems are proved, with no `sorry`. Each one depends only on Lean's three
standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

Lean checks the proofs. It cannot check that the definitions and statements match
the economics; a reader has to do that. [STATEMENTS.md](STATEMENTS.md) (Theorems 1 to
8) and [STATEMENTS_OPEN.md](STATEMENTS_OPEN.md) (Theorems 9 to 11) give every
statement in plain English and in maths, with the reason for each assumption.

## What is proved

1. **Pricing.** `p(φ) = σ/((σ-1)φ)` is the unique profit-maximizing price, and
   maximized profit is `B φ^(σ-1) - fd`.
2. **Free entry.** Zero cutoff profit and free entry imply `fd J(φd) = fe`, derived
   from the firm's problem. A firm breaks even exactly when `φ ≥ φd`.
3. **Properties of J.** `J` is continuous on `(0,∞)`, tends to `∞` at `0` and to `0`
   at `∞`, and is strictly decreasing wherever it is positive.
4. **Cutoff.** Exactly one `φd > 0` solves `fd J(φd) = fe`, and it does not depend
   on `L`.
5. **Equilibrium.** An equilibrium `(A, φd, Me)` exists and is unique, with
   `Me = L/(σ(fe + fd(1 - G(φd))))` and `M = (1 - G(φd)) Me`, both positive.
6. **Walras check.** In equilibrium `A = P^(σ-1)`, with `P` the CES price index.
7. **Pareto.** The Pareto density satisfies every assumption on `g`. For `x ≥ φmin`,
   `J(x) = (φmin/x)^k (σ-1)/(k-σ+1)`. The cutoff satisfies `φd ≥ φmin` exactly when
   `fe(k-σ+1) ≤ fd(σ-1)`, and then
   `φd = φmin (fd(σ-1)/(fe(k-σ+1)))^(1/k)`.
8. **Open-economy cutoffs.** `φx = τ(fx/fd)^(1/(σ-1)) φd` and
   `fd J(φd) + n fx J(φx) = fe`. The solution exists and is unique, and `φx > φd`.
   The cutoff `φd` is at least its autarky level, and strictly higher exactly when
   `J(φx) > 0`.

9. **Open-economy equilibrium.** The export price `τσ/((σ-1)φ)` is optimal. An
   equilibrium `(A, φd, φx, Me)` exists and is unique, with
   `Me = L/(σ(fe + fd(1 - G(φd)) + n fx(1 - G(φx))))`. Some firms export exactly when
   `J(φx) > 0`.
10. **Open-economy Walras check.** `A = P^(σ-1)`, with `P` the price index over home
    and imported varieties.
11. **Gains from trade.** The real wage relative to autarky equals `φd/φa`, the ratio of
    the domestic cutoffs. Trade never lowers the real wage, and raises it exactly when
    some firms export.

A supplement proves that every integral in the definitions converges. This matters
because Lean gives a divergent integral the value 0.

## Build

You need [elan](https://github.com/leanprover/elan), the Lean version manager.
It downloads the Lean version named in `lean-toolchain`. From the project folder:

```sh
lake exe cache get   # download prebuilt Mathlib files
lake build           # check this project
bash scripts/check.sh   # also check for `sorry` and print the axioms used
```

Do not skip the first command: without it, Lean compiles Mathlib from source,
which is slow.

**Optional: tools kept inside the project folder.** If elan is already installed
in `.tooling/elan`, run this first in each new terminal (bash or zsh):

```sh
source ./env.sh
```

It only sets paths, so that this copy of elan is used and caches stay in
`.tooling/`. It does not install anything. `.tooling/` is not part of the
repository, so a fresh clone does not have it; with a normal elan installation,
skip this step.

## Files

| File | Contents |
| --- | --- |
| [`Melitz/Definitions.lean`](Melitz/Definitions.lean) | Primitives, the firm's problem, equilibrium conditions, `J`, Pareto density, open economy |
| [`Melitz/Lemmas.lean`](Melitz/Lemmas.lean) | Helper lemmas shared by several theorems |
| [`Melitz/T1_Pricing.lean`](Melitz/T1_Pricing.lean) | Theorem 1: the markup price is the unique profit maximizer |
| [`Melitz/T2_FreeEntry.lean`](Melitz/T2_FreeEntry.lean) | Theorem 2: zero cutoff profit and free entry give `fd * J(φd) = fe`; which firms produce |
| [`Melitz/T3_J.lean`](Melitz/T3_J.lean) | Theorem 3a–d: continuity, limits and monotonicity of `J` |
| [`Melitz/T4_Cutoff.lean`](Melitz/T4_Cutoff.lean) | Theorem 4a–c: the cutoff exists, is unique, and does not depend on `L` |
| [`Melitz/T5_Equilibrium.lean`](Melitz/T5_Equilibrium.lean) | Theorem 5a–b: a unique equilibrium; masses of entrants and firms |
| [`Melitz/T6_Walras.lean`](Melitz/T6_Walras.lean) | Theorem 6: Walras check, `A = P^(σ-1)` with `P` the CES price index |
| [`Melitz/T7_Pareto.lean`](Melitz/T7_Pareto.lean) | Theorem 7a–d: closed forms with Pareto productivity |
| [`Melitz/T8_OpenEconomy.lean`](Melitz/T8_OpenEconomy.lean) | Theorem 8a–f: domestic and export cutoffs, comparison with autarky; which firms produce and export |
| [`Melitz/S_Integrability.lean`](Melitz/S_Integrability.lean) | Supplement: the integrals in the definitions converge |
| [`Melitz/OpenDefinitions.lean`](Melitz/OpenDefinitions.lean) | Export price, open-economy labour market clearing, equilibrium, price index, real wage |
| [`Melitz/T9_OpenEquilibrium.lean`](Melitz/T9_OpenEquilibrium.lean) | Theorem 9a–d: export pricing, a unique open-economy equilibrium, masses of firms |
| [`Melitz/T10_OpenWalras.lean`](Melitz/T10_OpenWalras.lean) | Theorem 10: Walras check in the open economy |
| [`Melitz/T11_GainsFromTrade.lean`](Melitz/T11_GainsFromTrade.lean) | Theorem 11a–b: gains from trade in the real wage |
| [`Melitz/S_OpenIntegrability.lean`](Melitz/S_OpenIntegrability.lean) | Supplement: the new open-economy integrals converge |
| [`Melitz.lean`](Melitz.lean) | Imports all of the above |
| [`scripts/check.sh`](scripts/check.sh) | Builds, then checks for `sorry` and custom axioms |

Here `J(x)` is the integral of `((φ/x)^(σ-1) - 1) g(φ)` over `φ > x`.

## Assumptions on primitives

**Closed economy**

- Elasticity of substitution `σ > 1`.
- Fixed production cost `fd > 0`, entry cost `fe > 0`, labour endowment `L > 0`.
- The productivity density `g` is measurable, nonnegative on `(0,∞)` and
  integrates to 1 there. Its `(σ-1)`-th moment is finite. It may be zero on part
  of `(0,∞)`.

**Open economy, in addition**

- `n ≥ 1` foreign countries, identical to home.
- Iceberg cost `τ ≥ 1` and fixed export cost `fx > 0` per foreign country.
- `fd < τ^(σ-1) * fx`, the condition behind exporters being more productive than
  the marginal producer.

**Pareto case (Theorem 7):** shape `k > σ - 1` and lower bound `φmin > 0`.

## Where the textbook version needs an extra condition

- **Trade raises the cutoff and the real wage strictly only if some firms export.** If productivity is
  bounded and trade costs are high enough, `J(φx) = 0`, nobody exports, and both
  stay at their autarky levels.
- **J is strictly decreasing only where it is positive.** With bounded productivity,
  `J` is flat at 0 above the highest productivity.
- **The Pareto closed form needs `fe(k-σ+1) ≤ fd(σ-1)`.** Otherwise `φd < φmin`, every
  entrant produces, and the formula does not apply.
- **`φx > φd` needs `τ^(σ-1) fx > fd`.** Defining `φd` by zero *domestic* profit is
  also justified only under this condition.
- **Average profit must be finite.** The `(σ-1)`-th moment of `g` has to exist; for
  Pareto this means `k > σ-1`.

In the other direction, `g > 0` everywhere is not needed.

## Not covered

- Asymmetric countries.
- Consumer theory: CES demand `q = L A p^(-σ)` and the price index formula are taken
  as given, not derived from utility maximization.
- Dynamics, including the exit shock of the original paper.
- Welfare as utility. Gains from trade are stated for the real wage `1/P`; that this is
  utility per head relies on consumer theory, which is not formalized.

## Reference

Melitz, M. J. (2003). "The Impact of Trade on Intra-Industry Reallocations and
Aggregate Industry Productivity." *Econometrica*, 71(6), 1695–1725.

## Licence and citation

Anyone may use, change and share this project under the [MIT License](LICENSE), as
long as the copyright notice stays with it. If you use it in your work, please cite
it; the details are in [CITATION.cff](CITATION.cff).
