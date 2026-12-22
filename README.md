# The Melitz (2003) model in Lean 4

This project writes the static, free-entry version of the Melitz (2003) trade
model in [Lean 4](https://lean-lang.org), using the
[Mathlib](https://github.com/leanprover-community/mathlib4) library. Lean is a
language in which definitions and theorems are written precisely enough for a
computer to check the proofs.

The model: firms pay an entry cost, draw a productivity, and then decide whether
to produce and, in the open economy, whether to export. Labour is the numeraire,
so the wage is 1.

## Status: Stage 1, nothing is proved yet

- **Stage 1 (now).** All definitions and theorem statements are written. Every
  proof is still `sorry`, Lean's placeholder for a missing proof. The statements
  are waiting for the author's approval.
- **Stage 2 (next).** The proofs.

Until then, read every theorem here as a claim. `lake build` succeeding means
only that the statements are well formed. Lean marks each missing proof with a
warning that mentions `sorry`; those warnings are expected.

For the statements in ordinary notation, see [STATEMENTS.md](STATEMENTS.md).

## Build

You need [elan](https://github.com/leanprover/elan), the Lean version manager.
It downloads the Lean version named in `lean-toolchain`. From the project folder:

```sh
lake exe cache get   # download prebuilt Mathlib files
lake build           # check this project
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
| [`Melitz/T1_Pricing.lean`](Melitz/T1_Pricing.lean) | Theorem 1: the markup price is the unique profit maximizer |
| [`Melitz/T2_FreeEntry.lean`](Melitz/T2_FreeEntry.lean) | Theorem 2: zero cutoff profit and free entry give `fd * J(φd) = fe`; which firms produce |
| [`Melitz/T3_J.lean`](Melitz/T3_J.lean) | Theorem 3a–d: continuity, limits and monotonicity of `J` |
| [`Melitz/T4_Cutoff.lean`](Melitz/T4_Cutoff.lean) | Theorem 4a–c: the cutoff exists, is unique, and does not depend on `L` |
| [`Melitz/T5_Equilibrium.lean`](Melitz/T5_Equilibrium.lean) | Theorem 5a–b: a unique equilibrium; masses of entrants and firms |
| [`Melitz/T6_Walras.lean`](Melitz/T6_Walras.lean) | Theorem 6: Walras check, `A = P^(σ-1)` with `P` the CES price index |
| [`Melitz/T7_Pareto.lean`](Melitz/T7_Pareto.lean) | Theorem 7a–d: closed forms with Pareto productivity |
| [`Melitz/T8_OpenEconomy.lean`](Melitz/T8_OpenEconomy.lean) | Theorem 8a–f: domestic and export cutoffs, comparison with autarky; which firms produce and export |
| [`Melitz/S_Integrability.lean`](Melitz/S_Integrability.lean) | Supplement: the integrals in the definitions converge |
| [`Melitz.lean`](Melitz.lean) | Imports all of the above |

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

## Not covered

- Asymmetric countries.
- Labour market clearing and the mass of firms in the open economy.
- Dynamics, including the exit shock of the original paper.
- Welfare.

## Reference

Melitz, M. J. (2003). "The Impact of Trade on Intra-Industry Reallocations and
Aggregate Industry Productivity." *Econometrica*, 71(6), 1695–1725.
