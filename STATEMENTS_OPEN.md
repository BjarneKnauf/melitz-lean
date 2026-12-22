# Open-economy extension: the approved statements

The 8 statements below were approved before any proof was written and have not changed since. All of them are now proved. They build on the 26 theorems in [STATEMENTS.md](STATEMENTS.md).

This extension adds labour market clearing, the mass of firms, the price index and the gains from trade to the open economy. The assumptions on primitives are the ones already listed in `STATEMENTS.md`; nothing is added to them.

## New definitions

All in [Melitz/OpenDefinitions.lean](Melitz/OpenDefinitions.lean). Countries are identical, so each condition is stated for one country and trade is balanced by symmetry.

| Lean | Formula | Note |
|---|---|---|
| `exportPrice φ` | τ·σ/((σ-1)φ) | Just a formula until Theorem 9a proves it optimal |
| `OpenLabourMarketClearing A φd φx Me` | Me·(fe + ∫_{φ>φd} (fd + q/φ)·g + n·∫_{φ>φx} (fx + τ·qx/φ)·g) = L | q and qx are demand at the home price and at the export price |
| `IsOpenEquilibrium A φd φx Me` | `IsOpenSolution` (zero cutoff profits and free entry) plus labour market clearing | Contains no formula for Me and does not mention P |
| `massOfExporters φx Me` | Me·∫_{φ>φx} g | |
| `openPriceIndex φd φx Me` | P = (Me·[∫_{φ>φd} p(φ)^(1-σ)·g + n·∫_{φ>φx} (τp(φ))^(1-σ)·g])^(1/(1-σ)) | Home varieties, plus imports from n countries with Me entrants each |
| `openRealWage φd φx Me` | 1/P, with the open-economy P | The nominal wage is 1 |
| `realWage φd Me` | 1/P, with the closed-economy P | |

## Theorem 9: closing the open economy

All in [T9_OpenEquilibrium.lean](Melitz/T9_OpenEquilibrium.lean).

**`OpenEconomy.export_pricing`**

- **English:** The export price is positive, every other positive price gives strictly lower export profit, and the best attainable export profit is the profit at that price.
- **Maths:** px(φ) = τσ/((σ-1)φ) is the unique maximizer over p > 0.
- **Assumptions:** `hA` A > 0 (with A = 0 every price gives the same profit). `hφ` φ > 0 (marginal cost τ/φ is finite and positive).

**`OpenEconomy.exists_unique_open_equilibrium`**

- **English:** There is an open-economy equilibrium, and any other has the same four values.
- **Maths:** ∃! (A, φd, φx, Me) satisfying `IsOpenEquilibrium`.
- **Assumptions:** primitives only.

**`OpenEconomy.open_mass_of_entrants`**

- **English:** The mass of entrants is given by a formula, and it is positive.
- **Maths:** Me = L/(σ[fe + fd(1 - G(φd)) + n·fx(1 - G(φx))]) > 0.
- **Assumptions:** `h` the four values are an open-economy equilibrium.

**`OpenEconomy.open_masses_of_firms`**

- **English:** A positive mass of firms produces. The mass of exporters is given by a formula, and it is positive exactly when J(φx) > 0.
- **Maths:** M = (1 - G(φd))·Me > 0. Mx = (1 - G(φx))·Me. Mx > 0 ⇔ J(φx) > 0.
- **Why the last part is here:** it shows that the condition J(φx) > 0 in Theorem 8 means exactly "some firms export".
- **Assumptions:** `h` as above.

## Theorem 10: Walras check

**`OpenEconomy.open_walras`** in [T10_OpenWalras.lean](Melitz/T10_OpenWalras.lean)

- **English:** In equilibrium the demand shifter A is the one CES consumers with total income L would generate, given home and imported varieties. As in Theorem 6, this is derived, not assumed.
- **Maths:** P > 0 and A = P^(σ-1), with P the open-economy price index.
- **Assumptions:** `h` the four values are an open-economy equilibrium.

## Theorem 11: gains from trade

Both in [T11_GainsFromTrade.lean](Melitz/T11_GainsFromTrade.lean). They compare the open economy with the same country without trade.

**`OpenEconomy.realWage_ratio`**

- **English:** Relative to autarky, trade changes the real wage by exactly the ratio of the domestic cutoffs.
- **Maths:** (1/P_open)/(1/P_autarky) = φd/φa.

**`OpenEconomy.gains_from_trade`**

- **English:** Trade never lowers the real wage, and it raises it exactly when some firms export.
- **Maths:** 1/P_autarky ≤ 1/P_open, with strict inequality ⇔ Mx > 0.

- **Assumptions in both:** `h` (A, φd, φx, Me) is an open-economy equilibrium. `ha` (Aa, φa, Mea) is an equilibrium of the same economy without trade. Theorems 9b and 5a say that both exist and are unique.

## Supplement: the new integrals converge

**`OpenEconomy.export_integrals_converge`** in [S_OpenIntegrability.lean](Melitz/S_OpenIntegrability.lean)

- **English:** The new integrals over exporters are finite, so Lean's convention that a divergent integral equals 0 plays no role.
- **Maths:** (fx + τ·qx/φ)·g and px^(1-σ)·g are integrable on φ > x.
- **Assumptions:** `hA` A > 0. `hx` x > 0 (the lower limit of integration).

## Modelling choices

1. **"Gains from trade" is a statement about the real wage.** Free entry leaves no net profits, so income per head is the wage. With CES preferences the real wage 1/P is then utility per head, but that last step is not derived here, because consumer theory is not formalized.
2. **The strict gain is conditional.** If productivity is bounded and trade costs are high, nobody exports and trade changes nothing. The textbook claim of a strict gain needs some firms to export.
3. **Trade balance is not a separate condition.** Countries are identical, so each one's exports equal its imports.
