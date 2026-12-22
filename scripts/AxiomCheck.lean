import Melitz

/-! Prints the axioms behind each of the 26 approved theorems. Run by `scripts/check.sh`. -/

#print axioms Melitz.Economy.integrals_converge
#print axioms Melitz.OpenEconomy.integral_converges
#print axioms Melitz.Economy.pricing
#print axioms Melitz.Economy.fd_mul_J_eq_fe
#print axioms Melitz.Economy.produces_iff
#print axioms Melitz.Economy.J_continuousOn
#print axioms Melitz.Economy.J_tendsto_atTop
#print axioms Melitz.Economy.J_tendsto_zero
#print axioms Melitz.Economy.J_strictly_decreasing
#print axioms Melitz.Economy.existsUnique_cutoff
#print axioms Melitz.Economy.cutoff_independent_of_L
#print axioms Melitz.Economy.equilibrium_cutoff_independent_of_L
#print axioms Melitz.Economy.exists_unique_equilibrium
#print axioms Melitz.Economy.equilibrium_masses
#print axioms Melitz.Economy.walras
#print axioms Melitz.pareto_isProductivityDensity
#print axioms Melitz.Economy.pareto_J
#print axioms Melitz.Economy.pareto_cutoff_ge_iff
#print axioms Melitz.Economy.pareto_cutoff_eq
#print axioms Melitz.OpenEconomy.exportCutoff_eq
#print axioms Melitz.OpenEconomy.open_cutoff_equation
#print axioms Melitz.OpenEconomy.existsUnique_open_cutoff
#print axioms Melitz.OpenEconomy.exists_unique_open_solution
#print axioms Melitz.OpenEconomy.domesticCutoff_lt_exportCutoff
#print axioms Melitz.OpenEconomy.autarky_comparison
#print axioms Melitz.OpenEconomy.open_selection
