import Melitz.T2_FreeEntry
import Melitz.T3_J

/-! # Theorem 4: the cutoff -/

open MeasureTheory Set Filter Topology

namespace Melitz

/-- A continuous function on `(0,∞)` that falls from `∞` to `0`, strictly wherever it is positive,
takes each value `c > 0` exactly once. -/
theorem existsUnique_of_decreasing {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn H (Ioi 0)) (h0 : Tendsto H (𝓝[>] 0) atTop)
    (hinf : Tendsto H atTop (𝓝 0))
    (hdec : ∀ x y, 0 < x → x < y → 0 < H x → H y < H x) :
    ∃! x : ℝ, 0 < x ∧ H x = c := by
  obtain ⟨a, ha, ha0⟩ :=
    ((h0.eventually (eventually_ge_atTop c)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hb0⟩ :=
    ((hinf.eventually (eventually_le_nhds hc)).and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, hxc⟩ := isPreconnected_Ioi.intermediate_value hb0 ha0 hcont ⟨hb, ha⟩
  refine ⟨x, ⟨hx, hxc⟩, ?_⟩
  rintro y ⟨hy, hyc⟩
  rcases lt_trichotomy y x with h | h | h
  · have := hdec y x hy h (hyc ▸ hc); linarith
  · exact h
  · have := hdec x y hx h (hxc ▸ hc); linarith

namespace Economy

variable (E : Economy)

/-- **Theorem 4a.** Exactly one `φd > 0` satisfies `fd * J(φd) = fe`. -/
theorem existsUnique_cutoff : ∃! φd : ℝ, 0 < φd ∧ E.fd * E.J φd = E.fe := by
  have hf := E.fd_pos
  refine existsUnique_of_decreasing (H := fun x => E.fd * E.J x) E.fe_pos
    (continuousOn_const.mul E.J_continuousOn) (E.J_tendsto_atTop.const_mul_atTop hf)
    (by simpa using E.J_tendsto_zero.const_mul E.fd) fun x y hx hxy hJ => ?_
  exact mul_lt_mul_of_pos_left (E.J_strictly_decreasing hx hxy (pos_of_mul_pos_right hJ hf.le)) hf

/-- **Theorem 4b.** The cutoff does not depend on `L`: replacing `L` by any `L' > 0` gives the
same solution. -/
theorem cutoff_independent_of_L {L' φd φd' : ℝ} (hL' : 0 < L')
    (hφd : 0 < φd) (h : E.fd * E.J φd = E.fe)
    (hφd' : 0 < φd')
    (h' : (E.withLabour L' hL').fd * (E.withLabour L' hL').J φd' = (E.withLabour L' hL').fe) :
    φd' = φd :=
  E.existsUnique_cutoff.unique ⟨hφd', h'⟩ ⟨hφd, h⟩

/-- **Theorem 4c.** The same at the level of equilibria: two economies that differ only in `L`
have the same equilibrium cutoff. -/
theorem equilibrium_cutoff_independent_of_L {L' A φd Me A' φd' Me' : ℝ} (hL' : 0 < L')
    (h : E.IsEquilibrium A φd Me) (h' : (E.withLabour L' hL').IsEquilibrium A' φd' Me') :
    φd' = φd :=
  E.cutoff_independent_of_L hL' h.φd_pos
    (E.fd_mul_J_eq_fe h.A_pos h.φd_pos h.zeroCutoffProfit h.freeEntry) h'.φd_pos
    ((E.withLabour L' hL').fd_mul_J_eq_fe h'.A_pos h'.φd_pos h'.zeroCutoffProfit h'.freeEntry)

end Economy

end Melitz
