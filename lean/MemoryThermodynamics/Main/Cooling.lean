-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Defs

/-!
# Theorem 3.5: cooling overhead and lifetime scaling
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

/-! ### Elementary lemmas -/

/-- the current is positive exactly above the detailed-balance population -/
lemma co_current_pos {Γ Δ pC p : ℝ} (hΓ : 0 < Γ) : 0 < coolingCurrent Γ Δ pC p ↔ pC * Real.exp (-Δ) < p := by
  have h : coolingCurrent Γ Δ pC p = Γ * (p - pC * Real.exp (-Δ)) := by unfold coolingCurrent; ring
  rw [h, mul_pos_iff_of_pos_left hΓ, sub_pos]

/-- the same condition for the affinity -/
lemma co_log_lt {Δ pC p : ℝ} (hC : 0 < pC) (hp : 0 < p) : Real.log (pC / p) < Δ ↔ pC * Real.exp (-Δ) < p := by
  rw [Real.log_lt_iff_lt_exp (div_pos hC hp), div_lt_iff₀ hp, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm]

/-- the affinity of one transition -/
lemma co_log_ratio {Γ Δ pC p : ℝ} (hΓ : 0 < Γ) (hC : 0 < pC) (hp : 0 < p) :
    Real.log (Γ * p / (Γ * Real.exp (-Δ) * pC)) = Δ - Real.log (pC / p) := by
  have h : Γ * p / (Γ * Real.exp (-Δ) * pC) = Real.exp Δ * (p / pC) := by
    rw [Real.exp_neg]; field_simp
  rw [h, Real.log_mul (Real.exp_ne_zero _) (div_pos hp hC).ne', Real.log_exp, Real.log_div hp.ne' hC.ne', Real.log_div hC.ne' hp.ne']; ring

/-- `f` is positive below one half -/
lemma co_checkCost_pos {x : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) : 0 < checkCost x :=
  mul_pos (by linarith) (Real.log_pos ((one_lt_div hx).2 (by linarith)))

/-- `f` decreases below one half -/
lemma co_checkCost_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1 / 2) : checkCost y ≤ checkCost x := by
  have h0 : 0 < y := hx.trans_le hxy
  have h1 : (1 - y) / y ≤ (1 - x) / x := by rw [div_le_div_iff₀ h0 hx]; nlinarith
  have h2 : Real.log ((1 - y) / y) ≤ Real.log ((1 - x) / x) := Real.log_le_log (div_pos (by linarith) h0) h1
  exact mul_le_mul (by linarith) h2 (Real.log_pos ((one_lt_div h0).2 (by linarith))).le (by linarith)

/-- **Theorem 3.5 (1), cooling of the whole syndrome.** Let `Γ₊ > 0`. A sector is cooled exactly if the affinity `Δ` exceeds `ln (p_C / p_α)`, the recovery
costs `Σ_α J_α (Δ - ln (p_C / p_α)) ≥ 0`, with real numbers `g_α` that
balance every current, `g_α (p_C - p_α) = J_α`, the total is `Σ_α J_α Δ` (for `g_α ≥ 0` they are rates of unital noise),
and if the populations sum to at most one, a code population
of at least one half allows fewer than `e^Δ` sectors with a positive cooling current. All populations are positive. -/
theorem cooling_overhead {r : ℕ} (Γ Δ pC : ℝ) (hΓ : 0 < Γ) (hC : 0 < pC) (p : Fin r → ℝ) (hp : ∀ α, 0 < p α) :
    (∀ α, (0 < coolingCurrent Γ Δ pC (p α) ↔ Real.log (pC / p α) < Δ) ∧ (Real.log (pC / p α) < Δ ↔ pC * Real.exp (-Δ) < p α)) ∧
    populationEP Γ Δ pC p = ∑ α, coolingCurrent Γ Δ pC (p α) * (Δ - Real.log (pC / p α)) ∧
    0 ≤ populationEP Γ Δ pC p ∧
    (∀ g : Fin r → ℝ, (∀ α, g α * (pC - p α) = coolingCurrent Γ Δ pC (p α)) →
      populationEP Γ Δ pC p + ∑ α, g α * (pC - p α) * Real.log (pC / p α) = ∑ α, coolingCurrent Γ Δ pC (p α) * Δ) ∧
    (pC + ∑ α, p α ≤ 1 → (∀ α, 0 < coolingCurrent Γ Δ pC (p α)) → 1 / 2 ≤ pC → (r : ℝ) < Real.exp Δ) := by
  have hterm : ∀ α, coolingCurrent Γ Δ pC (p α) * Real.log (Γ * p α / (Γ * Real.exp (-Δ) * pC)) =
      coolingCurrent Γ Δ pC (p α) * (Δ - Real.log (pC / p α)) := fun α => by rw [co_log_ratio hΓ hC (hp α)]
  have hE : populationEP Γ Δ pC p = ∑ α, coolingCurrent Γ Δ pC (p α) * (Δ - Real.log (pC / p α)) := Finset.sum_congr rfl fun α _ => hterm α
  refine ⟨fun α => ⟨(co_current_pos hΓ).trans (co_log_lt hC (hp α)).symm, co_log_lt hC (hp α)⟩, hE, ?_, fun g hg => ?_, fun hsum hJ hhalf => ?_⟩
  · rw [hE]
    refine Finset.sum_nonneg fun α _ => ?_
    have h := (co_current_pos (pC := pC) (Δ := Δ) (p := p α) hΓ).trans (co_log_lt hC (hp α)).symm
    by_cases h1 : 0 < coolingCurrent Γ Δ pC (p α)
    · exact mul_nonneg h1.le (sub_nonneg.2 (h.1 h1).le)
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h1) (sub_nonpos.2 (not_lt.1 fun h2 => h1 (h.2 h2)))
  · rw [hE, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ => by rw [hg α]; ring
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using Real.exp_pos Δ
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have h1 : (r : ℝ) * (pC * Real.exp (-Δ)) < ∑ α, p α := by
      have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun α _ => (co_current_pos hΓ).1 (hJ α)
      simpa using this
    have h2 : (r : ℝ) * Real.exp (-Δ) * pC < 1 * pC := by nlinarith
    have h3 := lt_of_mul_lt_mul_right h2 hC.le
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h3

/-- **Theorem 3.5 (1), the reversible limit.** At a fixed current `J > 0` and fixed positive populations the forward rate diverges as `Δ`
falls to `ln (p_C / p)`. -/
theorem reversible_limit (J pC p : ℝ) (hJ : 0 < J) (hC : 0 < pC) (hp : 0 < p) (Γ : ℝ → ℝ)
    (hΓ : ∀ Δ, Real.log (pC / p) < Δ → coolingCurrent (Γ Δ) Δ pC p = J) : Tendsto Γ (𝓝[>] (Real.log (pC / p))) atTop := by
  have hg : Tendsto (fun Δ => p - pC * Real.exp (-Δ)) (𝓝[>] (Real.log (pC / p))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun Δ : ℝ => p - pC * Real.exp (-Δ) := by fun_prop
      have h0 : p - pC * Real.exp (-Real.log (pC / p)) = 0 := by
        rw [Real.exp_neg, Real.exp_log (div_pos hC hp)]; field_simp; ring
      have := hc.tendsto (Real.log (pC / p))
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
      exact sub_pos.2 ((co_log_lt hC hp).1 hΔ)
  refine Tendsto.congr' ?_ ((tendsto_inv_nhdsGT_zero.comp hg).const_mul_atTop hJ)
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have h1 : 0 < p - pC * Real.exp (-Δ) := sub_pos.2 ((co_log_lt hC hp).1 hΔ)
  have h2 := hΓ Δ hΔ
  have h3 : Γ Δ * (p - pC * Real.exp (-Δ)) = J := by rw [← h2]; unfold coolingCurrent; ring
  simp only [Function.comp]
  rw [← h3]; field_simp

/-- **Theorem 3.5 (1), cooling check by check,** for `Γ₊ > 0`. The condition concerns one check only. -/
theorem local_cooling (Γ Δ p : ℝ) (hΓ : 0 < Γ) (hp : 0 < p) (hp1 : p < 1) :
    (0 < coolingCurrent Γ Δ (1 - p) p ↔ Real.log ((1 - p) / p) < Δ) ∧ (Real.log ((1 - p) / p) < Δ ↔ 1 / (1 + Real.exp Δ) < p) := by
  have h1 : 0 < 1 - p := by linarith
  refine ⟨(co_current_pos hΓ).trans (co_log_lt h1 hp).symm, (co_log_lt h1 hp).trans ?_⟩
  have he := Real.exp_pos Δ
  rw [div_lt_iff₀ (by positivity), Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ he]
  constructor <;> intro h <;> nlinarith

/-- **Theorem 3.5 (2), distance and lifetime.** `d²` qubits, the mean defect density `p` of the assigned checks, the lifetime `τ`, and the
assumed lower bound `hfail` for the logical failure rate, with `p < p_c < 1/2` and `c₁ γ τ > 1`. `X` stands for the sum of noise and
recovery in `total_depolarizing_floor`. Its only property here is the floor `hX`, which that theorem proves. (a) If `0 < pmin ≤ p`, then `X` is at least
`(3/4) γ f(p_c) (2 ln (c₁ γ τ) / ln (p_c / pmin) - 1)²` once the quotient is at least one; the leading coefficient is
`3 γ f(p_c) / ln² (p_c / pmin)`. For `d ≥ 3` the constant `27/16` in place of `3` holds without this condition. With local cooling at a fixed
affinity `local_cooling_floor` gives `pmin = 1 / (1 + e^Δ)`. (b) At a fixed distance `X` is at least linear in `ln (c₁ γ τ)`, and local
cooling needs `Δ > 2 ln (c₁ γ τ) / (d + 1)`. -/
theorem lifetime_scaling (d : ℕ) (hd : 1 ≤ d) (γ τ c₁ p pc X : ℝ) (hγ : 0 < γ) (hτ : 0 < τ) (hc : 0 < c₁) (hp : 0 < p) (hpc : p < pc)
    (hhalf : pc < 1 / 2) (hlong : 1 < c₁ * γ * τ) (hfail : c₁ * γ * (p / pc) ^ (((d : ℝ) + 1) / 2) ≤ 1 / τ)
    (hX : 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost p ≤ X) :
    2 * Real.log (c₁ * γ * τ) ≤ (d + 1) * Real.log (pc / p) ∧ 0 < checkCost pc ∧ checkCost pc ≤ checkCost p ∧
    (∀ pmin, 0 < pmin → pmin ≤ p → 2 * Real.log (c₁ * γ * τ) / Real.log (pc / pmin) ≤ d + 1 ∧ 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost pc ≤ X ∧
      (1 ≤ 2 * Real.log (c₁ * γ * τ) / Real.log (pc / pmin) →
        3 / 4 * γ * checkCost pc * (2 * Real.log (c₁ * γ * τ) / Real.log (pc / pmin) - 1) ^ 2 ≤ X) ∧
      (3 ≤ d → 27 / 16 * γ * checkCost pc / Real.log (pc / pmin) ^ 2 * Real.log (c₁ * γ * τ) ^ 2 ≤ X)) ∧
    3 / 2 * γ * (1 - 2 * pc) * ((d : ℝ) ^ 2 / (d + 1)) * Real.log (c₁ * γ * τ) ≤ X ∧
    ∀ Δ, Real.log ((1 - p) / p) < Δ → 2 / (d + 1) * Real.log (c₁ * γ * τ) < Δ := by
  have hpc0 : 0 < pc := hp.trans hpc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set L := Real.log (c₁ * γ * τ) with hL
  have hLpos : 0 < L := Real.log_pos hlong
  have hcγ : 0 < c₁ * γ * τ := by positivity
  have hq : 0 < p / pc := div_pos hp hpc0
  have hlogq : Real.log (p / pc) = -Real.log (pc / p) := by rw [← Real.log_inv, inv_div]
  have h1 : 2 * L ≤ (d + 1) * Real.log (pc / p) := by
    have h2 : c₁ * γ * τ * (p / pc) ^ (((d : ℝ) + 1) / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hfail hτ.le
      rw [one_div, inv_mul_cancel₀ hτ.ne'] at this
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_one, Real.log_mul hcγ.ne' (Real.rpow_pos_of_pos hq _).ne', Real.log_rpow hq, hlogq] at h3
    linarith
  have hf := co_checkCost_pos hpc0 hhalf
  have hf2 := co_checkCost_anti hp hpc.le hhalf
  have hlogp : 0 < Real.log (pc / p) := Real.log_pos ((one_lt_div hp).2 hpc)
  have hodds : Real.log (pc / p) ≤ Real.log ((1 - p) / p) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hp.le)
  refine ⟨h1, hf, hf2, fun pmin hm hmp => ?_, ?_, fun Δ hΔ => ?_⟩
  · have hlm : Real.log (pc / p) ≤ Real.log (pc / pmin) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hpc0.le hm hmp)
    have hlm0 : 0 < Real.log (pc / pmin) := hlogp.trans_le hlm
    have h4 : 2 * L / Real.log (pc / pmin) ≤ d + 1 := by
      rw [div_le_iff₀ hlm0]; exact h1.trans (mul_le_mul_of_nonneg_left hlm (by linarith))
    have h5 : 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost pc ≤ X := le_trans (mul_le_mul_of_nonneg_left hf2 (by positivity)) hX
    set y := 2 * L / Real.log (pc / pmin) with hy
    have hy0 : 0 ≤ y := by positivity
    refine ⟨h4, h5, fun hy1 => le_trans ?_ h5, fun hd3 => le_trans ?_ h5⟩
    · have h6 : (y - 1) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc 3 / 4 * γ * checkCost pc * (y - 1) ^ 2 ≤ 3 / 4 * γ * checkCost pc * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost pc := by ring
    have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have h6 : 9 / 16 * y ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    have h7 : 27 / 16 * γ * checkCost pc / Real.log (pc / pmin) ^ 2 * L ^ 2 = 3 / 4 * γ * checkCost pc * (9 / 16 * y ^ 2) := by
      rw [hy]; field_simp; ring
    rw [h7]
    calc 3 / 4 * γ * checkCost pc * (9 / 16 * y ^ 2) ≤ 3 / 4 * γ * checkCost pc * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost pc := by ring
  · refine le_trans ?_ hX
    have h8 : 2 * L / (d + 1) ≤ Real.log ((1 - p) / p) := by
      refine le_trans ?_ hodds
      rw [div_le_iff₀ (by linarith)]; linarith
    have h9 : (1 - 2 * pc) * (2 * L / (d + 1)) ≤ checkCost p :=
      mul_le_mul (by linarith) h8 (by positivity) (by linarith)
    calc 3 / 2 * γ * (1 - 2 * pc) * ((d : ℝ) ^ 2 / (d + 1)) * L = 3 / 4 * (d : ℝ) ^ 2 * γ * ((1 - 2 * pc) * (2 * L / (d + 1))) := by
          field_simp; ring
      _ ≤ 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost p := mul_le_mul_of_nonneg_left h9 (by positivity)
  · refine lt_of_le_of_lt ?_ (hodds.trans_lt hΔ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith

/-- **Theorem 3.5 (2), local cooling at a fixed affinity** gives the floor `1 / (1 + e^Δ)` for the mean defect density,
whatever the size, if `Γ₊ > 0` and every check is cooled. -/
theorem local_cooling_floor {ι : Type*} [Fintype ι] [Nonempty ι] (Γ Δ : ℝ) (hΓ : 0 < Γ) (p : ι → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hJ : ∀ i, 0 < coolingCurrent Γ Δ (1 - p i) (p i)) : 1 / (1 + Real.exp Δ) < (∑ i, p i) / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h : ∀ i, 1 / (1 + Real.exp Δ) < p i := fun i => by
    have h1 : 0 < 1 - p i := by linarith [(hp i).2]
    have h2 := (co_current_pos hΓ).1 (hJ i)
    have he := Real.exp_pos Δ
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ he] at h2
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [lt_div_iff₀ hcard]
  have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun i _ => h i
  simpa [mul_comm] using this

end MemoryThermodynamics
