-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Defs

/-!
# Theorem 3.2 (1): the threshold 0.16177
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

/-! ### The correction as a function of the distance -/

/-- the correction `2 ε ln 2 + (1 + ε) ln (1 + ε) - ε ln ε` -/
noncomputable def thG (e : ℝ) : ℝ := 2 * e * Real.log 2 + ((1 + e) * Real.log (1 + e) - e * Real.log e)

/-- the binary entropy in the form of `thG` -/
lemma th_eq {e : ℝ} (he : 0 ≤ e) : 2 * e * Real.log 2 + (1 + e) * Real.binEntropy (e / (1 + e)) = thG e := by
  have h1 : 0 < 1 + e := by linarith
  rcases he.eq_or_lt with rfl | hpos
  · simp [thG]
  have h2 : 1 - e / (1 + e) = 1 / (1 + e) := by field_simp; ring
  unfold thG
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h2, Real.negMulLog_def]
  simp only
  rw [Real.log_div hpos.ne' h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_one]; field_simp; ring

lemma th_continuous : Continuous thG := by
  have h : thG = fun e => 2 * e * Real.log 2 + ((1 + e) * Real.log (1 + e) - e * Real.log e) := rfl
  rw [h]
  exact (by fun_prop : Continuous fun e : ℝ => 2 * e * Real.log 2).add
    ((Real.continuous_mul_log.comp (by fun_prop : Continuous fun e : ℝ => 1 + e)).sub Real.continuous_mul_log)

lemma th_strictMono : StrictMonoOn thG (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) th_continuous.continuousOn fun e he => ?_
  rw [interior_Ici, Set.mem_Ioi] at he
  have h1 : 0 < 1 + e := by linarith
  have h : HasDerivAt thG (2 * Real.log 2 + ((Real.log (1 + e) + 1) - (Real.log e + 1))) e := by
    have a : HasDerivAt (fun e : ℝ => 2 * e * Real.log 2) (2 * Real.log 2) e := by
      simpa using ((hasDerivAt_id e).const_mul 2).mul_const (Real.log 2)
    have b : HasDerivAt (fun e : ℝ => (1 + e) * Real.log (1 + e)) (Real.log (1 + e) + 1) e := by
      exact HasDerivAt.comp_const_add 1 e (Real.hasDerivAt_mul_log h1.ne')
    exact a.add (b.sub (Real.hasDerivAt_mul_log he.ne'))
  rw [h.deriv]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h3 := Real.log_lt_log he (by linarith : e < 1 + e)
  linarith

/-- bounds for a logarithm by the series of `artanh` -/
lemma th_log_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1) ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤ 2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1) + x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  have a := Real.sum_range_le_log_div h0 h1 n
  have b := Real.log_div_le_sum_range_add h0 h1 n
  constructor <;> linarith

lemma th_low : thG 0.16177 < Real.log 2 := by
  have a := (th_log_bounds (0.16177 / 2.16177) (by norm_num) (by norm_num) 5).2
  have b := (th_log_bounds (0.29416 / 2.29416) (by norm_num) (by norm_num) 6).1
  have e1 : ((1 : ℝ) + 0.16177 / 2.16177) / (1 - 0.16177 / 2.16177) = 1 + 0.16177 := by norm_num
  have e2 : ((1 : ℝ) + 0.29416 / 2.29416) / (1 - 0.29416 / 2.29416) = 2 ^ 3 * 0.16177 := by norm_num
  rw [e1] at a
  rw [e2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at b
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a b
  norm_num at a b l1 l2 ⊢
  unfold thG
  norm_num
  linarith

lemma th_high : Real.log 2 < thG 0.16178 := by
  have a := (th_log_bounds (0.16178 / 2.16178) (by norm_num) (by norm_num) 5).1
  have b := (th_log_bounds (0.29424 / 2.29424) (by norm_num) (by norm_num) 6).2
  have e1 : ((1 : ℝ) + 0.16178 / 2.16178) / (1 - 0.16178 / 2.16178) = 1 + 0.16178 := by norm_num
  have e2 : ((1 : ℝ) + 0.29424 / 2.29424) / (1 - 0.29424 / 2.29424) = 2 ^ 3 * 0.16178 := by norm_num
  rw [e1] at a
  rw [e2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at b
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a b
  norm_num at a b l1 l2 ⊢
  unfold thG
  norm_num
  linarith

/-- **Theorem 3.2 (1), the threshold.** The correction reaches `ln 2`, where the floor meets the separable ceiling, at exactly one `ε₀ ≥ 0`,
which lies between `0.16177` and `0.16178`. -/
theorem continuity_threshold : ∃ ε₀ : ℝ, 0.16177 < ε₀ ∧ ε₀ < 0.16178 ∧ ∀ ε : ℝ, 0 ≤ ε →
    ((2 * ε * Real.log 2 + (1 + ε) * Real.binEntropy (ε / (1 + ε)) = Real.log 2 ↔ ε = ε₀) ∧
      (2 * ε * Real.log 2 + (1 + ε) * Real.binEntropy (ε / (1 + ε)) < Real.log 2 ↔ ε < ε₀)) := by
  obtain ⟨e₀, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo (by norm_num : (0.16177 : ℝ) ≤ 0.16178) th_continuous.continuousOn ⟨th_low, th_high⟩
  have h0 : (0 : ℝ) ≤ e₀ := by linarith
  refine ⟨e₀, h1, h2, fun ε hε => ?_⟩
  rw [th_eq hε, ← h3]
  exact ⟨th_strictMono.injOn.eq_iff hε h0, th_strictMono.lt_iff_lt hε h0⟩

end MemoryThermodynamics
