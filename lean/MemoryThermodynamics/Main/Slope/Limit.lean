-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The slope at small error probability: the limit for populations

Only real analysis. The populations `w t j` have mass `O(p)` outside of a set `C`, and a map `π` sends `C` to states with populations of the
order `p`. Then `Σ_j w_j (ln w_j - ln w_{π j}) / ln (1/p)` tends to one.
-/

public section

open Filter
open scoped Topology

namespace MemoryThermodynamics

variable {ι κ : Type*} {l : Filter ι} {p : ι → ℝ}

/-- `ln (1/p)` tends to infinity. -/
lemma sl_log_atTop (hp : Tendsto p l (𝓝[>] 0)) : Tendsto (fun t => Real.log (1 / p t)) l atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hp)

/-- A bounded function divided by `ln (1/p)` tends to zero. -/
lemma sl_bounded_div (hp : Tendsto p l (𝓝[>] 0)) (f : ι → ℝ) (c : ℝ) (hf : ∀ t, |f t| ≤ c) :
    Tendsto (fun t => f t / Real.log (1 / p t)) l (𝓝 0) := by
  have hL := sl_log_atTop hp
  refine squeeze_zero_norm' ?_ (hL.const_div_atTop c)
  filter_upwards [hL.eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right (hf t) ht.le

/-- A bounded function times a function that tends to zero tends to zero. -/
lemma sl_bounded_mul (f g : ι → ℝ) (c : ℝ) (hf : ∀ t, |f t| ≤ c) (hg : Tendsto g l (𝓝 0)) : Tendsto (fun t => f t * g t) l (𝓝 0) := by
  refine squeeze_zero_norm (a := fun t => c * |g t|) (fun t => ?_) (by simpa using hg.abs.const_mul c)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf t) (abs_nonneg _)

/-- A state of the code: its summand divided by `ln (1/p)` is its population, up to an error that tends to zero. -/
lemma sl_summand_code (hp : Tendsto p l (𝓝[>] 0)) (u v : ι → ℝ) (hu : ∀ t, 0 < u t) (hu1 : ∀ t, u t ≤ 1) (hv : ∀ t, 0 < v t)
    (hc : ∃ c, 0 < c ∧ Tendsto (fun t => v t / p t) l (𝓝 c)) :
    Tendsto (fun t => u t * (Real.log (u t) - Real.log (v t)) / Real.log (1 / p t) - u t) l (𝓝 0) := by
  obtain ⟨c, hc0, hc⟩ := hc
  have hL := sl_log_atTop hp
  have h1 := sl_bounded_div hp (fun t => Real.log (u t) * u t) 1 fun t => (Real.abs_log_mul_self_lt _ (hu t) (hu1 t)).le
  have h2 := sl_bounded_mul u _ 1 (fun t => by rw [abs_of_pos (hu t)]; exact hu1 t) ((hc.log hc0.ne').div_atTop hL)
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0, hp.eventually self_mem_nhdsWithin] with t ht hpt
  have hpt' : (0 : ℝ) < p t := hpt
  have hl : Real.log (1 / p t) = -Real.log (p t) := by rw [one_div, Real.log_inv]
  have hne : Real.log (p t) ≠ 0 := fun h0 => by rw [hl, h0] at ht; simp at ht
  rw [Real.log_div (hv t).ne' hpt'.ne', hl]
  field_simp
  ring

/-- A state outside of the code: its summand divided by `ln (1/p)` tends to zero. -/
lemma sl_summand_rest (hp : Tendsto p l (𝓝[>] 0)) (K : ℝ) (u v : ι → ℝ) (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t)
    (hu0 : Tendsto u l (𝓝 0)) (hr : ∀ᶠ t in l, |Real.log (v t / u t)| ≤ K * Real.log (1 / p t)) :
    Tendsto (fun t => u t * (Real.log (u t) - Real.log (v t)) / Real.log (1 / p t)) l (𝓝 0) := by
  have hL := sl_log_atTop hp
  refine squeeze_zero_norm' ?_ (by simpa using hu0.mul_const K)
  filter_upwards [hL.eventually_gt_atTop 0, hr] with t ht hrt
  rw [Real.log_div (hv t).ne' (hu t).ne', abs_sub_comm] at hrt
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (hu t), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mpr hrt) (hu t).le

/-- The limit of `Σ_j w_j (ln w_j - ln w_{π j}) / ln (1/p)` is one. -/
lemma sl_limit [Fintype κ] (C : κ → Prop) [DecidablePred C] (π : κ → κ) (hp : Tendsto p l (𝓝[>] 0)) (w : ι → κ → ℝ)
    (hw : ∀ t j, 0 < w t j) (hw1 : ∀ t, ∑ j, w t j = 1) (K : ℝ) (hcode : ∀ᶠ t in l, ∑ j with ¬C j, w t j ≤ K * p t)
    (hfirst : ∀ j, C j → ∃ c, 0 < c ∧ Tendsto (fun t => w t (π j) / p t) l (𝓝 c))
    (hratio : ∀ j, ∀ᶠ t in l, |Real.log (w t (π j) / w t j)| ≤ K * Real.log (1 / p t)) :
    Tendsto (fun t => (∑ j, w t j * (Real.log (w t j) - Real.log (w t (π j)))) / Real.log (1 / p t)) l (𝓝 1) := by
  have hKp : Tendsto (fun t => K * p t) l (𝓝 0) := by simpa using (hp.mono_right nhdsWithin_le_nhds).const_mul K
  have hrest : Tendsto (fun t => ∑ j with ¬C j, w t j) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => Finset.sum_nonneg fun j _ => (hw t j).le) hcode hKp
  have hsingle : ∀ j, ¬C j → Tendsto (fun t => w t j) l (𝓝 0) := fun j hj =>
    squeeze_zero (fun t => (hw t j).le) (fun t => Finset.single_le_sum (f := fun j => w t j) (fun k _ => (hw t k).le) (by simpa using hj)) hrest
  have hsum : ∀ j ∈ Finset.univ, Tendsto (fun t => w t j * (Real.log (w t j) - Real.log (w t (π j))) / Real.log (1 / p t) -
      if C j then w t j else 0) l (𝓝 0) := fun j _ => by
    by_cases hj : C j
    · simp only [hj, ite_true]
      exact sl_summand_code hp _ _ (fun t => hw t j)
        (fun t => (hw1 t) ▸ Finset.single_le_sum (f := fun j => w t j) (fun k _ => (hw t k).le) (Finset.mem_univ j)) (fun t => hw t _) (hfirst j hj)
    · simp only [hj, ite_false, sub_zero]
      exact sl_summand_rest hp K _ _ (fun t => hw t j) (fun t => hw t _) (hsingle j hj) (hratio j)
  have h := ((tendsto_finsetSum _ hsum).add_const 1).sub hrest
  simp only [Finset.sum_const_zero, zero_add, sub_zero] at h
  refine h.congr fun t => ?_
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ C (w t)
  rw [hw1 t] at h1
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_div]
  linarith

end MemoryThermodynamics
