-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic

/-!
# Distributions of bits: marginals of products, the divergence from a product distribution, Jensen for the binary divergence
-/

public section

open Matrix

namespace MemoryThermodynamics

/-- a sum over the two values of a bit -/
lemma ic_sum_bit (g : ZMod 2 → ℝ) : ∑ b, g b = g 0 + g 1 := Fin.sum_univ_two g

/-- a sum over all bit strings of a product is the product of the sums -/
lemma ic_sum_prod {κ : Type*} [Fintype κ] [DecidableEq κ] (g : κ → ZMod 2 → ℝ) : ∑ t : κ → ZMod 2, ∏ a, g a (t a) = ∏ a, (g a 0 + g a 1) := by
  have h := (Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset (ZMod 2))) g).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact Finset.prod_congr rfl fun a _ => ic_sum_bit (g a)

/-- the marginal of a product distribution on the bits in `A` is the product over `A` -/
lemma ic_marginal_prod {m : ℕ} (v : Fin m → ZMod 2 → ℝ) (hv : ∀ a, v a 0 + v a 1 = 1) (A : Finset (Fin m)) (t : A → ZMod 2) :
    (∑ s : Fin m → ZMod 2, if ∀ a : A, s a = t a then ∏ a, v a (s a) else 0) = ∏ a : A, v a (t a) := by
  set G : Fin m → ZMod 2 → ℝ := fun a b => if h : a ∈ A then (if b = t ⟨a, h⟩ then v a b else 0) else v a b with hG
  have h1 : ∀ s : Fin m → ZMod 2, (if ∀ a : A, s a = t a then ∏ a, v a (s a) else 0) = ∏ a, G a (s a) := by
    intro s
    split_ifs with h
    · refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ A
      · simp only [hG, ha, dite_eq_left]
        rw [ite_eq_left (h ⟨a, ha⟩)]
      · simp only [hG, ha, dite_eq_right, not_false_eq_true]
    · push Not at h
      obtain ⟨a, ha⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ (a : Fin m)) ?_).symm
      simp only [hG, a.2, dite_eq_left]
      rw [ite_eq_right ha]
  have h2 : ∀ a, G a 0 + G a 1 = if h : a ∈ A then v a (t ⟨a, h⟩) else 1 := by
    intro a
    rw [← ic_sum_bit]
    by_cases ha : a ∈ A
    · simp only [hG, ha, dite_eq_left, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [hG, ha, dite_eq_right, not_false_eq_true]
      rw [ic_sum_bit, hv]
  rw [Finset.sum_congr rfl fun s _ => h1 s, ic_sum_prod, Finset.prod_congr rfl fun a _ => h2 a,
    ← Finset.prod_subset (Finset.subset_univ A) fun a _ ha => dite_eq_right ha, ← Finset.prod_attach, Finset.univ_eq_attach]
  exact Finset.prod_congr rfl fun a _ => dite_eq_left a.2

/-- the marginal of a product distribution on one bit -/
lemma ic_marginal_prod_one {m : ℕ} (v : Fin m → ZMod 2 → ℝ) (hv : ∀ a, v a 0 + v a 1 = 1) (a : Fin m) (b : ZMod 2) :
    (∑ s : Fin m → ZMod 2, if s a = b then ∏ c, v c (s c) else 0) = v a b := by
  have h := ic_marginal_prod v hv {a} fun _ => b
  rw [Finset.prod_coe_sort {a} fun x => v x b, Finset.prod_singleton] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl
  simp

/-- **superadditivity:** the divergence from a product distribution of bits is at least the sum of the binary divergences of the marginals -/
lemma ic_superadditive {κ : Type*} [Fintype κ] [DecidableEq κ] (P : (κ → ZMod 2) → ℝ) (hP : ∀ t, 0 ≤ P t) (hP1 : ∑ t, P t = 1)
    (p q : κ → ℝ) (hp : ∀ a, p a = ∑ t, if t a = 1 then P t else 0) (hq : ∀ a, 0 < q a ∧ q a < 1) :
    ∑ a, binaryKL (p a) (q a) ≤ klDivergence P fun t => ∏ a, if t a = 0 then 1 - q a else q a := by
  set r : κ → ZMod 2 → ℝ := fun a b => if b = 0 then 1 - p a else p a with hr
  set Q : κ → ZMod 2 → ℝ := fun a b => if b = 0 then 1 - q a else q a with hQ
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hQpos : ∀ a b, 0 < Q a b := by
    intro a b
    simp only [hQ]
    split_ifs
    · linarith [(hq a).2]
    · exact (hq a).1
  have hr1 : ∀ a, r a 0 + r a 1 = 1 := fun a => by simp [hr, h10]
  have hrP : ∀ a b, r a b = ∑ t, if t a = b then P t else 0 := by
    intro a b
    have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h1 : r a 1 = ∑ t, if t a = 1 then P t else 0 := by simp [hr, h10, hp]
    rcases hb b with rfl | rfl
    · have h2 : (∑ t, if t a = 0 then P t else 0) + (∑ t, if t a = 1 then P t else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hP1]
        refine Finset.sum_congr rfl fun t _ => ?_
        rcases hb (t a) with h | h <;> simp [h, h10]
      linarith [hr1 a]
    · exact h1
  have hrle : ∀ a t, P t ≤ r a (t a) := by
    intro a t
    rw [hrP]
    refine le_trans (by simp) (Finset.single_le_sum (f := fun t' => if t' a = t a then P t' else 0) (fun t' _ => ?_) (Finset.mem_univ t))
    split_ifs
    · exact hP t'
    · exact le_rfl
  have hr0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    rw [hrP]
    refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · exact hP t
    · exact le_rfl
  -- the pointwise inequality
  have key : ∀ t, P t - ∏ a, r a (t a) ≤ P t * Real.log (P t / ∏ a, Q a (t a)) - ∑ a, P t * Real.log (r a (t a) / Q a (t a)) := by
    intro t
    rcases (hP t).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [zero_mul, Finset.sum_const_zero, sub_zero, zero_sub, neg_nonpos]
      exact Finset.prod_nonneg fun a _ => hr0 a _
    · have hrpos : ∀ a, 0 < r a (t a) := fun a => h0.trans_le (hrle a t)
      have h1 := (eb_scalar_klein (P t) (∏ a, r a (t a)) h0.le (Finset.prod_pos fun a _ => hrpos a)).1
      rw [← Finset.mul_sum, Real.log_div h0.ne' (Finset.prod_pos fun a _ => hQpos a _).ne',
        Finset.sum_congr rfl fun a _ => Real.log_div (hrpos a).ne' (hQpos a (t a)).ne', Finset.sum_sub_distrib,
        ← Real.log_prod fun a _ => (hrpos a).ne', ← Real.log_prod fun a _ => (hQpos a (t a)).ne']
      linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => key t
  rw [Finset.sum_sub_distrib, hP1, ic_sum_prod r, Finset.prod_eq_one fun a _ => hr1 a, sub_self, Finset.sum_sub_distrib, sub_nonneg,
    Finset.sum_comm] at hsum
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hsum
  have h3 : ∀ t : κ → ZMod 2, P t * Real.log (r a (t a) / Q a (t a)) = ∑ b, (if t a = b then P t else 0) * Real.log (r a b / Q a b) := by
    intro t
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← hrP]
  rw [ic_sum_bit, binaryKL]
  simp only [hr, hQ, ite_true, h10, ite_false]
  ring

/-- the binary divergence is convex in the first argument -/
lemma ic_binaryKL_convex (q : ℝ) (hq : 0 < q) (hq1 : q < 1) : ConvexOn ℝ (Set.Icc 0 1) fun x => binaryKL x q := by
  have h1 : ∀ x y : ℝ, 0 < y → x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
    intro x y hy
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.log_div hx hy.ne', mul_sub]
  have h2 : (fun x => binaryKL x q) = -Real.binEntropy + fun x => x * (Real.log (1 - q) - Real.log q) - Real.log (1 - q) := by
    funext x
    rw [Pi.add_apply, Pi.neg_apply, binaryKL, h1 x q hq, h1 (1 - x) (1 - q) (by linarith), Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.negMulLog]
    ring
  rw [h2]
  refine Real.strictConcave_binEntropy.concaveOn.neg.add ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination (-Real.log (1 - q)) * hab.symm

/-- Jensen for the binary divergence -/
lemma ic_jensen {κ : Type*} (A : Finset κ) (hA : A.Nonempty) (p : κ → ℝ) (hp : ∀ a ∈ A, p a ∈ Set.Icc (0 : ℝ) 1) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    A.card * binaryKL ((∑ a ∈ A, p a) / A.card) q ≤ ∑ a ∈ A, binaryKL (p a) q := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h := (ic_binaryKL_convex q hq hq1).map_sum_le (t := A) (w := fun _ => (A.card : ℝ)⁻¹) (p := p) (fun _ _ => (inv_pos.mpr hc).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) hp
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [div_eq_inv_mul]
  calc (A.card : ℝ) * binaryKL ((A.card : ℝ)⁻¹ * ∑ a ∈ A, p a) q ≤ A.card * ((A.card : ℝ)⁻¹ * ∑ a ∈ A, binaryKL (p a) q) :=
        mul_le_mul_of_nonneg_left h hc.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end MemoryThermodynamics
