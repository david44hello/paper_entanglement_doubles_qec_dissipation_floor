-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic
public import MemoryThermodynamics.Code.Stabilizer
public import MemoryThermodynamics.Main.IndependentChecks.Probability

/-!
# The Gibbs state of independent checks: functional calculus on the sectors, sector dimensions, populations
-/

public section

open Matrix
open scoped ComplexOrder

namespace MemoryThermodynamics

/-- the functional calculus of a combination of orthogonal projections that sum to one -/
lemma ic_cfc_sum {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (f : ℝ → ℝ) (E : ι → ℝ) (Q : ι → Matrix n n ℂ)
    (hH : ∀ s, (Q s).IsHermitian) (hQ : ∀ s, Q s * Q s = Q s) (hne : ∀ s t, s ≠ t → Q s * Q t = 0) (h1 : ∑ s, Q s = 1) :
    cfc f (∑ s, (E s : ℂ) • Q s) = ∑ s, ((f (E s) : ℝ) : ℂ) • Q s := by
  classical
  have hA : (∑ s, (E s : ℂ) • Q s).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [conjTranspose_smul, hH s, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨W, hW, h⟩ := eb_exists_diag _ hA
  set d := hA.eigenvalues
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hQA : ∀ s, Q s * (∑ t, (E t : ℂ) • Q t) = (E s : ℂ) • Q s := by
    intro s
    rw [Matrix.mul_sum, Finset.sum_eq_single s, Matrix.mul_smul, hQ]
    · intro t _ ht
      rw [Matrix.mul_smul, hne s t ht.symm, smul_zero]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hAW : (∑ t, (E t : ℂ) • Q t) * W = W * diagonal fun i => (d i : ℂ) := by
    conv_lhs => rw [h]
    rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have h2 : ∀ s, (E s : ℂ) • (Q s * W) = Q s * W * diagonal fun i => (d i : ℂ) := by
    intro s
    rw [← Matrix.smul_mul, ← hQA, Matrix.mul_assoc, hAW, Matrix.mul_assoc]
  have h3 : ∀ s, ((f (E s) : ℝ) : ℂ) • (Q s * W) = Q s * W * diagonal fun i => ((f (d i) : ℝ) : ℂ) := by
    intro s
    ext x i
    have h4 := congrFun (congrFun (h2 s) x) i
    rw [Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, mul_comm] at h4
    rw [Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, mul_comm]
    rcases eq_or_ne ((Q s * W) x i) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · rw [Complex.ofReal_injective (mul_left_cancel₀ h0 h4)]
  have h5 : (∑ s, ((f (E s) : ℝ) : ℂ) • Q s) * W = W * diagonal fun i => ((f (d i) : ℝ) : ℂ) := by
    rw [Matrix.sum_mul, Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mul, h3 s], ← Matrix.sum_mul, ← Matrix.sum_mul, h1, Matrix.one_mul]
  rw [h, eb_cfc_diag f W hW, ← h5, Matrix.mul_assoc, hW', Matrix.mul_one]

variable {N m : ℕ}

namespace Checks
variable (S : Checks N m)

/-- the Hamiltonian takes the value `-Σ_a J_a (-1)^{s_a}` on the sector `s` -/
lemma ic_hamiltonian_eq (J : Fin m → ℝ) :
    S.hamiltonian J = ∑ s, ((-∑ a, J a * (-1 : ℝ) ^ (s a).val : ℝ) : ℂ) • S.sector s := by
  rw [← Matrix.mul_one (S.hamiltonian J), ← S.sum_sector, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hamiltonian, Matrix.neg_mul, Matrix.sum_mul, Complex.ofReal_neg, neg_smul, Complex.ofReal_sum, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, S.check_mul_sector, smul_smul]
  push_cast
  rfl

/-- a function of the Hamiltonian, sector by sector -/
lemma ic_cfc_hamiltonian (f : ℝ → ℝ) (J : Fin m → ℝ) :
    cfc f (S.hamiltonian J) = ∑ s, ((f (-∑ a, J a * (-1 : ℝ) ^ (s a).val) : ℝ) : ℂ) • S.sector s := by
  rw [ic_hamiltonian_eq]
  exact ic_cfc_sum f _ _ S.sector_isHermitian S.sector_mul_self S.sector_mul_of_ne S.sum_sector

/-- all sectors of independent checks have the same dimension `2^N / 2^m` -/
lemma ic_trace_sector (hS : S.Independent) (s : Fin m → ZMod 2) : (S.sector s).trace = ((2 ^ N / 2 ^ m : ℝ) : ℂ) := by
  rw [S.st_sector_eq_sum, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single ∅]
  · have h : S.elem ∅ = 1 := by
      rw [elem]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      simp
    rw [h, Finset.prod_empty, one_smul, Matrix.trace_one]
    simp [div_eq_inv_mul]
  · intro A _ hA
    obtain ⟨e, p, he, h⟩ := S.st_elem_eq A
    have h2 := hS A (Finset.nonempty_iff_ne_empty.mpr hA)
    rw [Matrix.trace_smul, h, Matrix.trace_smul, st_trace_pauliString, ite_eq_right, smul_zero, smul_zero]
    rintro rfl
    rw [h, st_pauliString_zero] at h2
    rcases he with rfl | rfl
    · exact h2.1 (one_smul _ _)
    · exact h2.2 (neg_one_smul _ _)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- the population of a sector in a combination of the sectors -/
lemma ic_pop_sum (hS : S.Independent) (g : (Fin m → ZMod 2) → ℝ) (s : Fin m → ZMod 2) :
    S.pop (∑ t, (g t : ℂ) • S.sector t) s = g s * (2 ^ N / 2 ^ m) := by
  rw [pop, Matrix.mul_sum, Finset.sum_eq_single s, Matrix.mul_smul, S.sector_mul_self, Matrix.trace_smul, S.ic_trace_sector hS, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro t _ ht
    rw [Matrix.mul_smul, S.sector_mul_of_ne s t ht.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- the populations of the sectors sum to the trace -/
lemma ic_sum_pop (ρ : Op N) : ∑ s, S.pop ρ s = ρ.trace.re := by
  simp only [pop]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, S.sum_sector, Matrix.one_mul]

/-- the populations of a positive semidefinite matrix are not negative -/
lemma ic_pop_nonneg (ρ : Op N) (hρ : ρ.PosSemidef) (s : Fin m → ZMod 2) : 0 ≤ S.pop ρ s := by
  have h1 : (S.sector s * ρ).trace = (S.sector s * ρ * (S.sector s)ᴴ).trace := by
    rw [S.sector_isHermitian s, Matrix.trace_mul_comm (S.sector s * ρ), ← Matrix.mul_assoc, S.sector_mul_self]
  rw [pop, h1]
  exact (Complex.le_def.mp (hρ.mul_mul_conjTranspose_same (S.sector s)).trace_nonneg).1

/-- the defect probability of a check is the population of the sectors where the check is violated -/
lemma ic_defect_eq (ρ : Op N) (a : Fin m) : S.defect ρ a = ∑ s, if s a = 1 then S.pop ρ s else 0 := by
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h3 : (1 : ZMod 2).val = 1 := by decide
  have h1 : (2⁻¹ : ℂ) • (1 - S.check a) = ∑ s, if s a = 1 then S.sector s else 0 := by
    rw [← Matrix.mul_one ((2⁻¹ : ℂ) • (1 - S.check a)), ← S.sum_sector, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [S.sum_sector, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, S.check_mul_sector]
    rcases hb (s a) with h | h
    · simp [h, h01]
    · rw [ite_eq_left h, h, h3, pow_one, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [defect, h1, Matrix.trace_mul_comm, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · simp

/-- an average over the outcomes of the checks in `A` is an average over the sectors -/
lemma ic_sum_outcomes (ρ : Op N) (A : Finset (Fin m)) (F : (A → ZMod 2) → ℝ) :
    ∑ t, F t * S.outcomes ρ A t = ∑ s, F (fun a => s a) * S.pop ρ s := by
  simp only [outcomes, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single fun a : A => s a, ite_eq_left fun _ => rfl]
  · intro t _ ht
    rw [ite_eq_right fun h => ht (funext h).symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **the populations of the Gibbs state are a product** -/
lemma ic_pop_gibbs (hS : S.Independent) (J : Fin m → ℝ) (β : ℝ) (s : Fin m → ZMod 2) :
    S.pop (gibbs β (S.hamiltonian J)) s =
      ∏ a, if s a = 0 then 1 - 1 / (1 + Real.exp (2 * β * J a)) else 1 / (1 + Real.exp (2 * β * J a)) := by
  set u : Fin m → ZMod 2 → ℝ := fun a b => Real.exp (β * J a * (-1 : ℝ) ^ b.val) with hu
  set d : ℝ := 2 ^ N / 2 ^ m with hd
  have hd0 : 0 < d := by positivity
  have hK : cfc (fun x : ℝ => Real.exp (-β * x)) (S.hamiltonian J) = ∑ t, ((∏ a, u a (t a) : ℝ) : ℂ) • S.sector t := by
    rw [ic_cfc_hamiltonian]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    rw [← Real.exp_sum]
    congr 1
    rw [neg_mul_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  have htr : (cfc (fun x : ℝ => Real.exp (-β * x)) (S.hamiltonian J)).trace = (((∏ a, (u a 0 + u a 1)) * d : ℝ) : ℂ) := by
    rw [hK, Matrix.trace_sum, ← ic_sum_prod, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.trace_smul, S.ic_trace_sector hS, smul_eq_mul, ← Complex.ofReal_mul]
  have hG : gibbs β (S.hamiltonian J) = ∑ t, ((((∏ a, (u a 0 + u a 1)) * d)⁻¹ * ∏ a, u a (t a) : ℝ) : ℂ) • S.sector t := by
    rw [gibbs, htr, hK, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [hG, S.ic_pop_sum hS, ← hd]
  have h1 : ((∏ a, (u a 0 + u a 1)) * d)⁻¹ * (∏ a, u a (s a)) * d = ∏ a, u a (s a) / (u a 0 + u a 1) := by
    rw [Finset.prod_div_distrib, mul_inv]
    field_simp
  rw [h1]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h3 : (1 : ZMod 2).val = 1 := by decide
  have h4 : u a 0 = Real.exp (β * J a) := by simp [hu]
  have h5 : u a 1 = (Real.exp (β * J a))⁻¹ := by simp [hu, h3, Real.exp_neg]
  have h6 : Real.exp (2 * β * J a) = Real.exp (β * J a) * Real.exp (β * J a) := by rw [← Real.exp_add]; ring_nf
  have h7 := Real.exp_pos (β * J a)
  rcases hb (s a) with h | h
  · rw [h, ite_eq_left rfl, h4, h5, h6]
    field_simp
    ring
  · rw [h, ite_eq_right h10, h4, h5, h6]
    field_simp
    ring

end Checks

end MemoryThermodynamics
