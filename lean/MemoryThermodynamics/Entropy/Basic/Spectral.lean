-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Defs

/-!
# Spectral tools for the entropy

The functional calculus of `W diag(d) W†` for a unitary `W`, traces of products of two such matrices, and the scalar inequality behind Klein's
inequality.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- a polynomial of `W diag(d) W†` is `W diag(p(d)) W†` -/
lemma eb_aeval_diag (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (W * diagonal (fun i => (d i : ℂ)) * Wᴴ) p = W * diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * Wᴴ := by
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← add_mul, ← mul_add, diagonal_add]
    simp
  | monomial k c =>
    rw [Polynomial.aeval_monomial]
    have hpow : (W * diagonal (fun i => (d i : ℂ)) * Wᴴ) ^ k = W * diagonal (fun i => (d i : ℂ) ^ k) * Wᴴ := by
      induction k with
      | zero => simp [hW']
      | succ k ih =>
        rw [pow_succ, ih]
        calc W * diagonal (fun i => (d i : ℂ) ^ k) * Wᴴ * (W * diagonal (fun i => (d i : ℂ)) * Wᴴ)
            = W * (diagonal (fun i => (d i : ℂ) ^ k) * (Wᴴ * W) * diagonal (fun i => (d i : ℂ))) * Wᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hW, Matrix.mul_one, diagonal_mul_diagonal]; simp only [pow_succ]
    rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- `W diag(d) W†` with real `d` is Hermitian -/
lemma eb_isHermitian_diag (W : Matrix n n ℂ) (d : n → ℝ) : (W * diagonal (fun i => (d i : ℂ)) * Wᴴ).IsHermitian := by
  refine isHermitian_mul_mul_conjTranspose W (isHermitian_diagonal_iff.mpr fun i => ?_)
  simp [isSelfAdjoint_iff]

/-- the functional calculus of `W diag(d) W†` for a unitary `W` -/
lemma eb_cfc_diag (f : ℝ → ℝ) (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (d : n → ℝ) :
    cfc f (W * diagonal (fun i => (d i : ℂ)) * Wᴴ) = W * diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * Wᴴ := by
  classical
  have hA := eb_isHermitian_diag W d
  set A := W * diagonal (fun i => (d i : ℂ)) * Wᴴ with hAdef
  have hfin : (spectrum ℝ A).Finite := finite_real_spectrum
  let T : Finset ℝ := hfin.toFinset ∪ Finset.univ.image d
  let p : Polynomial ℝ := Lagrange.interpolate T id f
  have hp : ∀ x ∈ T, p.eval x = f x := fun x hx => Lagrange.eval_interpolate_at_node (s := T) (v := id) f (Set.injOn_id _) hx
  have h1 : cfc f A = cfc p.eval A := cfc_congr fun x hx => (hp x (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx))).symm
  rw [h1, cfc_polynomial p A hA.isSelfAdjoint, hAdef, eb_aeval_diag W hW d p]
  congr 3
  ext i
  rw [hp (d i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

/-- spectral theorem: `A = W diag(λ) W†` with the eigenvalues `λ` -/
lemma eb_exists_diag (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ W : Matrix n n ℂ, Wᴴ * W = 1 ∧ A = W * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Wᴴ := by
  refine ⟨hA.eigenvectorUnitary, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · conv_lhs => rw [hA.spectral_theorem]
    rfl

/-- the trace of `W diag(x) W†` is the sum of `x` -/
lemma eb_trace_diag (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (x : n → ℂ) : (W * diagonal x * Wᴴ).trace = ∑ i, x i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, trace_diagonal]

/-- the product of two matrices that are diagonal in the same basis -/
lemma eb_mul_diag (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (x y : n → ℂ) :
    W * diagonal x * Wᴴ * (W * diagonal y * Wᴴ) = W * diagonal (fun i => x i * y i) * Wᴴ := by
  calc W * diagonal x * Wᴴ * (W * diagonal y * Wᴴ) = W * (diagonal x * (Wᴴ * W) * diagonal y) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one, diagonal_mul_diagonal]

/-- `ln (W diag(d) W†) = W diag(ln d) W†` -/
lemma eb_matLog_diag (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (d : n → ℝ) :
    matLog (W * diagonal (fun i => (d i : ℂ)) * Wᴴ) = W * diagonal (fun i => ((Real.log (d i) : ℝ) : ℂ)) * Wᴴ :=
  eb_cfc_diag Real.log W hW d

/-- `S(W diag(d) W†) = Σ -d ln d` -/
lemma eb_entropy_diag (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (d : n → ℝ) :
    entropy (W * diagonal (fun i => (d i : ℂ)) * Wᴴ) = ∑ i, Real.negMulLog (d i) := by
  rw [entropy, eb_matLog_diag W hW, eb_mul_diag W hW, eb_trace_diag W hW, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog, neg_mul]

/-- the entropy is the sum of `-λ ln λ` over the eigenvalues -/
lemma eb_entropy_eq_sum (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : entropy ρ = ∑ i, Real.negMulLog (hρ.eigenvalues i) := by
  obtain ⟨W, hW, h⟩ := eb_exists_diag ρ hρ
  conv_lhs => rw [h]
  exact eb_entropy_diag W hW _

/-- the eigenvalues of a state sum to one -/
lemma eb_sum_eigenvalues (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (h : ρ.trace = 1) : ∑ i, hρ.eigenvalues i = 1 := by
  have h2 := hρ.trace_eq_sum_eigenvalues
  rw [h] at h2
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  exact h2.symm

/-- the entropy as the trace of one function of the matrix -/
lemma eb_entropy_eq_cfc (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : entropy ρ = (cfc Real.negMulLog ρ).trace.re := by
  obtain ⟨W, hW, h⟩ := eb_exists_diag ρ hρ
  rw [eb_entropy_eq_sum ρ hρ]
  conv_rhs => rw [h, eb_cfc_diag _ W hW, eb_trace_diag W hW, Complex.re_sum]
  rfl

/-- `Tr (U diag(x) U†) (V diag(y) V†) = Σ |(U†V)_ij|² x_i y_j` -/
lemma eb_trace_mul_diag (U V : Matrix n n ℂ) (x y : n → ℝ) :
    (U * diagonal (fun i => (x i : ℂ)) * Uᴴ * (V * diagonal (fun i => (y i : ℂ)) * Vᴴ)).trace.re =
      ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (x i * y j) := by
  have h : (U * diagonal (fun i => (x i : ℂ)) * Uᴴ * (V * diagonal (fun i => (y i : ℂ)) * Vᴴ)).trace =
      (diagonal (fun i => (x i : ℂ)) * (Uᴴ * V) * (diagonal (fun i => (y i : ℂ)) * (Uᴴ * V)ᴴ)).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (U * (diagonal (fun i => (x i : ℂ)) * Uᴴ * V * diagonal (fun i => (y i : ℂ)) * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, diagonal_mul, conjTranspose_apply]
  have : (x i : ℂ) * (Uᴴ * V) i j * ((y j : ℂ) * star ((Uᴴ * V) i j)) = ((Complex.normSq ((Uᴴ * V) i j) * (x i * y j) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    push_cast
    ring
  rw [this, Complex.ofReal_re]

/-- the squared entries of a row of a unitary sum to one -/
lemma eb_row_sum (M : Matrix n n ℂ) (hM : M * Mᴴ = 1) (i : n) : ∑ j, Complex.normSq (M i j) = 1 := by
  have h := congrFun (congrFun hM i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, Complex.normSq (M i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  exact_mod_cast h2

/-- the squared entries of a column of a unitary sum to one -/
lemma eb_col_sum (M : Matrix n n ℂ) (hM : Mᴴ * M = 1) (j : n) : ∑ i, Complex.normSq (M i j) = 1 := by
  have h := eb_row_sum Mᴴ (by rw [conjTranspose_conjTranspose, hM]) j
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_apply, Complex.star_def, Complex.normSq_conj]

/-- the Kronecker product of two unitaries is a unitary -/
lemma eb_kronecker_unitary (U : Matrix n n ℂ) (V : Matrix a a ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

/-- `(U diag(x) U†) ⊗ (V diag(y) V†)` is diagonal in the product basis -/
lemma eb_kronecker_diag (U : Matrix n n ℂ) (V : Matrix a a ℂ) (x : n → ℂ) (y : a → ℂ) :
    (U * diagonal x * Uᴴ) ⊗ₖ (V * diagonal y * Vᴴ) = (U ⊗ₖ V) * diagonal (fun z : n × a => x z.1 * y z.2) * (U ⊗ₖ V)ᴴ := by
  rw [conjTranspose_kronecker, ← diagonal_kronecker_diagonal, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- `p ln p - p ln q - p + q = 0` only for `p = q`, and it is not negative -/
lemma eb_scalar_klein (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log p - p * Real.log q - p + q ∧ (p * Real.log p - p * Real.log q - p + q = 0 → p = q) := by
  have key : p * Real.log p - p * Real.log q - p + q = q * (p / q * Real.log (p / q) - (p / q - 1)) := by
    rcases hp.eq_or_lt with rfl | hp'
    · simp
    · rw [Real.log_div hp'.ne' hq.ne']
      field_simp
      ring
  have hx : 0 ≤ p / q := div_nonneg hp hq.le
  rw [key]
  refine ⟨mul_nonneg hq.le (sub_nonneg.mpr (Real.self_sub_one_le_mul_log hx)), fun h => ?_⟩
  by_contra hne
  have h1 : p / q ≠ 1 := fun h => hne ((div_eq_one_iff_eq hq.ne').mp h)
  have := mul_pos hq (sub_pos.mpr (Real.self_sub_one_lt_mul_log hx h1))
  exact this.ne' h

end MemoryThermodynamics
