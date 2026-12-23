-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Qubit.Site

/-!
# Entropy of `M M†` and `M† M`, and the Gram matrix of a split state

For `ρ = A A†` on `N` qubits and a site `i`, the matrix `B = klSplit i A` with the entries `B x (a, k) = A (extend i a x) k`
gives `ρ_{Q∖i} = B B†`, and `B† B` has the blocks `A† (|a⟩⟨b|)_i A`. Both have the same entropy.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

section General
variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- one real polynomial gives the logarithms of two Hermitian matrices -/
lemma kl_exists_poly (A : Matrix n n ℂ) (B : Matrix a a ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ q : Polynomial ℝ, matLog A = Polynomial.aeval A q ∧ matLog B = Polynomial.aeval B q := by
  classical
  have hfin : (spectrum ℝ A ∪ spectrum ℝ B).Finite := A.finite_real_spectrum.union B.finite_real_spectrum
  have hval : ∀ x ∈ spectrum ℝ A ∪ spectrum ℝ B, Real.log x = (Lagrange.interpolate hfin.toFinset id Real.log).eval x := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node (s := hfin.toFinset) (v := id) Real.log Function.injective_id.injOn
      (hfin.mem_toFinset.2 hx)
    exact this.symm
  refine ⟨Lagrange.interpolate hfin.toFinset id Real.log, ?_, ?_⟩
  · rw [matLog, ← cfc_polynomial _ A hA.isSelfAdjoint]
    exact cfc_congr fun x hx => hval x (Or.inl hx)
  · rw [matLog, ← cfc_polynomial _ B hB.isSelfAdjoint]
    exact cfc_congr fun x hx => hval x (Or.inr hx)

/-- `q(M M†) M = M q(M† M)` for a polynomial -/
lemma kl_aeval_mul (M : Matrix n a ℂ) (q : Polynomial ℝ) :
    Polynomial.aeval (M * Mᴴ) q * M = M * Polynomial.aeval (Mᴴ * M) q := by
  have hpow : ∀ k : ℕ, (M * Mᴴ) ^ k * M = M * (Mᴴ * M) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', Matrix.mul_assoc, ih]; simp only [Matrix.mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k c => simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]

/-- `M M†` and `M† M` have the same entropy -/
lemma kl_entropy_mul_conjTranspose (M : Matrix n a ℂ) : entropy (M * Mᴴ) = entropy (Mᴴ * M) := by
  obtain ⟨q, h1, h2⟩ := kl_exists_poly (M * Mᴴ) (Mᴴ * M) (isHermitian_mul_conjTranspose_self M) (isHermitian_conjTranspose_mul_self M)
  rw [entropy, entropy, h1, h2, Matrix.mul_assoc Mᴴ, ← kl_aeval_mul, Matrix.mul_assoc M, Matrix.trace_mul_comm M, Matrix.mul_assoc]

/-- `q(Aᵀ) = q(A)ᵀ` for a polynomial -/
lemma kl_aeval_transpose (A : Matrix n n ℂ) (q : Polynomial ℝ) : Polynomial.aeval Aᵀ q = (Polynomial.aeval A q)ᵀ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.transpose_add, hp, hq]
  | monomial k c => simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.transpose_pow]

/-- the transposed matrix has the same entropy -/
lemma kl_entropy_transpose (A : Matrix n n ℂ) (hA : A.IsHermitian) : entropy Aᵀ = entropy A := by
  obtain ⟨q, h1, h2⟩ := kl_exists_poly A Aᵀ hA hA.transpose
  rw [entropy, entropy, h1, h2, kl_aeval_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- a positive semidefinite matrix has a Hermitian square root -/
lemma kl_exists_sqrt (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : ∃ A : Matrix n n ℂ, Aᴴ = A ∧ A * A = ρ :=
  ⟨CFC.sqrt ρ, (CFC.sqrt_nonneg ρ).posSemidef.isHermitian, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg⟩

end General

variable {N : ℕ}

/-- a sum over all basis states is a double sum over the site and the rest -/
lemma kl_sum_extend {M : Type*} [AddCommMonoid M] (i : Fin N) (f : (Fin N → Fin 2) → M) : ∑ y, f y = ∑ b, ∑ x, f (extend i b x) := by
  rw [← (Equiv.funSplitAt i (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma kl_extend_same (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) : extend i b x i = b := by
  simp [extend, Equiv.funSplitAt, Equiv.piSplitAt]

lemma kl_extend_ne (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) (j : {j // j ≠ i}) : extend i b x j = x j := by
  simp [extend, Equiv.funSplitAt, Equiv.piSplitAt, j.2]

/-- the entries of a site operator after the split -/
lemma kl_siteOp_extend (i : Fin N) (E : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) (x y : {j // j ≠ i} → Fin 2) :
    siteOp i E (extend i a x) (extend i b y) = if x = y then E a b else 0 := by
  have h : (∀ j, j ≠ i → extend i a x j = extend i b y j) ↔ x = y := by
    constructor
    · intro h
      ext j
      have := h j j.2
      rw [kl_extend_ne, kl_extend_ne] at this
      rw [this]
    · rintro rfl j hj
      rw [kl_extend_ne i a x ⟨j, hj⟩, kl_extend_ne i b x ⟨j, hj⟩]
  simp only [siteOp, Matrix.of_apply, h, kl_extend_same]

/-- the matrix `B x (a, k) = A (extend i a x) k` -/
def klSplit {κ : Type*} (i : Fin N) (A : Matrix (Fin N → Fin 2) κ ℂ) : Matrix ({j // j ≠ i} → Fin 2) (Fin 2 × κ) ℂ :=
  .of fun x p => A (extend i p.1 x) p.2

section Split
variable {κ : Type*}

/-- `B B†` is the reduced state of the rest -/
lemma kl_split_mul_conjTranspose [Fintype κ] (i : Fin N) (A : Matrix (Fin N → Fin 2) κ ℂ) : klSplit i A * (klSplit i A)ᴴ = dropSite i (A * Aᴴ) := by
  ext x y
  simp [klSplit, dropSite, Matrix.mul_apply, Fintype.sum_prod_type]

/-- the blocks of `B† B` -/
lemma kl_split_gram (i : Fin N) (A : Matrix (Fin N → Fin 2) κ ℂ) (a b : Fin 2) (k l : κ) :
    ((klSplit i A)ᴴ * klSplit i A) (a, k) (b, l) = (Aᴴ * siteOp i (Matrix.single a b 1) * A) k l := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, kl_sum_extend i]
  simp only [Matrix.mul_apply, kl_sum_extend i, kl_siteOp_extend, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [klSplit, Matrix.single_apply, ite_and]

/-- the trace of `B† B` over the site is `A† A` -/
lemma kl_traceFst_gram (i : Fin N) (A : Matrix (Fin N → Fin 2) κ ℂ) : traceFst ((klSplit i A)ᴴ * klSplit i A) = Aᴴ * A := by
  ext k l
  simp only [traceFst, Matrix.of_apply, Matrix.mul_apply, kl_sum_extend i, Matrix.conjTranspose_apply, klSplit]

/-- the entropy of the rest is the entropy of `B† B` -/
lemma kl_entropy_dropSite [Fintype κ] [DecidableEq κ] (i : Fin N) (A : Matrix (Fin N → Fin 2) κ ℂ) :
    entropy (dropSite i (A * Aᴴ)) = entropy ((klSplit i A)ᴴ * klSplit i A) := by
  rw [← kl_split_mul_conjTranspose, kl_entropy_mul_conjTranspose]

end Split

end MemoryThermodynamics
