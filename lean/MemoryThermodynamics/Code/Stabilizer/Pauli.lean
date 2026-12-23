-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Qubit.Site

/-!
# Product operators and Pauli strings: products, adjoints, traces
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ## Product operators -/

/-- product operators are multiplied site by site -/
lemma st_productOp_mul (σ τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : productOp σ * productOp τ = productOp fun i => σ i * τ i := by
  ext x y
  simp only [productOp, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- the product operator of the identities is the identity -/
lemma st_productOp_one : productOp (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [productOp, Matrix.of_apply, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, funext_iff, Finset.mem_univ, true_imp_iff]

/-- scalars at the sites multiply -/
lemma st_productOp_smul (c : Fin N → ℂ) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    productOp (fun i => c i • σ i) = (∏ i, c i) • productOp σ := by
  ext x y
  simp only [productOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- the adjoint of a product operator is taken site by site -/
lemma st_productOp_conjTranspose (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : (productOp σ)ᴴ = productOp fun i => (σ i)ᴴ := by
  ext x y
  simp only [productOp, Matrix.of_apply, conjTranspose_apply, star_prod]

/-- the trace of a product operator is the product of the traces -/
lemma st_trace_productOp (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : (productOp σ).trace = ∏ i, (σ i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, productOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- a one-site operator is the product operator with the identity at the other sites -/
lemma st_siteOp_eq (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) : siteOp i A = productOp (Function.update (fun _ => 1) i A) := by
  ext x y
  simp only [siteOp, productOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply]), Finset.prod_ite_zero]
  simp

/-! ## The four Pauli matrices -/

/-- the square of a Pauli matrix is the identity -/
lemma st_pauli_mul_self (a : Fin 4) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli matrices are Hermitian -/
lemma st_pauli_conjTranspose (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

/-- two Pauli matrices commute or anticommute -/
lemma st_pauli_comm (a b : Fin 4) : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ pauli a * pauli b = e • (pauli b * pauli a) := by
  by_cases h : a = 0 ∨ b = 0 ∨ a = b
  · refine ⟨1, Or.inl rfl, ?_⟩
    rcases h with rfl | rfl | rfl <;> simp [pauli]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    fin_cases a <;> fin_cases b <;> simp at h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- the product of two Pauli matrices is a scalar times a Pauli matrix -/
lemma st_pauli_mul (a b : Fin 4) : ∃ (c : ℂ) (r : Fin 4), pauli a * pauli b = c • pauli r := by
  by_cases ha : a = 0
  · exact ⟨1, b, by subst ha; simp [pauli]⟩
  by_cases hb : b = 0
  · exact ⟨1, a, by subst hb; simp [pauli]⟩
  by_cases h : a = b
  · exact ⟨1, 0, by subst h; rw [st_pauli_mul_self]; simp [pauli]⟩
  fin_cases a <;> fin_cases b <;> simp at h ha hb
  · refine ⟨Complex.I, 3, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-Complex.I, 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-Complex.I, 3, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨Complex.I, 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨Complex.I, 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-Complex.I, 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli matrices are orthogonal for the trace -/
lemma st_trace_pauli_mul (a b : Fin 4) : (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.trace, Fin.sum_univ_two] <;> norm_num

/-! ## Pauli strings -/

/-- the string of zeros is the identity -/
lemma st_pauliString_zero : pauliString (fun _ : Fin N => 0) = 1 := by
  rw [pauliString, ← st_productOp_one]
  rfl

/-- the square of a Pauli string is the identity -/
lemma st_pauliString_mul_self (p : Fin N → Fin 4) : pauliString p * pauliString p = 1 := by
  rw [pauliString, st_productOp_mul]
  simp only [st_pauli_mul_self]
  exact st_productOp_one

/-- Pauli strings are Hermitian -/
lemma st_pauliString_conjTranspose (p : Fin N → Fin 4) : (pauliString p)ᴴ = pauliString p := by
  rw [pauliString, st_productOp_conjTranspose]
  simp only [st_pauli_conjTranspose]

/-- two Pauli strings commute or anticommute -/
lemma st_pauliString_comm (p q : Fin N → Fin 4) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ pauliString p * pauliString q = e • (pauliString q * pauliString p) := by
  choose e he h using fun i => st_pauli_comm (p i) (q i)
  refine ⟨∏ i, e i, ?_, ?_⟩
  · refine Finset.prod_induction _ (fun z : ℂ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun i _ => he i
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  · rw [pauliString, pauliString, st_productOp_mul, st_productOp_mul, ← st_productOp_smul]
    simp only [h]

/-- the product of two Pauli strings is a scalar times a Pauli string -/
lemma st_pauliString_mul (p q : Fin N → Fin 4) : ∃ (c : ℂ) (r : Fin N → Fin 4), pauliString p * pauliString q = c • pauliString r := by
  choose c r h using fun i => st_pauli_mul (p i) (q i)
  refine ⟨∏ i, c i, r, ?_⟩
  rw [pauliString, pauliString, pauliString, st_productOp_mul, ← st_productOp_smul]
  simp only [h]

/-- Pauli strings are orthogonal for the trace -/
lemma st_trace_pauliString_mul (p q : Fin N → Fin 4) : (pauliString p * pauliString q).trace = if p = q then 2 ^ N else 0 := by
  rw [pauliString, pauliString, st_productOp_mul, st_trace_productOp]
  simp only [st_trace_pauli_mul, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, funext_iff, Finset.mem_univ, true_imp_iff]

/-- a Pauli string that is not the identity has trace 0 -/
lemma st_trace_pauliString (p : Fin N → Fin 4) : (pauliString p).trace = if p = fun _ => 0 then 2 ^ N else 0 := by
  rw [← st_trace_pauliString_mul, st_pauliString_zero, Matrix.mul_one]

/-- a Pauli operator at one site is a Pauli string -/
lemma st_pauliAt_eq (i : Fin N) (α : Fin 3) : pauliAt i α = pauliString (Function.update (fun _ => 0) i α.succ) := by
  rw [pauliAt, st_siteOp_eq, pauliString]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp only [Function.update_of_ne hj]; rfl

/-- the square of a Pauli operator at one site is the identity -/
lemma st_pauliAt_mul_self (i : Fin N) (α : Fin 3) : pauliAt i α * pauliAt i α = 1 := by
  rw [st_pauliAt_eq, st_pauliString_mul_self]

end MemoryThermodynamics
