-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Production

/-!
# Partial traces, amplified generators and product references
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a r : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]

/-! ## Generators on products -/

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] in
lemma dv_ampl_apply (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) (x y : n × a) :
    ampl 𝓛 ρ x y = 𝓛 (.of fun i j => ρ (i, x.2) (j, y.2)) x.1 y.1 := rfl

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] in
lemma dv_amplSnd_apply (𝓚 : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) (ρ : Matrix (n × a) (n × a) ℂ) (x y : n × a) :
    amplSnd 𝓚 ρ x y = 𝓚 (.of fun i j => ρ (x.1, i) (y.1, j)) x.2 y.2 := rfl

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] in
lemma dv_ampl_kronecker (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix a a ℂ) : ampl 𝓛 (A ⊗ₖ B) = 𝓛 A ⊗ₖ B := by
  ext x y
  have h : (Matrix.of fun i j => (A ⊗ₖ B) (i, x.2) (j, y.2)) = B x.2 y.2 • A := by
    ext i j
    simp [mul_comm]
  rw [dv_ampl_apply, h, map_smul]
  simp [mul_comm]

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] in
lemma dv_amplSnd_kronecker (𝓚 : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) (A : Matrix n n ℂ) (B : Matrix a a ℂ) : amplSnd 𝓚 (A ⊗ₖ B) = A ⊗ₖ 𝓚 B := by
  ext x y
  have h : (Matrix.of fun i j => (A ⊗ₖ B) (x.1, i) (y.1, j)) = A x.1 y.1 • B := by
    ext i j
    simp
  rw [dv_amplSnd_apply, h, map_smul]
  simp

omit [Fintype n] [DecidableEq n] [DecidableEq a] in
lemma dv_traceSnd_ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) : traceSnd (ampl 𝓛 ρ) = 𝓛 (traceSnd ρ) := by
  have h : traceSnd ρ = ∑ x, Matrix.of fun i j => ρ (i, x) (j, x) := by
    ext i j
    simp [traceSnd, Matrix.sum_apply]
  rw [h, map_sum]
  ext i j
  simp [traceSnd, Matrix.sum_apply, dv_ampl_apply]

omit [Fintype a] [DecidableEq a] in
lemma dv_traceFst_ampl {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (ρ : Matrix (n × a) (n × a) ℂ) : traceFst (ampl 𝓛 ρ) = 0 := by
  ext x y
  exact h.trace_eq_zero (.of fun i j => ρ (i, x) (j, y))

/-! ## The trace against a product operator -/

omit [DecidableEq n] in
lemma dv_trace_mul_left (X : Matrix (n × a) (n × a) ℂ) (A : Matrix n n ℂ) : (X * (A ⊗ₖ (1 : Matrix a a ℂ))).trace = (traceSnd X * A).trace := by
  simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, traceSnd, of_apply, Finset.sum_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq a] in
lemma dv_trace_mul_right (X : Matrix (n × a) (n × a) ℂ) (B : Matrix a a ℂ) : (X * ((1 : Matrix n n ℂ) ⊗ₖ B)).trace = (traceFst X * B).trace := by
  simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, traceFst, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-! ## The entropy production against a product reference -/

/-- the reference state of the ancilla drops out of the entropy production -/
lemma dv_entProd_ampl {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : σ.PosDef) (τ : Matrix a a ℂ) (hτ : τ.PosDef)
    (ρ : Matrix (n × a) (n × a) ℂ) :
    entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ = -(ampl 𝓛 ρ * matLog ρ).trace.re + (𝓛 (traceSnd ρ) * matLog σ).trace.re := by
  rw [entProd, matLog_kronecker σ τ hσ hτ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_add, Matrix.trace_add, dv_trace_mul_left, dv_trace_mul_right,
    dv_traceSnd_ampl, dv_traceFst_ampl h𝓛, Matrix.zero_mul, Matrix.trace_zero, add_zero, Complex.sub_re]
  ring

/-- the relative entropy to `σ ⊗ ρ_2` is the mutual information plus the relative entropy of the first system -/
lemma dv_relEnt_prod (σ : Matrix n n ℂ) (hσ : σ.PosDef) (ρ : Matrix (n × a) (n × a) ℂ) (hρ : (traceFst ρ).PosDef) :
    relEnt ρ (σ ⊗ₖ traceFst ρ) = mutualInfo ρ + relEnt (traceSnd ρ) σ := by
  rw [relEnt_eq, relEnt_eq, matLog_kronecker σ _ hσ hρ, Matrix.mul_add, Matrix.trace_add, dv_trace_mul_left, dv_trace_mul_right, mutualInfo,
    Complex.add_re, entropy.eq_def (traceFst ρ)]
  ring

/-! ## Reduced states -/

omit [DecidableEq n] [DecidableEq a] in
lemma dv_trace_traceSnd (ρ : Matrix (n × a) (n × a) ℂ) : (traceSnd ρ).trace = ρ.trace := by
  simp [trace, traceSnd, Fintype.sum_prod_type]

omit [DecidableEq n] [DecidableEq a] in
lemma dv_trace_traceFst (ρ : Matrix (n × a) (n × a) ℂ) : (traceFst ρ).trace = ρ.trace := by
  simp only [trace, traceFst, diag_apply, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq n] in
lemma dv_nonempty (ρ : Matrix n n ℂ) (h : ρ.trace = 1) : Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  simp [trace] at h

omit [DecidableEq n] [DecidableEq a] in
lemma dv_full_traceSnd {ρ : Matrix (n × a) (n × a) ℂ} (hρ : IsFullState ρ) : IsFullState (traceSnd ρ) := by
  have : Nonempty a := (dv_nonempty ρ hρ.trace_one).map Prod.snd
  exact ⟨ec_traceSnd_posDef ρ hρ.pos, by rw [dv_trace_traceSnd, hρ.trace_one]⟩

omit [DecidableEq n] [DecidableEq a] in
lemma dv_full_traceFst {ρ : Matrix (n × a) (n × a) ℂ} (hρ : IsFullState ρ) : IsFullState (traceFst ρ) := by
  have : Nonempty n := (dv_nonempty ρ hρ.trace_one).map Prod.fst
  exact ⟨ec_traceFst_posDef ρ hρ.pos, by rw [dv_trace_traceFst, hρ.trace_one]⟩

omit [DecidableEq n] [DecidableEq a] in
lemma dv_full_kronecker {σ : Matrix n n ℂ} {τ : Matrix a a ℂ} (hσ : IsFullState σ) (hτ : IsFullState τ) : IsFullState (σ ⊗ₖ τ) :=
  ⟨hσ.pos.kronecker hτ.pos, by rw [trace_kronecker, hσ.trace_one, hτ.trace_one, one_mul]⟩

omit [DecidableEq n] [DecidableEq a] in
lemma dv_full_submatrix (e : a ≃ n) {ρ : Matrix n n ℂ} (hρ : IsFullState ρ) : IsFullState (ρ.submatrix e e) := by
  refine ⟨hρ.pos.submatrix e.injective, ?_⟩
  rw [← hρ.trace_one]
  exact Equiv.sum_comp e fun i => ρ i i

/-! ## System, reference and ancilla -/

/-- the order (system, ancilla), reference -/
@[expose] def dv_swap (n r a : Type*) : (n × a) × r ≃ n × r × a where
  toFun x := (x.1.1, x.2, x.1.2)
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype n] [DecidableEq n] [DecidableEq a] [Fintype r] [DecidableEq r] in
lemma dv_dropAnc_eq (ρ : Matrix (n × r × a) (n × r × a) ℂ) : dropAnc ρ = traceSnd (ρ.submatrix (Equiv.prodAssoc n r a) (Equiv.prodAssoc n r a)) := rfl

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [DecidableEq r] in
lemma dv_dropRef_eq (ρ : Matrix (n × r × a) (n × r × a) ℂ) : dropRef ρ = traceSnd (ρ.submatrix (dv_swap n r a) (dv_swap n r a)) := rfl

omit [DecidableEq n] [DecidableEq a] [DecidableEq r] in
lemma dv_full_dropAnc {ρ : Matrix (n × r × a) (n × r × a) ℂ} (hρ : IsFullState ρ) : IsFullState (dropAnc ρ) := by
  rw [dv_dropAnc_eq]
  exact dv_full_traceSnd (dv_full_submatrix _ hρ)

omit [DecidableEq n] [DecidableEq a] [DecidableEq r] in
lemma dv_full_dropRef {ρ : Matrix (n × r × a) (n × r × a) ℂ} (hρ : IsFullState ρ) : IsFullState (dropRef ρ) := by
  rw [dv_dropRef_eq]
  exact dv_full_traceSnd (dv_full_submatrix _ hρ)

omit [Fintype n] [DecidableEq n] [DecidableEq a] [DecidableEq r] in
lemma dv_traceSnd_dropRef (ρ : Matrix (n × r × a) (n × r × a) ℂ) : traceSnd (dropRef ρ) = traceSnd ρ := by
  ext i j
  simp only [traceSnd, dropRef, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype n] [DecidableEq n] [DecidableEq a] [DecidableEq r] in
lemma dv_traceSnd_dropAnc (ρ : Matrix (n × r × a) (n × r × a) ℂ) : traceSnd (dropAnc ρ) = traceSnd ρ := by
  ext i j
  simp only [traceSnd, dropAnc, of_apply, Fintype.sum_prod_type]

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [DecidableEq r] in
lemma dv_dropRef_ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix (n × r × a) (n × r × a) ℂ) : dropRef (ampl 𝓛 ρ) = ampl 𝓛 (dropRef ρ) := by
  ext x y
  have h : (Matrix.of fun i j => dropRef ρ (i, x.2) (j, y.2)) = ∑ k, Matrix.of fun i j => ρ (i, k, x.2) (j, k, y.2) := by
    ext i j
    simp [dropRef, Matrix.sum_apply]
  rw [dv_ampl_apply, h, map_sum]
  simp [dropRef, Matrix.sum_apply, dv_ampl_apply]

omit [Fintype n] [DecidableEq n] [DecidableEq a] [Fintype r] [DecidableEq r] in
lemma dv_dropAnc_ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix (n × r × a) (n × r × a) ℂ) : dropAnc (ampl 𝓛 ρ) = ampl 𝓛 (dropAnc ρ) := by
  ext x y
  have h : (Matrix.of fun i j => dropAnc ρ (i, x.2) (j, y.2)) = ∑ k, Matrix.of fun i j => ρ (i, x.2, k) (j, y.2, k) := by
    ext i j
    simp [dropAnc, Matrix.sum_apply]
  rw [dv_ampl_apply, h, map_sum]
  simp [dropAnc, Matrix.sum_apply, dv_ampl_apply]

/-- tracing out the ancilla of system, reference and ancilla does not increase the entropy production -/
lemma dv_entProd_dropAnc_le (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (τ' : Matrix (r × a) (r × a) ℂ) (hτ' : IsFullState τ') (ρ : Matrix (n × r × a) (n × r × a) ℂ) (hρ : IsFullState ρ) :
    entProd (ampl 𝓛) (σ ⊗ₖ traceFst (dropAnc ρ)) (dropAnc ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ τ') ρ := by
  have hA := dv_full_dropAnc hρ
  have hR := dv_full_traceFst hA
  have hT := dv_full_traceSnd (dv_full_submatrix (Equiv.prodComm a r) hτ')
  set e := Equiv.prodAssoc n r a with he
  have hinv' : ampl 𝓛 (σ ⊗ₖ traceFst (dropAnc ρ)) = 0 := by rw [dv_ampl_kronecker, hinv, zero_kronecker]
  have h := entProd_traceSnd_le (ampl 𝓛) h𝓛.ampl (σ ⊗ₖ traceFst (dropAnc ρ)) (dv_full_kronecker hσ hR) hinv' _ hT (ρ.submatrix e e) (dv_full_submatrix e hρ)
  rw [← dv_dropAnc_eq] at h
  refine h.trans (le_of_eq ?_)
  rw [dv_entProd_ampl h𝓛.ampl _ (dv_full_kronecker hσ hR).pos _ hT.pos, dv_entProd_ampl h𝓛 σ hσ.pos τ' hτ'.pos, ← dv_dropAnc_eq,
    matLog_kronecker σ _ hσ.pos hR.pos, Matrix.mul_add, Matrix.trace_add, dv_trace_mul_left, dv_trace_mul_right, dv_traceSnd_ampl, dv_traceFst_ampl h𝓛,
    Matrix.zero_mul, Matrix.trace_zero, add_zero, dv_traceSnd_dropAnc]
  have h1 : matLog (ρ.submatrix e e) = (matLog ρ).submatrix e e := matLog_reindex e.symm ρ hρ.pos.isHermitian
  have h2 : ampl (ampl 𝓛) (ρ.submatrix e e) = (ampl 𝓛 ρ).submatrix e e := rfl
  rw [h1, h2, submatrix_mul_equiv]
  congr 3
  exact Equiv.sum_comp e fun i => (ampl 𝓛 ρ * matLog ρ) i i

end MemoryThermodynamics
