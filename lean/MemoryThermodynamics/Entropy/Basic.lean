-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic.Klein
public import MemoryThermodynamics.Entropy.Basic.Continuity

/-!
# The matrix logarithm, entropy and relative entropy: algebra and Klein's inequality
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

lemma matLog_isHermitian (A : Matrix n n ℂ) : (matLog A).IsHermitian := by
  exact cfc_predicate Real.log A

lemma matLog_one : matLog (1 : Matrix n n ℂ) = 0 := by
  have h := eb_matLog_diag (1 : Matrix n n ℂ) (by simp) fun _ => 1
  simpa using h

lemma matLog_smul (c : ℝ) (hc : 0 < c) (A : Matrix n n ℂ) (hA : A.PosDef) :
    matLog ((c : ℂ) • A) = ((Real.log c : ℝ) : ℂ) • 1 + matLog A := by
  obtain ⟨W, hW, h⟩ := eb_exists_diag A hA.isHermitian
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hc' : (c : ℂ) • A = W * diagonal (fun i => ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [h]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    ext i
    simp
  have h1 : ((Real.log c : ℝ) : ℂ) • (1 : Matrix n n ℂ) = W * diagonal (fun _ => ((Real.log c : ℝ) : ℂ)) * Wᴴ := by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW']
  rw [hc', eb_matLog_diag W hW]
  conv_rhs => rw [h, eb_matLog_diag W hW, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  congr 3
  ext i
  rw [Real.log_mul hc.ne' (hA.eigenvalues_pos i).ne', Complex.ofReal_add]

/-- conjugation with a unitary -/
lemma matLog_conj (U A : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hA : A.IsHermitian) : matLog (U * A * Uᴴ) = U * matLog A * Uᴴ := by
  obtain ⟨W, hW, h⟩ := eb_exists_diag A hA
  have hUW : (U * W)ᴴ * (U * W) = 1 := by
    rw [conjTranspose_mul]
    calc Wᴴ * Uᴴ * (U * W) = Wᴴ * (Uᴴ * U) * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hW]
  have key : ∀ D : Matrix n n ℂ, U * (W * D * Wᴴ) * Uᴴ = U * W * D * (U * W)ᴴ := fun D => by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h, key, eb_matLog_diag _ hUW, eb_matLog_diag _ hW, key]

lemma matLog_reindex (e : n ≃ a) (A : Matrix n n ℂ) (hA : A.IsHermitian) : matLog (A.submatrix e.symm e.symm) = (matLog A).submatrix e.symm e.symm := by
  obtain ⟨W, hW, h⟩ := eb_exists_diag A hA
  have hW2 : (W.submatrix e.symm e.symm)ᴴ * W.submatrix e.symm e.symm = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hW, submatrix_one_equiv]
  have key : ∀ d : n → ℂ, (W * diagonal d * Wᴴ).submatrix e.symm e.symm =
      W.submatrix e.symm e.symm * diagonal (fun x => d (e.symm x)) * (W.submatrix e.symm e.symm)ᴴ := fun d => by
    rw [conjTranspose_submatrix, ← submatrix_mul_equiv _ _ _ e.symm, ← submatrix_mul_equiv _ _ _ e.symm, submatrix_diagonal_equiv]
    rfl
  rw [h, key, eb_matLog_diag _ hW2 fun x => hA.eigenvalues (e.symm x), eb_matLog_diag _ hW, key]

lemma matLog_diagonal (d : n → ℝ) : matLog (diagonal fun i => (d i : ℂ)) = diagonal fun i => ((Real.log (d i) : ℝ) : ℂ) := by
  simpa using eb_matLog_diag (1 : Matrix n n ℂ) (by simp) d

lemma matLog_kronecker (A : Matrix n n ℂ) (B : Matrix a a ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    matLog (A ⊗ₖ B) = matLog A ⊗ₖ (1 : Matrix a a ℂ) + (1 : Matrix n n ℂ) ⊗ₖ matLog B := by
  obtain ⟨U, hU, eA⟩ := eb_exists_diag A hA.isHermitian
  obtain ⟨V, hV, eB⟩ := eb_exists_diag B hB.isHermitian
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have h1 : (1 : Matrix n n ℂ) = U * diagonal (fun _ => 1) * Uᴴ := by rw [diagonal_one, Matrix.mul_one, hU']
  have h2 : (1 : Matrix a a ℂ) = V * diagonal (fun _ => 1) * Vᴴ := by rw [diagonal_one, Matrix.mul_one, hV']
  have h3 : A ⊗ₖ B = (U ⊗ₖ V) * diagonal (fun x => ((hA.isHermitian.eigenvalues x.1 * hB.isHermitian.eigenvalues x.2 : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    conv_lhs => rw [eA, eB, eb_kronecker_diag]
    simp only [Complex.ofReal_mul]
  rw [h3, eb_matLog_diag _ (eb_kronecker_unitary U V hU hV)]
  conv_rhs => rw [eA, eB, eb_matLog_diag U hU, eb_matLog_diag V hV, h1, h2, eb_kronecker_diag, eb_kronecker_diag, ← Matrix.add_mul, ← Matrix.mul_add,
    diagonal_add]
  congr 3
  ext x
  rw [Real.log_mul (hA.eigenvalues_pos x.1).ne' (hB.eigenvalues_pos x.2).ne', Complex.ofReal_add, mul_one, one_mul]

lemma relEnt_eq (ρ τ : Matrix n n ℂ) : relEnt ρ τ = -entropy ρ - (ρ * matLog τ).trace.re := by
  rw [relEnt, entropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, neg_neg]

lemma entropy_nonneg (ρ : Matrix n n ℂ) (hρ : IsState ρ) : 0 ≤ entropy ρ := by
  rw [eb_entropy_eq_sum ρ hρ.pos.isHermitian]
  have h0 := hρ.pos.eigenvalues_nonneg
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (h0 i) ?_
  rw [← eb_sum_eigenvalues ρ hρ.pos.isHermitian hρ.trace_one]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

lemma entropy_le (ρ : Matrix n n ℂ) (hρ : IsState ρ) : entropy ρ ≤ Real.log (Fintype.card n) := by
  have hsum := eb_sum_eigenvalues ρ hρ.pos.isHermitian hρ.trace_one
  have hne : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at hsum
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [eb_entropy_eq_sum ρ hρ.pos.isHermitian]
  set p := hρ.pos.isHermitian.eigenvalues
  have hle : ∀ i, Real.negMulLog (p i) ≤ p i * Real.log (Fintype.card n) - p i + (Fintype.card n : ℝ)⁻¹ := fun i => by
    have h := (eb_scalar_klein (p i) (Fintype.card n : ℝ)⁻¹ (hρ.pos.eigenvalues_nonneg i) (inv_pos.mpr hN)).1
    rw [Real.log_inv] at h
    rw [Real.negMulLog]
    linarith
  calc ∑ i, Real.negMulLog (p i) ≤ ∑ i, (p i * Real.log (Fintype.card n) - p i + (Fintype.card n : ℝ)⁻¹) := Finset.sum_le_sum fun i _ => hle i
    _ = Real.log (Fintype.card n) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hN.ne']
      ring

lemma entropy_conj (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hρ : ρ.IsHermitian) : entropy (U * ρ * Uᴴ) = entropy ρ := by
  rw [entropy, entropy, matLog_conj U ρ hU hρ]
  have h : U * ρ * Uᴴ * (U * matLog ρ * Uᴴ) = U * (ρ * matLog ρ) * Uᴴ := by
    calc U * ρ * Uᴴ * (U * matLog ρ * Uᴴ) = U * ρ * (Uᴴ * U) * matLog ρ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma entropy_reindex (e : n ≃ a) (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : entropy (ρ.submatrix e.symm e.symm) = entropy ρ := by
  rw [entropy, entropy, matLog_reindex e ρ hρ, submatrix_mul_equiv]
  congr 2
  exact Equiv.sum_comp e.symm fun i => (ρ * matLog ρ) i i

lemma entropy_kronecker (ρ : Matrix n n ℂ) (τ : Matrix a a ℂ) (hρ : IsState ρ) (hτ : IsState τ) : entropy (ρ ⊗ₖ τ) = entropy ρ + entropy τ := by
  have hA := hρ.pos.isHermitian
  have hB := hτ.pos.isHermitian
  obtain ⟨U, hU, eA⟩ := eb_exists_diag ρ hA
  obtain ⟨V, hV, eB⟩ := eb_exists_diag τ hB
  have h3 : ρ ⊗ₖ τ = (U ⊗ₖ V) * diagonal (fun x => ((hA.eigenvalues x.1 * hB.eigenvalues x.2 : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    conv_lhs => rw [eA, eB, eb_kronecker_diag]
    simp only [Complex.ofReal_mul]
  rw [h3, eb_entropy_diag _ (eb_kronecker_unitary U V hU hV), eb_entropy_eq_sum ρ hA, eb_entropy_eq_sum τ hB, Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [eb_sum_eigenvalues ρ hA hρ.trace_one, eb_sum_eigenvalues τ hB hτ.trace_one, one_mul, one_mul]

/-- **Klein's inequality** -/
lemma relEnt_nonneg (ρ τ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hτ : τ.PosDef) (h : ρ.trace = τ.trace) : 0 ≤ relEnt ρ τ := by
  exact (eb_klein ρ τ hρ hτ h).1

lemma relEnt_eq_zero_iff (ρ τ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hτ : τ.PosDef) (h : ρ.trace = τ.trace) : relEnt ρ τ = 0 ↔ ρ = τ := by
  refine ⟨(eb_klein ρ τ hρ hτ h).2, fun h' => ?_⟩
  rw [relEnt, h', sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- the entropy is continuous on the Hermitian matrices, along sequences and entry by entry -/
lemma entropy_tendsto {ι : Type*} (l : Filter ι) (ρ : ι → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) (hρ : ∀ i, (ρ i).IsHermitian)
    (h : ∀ x y, Filter.Tendsto (fun i => ρ i x y) l (nhds (ρ₀ x y))) : Filter.Tendsto (fun i => entropy (ρ i)) l (nhds (entropy ρ₀)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact Filter.tendsto_bot
  have hρ₀ : ρ₀.IsHermitian := eb_isHermitian_of_tendsto l ρ ρ₀ hρ h
  rw [eb_entropy_eq_cfc ρ₀ hρ₀]
  exact (eb_trace_cfc_tendsto Real.negMulLog Real.continuous_negMulLog l ρ ρ₀ hρ hρ₀ h).congr fun i => (eb_entropy_eq_cfc (ρ i) (hρ i)).symm

end MemoryThermodynamics
