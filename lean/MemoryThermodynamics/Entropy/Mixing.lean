-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Convex
public import MemoryThermodynamics.Code.KnillLaflamme

/-!
# Mixtures, and states without full rank

The entropy of a mixture, and the relative entropy of a state with respect to `σ ⊗ ρ_2`, where `ρ_2` is its own reduced state.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-! ### The entropy of a mixture -/

/-- the entropy is concave on all states -/
lemma em_concave {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (ρ : ι → Matrix n n ℂ)
    (hρ : ∀ i ∈ s, IsState (ρ i)) : ∑ i ∈ s, w i * entropy (ρ i) ≤ entropy (∑ i ∈ s, (w i : ℂ) • ρ i) := by
  let e : n ≃ n × Unit := (Equiv.prodUnique n Unit).symm
  have hst : ∀ i ∈ s, IsState ((ρ i).submatrix e.symm e.symm) := fun i hi =>
    ⟨(hρ i hi).pos.submatrix _, by rw [← (hρ i hi).trace_one]; exact Equiv.sum_comp e.symm fun x => ρ i x x⟩
  have h1 : ∀ X : Matrix n n ℂ, X.trace = 1 → entropy (traceFst (X.submatrix e.symm e.symm)) = 0 := fun X hX => by
    have : traceFst (X.submatrix e.symm e.symm) = 1 := by
      ext x y; simpa [traceFst, e, Matrix.trace] using hX
    rw [this, entropy, matLog_one, Matrix.mul_zero, Matrix.trace_zero]; simp
  have hH : (∑ i ∈ s, (w i : ℂ) • ρ i).IsHermitian :=
    (posSemidef_sum _ fun i hi => (hρ i hi).pos.smul (by exact_mod_cast hw i hi : (0 : ℂ) ≤ (w i : ℂ))).isHermitian
  have hT : (∑ i ∈ s, (w i : ℂ) • ρ i).trace = 1 := by
    rw [Matrix.trace_sum, Finset.sum_congr rfl fun i hi => by rw [Matrix.trace_smul, (hρ i hi).trace_one, smul_eq_mul, mul_one]]
    exact_mod_cast hw1
  have h := condEntropy_concave s w hw hw1 (fun i => (ρ i).submatrix e.symm e.symm) hst
  have e1 : ∑ i ∈ s, (w i : ℂ) • (ρ i).submatrix e.symm e.symm = (∑ i ∈ s, (w i : ℂ) • ρ i).submatrix e.symm e.symm := by
    ext x y; simp [Matrix.sum_apply]
  rw [e1, h1 _ hT, sub_zero, entropy_reindex e _ hH] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h
  rw [h1 _ (hρ i hi).trace_one, sub_zero, entropy_reindex e _ (hρ i hi).pos.isHermitian]

/-- the entropy of two weighted states side by side -/
lemma em_entropy_block (w : Fin 2 → ℝ) (ρ : Fin 2 → Matrix n n ℂ) (hρ : ∀ k, IsState (ρ k)) :
    entropy (blockDiagonal fun k => (w k : ℂ) • ρ k) = ∑ k, Real.negMulLog (w k) + ∑ k, w k * entropy (ρ k) := by
  choose U hU e using fun k => eb_exists_diag (ρ k) (hρ k).pos.isHermitian
  let l : Fin 2 → n → ℝ := fun k => (hρ k).pos.isHermitian.eigenvalues
  have hW : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hU]; exact blockDiagonal_one
  have h : (blockDiagonal fun k => (w k : ℂ) • ρ k) =
      blockDiagonal U * diagonal (fun y : n × Fin 2 => ((w y.2 * l y.2 y.1 : ℝ) : ℂ)) * (blockDiagonal U)ᴴ := by
    rw [← blockDiagonal_diagonal fun k i => ((w k * l k i : ℝ) : ℂ), blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    refine congrArg blockDiagonal (funext fun k => ?_)
    have hd : diagonal (fun i => ((w k * l k i : ℝ) : ℂ)) = (w k : ℂ) • diagonal fun i => (l k i : ℂ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ (e k)
  rw [h, eb_entropy_diag _ hW, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [eb_sum_eigenvalues (ρ k) (hρ k).pos.isHermitian (hρ k).trace_one, one_mul, eb_entropy_eq_sum (ρ k) (hρ k).pos.isHermitian]

/-- the entropy of a mixture of two states is at most the mean entropy plus the entropy of the weights -/
lemma em_mix (w : Fin 2 → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ρ : Fin 2 → Matrix n n ℂ) (hρ : ∀ k, IsState (ρ k)) :
    entropy (∑ k, (w k : ℂ) • ρ k) ≤ ∑ k, Real.negMulLog (w k) + ∑ k, w k * entropy (ρ k) := by
  choose A hA hAA using fun k => kl_exists_sqrt (ρ k) (hρ k).pos
  let M : Matrix n (n × Fin 2) ℂ := .of fun x y => (√(w y.2) : ℂ) * A y.2 x y.1
  have hs : ∀ k, (√(w k) : ℂ) * (√(w k) : ℂ) = (w k : ℂ) := fun k => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
  have hAs : ∀ k x y, star (A k x y) = A k y x := fun k x y => by
    conv_rhs => rw [← hA k]
    rfl
  have hMM : M * Mᴴ = ∑ k, (w k : ℂ) • ρ k := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, ← hAA k, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', hAs]
    rw [show star (√(w k) : ℂ) = (√(w k) : ℂ) from Complex.conj_ofReal _, ← hs k]; ring
  let Z : Matrix (n × Fin 2) (n × Fin 2) ℂ := diagonal fun y => if y.2 = 0 then 1 else -1
  have hZ : Zᴴ * Z = 1 := by
    simp only [Z, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    refine congrArg diagonal (funext fun y => ?_)
    by_cases h : y.2 = 0 <;> simp [h]
  have hG : IsState (Mᴴ * M) := by
    refine ⟨posSemidef_conjTranspose_mul_self _, ?_⟩
    rw [Matrix.trace_mul_comm, hMM, Matrix.trace_sum]
    simp only [Matrix.trace_smul, (hρ _).trace_one, smul_eq_mul, mul_one]
    exact_mod_cast hw1
  have hG2 : IsState (Z * (Mᴴ * M) * Zᴴ) := by
    refine ⟨hG.pos.mul_mul_conjTranspose_same Z, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ, Matrix.one_mul, hG.trace_one]
  have hb : (blockDiagonal fun k => (w k : ℂ) • ρ k) = ∑ j : Fin 2, (((fun _ => 2⁻¹ : Fin 2 → ℝ) j : ℝ) : ℂ) • (![Mᴴ * M, Z * (Mᴴ * M) * Zᴴ] : Fin 2 → _) j := by
    have hent : ∀ x y : n × Fin 2, (Mᴴ * M) x y = (√(w x.2) : ℂ) * (√(w y.2) : ℂ) * (A x.2 * A y.2) x.1 y.1 := fun x y => by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', hAs]
      rw [show star (√(w x.2) : ℂ) = (√(w x.2) : ℂ) from Complex.conj_ofReal _]; ring
    ext ⟨x, k⟩ ⟨y, l⟩
    rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Z, diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, blockDiagonal_apply]
    rw [hent]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, Matrix.smul_apply, smul_eq_mul, hs, hAA]
      by_cases h0 : k = 0 <;> simp [h0] <;> ring
    · rw [ite_eq_right hkl]
      fin_cases k <;> fin_cases l <;> simp at hkl ⊢
  have h := em_concave Finset.univ (fun _ : Fin 2 => (2⁻¹ : ℝ)) (fun _ _ => by norm_num) (by simp) ![Mᴴ * M, Z * (Mᴴ * M) * Zᴴ]
    (fun j _ => by fin_cases j; exacts [hG, hG2])
  rw [← hb, em_entropy_block w ρ hρ, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [entropy_conj Z _ hZ hG.pos.isHermitian, ← kl_entropy_mul_conjTranspose, hMM] at h
  linarith

/-! ### States without full rank -/

/-- `Tr (A ⊗ 1) Ω = Tr A Ω_1` -/
lemma em_trace_kron_one (A : Matrix n n ℂ) (Ω : Matrix (n × a) (n × a) ℂ) :
    ((A ⊗ₖ (1 : Matrix a a ℂ)) * Ω).trace = (A * traceSnd Ω).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, traceSnd,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- a positive matrix `ρ` with `Tr R ρ R† = 0` has `R ρ = 0` -/
lemma em_mul_eq_zero (R ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (h : (R * ρ * Rᴴ).trace = 0) : R * ρ = 0 := by
  obtain ⟨A, hA, hAA⟩ := kl_exists_sqrt ρ hρ
  have h1 : R * A * (R * A)ᴴ = R * ρ * Rᴴ := by rw [conjTranspose_mul, hA, ← hAA]; simp only [Matrix.mul_assoc]
  have h2 : R * A = 0 := by rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff, h1, h]
  rw [← hAA, ← Matrix.mul_assoc, h2, Matrix.zero_mul]

lemma em_diag_congr (W : Matrix n n ℂ) (x y : n → ℂ) (h : ∀ i, x i = y i) : W * diagonal x * Wᴴ = W * diagonal y * Wᴴ := by rw [funext h]

/-- the logarithm of `σ ⊗ A` for a diagonal form, where `A` may have a kernel -/
lemma em_log_kron_diag (U : Matrix n n ℂ) (V : Matrix a a ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (l : n → ℝ) (μ : a → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ E B : Matrix a a ℂ, E.IsHermitian ∧ E * E = E ∧ E * (V * diagonal (fun i => (μ i : ℂ)) * Vᴴ) = V * diagonal (fun i => (μ i : ℂ)) * Vᴴ ∧
      E = B * (V * diagonal (fun i => (μ i : ℂ)) * Vᴴ) ∧
      matLog ((U * diagonal (fun i => (l i : ℂ)) * Uᴴ) ⊗ₖ (V * diagonal (fun i => (μ i : ℂ)) * Vᴴ)) =
        matLog (U * diagonal (fun i => (l i : ℂ)) * Uᴴ) ⊗ₖ E + (1 : Matrix n n ℂ) ⊗ₖ matLog (V * diagonal (fun i => (μ i : ℂ)) * Vᴴ) := by
  let c : a → ℝ := fun i => if μ i = 0 then 0 else 1
  have hone : (1 : Matrix n n ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by rw [diagonal_one, Matrix.mul_one, mul_eq_one_comm.mp hU]
  refine ⟨V * diagonal (fun i => (c i : ℂ)) * Vᴴ, V * diagonal (fun i => (((μ i)⁻¹ : ℝ) : ℂ)) * Vᴴ, eb_isHermitian_diag V c, ?_, ?_, ?_, ?_⟩
  · rw [eb_mul_diag V hV]; refine em_diag_congr V _ _ fun i => ?_
    by_cases h : μ i = 0 <;> simp [c, h]
  · rw [eb_mul_diag V hV]; refine em_diag_congr V _ _ fun i => ?_
    by_cases h : μ i = 0 <;> simp [c, h]
  · rw [eb_mul_diag V hV]; refine em_diag_congr V _ _ fun i => ?_
    by_cases h : μ i = 0 <;> simp [c, h]
  · have h1 := eb_matLog_diag (U ⊗ₖ V) (eb_kronecker_unitary U V hU hV) fun z : n × a => l z.1 * μ z.2
    rw [eb_matLog_diag U hU, eb_matLog_diag V hV, hone, eb_kronecker_diag, eb_kronecker_diag, eb_kronecker_diag, ← Matrix.add_mul, ← Matrix.mul_add,
      diagonal_add]
    refine Eq.trans (congrArg matLog (em_diag_congr _ _ _ fun z => ?_)) (h1.trans (em_diag_congr _ _ _ fun z => ?_))
    · push_cast; rfl
    · by_cases h : μ z.2 = 0
      · simp [c, h]
      · rw [Real.log_mul (hl z.1).ne' h]; simp [c, h]

/-- the logarithm of `σ ⊗ A`, where `σ` has full rank and `A` may have a kernel. `E` is the projection onto the support of `A` -/
lemma em_log_kron (σ : Matrix n n ℂ) (hσ : σ.PosDef) (A : Matrix a a ℂ) (hA : A.IsHermitian) :
    ∃ E B : Matrix a a ℂ, E.IsHermitian ∧ E * E = E ∧ E * A = A ∧ E = B * A ∧
      matLog (σ ⊗ₖ A) = matLog σ ⊗ₖ E + (1 : Matrix n n ℂ) ⊗ₖ matLog A := by
  obtain ⟨U, hU, eσ⟩ := eb_exists_diag σ hσ.isHermitian
  obtain ⟨V, hV, eA⟩ := eb_exists_diag A hA
  have h := em_log_kron_diag U V hU hV hσ.isHermitian.eigenvalues hA.eigenvalues hσ.eigenvalues_pos
  rw [← eσ, ← eA] at h
  exact h

/-- the relative entropy of a state with respect to `σ ⊗ ρ_2`, for every state `ρ` -/
lemma em_relEntropy_kron (ρ : Matrix (n × a) (n × a) ℂ) (hρ : IsState ρ) (σ : Matrix n n ℂ) (hσ : σ.PosDef) :
    relEntropy ρ (σ ⊗ₖ traceFst ρ) = ((entropy (traceFst ρ) - entropy ρ - (traceSnd ρ * matLog σ).trace.re : ℝ) : EReal) := by
  have hA : (traceFst ρ).IsHermitian := by
    rw [ec_traceFst_eq]; exact (posSemidef_sum _ fun i _ => hρ.pos.submatrix _).isHermitian
  obtain ⟨E, B, hE, hEE, hEA, hEB, hlog⟩ := em_log_kron σ hσ (traceFst ρ) hA
  have h0 : ((1 : Matrix n n ℂ) ⊗ₖ (1 - E)) * ρ = 0 := by
    refine em_mul_eq_zero _ _ hρ.pos ?_
    have h1 : ((1 : Matrix n n ℂ) ⊗ₖ (1 - E))ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ (1 - E)) = (1 : Matrix n n ℂ) ⊗ₖ (1 - E) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_sub, conjTranspose_one, hE.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hEE]
      simp
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, kl_trace_mul_one_kronecker, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_mul_comm _ E, hEA, sub_self]
  have h1 : ((1 : Matrix n n ℂ) ⊗ₖ E) * ρ = ρ := by
    have h : ((1 : Matrix n n ℂ) ⊗ₖ (1 - E) + (1 : Matrix n n ℂ) ⊗ₖ E) * ρ = ρ := by
      rw [← Matrix.kronecker_add, sub_add_cancel, one_kronecker_one, Matrix.one_mul]
    rwa [Matrix.add_mul, h0, zero_add] at h
  have h2 : ρ * ((1 : Matrix n n ℂ) ⊗ₖ E) = ρ := by
    have h := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hE.eq, hρ.pos.isHermitian.eq] at h
  have hinv : σ⁻¹ * σ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det σ).1 hσ.isUnit)
  have hker : ∀ v, (σ ⊗ₖ traceFst ρ) *ᵥ v = 0 → ρ *ᵥ v = 0 := fun v hv => by
    have h3 : (1 : Matrix n n ℂ) ⊗ₖ E = (σ⁻¹ ⊗ₖ B) * (σ ⊗ₖ traceFst ρ) := by rw [← mul_kronecker_mul, hinv, ← hEB]
    rw [← h2, h3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have h4 : (ρ * (matLog σ ⊗ₖ E)).trace = (traceSnd ρ * matLog σ).trace := by
    have h5 : matLog σ ⊗ₖ E = ((1 : Matrix n n ℂ) ⊗ₖ E) * (matLog σ ⊗ₖ (1 : Matrix a a ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [h5, ← Matrix.mul_assoc, h2, Matrix.trace_mul_comm, em_trace_kron_one, Matrix.trace_mul_comm]
  unfold relEntropy
  rw [ite_eq_left hker, relEnt_eq, hlog, Matrix.mul_add, Matrix.trace_add, h4, kl_trace_mul_one_kronecker, Complex.add_re]
  refine congrArg _ ?_
  rw [show entropy (traceFst ρ) = -(traceFst ρ * matLog (traceFst ρ)).trace.re from rfl]; ring

/-- the relative entropy does not depend on the names of the basis vectors -/
lemma em_relEntropy_reindex (e : n ≃ a) (ρ τ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian) :
    relEntropy (ρ.submatrix e.symm e.symm) (τ.submatrix e.symm e.symm) = relEntropy ρ τ := by
  have h1 : relEnt (ρ.submatrix e.symm e.symm) (τ.submatrix e.symm e.symm) = relEnt ρ τ := by
    have h : ρ.submatrix e.symm e.symm * ((matLog ρ).submatrix e.symm e.symm - (matLog τ).submatrix e.symm e.symm) =
        (ρ * (matLog ρ - matLog τ)).submatrix e.symm e.symm := by
      rw [← submatrix_mul_equiv _ _ _ e.symm]; rfl
    rw [relEnt, relEnt, matLog_reindex e ρ hρ, matLog_reindex e τ hτ, h]
    exact congrArg Complex.re (Equiv.sum_comp e.symm fun i => (ρ * (matLog ρ - matLog τ)) i i)
  have h2 : ∀ (M : Matrix n n ℂ) (v : a → ℂ), M.submatrix e.symm e.symm *ᵥ v = 0 ↔ M *ᵥ (v ∘ e) = 0 := fun M v => by
    rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
    refine ⟨fun h => funext fun i => ?_, fun h => by rw [h]; rfl⟩
    simpa using congrFun h (e i)
  have h3 : (∀ v, τ.submatrix e.symm e.symm *ᵥ v = 0 → ρ.submatrix e.symm e.symm *ᵥ v = 0) ↔ ∀ v, τ *ᵥ v = 0 → ρ *ᵥ v = 0 := by
    refine ⟨fun h v hv => ?_, fun h v hv => (h2 ρ v).2 (h _ ((h2 τ v).1 hv))⟩
    have he : (v ∘ e.symm) ∘ e = v := by ext i; simp
    have h4 := (h2 ρ (v ∘ e.symm)).1 (h _ ((h2 τ _).2 (by rw [he]; exact hv)))
    rwa [he] at h4
  unfold relEntropy
  by_cases h : ∀ v, τ *ᵥ v = 0 → ρ *ᵥ v = 0
  · rw [ite_eq_left h, ite_eq_left (h3.2 h), h1]
  · rw [ite_eq_right h, ite_eq_right (mt h3.1 h)]

end MemoryThermodynamics
