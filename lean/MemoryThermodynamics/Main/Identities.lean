-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Qubit.Site

/-!
# Theorem 3.1 (2) and (3): the Jeffreys identity, Pauli noise, depolarizing noise
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ## Operators on the rest, and the logarithm of a reset -/

/-- The operator `1 ⊗ M` that acts on all sites but `i`. -/
def qi_restOp (i : Fin N) (M : Matrix ({j // j ≠ i} → Fin 2) ({j // j ≠ i} → Fin 2) ℂ) : Op N :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M).submatrix (Equiv.funSplitAt i (Fin 2)) (Equiv.funSplitAt i (Fin 2))

/-- An operator on the rest sees the reduced state of the rest only. -/
lemma qi_trace_mul_restOp (i : Fin N) (X : Op N) (M : Matrix ({j // j ≠ i} → Fin 2) ({j // j ≠ i} → Fin 2) ℂ) :
    (X * qi_restOp i M).trace = (dropSite i X * M).trace := by
  have h : ∀ b c x y, qi_restOp i M (extend i b x) (extend i c y) = if b = c then M x y else 0 := fun b c x y => by
    simp only [qi_restOp, extend, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qs_sum_split i, h, dropSite, Matrix.of_apply, Finset.sum_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ({j // j ≠ i} → Fin 2)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by simp

/-- The reduced state of a difference. -/
lemma qi_dropSite_sub (i : Fin N) (X Y : Op N) : dropSite i (X - Y) = dropSite i X - dropSite i Y := by
  ext x y; simp [dropSite, Finset.sum_sub_distrib]

/-- A reset with a state does not change the reduced state of the rest. -/
lemma qi_dropSite_reset (i : Fin N) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.trace = 1) (ρ : Op N) : dropSite i (reset i σ ρ) = dropSite i ρ := by
  have h : ∀ b x y, reset i σ ρ (extend i b x) (extend i b y) = σ b b * dropSite i ρ x y := fun b x y => by simp [reset]
  ext x y
  rw [dropSite, Matrix.of_apply]
  simp only [h, ← Finset.sum_mul]
  rw [show ∑ b, σ b b = 1 from hσ, one_mul]

/-- The logarithm of a reset is `ln σ` at the site plus the logarithm of the reduced state of the rest. -/
lemma qi_matLog_reset (i : Fin N) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosDef) (ρ : Op N) (hρ : IsFullState ρ) :
    matLog (reset i σ ρ) = siteOp i (matLog σ) + qi_restOp i (matLog (dropSite i ρ)) := by
  have hr := (hρ.dropSite i).pos
  have h := matLog_reindex (Equiv.funSplitAt i (Fin 2)).symm (σ ⊗ₖ dropSite i ρ) (hσ.kronecker hr).1
  rw [Equiv.symm_symm] at h
  rw [reset_eq_kronecker, h, matLog_kronecker _ _ hσ hr, qs_siteOp_eq_kronecker, qi_restOp, Matrix.submatrix_add]
  rfl

/-- `Tr (ρ - Φ_i ρ) (ln Φ_i(ρ) - ln(⊗ σ)) = 0`: the difference of the logarithms acts on the rest only. -/
lemma qi_trace_reset_sub (i : Fin N) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsFullState (σ i)) (ρ : Op N) (hρ : IsFullState ρ) :
    ((ρ - reset i (σ i) ρ) * (matLog (reset i (σ i) ρ) - matLog (productOp σ))).trace = 0 := by
  have hp : matLog (productOp σ) = siteOp i (matLog (σ i)) + qi_restOp i (matLog (dropSite i (productOp σ))) := by
    rw [← qi_matLog_reset i (σ i) (hσ i).pos _ (isFullState_productOp σ hσ), qs_reset_productOp i σ (hσ i).trace_one]
  rw [hp, qi_matLog_reset i (σ i) (hσ i).pos ρ hρ, add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.trace_sub, qi_trace_mul_restOp, qi_trace_mul_restOp,
    qi_dropSite_sub, qi_dropSite_reset i (σ i) (hσ i).trace_one, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self]

/-- **Theorem 3.1 (2), the Jeffreys identity** for local reset noise and every state of full rank. Every one-qubit
state `σ i` of full rank is a Gibbs state. The identity for `entProd` holds for all real `γ i`. For rates that are not negative `entProd` is the
entropy production (`resetNoise_thermal`). -/
theorem jeffreys (γ : Fin N → ℝ) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsFullState (σ i)) (ρ : Op N) (hρ : IsFullState ρ) :
    entProd (resetNoise γ σ) (productOp σ) ρ = ∑ i, γ i * (relEnt ρ (reset i (σ i) ρ) + relEnt (reset i (σ i) ρ) ρ) := by
  have key : ∀ i, ((reset i (σ i) ρ - ρ) * (matLog ρ - matLog (productOp σ))).trace =
      -((ρ * (matLog ρ - matLog (reset i (σ i) ρ))).trace + (reset i (σ i) ρ * (matLog (reset i (σ i) ρ) - matLog ρ)).trace) := fun i => by
    have h := qi_trace_reset_sub i σ hσ ρ hρ
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub] at h ⊢
    linear_combination -h
  simp only [entProd, qs_resetNoise_apply, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, key, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.add_re, relEnt, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-! ## Pauli noise -/

/-- The logarithm of the maximally mixed state is a number. -/
lemma qi_matLog_maxMixed : matLog (maxMixed N) = ((Real.log (2 ^ N)⁻¹ : ℝ) : ℂ) • (1 : Op N) := by
  have h := matLog_smul (n := Fin N → Fin 2) (2 ^ N)⁻¹ (by positivity) 1 Matrix.PosDef.one
  rw [matLog_one, add_zero] at h
  rw [← h, maxMixed]; push_cast; rfl

/-- The Pauli identity for every positive definite matrix, of any trace. -/
lemma qi_pauli_identity (γ : Fin N → Fin 3 → ℝ) (ρ : Op N) (hρ : ρ.PosDef) :
    entProd (pauliNoise γ) (maxMixed N) ρ = ∑ i, ∑ α, γ i α * relEnt (pauliAt i α * ρ * pauliAt i α) ρ := by
  have key : ∀ i α, ((pauliAt i α * ρ * pauliAt i α - ρ) * (matLog ρ - matLog (maxMixed N))).trace =
      -(pauliAt i α * ρ * pauliAt i α * (matLog (pauliAt i α * ρ * pauliAt i α) - matLog ρ)).trace := fun i α => by
    have hP := pauliAt_mul_self i α
    have hH : (pauliAt i α)ᴴ = pauliAt i α := pauliAt_isHermitian i α
    have hlog : matLog (pauliAt i α * ρ * pauliAt i α) = pauliAt i α * matLog ρ * pauliAt i α := by
      simpa only [hH] using matLog_conj (pauliAt i α) ρ (by rw [hH, hP]) hρ.1
    have h1 : (pauliAt i α * ρ * pauliAt i α).trace = ρ.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    have h2 : (pauliAt i α * ρ * pauliAt i α * (pauliAt i α * matLog ρ * pauliAt i α)).trace = (ρ * matLog ρ).trace := by
      rw [show pauliAt i α * ρ * pauliAt i α * (pauliAt i α * matLog ρ * pauliAt i α) =
        pauliAt i α * (ρ * (pauliAt i α * pauliAt i α) * matLog ρ * pauliAt i α) by simp only [Matrix.mul_assoc], hP, Matrix.mul_one,
        Matrix.trace_mul_comm, Matrix.mul_assoc, hP, Matrix.mul_one]
    rw [hlog, qi_matLog_maxMixed]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, h1, h2]
    ring
  simp only [entProd, qs_pauliNoise_apply, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, key, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, Complex.neg_re, relEnt, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- **Theorem 3.1 (3), local Pauli noise.** For every state of full rank `entProd` is `Σ_i Σ_α γ_{i,α} D(σ_i^α ρ σ_i^α ‖ ρ)`, for all
real `γ_{i,α}`. For rates that are not negative this is the entropy production (`pauliNoise_thermal`). -/
theorem pauli_identity (γ : Fin N → Fin 3 → ℝ) (ρ : Op N) (hρ : IsFullState ρ) :
    entProd (pauliNoise γ) (maxMixed N) ρ = ∑ i, ∑ α, γ i α * relEnt (pauliAt i α * ρ * pauliAt i α) ρ := by
  exact qi_pauli_identity γ ρ hρ.pos

/-! ## Depolarizing noise -/

/-- The maximally mixed qubit is a state of full rank. -/
lemma qi_isFullState_half : IsFullState ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨Matrix.PosDef.one.smul (by positivity), by simp [Matrix.trace_smul, Matrix.trace_one]⟩

/-- The maximally mixed state is the product of maximally mixed qubits. -/
lemma qi_maxMixed_eq_productOp : maxMixed N = productOp fun _ => (2⁻¹ : ℂ) • 1 := by
  have h : ((2⁻¹ : ℂ) • 1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun _ => 2⁻¹ := by rw [Matrix.smul_one_eq_diagonal]
  rw [h, qs_productOp_diagonal, maxMixed, Matrix.smul_one_eq_diagonal]; simp

/-- The forward divergence of the depolarizing reset is `ln 2 - S(i | Q∖i)`. -/
lemma qi_relEnt_reset_half (i : Fin N) (ρ : Op N) (hρ : IsFullState ρ) :
    relEnt ρ (reset i ((2⁻¹ : ℂ) • 1) ρ) = Real.log 2 - condEntropy i ρ := by
  have hl : matLog ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ((-Real.log 2 : ℝ) : ℂ) • 1 := by
    have h := matLog_smul (n := Fin 2) 2⁻¹ (by positivity) 1 Matrix.PosDef.one
    rw [matLog_one, add_zero, Real.log_inv] at h
    rw [← h]; push_cast; rfl
  have hs : siteOp i (((-Real.log 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ((-Real.log 2 : ℝ) : ℂ) • (1 : Op N) := by
    rw [← siteOp_one i]; ext x y; simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]; split <;> simp
  rw [relEnt_eq, qi_matLog_reset i _ qi_isFullState_half.pos ρ hρ, hl, hs, Matrix.mul_add, Matrix.trace_add, qi_trace_mul_restOp, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, hρ.trace_one, condEntropy, entropy, entropy]
  simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
  ring

/-- **Theorem 3.1 (3), depolarizing noise.** With the rates `γ_i / 4` the Pauli noise is the reset to the maximally mixed qubit. For
states of full rank `entProd` splits into a forward part, given by the conditional entropy, and a reverse part. This holds for all real `γ_i`, and
for `γ_i ≥ 0` it is the entropy production. -/
theorem depolarizing_split (γ : Fin N → ℝ) (ρ : Op N) (hρ : IsFullState ρ) :
    pauliNoise (fun i _ => γ i / 4) = resetNoise γ (fun _ : Fin N => (2⁻¹ : ℂ) • 1) ∧
    (∀ i, relEnt ρ (reset i ((2⁻¹ : ℂ) • 1) ρ) = Real.log 2 - condEntropy i ρ) ∧
    entProd (pauliNoise fun i _ => γ i / 4) (maxMixed N) ρ =
      ∑ i, γ i * (Real.log 2 - condEntropy i ρ + relEnt (reset i ((2⁻¹ : ℂ) • 1) ρ) ρ) := by
  have h1 : pauliNoise (fun i _ => γ i / 4) = resetNoise γ (fun _ : Fin N => (2⁻¹ : ℂ) • 1) := by
    refine LinearMap.ext fun τ => ?_
    rw [qs_pauliNoise_apply, qs_resetNoise_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∑ α, pauliAt i α * τ * pauliAt i α = (4 : ℂ) • reset i ((2⁻¹ : ℂ) • 1) τ - τ := eq_sub_of_add_eq' (twirl i τ)
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    module
  refine ⟨h1, fun i => qi_relEnt_reset_half i ρ hρ, ?_⟩
  rw [h1, qi_maxMixed_eq_productOp, jeffreys γ _ (fun _ => qi_isFullState_half) ρ hρ]
  exact Finset.sum_congr rfl fun i _ => by rw [qi_relEnt_reset_half i ρ hρ]

/-- **Theorem 3.1 (2), reset noise** with rates that are not negative is a GKLS generator, and it leaves the product state invariant. -/
theorem resetNoise_thermal (γ : Fin N → ℝ) (hγ : ∀ i, 0 ≤ γ i) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsFullState (σ i)) :
    IsGKLS (resetNoise γ σ) ∧ IsFullState (productOp σ) ∧ resetNoise γ σ (productOp σ) = 0 := by
  have h := isGKLS_resetNoise γ hγ σ fun i => ⟨(hσ i).pos.posSemidef, (hσ i).trace_one⟩
  exact ⟨h.1, isFullState_productOp σ hσ, h.2⟩

/-- **Theorem 3.1 (3), Pauli noise** with rates that are not negative is a GKLS generator, and it leaves the maximally mixed state
invariant. -/
theorem pauliNoise_thermal (γ : Fin N → Fin 3 → ℝ) (hγ : ∀ i α, 0 ≤ γ i α) :
    IsGKLS (pauliNoise γ) ∧ IsFullState (maxMixed N) ∧ pauliNoise γ (maxMixed N) = 0 := by
  have h := isGKLS_pauliNoise γ hγ
  exact ⟨h.1, isFullState_maxMixed, h.2⟩

end MemoryThermodynamics
