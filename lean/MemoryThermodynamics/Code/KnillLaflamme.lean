-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Qubit.Site
public import MemoryThermodynamics.Code.KnillLaflamme.Gram

/-!
# Codes of distance at least two: the conditional entropy of a logical state

`S(i | Q∖i) = -S(ρ_i)`, by orthonormal vectors in place of a purification.
With `ρ = A A†`, `A† = A`, the reduced state of the rest has the entropy of `B† B`, whose blocks are `A† (|a⟩⟨b|)_i A`.
For a logical state of a code of distance two these blocks are `(ρ_i)_{b a} ρ`, so `B† B = ρ_iᵀ ⊗ ρ`.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-- the constant of the Knill–Laflamme condition is the expectation value in any logical state -/
lemma kl_compress (P : Op N) (hd : DistTwo P) (ρ : Op N) (hρ : IsLogical P ρ) (hPρ : P * ρ = ρ) (i : Fin N)
    (E : Matrix (Fin 2) (Fin 2) ℂ) : P * siteOp i E * P = (E * marginal i ρ).trace • P := by
  obtain ⟨c, hc⟩ := hd i E
  have h : (siteOp i E * ρ).trace = c := by
    calc (siteOp i E * ρ).trace = (siteOp i E * (P * ρ * P)).trace := by rw [hρ.2]
      _ = (P * siteOp i E * P * ρ).trace := by
          rw [Matrix.mul_assoc P ρ P, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ P]
          simp only [Matrix.mul_assoc]
      _ = c := by rw [hc, Matrix.smul_mul, hPρ, Matrix.trace_smul, hρ.1.trace_one, smul_eq_mul, mul_one]
  rw [hc, ← trace_siteOp_mul, h]

/-- a logical state is fixed by the projector from the left -/
lemma kl_proj_mul (P : Op N) (hP : IsCode P) (ρ : Op N) (hρ : IsLogical P ρ) : P * ρ = ρ := by
  conv_lhs => rw [← hρ.2]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.idem, hρ.2]

/-- the projector fixes a square root of a logical state -/
lemma kl_proj_mul_sqrt (P A : Op N) (h : P * (A * Aᴴ) = A * Aᴴ) : P * A = A := by
  have h0 : (P - 1) * A * Aᴴ = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, h, Matrix.one_mul, sub_self]
  have h1 := (Matrix.mul_self_mul_conjTranspose_eq_zero A (P - 1)).1 (by rwa [← Matrix.mul_assoc])
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h1

/-- the Gram matrix of a logical state is a tensor product -/
lemma kl_gram_eq (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρ A : Op N) (hρ : IsLogical P ρ) (hA : Aᴴ = A) (hAA : A * A = ρ) (i : Fin N) :
    (klSplit i A)ᴴ * klSplit i A = (marginal i ρ)ᵀ ⊗ₖ ρ := by
  have hPA : P * A = A := kl_proj_mul_sqrt P A (by rw [hA, hAA]; exact kl_proj_mul P hP ρ hρ)
  have hAP : A * P = A := by
    have := congrArg Matrix.conjTranspose hPA
    rwa [Matrix.conjTranspose_mul, hA, hP.hermitian.eq] at this
  have key : ∀ E, A * siteOp i E * A = (E * marginal i ρ).trace • ρ := by
    intro E
    calc A * siteOp i E * A = (A * P) * siteOp i E * (P * A) := by rw [hPA, hAP]
      _ = A * (P * siteOp i E * P) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [kl_compress P hd ρ hρ (kl_proj_mul P hP ρ hρ), Matrix.mul_smul, hAP, Matrix.smul_mul, hAA]
  ext ⟨a, k⟩ ⟨b, l⟩
  rw [kl_split_gram, hA, key, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.trace_single_mul, one_smul]

/-- **Theorem 3.2 (1)** -/
theorem condEntropy_of_isLogical (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρ : Op N) (hρ : IsLogical P ρ) (i : Fin N) :
    condEntropy i ρ = -entropy (marginal i ρ) := by
  obtain ⟨A, hA, hAA⟩ := kl_exists_sqrt ρ hρ.1.pos
  have hm := hρ.1.marginal i
  have hmT : IsState (marginal i ρ)ᵀ := ⟨hm.pos.transpose, by rw [Matrix.trace_transpose, hm.trace_one]⟩
  have h1 := kl_entropy_dropSite i A
  rw [hA, hAA, kl_gram_eq P hP hd ρ A hρ hA hAA i, entropy_kronecker _ _ hmT hρ.1, kl_entropy_transpose _ hm.pos.isHermitian] at h1
  rw [condEntropy, h1]
  ring

/-- the maximally mixed qubit has full rank -/
lemma kl_half_posDef : ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  have h : (0 : ℂ) < 2⁻¹ := by norm_num
  exact Matrix.PosDef.one.smul h

/-- the maximally mixed qubit has trace one -/
lemma kl_half_trace : ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 1 := by
  simp [Matrix.trace_smul, Matrix.trace_one]

/-- the logarithm of the maximally mixed qubit -/
lemma kl_matLog_half : matLog ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ((-Real.log 2 : ℝ) : ℂ) • 1 := by
  have h := matLog_smul (2⁻¹ : ℝ) (by norm_num) (1 : Matrix (Fin 2) (Fin 2) ℂ) Matrix.PosDef.one
  rw [matLog_one, add_zero, Real.log_inv] at h
  rw [← h]
  norm_num

/-- the entropy of a qubit is `ln 2` for the maximally mixed state only -/
theorem entropy_qubit_eq_iff (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : IsState σ) : entropy σ = Real.log 2 ↔ σ = (2⁻¹ : ℂ) • 1 := by
  rw [← relEnt_eq_zero_iff σ _ hσ.pos kl_half_posDef (by rw [hσ.trace_one, kl_half_trace]), relEnt_eq, kl_matLog_half, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, hσ.trace_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  constructor <;> intro h <;> linarith

/-- `Tr ω (1 ⊗ L) = Tr ω_2 L` -/
lemma kl_trace_mul_one_kronecker {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] (ω : Matrix (n × a) (n × a) ℂ)
    (L : Matrix a a ℂ) : (ω * ((1 : Matrix n n ℂ) ⊗ₖ L)).trace = (traceFst ω * L).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, traceFst,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  simp [Finset.sum_comm (s := (Finset.univ : Finset a)) (t := (Finset.univ : Finset n))]

/-- the universal bound for a state of full rank -/
lemma kl_neg_log_two_le_of_posDef (ρ : Op N) (hρ : IsFullState ρ) (i : Fin N) : -Real.log 2 ≤ condEntropy i ρ := by
  obtain ⟨A, hA, hAA⟩ := kl_exists_sqrt ρ hρ.pos.posSemidef
  have h1 := kl_entropy_dropSite i A
  have h2 := kl_traceFst_gram i A
  rw [hA, hAA] at h1 h2
  set ω := (klSplit i A)ᴴ * klSplit i A with hω
  have htr : ω.trace = 1 := by
    have h := kl_trace_mul_one_kronecker ω (1 : Op N)
    rwa [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, h2, hρ.trace_one] at h
  have h3 := relEnt_nonneg ω (((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ ρ) (Matrix.posSemidef_conjTranspose_mul_self _)
    (kl_half_posDef.kronecker hρ.pos) (by rw [Matrix.trace_kronecker, kl_half_trace, hρ.trace_one, htr, mul_one])
  rw [relEnt_eq, matLog_kronecker _ _ kl_half_posDef hρ.pos, kl_matLog_half, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.mul_add,
    Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr, kl_trace_mul_one_kronecker, h2, smul_eq_mul, mul_one,
    Complex.add_re, Complex.ofReal_re] at h3
  rw [condEntropy, h1]
  have h4 : entropy ρ = -(ρ * matLog ρ).trace.re := rfl
  linarith

/-- the universal bound for every state -/
theorem neg_log_two_le_condEntropy (ρ : Op N) (hρ : IsState ρ) (i : Fin N) : -Real.log 2 ≤ condEntropy i ρ := by
  have hτ : IsFullState (maxMixed N) := isFullState_maxMixed
  let r : ℝ → Op N := fun t => ((1 - t : ℝ) : ℂ) • ρ + (t : ℂ) • maxMixed N
  have hr : ∀ t, (r t).IsHermitian := fun t =>
    (hρ.pos.isHermitian.smul (by simp [IsSelfAdjoint])).add (hτ.pos.isHermitian.smul (by simp [IsSelfAdjoint]))
  have hlim : ∀ x y, Filter.Tendsto (fun t => r t x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ρ x y)) := by
    intro x y
    have hc : Continuous fun t => r t x y := by
      simp only [r, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have h := hc.tendsto 0
    simp only [r, sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim2 : ∀ x y, Filter.Tendsto (fun t => dropSite i (r t) x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (dropSite i ρ x y)) := by
    intro x y
    simp only [dropSite, Matrix.of_apply]
    exact tendsto_finsetSum _ fun b _ => hlim _ _
  have hr2 : ∀ t, (dropSite i (r t)).IsHermitian := by
    intro t
    ext x y
    simp only [dropSite, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    exact Finset.sum_congr rfl fun b _ => (hr t).apply _ _
  have hT := (entropy_tendsto _ r ρ hr hlim).sub (entropy_tendsto _ (fun t => dropSite i (r t)) (dropSite i ρ) hr2 hlim2)
  refine ge_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine kl_neg_log_two_le_of_posDef (r t) ⟨?_, ?_⟩ i
  · refine Matrix.PosDef.posSemidef_add (hρ.pos.smul ?_) (hτ.pos.smul ?_)
    · exact_mod_cast (sub_pos.2 ht.2).le
    · exact_mod_cast ht.1
  · simp only [r, Matrix.trace_add, Matrix.trace_smul, hρ.trace_one, hτ.trace_one, smul_eq_mul, mul_one]
    push_cast
    ring

/-- a logical state of a code of distance at least two does not have full rank -/
theorem not_posDef_of_isLogical (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρ : Op N) (hρ : IsLogical P ρ) (i : Fin N) : ¬ ρ.PosDef := by
  intro h
  have h1 : P = 1 := by
    have h2 := kl_proj_mul P hP ρ hρ
    exact h.isUnit.mul_right_cancel (by rw [h2, Matrix.one_mul])
  obtain ⟨c, hc⟩ := hd i (Matrix.single 0 1 1)
  rw [h1, Matrix.one_mul, Matrix.mul_one] at hc
  have h3 := congrFun (congrFun hc (extend i 0 fun _ => 0)) (extend i 1 fun _ => 0)
  have hne : extend i 0 (fun _ => 0) ≠ extend i 1 (fun _ => 0) := by
    intro h4
    have := congrFun h4 i
    rw [kl_extend_same, kl_extend_same] at this
    exact absurd this (by decide)
  rw [kl_siteOp_extend, Matrix.smul_apply, Matrix.one_apply_ne hne] at h3
  simp at h3

end MemoryThermodynamics
