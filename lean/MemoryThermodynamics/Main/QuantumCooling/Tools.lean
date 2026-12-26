-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Convex

/-!
# Matrix tools for the quantum recovery

The logarithm carries intertwining relations, `A T = T B → (ln A) T = T (ln B)`. This replaces all functional calculus on blocks. The logarithm
is operator concave in the form of a trace, and Klein's inequality holds with a matrix `T` between the two bases.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the logarithm carries an intertwining relation -/
lemma qc_matLog_intertwine (A B T : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A * T = T * B) :
    matLog A * T = T * matLog B := by
  obtain ⟨U, hU, eA⟩ := eb_exists_diag A hA
  obtain ⟨V, hV, eB⟩ := eb_exists_diag B hB
  generalize hA.eigenvalues = p at eA
  generalize hB.eigenvalues = q at eB
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  -- the relation between two matrices in the eigenbases
  have key : ∀ x y : n → ℂ, (U * diagonal x * Uᴴ * T = T * (V * diagonal y * Vᴴ) ↔ diagonal x * (Uᴴ * T * V) = Uᴴ * T * V * diagonal y) := by
    intro x y
    constructor
    · intro h1
      calc diagonal x * (Uᴴ * T * V) = Uᴴ * (U * diagonal x * Uᴴ * T) * V := by
            simp only [← Matrix.mul_assoc]; rw [hU, Matrix.one_mul]
        _ = Uᴴ * (T * (V * diagonal y * Vᴴ)) * V := by rw [h1]
        _ = Uᴴ * T * V * diagonal y * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.mul_one]
    · intro h1
      calc U * diagonal x * Uᴴ * T = U * (diagonal x * (Uᴴ * T * V)) * Vᴴ := by
            simp only [Matrix.mul_assoc]; rw [hV', Matrix.mul_one]
        _ = U * (Uᴴ * T * V * diagonal y) * Vᴴ := by rw [h1]
        _ = (U * Uᴴ) * T * (V * diagonal y * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU', Matrix.one_mul]
  rw [eA, eB, key] at h
  rw [eA, eB, eb_matLog_diag U hU, eb_matLog_diag V hV, key]
  ext i j
  have h1 := congrFun (congrFun h i) j
  rw [diagonal_mul, mul_diagonal] at h1 ⊢
  by_cases h2 : (Uᴴ * T * V) i j = 0
  · rw [h2, mul_zero, zero_mul]
  · have h3 : (p i : ℂ) = q j := mul_right_cancel₀ h2 (by rw [h1, mul_comm])
    rw [Complex.ofReal_inj.mp h3, mul_comm]

/-- the logarithm of a positive multiple of the identity -/
lemma qc_matLog_smul_one (c : ℝ) (hc : 0 < c) : matLog ((c : ℂ) • (1 : Matrix n n ℂ)) = ((Real.log c : ℝ) : ℂ) • 1 := by
  rw [matLog_smul c hc 1 PosDef.one, matLog_one, add_zero]

omit [DecidableEq n] in
/-- a sum `Σ T_i† ρ_i T_i` has full rank, if all `ρ_i` have full rank and no vector is annihilated by all `T_i` -/
lemma qc_posDef_sum {ι : Type*} [Fintype ι] (T ρ : ι → Matrix n n ℂ) (hρ : ∀ i, (ρ i).PosDef) (hT : ∀ v, (∀ i, T i *ᵥ v = 0) → v = 0) :
    (∑ i, (T i)ᴴ * ρ i * T i).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · exact (posSemidef_sum _ fun i _ => (hρ i).posSemidef.conjTranspose_mul_mul_same (T i)).isHermitian
  · have h1 : ∀ i, star v ⬝ᵥ ((T i)ᴴ * ρ i * T i) *ᵥ v = star (T i *ᵥ v) ⬝ᵥ ρ i *ᵥ (T i *ᵥ v) := fun i => by
      simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
    rw [sum_mulVec, dotProduct_sum]
    simp only [h1]
    obtain ⟨i, hi⟩ : ∃ i, T i *ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (hT v h)
    exact Finset.sum_pos' (fun j _ => (hρ j).posSemidef.dotProduct_mulVec_nonneg _) ⟨i, Finset.mem_univ i, (hρ i).dotProduct_mulVec_pos hi⟩

/-- the logarithm is operator concave: the midpoint, tested with a positive semidefinite matrix -/
lemma qc_log_midpoint (Y A B : Matrix n n ℂ) (hY : Y.PosSemidef) (hA : A.PosDef) (hB : B.PosDef) :
    2⁻¹ * (Y * matLog A).trace.re + 2⁻¹ * (Y * matLog B).trace.re ≤ (Y * matLog ((2⁻¹ : ℂ) • A + (2⁻¹ : ℂ) • B)).trace.re := by
  have h2 : (0 : ℂ) < 2⁻¹ := by simp
  have hM : ((2⁻¹ : ℂ) • A + (2⁻¹ : ℂ) • B).PosDef := (hA.smul h2).add (hB.smul h2)
  generalize hMdef : (2⁻¹ : ℂ) • A + (2⁻¹ : ℂ) • B = C at hM
  -- first for a matrix of full rank
  have full : ∀ Z : Matrix n n ℂ, Z.PosDef →
      2⁻¹ * (Z * matLog A).trace.re + 2⁻¹ * (Z * matLog B).trace.re ≤ (Z * matLog C).trace.re := by
    intro Z hZ
    have e1 : ∑ i : Fin 2, (((fun _ => 2⁻¹ : Fin 2 → ℝ) i : ℝ) : ℂ) • (fun _ => Z : Fin 2 → Matrix n n ℂ) i = Z := by
      rw [Fin.sum_univ_two]
      simp only [← add_smul]
      norm_num
    have e2 : ∑ i : Fin 2, (((fun _ => 2⁻¹ : Fin 2 → ℝ) i : ℝ) : ℂ) • (![A, B] : Fin 2 → Matrix n n ℂ) i = C := by
      rw [Fin.sum_univ_two, ← hMdef]
      simp
    have h := ec_convex Finset.univ (fun _ : Fin 2 => (2⁻¹ : ℝ)) (fun _ _ => by norm_num) (fun _ => Z) ![A, B] (fun _ _ => hZ)
      (fun i _ => by fin_cases i <;> simpa) (by rw [e1]; exact hZ) (by rw [e2]; exact hM)
    rw [e1, e2, Fin.sum_univ_two] at h
    simp only [relEnt_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  -- then `Y + ε` with `ε → 0`; the inequality is affine in `ε`
  set d : Matrix n n ℂ → ℝ := fun Z => (Z * matLog C).trace.re - (2⁻¹ * (Z * matLog A).trace.re + 2⁻¹ * (Z * matLog B).trace.re) with hd
  have hlin : ∀ ε : ℝ, d (Y + (ε : ℂ) • 1) = d Y + ε * d 1 := by
    intro ε
    simp only [hd, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hnn : ∀ ε : ℝ, 0 < ε → 0 ≤ d Y + ε * d 1 := by
    intro ε hε
    have hε' : (0 : ℂ) < (ε : ℂ) := by exact_mod_cast hε
    have h := full (Y + (ε : ℂ) • 1) ((PosDef.one.smul hε').posSemidef_add hY)
    rw [← hlin]
    simp only [hd]
    linarith
  have h0 : 0 ≤ d Y := by
    by_contra hneg
    push Not at hneg
    have h1 := hnn (-d Y / (2 * (|d 1| + 1))) (by positivity [neg_pos.mpr hneg])
    have h3 : -d Y / (2 * (|d 1| + 1)) * d 1 ≤ -d Y / 2 := by
      have h4 : 0 < |d 1| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [le_abs_self (d 1), neg_pos.mpr hneg]
    linarith
  simp only [hd] at h0
  linarith

/-- **Klein's inequality with a matrix between the two bases** -/
lemma qc_klein_twisted (A B T : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosDef) :
    (A * (T * Tᴴ)).trace.re - (T * B * Tᴴ).trace.re ≤ (A * matLog A * (T * Tᴴ)).trace.re - (A * (T * matLog B * Tᴴ)).trace.re := by
  obtain ⟨U, hU, eA⟩ := eb_exists_diag A hA.isHermitian
  obtain ⟨V, hV, eB⟩ := eb_exists_diag B hB.isHermitian
  have hp := hA.eigenvalues_nonneg
  have hq := hB.eigenvalues_pos
  generalize hA.isHermitian.eigenvalues = p at eA hp
  generalize hB.isHermitian.eigenvalues = q at eB hq
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have key := eb_trace_mul_diag U (T * V)
  have eT : ∀ y : n → ℂ, T * V * diagonal y * (T * V)ᴴ = T * (V * diagonal y * Vᴴ) * Tᴴ := fun y => by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have o1 : ∀ W : Matrix n n ℂ, W * Wᴴ = 1 → W * diagonal (fun _ => ((1 : ℝ) : ℂ)) * Wᴴ = 1 := fun W hW => by
    rw [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hW]
  -- the four traces as double sums
  have t1 := key (fun i => p i * Real.log (p i)) fun _ => 1
  have t2 := key p fun j => Real.log (q j)
  have t3 := key p fun _ => 1
  have t4 := key (fun _ => 1) q
  rw [eT, o1 V hV', Matrix.mul_one] at t1 t3
  rw [eT] at t2 t4
  rw [o1 U hU', Matrix.one_mul] at t4
  have eAL : U * diagonal (fun i => ((p i * Real.log (p i) : ℝ) : ℂ)) * Uᴴ = A * matLog A := by
    rw [eA, eb_matLog_diag U hU, eb_mul_diag U hU]
    simp only [Complex.ofReal_mul]
  rw [eAL] at t1
  rw [← eA] at t2 t3
  rw [← eb_matLog_diag V hV, ← eB] at t2
  rw [← eB] at t4
  rw [t1, t2, t3, t4, ← sub_nonneg]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h := mul_nonneg (Complex.normSq_nonneg ((Uᴴ * (T * V)) i j)) (eb_scalar_klein (p i) (q j) (hp i) (hq j)).1
  linarith

/-- operator Jensen for a projection `Q`: on the block `Q` the logarithm of the block is at least the block of the logarithm -/
lemma qc_compress (Q Y ρ τ : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hY : Y.PosSemidef) (hY1 : Q * Y = Y) (hY2 : Y * Q = Y)
    (hρ : ρ.PosDef) (hτ : τ.IsHermitian) (hτρ : Q * τ = Q * ρ * Q) : (Y * matLog ρ).trace.re ≤ (Y * matLog τ).trace.re := by
  -- the reflection `U = 2 Q - 1`
  set U : Matrix n n ℂ := (2 : ℂ) • Q - 1 with hUdef
  have hUh : Uᴴ = U := by
    rw [hUdef, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hQ.eq]
    simp
  have hUU : Uᴴ * U = 1 := by
    rw [hUh, hUdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hQ2, Matrix.one_mul, Matrix.mul_one]
    module
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hUY : Uᴴ * Y * U = Y := by
    rw [hUh, hUdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hY1, hY2, Matrix.one_mul, Matrix.mul_one]
    module
  have hρ' : (U * ρ * Uᴴ).PosDef := by
    refine hρ.mul_mul_conjTranspose_same fun x y hxy => ?_
    have h := congrArg (fun z => z ᵥ* Uᴴ) hxy
    simpa only [vecMul_vecMul, hUU', vecMul_one] using h
  have h := qc_log_midpoint Y ρ (U * ρ * Uᴴ) hY hρ hρ'
  have e1 : (Y * matLog (U * ρ * Uᴴ)).trace = (Y * matLog ρ).trace := by
    rw [matLog_conj U ρ hUU hρ.isHermitian]
    calc (Y * (U * matLog ρ * Uᴴ)).trace = (Y * U * matLog ρ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * Y * U * matLog ρ).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUY]
  have hC : ((2⁻¹ : ℂ) • ρ + (2⁻¹ : ℂ) • (U * ρ * Uᴴ)) * Q = Q * τ := by
    rw [hτρ, hUh, hUdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, hQ2, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    module
  have hCh : ((2⁻¹ : ℂ) • ρ + (2⁻¹ : ℂ) • (U * ρ * Uᴴ)).IsHermitian := by
    have h3 : ∀ X : Matrix n n ℂ, X.IsHermitian → ((2⁻¹ : ℂ) • X).IsHermitian := fun X hX => by
      rw [IsHermitian, conjTranspose_smul, hX.eq]
      simp
    exact (h3 _ hρ.isHermitian).add (h3 _ hρ'.isHermitian)
  have h4 := qc_matLog_intertwine _ τ Q hCh hτ hC
  have e2 : (Y * matLog ((2⁻¹ : ℂ) • ρ + (2⁻¹ : ℂ) • (U * ρ * Uᴴ))).trace = (Y * matLog τ).trace := by
    conv_lhs => rw [← hY1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h4, ← Matrix.mul_assoc, hY2]
  rw [e1, e2] at h
  linarith

/-- the loss terms: on the block `Q` the trace of `ρ ln ρ` is at least that of the pinched matrix -/
lemma qc_loss (Q ρ τ : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hρ : ρ.PosDef) (hτ : τ.PosDef) (hτρ : Q * τ = Q * ρ * Q)
    (hτQ : τ * Q = Q * τ) :
    0 ≤ (Q * ρ * (matLog ρ - matLog τ)).trace.re ∧ 0 ≤ (ρ * Q * (matLog ρ - matLog τ)).trace.re := by
  have h := qc_klein_twisted ρ τ Q hρ.posSemidef hτ
  have hL := qc_matLog_intertwine τ τ Q hτ.isHermitian hτ.isHermitian hτQ
  rw [hQ.eq, hQ2] at h
  have e1 : (Q * τ * Q).trace = (ρ * Q).trace := by
    rw [hτρ, Matrix.mul_assoc _ Q Q, hQ2, trace_mul_comm, ← Matrix.mul_assoc, hQ2, trace_mul_comm]
  have e2 : (ρ * matLog ρ * Q).trace = (Q * ρ * matLog ρ).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
  have e3 : (ρ * (Q * matLog τ * Q)).trace = (Q * ρ * matLog τ).trace := by
    rw [Matrix.mul_assoc Q, hL, ← Matrix.mul_assoc Q, hQ2, ← hL, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [e1, e2, e3, sub_self] at h
  have h1 : 0 ≤ (Q * ρ * (matLog ρ - matLog τ)).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    exact h
  refine ⟨h1, ?_⟩
  -- the second trace is the complex conjugate of the first
  have e4 : (ρ * Q * (matLog ρ - matLog τ)).trace = star (Q * ρ * (matLog ρ - matLog τ)).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, (matLog_isHermitian ρ).eq, (matLog_isHermitian τ).eq,
      hρ.isHermitian.eq, hQ.eq, trace_mul_comm]
  rw [e4, Complex.star_def, Complex.conj_re]
  exact h1

end MemoryThermodynamics
