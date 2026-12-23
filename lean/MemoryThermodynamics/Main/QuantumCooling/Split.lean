-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.QuantumCooling.Model

/-!
# The entropy production of the pinched state

A matrix `Y` on the block `Q` is filled up to `Y + (1 - Q)`, which has full rank when `Y` has full rank on the block. The logarithms of `Y` and
of the filled matrix agree on the block. This gives Klein's inequality for the logical states, and the split of the entropy production.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Matrices on one block -/

/-- on the block `Q` the logarithm of `Z` is the logarithm of the filled matrix `Z + (1 - Q)` -/
lemma qc_log_fill (Q Y Z : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hZ : Z.IsHermitian) (hY2 : Y * Q = Y)
    (hZ1 : Q * Z = Z) (hZ2 : Z * Q = Z) : (Y * matLog Z).trace = (Y * matLog (Z + (1 - Q))).trace := by
  have hF : (Z + (1 - Q)).IsHermitian := hZ.add (isHermitian_one.sub hQ)
  have h1 := qc_matLog_intertwine Z (Z + (1 - Q)) Q hZ hF (by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hQ2, sub_self, add_zero, hZ1, hZ2])
  have h2 := qc_matLog_intertwine Z Z Q hZ hZ (by rw [hZ1, hZ2])
  conv_lhs => rw [← hY2, Matrix.mul_assoc, ← h2, h1, ← Matrix.mul_assoc, hY2]

/-- on the complement of the block the logarithm of the filled matrix is zero -/
lemma qc_log_fill_compl (Q Z : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hZ : Z.IsHermitian) (hZ1 : Q * Z = Z) :
    (1 - Q) * matLog (Z + (1 - Q)) = 0 := by
  have h := qc_matLog_intertwine 1 (Z + (1 - Q)) (1 - Q) isHermitian_one (hZ.add (isHermitian_one.sub hQ)) (by
    have h1 : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ2, sub_self, sub_zero]
    rw [Matrix.mul_add, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, hZ1, sub_self, zero_add])
  rw [← h, matLog_one, Matrix.zero_mul]

/-- the relative entropy of two matrices on the block `Q` is that of the filled matrices -/
lemma qc_relEnt_fill (Q Y Z : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (hY1 : Q * Y = Y)
    (hY2 : Y * Q = Y) (hZ1 : Q * Z = Z) (hZ2 : Z * Q = Z) : relEnt Y Z = relEnt (Y + (1 - Q)) (Z + (1 - Q)) := by
  rw [relEnt, relEnt, Matrix.add_mul, Matrix.mul_sub (1 - Q), qc_log_fill_compl Q Y hQ hQ2 hY hY1, qc_log_fill_compl Q Z hQ hQ2 hZ hZ1, sub_self,
    add_zero, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, ← qc_log_fill Q Y Y hQ hQ2 hY hY2 hY1 hY2,
    ← qc_log_fill Q Y Z hQ hQ2 hZ hY2 hZ1 hZ2]

/-- Klein's inequality on one block -/
lemma qc_klein_block (Q Y Z : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hY1 : Q * Y = Y) (hY2 : Y * Q = Y) (hZ1 : Q * Z = Z)
    (hZ2 : Z * Q = Z) (hY : (Y + (1 - Q)).PosDef) (hZ : (Z + (1 - Q)).PosDef) (h : Y.trace = Z.trace) :
    0 ≤ relEnt Y Z ∧ (relEnt Y Z = 0 → Y = Z) := by
  have hH : ∀ X : Matrix n n ℂ, (X + (1 - Q)).PosDef → X.IsHermitian := fun X hX => by
    simpa using hX.isHermitian.sub (isHermitian_one.sub hQ)
  have ht : (Y + (1 - Q)).trace = (Z + (1 - Q)).trace := by rw [trace_add, trace_add, h]
  rw [qc_relEnt_fill Q Y Z hQ hQ2 (hH Y hY) (hH Z hZ) hY1 hY2 hZ1 hZ2]
  exact ⟨relEnt_nonneg _ _ hY.posSemidef hZ ht, fun h0 => add_right_cancel ((relEnt_eq_zero_iff _ _ hY.posSemidef hZ ht).1 h0)⟩

/-! ## The logical states -/

variable {r : ℕ} (M : ResetModel n r)

/-- `c T† ρ T` fills up to a matrix of full rank, for a partial isometry `T` that starts on the code space -/
lemma qc_fill_posDef (T ρ : Matrix n n ℂ) (hT : Tᴴ * T = M.Q M.c) (hρ : ρ.PosDef) (c : ℝ) (hc : 0 < c) :
    ((c : ℂ) • (Tᴴ * ρ * T) + (1 - M.Q M.c)).PosDef := by
  have hP : (1 - M.Q M.c)ᴴ = 1 - M.Q M.c := (isHermitian_one.sub (M.hermitian _)).eq
  have hP2 : (1 - M.Q M.c) * (1 - M.Q M.c) = 1 - M.Q M.c := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, qc_idem, sub_self, sub_zero]
  have h := qc_posDef_sum ![T, 1 - M.Q M.c] ![(c : ℂ) • ρ, 1]
    (fun i => by
      fin_cases i
      · exact hρ.smul (by exact_mod_cast hc)
      · exact PosDef.one)
    (fun v hv => by
      have h1 : T *ᵥ v = 0 := hv 0
      have h2 : (1 - M.Q M.c) *ᵥ v = 0 := hv 1
      rw [sub_mulVec, one_mulVec, ← hT, ← mulVec_mulVec, h1, mulVec_zero, sub_zero] at h2
      exact h2)
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rwa [hP, Matrix.mul_one, hP2, Matrix.mul_smul, Matrix.smul_mul] at h

/-- the facts about one logical state `Y = p⁻¹ T† ρ T` with `T† T = Q_c`, `T T† = P` and `p = Tr P ρ` -/
lemma qc_logical (T P ρ : Matrix n n ℂ) (hT : Tᴴ * T = M.Q M.c) (hTP : T * Tᴴ = P) (hP : P.IsHermitian) (hP2 : P * P = P) (hP0 : P ≠ 0)
    (hTQ : T * M.Q M.c = T) (hρ : ρ.PosDef) :
    0 < (P * ρ).trace.re ∧
    Tᴴ * ρ * T = (((P * ρ).trace.re : ℝ) : ℂ) • ((((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T)) ∧
    ((((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T)).trace = 1 ∧
    M.Q M.c * ((((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T)) = (((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T) ∧
    (((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T) * M.Q M.c = (((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T) ∧
    ((((P * ρ).trace.re : ℝ) : ℂ)⁻¹ • (Tᴴ * ρ * T) + (1 - M.Q M.c)).PosDef := by
  obtain ⟨-, h2, h3⟩ := ec_weight_pos P ρ hP hP2 hP0 hρ
  have h4 : (Tᴴ * ρ * T).trace = (((P * ρ).trace.re : ℝ) : ℂ) := by rw [← h2, trace_mul_comm, ← Matrix.mul_assoc, hTP]
  have hTQ' : M.Q M.c * Tᴴ = Tᴴ := by
    conv_rhs => rw [← hTQ, conjTranspose_mul, (M.hermitian _).eq]
  generalize (P * ρ).trace.re = p at h3 h4
  have h5 : (p : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ h5, one_smul]
  · rw [trace_smul, h4, smul_eq_mul, inv_mul_cancel₀ h5]
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTQ']
  · rw [Matrix.smul_mul, Matrix.mul_assoc, hTQ]
  · have h6 := qc_fill_posDef M T ρ hT hρ p⁻¹ (inv_pos.2 h3)
    rwa [Complex.ofReal_inv] at h6

/-- the facts about the logical state of the code space -/
lemma qc_logicalC (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    0 < M.popC ρ ∧ M.Q M.c * ρ * M.Q M.c = (M.popC ρ : ℂ) • M.logicalC ρ ∧ (M.logicalC ρ).trace = 1 ∧
    M.Q M.c * M.logicalC ρ = M.logicalC ρ ∧ M.logicalC ρ * M.Q M.c = M.logicalC ρ ∧ (M.logicalC ρ + (1 - M.Q M.c)).PosDef := by
  have hH := (M.hermitian M.c).eq
  have h := qc_logical M (M.Q M.c) (M.Q M.c) ρ (by rw [hH, qc_idem]) (by rw [hH, qc_idem]) (M.hermitian _) (qc_idem M _) M.code_ne_zero
    (qc_idem M _) hρ
  rw [hH] at h
  exact h

/-- the facts about the logical state of a cooled sector -/
lemma qc_logicalE (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) (α : Fin r) :
    0 < M.popE ρ α ∧ (M.V α)ᴴ * ρ * M.V α = (M.popE ρ α : ℂ) • M.logicalE ρ α ∧ (M.logicalE ρ α).trace = 1 ∧
    M.Q M.c * M.logicalE ρ α = M.logicalE ρ α ∧ M.logicalE ρ α * M.Q M.c = M.logicalE ρ α ∧ (M.logicalE ρ α + (1 - M.Q M.c)).PosDef := by
  refine qc_logical M (M.V α) (M.Q (M.e α)) ρ (M.V_source α) (M.V_range α) (M.hermitian _) (qc_idem M _) (fun h0 => M.code_ne_zero ?_)
    (qc_V_code M α) hρ
  have h1 : M.V α = 0 := by rw [← qc_V_error M α, h0, Matrix.zero_mul]
  rw [← M.V_source α, h1, Matrix.mul_zero]

/-! ## The split of the entropy production -/

/-- the logarithm of the pinched state on a sector: `(ln τ) T = T (ln p + ln (Y + (1 - Q_c)))`, when `τ T = T (p Y)` -/
lemma qc_log_pinch (T τ Y : Matrix n n ℂ) (p : ℝ) (hp : 0 < p) (hτ : τ.IsHermitian) (hTQ : T * M.Q M.c = T)
    (hY : (Y + (1 - M.Q M.c)).PosDef) (h : τ * T = T * ((p : ℂ) • Y)) :
    matLog τ * T = T * (((Real.log p : ℝ) : ℂ) • 1 + matLog (Y + (1 - M.Q M.c))) := by
  have hp' : (0 : ℂ) < (p : ℂ) := by exact_mod_cast hp
  rw [← matLog_smul p hp _ hY]
  refine qc_matLog_intertwine _ _ _ hτ (hY.smul hp').isHermitian ?_
  rw [h, smul_add, Matrix.mul_add, Matrix.mul_smul _ _ (1 - M.Q M.c), Matrix.mul_sub, Matrix.mul_one, hTQ, sub_self, smul_zero, add_zero]

/-- **the entropy production of the pinched state** is the classical one plus the divergences between the logical states -/
lemma qc_split (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) = populationEP Γ Δ (M.popC ρ) (M.popE ρ) +
      ∑ α, (Γ * M.popE ρ α * relEnt (M.logicalE ρ α) (M.logicalC ρ) +
        Γ * Real.exp (-Δ) * M.popC ρ * relEnt (M.logicalC ρ) (M.logicalE ρ α)) := by
  have hτ := qc_pinch_posDef M ρ hρ
  obtain ⟨l, hl, hlΔ⟩ := qc_log_invariant M Δ
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := qc_logicalC M ρ hρ
  have hQ := M.hermitian M.c
  have hH : ∀ X : Matrix n n ℂ, (X + (1 - M.Q M.c)).PosDef → X.IsHermitian := fun X hX => by
    simpa using hX.isHermitian.sub (isHermitian_one.sub hQ)
  have q1 := fun s => (qc_pinch_mul M ρ s).1
  have q2 := fun s => (qc_pinch_mul M ρ s).2
  generalize M.pinch ρ = τ at hτ q1 q2
  generalize hBdef : matLog τ - matLog (M.invariant Δ) = B
  -- `B` on the code space
  have hBc : B * M.Q M.c = M.Q M.c * (((Real.log (M.popC ρ) - l M.c : ℝ) : ℂ) • 1 + matLog (M.logicalC ρ + (1 - M.Q M.c))) := by
    rw [← hBdef, Matrix.sub_mul, (hl _).1, qc_log_pinch M (M.Q M.c) τ (M.logicalC ρ) (M.popC ρ) c1 hτ.isHermitian (qc_idem M _) c6
      (by rw [Matrix.mul_smul, c4, ← c2, q2])]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_sub, sub_smul]
    abel
  rw [entProd, hBdef, qc_trace_recovery, populationEP, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := qc_logicalE M ρ hρ α
  -- `B` on the cooled sector
  have hBe : B * M.V α = M.V α * (((Real.log (M.popE ρ α) - l (M.e α) : ℝ) : ℂ) • 1 + matLog (M.logicalE ρ α + (1 - M.Q M.c))) := by
    have h1 : τ * M.V α = M.V α * ((M.popE ρ α : ℂ) • M.logicalE ρ α) := by
      rw [← e2]
      calc τ * M.V α = τ * M.Q (M.e α) * M.V α := by rw [Matrix.mul_assoc, qc_V_error]
        _ = M.Q (M.e α) * ρ * (M.Q (M.e α) * M.V α) := by rw [q2]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [qc_V_error, ← M.V_range]; simp only [Matrix.mul_assoc]
    have h2 : matLog (M.invariant Δ) * M.V α = (l (M.e α) : ℂ) • M.V α := by
      conv_lhs => rw [← qc_V_error M α, ← Matrix.mul_assoc, (hl _).1, Matrix.smul_mul, qc_V_error]
    rw [← hBdef, Matrix.sub_mul, h2, qc_log_pinch M (M.V α) τ (M.logicalE ρ α) (M.popE ρ α) e1 hτ.isHermitian (qc_V_code M α) e6 h1]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_sub, sub_smul]
    abel
  -- the trace of `p Y (x + L)` for a state `Y`
  have tr : ∀ (Y L : Matrix n n ℂ) (p x : ℝ), Y.trace = 1 →
      ((p : ℂ) • Y * ((x : ℂ) • 1 + L)).trace.re = p * (x + (Y * L).trace.re) := fun Y L p x hY => by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, hY,
      smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re]
  -- the blocks of the pinched state
  have b1 : (M.V α)ᴴ * τ * M.V α = (M.popE ρ α : ℂ) • M.logicalE ρ α := by
    rw [← e2]
    calc (M.V α)ᴴ * τ * M.V α = (M.V α)ᴴ * (τ * M.Q (M.e α)) * M.V α := by simp only [Matrix.mul_assoc]; rw [qc_V_error]
      _ = ((M.V α)ᴴ * M.Q (M.e α)) * ρ * (M.Q (M.e α) * M.V α) := by rw [q2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [qc_Vh_error, qc_V_error]
  have b2 : τ * M.Q M.c = (M.popC ρ : ℂ) • M.logicalC ρ := by rw [q2, c2]
  -- the gain and loss terms
  have g1 : ((M.V α)ᴴ * τ * M.V α * B).trace.re = M.popE ρ α * ((Real.log (M.popC ρ) - l M.c) +
      (M.logicalE ρ α * matLog (M.logicalC ρ)).trace.re) := by
    rw [qc_log_fill (M.Q M.c) (M.logicalE ρ α) (M.logicalC ρ) hQ (qc_idem M _) (hH _ c6) e5 c4 c5, ← tr _ _ _ _ e3, b1]
    generalize ((Real.log (M.popC ρ) - l M.c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + matLog (M.logicalC ρ + (1 - M.Q M.c)) = G at hBc
    have h1 : ((M.popE ρ α : ℂ) • M.logicalE ρ α * B).trace = ((M.popE ρ α : ℂ) • M.logicalE ρ α * G).trace := by
      rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul]
      congr 1
      calc (M.logicalE ρ α * B).trace = (M.Q M.c * (M.logicalE ρ α * B)).trace := by rw [← Matrix.mul_assoc, e4]
        _ = (M.logicalE ρ α * (B * M.Q M.c)).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
        _ = _ := by rw [hBc, ← Matrix.mul_assoc, e5]
    rw [h1]
  have g2 : (M.Q (M.e α) * τ * B).trace.re = M.popE ρ α * ((Real.log (M.popE ρ α) - l (M.e α)) +
      (M.logicalE ρ α * matLog (M.logicalE ρ α)).trace.re) := by
    rw [qc_log_fill (M.Q M.c) (M.logicalE ρ α) (M.logicalE ρ α) hQ (qc_idem M _) (hH _ e6) e5 e4 e5, ← tr _ _ _ _ e3, ← b1]
    generalize ((Real.log (M.popE ρ α) - l (M.e α) : ℝ) : ℂ) • (1 : Matrix n n ℂ) + matLog (M.logicalE ρ α + (1 - M.Q M.c)) = G at hBe
    have h1 : (M.Q (M.e α) * τ * B).trace = ((M.V α)ᴴ * τ * M.V α * G).trace := by
      calc (M.Q (M.e α) * τ * B).trace = (M.V α * ((M.V α)ᴴ * τ * B)).trace := by rw [← M.V_range]; simp only [Matrix.mul_assoc]
        _ = ((M.V α)ᴴ * τ * (B * M.V α)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBe]; simp only [Matrix.mul_assoc]
    rw [h1]
  have g2' : (τ * M.Q (M.e α) * B).trace.re = (M.Q (M.e α) * τ * B).trace.re := by rw [q1, q2]
  have g3 : (M.V α * τ * (M.V α)ᴴ * B).trace.re = M.popC ρ * ((Real.log (M.popE ρ α) - l (M.e α)) +
      (M.logicalC ρ * matLog (M.logicalE ρ α)).trace.re) := by
    rw [qc_log_fill (M.Q M.c) (M.logicalC ρ) (M.logicalE ρ α) hQ (qc_idem M _) (hH _ e6) c5 e4 e5, ← tr _ _ _ _ c3, ← b2]
    generalize ((Real.log (M.popE ρ α) - l (M.e α) : ℝ) : ℂ) • (1 : Matrix n n ℂ) + matLog (M.logicalE ρ α + (1 - M.Q M.c)) = G at hBe
    have h1 : (M.V α * τ * (M.V α)ᴴ * B).trace = (τ * M.Q M.c * G).trace := by
      calc (M.V α * τ * (M.V α)ᴴ * B).trace = (M.V α * (τ * (M.V α)ᴴ * B)).trace := by simp only [Matrix.mul_assoc]
        _ = (τ * (M.V α)ᴴ * (B * M.V α)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBe, ← M.V_source α]; simp only [Matrix.mul_assoc]
    rw [h1]
  have g4 : (M.Q M.c * τ * B).trace.re = M.popC ρ * ((Real.log (M.popC ρ) - l M.c) + (M.logicalC ρ * matLog (M.logicalC ρ)).trace.re) := by
    rw [qc_log_fill (M.Q M.c) (M.logicalC ρ) (M.logicalC ρ) hQ (qc_idem M _) (hH _ c6) c5 c4 c5, ← tr _ _ _ _ c3, ← b2]
    generalize ((Real.log (M.popC ρ) - l M.c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + matLog (M.logicalC ρ + (1 - M.Q M.c)) = G at hBc
    have h1 : (M.Q M.c * τ * B).trace = (τ * M.Q M.c * G).trace := by
      calc (M.Q M.c * τ * B).trace = (M.Q M.c * (τ * B)).trace := by rw [Matrix.mul_assoc]
        _ = (τ * (B * M.Q M.c)).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
        _ = _ := by rw [hBc, ← Matrix.mul_assoc]
    rw [h1]
  have g4' : (τ * M.Q M.c * B).trace.re = (M.Q M.c * τ * B).trace.re := by rw [q1, q2]
  -- the logarithm in the classical part
  have hlog : Real.log (Γ * M.popE ρ α / (Γ * Real.exp (-Δ) * M.popC ρ)) = Real.log (M.popE ρ α) + Δ - Real.log (M.popC ρ) := by
    have hE := Real.exp_pos (-Δ)
    rw [Real.log_div (mul_pos hΓ e1).ne' (mul_pos (mul_pos hΓ hE) c1).ne', Real.log_mul hΓ.ne' e1.ne', Real.log_mul (mul_pos hΓ hE).ne' c1.ne',
      Real.log_mul hΓ.ne' hE.ne', Real.log_exp]
    ring
  have hr : ∀ Y Z : Matrix n n ℂ, relEnt Y Z = (Y * matLog Y).trace.re - (Y * matLog Z).trace.re := fun Y Z => by
    rw [relEnt, Matrix.mul_sub, trace_sub, Complex.sub_re]
  have hΔ := hlΔ α
  rw [g1, g2', g2, g3, g4', g4, hlog, coolingCurrent, hr, hr]
  generalize Real.exp (-Δ) = E
  rw [← hΔ]
  ring

/-- Klein's inequality for the logical states, and the classical part is at most the entropy production of the pinched state -/
lemma qc_population_le (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    (∀ α, 0 ≤ relEnt (M.logicalE ρ α) (M.logicalC ρ) ∧ 0 ≤ relEnt (M.logicalC ρ) (M.logicalE ρ α) ∧
      (relEnt (M.logicalE ρ α) (M.logicalC ρ) = 0 → M.logicalE ρ α = M.logicalC ρ)) ∧
    populationEP Γ Δ (M.popC ρ) (M.popE ρ) ≤ entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) := by
  obtain ⟨c1, -, c3, c4, c5, c6⟩ := qc_logicalC M ρ hρ
  have h : ∀ α, 0 ≤ relEnt (M.logicalE ρ α) (M.logicalC ρ) ∧ 0 ≤ relEnt (M.logicalC ρ) (M.logicalE ρ α) ∧
      (relEnt (M.logicalE ρ α) (M.logicalC ρ) = 0 → M.logicalE ρ α = M.logicalC ρ) := fun α => by
    obtain ⟨-, -, e3, e4, e5, e6⟩ := qc_logicalE M ρ hρ α
    have h1 := qc_klein_block (M.Q M.c) _ _ (M.hermitian _) (qc_idem M _) e4 e5 c4 c5 e6 c6 (e3.trans c3.symm)
    have h2 := qc_klein_block (M.Q M.c) _ _ (M.hermitian _) (qc_idem M _) c4 c5 e4 e5 c6 e6 (c3.trans e3.symm)
    exact ⟨h1.1, h2.1, h1.2⟩
  refine ⟨h, ?_⟩
  rw [qc_split M Γ Δ hΓ ρ hρ]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun α _ => ?_)
  have e1 := (qc_logicalE M ρ hρ α).1
  exact add_nonneg (mul_nonneg (mul_pos hΓ e1).le (h α).1) (mul_nonneg (mul_pos (mul_pos hΓ (Real.exp_pos _)) c1).le (h α).2.1)

end MemoryThermodynamics
