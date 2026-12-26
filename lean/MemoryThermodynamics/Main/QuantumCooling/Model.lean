-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.QuantumCooling.Tools

/-!
# The recovery with paired reset jumps

Algebra of the partial isometries, the GKLS form, the invariant state and its logarithm, the trace of `𝓛(X) B`, and the pinched state.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r)

/-! ## Projections and partial isometries -/

/-- the sector projections are idempotent -/
lemma qc_idem (s : Fin M.k) : M.Q s * M.Q s = M.Q s := by simpa using M.mul s s

/-- `V Q_c = V` -/
lemma qc_V_code (α : Fin r) : M.V α * M.Q M.c = M.V α := by
  have h : (M.V α * (1 - M.Q M.c))ᴴ * (M.V α * (1 - M.Q M.c)) = 0 := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, (M.hermitian M.c).eq]
    calc (1 - M.Q M.c) * (M.V α)ᴴ * (M.V α * (1 - M.Q M.c)) = (1 - M.Q M.c) * ((M.V α)ᴴ * M.V α) * (1 - M.Q M.c) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [M.V_source, Matrix.sub_mul, Matrix.one_mul, qc_idem, sub_self, Matrix.zero_mul]
  have h1 := conjTranspose_mul_self_eq_zero.1 h
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

/-- `Q_e V = V` -/
lemma qc_V_error (α : Fin r) : M.Q (M.e α) * M.V α = M.V α := by
  rw [← M.V_range, Matrix.mul_assoc, M.V_source, qc_V_code]

/-- `V† Q_e = V†` -/
lemma qc_Vh_error (α : Fin r) : (M.V α)ᴴ * M.Q (M.e α) = (M.V α)ᴴ := by
  conv_rhs => rw [← qc_V_error M α, conjTranspose_mul, (M.hermitian _).eq]

/-- `Q_c V† = V†` -/
lemma qc_Vh_code (α : Fin r) : M.Q M.c * (M.V α)ᴴ = (M.V α)ᴴ := by
  conv_rhs => rw [← qc_V_code M α, conjTranspose_mul, (M.hermitian _).eq]

/-- a vector that all sector projections annihilate is zero -/
lemma qc_eq_zero (v : n → ℂ) (h : ∀ s, M.Q s *ᵥ v = 0) : v = 0 := by
  rw [← one_mulVec v, ← M.sum, sum_mulVec]
  exact Finset.sum_eq_zero fun s _ => h s

/-! ## The dissipators and the generator -/

/-- the dissipator written out -/
lemma qc_dissipator_apply (L X : Matrix n n ℂ) : dissipator L X = L * X * Lᴴ - (2⁻¹ : ℂ) • (Lᴴ * L * X + X * (Lᴴ * L)) := by
  simp [dissipator, Matrix.mul_assoc]

/-- a rate inside the jump operator -/
lemma qc_dissipator_sqrt (c : ℝ) (hc : 0 ≤ c) (L : Matrix n n ℂ) : dissipator (((√c : ℝ) : ℂ) • L) = (c : ℂ) • dissipator L := by
  have h : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = (c : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have h1 : (((√c : ℝ) : ℂ) • L)ᴴ = ((√c : ℝ) : ℂ) • Lᴴ := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.smul_apply, qc_dissipator_apply, qc_dissipator_apply, h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, smul_sub, smul_add]
  simp only [mul_comm (c : ℂ)]

/-- the recovery written out -/
lemma qc_recovery_apply (Γ Δ : ℝ) (X : Matrix n n ℂ) : M.recovery Γ Δ X =
    ∑ α, ((Γ : ℂ) • ((M.V α)ᴴ * X * M.V α - (2⁻¹ : ℂ) • (M.Q (M.e α) * X + X * M.Q (M.e α))) +
      ((Γ * Real.exp (-Δ) : ℝ) : ℂ) • (M.V α * X * (M.V α)ᴴ - (2⁻¹ : ℂ) • (M.Q M.c * X + X * M.Q M.c))) := by
  rw [ResetModel.recovery, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, qc_dissipator_apply, qc_dissipator_apply, conjTranspose_conjTranspose,
    M.V_source, M.V_range]

/-- the recovery is a GKLS generator -/
lemma qc_isGKLS (Γ Δ : ℝ) (hΓ : 0 < Γ) : IsGKLS (M.recovery Γ Δ) := by
  refine ⟨0, r + r, Fin.append (fun α => ((√Γ : ℝ) : ℂ) • (M.V α)ᴴ) fun α => ((√(Γ * Real.exp (-Δ)) : ℝ) : ℂ) • M.V α, isHermitian_zero, fun X => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  simp only [qc_dissipator_sqrt Γ hΓ.le, qc_dissipator_sqrt _ (mul_pos hΓ (Real.exp_pos (-Δ))).le]
  rw [ResetModel.recovery, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  simp

/-- the trace of `𝓛(X) B` -/
lemma qc_trace_recovery (Γ Δ : ℝ) (X B : Matrix n n ℂ) : (M.recovery Γ Δ X * B).trace.re =
    ∑ α, (Γ * (((M.V α)ᴴ * X * M.V α * B).trace.re - 2⁻¹ * ((M.Q (M.e α) * X * B).trace.re + (X * M.Q (M.e α) * B).trace.re)) +
      Γ * Real.exp (-Δ) * ((M.V α * X * (M.V α)ᴴ * B).trace.re - 2⁻¹ * ((M.Q M.c * X * B).trace.re + (X * M.Q M.c * B).trace.re))) := by
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [qc_recovery_apply, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [h2]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
    Complex.re_ofReal_mul]

/-! ## The invariant state -/

open Classical in
/-- the weight of a sector in the invariant state, before the normalization -/
noncomputable def qcWeight (Δ : ℝ) (s : Fin M.k) : ℝ := if s ∈ Set.range M.e then Real.exp (-Δ) else 1

/-- the weights are positive -/
lemma qc_weight_pos (Δ : ℝ) (s : Fin M.k) : 0 < qcWeight M Δ s := by
  rw [qcWeight]
  split_ifs
  · exact Real.exp_pos _
  · exact one_pos

/-- the weight of the code space -/
lemma qc_weight_code (Δ : ℝ) : qcWeight M Δ M.c = 1 := by
  rw [qcWeight, ite_eq_right]
  rintro ⟨α, h⟩
  exact M.e_ne α h

/-- the weight of a cooled sector -/
lemma qc_weight_error (Δ : ℝ) (α : Fin r) : qcWeight M Δ (M.e α) = Real.exp (-Δ) := by
  rw [qcWeight, ite_eq_left ⟨α, rfl⟩]

/-- a weighted sum of the sector projections has full rank -/
lemma qc_sum_posDef (w : Fin M.k → ℝ) (hw : ∀ s, 0 < w s) : (∑ s, (w s : ℂ) • M.Q s).PosDef := by
  have h := qc_posDef_sum M.Q (fun s => (w s : ℂ) • 1) (fun s => PosDef.one.smul (by exact_mod_cast hw s)) (qc_eq_zero M)
  have h1 : ∑ s, (w s : ℂ) • M.Q s = ∑ s, (M.Q s)ᴴ * ((w s : ℂ) • 1) * M.Q s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(M.hermitian s).eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, qc_idem]
  rw [h1]
  exact h

/-- the invariant state is a weighted sum of the sector projections with positive weights, normalized by a positive number -/
lemma qc_invariant_eq (Δ : ℝ) : ∃ z : ℝ, 0 < z ∧ (∑ s, (qcWeight M Δ s : ℂ) • M.Q s).trace = (z : ℂ) ∧
    M.invariant Δ = ∑ s, ((qcWeight M Δ s / z : ℝ) : ℂ) • M.Q s := by
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact M.code_ne_zero (Subsingleton.elim _ _)
  have h1 := (qc_sum_posDef M (qcWeight M Δ) (qc_weight_pos M Δ)).trace_pos
  obtain ⟨h2, h3⟩ := Complex.pos_iff.1 h1
  have h4 : (∑ s, (qcWeight M Δ s : ℂ) • M.Q s).trace = (((∑ s, (qcWeight M Δ s : ℂ) • M.Q s).trace.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using h3.symm)
  refine ⟨_, h2, h4, ?_⟩
  have h5 : M.invariant Δ = (∑ s, (qcWeight M Δ s : ℂ) • M.Q s).trace⁻¹ • ∑ s, (qcWeight M Δ s : ℂ) • M.Q s := by
    rw [ResetModel.invariant]
    have h6 : ∀ s, ((qcWeight M Δ s : ℝ) : ℂ) = @ite ℂ (s ∈ Set.range M.e) (Classical.propDecidable _) ((Real.exp (-Δ) : ℝ) : ℂ) 1 := fun s => by
      rw [qcWeight]
      split_ifs <;> simp
    simp only [h6]
    congr!
  rw [h5, h4, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, Complex.ofReal_re, ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_inv_mul]

/-- a weighted sum of the sector projections acts on each sector as a number -/
lemma qc_sum_mul (w : Fin M.k → ℂ) (s : Fin M.k) : (∑ t, w t • M.Q t) * M.Q s = w s • M.Q s ∧ M.Q s * (∑ t, w t • M.Q t) = w s • M.Q s := by
  constructor
  · rw [Finset.sum_mul, Finset.sum_eq_single s (fun t _ ht => by rw [Matrix.smul_mul, M.mul, ite_eq_right ht, smul_zero]) (by simp), Matrix.smul_mul, qc_idem]
  · rw [Finset.mul_sum, Finset.sum_eq_single s (fun t _ ht => by rw [Matrix.mul_smul, M.mul, ite_eq_right ht.symm, smul_zero]) (by simp), Matrix.mul_smul,
      qc_idem]

/-- the invariant state has full rank -/
lemma qc_invariant_full (Δ : ℝ) : IsFullState (M.invariant Δ) := by
  obtain ⟨z, hz, h1, h2⟩ := qc_invariant_eq M Δ
  refine ⟨?_, ?_⟩
  · rw [h2]
    exact qc_sum_posDef M _ fun s => div_pos (qc_weight_pos M Δ s) hz
  · have h3 : M.invariant Δ = ((z⁻¹ : ℝ) : ℂ) • ∑ s, (qcWeight M Δ s : ℂ) • M.Q s := by
      rw [h2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
    rw [h3, trace_smul, h1, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.ofReal_one]

/-- the invariant state is invariant -/
lemma qc_recovery_invariant (Γ Δ : ℝ) : M.recovery Γ Δ (M.invariant Δ) = 0 := by
  obtain ⟨z, hz, -, h2⟩ := qc_invariant_eq M Δ
  have h := qc_sum_mul M fun s => ((qcWeight M Δ s / z : ℝ) : ℂ)
  rw [← h2] at h
  rw [qc_recovery_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  have e1 : (M.V α)ᴴ * M.invariant Δ * M.V α = ((qcWeight M Δ (M.e α) / z : ℝ) : ℂ) • M.Q M.c := by
    rw [← qc_V_error M α, ← Matrix.mul_assoc, Matrix.mul_assoc _ (M.invariant Δ), (h (M.e α)).1, conjTranspose_mul, (M.hermitian _).eq,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (M.V α)ᴴ, qc_idem, qc_Vh_error, M.V_source]
  have e2 : M.V α * M.invariant Δ * (M.V α)ᴴ = ((qcWeight M Δ M.c / z : ℝ) : ℂ) • M.Q (M.e α) := by
    conv_lhs => rw [← qc_Vh_code M α, ← Matrix.mul_assoc, Matrix.mul_assoc _ (M.invariant Δ), (h M.c).1, Matrix.mul_smul, Matrix.smul_mul, qc_V_code,
      M.V_range]
  rw [e1, e2, (h (M.e α)).1, (h (M.e α)).2, (h M.c).1, (h M.c).2, qc_weight_code, qc_weight_error]
  have e3 : ((Γ * Real.exp (-Δ) : ℝ) : ℂ) * ((1 / z : ℝ) : ℂ) = (Γ : ℂ) * ((Real.exp (-Δ) / z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    ring
  rw [← two_smul ℂ, ← two_smul ℂ, smul_smul (2⁻¹ : ℂ), smul_smul (2⁻¹ : ℂ), inv_mul_cancel₀ (two_ne_zero), one_smul, one_smul]
  simp only [smul_sub, smul_smul, e3]
  abel

/-- the logarithm of the invariant state is a number on each sector, and the code space lies higher by `Δ` than the cooled sectors -/
lemma qc_log_invariant (Δ : ℝ) : ∃ l : Fin M.k → ℝ, (∀ s, matLog (M.invariant Δ) * M.Q s = (l s : ℂ) • M.Q s ∧
    M.Q s * matLog (M.invariant Δ) = (l s : ℂ) • M.Q s) ∧ ∀ α, l M.c - l (M.e α) = Δ := by
  obtain ⟨z, hz, -, h2⟩ := qc_invariant_eq M Δ
  have h := qc_sum_mul M fun s => ((qcWeight M Δ s / z : ℝ) : ℂ)
  rw [← h2] at h
  have hw : ∀ s, 0 < qcWeight M Δ s / z := fun s => div_pos (qc_weight_pos M Δ s) hz
  have hH := (qc_invariant_full M Δ).pos.isHermitian
  have h3 : ∀ s, matLog (M.invariant Δ) * M.Q s = ((Real.log (qcWeight M Δ s / z) : ℝ) : ℂ) • M.Q s := fun s => by
    rw [qc_matLog_intertwine (M.invariant Δ) (((qcWeight M Δ s / z : ℝ) : ℂ) • 1) (M.Q s) hH
      (PosDef.one.smul (by exact_mod_cast hw s : (0 : ℂ) < ((qcWeight M Δ s / z : ℝ) : ℂ))).isHermitian
      (by rw [(h s).1, Matrix.mul_smul, Matrix.mul_one]), qc_matLog_smul_one _ (hw s), Matrix.mul_smul, Matrix.mul_one]
  refine ⟨fun s => Real.log (qcWeight M Δ s / z), fun s => ⟨h3 s, ?_⟩, fun α => ?_⟩
  · have h4 := congrArg conjTranspose (h3 s)
    rwa [conjTranspose_mul, (M.hermitian s).eq, (matLog_isHermitian _).eq, conjTranspose_smul, (M.hermitian s).eq, Complex.star_def,
      Complex.conj_ofReal] at h4
  · simp only [qc_weight_code, qc_weight_error]
    rw [Real.log_div one_ne_zero hz.ne', Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_one, Real.log_exp]
    ring

/-! ## The pinched state -/

/-- `Q_s 𝓟(ρ) = Q_s ρ Q_s = 𝓟(ρ) Q_s` -/
lemma qc_pinch_mul (ρ : Matrix n n ℂ) (s : Fin M.k) : M.Q s * M.pinch ρ = M.Q s * ρ * M.Q s ∧ M.pinch ρ * M.Q s = M.Q s * ρ * M.Q s := by
  constructor
  · rw [ResetModel.pinch, Finset.mul_sum, Finset.sum_eq_single s ?_ (by simp)]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, qc_idem]
    · intro t _ ht
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, M.mul, ite_eq_right ht.symm, Matrix.zero_mul, Matrix.zero_mul]
  · rw [ResetModel.pinch, Finset.sum_mul, Finset.sum_eq_single s ?_ (by simp)]
    · rw [Matrix.mul_assoc _ (M.Q s), qc_idem]
    · intro t _ ht
      rw [Matrix.mul_assoc _ (M.Q t), M.mul, ite_eq_right ht, Matrix.mul_zero]

/-- the pinched state has full rank -/
lemma qc_pinch_posDef (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) : (M.pinch ρ).PosDef := by
  have h := qc_posDef_sum M.Q (fun _ => ρ) (fun _ => hρ) (qc_eq_zero M)
  simp only [(M.hermitian _).eq] at h
  exact h

/-- the generator does not see the difference between `ρ` and the pinched state, when it is tested with a matrix that commutes with the sectors -/
lemma qc_trace_pinch (Γ Δ : ℝ) (ρ B : Matrix n n ℂ) (hB : ∀ s, B * M.Q s = M.Q s * B) :
    (M.recovery Γ Δ (M.pinch ρ) * B).trace.re = (M.recovery Γ Δ ρ * B).trace.re := by
  have e1 : ∀ s, (M.Q s * M.pinch ρ * B).trace = (M.Q s * ρ * B).trace := fun s => by
    rw [(qc_pinch_mul M ρ s).1, Matrix.mul_assoc _ (M.Q s), ← hB, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qc_idem]
  have e2 : ∀ s, (M.pinch ρ * M.Q s * B).trace = (ρ * M.Q s * B).trace := fun s => by
    rw [(qc_pinch_mul M ρ s).2, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hB, ← Matrix.mul_assoc (M.Q s),
      qc_idem, Matrix.mul_assoc]
  have e3 : ∀ α, (M.V α)ᴴ * M.pinch ρ * M.V α = (M.V α)ᴴ * ρ * M.V α := fun α => by
    calc (M.V α)ᴴ * M.pinch ρ * M.V α = (M.V α)ᴴ * M.Q (M.e α) * M.pinch ρ * M.V α := by rw [qc_Vh_error]
      _ = (M.V α)ᴴ * (M.Q (M.e α) * M.pinch ρ) * M.V α := by rw [← Matrix.mul_assoc]
      _ = ((M.V α)ᴴ * M.Q (M.e α)) * ρ * (M.Q (M.e α) * M.V α) := by rw [(qc_pinch_mul M ρ _).1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [qc_Vh_error, qc_V_error]
  have e4 : ∀ α, M.V α * M.pinch ρ * (M.V α)ᴴ = M.V α * ρ * (M.V α)ᴴ := fun α => by
    calc M.V α * M.pinch ρ * (M.V α)ᴴ = M.V α * M.Q M.c * M.pinch ρ * (M.V α)ᴴ := by rw [qc_V_code]
      _ = M.V α * (M.Q M.c * M.pinch ρ) * (M.V α)ᴴ := by rw [← Matrix.mul_assoc]
      _ = (M.V α * M.Q M.c) * ρ * (M.Q M.c * (M.V α)ᴴ) := by rw [(qc_pinch_mul M ρ _).1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [qc_V_code, qc_Vh_code]
  rw [qc_trace_recovery, qc_trace_recovery]
  simp only [e1, e2, e3, e4]

/-- **the pinching lowers the entropy production** -/
lemma qc_pinch_le (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) :
    entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) ≤ entProd (M.recovery Γ Δ) (M.invariant Δ) ρ := by
  have hτ := qc_pinch_posDef M ρ hρ
  have hτQ : ∀ s, M.pinch ρ * M.Q s = M.Q s * M.pinch ρ := fun s => by rw [(qc_pinch_mul M ρ s).1, (qc_pinch_mul M ρ s).2]
  obtain ⟨l, hl, -⟩ := qc_log_invariant M Δ
  -- the logarithms of the pinched state and of the invariant state commute with the sectors
  have hB : ∀ s, (matLog (M.pinch ρ) - matLog (M.invariant Δ)) * M.Q s = M.Q s * (matLog (M.pinch ρ) - matLog (M.invariant Δ)) := fun s => by
    rw [Matrix.sub_mul, Matrix.mul_sub, (hl s).1, (hl s).2, qc_matLog_intertwine _ _ _ hτ.isHermitian hτ.isHermitian (hτQ s)]
  have h1 := qc_trace_pinch M Γ Δ ρ _ hB
  -- it remains to compare `ln ρ` with `ln 𝓟(ρ)`
  have h2 : (M.recovery Γ Δ ρ * (matLog ρ - matLog (M.pinch ρ))).trace.re ≤ 0 := by
    rw [qc_trace_recovery]
    refine Finset.sum_nonpos fun α _ => ?_
    have a1 := qc_loss (M.Q (M.e α)) ρ _ (M.hermitian _) (qc_idem M _) hρ hτ (qc_pinch_mul M ρ _).1 (hτQ _)
    have a2 := qc_loss (M.Q M.c) ρ _ (M.hermitian _) (qc_idem M _) hρ hτ (qc_pinch_mul M ρ _).1 (hτQ _)
    have a3 := qc_compress (M.Q M.c) ((M.V α)ᴴ * ρ * M.V α) ρ _ (M.hermitian _) (qc_idem M _) (hρ.posSemidef.conjTranspose_mul_mul_same _)
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, qc_Vh_code]) (by rw [Matrix.mul_assoc, qc_V_code]) hρ hτ.isHermitian (qc_pinch_mul M ρ _).1
    have a4 := qc_compress (M.Q (M.e α)) (M.V α * ρ * (M.V α)ᴴ) ρ _ (M.hermitian _) (qc_idem M _) (hρ.posSemidef.mul_mul_conjTranspose_same _)
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, qc_V_error]) (by rw [Matrix.mul_assoc, qc_Vh_error]) hρ hτ.isHermitian (qc_pinch_mul M ρ _).1
    have a5 : ∀ Y : Matrix n n ℂ, (Y * matLog ρ).trace.re ≤ (Y * matLog (M.pinch ρ)).trace.re →
        (Y * (matLog ρ - matLog (M.pinch ρ))).trace.re ≤ 0 := fun Y hY => by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
      linarith
    have b1 := a5 _ a3
    have b2 := a5 _ a4
    refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos hΓ.le ?_) (mul_nonpos_of_nonneg_of_nonpos (mul_pos hΓ (Real.exp_pos _)).le ?_)
    · linarith [a1.1, a1.2]
    · linarith [a2.1, a2.2]
  have h3 : (M.recovery Γ Δ ρ * (matLog ρ - matLog (M.invariant Δ))).trace.re = (M.recovery Γ Δ ρ * (matLog ρ - matLog (M.pinch ρ))).trace.re +
      (M.recovery Γ Δ ρ * (matLog (M.pinch ρ) - matLog (M.invariant Δ))).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.mul_add, sub_add_sub_cancel]
  rw [entProd, entProd, h1, h3]
  linarith

end MemoryThermodynamics
