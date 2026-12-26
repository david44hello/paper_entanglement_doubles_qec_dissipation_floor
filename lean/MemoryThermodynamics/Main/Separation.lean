-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Convex
public import MemoryThermodynamics.Main.Identities
public import MemoryThermodynamics.Code.KnillLaflamme
public import MemoryThermodynamics.Code.Stabilizer
public import MemoryThermodynamics.Entropy.Mixing
public import MemoryThermodynamics.Main.Threshold

/-!
# Theorem 3.2 (1): separable states, codes, and states near a code
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ### One site against the rest -/

/-- the split of the site `i` from the others -/
abbrev spE (i : Fin N) : (Fin N → Fin 2) ≃ Fin 2 × ({j // j ≠ i} → Fin 2) := Equiv.funSplitAt i (Fin 2)

/-- the conditional entropy after the split -/
lemma sp_condEntropy (i : Fin N) (ρ : Op N) (hρ : ρ.IsHermitian) :
    condEntropy i ρ = entropy (ρ.submatrix (spE i).symm (spE i).symm) - entropy (traceFst (ρ.submatrix (spE i).symm (spE i).symm)) := by
  unfold condEntropy
  rw [entropy_reindex (spE i) ρ hρ, dropSite_eq_traceFst]

lemma sp_isState (i : Fin N) {ρ : Op N} (hρ : IsState ρ) : IsState (ρ.submatrix (spE i).symm (spE i).symm) :=
  ⟨hρ.pos.submatrix _, by rw [← hρ.trace_one]; exact Equiv.sum_comp (spE i).symm fun x => ρ x x⟩

/-- the conditional entropy is concave -/
lemma sp_concave {ι : Type*} (i : Fin N) (s : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) (ρ : ι → Op N)
    (hρ : ∀ k ∈ s, IsState (ρ k)) (hsum : (∑ k ∈ s, (w k : ℂ) • ρ k).IsHermitian) :
    ∑ k ∈ s, w k * condEntropy i (ρ k) ≤ condEntropy i (∑ k ∈ s, (w k : ℂ) • ρ k) := by
  have h := condEntropy_concave s w hw hw1 (fun k => (ρ k).submatrix (spE i).symm (spE i).symm) fun k hk => sp_isState i (hρ k hk)
  have e : ∑ k ∈ s, (w k : ℂ) • (ρ k).submatrix (spE i).symm (spE i).symm = (∑ k ∈ s, (w k : ℂ) • ρ k).submatrix (spE i).symm (spE i).symm := by
    ext x y; simp [Matrix.sum_apply]
  rw [e] at h
  rw [sp_condEntropy i _ hsum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) h
  rw [sp_condEntropy i _ (hρ k hk).pos.isHermitian]

/-- a product operator is not changed when one site is reset to its own state -/
lemma sp_productOp (i : Fin N) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (h : (σ i).trace = 1) : reset i (σ i) (productOp σ) = productOp σ := by
  ext x y
  have h1 (b : Fin 2) : productOp σ (extend i b fun j => x j) (extend i b fun j => y j) = σ i b b * ∏ j ∈ Finset.univ.erase i, σ j (x j) (y j) := by
    unfold productOp
    rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [extend]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.ne_of_mem_erase hj
      simp [extend, hj']
  have h2 : reset i (σ i) (productOp σ) x y = σ i (x i) (y i) * ∑ b, productOp σ (extend i b fun j => x j) (extend i b fun j => y j) := rfl
  rw [h2, Finset.sum_congr rfl fun b _ => h1 b, ← Finset.sum_mul]
  have h3 : ∑ b, σ i b b = 1 := h
  rw [h3, one_mul]
  exact (Finset.mul_prod_erase Finset.univ (fun j => σ j (x j) (y j)) (Finset.mem_univ i))

lemma sp_productOp_isState (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsState (σ i)) : IsState (productOp σ) := by
  choose B hB hBB using fun i => kl_exists_sqrt (σ i) (hσ i).pos
  have h : productOp σ = (productOp B)ᴴ * productOp B := by
    rw [qs_productOp_conjTranspose, qs_productOp_mul]
    exact congrArg productOp (funext fun i => by rw [(hB i), hBB i])
  refine ⟨h ▸ Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  rw [qs_productOp_trace]; exact Finset.prod_eq_one fun i _ => (hσ i).trace_one

/-- the conditional entropy of a product state is the entropy of the site -/
lemma sp_condEntropy_product (i : Fin N) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsState (σ i)) :
    condEntropy i (productOp σ) = entropy (σ i) := by
  have hs := sp_productOp_isState σ hσ
  have h1 : entropy (productOp σ) = entropy (σ i) + entropy (dropSite i (productOp σ)) := by
    conv_lhs => rw [← sp_productOp i σ (hσ i).trace_one, reset_eq_kronecker]
    have hd := hs.dropSite i
    have := entropy_reindex (spE i).symm (σ i ⊗ₖ dropSite i (productOp σ)) ((hσ i).pos.kronecker hd.pos).isHermitian
    rw [Equiv.symm_symm] at this
    rw [this, entropy_kronecker _ _ (hσ i) hd]
  unfold condEntropy; linarith

/-- a marginal has entropy at most `ln 2` -/
lemma sp_marginal_le (i : Fin N) {ρ : Op N} (hρ : IsState ρ) : entropy (marginal i ρ) ≤ Real.log 2 := by
  simpa using entropy_le _ (hρ.marginal i)

/-! ### Resets of one site -/

lemma sp_reset_isState (i : Fin N) {ρ : Op N} (hρ : IsState ρ) {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : IsState σ) : IsState (reset i σ ρ) :=
  ⟨by rw [reset_eq_kronecker]; exact (hσ.pos.kronecker (hρ.dropSite i).pos).submatrix _,
    by rw [qs_trace_reset, hσ.trace_one, hρ.trace_one, one_mul]⟩

/-- after a reset the site is independent of the rest -/
lemma sp_condEntropy_reset (i : Fin N) (ρ : Op N) (hρ : IsState ρ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : IsState σ) :
    condEntropy i (reset i σ ρ) = entropy σ := by
  have hd := hρ.dropSite i
  have h := entropy_reindex (spE i).symm (σ ⊗ₖ dropSite i ρ) (hσ.pos.kronecker hd.pos).isHermitian
  rw [Equiv.symm_symm] at h
  unfold condEntropy
  rw [qi_dropSite_reset i σ hσ.trace_one ρ, reset_eq_kronecker, h, entropy_kronecker _ _ hσ hd]; ring

/-- the divergence of a state from its own reset, for every state -/
lemma sp_relEntropy_reset (i : Fin N) (ρ : Op N) (hρ : IsState ρ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : IsFullState σ) :
    relEntropy ρ (reset i σ ρ) = ((entropy (dropSite i ρ) - entropy ρ - (marginal i ρ * matLog σ).trace.re : ℝ) : EReal) := by
  have h : relEntropy (ρ.submatrix (spE i).symm (spE i).symm) (σ ⊗ₖ dropSite i ρ) =
      ((entropy (dropSite i ρ) - entropy ρ - (marginal i ρ * matLog σ).trace.re : ℝ) : EReal) := by
    rw [← entropy_reindex (spE i) ρ hρ.pos.isHermitian]
    exact em_relEntropy_kron _ (sp_isState i hρ) σ hσ.pos
  have e : (reset i σ ρ).submatrix (spE i).symm (spE i).symm = σ ⊗ₖ dropSite i ρ := by
    rw [reset_eq_kronecker]; ext x y; simp
  rw [← h, ← em_relEntropy_reindex (spE i) ρ (reset i σ ρ) hρ.pos.isHermitian
    (sp_reset_isState i hρ ⟨hσ.pos.posSemidef, hσ.trace_one⟩).pos.isHermitian, e]

/-- the conditional entropy is at most `ln 2`, for every state -/
lemma sp_condEntropy_le (ρ : Op N) (hρ : IsState ρ) (i : Fin N) : condEntropy i ρ ≤ Real.log 2 := by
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
  refine le_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hf : IsFullState (r t) := by
    refine ⟨Matrix.PosDef.posSemidef_add (hρ.pos.smul ?_) (hτ.pos.smul ?_), ?_⟩
    · exact_mod_cast (sub_pos.2 ht.2).le
    · exact_mod_cast ht.1
    · simp only [r, Matrix.trace_add, Matrix.trace_smul, hρ.trace_one, hτ.trace_one, smul_eq_mul, mul_one]
      push_cast
      ring
  have h1 := qi_relEnt_reset_half i (r t) hf
  have hf2 := hf.reset i qi_isFullState_half
  have h2 := relEnt_nonneg _ _ hf.pos.posSemidef hf2.pos (by rw [hf.trace_one, hf2.trace_one])
  rw [h1] at h2
  change condEntropy i (r t) ≤ Real.log 2
  linarith

/-! ### Codes: the one-qubit marginals are fixed -/

/-- for a code of distance at least two the one-qubit marginal of every operator on the code is fixed up to its trace -/
lemma sp_marginal_of_code (P : Op N) (hP : IsCode P) (hd : DistTwo P) (i : Fin N) (b c : Fin 2) :
    ∃ k : ℂ, ∀ X : Op N, P * X * P = X → marginal i X b c = k * X.trace := by
  obtain ⟨k, hk⟩ := hd i (Matrix.single c b 1)
  refine ⟨k, fun X hX => ?_⟩
  have h1 : (siteOp i (Matrix.single c b 1) * X).trace = marginal i X b c := by
    rw [trace_siteOp_mul, Matrix.trace_single_mul, one_smul]
  have h2 : P * X = X := by
    conv_lhs => rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.idem]
    exact hX
  rw [← h1]
  calc (siteOp i (Matrix.single c b 1) * X).trace = (siteOp i (Matrix.single c b 1) * (P * X * P)).trace := by rw [hX]
    _ = (P * siteOp i (Matrix.single c b 1) * P * X).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = k * X.trace := by rw [hk, Matrix.smul_mul, h2, Matrix.trace_smul, smul_eq_mul]

/-! ### The thermal qubit -/

lemma sp_gibbs (β ω : ℝ) : gibbs β ((ω / 2 : ℂ) • pauli 3) =
    diagonal fun b : Fin 2 => (((2 * Real.cosh (β * ω / 2))⁻¹ * Real.exp (![-(β * ω / 2), β * ω / 2] b) : ℝ) : ℂ) := by
  have h : (ω / 2 : ℂ) • pauli 3 = diagonal fun b : Fin 2 => ((![ω / 2, -(ω / 2)] b : ℝ) : ℂ) := by
    ext b c; fin_cases b <;> fin_cases c <;> simp [pauli]
  have hb : ∀ b : Fin 2, -β * ![ω / 2, -(ω / 2)] b = ![-(β * ω / 2), β * ω / 2] b := fun b => by fin_cases b <;> simp <;> ring
  have hc : cfc (fun x : ℝ => Real.exp (-β * x)) ((ω / 2 : ℂ) • pauli 3) =
      diagonal fun b : Fin 2 => ((Real.exp (![-(β * ω / 2), β * ω / 2] b) : ℝ) : ℂ) := by
    have h1 := eb_cfc_diag (fun x : ℝ => Real.exp (-β * x)) (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp) ![ω / 2, -(ω / 2)]
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul] at h1
    rw [h, h1]; simp only [hb]
  have ht : (diagonal fun b : Fin 2 => ((Real.exp (![-(β * ω / 2), β * ω / 2] b) : ℝ) : ℂ)).trace = ((2 * Real.cosh (β * ω / 2) : ℝ) : ℂ) := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two, ← Complex.ofReal_add, Real.cosh_eq]
    refine congrArg _ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  unfold gibbs
  rw [hc, ht]
  ext b c; by_cases hbc : b = c
  · subst hbc; simp
  · simp [hbc]

lemma sp_gibbs_full (β ω : ℝ) : IsFullState (gibbs β ((ω / 2 : ℂ) • pauli 3)) := by
  have hc := Real.cosh_pos (β * ω / 2)
  rw [sp_gibbs]
  refine ⟨Matrix.PosDef.diagonal fun b => ?_, ?_⟩
  · have : 0 < (2 * Real.cosh (β * ω / 2))⁻¹ * Real.exp (![-(β * ω / 2), β * ω / 2] b) := by positivity
    exact_mod_cast this
  · rw [Matrix.trace_diagonal, Fin.sum_univ_two, ← Complex.ofReal_add, ← mul_add]
    have : Real.exp (![-(β * ω / 2), β * ω / 2] 0) + Real.exp (![-(β * ω / 2), β * ω / 2] 1) = 2 * Real.cosh (β * ω / 2) := by
      rw [Real.cosh_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [this, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

/-- `Tr (1/2) ln σ_β = -ln (2 cosh (βω/2))` -/
lemma sp_gibbs_log (β ω : ℝ) : (((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * matLog (gibbs β ((ω / 2 : ℂ) • pauli 3))).trace.re =
    -Real.log (2 * Real.cosh (β * ω / 2)) := by
  have hc := Real.cosh_pos (β * ω / 2)
  have hl : ∀ b : Fin 2, Real.log ((2 * Real.cosh (β * ω / 2))⁻¹ * Real.exp (![-(β * ω / 2), β * ω / 2] b)) =
      -Real.log (2 * Real.cosh (β * ω / 2)) + ![-(β * ω / 2), β * ω / 2] b := fun b => by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  rw [sp_gibbs, matLog_diagonal, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_diagonal, Fin.sum_univ_two, hl, hl,
    ← Complex.ofReal_add, smul_eq_mul, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### Continuity near a code -/

section Parts
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma sp_traceNorm (A U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (d : n → ℝ) (e : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    traceNorm A = ∑ i, |d i| := by
  rw [e, traceNorm, eb_cfc_diag _ U hU, eb_trace_diag U hU, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma sp_diag_state (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) (t : ℝ) (ht : 0 < t) (h : ∑ i, d i = t) :
    IsState ((t : ℂ)⁻¹ • (U * diagonal (fun i => (d i : ℂ)) * Uᴴ)) := by
  have h1 : (diagonal fun i => (d i : ℂ)).PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    show (0 : ℂ) ≤ (d i : ℂ); exact_mod_cast hd i
  refine ⟨(h1.mul_mul_conjTranspose_same U).smul (by rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.2 ht).le), ?_⟩
  rw [Matrix.trace_smul, eb_trace_diag U hU, ← Complex.ofReal_sum, h, smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast ht.ne')]

/-- the positive and the negative part of the difference of two states -/
lemma sp_parts (ρ τ : Matrix n n ℂ) (hρ : IsState ρ) (hτ : IsState τ) : 0 ≤ traceNorm (ρ - τ) ∧
    (ρ = τ ∨ ∃ Δ Δ' : Matrix n n ℂ, 0 < traceNorm (ρ - τ) / 2 ∧ IsState Δ ∧ IsState Δ' ∧
      ρ + ((traceNorm (ρ - τ) / 2 : ℝ) : ℂ) • Δ' = τ + ((traceNorm (ρ - τ) / 2 : ℝ) : ℂ) • Δ) := by
  have hH : (ρ - τ).IsHermitian := hρ.pos.isHermitian.sub hτ.pos.isHermitian
  obtain ⟨U, hU, e⟩ := eb_exists_diag _ hH
  generalize hH.eigenvalues = d at e
  have hsum : ∑ i, d i = 0 := by
    have h1 : (ρ - τ).trace = 0 := by rw [Matrix.trace_sub, hρ.trace_one, hτ.trace_one, sub_self]
    rw [e, eb_trace_diag U hU] at h1; exact_mod_cast h1
  have hn : traceNorm (ρ - τ) = ∑ i, |d i| := sp_traceNorm _ U hU d e
  have hp : ∑ i, max (d i) 0 = traceNorm (ρ - τ) / 2 := by
    have h1 : ∀ i, max (d i) 0 = (|d i| + d i) / 2 := fun i => by
      rcases le_total 0 (d i) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    simp only [h1]; rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, add_zero, hn]
  have hm : ∑ i, max (-d i) 0 = traceNorm (ρ - τ) / 2 := by
    have h1 : ∀ i, max (-d i) 0 = (|d i| - d i) / 2 := fun i => by
      rcases le_total 0 (d i) with h | h
      · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
    simp only [h1]; rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, sub_zero, hn]
  have hn0 : 0 ≤ traceNorm (ρ - τ) := by rw [hn]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨hn0, ?_⟩
  generalize ht : traceNorm (ρ - τ) / 2 = t at hp hm ⊢
  rcases (show 0 ≤ t by linarith).eq_or_lt with h0 | hpos
  · left
    have h1 : ∑ i, |d i| = 0 := by rw [← hn]; linarith
    have hd : ∀ i, d i = 0 := fun i => abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h1 i (Finset.mem_univ i))
    have h2 : ρ - τ = 0 := by rw [e]; simp [hd]
    exact sub_eq_zero.1 h2
  · right
    refine ⟨(t : ℂ)⁻¹ • (U * diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) * Uᴴ), (t : ℂ)⁻¹ • (U * diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ)) * Uᴴ), hpos,
      sp_diag_state U hU _ (fun i => le_max_right _ _) t hpos hp, sp_diag_state U hU _ (fun i => le_max_right _ _) t hpos hm, ?_⟩
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [smul_smul, smul_smul, mul_inv_cancel₀ ht0, one_smul, one_smul]
    have h1 : U * diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) * Uᴴ - U * diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ)) * Uᴴ = ρ - τ := by
      rw [e, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      refine em_diag_congr U _ _ fun i => ?_
      rw [← Complex.ofReal_sub]
      refine congrArg _ ?_
      rcases le_total 0 (d i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    calc ρ + U * diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ)) * Uᴴ = τ + (ρ - τ) + U * diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ)) * Uᴴ := by abel
      _ = _ := by rw [← h1]; abel

end Parts

/-- **Winter's bound** for one qubit against the rest, near a state with `S(i | Q∖i) = -ln 2` -/
lemma sp_continuity (i : Fin N) (ρ τ : Op N) (hρ : IsState ρ) (hτ : IsState τ) (h : condEntropy i τ = -Real.log 2) :
    condEntropy i ρ ≤ -Real.log 2 + thG (traceNorm (ρ - τ) / 2) := by
  obtain ⟨hn, hcase⟩ := sp_parts ρ τ hρ hτ
  have h0 : 0 ≤ thG (traceNorm (ρ - τ) / 2) := by
    have h1 := th_strictMono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ traceNorm (ρ - τ) / 2)) (by linarith)
    rwa [show thG 0 = 0 from (th_eq le_rfl).symm.trans (by simp)] at h1
  rcases hcase with heq | ⟨Δ, Δ', ht, hΔ, hΔ', hmix⟩
  · rw [heq] at h0 ⊢; linarith
  generalize traceNorm (ρ - τ) / 2 = t at ht hmix ⊢
  have h1t : 0 < 1 + t := by linarith
  let w : Fin 2 → ℝ := ![1 / (1 + t), t / (1 + t)]
  have hw0 : w 0 = 1 / (1 + t) := rfl
  have hw1 : w 1 = t / (1 + t) := rfl
  have hw : ∀ k, 0 ≤ w k := fun k => by
    fin_cases k
    · exact div_nonneg zero_le_one h1t.le
    · exact div_nonneg ht.le h1t.le
  have hs : ∑ k, w k = 1 := by rw [Fin.sum_univ_two, hw0, hw1]; field_simp
  have e1 : ∀ X Y : Op N, ∑ k, (w k : ℂ) • (![X, Y] : Fin 2 → Op N) k = ((1 / (1 + t) : ℝ) : ℂ) • (X + (t : ℂ) • Y) := fun X Y => by
    rw [Fin.sum_univ_two, hw0, hw1, smul_add, smul_smul, ← Complex.ofReal_mul, show 1 / (1 + t) * t = t / (1 + t) by ring]; rfl
  have hω : ∑ k, (w k : ℂ) • (![ρ, Δ'] : Fin 2 → Op N) k = ∑ k, (w k : ℂ) • (![τ, Δ] : Fin 2 → Op N) k := by rw [e1, e1, hmix]
  have hst1 : ∀ k, IsState ((![ρ, Δ'] : Fin 2 → Op N) k) := fun k => by fin_cases k; exacts [hρ, hΔ']
  have hst2 : ∀ k, IsState ((![τ, Δ] : Fin 2 → Op N) k) := fun k => by fin_cases k; exacts [hτ, hΔ]
  have hH : (∑ k, (w k : ℂ) • (![ρ, Δ'] : Fin 2 → Op N) k).IsHermitian :=
    (posSemidef_sum _ fun k _ => (hst1 k).pos.smul (by exact_mod_cast hw k : (0 : ℂ) ≤ (w k : ℂ))).isHermitian
  have a1 := sp_concave i Finset.univ w (fun k _ => hw k) hs ![ρ, Δ'] (fun k _ => hst1 k) hH
  rw [hω] at a1
  have a2 := em_mix w hw hs ![τ, Δ] hst2
  have a3 := em_concave Finset.univ w (fun k _ => hw k) hs (fun k => dropSite i ((![τ, Δ] : Fin 2 → Op N) k)) (fun k _ => (hst2 k).dropSite i)
  have e3 : ∑ k, (w k : ℂ) • dropSite i ((![τ, Δ] : Fin 2 → Op N) k) = dropSite i (∑ k, (w k : ℂ) • (![τ, Δ] : Fin 2 → Op N) k) := by
    ext x y
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, dropSite, Matrix.of_apply, smul_eq_mul]; ring
  rw [e3] at a3
  generalize (∑ k, (w k : ℂ) • (![τ, Δ] : Fin 2 → Op N) k) = Ω at a1 a2 a3
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at a1 a2 a3
  have b1 := neg_log_two_le_condEntropy Δ' hΔ' i
  have b2 := sp_condEntropy_le Δ hΔ i
  have hb : Real.negMulLog (w 0) + Real.negMulLog (w 1) = Real.binEntropy (t / (1 + t)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hw0, hw1, show 1 - t / (1 + t) = 1 / (1 + t) by field_simp; ring, add_comm]
  have key : w 0 * condEntropy i ρ + w 1 * condEntropy i Δ' ≤ Real.binEntropy (t / (1 + t)) + w 0 * condEntropy i τ + w 1 * condEntropy i Δ := by
    rw [← hb]
    have c1 : condEntropy i Ω = entropy Ω - entropy (dropSite i Ω) := rfl
    have c2 : condEntropy i τ = entropy τ - entropy (dropSite i τ) := rfl
    have c3 : condEntropy i Δ = entropy Δ - entropy (dropSite i Δ) := rfl
    rw [c1] at a1; rw [c2, c3]; linarith
  have e4 : (1 + t) * w 0 = 1 := by rw [hw0]; field_simp
  have e5 : (1 + t) * w 1 = t := by rw [hw1]; field_simp
  have key2 : condEntropy i ρ + t * condEntropy i Δ' ≤ (1 + t) * Real.binEntropy (t / (1 + t)) + condEntropy i τ + t * condEntropy i Δ := by
    have k1 := mul_le_mul_of_nonneg_left key h1t.le
    have k2 : (1 + t) * (w 0 * condEntropy i ρ + w 1 * condEntropy i Δ') = condEntropy i ρ + t * condEntropy i Δ' := by
      linear_combination condEntropy i ρ * e4 + condEntropy i Δ' * e5
    have k3 : (1 + t) * (Real.binEntropy (t / (1 + t)) + w 0 * condEntropy i τ + w 1 * condEntropy i Δ) =
        (1 + t) * Real.binEntropy (t / (1 + t)) + condEntropy i τ + t * condEntropy i Δ := by
      linear_combination condEntropy i τ * e4 + condEntropy i Δ * e5
    rwa [k2, k3] at k1
  rw [← th_eq ht.le]
  have m1 := mul_le_mul_of_nonneg_left b1 ht.le
  have m2 := mul_le_mul_of_nonneg_left b2 ht.le
  rw [h] at key2; linarith

/-- **Theorem 3.2 (1), the separable ceiling.** A fully separable state has `S(i | Q∖i) ≥ 0` at every qubit. So for a rate `γ ≥ 0` its forward
part is at most `N γ ln 2`. -/
theorem separable_ceiling (ρ : Op N) (hρ : IsSeparable ρ) :
    (∀ i, 0 ≤ condEntropy i ρ) ∧ ∀ γ : ℝ, 0 ≤ γ → entanglementPart γ ρ ≤ N * γ * Real.log 2 := by
  have h0 : ∀ i, 0 ≤ condEntropy i ρ := fun i => by
    obtain ⟨ι, _, w, z, hw, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hρ
    choose σ hσ hzσ using hz
    have hst : ∀ k ∈ Finset.univ, IsState (z k) := fun k _ => by rw [hzσ k]; exact sp_productOp_isState _ (hσ k)
    have e : ∑ k, w k • z k = ∑ k, (w k : ℂ) • z k := Finset.sum_congr rfl fun k _ => by ext x y; simp
    have hh : (∑ k, (w k : ℂ) • z k).IsHermitian := by
      refine isSelfAdjoint_sum _ fun k _ => ?_
      rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
      rw [Matrix.conjTranspose_smul, (hst k (Finset.mem_univ k)).pos.isHermitian.eq]; simp
    rw [e]
    refine le_trans (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) ?_) (sp_concave i Finset.univ w (fun k _ => hw k) hw1 z hst hh)
    rw [hzσ k, sp_condEntropy_product i _ (hσ k)]
    exact entropy_nonneg _ (hσ k i)
  refine ⟨h0, fun γ hγ => ?_⟩
  unfold entanglementPart
  have h1 : ∑ i, (Real.log 2 - condEntropy i ρ) ≤ ∑ _i : Fin N, Real.log 2 := Finset.sum_le_sum fun i _ => by linarith [h0 i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc γ * ∑ i, (Real.log 2 - condEntropy i ρ) ≤ γ * (N * Real.log 2) := mul_le_mul_of_nonneg_left h1 hγ
    _ = N * γ * Real.log 2 := by ring

/-- **Theorem 3.2 (1), codes of distance at least two.** Every logical state, pure or mixed, has `S(i | Q∖i) = -S(ρ_i)`. -/
theorem code_condEntropy (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρ : Op N) (hρ : IsLogical P ρ) :
    (∀ i, condEntropy i ρ = -entropy (marginal i ρ)) ∧
    ∀ γ : ℝ, entanglementPart γ ρ = γ * ∑ i, (Real.log 2 + entropy (marginal i ρ)) := by
  have h := fun i => condEntropy_of_isLogical P hP hd ρ hρ i
  refine ⟨h, fun γ => ?_⟩
  unfold entanglementPart
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [h i, sub_neg_eq_add])

/-- **Theorem 3.2 (1), decoupling.** Let the code have distance at least two. For every extension of a logical state by a finite reference
system, each single qubit and the reference are independent: `ρ_{Ri} = ρ_R ⊗ ρ_i`. -/
theorem reference_decoupling {r : Type*} [Fintype r] [DecidableEq r] (P : Op N) (hP : IsCode P) (hd : DistTwo P)
    (Ω : Matrix ((Fin N → Fin 2) × r) ((Fin N → Fin 2) × r) ℂ) (hΩ : IsState Ω) (hQ : IsLogical P (traceSnd Ω)) (i : Fin N) :
    (Matrix.of fun x y : Fin 2 × r => ∑ z, Ω (extend i x.1 z, x.2) (extend i y.1 z, y.2)) = marginal i (traceSnd Ω) ⊗ₖ traceFst Ω := by
  have hΩP : (P ⊗ₖ (1 : Matrix r r ℂ)) * Ω = Ω := by
    have h0 : ((1 - P) ⊗ₖ (1 : Matrix r r ℂ)) * Ω = 0 := by
      refine em_mul_eq_zero _ _ hΩ.pos ?_
      have h1 : ((1 - P) ⊗ₖ (1 : Matrix r r ℂ))ᴴ * ((1 - P) ⊗ₖ (1 : Matrix r r ℂ)) = (1 - P) ⊗ₖ (1 : Matrix r r ℂ) := by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_sub, conjTranspose_one, hP.hermitian.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.idem]
        simp
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.trace_mul_comm, em_trace_kron_one, Matrix.sub_mul, Matrix.one_mul,
        kl_proj_mul P hP _ hQ, sub_self, Matrix.trace_zero]
    have h : ((1 - P) ⊗ₖ (1 : Matrix r r ℂ) + P ⊗ₖ (1 : Matrix r r ℂ)) * Ω = Ω := by
      rw [← Matrix.add_kronecker, sub_add_cancel, one_kronecker_one, Matrix.one_mul]
    rwa [Matrix.add_mul, h0, zero_add] at h
  have hPΩ : Ω * (P ⊗ₖ (1 : Matrix r r ℂ)) = Ω := by
    have h := congrArg conjTranspose hΩP
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hP.hermitian.eq, hΩ.pos.isHermitian.eq] at h
  have hX : ∀ u v : r, P * (Matrix.of fun x y => Ω (x, u) (y, v)) * P = Matrix.of fun x y => Ω (x, u) (y, v) := fun u v => by
    have a1 : P * (Matrix.of fun x y => Ω (x, u) (y, v)) = Matrix.of fun x y => Ω (x, u) (y, v) := by
      ext x y
      have h := congrFun (congrFun hΩP (x, u)) (y, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      simpa [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using h
    have a2 : (Matrix.of fun x y => Ω (x, u) (y, v)) * P = Matrix.of fun x y => Ω (x, u) (y, v) := by
      ext x y
      have h := congrFun (congrFun hPΩ (x, u)) (y, v)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      simpa [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using h
    rw [a1, a2]
  ext ⟨b, u⟩ ⟨c, v⟩
  obtain ⟨k, hk⟩ := sp_marginal_of_code P hP hd i b c
  have h1 := hk _ (hX u v)
  have h2 := hk (traceSnd Ω) hQ.2
  rw [hQ.1.trace_one, mul_one] at h2
  change marginal i (Matrix.of fun x y => Ω (x, u) (y, v)) b c = marginal i (traceSnd Ω) b c * traceFst Ω u v
  rw [h1, h2]; rfl

/-- **Theorem 3.2 (1), the universal upper bound** `2 N γ ln 2` for all states, for a rate `γ > 0`. For a code of distance at least two a logical
state attains it exactly when all its one-qubit marginals are maximally mixed. Without such a code state the bound need not be attained: for
`N = 1` the forward part of every state is at most `γ ln 2` (`separable_ceiling`). -/
theorem universal_maximum (γ : ℝ) (hγ : 0 < γ) :
    (∀ ρ : Op N, IsState ρ → entanglementPart γ ρ ≤ 2 * N * γ * Real.log 2) ∧
    ∀ (P : Op N) (_ : IsCode P) (_ : DistTwo P) (ρ : Op N) (_ : IsLogical P ρ),
      entanglementPart γ ρ = 2 * N * γ * Real.log 2 ↔ ∀ i, marginal i ρ = (2⁻¹ : ℂ) • 1 := by
  have e (x : ℝ) : 2 * N * γ * x = γ * ∑ _i : Fin N, 2 * x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨fun ρ hρ => ?_, fun P hP hd ρ hρ => ?_⟩
  · rw [e]; unfold entanglementPart
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by linarith [neg_log_two_le_condEntropy ρ hρ i]) hγ.le
  · have h1 := fun i => condEntropy_of_isLogical P hP hd ρ hρ i
    have h2 : ∀ i ∈ Finset.univ, Real.log 2 - condEntropy i ρ ≤ 2 * Real.log 2 := fun i _ => by
      rw [h1 i]; linarith [sp_marginal_le i hρ.1]
    rw [e]; unfold entanglementPart
    rw [mul_right_inj' hγ.ne', Finset.sum_eq_sum_iff_of_le h2]
    refine ⟨fun h i => (entropy_qubit_eq_iff _ (hρ.1.marginal i)).1 ?_, fun h i _ => ?_⟩
    · have := h i (Finset.mem_univ i); rw [h1 i] at this; linarith
    · rw [h1 i, (entropy_qubit_eq_iff _ (hρ.1.marginal i)).2 (h i)]; ring

/-- **Theorem 3.2 (1), stabilizer codes.** For distance at least two the one-qubit marginals of a logical state are maximally mixed exactly
when the stabilizer group contains no Pauli operator of weight one. -/
theorem stabilizer_marginals (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (ρ : Op N) (hρ : IsLogical (S.sector 0) ρ) :
    IsCode (S.sector 0) ∧ ((∀ i, marginal i ρ = (2⁻¹ : ℂ) • 1) ↔ S.NoWeightOne) := by
  exact stabilizer_marginals_aux S hS hd ρ hρ

/-- **Theorem 3.2 (1), states near the code.** `ρ` has trace distance at most `ε` from a logical state `ρC` of a code
of distance at least two, and `ρC` has maximally mixed one-qubit marginals. The rate is not negative. -/
theorem continuity_floor (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρC : Op N) (hC : IsLogical P ρC)
    (hm : ∀ i, marginal i ρC = (2⁻¹ : ℂ) • 1) (ρ : Op N) (hρ : IsState ρ) (ε : ℝ) (hε : traceNorm (ρ - ρC) / 2 ≤ ε) (γ : ℝ) (hγ : 0 ≤ γ) :
    2 * N * γ * Real.log 2 - N * γ * (2 * ε * Real.log 2 + (1 + ε) * Real.binEntropy (ε / (1 + ε))) ≤ entanglementPart γ ρ := by
  have h1 : ∀ i, condEntropy i ρC = -Real.log 2 := fun i => by
    rw [condEntropy_of_isLogical P hP hd ρC hC i, (entropy_qubit_eq_iff _ (hC.1.marginal i)).2 (hm i)]
  have hn := (sp_parts ρ ρC hρ hC.1).1
  have hε0 : 0 ≤ ε := by linarith
  have h2 : ∀ i, 2 * Real.log 2 - thG ε ≤ Real.log 2 - condEntropy i ρ := fun i => by
    have a := sp_continuity i ρ ρC hρ hC.1 (h1 i)
    have b := th_strictMono.monotoneOn (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ traceNorm (ρ - ρC) / 2)) (Set.mem_Ici.2 hε0) hε
    linarith
  rw [th_eq hε0]; unfold entanglementPart
  calc _ = γ * ∑ _i : Fin N, (2 * Real.log 2 - thG ε) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) hγ

/-- **Theorem 3.2 (1), reset noise at finite temperature.** The forward divergence of a logical state of a code of distance at least two
with maximally mixed one-qubit marginals, and the reverse one. That one is infinite, because the support of the state after the reset does not
lie in the support of the logical state. -/
theorem thermal_reset_floor (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρC : Op N) (hC : IsLogical P ρC)
    (hm : ∀ i, marginal i ρC = (2⁻¹ : ℂ) • 1) (β ω : ℝ) (i : Fin N) :
    relEntropy ρC (reset i (gibbs β ((ω / 2 : ℂ) • pauli 3)) ρC) = ((Real.log 2 + Real.log (2 * Real.cosh (β * ω / 2)) : ℝ) : EReal) ∧
    2 * Real.log 2 ≤ Real.log 2 + Real.log (2 * Real.cosh (β * ω / 2)) ∧
    relEntropy (reset i (gibbs β ((ω / 2 : ℂ) • pauli 3)) ρC) ρC = ⊤ := by
  have hc : condEntropy i ρC = -Real.log 2 := by
    rw [condEntropy_of_isLogical P hP hd ρC hC i, (entropy_qubit_eq_iff _ (hC.1.marginal i)).2 (hm i)]
  have hσ := sp_gibbs_full β ω
  have hσ' : IsState (gibbs β ((ω / 2 : ℂ) • pauli 3)) := ⟨hσ.pos.posSemidef, hσ.trace_one⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [sp_relEntropy_reset i ρC hC.1 _ hσ, hm i, sp_gibbs_log]
    refine congrArg _ ?_
    unfold condEntropy at hc; linarith
  · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Real.one_le_cosh (β * ω / 2)] : (2 : ℝ) ≤ 2 * Real.cosh (β * ω / 2))
    linarith
  · unfold relEntropy
    refine ite_eq_right fun hker => ?_
    generalize gibbs β ((ω / 2 : ℂ) • pauli 3) = σ at hσ hσ' hker
    have hτ := sp_reset_isState i hC.1 hσ'
    have h1 : ρC * (1 - P) = 0 := by
      have h := congrArg conjTranspose (kl_proj_mul P hP ρC hC)
      rw [conjTranspose_mul, hP.hermitian.eq, hC.1.pos.isHermitian.eq] at h
      rw [Matrix.mul_sub, Matrix.mul_one, h, sub_self]
    have h2 : reset i σ ρC * (1 - P) = 0 := by
      ext x y
      exact congrFun (hker (fun z => (1 - P) z y) (funext fun x => congrFun (congrFun h1 x) y)) x
    have h3 : reset i σ ρC * P = reset i σ ρC := by
      rw [Matrix.mul_sub, Matrix.mul_one] at h2; exact (sub_eq_zero.1 h2).symm
    have h4 : P * reset i σ ρC = reset i σ ρC := by
      have h := congrArg conjTranspose h3
      rwa [conjTranspose_mul, hP.hermitian.eq, hτ.pos.isHermitian.eq] at h
    have hlog : IsLogical P (reset i σ ρC) := ⟨hτ, by rw [h4, h3]⟩
    have h5 : marginal i (reset i σ ρC) = marginal i ρC := by
      ext b c
      obtain ⟨k, hk⟩ := sp_marginal_of_code P hP hd i b c
      rw [hk _ hlog.2, hk _ hC.2, hτ.trace_one, hC.1.trace_one]
    have h6 := condEntropy_of_isLogical P hP hd _ hlog i
    rw [h5, sp_condEntropy_reset i ρC hC.1 σ hσ', (entropy_qubit_eq_iff _ (hC.1.marginal i)).2 (hm i)] at h6
    have h7 := entropy_nonneg σ hσ'
    have h8 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith

/-- **Theorem 3.2 (1), classical states.** States that are diagonal in the computational basis are fully separable. -/
theorem classical_separable (ρ : Op N) (hρ : IsState ρ) (hd : ρ.IsDiag) : IsSeparable ρ := by
  let w : (Fin N → Fin 2) → ℝ := fun x => (ρ x x).re
  have hw : ∀ x, 0 ≤ w x ∧ ρ x x = (w x : ℂ) := fun x => by
    have h := Complex.nonneg_iff.1 (hρ.pos.diag_nonneg (i := x))
    exact ⟨h.1, Complex.ext rfl (by simpa using h.2.symm)⟩
  let z : (Fin N → Fin 2) → Op N := fun x => productOp fun i => diagonal fun b => if b = x i then 1 else 0
  have hz : ∀ x, z x = diagonal fun y => if y = x then 1 else 0 := fun x => by
    refine (qs_productOp_diagonal fun i b => if b = x i then 1 else 0).trans (congrArg diagonal (funext fun y => ?_))
    by_cases h : y = x
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hsum : ∑ x, w x = 1 := by
    have h : ((∑ x, w x : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← hρ.trace_one]
      exact Finset.sum_congr rfl fun x _ => (hw x).2.symm
    exact_mod_cast h
  have hρe : ρ = ∑ x, w x • z x := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [hz, Matrix.smul_apply]
    by_cases h : a = b
    · subst h
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simpa using (hw a).2
    · rw [hd h]; simp [h]
  have hmem : IsSeparable (∑ x, w x • z x) := by
    refine (convex_convexHull ℝ _).sum_mem (fun x _ => (hw x).1) hsum fun x _ => subset_convexHull ℝ _ ⟨_, fun i => ⟨?_, ?_⟩, rfl⟩
    · refine Matrix.PosSemidef.diagonal fun b => ?_
      by_cases h : b = x i <;> simp [h]
    · simp
  rw [hρe]; exact hmem

/-- **Theorem 3.2 (1), the forward divergence** of every state, also without full rank, as for the logical states of a code that is not
the whole space. -/
theorem forward_divergence (ρ : Op N) (hρ : IsState ρ) (i : Fin N) :
    relEntropy ρ (reset i ((2⁻¹ : ℂ) • 1) ρ) = ((Real.log 2 - condEntropy i ρ : ℝ) : EReal) := by
  rw [sp_relEntropy_reset i ρ hρ _ qi_isFullState_half, kl_matLog_half, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, qs_trace_marginal,
    hρ.trace_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  refine congrArg _ ?_
  unfold condEntropy; ring

/-- **Theorem 3.2 (1), a floor.** For states of full rank and `γ ≥ 0` the forward part is a lower bound for the entropy production of
depolarizing noise. -/
theorem entanglementPart_le_entProd (γ : ℝ) (hγ : 0 ≤ γ) (ρ : Op N) (hρ : IsFullState ρ) :
    entanglementPart γ ρ ≤ entProd (pauliNoise fun _ _ => γ / 4) (maxMixed N) ρ := by
  have h := (depolarizing_split (fun _ : Fin N => γ) ρ hρ)
  rw [h.2.2]
  unfold entanglementPart
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hγ
  have hf : IsFullState ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine ⟨Matrix.PosDef.one.smul (by norm_num), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one]; norm_num
  have h1 := relEnt_nonneg (reset i ((2⁻¹ : ℂ) • 1) ρ) ρ (hρ.reset i hf).pos.posSemidef hρ.pos (by rw [(hρ.reset i hf).trace_one, hρ.trace_one])
  linarith

/-- **Theorem 3.2 (1), the main case.** Every logical state of a stabilizer code of distance at least two without a stabilizer of weight one has
`S(i | Q∖i) = -ln 2` at every qubit, and the forward part is `2 N γ ln 2`. For `γ > 0` this attains the upper bound of
`universal_maximum` and is twice the separable ceiling. -/
theorem stabilizer_forward_maximum (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw : S.NoWeightOne) (ρ : Op N)
    (hρ : IsLogical (S.sector 0) ρ) :
    (∀ i, condEntropy i ρ = -Real.log 2) ∧ ∀ γ : ℝ, entanglementPart γ ρ = 2 * N * γ * Real.log 2 := by
  have hc := (stabilizer_marginals_aux S hS hd ρ hρ)
  have hm := hc.2.2 hw
  have h : ∀ i, condEntropy i ρ = -Real.log 2 := fun i => by
    rw [condEntropy_of_isLogical _ hc.1 hd ρ hρ i, (entropy_qubit_eq_iff _ (hρ.1.marginal i)).2 (hm i)]
  refine ⟨h, fun γ => ?_⟩
  unfold entanglementPart
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MemoryThermodynamics
