-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic
public import MemoryThermodynamics.Entropy.Convex.Core

/-!
# Data processing

From the variational form in `Entropy/Convex/Core.lean`, without a cited fact.
-/

public section

open Matrix Filter Topology
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

omit [DecidableEq a] in
/-- a channel in Kraus form keeps the trace -/
lemma ec_trace_channel {κ : Type*} [Fintype κ] (K : κ → Matrix a n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (ρ : Matrix n n ℂ) :
    (∑ k, K k * ρ * (K k)ᴴ).trace = ρ.trace := by
  have h : ∀ k, (K k * ρ * (K k)ᴴ).trace = ((K k)ᴴ * K k * ρ).trace := fun k => by rw [trace_mul_comm, Matrix.mul_assoc]
  rw [trace_sum, Finset.sum_congr rfl fun k _ => h k, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- **Data processing** for a channel in Kraus form, between states of full rank. The two systems may differ. -/
theorem relEnt_channel_le {κ : Type*} [Fintype κ] (K : κ → Matrix a n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (ρ τ : Matrix n n ℂ) (hρ : ρ.PosDef)
    (hτ : τ.PosDef) (hρ' : (∑ k, K k * ρ * (K k)ᴴ).PosDef) (hτ' : (∑ k, K k * τ * (K k)ᴴ).PosDef) :
    relEnt (∑ k, K k * ρ * (K k)ᴴ) (∑ k, K k * τ * (K k)ᴴ) ≤ relEnt ρ τ := by
  have h : relEnt (∑ k, K k * ρ * (K k)ᴴ) (∑ k, K k * τ * (K k)ᴴ) ≤ ∑ _i ∈ (Finset.univ : Finset Unit), (1 : ℝ) * relEnt ρ τ := by
    refine ec_core Finset.univ (fun _ => 1) (fun _ _ => zero_le_one) (fun _ => ρ) (fun _ => τ) (fun _ _ => hρ) (fun _ _ => hτ) _ _ hρ' hτ' ?_
      fun t ht Y => ⟨fun _ => ∑ k, (K k)ᴴ * Y * K k, ?_⟩
    · simp [ec_trace_channel K hK ρ]
    · simpa using ec_form_channel K hK ρ τ hρ.posSemidef hτ.posSemidef t ht Y
  simpa using h

omit [Fintype n] [DecidableEq n] [DecidableEq a] in
/-- the first marginal as a sum of blocks -/
lemma ec_traceSnd_eq (ρ : Matrix (n × a) (n × a) ℂ) : traceSnd ρ = ∑ x, ρ.submatrix (fun i => (i, x)) (fun i => (i, x)) := by
  ext i j
  simp [traceSnd, Matrix.sum_apply]

omit [DecidableEq n] [Fintype a] [DecidableEq a] in
/-- the second marginal as a sum of blocks -/
lemma ec_traceFst_eq (ρ : Matrix (n × a) (n × a) ℂ) : traceFst ρ = ∑ i, ρ.submatrix (fun x => (i, x)) (fun x => (i, x)) := by
  ext x y
  simp [traceFst, Matrix.sum_apply]

omit [Fintype n] [DecidableEq n] [DecidableEq a] in
/-- the first marginal has full rank -/
lemma ec_traceSnd_posDef [Nonempty a] (ρ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.PosDef) : (traceSnd ρ).PosDef := by
  rw [ec_traceSnd_eq]
  exact posDef_sum Finset.univ_nonempty fun x _ => hρ.submatrix fun i j h => (Prod.ext_iff.1 h).1

omit [DecidableEq n] [Fintype a] [DecidableEq a] in
/-- the second marginal has full rank -/
lemma ec_traceFst_posDef [Nonempty n] (ρ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.PosDef) : (traceFst ρ).PosDef := by
  rw [ec_traceFst_eq]
  exact posDef_sum Finset.univ_nonempty fun x _ => hρ.submatrix fun i j h => (Prod.ext_iff.1 h).2

/-- data processing for the partial trace -/
theorem relEnt_traceSnd_le (ρ τ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.PosDef) (hτ : τ.PosDef) : relEnt (traceSnd ρ) (traceSnd τ) ≤ relEnt ρ τ := by
  rcases isEmpty_or_nonempty a with ha | ha
  · have h : ∀ σ : Matrix (n × a) (n × a) ℂ, traceSnd σ = 0 := fun σ => by
      ext i j
      simp [traceSnd]
    rw [h, h, relEnt, relEnt]
    simp [trace]
  -- the Kraus operators `1 ⊗ ⟨x|`
  let K : a → Matrix n (n × a) ℂ := fun x => (1 : Matrix (n × a) (n × a) ℂ).submatrix (fun i => (i, x)) id
  have hKa : ∀ x i y, K x i y = (1 : Matrix (n × a) (n × a) ℂ) (i, x) y := fun _ _ _ => rfl
  have hK : ∑ x, (K x)ᴴ * K x = 1 := by
    ext y z
    have h : ∀ x i, star (K x i y) * K x i z = if (i, x) = y then (1 : Matrix (n × a) (n × a) ℂ) y z else 0 := by
      intro x i
      by_cases hy : (i, x) = y
      · subst hy
        simp [hKa]
      · simp [hKa, one_apply, hy]
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, h]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun i x => if (i, x) = y then (1 : Matrix (n × a) (n × a) ℂ) y z else 0)]
    simp
  have hS : ∀ σ : Matrix (n × a) (n × a) ℂ, ∑ x, K x * σ * (K x)ᴴ = traceSnd σ := by
    intro σ
    rw [ec_traceSnd_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    ext i j
    simp [K, mul_apply, one_apply]
  have h := relEnt_channel_le K hK ρ τ hρ hτ (by rw [hS]; exact ec_traceSnd_posDef ρ hρ) (by rw [hS]; exact ec_traceSnd_posDef τ hτ)
  rwa [hS, hS] at h

/-- the relative entropy of diagonal matrices -/
lemma ec_relEnt_diagonal (p q : n → ℝ) :
    relEnt (diagonal fun i => (p i : ℂ)) (diagonal fun i => (q i : ℂ)) = ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  rw [relEnt, matLog_diagonal, matLog_diagonal, diagonal_sub, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq n] in
/-- the weight of a projection that is not zero, in a state of full rank, is positive -/
lemma ec_weight_pos (Q ρ : Matrix n n ℂ) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (hQ0 : Q ≠ 0) (hρ : ρ.PosDef) :
    (Q * ρ * Qᴴ).trace = (Q * ρ).trace ∧ (Q * ρ).trace = (((Q * ρ).trace.re : ℝ) : ℂ) ∧ 0 < (Q * ρ).trace.re := by
  have h1 : (Q * ρ * Qᴴ).trace = (Q * ρ).trace := by rw [trace_mul_comm, hQ.eq, ← Matrix.mul_assoc, hQ2]
  have h2 : (Q * ρ * Qᴴ).PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same Q
  have h3 := Complex.nonneg_iff.1 h2.trace_nonneg
  rw [h1] at h3
  refine ⟨h1, Complex.ext (by simp) (by simpa using h3.2.symm), lt_of_le_of_ne h3.1 fun h4 => hQ0 ?_⟩
  have h5 : (Q * ρ * Qᴴ).trace = 0 := by
    rw [h1]
    exact Complex.ext h4.symm h3.2.symm
  have h6 : Q * ρ * Qᴴ = 0 := h2.trace_eq_zero_iff.1 h5
  -- each row of `Q` is zero, because `ρ` has full rank
  ext x y
  by_contra h7
  have h8 : (fun z => star (Q x z)) ≠ 0 := fun h => h7 (by simpa using congrFun h y)
  have h9 := hρ.dotProduct_mulVec_pos h8
  have h10 : star (fun z => star (Q x z)) ⬝ᵥ ρ *ᵥ (fun z => star (Q x z)) = (Q * ρ * Qᴴ) x x := by
    rw [Matrix.mul_assoc, mul_apply]
    simp [dotProduct, mulVec, mul_apply]
  rw [h10, h6] at h9
  simp at h9

/-- data processing for a measurement, for projections that are not zero -/
lemma ec_measure {ι : Type*} [Fintype ι] (Q : ι → Matrix n n ℂ) (hQ : ∀ i, (Q i).IsHermitian) (hQ2 : ∀ i, Q i * Q i = Q i)
    (hQ0 : ∀ i, Q i ≠ 0) (hsum : ∑ i, Q i = 1) (ρ τ : Matrix n n ℂ) (hρ : ρ.PosDef) (hτ : τ.PosDef) :
    ∑ i, (Q i * ρ).trace.re * Real.log ((Q i * ρ).trace.re / (Q i * τ).trace.re) ≤ relEnt ρ τ := by
  classical
  -- the Kraus operators `|i⟩⟨x| Q_i`
  let K : ι × n → Matrix ι n ℂ := fun k => Matrix.of fun j y => if j = k.1 then Q k.1 k.2 y else 0
  have hK : ∑ k, (K k)ᴴ * K k = 1 := by
    rw [← hsum]
    ext y z
    rw [Matrix.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← hQ2 i]
    rw [mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := congrFun (congrFun (hQ i) y) x
    rw [conjTranspose_apply] at h
    rw [← h]
    simp [K, mul_apply]
  have hS : ∀ σ : Matrix n n ℂ, σ.PosDef → ∑ k, K k * σ * (K k)ᴴ = diagonal fun i => (((Q i * σ).trace.re : ℝ) : ℂ) := by
    intro σ hσ
    have h1 : ∀ i x, K (i, x) * σ * (K (i, x))ᴴ = diagonal (Pi.single i ((Q i * σ * (Q i)ᴴ) x x)) := by
      intro i x
      ext j l
      by_cases hj : j = i
      · by_cases hl : l = i
        · subst hj; subst hl
          simp [K, mul_apply]
        · subst hj
          simp [K, mul_apply, hl, diagonal_apply_ne _ (Ne.symm hl)]
      · by_cases hl : j = l
        · subst hl
          simp [K, mul_apply, hj]
        · simp [K, mul_apply, hj, diagonal_apply_ne _ hl]
    rw [Fintype.sum_prod_type]
    simp only [h1]
    ext j l
    simp only [Matrix.sum_apply]
    by_cases hl : j = l
    · subst hl
      simp only [diagonal_apply_eq]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
      simp only [Pi.single_eq_same]
      obtain ⟨h2, h3, -⟩ := ec_weight_pos (Q j) σ (hQ j) (hQ2 j) (hQ0 j) hσ
      rw [← h3, ← h2]
      rfl
    · simp [diagonal_apply_ne _ hl]
  have hpos : ∀ σ : Matrix n n ℂ, σ.PosDef → ∀ i, 0 < (Q i * σ).trace.re := fun σ hσ i => (ec_weight_pos (Q i) σ (hQ i) (hQ2 i) (hQ0 i) hσ).2.2
  have hS' : ∀ σ : Matrix n n ℂ, σ.PosDef → (∑ k, K k * σ * (K k)ᴴ).PosDef := by
    intro σ hσ
    rw [hS σ hσ]
    exact PosDef.diagonal fun i => by exact_mod_cast hpos σ hσ i
  have h := relEnt_channel_le K hK ρ τ hρ hτ (hS' ρ hρ) (hS' τ hτ)
  rw [hS ρ hρ, hS τ hτ, ec_relEnt_diagonal] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [Real.log_div (hpos ρ hρ i).ne' (hpos τ hτ i).ne']

omit [DecidableEq n] in
/-- a sum of terms that vanish with `Q i` is a sum over the indices with `Q i ≠ 0` -/
lemma ec_sum_subtype {ι M : Type*} [Fintype ι] [AddCommMonoid M] (Q : ι → Matrix n n ℂ) [Fintype {i // Q i ≠ 0}] (g : ι → M)
    (hg : ∀ i, Q i = 0 → g i = 0) : ∑ i : {i // Q i ≠ 0}, g i = ∑ i, g i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => Q i ≠ 0) (by simp) g]
  exact Finset.sum_filter_of_ne fun i _ hi h0 => hi (hg i h0)

/-- data processing for the measurement of orthogonal projections that sum to one -/
theorem relEnt_measure_le {ι : Type*} [Fintype ι] (Q : ι → Matrix n n ℂ) (hQ : ∀ i, (Q i).IsHermitian) (hQ2 : ∀ i, Q i * Q i = Q i)
    (hsum : ∑ i, Q i = 1) (ρ τ : Matrix n n ℂ) (hρ : ρ.PosDef) (hτ : τ.PosDef) :
    ∑ i, (Q i * ρ).trace.re * Real.log ((Q i * ρ).trace.re / (Q i * τ).trace.re) ≤ relEnt ρ τ := by
  classical
  have h := ec_measure (fun i : {i // Q i ≠ 0} => Q i) (fun i => hQ i) (fun i => hQ2 i) (fun i => i.2)
    (by rw [← hsum]; exact ec_sum_subtype Q Q fun _ h => h) ρ τ hρ hτ
  exact (ec_sum_subtype Q (fun i => (Q i * ρ).trace.re * Real.log ((Q i * ρ).trace.re / (Q i * τ).trace.re)) fun i hi => by simp [hi]).symm.trans_le h

/-- `D(ρ_12 ‖ 1 ⊗ ρ_2) = S(ρ_2) - S(ρ_12)` for full rank -/
lemma ec_relEnt_cond [Nonempty n] (ρ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.PosDef) :
    relEnt ρ ((1 : Matrix n n ℂ) ⊗ₖ traceFst ρ) = entropy (traceFst ρ) - entropy ρ := by
  have h : (ρ * ((1 : Matrix n n ℂ) ⊗ₖ matLog (traceFst ρ))).trace = (traceFst ρ * matLog (traceFst ρ)).trace := by
    generalize matLog (traceFst ρ) = B
    simp only [trace, diag_apply, mul_apply, traceFst, of_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := a))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [relEnt_eq, matLog_kronecker _ _ PosDef.one (ec_traceFst_posDef ρ hρ), matLog_one, zero_kronecker, zero_add, h]
  simp only [entropy]
  ring

omit [Fintype n] [DecidableEq n] in
/-- a convex combination of matrices of full rank has full rank -/
lemma ec_posDef_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (ρ : ι → Matrix n n ℂ)
    (hρ : ∀ i ∈ s, (ρ i).PosDef) : (∑ i ∈ s, (w i : ℂ) • ρ i).PosDef := by
  classical
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ s, 0 < w k := by
    by_contra h
    push Not at h
    have h1 : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos h
    linarith
  rw [← Finset.add_sum_erase s _ hk]
  refine ((hρ k hk).smul (by exact_mod_cast hk0)).add_posSemidef (posSemidef_sum _ fun i hi => ?_)
  exact (hρ i (Finset.mem_of_mem_erase hi)).posSemidef.smul (by exact_mod_cast hw i (Finset.mem_of_mem_erase hi))

omit [DecidableEq n] [Fintype a] [DecidableEq a] in
/-- the partial trace of a sum with weights -/
lemma ec_traceFst_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ρ : ι → Matrix (n × a) (n × a) ℂ) :
    traceFst (∑ i ∈ s, (w i : ℂ) • ρ i) = ∑ i ∈ s, (w i : ℂ) • traceFst (ρ i) := by
  ext x y
  simp only [traceFst, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- the conditional entropy is concave on matrices of full rank -/
lemma ec_cond_full [Nonempty n] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (ρ : ι → Matrix (n × a) (n × a) ℂ) (hρ : ∀ i ∈ s, (ρ i).PosDef) :
    ∑ i ∈ s, w i * (entropy (ρ i) - entropy (traceFst (ρ i))) ≤
      entropy (∑ i ∈ s, (w i : ℂ) • ρ i) - entropy (traceFst (∑ i ∈ s, (w i : ℂ) • ρ i)) := by
  have hmix := ec_posDef_mix s w hw hw1 ρ hρ
  have hτ : ∑ i ∈ s, (w i : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ traceFst (ρ i)) = (1 : Matrix n n ℂ) ⊗ₖ traceFst (∑ i ∈ s, (w i : ℂ) • ρ i) := by
    rw [ec_traceFst_mix]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := ec_convex s w hw ρ (fun i => (1 : Matrix n n ℂ) ⊗ₖ traceFst (ρ i)) hρ (fun i hi => PosDef.one.kronecker (ec_traceFst_posDef _ (hρ i hi))) hmix
    (by rw [hτ]; exact PosDef.one.kronecker (ec_traceFst_posDef _ hmix))
  have h1 : ∑ i ∈ s, w i * relEnt (ρ i) ((1 : Matrix n n ℂ) ⊗ₖ traceFst (ρ i)) = ∑ i ∈ s, w i * (entropy (traceFst (ρ i)) - entropy (ρ i)) :=
    Finset.sum_congr rfl fun i hi => by rw [ec_relEnt_cond _ (hρ i hi)]
  rw [hτ, ec_relEnt_cond _ hmix, h1] at h
  have h2 : ∑ i ∈ s, w i * (entropy (ρ i) - entropy (traceFst (ρ i))) = -∑ i ∈ s, w i * (entropy (traceFst (ρ i)) - entropy (ρ i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  linarith

/-- the conditional entropy is continuous along `ρ + ε`, `ε → 0` -/
lemma ec_cond_lim (ρ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.IsHermitian) :
    Tendsto (fun ε : ℝ => entropy (ρ + (ε : ℂ) • 1) - entropy (traceFst (ρ + (ε : ℂ) • 1))) (𝓝[>] 0) (𝓝 (entropy ρ - entropy (traceFst ρ))) := by
  have h1 : ∀ ε : ℝ, (ρ + (ε : ℂ) • 1).IsHermitian := fun ε => hρ.add (by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one]
    simp)
  have h2 : ∀ x y, Tendsto (fun ε : ℝ => (ρ + (ε : ℂ) • 1) x y) (𝓝[>] 0) (𝓝 (ρ x y)) := by
    intro x y
    have h : Tendsto (fun ε : ℝ => ρ x y + (ε : ℂ) * (1 : Matrix (n × a) (n × a) ℂ) x y) (𝓝 0) (𝓝 (ρ x y + ((0 : ℝ) : ℂ) * (1 : Matrix (n × a) (n × a) ℂ) x y)) :=
      ((Complex.continuous_ofReal.tendsto 0).mul_const _).const_add _
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 : ∀ σ : Matrix (n × a) (n × a) ℂ, σ.IsHermitian → (traceFst σ).IsHermitian := by
    intro σ hσ
    ext x y
    simp only [conjTranspose_apply, traceFst, of_apply, star_sum]
    exact Finset.sum_congr rfl fun i _ => hσ.apply _ _
  exact (entropy_tendsto _ _ _ h1 h2).sub (entropy_tendsto _ _ _ (fun ε => h3 _ (h1 ε)) fun x y => tendsto_finsetSum _ fun i _ => h2 (i, x) (i, y))

/-- **the conditional entropy is concave** on all states, also without full rank -/
theorem condEntropy_concave {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (ρ : ι → Matrix (n × a) (n × a) ℂ)
    (hρ : ∀ i ∈ s, IsState (ρ i)) :
    ∑ i ∈ s, w i * (entropy (ρ i) - entropy (traceFst (ρ i))) ≤
      entropy (∑ i ∈ s, (w i : ℂ) • ρ i) - entropy (traceFst (∑ i ∈ s, (w i : ℂ) • ρ i)) := by
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hw1
  obtain ⟨k, hk⟩ := hs
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := (hρ k hk).trace_one
    simp [trace] at h1
  have hH : (∑ i ∈ s, (w i : ℂ) • ρ i).IsHermitian :=
    (posSemidef_sum _ fun i hi => (hρ i hi).pos.smul (by exact_mod_cast hw i hi : (0 : ℂ) ≤ (w i : ℂ))).isHermitian
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum s fun i hi => (ec_cond_lim (ρ i) (hρ i hi).pos.isHermitian).const_mul (w i)) (ec_cond_lim _ hH) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℂ) < (ε : ℂ) := by exact_mod_cast hε
  have h := ec_cond_full s w hw hw1 (fun i => ρ i + (ε : ℂ) • 1) fun i hi => (PosDef.one.smul hε').posSemidef_add (hρ i hi).pos
  have hmix : ∑ i ∈ s, (w i : ℂ) • (ρ i + (ε : ℂ) • (1 : Matrix (n × a) (n × a) ℂ)) = ∑ i ∈ s, (w i : ℂ) • ρ i + (ε : ℂ) • 1 := by
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
  rwa [hmix] at h

end MemoryThermodynamics
