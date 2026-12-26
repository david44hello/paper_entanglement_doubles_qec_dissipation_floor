-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Identities
public import MemoryThermodynamics.Entropy.Convex
public import MemoryThermodynamics.Code.Stabilizer
public import MemoryThermodynamics.Entropy.Mixing
public import MemoryThermodynamics.Main.IndependentChecks.Gibbs
public import MemoryThermodynamics.Main.QuantumCooling.Tools

/-!
# Theorem 3.2 (2): the sector bound and the binary-check bound
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ### A measurement whose outcomes are exchanged in pairs -/

lemma se_term_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ (x - y) * Real.log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos (by positivity) ((div_le_one hy').2 h))
  · exact mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div hy').2 h))

/-- one pair of outcomes bounds the divergence between the exchanged and the original distribution -/
lemma se_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (e : ι ≃ ι) (he : ∀ s, e (e s) = s) (a : ι) :
    (p a - p (e a)) * Real.log (p a / p (e a)) ≤ ∑ s, p (e s) * Real.log (p (e s) / p s) := by
  have hlog : ∀ x y : ℝ, Real.log (x / y) = -Real.log (y / x) := fun x y => by rw [← Real.log_inv, inv_div]
  let g : ι → ℝ := fun s => (p s - p (e s)) * Real.log (p s / p (e s))
  have hg : ∀ s, 0 ≤ g s := fun s => se_term_nonneg _ _ (hp s) (hp _)
  have h1 : ∑ s, p (e s) * Real.log (p (e s) / p s) = ∑ s, p s * Real.log (p s / p (e s)) := by
    rw [← Equiv.sum_comp e fun s => p s * Real.log (p s / p (e s))]
    exact Finset.sum_congr rfl fun s _ => by rw [he]
  have h2 : ∑ s, p (e s) * Real.log (p (e s) / p s) = -∑ s, p (e s) * Real.log (p s / p (e s)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [hlog]; ring
  have h3 : 2 * ∑ s, p (e s) * Real.log (p (e s) / p s) = ∑ s, g s := by
    rw [two_mul]; nth_rewrite 1 [h1]; rw [h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp only [g]; ring
  change g a ≤ _
  by_cases hea : e a = a
  · have h4 : g a = 0 := by simp only [g, hea]; ring
    have h5 := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => hg s
    linarith
  · have h4 : g (e a) = g a := by simp only [g, he]; rw [hlog]; ring
    have h5 : ∑ s ∈ {a, e a}, g s ≤ ∑ s, g s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => hg s
    rw [Finset.sum_pair (Ne.symm hea), h4] at h5
    linarith

lemma se_conj_posDef (i : Fin N) (α : Fin 3) (ρ : Op N) (hρ : ρ.PosDef) : (pauliAt i α * ρ * pauliAt i α).PosDef := by
  have hu : IsUnit (pauliAt i α) := IsUnit.of_mul_eq_one _ (pauliAt_mul_self i α)
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := ρ) hu).2 hρ
  rwa [Matrix.star_eq_conjTranspose, (pauliAt_isHermitian i α).eq] at h

/-- the general bound: a measurement whose projections `σ_i^α` exchanges in pairs -/
lemma se_measure {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ι → Op N) (hQ : ∀ s, (Q s).IsHermitian) (hQ2 : ∀ s, Q s * Q s = Q s)
    (hsum : ∑ s, Q s = 1) (i : Fin N) (α : Fin 3) (e : ι ≃ ι) (he : ∀ s, e (e s) = s) (hswap : ∀ s, pauliAt i α * Q s * pauliAt i α = Q (e s))
    (ρ : Op N) (hρ : ρ.PosDef) (a : ι) :
    ((Q a * ρ).trace.re - (Q (e a) * ρ).trace.re) * Real.log ((Q a * ρ).trace.re / (Q (e a) * ρ).trace.re) ≤
      relEnt (pauliAt i α * ρ * pauliAt i α) ρ := by
  have h1 := relEnt_measure_le Q hQ hQ2 hsum (pauliAt i α * ρ * pauliAt i α) ρ (se_conj_posDef i α ρ hρ) hρ
  have h2 : ∀ s, (Q s * (pauliAt i α * ρ * pauliAt i α)).trace = (Q (e s) * ρ).trace := fun s => by
    rw [← hswap s, ← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [h2] at h1
  refine le_trans (se_pair (fun s => (Q s * ρ).trace.re) (fun s => ?_) e he a) h1
  have h3 : (Q s * ρ).trace = (Q s * ρ * (Q s)ᴴ).trace := by
    rw [(hQ s).eq, Matrix.trace_mul_comm (Q s * ρ), ← Matrix.mul_assoc, hQ2]
  change 0 ≤ (Q s * ρ).trace.re
  rw [h3]; exact (Complex.nonneg_iff.1 (hρ.posSemidef.mul_mul_conjTranspose_same (Q s)).trace_nonneg).1

/-! ### Sectors -/

lemma se_add_add (s t : Fin m → ZMod 2) : s + t + t = s := by
  have h : ∀ x y : ZMod 2, x + y + y = x := by decide
  exact funext fun a => h _ _

/-- the shift of the syndrome by a triggered one -/
@[expose] def seShift (t : Fin m → ZMod 2) : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) := ⟨fun s => s + t, fun s => s + t, fun s => se_add_add s t, fun s => se_add_add s t⟩

lemma se_shift_apply (t s : Fin m → ZMod 2) : seShift t s = s + t := rfl

lemma se_sector_bound (S : Checks N m) (ρ : Op N) (hρ : ρ.PosDef) (i : Fin N) (α : Fin 3) :
    (S.pop ρ 0 - S.pop ρ (S.triggered i α)) * Real.log (S.pop ρ 0 / S.pop ρ (S.triggered i α)) ≤ relEnt (pauliAt i α * ρ * pauliAt i α) ρ := by
  have h := se_measure S.sector S.sector_isHermitian S.sector_mul_self S.sum_sector i α (seShift (S.triggered i α))
    (fun s => se_add_add s _) (fun s => S.pauliAt_sector i α s) ρ hρ 0
  rw [se_shift_apply, zero_add] at h
  exact h

/-! ### One check: the function `(1 - 2x) ln((1-x)/x)` -/

lemma se_checkCost_eq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : -(2 * Real.binEntropy x + (Real.log x + Real.log (1 - x))) = checkCost x := by
  have h2 : 0 < 1 - x := by linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  simp only [checkCost]
  rw [Real.log_div h2.ne' h0.ne']; ring

lemma se_convex : ConvexOn ℝ (Set.Ioo 0 1) checkCost := by
  have hc : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have h1 : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) Real.binEntropy := Real.strictConcave_binEntropy.concaveOn.subset Set.Ioo_subset_Icc_self hc
  have h2 : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) Real.log := strictConcaveOn_log_Ioi.concaveOn.subset (fun x hx => hx.1) hc
  have h3 : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) fun x => Real.log (1 - x) := by
    refine ⟨hc, fun x hx y hy a b ha hb hab => ?_⟩
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 1 - x ∈ Set.Ioi (0 : ℝ) from sub_pos.2 hx.2) (show 1 - y ∈ Set.Ioi (0 : ℝ) from sub_pos.2 hy.2) ha hb hab
    have e : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by simp only [smul_eq_mul]; linear_combination hab
    rwa [e] at h
  have h4 : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) fun x => 2 * Real.binEntropy x + (Real.log x + Real.log (1 - x)) :=
    (h1.smul (by norm_num : (0 : ℝ) ≤ 2)).add (h2.add h3)
  exact h4.neg.congr fun x hx => se_checkCost_eq hx.1 hx.2

/-- Jensen's inequality over all one-qubit Pauli operators -/
lemma se_jensen (d : Fin N → Fin 3 → ℝ) (hd : ∀ i α, d i α ∈ Set.Ioo (0 : ℝ) 1) (γ p : ℝ) (hγ : 0 ≤ γ) (hp : p = (∑ i, ∑ α, d i α) / (3 * N)) :
    3 / 4 * N * γ * checkCost p ≤ ∑ i, ∑ α, γ / 4 * checkCost (d i α) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := se_convex.map_sum_le (t := (Finset.univ : Finset (Fin N × Fin 3))) (w := fun _ => (3 * N : ℝ)⁻¹) (p := fun x => d x.1 x.2)
    (fun _ _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp)
    fun x _ => hd x.1 x.2
  simp only [smul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type] at h
  rw [show (3 * N : ℝ)⁻¹ * ∑ i, ∑ α, d i α = p by rw [hp]; ring] at h
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 3 / 4 * N * γ)
  refine h2.trans (le_of_eq ?_)
  simp only [← Finset.mul_sum]
  field_simp

/-- the two projections of one check -/
noncomputable def seQ (S : Checks N m) (a : Fin m) : Fin 2 → Op N := ![(2⁻¹ : ℂ) • (1 + S.check a), (2⁻¹ : ℂ) • (1 - S.check a)]

lemma se_Q (S : Checks N m) (a : Fin m) : (∀ b, (seQ S a b).IsHermitian) ∧ (∀ b, seQ S a b * seQ S a b = seQ S a b) ∧ ∑ b, seQ S a b = 1 := by
  have hS := S.check_mul_self a
  have hh := (S.check_isHermitian a).eq
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  · fin_cases b
    · change ((2⁻¹ : ℂ) • (1 + S.check a))ᴴ = _
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, hh, h2]; rfl
    · change ((2⁻¹ : ℂ) • (1 - S.check a))ᴴ = _
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hh, h2]; rfl
  · fin_cases b
    · change ((2⁻¹ : ℂ) • (1 + S.check a)) * ((2⁻¹ : ℂ) • (1 + S.check a)) = (2⁻¹ : ℂ) • (1 + S.check a)
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hS, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      module
    · change ((2⁻¹ : ℂ) • (1 - S.check a)) * ((2⁻¹ : ℂ) • (1 - S.check a)) = (2⁻¹ : ℂ) • (1 - S.check a)
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      module
  · rw [Fin.sum_univ_two]
    change (2⁻¹ : ℂ) • (1 + S.check a) + (2⁻¹ : ℂ) • (1 - S.check a) = 1
    module

lemma se_Q_swap (S : Checks N m) (a : Fin m) (i : Fin N) (α : Fin 3) (h : pauliAt i α * S.check a = -(S.check a * pauliAt i α)) (b : Fin 2) :
    pauliAt i α * seQ S a b * pauliAt i α = seQ S a (Equiv.swap 0 1 b) := by
  have hP := pauliAt_mul_self i α
  have h1 : pauliAt i α * S.check a * pauliAt i α = -S.check a := by rw [h, Matrix.neg_mul, Matrix.mul_assoc, hP, Matrix.mul_one]
  fin_cases b
  · change pauliAt i α * ((2⁻¹ : ℂ) • (1 + S.check a)) * pauliAt i α = (2⁻¹ : ℂ) • (1 - S.check a)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_one, hP, sub_eq_add_neg]
  · change pauliAt i α * ((2⁻¹ : ℂ) • (1 - S.check a)) * pauliAt i α = (2⁻¹ : ℂ) • (1 + S.check a)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_one, hP, sub_neg_eq_add]

/-- the weights of the two projections of one check are `1 - p_a` and `p_a` -/
lemma se_Q_weight (S : Checks N m) (a : Fin m) (ρ : Op N) (h : ρ.trace = 1) :
    (seQ S a 0 * ρ).trace.re = 1 - S.defect ρ a ∧ (seQ S a 1 * ρ).trace.re = S.defect ρ a := by
  have h1 : (seQ S a 1 * ρ).trace.re = S.defect ρ a := by rw [Matrix.trace_mul_comm]; rfl
  refine ⟨?_, h1⟩
  have h2 : (seQ S a 0 * ρ).trace + (seQ S a 1 * ρ).trace = 1 := by
    have h3 := (se_Q S a).2.2
    rw [Fin.sum_univ_two] at h3
    rw [← Matrix.trace_add, ← Matrix.add_mul, h3, Matrix.one_mul, h]
  have h4 := congrArg Complex.re h2
  rw [Complex.add_re, Complex.one_re, h1] at h4; linarith

/-- one check that anticommutes with `σ_i^α` bounds the divergence from the flipped state -/
lemma se_check_bound (S : Checks N m) (a : Fin m) (i : Fin N) (α : Fin 3) (h : pauliAt i α * S.check a = -(S.check a * pauliAt i α)) (ρ : Op N)
    (hρ : IsFullState ρ) : S.defect ρ a ∈ Set.Ioo (0 : ℝ) 1 ∧ checkCost (S.defect ρ a) ≤ relEnt (pauliAt i α * ρ * pauliAt i α) ρ := by
  obtain ⟨hH, h2, hs⟩ := se_Q S a
  obtain ⟨w0, w1⟩ := se_Q_weight S a ρ hρ.trace_one
  have hsw := se_Q_swap S a i α h
  have hne : ∀ b, seQ S a b ≠ 0 := fun b hb => by
    have h3 : seQ S a (Equiv.swap 0 1 b) = 0 := by rw [← hsw b, hb, Matrix.mul_zero, Matrix.zero_mul]
    have h4 : ∑ b, seQ S a b = 0 := by
      rw [Fin.sum_univ_two]
      fin_cases b
      · have h5 : seQ S a 1 = 0 := h3
        have h6 : seQ S a 0 = 0 := hb
        rw [h5, h6, add_zero]
      · have h5 : seQ S a 0 = 0 := h3
        have h6 : seQ S a 1 = 0 := hb
        rw [h5, h6, add_zero]
    have h5 := hρ.trace_one
    rw [← Matrix.one_mul ρ, ← hs, h4, Matrix.zero_mul, Matrix.trace_zero] at h5
    exact zero_ne_one h5
  have p0 := (ec_weight_pos _ ρ (hH 0) (h2 0) (hne 0) hρ.pos).2.2
  have p1 := (ec_weight_pos _ ρ (hH 1) (h2 1) (hne 1) hρ.pos).2.2
  rw [w0] at p0; rw [w1] at p1
  refine ⟨⟨p1, by linarith⟩, ?_⟩
  have h3 := se_measure (seQ S a) hH h2 hs i α (Equiv.swap 0 1) (by decide) hsw ρ hρ.pos 0
  rw [Equiv.swap_apply_left, w0, w1] at h3
  refine le_trans (le_of_eq ?_) h3
  unfold checkCost; ring

/-! ### States that are a multiple of the projector on every sector -/

lemma se_sum_mul (S : Checks N m) (x y : (Fin m → ZMod 2) → ℂ) :
    (∑ s, x s • S.sector s) * (∑ s, y s • S.sector s) = ∑ s, (x s * y s) • S.sector s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single s]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, S.sector_mul_self]
  · intro t _ ht
    rw [Matrix.smul_mul, Matrix.mul_smul, S.sector_mul_of_ne s t ht.symm, smul_zero, smul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

lemma se_sum_posDef (S : Checks N m) (q : (Fin m → ZMod 2) → ℝ) (hq : ∀ s, 0 < q s) : (∑ s, (q s : ℂ) • S.sector s).PosDef := by
  have h := qc_posDef_sum S.sector (fun s => (q s : ℂ) • (1 : Op N)) (fun s => Matrix.PosDef.one.smul (by exact_mod_cast hq s)) fun v hv => by
    rw [← Matrix.one_mulVec v, ← S.sum_sector, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun s _ => hv s
  refine (congrArg Matrix.PosDef (Finset.sum_congr rfl fun s _ => ?_)).mp h
  rw [(S.sector_isHermitian s).eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, S.sector_mul_self]

lemma se_matLog_sum (S : Checks N m) (q : (Fin m → ZMod 2) → ℝ) :
    matLog (∑ s, (q s : ℂ) • S.sector s) = ∑ s, ((Real.log (q s) : ℝ) : ℂ) • S.sector s :=
  ic_cfc_sum Real.log q S.sector S.sector_isHermitian S.sector_mul_self S.sector_mul_of_ne S.sum_sector

lemma se_conj_sum (S : Checks N m) (q : (Fin m → ZMod 2) → ℝ) (i : Fin N) (α : Fin 3) :
    pauliAt i α * (∑ s, (q s : ℂ) • S.sector s) * pauliAt i α = ∑ s, (q (s + S.triggered i α) : ℂ) • S.sector s := by
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp (seShift (S.triggered i α)) fun s => (q (s + S.triggered i α) : ℂ) • S.sector s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [se_shift_apply, se_add_add, Matrix.mul_smul, Matrix.smul_mul, S.pauliAt_sector]

lemma se_trace_shift (S : Checks N m) (i : Fin N) (α : Fin 3) (s : Fin m → ZMod 2) :
    (S.sector (s + S.triggered i α)).trace = (S.sector s).trace := by
  rw [← S.pauliAt_sector, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauliAt_mul_self, Matrix.one_mul]

lemma se_pop_sum (S : Checks N m) (q : (Fin m → ZMod 2) → ℝ) (s : Fin m → ZMod 2) :
    S.pop (∑ t, (q t : ℂ) • S.sector t) s = q s * (S.sector s).trace.re := by
  rw [Checks.pop, Matrix.mul_sum, Finset.sum_eq_single s]
  · rw [Matrix.mul_smul, S.sector_mul_self, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · intro t _ ht
    rw [Matrix.mul_smul, S.sector_mul_of_ne s t ht.symm, smul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- the divergence between the flipped state and the state, sector by sector -/
lemma se_relEnt_sum (S : Checks N m) (q : (Fin m → ZMod 2) → ℝ) (i : Fin N) (α : Fin 3) :
    relEnt (pauliAt i α * (∑ s, (q s : ℂ) • S.sector s) * pauliAt i α) (∑ s, (q s : ℂ) • S.sector s) =
      ∑ s, q (s + S.triggered i α) * (Real.log (q (s + S.triggered i α)) - Real.log (q s)) * (S.sector s).trace.re := by
  rw [se_conj_sum, relEnt, se_matLog_sum S fun s => q (s + S.triggered i α), se_matLog_sum, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  rw [se_sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

lemma se_equality (S : Checks N m) (q : (Fin m → ZMod 2) → ℝ) (hq : ∀ s, 0 < q s) (i : Fin N) (α : Fin 3)
    (heq : ∀ s, s ≠ 0 → s + S.triggered i α ≠ 0 → q (s + S.triggered i α) = q s) :
    relEnt (pauliAt i α * (∑ s, (q s : ℂ) • S.sector s) * pauliAt i α) (∑ s, (q s : ℂ) • S.sector s) =
      (S.pop (∑ s, (q s : ℂ) • S.sector s) 0 - S.pop (∑ s, (q s : ℂ) • S.sector s) (S.triggered i α)) *
        Real.log (S.pop (∑ s, (q s : ℂ) • S.sector s) 0 / S.pop (∑ s, (q s : ℂ) • S.sector s) (S.triggered i α)) := by
  have htr := se_trace_shift S i α 0
  rw [zero_add] at htr
  rw [se_relEnt_sum, se_pop_sum, se_pop_sum, htr]
  generalize S.triggered i α = t at heq htr ⊢
  set D := (S.sector 0).trace.re with hD
  by_cases ht : t = 0
  · subst ht; simp
  · rw [← Finset.sum_subset (Finset.subset_univ {0, t}) fun s _ hs => ?_]
    · have htt : t + t = 0 := by have := se_add_add 0 t; rwa [zero_add] at this
      rw [Finset.sum_pair (Ne.symm ht), zero_add, htt, htr, ← hD]
      by_cases hD0 : D = 0
      · rw [hD0]; simp
      · rw [mul_div_mul_right _ _ hD0, Real.log_div (hq 0).ne' (hq t).ne']; ring
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have h1 : s + t ≠ 0 := fun h => hs.2 (by have := se_add_add s t; rw [h, zero_add] at this; exact this.symm)
      rw [heq s hs.1 h1]; ring

/-- **Theorem 3.2 (2), the sector bound,** for every stabilizer code, every state of full rank and rates that are not negative: the entropy
production is at least `Σ_i Σ_α γ_{i,α} (p_C - p_s) ln (p_C / p_s)`, where `p_C` is the population of the code space and `p_s` that of the sector
that `σ_i^α` triggers. -/
theorem sector_bound (S : Checks N m) (hS : S.sector 0 ≠ 0) (γ : Fin N → Fin 3 → ℝ) (hγ : ∀ i α, 0 ≤ γ i α) (ρ : Op N) (hρ : IsFullState ρ) :
    0 < S.pop ρ 0 ∧
    (∀ i α, pauliAt i α * S.sector 0 * pauliAt i α = S.sector (S.triggered i α) ∧ 0 < S.pop ρ (S.triggered i α)) ∧
    ∑ i, ∑ α, γ i α * ((S.pop ρ 0 - S.pop ρ (S.triggered i α)) * Real.log (S.pop ρ 0 / S.pop ρ (S.triggered i α))) ≤
      entProd (pauliNoise γ) (maxMixed N) ρ := by
  have hpos : ∀ s, S.sector s ≠ 0 → 0 < S.pop ρ s := fun s hs =>
    (ec_weight_pos _ ρ (S.sector_isHermitian s) (S.sector_mul_self s) hs hρ.pos).2.2
  refine ⟨hpos 0 hS, fun i α => ?_, ?_⟩
  · have h1 : pauliAt i α * S.sector 0 * pauliAt i α = S.sector (S.triggered i α) := by rw [S.pauliAt_sector, zero_add]
    refine ⟨h1, hpos _ fun h0 => hS ?_⟩
    have h2 := S.pauliAt_sector i α (S.triggered i α)
    have h3 := se_add_add 0 (S.triggered i α)
    rw [zero_add] at h3
    rw [h0, h3, Matrix.mul_zero, Matrix.zero_mul] at h2
    exact h2.symm
  · rw [pauli_identity γ ρ hρ]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (se_sector_bound S ρ hρ.pos i α) (hγ i α)

/-- **Theorem 3.2 (2), every one-qubit Pauli operator triggers a check,** if the distance is at least two and the stabilizer group contains no
Pauli operator of weight one. -/
theorem anticommuting_check (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw : S.NoWeightOne) (i : Fin N) (α : Fin 3) :
    (∃ a, pauliAt i α * S.check a = -(S.check a * pauliAt i α)) ∧ S.triggered i α ≠ 0 := by
  exact anticommuting_check_aux S hS hd hw i α

/-- **Theorem 3.2 (2), the binary-check bound** for states of full rank and rates that are not negative. `c i α` is a check that anticommutes
with `σ_i^α`, `p` is its defect probability, and the bound is `Σ_i Σ_α γ_{i,α} (1 - 2p) ln ((1-p)/p)`. For equal rates `γ/4` and `N > 0` the mean
defect probability gives the bound `(3/4) N γ (1 - 2p) ln ((1-p)/p)`, which is proportional to `N` at a fixed mean. -/
theorem binary_check_bound (S : Checks N m) (c : Fin N → Fin 3 → Fin m)
    (hc : ∀ i α, pauliAt i α * S.check (c i α) = -(S.check (c i α) * pauliAt i α)) (ρ : Op N) (hρ : IsFullState ρ) :
    (∀ i α, S.defect ρ (c i α) ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ γ : Fin N → Fin 3 → ℝ, (∀ i α, 0 ≤ γ i α) →
      ∑ i, ∑ α, γ i α * ((1 - 2 * S.defect ρ (c i α)) * Real.log ((1 - S.defect ρ (c i α)) / S.defect ρ (c i α))) ≤
        entProd (pauliNoise γ) (maxMixed N) ρ) ∧
    ∀ (γ p : ℝ), 0 < N → 0 ≤ γ → p = (∑ i, ∑ α, S.defect ρ (c i α)) / (3 * N) →
      3 / 4 * N * γ * ((1 - 2 * p) * Real.log ((1 - p) / p)) ≤ entProd (pauliNoise fun _ _ => γ / 4) (maxMixed N) ρ := by
  have h1 := fun i α => se_check_bound S (c i α) i α (hc i α) ρ hρ
  have h2 : ∀ γ : Fin N → Fin 3 → ℝ, (∀ i α, 0 ≤ γ i α) → ∑ i, ∑ α, γ i α * checkCost (S.defect ρ (c i α)) ≤ entProd (pauliNoise γ) (maxMixed N) ρ :=
    fun γ hγ => by
      rw [pauli_identity γ ρ hρ]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (h1 i α).2 (hγ i α)
  refine ⟨fun i α => (h1 i α).1, h2, fun γ p _ hγ hp => ?_⟩
  exact le_trans (se_jensen (fun i α => S.defect ρ (c i α)) (fun i α => (h1 i α).1) γ p hγ hp) (h2 (fun _ _ => γ / 4) fun _ _ => by positivity)

/-- **Theorem 3.2 (2), equality in the sector bound** for states that are a positive multiple of the projector on every sector, with
equal weights on the sectors that a one-qubit Pauli operator connects outside the code space. The equation for `entProd` holds for all real `γ`. -/
theorem sector_bound_equality (S : Checks N m) (hS : S.sector 0 ≠ 0) (q : (Fin m → ZMod 2) → ℝ) (hq : ∀ s, 0 < q s)
    (heq : ∀ i α s, s ≠ 0 → s + S.triggered i α ≠ 0 → q (s + S.triggered i α) = q s) (γ : Fin N → Fin 3 → ℝ) (ρ : Op N)
    (hρ : ρ = ∑ s, (q s : ℂ) • S.sector s) :
    entProd (pauliNoise γ) (maxMixed N) ρ =
      ∑ i, ∑ α, γ i α * ((S.pop ρ 0 - S.pop ρ (S.triggered i α)) * Real.log (S.pop ρ 0 / S.pop ρ (S.triggered i α))) := by
  subst hρ
  rw [qi_pauli_identity γ _ (se_sum_posDef S q hq)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by rw [se_equality S q hq i α (heq i α)]

/-- **Theorem 3.2 (2), empty sectors.** If a one-qubit Pauli operator moves population into an empty sector, its divergence is infinite. -/
theorem sector_jump_infinite (S : Checks N m) (ρ : Op N) (hρ : IsState ρ) (i : Fin N) (α : Fin 3) (s : Fin m → ZMod 2) (hs : 0 < S.pop ρ s)
    (h0 : S.pop ρ (s + S.triggered i α) = 0) : relEntropy (pauliAt i α * ρ * pauliAt i α) ρ = ⊤ := by
  unfold relEntropy
  refine ite_eq_right fun hker => ?_
  set t := S.triggered i α with ht
  have hP := pauliAt_mul_self i α
  have h1 : S.sector (s + t) * ρ = 0 := by
    refine em_mul_eq_zero _ _ hρ.pos ?_
    have h2 : (S.sector (s + t) * ρ * (S.sector (s + t))ᴴ).trace = (S.sector (s + t) * ρ).trace := by
      rw [(S.sector_isHermitian _).eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, S.sector_mul_self]
    have h3 := Complex.nonneg_iff.1 (hρ.pos.mul_mul_conjTranspose_same (S.sector (s + t))).trace_nonneg
    refine Complex.ext ?_ h3.2.symm
    rw [h2]; exact h0
  have h2 : ρ * S.sector (s + t) = 0 := by
    have h := congrArg conjTranspose h1
    rwa [conjTranspose_mul, (S.sector_isHermitian _).eq, hρ.pos.isHermitian.eq, conjTranspose_zero] at h
  have h3 : pauliAt i α * ρ * pauliAt i α * S.sector (s + t) = 0 := by
    ext x y
    exact congrFun (hker (fun z => S.sector (s + t) z y) (funext fun x => congrFun (congrFun h2 x) y)) x
  have h4 : ρ * S.sector s = 0 := by
    have h5 := S.pauliAt_sector i α (s + t)
    rw [se_add_add] at h5
    calc ρ * S.sector s = pauliAt i α * pauliAt i α * ρ * (pauliAt i α * S.sector (s + t) * pauliAt i α) := by rw [h5, hP, Matrix.one_mul]
      _ = pauliAt i α * (pauliAt i α * ρ * pauliAt i α * S.sector (s + t)) * pauliAt i α := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h3, Matrix.mul_zero, Matrix.zero_mul]
  have h5 : S.pop ρ s = 0 := by rw [Checks.pop, Matrix.trace_mul_comm, h4, Matrix.trace_zero, Complex.zero_re]
  exact hs.ne' h5

/-- an operator on one qubit is a combination of the identity and the Pauli operators -/
lemma se_siteOp_expand (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) : siteOp i A = ((A 0 0 + A 1 1) / 2) • (1 : Op N) + ((A 0 1 + A 1 0) / 2) • pauliAt i 0 +
    (Complex.I * (A 0 1 - A 1 0) / 2) • pauliAt i 1 + ((A 0 0 - A 1 1) / 2) • pauliAt i 2 := by
  rw [← siteOp_one i]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, pauliAt, siteOp, Matrix.of_apply, smul_eq_mul]
  split_ifs
  · generalize x i = b
    generalize y i = c
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    fin_cases b <;> fin_cases c <;> simp [pauli, h3] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · simp

/-- **Theorem 3.2 (2), states without full rank.** If a state does not have full rank, then some one-qubit Pauli operator has the divergence
`D(σ_i^α ρ σ_i^α ‖ ρ) = +∞`. In the paper, where the entropy production of Pauli noise is the sum of these divergences, it is therefore
infinite for positive rates. This statement is about the divergence only. -/
theorem proper_support_infinite (ρ : Op N) (hρ : IsState ρ) (h : ¬ ρ.PosDef) :
    ∃ i α, relEntropy (pauliAt i α * ρ * pauliAt i α) ρ = ⊤ := by
  classical
  by_contra hcon
  -- otherwise the kernel of `ρ` is invariant under every Pauli operator on one qubit
  have h1 : ∀ i α v, ρ *ᵥ v = 0 → ρ *ᵥ (pauliAt i α *ᵥ v) = 0 := fun i α v hv => by
    have h2 : ∀ v, ρ *ᵥ v = 0 → (pauliAt i α * ρ * pauliAt i α) *ᵥ v = 0 := by
      by_contra h3
      exact hcon ⟨i, α, by unfold relEntropy; exact ite_eq_right h3⟩
    have h4 := congrArg (fun u => pauliAt i α *ᵥ u) (h2 v hv)
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, pauliAt_mul_self, Matrix.one_mul, Matrix.mulVec_zero] using h4
  -- so it is invariant under every operator on one qubit
  have h2 : ∀ i (A : Matrix (Fin 2) (Fin 2) ℂ) v, ρ *ᵥ v = 0 → ρ *ᵥ (siteOp i A *ᵥ v) = 0 := fun i A v hv => by
    rw [se_siteOp_expand]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hv, h1 i _ v hv, smul_zero, add_zero]
  -- and under every product operator
  have h3 : ∀ (s : Finset (Fin N)) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ), (∀ i, i ∉ s → σ i = 1) → ∀ v, ρ *ᵥ v = 0 → ρ *ᵥ (productOp σ *ᵥ v) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro σ hσ v hv
      rw [show σ = fun _ => 1 from funext fun i => hσ i (Finset.notMem_empty i), qs_productOp_one, Matrix.one_mulVec, hv]
    | insert a s ha ih =>
      intro σ hσ v hv
      have e : productOp σ = siteOp a (σ a) * productOp (Function.update σ a 1) := by
        rw [qs_siteOp_eq_productOp, qs_productOp_mul]
        congr 1
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [e, ← Matrix.mulVec_mulVec]
      refine h2 a _ _ (ih _ (fun i hi => ?_) v hv)
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]; exact hσ i (by simp [hia, hi])
  obtain ⟨v, hv0, hv⟩ : ∃ v, v ≠ 0 ∧ ρ *ᵥ v = 0 := by
    by_contra hk
    refine h (Matrix.PosDef.of_dotProduct_mulVec_pos hρ.pos.isHermitian fun v hv => ?_)
    exact lt_of_le_of_ne (hρ.pos.dotProduct_mulVec_nonneg v) fun h5 => hk ⟨v, hv, hρ.pos.dotProduct_mulVec_zero_iff.1 h5.symm⟩
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hv0
  have h4 : ρ = 0 := by
    ext z x
    have h5 := h3 Finset.univ (fun i => Matrix.single (x i) (y i) 1) (by simp) v hv
    have e : productOp (fun i => Matrix.single (x i) (y i) (1 : ℂ)) *ᵥ v = fun w => if w = x then v y else 0 := by
      funext w
      have e1 : ∀ u, productOp (fun i => Matrix.single (x i) (y i) (1 : ℂ)) w u = if w = x ∧ u = y then 1 else 0 := fun u => by
        simp only [productOp, Matrix.of_apply, Matrix.single_apply]
        split_ifs with hw
        · exact Finset.prod_eq_one fun i _ => ite_eq_left ⟨(congrFun hw.1 i).symm, (congrFun hw.2 i).symm⟩
        · by_contra hne
          have h6 := Finset.prod_ne_zero_iff.1 hne
          exact hw ⟨funext fun i => (of_not_not fun hh => h6 i (Finset.mem_univ i) (ite_eq_right fun hc => hh hc.1.symm)),
            funext fun i => (of_not_not fun hh => h6 i (Finset.mem_univ i) (ite_eq_right fun hc => hh hc.2.symm))⟩
      simp only [Matrix.mulVec, dotProduct, e1]
      by_cases hw : w = x <;> simp [hw]
    rw [e] at h5
    have h6 := congrFun h5 z
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] at h6
    simpa using (mul_eq_zero.1 h6).resolve_right hy
  have h5 := hρ.trace_one
  rw [h4, Matrix.trace_zero] at h5
  exact zero_ne_one h5

end MemoryThermodynamics
