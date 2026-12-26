-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic
public import MemoryThermodynamics.Qubit.Site

/-!
# Theorem 3.2 (3): generalized amplitude damping
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ### The lowering operator and the excitation number -/

/-- the projection onto the excited state -/
abbrev daN : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

lemma da_low_low : loweringᴴ * lowering = daN := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lowering, Matrix.mul_apply]
lemma da_low_low' : lowering * loweringᴴ = 1 - daN := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lowering, Matrix.mul_apply]
lemma da_N_low : daN * lowering = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lowering, Matrix.mul_apply]
lemma da_low_N : lowering * daN = lowering := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [lowering, Matrix.mul_apply]

lemma da_siteOp_sub (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) : siteOp i (A - B) = siteOp i A - siteOp i B := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.sub_apply]; split <;> simp
lemma da_siteOp_zero (i : Fin N) : siteOp i 0 = (0 : Op N) := by
  ext x y; simp [siteOp]

lemma da_exc_herm : (excitation (N := N))ᴴ = excitation := by
  unfold excitation
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [siteOp_conjTranspose]; congr 1
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- the lowering operator takes one unit of excitation away -/
lemma da_comm (i : Fin N) : excitation * siteOp i lowering = siteOp i lowering * excitation - siteOp i lowering := by
  have h : excitation (N := N) = siteOp i daN + ∑ j ∈ Finset.univ.erase i, siteOp j daN := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : (∑ j ∈ Finset.univ.erase i, siteOp j daN) * siteOp i lowering = siteOp i lowering * ∑ j ∈ Finset.univ.erase i, siteOp j daN := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => siteOp_commute j i (Finset.ne_of_mem_erase hj) _ _
  rw [h, add_mul, mul_add, siteOp_mul, siteOp_mul, da_N_low, da_low_N, h2, da_siteOp_zero]; abel

lemma da_comm' (i : Fin N) : excitation * siteOp i loweringᴴ = siteOp i loweringᴴ * excitation + siteOp i loweringᴴ := by
  have h := congrArg Matrix.conjTranspose (da_comm i)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, da_exc_herm, siteOp_conjTranspose] at h
  rw [h]; abel

/-- the change of an observable that a jump operator raises by a fixed amount -/
lemma da_trace {n : Type*} [Fintype n] [DecidableEq n] (X L ρ : Matrix n n ℂ) (c : ℂ) (h : X * L = L * X + c • L)
    (h2 : X * (Lᴴ * L) = Lᴴ * L * X) : (X * dissipator L ρ).trace = c * (Lᴴ * L * ρ).trace := by
  have a1 : (X * (L * ρ * Lᴴ)).trace = (Lᴴ * L * X * ρ).trace + c * (Lᴴ * L * ρ).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.trace_mul_comm]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have a2 : (X * (Lᴴ * L * ρ)).trace = (Lᴴ * L * X * ρ).trace := by rw [← Matrix.mul_assoc, h2]
  have a3 : (X * (ρ * (Lᴴ * L))).trace = (Lᴴ * L * X * ρ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [qs_dissipator_apply, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, a1, a2, a3, smul_eq_mul]
  ring

lemma da_exc_N (i : Fin N) : excitation * siteOp i daN = siteOp i daN * excitation := by
  unfold excitation
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; rfl
  · exact siteOp_commute j i h _ _

lemma da_apply (down up : ℝ) (ρ : Op N) : dampingNoise down up ρ =
    ∑ i, ((down : ℂ) • dissipator (siteOp i lowering) ρ + (up : ℂ) • dissipator (siteOp i loweringᴴ) ρ) := by
  simp [dampingNoise, LinearMap.sum_apply]

/-- the change of the excitation -/
lemma da_exc_trace (down up : ℝ) (ρ : Op N) (hρ : ρ.trace = 1) :
    (excitation * dampingNoise down up ρ).trace = -((down + up : ℝ) : ℂ) * (excitation * ρ).trace + N * up := by
  have h1 (i : Fin N) : (siteOp i lowering)ᴴ * siteOp i lowering = siteOp i daN := by rw [siteOp_conjTranspose, siteOp_mul, da_low_low]
  have h2 (i : Fin N) : (siteOp i loweringᴴ)ᴴ * siteOp i loweringᴴ = 1 - siteOp i daN := by
    rw [siteOp_conjTranspose, Matrix.conjTranspose_conjTranspose, siteOp_mul, da_low_low', da_siteOp_sub, siteOp_one]
  have a (i : Fin N) : (excitation * dissipator (siteOp i lowering) ρ).trace = -(siteOp i daN * ρ).trace := by
    rw [da_trace excitation (siteOp i lowering) ρ (-1) (by rw [da_comm, neg_one_smul, sub_eq_add_neg]) (by rw [h1, da_exc_N]), h1]; ring
  have b (i : Fin N) : (excitation * dissipator (siteOp i loweringᴴ) ρ).trace = 1 - (siteOp i daN * ρ).trace := by
    rw [da_trace excitation (siteOp i loweringᴴ) ρ 1 (by rw [da_comm', one_smul]) (by rw [h2, Matrix.mul_sub, Matrix.sub_mul, da_exc_N]; simp), h2,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ, one_mul]
  have e : (excitation * ρ).trace = ∑ i, (siteOp i daN * ρ).trace := by
    unfold excitation; rw [Finset.sum_mul, Matrix.trace_sum]
  rw [da_apply, Finset.mul_sum, Matrix.trace_sum, e]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, a, b, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- the entropy flux -/
lemma da_flux (β ω down up : ℝ) (ρ : Op N) (hρ : ρ.trace = 1) : -β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re =
    β * ω * ((down + up) * (excitation * ρ).trace.re - N * up) := by
  rw [Matrix.smul_mul, Matrix.trace_smul, da_exc_trace down up ρ hρ, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]
  have : ((N : ℂ) * (up : ℂ)).re = N * up := by rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]; ring

/-- the number of excited sites -/
def daCount (x : Fin N → Fin 2) : ℝ := ∑ i, ((x i : ℕ) : ℝ)

lemma da_exc_diag : (excitation : Op N) = diagonal fun x => (daCount x : ℂ) := by
  have h : daN = diagonal (fun b : Fin 2 => ((b : ℕ) : ℂ)) := by ext a b; fin_cases a <;> fin_cases b <;> simp
  ext x y
  unfold excitation daCount
  simp only [h, qs_siteOp_diagonal]
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- the normalization of the Gibbs state -/
noncomputable def daZ (N : ℕ) (b : ℝ) : ℝ := ∑ x : Fin N → Fin 2, Real.exp (-(b * daCount x))
lemma da_Z_pos (b : ℝ) : 0 < daZ N b := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma da_cfc (f : ℝ → ℝ) (d : (Fin N → Fin 2) → ℝ) : cfc f (diagonal fun x => (d x : ℂ)) = diagonal fun x => ((f (d x) : ℝ) : ℂ) := by
  have h := eb_cfc_diag f (1 : Op N) (by simp) d
  simpa using h

lemma da_gibbs (β ω : ℝ) : gibbs β ((ω : ℂ) • (excitation : Op N)) =
    diagonal fun x => (((daZ N (β * ω))⁻¹ * Real.exp (-(β * ω * daCount x)) : ℝ) : ℂ) := by
  have h : (ω : ℂ) • (excitation : Op N) = diagonal fun x => ((ω * daCount x : ℝ) : ℂ) := by
    rw [da_exc_diag]; ext x y; by_cases hxy : x = y
    · subst hxy; simp
    · simp [Matrix.diagonal_apply_ne _ hxy]
  have e (x : Fin N → Fin 2) : -β * (ω * daCount x) = -(β * ω * daCount x) := by ring
  unfold gibbs
  rw [h, da_cfc]
  simp only [e]
  have hZ : (diagonal fun x : Fin N → Fin 2 => ((Real.exp (-(β * ω * daCount x)) : ℝ) : ℂ)).trace = (daZ N (β * ω) : ℂ) := by
    rw [Matrix.trace_diagonal, daZ, Complex.ofReal_sum]
  rw [hZ]
  ext x y; by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.diagonal_apply_ne _ hxy]

lemma da_log_gibbs (β ω : ℝ) : matLog (gibbs β ((ω : ℂ) • (excitation : Op N))) =
    (-(β * ω : ℝ) : ℂ) • excitation - (Real.log (daZ N (β * ω)) : ℂ) • 1 := by
  rw [da_gibbs, matLog, da_cfc, da_exc_diag]
  ext x y; by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, Real.log_mul (inv_pos.2 (da_Z_pos _)).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    simp; ring
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

/-- a dissipator annihilates the trace -/
lemma da_dissipator_trace {n : Type*} [Fintype n] [DecidableEq n] (L ρ : Matrix n n ℂ) : (dissipator L ρ).trace = 0 := by
  rw [qs_dissipator_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (L * ρ), Matrix.trace_mul_comm ρ, ← Matrix.mul_assoc,
    smul_eq_mul]; ring

/-- the generator annihilates the trace -/
lemma da_trace_zero (down up : ℝ) (ρ : Op N) : (dampingNoise down up ρ).trace = 0 := by
  rw [da_apply, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, da_dissipator_trace, da_dissipator_trace]; simp

/-- moving the lowering operator through the Gibbs state -/
lemma da_low_gibbs (β ω : ℝ) (i : Fin N) : siteOp i lowering * gibbs β ((ω : ℂ) • (excitation : Op N)) =
    (Real.exp (-(β * ω)) : ℂ) • (gibbs β ((ω : ℂ) • excitation) * siteOp i lowering) := by
  rw [da_gibbs]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · by_cases h2 : x i = 0 ∧ y i = 1
    · have hc : daCount y = daCount x + 1 := by
        unfold daCount
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ (fun j => ((x j : ℕ) : ℝ)) (Finset.mem_univ i), h2.1, h2.2,
          Finset.sum_congr rfl fun j hj => by rw [← h j (Finset.ne_of_mem_erase hj)]]
        simp; ring
      have hexp : Real.exp (-(β * ω * daCount y)) = Real.exp (-(β * ω)) * Real.exp (-(β * ω * daCount x)) := by
        rw [← Real.exp_add, hc]; congr 1; ring
      rw [hexp]; push_cast; ring
    · have h0 : siteOp i lowering x y = 0 := by
        rw [siteOp, Matrix.of_apply, ite_eq_left h]
        generalize x i = a at h2 ⊢; generalize y i = b at h2 ⊢
        fin_cases a <;> fin_cases b <;> simp_all [lowering]
      rw [h0]; ring
  · have h0 : siteOp i lowering x y = 0 := by rw [siteOp, Matrix.of_apply, ite_eq_right h]
    rw [h0]; ring

/-- one site leaves the Gibbs state invariant when the rates have the thermal ratio -/
lemma da_invariant (β ω down up : ℝ) (hup : up = down * Real.exp (-(β * ω))) :
    dampingNoise down up (gibbs β ((ω : ℂ) • (excitation : Op N))) = 0 := by
  set g := gibbs β ((ω : ℂ) • (excitation : Op N)) with hg
  have hgh : gᴴ = g := by
    rw [hg, da_gibbs, Matrix.diagonal_conjTranspose]; exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)
  have hcomm (i : Fin N) : siteOp i daN * g = g * siteOp i daN := by
    have h : daN = diagonal (fun b : Fin 2 => ((b : ℕ) : ℂ)) := by ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hg, da_gibbs, h, qs_siteOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  set e : ℂ := (Real.exp (-(β * ω)) : ℂ) with he
  have h1 (i : Fin N) : siteOp i lowering * g = e • (g * siteOp i lowering) := da_low_gibbs β ω i
  have h2 (i : Fin N) : g * siteOp i loweringᴴ = e • (siteOp i loweringᴴ * g) := by
    have h := congrArg Matrix.conjTranspose (h1 i)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hgh, siteOp_conjTranspose] at h
    rw [h, he, Complex.star_def, Complex.conj_ofReal]
  rw [da_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have p1 : siteOp i loweringᴴ * siteOp i lowering = siteOp i daN := by rw [siteOp_mul, da_low_low]
  have p2 : siteOp i lowering * siteOp i loweringᴴ = 1 - siteOp i daN := by rw [siteOp_mul, da_low_low', da_siteOp_sub, siteOp_one]
  have a1 : siteOp i lowering * g * siteOp i loweringᴴ = e • (g - g * siteOp i daN) := by
    rw [h1, Matrix.smul_mul, Matrix.mul_assoc, p2, Matrix.mul_sub, Matrix.mul_one]
  have a2 : e • (siteOp i loweringᴴ * g * siteOp i lowering) = g * siteOp i daN := by
    rw [← Matrix.smul_mul, ← h2, Matrix.mul_assoc, p1]
  have hu : (up : ℂ) = down * e := by rw [hup, he]; push_cast; ring
  rw [qs_dissipator_apply, qs_dissipator_apply, siteOp_conjTranspose, siteOp_conjTranspose, Matrix.conjTranspose_conjTranspose, p1, p2, a1, hu, mul_smul (down : ℂ) e,
    smul_sub e (siteOp i loweringᴴ * g * siteOp i lowering), a2, hcomm i, Matrix.sub_mul, Matrix.one_mul, hcomm i, Matrix.mul_sub, Matrix.mul_one, ← smul_add]
  have : e • (g - g * siteOp i daN) - (2⁻¹ : ℂ) • (g * siteOp i daN + g * siteOp i daN) +
      (g * siteOp i daN - e • (2⁻¹ : ℂ) • (g - g * siteOp i daN + (g - g * siteOp i daN))) = 0 := by
    module
  rw [this, smul_zero]

lemma da_gkls (down up : ℝ) (h1 : 0 ≤ down) (h2 : 0 ≤ up) : IsGKLS (dampingNoise (N := N) down up) := by
  refine qs_isGKLS_of_sum (ι := Fin N × Fin 2) (fun k => if k.2 = 0 then ((√down : ℝ) : ℂ) • siteOp k.1 lowering else ((√up : ℝ) : ℂ) • siteOp k.1 loweringᴴ) _
    fun ρ => ?_
  rw [da_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp only [ite_true, ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)]
  rw [qs_dissipator_smul _ h1, qs_dissipator_smul _ h2]

/-- the thermal fraction -/
lemma da_fraction (b down up : ℝ) (hup : up = down * Real.exp (-b)) : up = (down + up) * (1 / (1 + Real.exp b)) := by
  have he := Real.exp_pos b
  rw [hup, Real.exp_neg]; field_simp; ring

/-- the change of the mean excitation of one site is at most the trace distance -/
lemma da_site_close (i : Fin N) (Δ : Op N) (hΔ : Δ.IsHermitian) (h0 : Δ.trace = 0) : |(siteOp i daN * Δ).trace.re| ≤ traceNorm Δ / 2 := by
  obtain ⟨W, hW, hD⟩ := eb_exists_diag Δ hΔ
  set d := hΔ.eigenvalues
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hn : traceNorm Δ = ∑ k, |d k| := by
    unfold traceNorm; rw [hD, eb_cfc_diag _ W hW, eb_trace_diag W hW, Complex.re_sum]; simp
  have hs : ∑ k, d k = 0 := by
    have h := h0; rw [hD, eb_trace_diag W hW] at h; exact_mod_cast h
  set M := Wᴴ * siteOp i daN * W with hM
  have ht : (siteOp i daN * Δ).trace.re = ∑ k, (M k k).re * d k := by
    have : (siteOp i daN * Δ).trace = (M * diagonal fun k => (d k : ℂ)).trace := by
      have h : siteOp i daN * Δ = siteOp i daN * W * (diagonal fun k => (d k : ℂ)) * Wᴴ := by
        conv_lhs => rw [hD]
        simp only [Matrix.mul_assoc]
      rw [h, Matrix.trace_mul_comm, hM]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hp : siteOp i daN = (siteOp i lowering)ᴴ * siteOp i lowering := by rw [siteOp_conjTranspose, siteOp_mul, da_low_low]
  have hp' : 1 - siteOp i daN = (siteOp i loweringᴴ)ᴴ * siteOp i loweringᴴ := by
    rw [siteOp_conjTranspose, Matrix.conjTranspose_conjTranspose, siteOp_mul, da_low_low', da_siteOp_sub, siteOp_one]
  have hlo (k) : 0 ≤ (M k k).re := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (siteOp i lowering * W)).diag_nonneg (i := k)
    have e : (siteOp i lowering * W)ᴴ * (siteOp i lowering * W) = M := by rw [hM, hp, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e] at h; exact (Complex.nonneg_iff.1 h).1
  have hhi (k) : (M k k).re ≤ 1 := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (siteOp i loweringᴴ * W)).diag_nonneg (i := k)
    have e : (siteOp i loweringᴴ * W)ᴴ * (siteOp i loweringᴴ * W) = 1 - M := by
      have : (siteOp i loweringᴴ * W)ᴴ * (siteOp i loweringᴴ * W) = Wᴴ * ((siteOp i loweringᴴ)ᴴ * siteOp i loweringᴴ) * W := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [this, ← hp', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hW, hM]
    rw [e] at h
    have := (Complex.nonneg_iff.1 h).1
    simp at this; linarith
  have hc : ∑ k, (M k k).re * d k = ∑ k, ((M k k).re - 1 / 2) * d k := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_zero, sub_zero]
  rw [ht, hc, hn, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  have : |(M k k).re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hlo k], by linarith [hhi k]⟩
  nlinarith [abs_nonneg (d k)]

/-- the total excitation of a state is at most the number of qubits -/
lemma da_exc_le (ρ : Op N) (hρ : IsState ρ) : (excitation * ρ).trace.re ≤ (N : ℝ) := by
  unfold excitation
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
  have h1 := hρ.marginal i
  have h2 := congrArg Complex.re h1.trace_one
  have h3 := (Complex.nonneg_iff.1 (h1.pos.diag_nonneg (i := 0))).1
  rw [trace_siteOp_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, one_mul, zero_add, add_zero]
  linarith

/-- **Theorem 3.2 (3), the heat of generalized amplitude damping.** `w` is the total excitation, `p_th = 1 / (1 + e^{βω})`, and the rates satisfy
`γ_↑ = γ_↓ e^{-βω}`. The entropy flux into the bath is `-β Tr (H 𝓛 ρ)` with `H = ω Σ_i |1⟩⟨1|_i`. For `N > 0`, `βω > 0` and a positive total rate
it is positive exactly for a mean excitation above `p_th`, and at least `N βω (γ_↓ + γ_↑) δ` if the mean excitation is at least `p_th + δ`. It is
never more than `N βω γ_↓` for `βω ≥ 0` and `γ_↓ ≥ 0`. For states of full rank it is a floor for `entProd` if the noise does not lower the
entropy of the state. For `γ_↓ ≥ 0` the noise is a GKLS generator, and `entProd` is its entropy production. -/
theorem damping_heat (β ω down up : ℝ) (hup : up = down * Real.exp (-(β * ω))) (ρ : Op N) (hρ : IsState ρ) (w : ℝ)
    (hw : w = (excitation * ρ).trace.re) :
    -β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re = β * ω * ((down + up) * w - N * up) ∧
    (0 < N → β * ω * ((down + up) * w - N * up) = N * (β * ω) * ((down - up) / 2 - (1 / 2 - w / N) * (down + up)) ∧
      β * ω * ((down + up) * w - N * up) = N * (β * ω) * (down + up) * (w / N - 1 / (1 + Real.exp (β * ω)))) ∧
    (0 ≤ down → IsGKLS (dampingNoise (N := N) down up) ∧ dampingNoise (N := N) down up (gibbs β ((ω : ℂ) • excitation)) = 0) ∧
    (0 < N → 0 < β * ω → 0 < down + up → (0 < β * ω * ((down + up) * w - N * up) ↔ 1 / (1 + Real.exp (β * ω)) < w / N) ∧
      ∀ δ, δ ≤ w / N - 1 / (1 + Real.exp (β * ω)) → N * (β * ω) * (down + up) * δ ≤ β * ω * ((down + up) * w - N * up)) ∧
    (0 ≤ down → 0 ≤ β * ω → β * ω * ((down + up) * w - N * up) ≤ N * (β * ω) * down) ∧
    (IsFullState ρ → entProd (dampingNoise down up) (gibbs β ((ω : ℂ) • excitation)) ρ =
        -(dampingNoise down up ρ * matLog ρ).trace.re + β * ω * ((down + up) * w - N * up) ∧
      (0 ≤ -(dampingNoise down up ρ * matLog ρ).trace.re →
        β * ω * ((down + up) * w - N * up) ≤ entProd (dampingNoise down up) (gibbs β ((ω : ℂ) • excitation)) ρ)) := by
  subst hw
  set w := (excitation * ρ).trace.re
  have hf := da_fraction (β * ω) down up hup
  set q := 1 / (1 + Real.exp (β * ω)) with hq
  have key : 0 < N → β * ω * ((down + up) * w - N * up) = N * (β * ω) * (down + up) * (w / N - q) := fun hN => by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    rw [show (N : ℝ) * up = N * ((down + up) * q) by rw [← hf]]; field_simp
  refine ⟨da_flux β ω down up ρ hρ.trace_one, fun hN => ⟨?_, key hN⟩, fun hd => ?_, fun hN hb hs => ⟨?_, fun δ hδ => ?_⟩, fun hd hb => ?_, fun hfull => ?_⟩
  · have : (0 : ℝ) < N := by exact_mod_cast hN
    field_simp; ring
  · exact ⟨da_gkls down up hd (hup ▸ mul_nonneg hd (Real.exp_pos _).le), da_invariant β ω down up hup⟩
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [key hN, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [key hN]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
  · have h1 : w ≤ N := da_exc_le ρ hρ
    have h2 : 0 ≤ up := hup ▸ mul_nonneg hd (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_left h1 (add_nonneg hd h2)
    have h4 := mul_le_mul_of_nonneg_left (by linarith : (down + up) * w - N * up ≤ N * down) hb
    linarith
  · have h : entProd (dampingNoise down up) (gibbs β ((ω : ℂ) • excitation)) ρ =
        -(dampingNoise down up ρ * matLog ρ).trace.re + β * ω * ((down + up) * w - N * up) := by
      have h1 := da_exc_trace down up ρ hρ.trace_one
      have h2 : (dampingNoise down up ρ * matLog (gibbs β ((ω : ℂ) • (excitation : Op N)))).trace = (-(β * ω : ℝ) : ℂ) * (excitation * dampingNoise down up ρ).trace := by
        rw [da_log_gibbs, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, da_trace_zero,
          Matrix.trace_mul_comm]; simp
      have h3 := da_flux β ω down up ρ hρ.trace_one
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h3
      unfold entProd
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h2, ← Complex.ofReal_neg, Complex.re_ofReal_mul, ← h3]; ring
    exact ⟨h, fun h0 => by rw [h]; linarith⟩

/-- **Theorem 3.2 (3), codes.** Here `N > 0`, and the rates satisfy `γ_↑ = γ_↓ e^{-βω}`.
A state within trace distance `ε` of a state `ρC` with maximally mixed one-qubit marginals, such as a logical
state of a stabilizer code as in `stabilizer_marginals`, has the mean excitation `1/2` up to `ε`. For `ρC` itself the entropy flux is
`N βω (γ_↓ - γ_↑) / 2`. If the sum of the rates is `γ₀`, this is `N γ₀ βω tanh(βω/2) / 2`. If their difference is `γ₀`, it is `N γ₀ βω / 2`, and
the sum of the rates is `γ₀ coth(βω/2)` for `βω > 0`. -/
theorem damping_code (hN : 0 < N) (β ω down up : ℝ) (hup : up = down * Real.exp (-(β * ω))) (ρC ρ : Op N) (hC : IsState ρC) (hρ : IsState ρ)
    (hm : ∀ i, marginal i ρC = (2⁻¹ : ℂ) • 1) (ε : ℝ) (hε : traceNorm (ρ - ρC) / 2 ≤ ε) :
    |(1 / 2 : ℝ) - (excitation * ρ).trace.re / N| ≤ ε ∧
    -β * (((ω : ℂ) • excitation) * dampingNoise down up ρC).trace.re = N * (β * ω) * (down - up) / 2 ∧
    (∀ g : ℝ, down + up = g → N * (β * ω) * (down - up) / 2 = N * g * (β * ω) * Real.tanh (β * ω / 2) / 2) ∧
    ∀ g : ℝ, down - up = g → 0 < β * ω → down + up = g / Real.tanh (β * ω / 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmi (i : Fin N) : (siteOp i daN * ρC).trace = 1 / 2 := by
    rw [trace_siteOp_mul, hm i, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]; simp [Matrix.trace, Fin.sum_univ_two]
  have he (τ : Op N) : (excitation * τ).trace.re = ∑ i, (siteOp i daN * τ).trace.re := by
    unfold excitation; rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hwC : (excitation * ρC).trace.re = (N : ℝ) / 2 := by
    rw [he]; simp only [hmi]; simp; ring
  have htanh : down - up = (down + up) * Real.tanh (β * ω / 2) := by
    have a := Real.exp_pos (β * ω / 2)
    have b := Real.exp_pos (-(β * ω / 2))
    have c : Real.exp (-(β * ω)) = Real.exp (-(β * ω / 2)) * Real.exp (-(β * ω / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have d : Real.exp (β * ω / 2) * Real.exp (-(β * ω / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [hup, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, c]
    field_simp
    linear_combination (-2 * down * Real.exp (-(β * ω / 2))) * d
  refine ⟨?_, ?_, fun g hg => ?_, fun g hg hω => ?_⟩
  · have h1 : (1 / 2 : ℝ) - (excitation * ρ).trace.re / N = -(∑ i, (siteOp i daN * (ρ - ρC)).trace.re) / N := by
      have : ∑ i, (siteOp i daN * (ρ - ρC)).trace.re = (excitation * ρ).trace.re - (N : ℝ) / 2 := by
        simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]; rw [← he, ← he, hwC]
      rw [this]; field_simp; ring
    rw [h1, abs_div, abs_neg, abs_of_pos hN', div_le_iff₀ hN']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ i ∈ Finset.univ, |(siteOp i daN * (ρ - ρC)).trace.re| ≤ ε := fun i _ =>
      (da_site_close i (ρ - ρC) (hρ.pos.isHermitian.sub hC.pos.isHermitian) (by rw [Matrix.trace_sub, hρ.trace_one, hC.trace_one, sub_self])).trans hε
    simpa [mul_comm] using Finset.sum_le_sum h2
  · rw [da_flux β ω down up ρC hC.trace_one, hwC]; ring
  · have h1 := htanh
    rw [hg] at h1; rw [h1]; ring
  · have ht : Real.tanh (β * ω / 2) ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (div_pos (Real.sinh_pos_iff.2 (half_pos hω)) (Real.cosh_pos _)).ne'
    rw [← hg, htanh, mul_div_cancel_right₀ _ ht]

/-- **Theorem 3.2 (3), the normalized heat current of any state.** With `γ_↑ = γ_↓ e^{-βω}`, the total rate `γ₀ = γ_↓ + γ_↑ > 0`
and `βω > 0` it differs from the
excitation `w` by at most `N e^{-βω}`. The paper uses it for classical codes of constant weight `w` at low temperature. -/
theorem damping_low_temperature (β ω g : ℝ) (hω : 0 < β * ω) (hg : 0 < g) (down up : ℝ) (hsum : down + up = g)
    (hup : up = down * Real.exp (-(β * ω))) (ρ : Op N) (hρ : IsState ρ) (w : ℝ) (hw : w = (excitation * ρ).trace.re) :
    -β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re / (g * (β * ω)) = w - N / (1 + Real.exp (β * ω)) ∧
    |-β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re / (g * (β * ω)) - w| ≤ N * Real.exp (-(β * ω)) := by
  subst hw
  have hf := da_fraction (β * ω) down up hup
  have hgb : 0 < g * (β * ω) := mul_pos hg hω
  have h1 : -β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re / (g * (β * ω)) =
      (excitation * ρ).trace.re - N / (1 + Real.exp (β * ω)) := by
    have hu : up = g * (1 / (1 + Real.exp (β * ω))) := by rw [← hsum]; exact hf
    rw [da_flux β ω down up ρ hρ.trace_one, hsum, hu, div_eq_iff hgb.ne']; ring
  refine ⟨h1, ?_⟩
  have he := Real.exp_pos (β * ω)
  rw [h1, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), Real.exp_neg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ he (by linarith)) (Nat.cast_nonneg N)

end MemoryThermodynamics
