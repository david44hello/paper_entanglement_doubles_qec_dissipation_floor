-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Escape

/-!
# A growing family that fulfils the hypotheses of `mlsi_collapse`

A check that the hypotheses of Theorem 3.6 (2) can hold together. No main statement uses this module. The member `L` has `L + 1` qubits and
the generator `ρ ↦ g_L (Tr(ρ) 1/2^N - ρ)` with `g_L = e^{-c β L^κ}`. Its constant is positive, and it decays with the size.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MemoryThermodynamics

/-- The generator `ρ ↦ g (Tr(ρ) 1/2^N - ρ)`. -/
noncomputable def mixing (N : ℕ) (g : ℝ) : Op N →ₗ[ℂ] Op N :=
  (g : ℂ) • ((LinearMap.toSpanSingleton ℂ (Op N) (maxMixed N)) ∘ₗ Matrix.traceLinearMap (Fin N → Fin 2) ℂ ℂ - LinearMap.id)

lemma ex_mixing_apply (N : ℕ) (g : ℝ) (ρ : Op N) : mixing N g ρ = (g : ℂ) • (ρ.trace • maxMixed N - ρ) := by simp [mixing]

lemma ex_mixing_isGKLS (N : ℕ) (g : ℝ) (hg : 0 ≤ g) : IsGKLS (mixing N g) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : ℂ) * (c : ℂ) = (2 ^ N : ℂ)⁻¹ :=
    ⟨√((2 : ℝ) ^ N)⁻¹, by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl⟩
  let K : (Fin N → Fin 2) × (Fin N → Fin 2) → Op N := fun q => (c : ℂ) • Matrix.single q.1 q.2 1
  have hK : ∑ q, (K q)ᴴ * K q = 1 := by
    have h1 : ∀ q, (K q)ᴴ * K q = (2 ^ N : ℂ)⁻¹ • Matrix.single q.2 q.2 1 := fun q => by
      simp only [K, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, hc,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    simp only [h1, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    ext x y
    have h2 : ∀ z : Fin N → Fin 2, ((2 : ℂ) ^ N)⁻¹ * (if z = x ∧ z = y then 1 else 0) = if z = x then (if x = y then ((2 : ℂ) ^ N)⁻¹ else 0) else 0 := fun z => by
      by_cases hz : z = x
      · subst hz; by_cases h : z = y <;> simp [h]
      · simp [hz]
    have h3 : ((2 : ℂ) ^ N) ≠ 0 := by positivity
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply, smul_eq_mul, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      nsmul_eq_mul]
    by_cases h : x = y <;> simp [h, h3]
  have hK2 : ∀ ρ : Op N, ∑ q, K q * ρ * (K q)ᴴ = ρ.trace • maxMixed N := fun ρ => by
    have h1 : ∀ q, K q * ρ * (K q)ᴴ = (2 ^ N : ℂ)⁻¹ • Matrix.single q.1 q.1 (ρ q.2 q.2) := fun q => by
      simp only [K, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, hc,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single, mul_one, one_mul]
    simp only [h1, Fintype.sum_prod_type]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, maxMixed, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
    by_cases h : x = y
    · subst h; simp [Finset.mul_sum, mul_comm]
    · have h2 : ∀ z, ¬ (z = x ∧ z = y) := fun z hz => h (hz.1.symm.trans hz.2)
      simp [h, h2]
  refine qs_isGKLS_of_sum (fun q => ((√g : ℝ) : ℂ) • K q) _ fun ρ => ?_
  simp only [qs_dissipator_smul g hg]
  rw [← Finset.smul_sum, qs_sum_dissipator K hK, hK2, ex_mixing_apply]

lemma ex_gibbs_zero (N : ℕ) (β : ℝ) : gibbs β (0 : Op N) = maxMixed N := by
  have h : cfc (fun x : ℝ => Real.exp (-β * x)) (0 : Op N) = 1 := by rw [cfc_apply_zero]; simp
  simp [gibbs, h, maxMixed, Matrix.trace_one]

lemma ex_mixing_mlsi (N : ℕ) (g : ℝ) (hg : 0 ≤ g) : IsMLSI (mixing N g) (maxMixed N) (g / 2) := fun ρ hρ => by
  have hm : IsFullState (maxMixed N) := by
    rw [← ex_gibbs_zero N 0]; exact (dv_gibbs_full 0 _ Matrix.isHermitian_zero).1
  have h1 : entProd (mixing N g) (maxMixed N) ρ = g * (relEnt ρ (maxMixed N) + relEnt (maxMixed N) ρ) := by
    rw [entProd, ex_mixing_apply, hρ.trace_one, one_smul]
    simp only [relEnt, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.sub_re]
    ring
  have h2 := relEnt_nonneg (maxMixed N) ρ hm.pos.posSemidef hρ.pos (by rw [hm.trace_one, hρ.trace_one])
  rw [h1]; nlinarith [mul_nonneg hg h2]

/-- The hypotheses of `mlsi_collapse` hold together for a family with `L + 1` qubits and positive constants, for all positive `β`, `c`, `κ`. -/
theorem collapse_hypotheses (β c κ : ℝ) :
    ∃ (S : ∀ L, Checks (L + 1) 0) (J : ℕ → Fin 0 → ℝ) (𝓛 : ∀ L, Op (L + 1) →ₗ[ℂ] Op (L + 1)) (α gap : ℕ → ℝ) (Y : ∀ L, Op (L + 1)),
      (∀ L, 0 < α L) ∧ (∀ L, IsGKLS (𝓛 L)) ∧ (∀ L, 𝓛 L (gibbs β ((S L).hamiltonian (J L))) = 0) ∧
      (∀ L, IsMLSI (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) (α L)) ∧
      (∀ L, (Y L).IsHermitian ∧ Y L ≠ 0 ∧ (Y L).trace = 0 ∧ 𝓛 L (Y L) = -(gap L : ℂ) • Y L) ∧
      (∀ L : ℕ, 1 ≤ L → gap L ≤ 1 * Real.exp (-(c * β * (L : ℝ) ^ κ))) ∧
      (∀ L : ℕ, 1 ≤ L → ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 1) ∧ (∀ L : ℕ, 1 ≤ L → (0 : ℝ) ≤ 2 * (L : ℝ) ^ 1) ∧
      ∀ L, (((0 : ℝ) : ℂ) • 1 - (S L).hamiltonian (J L)).PosSemidef ∧ (((0 : ℝ) : ℂ) • 1 + (S L).hamiltonian (J L)).PosSemidef := by
  let S : ∀ L, Checks (L + 1) 0 := fun L => ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  let g : ℕ → ℝ := fun L => Real.exp (-(c * β * (L : ℝ) ^ κ))
  have hg : ∀ L, 0 < g L := fun L => Real.exp_pos _
  have hH : ∀ L, (S L).hamiltonian (fun a => a.elim0) = 0 := fun L => by simp [Checks.hamiltonian]
  refine ⟨S, fun _ a => a.elim0, fun L => mixing (L + 1) (g L), fun L => g L / 2, g,
    fun L => Matrix.single 0 1 1 + Matrix.single 1 0 1, fun L => half_pos (hg L), fun L => ex_mixing_isGKLS _ _ (hg L).le, fun L => ?_,
    fun L => ?_, fun L => ?_, fun L _ => (one_mul _).ge, fun L hL => ?_, fun L _ => by positivity, fun L => ?_⟩
  · rw [hH, ex_gibbs_zero, ex_mixing_apply]
    have h : (maxMixed (L + 1)).trace = 1 := by simp [maxMixed, Matrix.trace_one]
    rw [h, one_smul, sub_self, smul_zero]
  · rw [hH, ex_gibbs_zero]; exact ex_mixing_mlsi _ _ (hg L).le
  · have h01 : (0 : Fin (L + 1) → Fin 2) ≠ 1 := fun h => zero_ne_one (congrFun h 0)
    have ht : (Matrix.single 0 1 1 + Matrix.single 1 0 1 : Op (L + 1)).trace = 0 := by
      rw [Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ h01, Matrix.trace_single_eq_of_ne _ _ _ h01.symm, add_zero]
    refine ⟨?_, fun h => ?_, ht, ?_⟩
    · have h1 : (Matrix.single 0 1 1 + Matrix.single 1 0 1 : Op (L + 1))ᴴ = Matrix.single 0 1 1 + Matrix.single 1 0 1 := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one]
        exact add_comm _ _
      exact h1
    · have h1 := congrFun (congrFun h 0) 1
      simp [Matrix.single_apply, h01, h01.symm] at h1
    · rw [ex_mixing_apply, ht, zero_smul, zero_sub, smul_neg, neg_smul]
  · have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    push_cast; linarith
  · rw [hH]; simp [Matrix.PosSemidef.zero]

end MemoryThermodynamics
