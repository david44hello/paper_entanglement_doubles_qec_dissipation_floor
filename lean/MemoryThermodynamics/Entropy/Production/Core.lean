-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Production.Curve
public import MemoryThermodynamics.Entropy.Production.Channel

/-!
# The core inequality

`Tr 𝓛(ρ) ln ρ ≤ Tr 𝓛(ρ_1) ln ρ_1` for a noise `𝓛` on the first of two systems: the mutual information does not grow under the noise. Spohn's
inequality follows from it for the state `(1-ε) σ ⊕ ε ρ` in the limit `ε → 0`.
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- the weight `1 / (1 + c t²)` -/
@[expose] noncomputable def epW (c t : ℝ) : ℂ := (((1 + c * t ^ 2)⁻¹ : ℝ) : ℂ)

/-- the curve `(A + t B + t² C) / (1 + c t²)` -/
@[expose] noncomputable def epR (c : ℝ) (A B C : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := epW c t • (A + (t : ℂ) • B + ((t ^ 2 : ℝ) : ℂ) • C)

lemma epR_zero (c : ℝ) (A B C : Matrix n n ℂ) : epR c A B C 0 = A := by simp [epR, epW]

lemma epR_herm (c : ℝ) (A B C : Matrix n n ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (hC : Cᴴ = C) (t : ℝ) : (epR c A B C t).IsHermitian := by
  have h : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
  rw [Matrix.IsHermitian, epR, epW, conjTranspose_smul, conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h, h, h, hA, hB, hC]

lemma epR_deriv (c : ℝ) (A B C : Matrix n n ℂ) (x y : n) : HasDerivAt (fun t => epR c A B C t x y) (B x y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + c * t ^ 2)⁻¹) 0 0 := by
    have h := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul c).const_add 1).inv (by norm_num)
    convert h using 1; simp
  have h2 : HasDerivAt (fun t : ℝ => epW c t) ((0 : ℝ) : ℂ) 0 := h1.ofReal_comp
  have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h4 : HasDerivAt (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) ((0 : ℝ) : ℂ) 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact h.ofReal_comp
  have h5 := h2.mul (((hasDerivAt_const (0 : ℝ) (A x y)).add (h3.mul_const (B x y))).add (h4.mul_const (C x y)))
  have e : (fun t => epR c A B C t x y) = (fun t : ℝ => epW c t) * (((fun _ : ℝ => A x y) + fun t : ℝ => (t : ℂ) * B x y) + fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) * C x y) := by
    funext t; simp [epR]
  rw [e]
  convert h5 using 1
  simp [epW]

lemma epR_tendsto (c : ℝ) (A B C : Matrix n n ℂ) (x y : n) : Tendsto (fun t => epR c A B C t x y) (𝓝[>] 0) (𝓝 (A x y)) := by
  have h := (epR_deriv c A B C x y).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [epR_zero] at h

/-- the relative entropy of a state with respect to the product of its own reduced states -/
lemma ep_relEnt_marginals [Nonempty n] [Nonempty a] (ρ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.PosDef) :
    relEnt ρ (traceSnd ρ ⊗ₖ traceFst ρ) = (ρ * matLog ρ).trace.re - (traceSnd ρ * matLog (traceSnd ρ)).trace.re -
      (traceFst ρ * matLog (traceFst ρ)).trace.re := by
  rw [relEnt, matLog_kronecker _ _ (ec_traceSnd_posDef ρ hρ) (ec_traceFst_posDef ρ hρ), Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add, kl_trace_mul_one_kronecker, Matrix.trace_mul_comm ρ (_ ⊗ₖ 1), em_trace_kron_one, Matrix.trace_mul_comm (matLog (traceSnd ρ)),
    Complex.sub_re, Complex.add_re]
  ring

lemma ep_sum_kron {κ : Type*} [Fintype κ] (A : κ → Matrix n n ℂ) : ∑ k, A k ⊗ₖ (1 : Matrix a a ℂ) = (∑ k, A k) ⊗ₖ (1 : Matrix a a ℂ) := by
  ext x y; simp [Matrix.sum_apply, Finset.sum_mul]

/-- **The core inequality:** the noise on the first system does not increase the mutual information -/
theorem ep_core {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (ρ : Matrix (n × a) (n × a) ℂ) (hρ : ρ.PosDef) :
    (ampl 𝓛 ρ * matLog ρ).trace.re ≤ (𝓛 (traceSnd ρ) * matLog (traceSnd ρ)).trace.re := by
  rcases isEmpty_or_nonempty a with ha | ha
  · have h1 : traceSnd ρ = 0 := by ext i j; simp [traceSnd]
    rw [h1, map_zero, Matrix.zero_mul, Matrix.trace_zero]; simp [Matrix.trace]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  obtain ⟨c, M, hc, hM, m, hK⟩ := ep_approx h
  set ρ₁ := traceSnd ρ with hρ₁
  set ρ₂ := traceFst ρ with hρ₂
  have hp1 : ρ₁.PosDef := ec_traceSnd_posDef ρ hρ
  have hp2 : ρ₂.PosDef := ec_traceFst_posDef ρ hρ
  let Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := fun t => epW c t • (LinearMap.id + (t : ℂ) • 𝓛 + ((t ^ 2 : ℝ) : ℂ) • M)
  let R : ℝ → Matrix (n × a) (n × a) ℂ := epR c ρ (ampl 𝓛 ρ) (ampl M ρ)
  let R1 : ℝ → Matrix n n ℂ := epR c ρ₁ (𝓛 ρ₁) (M ρ₁)
  have hΦ : ∀ t X, Φ t X = epR c X (𝓛 X) (M X) t := fun t X => rfl
  have hR : ∀ t, R t = ampl (Φ t) ρ := fun t => epB_ext fun x y => rfl
  have hR1 : ∀ t, traceSnd (R t) = R1 t := fun t => by rw [hR, ep_traceSnd_ampl]; rfl
  -- derivatives of the entropies
  have hadj := ep_gkls_adj h
  have hrh : ∀ t, (R t).IsHermitian := epR_herm c _ _ _ hρ.isHermitian.eq (by rw [← ep_ampl_adj hadj, hρ.isHermitian.eq])
    (by rw [← ep_ampl_adj hM, hρ.isHermitian.eq])
  have hr1h : ∀ t, (R1 t).IsHermitian := epR_herm c _ _ _ hp1.isHermitian.eq (by rw [← hadj, hp1.isHermitian.eq]) (by rw [← hM, hp1.isHermitian.eq])
  have hR0 : R 0 = ρ := epR_zero _ _ _ _
  have hR10 : R1 0 = ρ₁ := epR_zero _ _ _ _
  have d1 := ep_hasDerivAt R (ampl 𝓛 ρ) hrh (by rw [hR0]; exact hρ) fun x y => epR_deriv c _ _ _ x y
  have d2 := ep_hasDerivAt R1 (𝓛 ρ₁) hr1h (by rw [hR10]; exact hp1) fun x y => epR_deriv c _ _ _ x y
  rw [hR0, ep_gkls_trace (ep_ampl_gkls h), Complex.zero_re, add_zero] at d1
  rw [hR10, ep_gkls_trace h, Complex.zero_re, add_zero] at d2
  -- the mutual information does not grow
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (R t * matLog (R t)).trace.re - (R1 t * matLog (R1 t)).trace.re ≤
      (ρ * matLog ρ).trace.re - (ρ₁ * matLog ρ₁).trace.re := by
    filter_upwards [(ep_matLog_tendsto _ R ρ hrh hρ fun x y => epR_tendsto c _ _ _ x y).1,
      (ep_matLog_tendsto _ R1 ρ₁ hr1h hp1 fun x y => epR_tendsto c _ _ _ x y).1, self_mem_nhdsWithin] with t ht1 ht2 ht
    obtain ⟨K, k1, k2⟩ := hK t (le_of_lt ht)
    have k2' : ∀ X, ∑ k, K k * X * (K k)ᴴ = Φ t X := k2
    have k3 : ∑ k, (K k ⊗ₖ (1 : Matrix a a ℂ))ᴴ * (K k ⊗ₖ (1 : Matrix a a ℂ)) = 1 := by
      have k4 : ∀ k, (K k ⊗ₖ (1 : Matrix a a ℂ))ᴴ * (K k ⊗ₖ (1 : Matrix a a ℂ)) = ((K k)ᴴ * K k) ⊗ₖ (1 : Matrix a a ℂ) := fun k => by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      rw [Finset.sum_congr rfl fun k _ => k4 k, ep_sum_kron, k1, one_kronecker_one]
    have hT : ∀ X, (Φ t X).trace = X.trace := fun X => by rw [← k2', ec_trace_channel K k1]
    have k6 : traceFst (R t) = ρ₂ := by ext x y; rw [hR, ep_traceFst_apply, epB_ampl, hT]; rfl
    have k7 : ampl (Φ t) (ρ₁ ⊗ₖ ρ₂) = R1 t ⊗ₖ ρ₂ := ep_ampl_kronecker _ _ _
    have h1 := relEnt_channel_le (fun k => K k ⊗ₖ (1 : Matrix a a ℂ)) k3 ρ (ρ₁ ⊗ₖ ρ₂) hρ (hp1.kronecker hp2)
      (by rw [ep_ampl_kraus K (Φ t) k2', ← hR]; exact ht1) (by rw [ep_ampl_kraus K (Φ t) k2', k7]; exact ht2.kronecker hp2)
    rw [ep_ampl_kraus K (Φ t) k2', ep_ampl_kraus K (Φ t) k2', ← hR, k7] at h1
    have h2 := ep_relEnt_marginals (R t) ht1
    rw [hR1, k6] at h2
    have h3 := ep_relEnt_marginals ρ hρ
    rw [← hρ₁, ← hρ₂] at h3
    rw [h2, h3] at h1; linarith
  have h4 := (d1.sub d2).tendsto_slope_zero_right
  have h5 := le_of_tendsto h4 (by
    filter_upwards [hle, self_mem_nhdsWithin] with t h6 ht
    rw [zero_add, Pi.sub_apply, Pi.sub_apply, hR0, hR10, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt ht)) (by linarith))
  linarith

/-! ### Block-diagonal matrices -/

lemma ep_block_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (U : κ → Matrix n n ℂ) (d : κ → n → ℂ) :
    (blockDiagonal fun k => U k * diagonal (d k) * (U k)ᴴ) = blockDiagonal U * diagonal (fun y : n × κ => d y.2 y.1) * (blockDiagonal U)ᴴ := by
  rw [← blockDiagonal_diagonal d, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]

/-- the logarithm of a block-diagonal matrix, block by block -/
lemma ep_block {κ : Type*} [Fintype κ] [DecidableEq κ] (M : κ → Matrix n n ℂ) (hM : ∀ k, (M k).PosDef) :
    (blockDiagonal M).PosDef ∧ matLog (blockDiagonal M) = blockDiagonal fun k => matLog (M k) := by
  have hex : ∀ k, ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧ (∀ i, 0 < d i) ∧ M k = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := fun k => by
    obtain ⟨U, hU, e⟩ := eb_exists_diag (M k) (hM k).isHermitian
    exact ⟨U, _, hU, (hM k).eigenvalues_pos, e⟩
  choose U d hU hd e using hex
  have hW : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]; simp only [hU]; exact blockDiagonal_one
  have h1 : blockDiagonal M = blockDiagonal U * diagonal (fun y : n × κ => (d y.2 y.1 : ℂ)) * (blockDiagonal U)ᴴ := by
    rw [← ep_block_diag U fun k i => (d k i : ℂ)]; exact congrArg blockDiagonal (funext e)
  constructor
  · rw [h1, ← Matrix.star_eq_conjTranspose]
    refine (Matrix.IsUnit.posDef_star_right_conjugate_iff (IsUnit.of_mul_eq_one_right _ hW)).2 (Matrix.PosDef.diagonal fun y => ?_)
    exact_mod_cast hd y.2 y.1
  · rw [h1, eb_matLog_diag _ hW, ← ep_block_diag U fun k i => ((Real.log (d k i) : ℝ) : ℂ)]
    refine congrArg blockDiagonal (funext fun k => ?_)
    rw [← eb_matLog_diag (U k) (hU k), ← e k]

lemma ep_ampl_block {κ : Type*} [Fintype κ] [DecidableEq κ] (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (M : κ → Matrix n n ℂ) :
    ampl 𝓛 (blockDiagonal M) = blockDiagonal fun k => 𝓛 (M k) := by
  have h : ∀ (M : κ → Matrix n n ℂ) x y, epB (blockDiagonal M) x y = if x = y then M x else 0 := fun M x y => by
    ext i j; by_cases hxy : x = y <;> simp [epB, blockDiagonal_apply, hxy]
  refine epB_ext fun x y => ?_
  rw [epB_ampl, h, h]; by_cases hxy : x = y <;> simp [hxy]

/-- **Spohn's inequality** in the form `Tr 𝓛(ρ) ln ρ ≤ Tr 𝓛(ρ) ln σ` -/
theorem ep_spohn {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (σ ρ : Matrix n n ℂ) (hσ : σ.PosDef) (hinv : 𝓛 σ = 0) (hρ : ρ.PosDef) :
    (𝓛 ρ * matLog ρ).trace.re ≤ (𝓛 ρ * matLog σ).trace.re := by
  let S : ℝ → Matrix n n ℂ := fun ε => ((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • ρ
  have key : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (𝓛 ρ * matLog ρ).trace.re ≤ (𝓛 ρ * matLog (S ε)).trace.re := fun ε hε => by
    let M : Fin 2 → Matrix n n ℂ := ![((1 - ε : ℝ) : ℂ) • σ, (ε : ℂ) • ρ]
    have hM : ∀ k, (M k).PosDef := fun k => by
      fin_cases k
      · exact hσ.smul (by exact_mod_cast sub_pos.2 hε.2)
      · exact hρ.smul (by exact_mod_cast hε.1)
    obtain ⟨hp, hlog⟩ := ep_block M hM
    have h1 := ep_core h (blockDiagonal M) hp
    have h2 : traceSnd (blockDiagonal M) = S ε := by
      ext i j; simp [traceSnd, blockDiagonal_apply, S, M, Fin.sum_univ_two]
    have m0 : 𝓛 (M 0) = 0 := by change 𝓛 (((1 - ε : ℝ) : ℂ) • σ) = 0; rw [map_smul, hinv, smul_zero]
    have m1 : 𝓛 (M 1) = (ε : ℂ) • 𝓛 ρ := map_smul _ _ _
    have m2 : 𝓛 (S ε) = (ε : ℂ) • 𝓛 ρ := by simp only [S, map_add, map_smul, hinv, smul_zero, zero_add]
    have m3 : matLog (M 1) = ((Real.log ε : ℝ) : ℂ) • 1 + matLog ρ := matLog_smul ε hε.1 ρ hρ
    rw [hlog, ep_ampl_block, ← blockDiagonal_mul, Matrix.trace_blockDiagonal, Fin.sum_univ_two, h2, m0, m1, m2, m3, Matrix.zero_mul, Matrix.trace_zero,
      zero_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, ep_gkls_trace h, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
    exact le_of_mul_le_mul_left h1 hε.1
  have hherm : ∀ ε, (S ε).IsHermitian := fun ε =>
    (hσ.isHermitian.smul (by simp [IsSelfAdjoint])).add (hρ.isHermitian.smul (by simp [IsSelfAdjoint]))
  have hlim : ∀ x y, Tendsto (fun ε => S ε x y) (𝓝[>] 0) (𝓝 (σ x y)) := fun x y => by
    have hc : Continuous fun ε => S ε x y := by
      simp only [S, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [S] using h1
  have h2 := ep_trace_tendsto (𝓝[>] (0 : ℝ)) (fun _ => 𝓛 ρ) (fun ε => matLog (S ε)) (𝓛 ρ) (matLog σ) (fun _ _ => tendsto_const_nhds)
    (ep_matLog_tendsto _ S σ hherm hσ hlim).2
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε using key ε hε

/-- the reference state of the ancilla drops out -/
lemma ep_cross {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : ∀ ρ, (𝓛 ρ).trace = 0) (σ : Matrix n n ℂ) (τ : Matrix a a ℂ) (hσ : σ.PosDef) (hτ : τ.PosDef)
    (ρ : Matrix (n × a) (n × a) ℂ) : (ampl 𝓛 ρ * matLog (σ ⊗ₖ τ)).trace = (𝓛 (traceSnd ρ) * matLog σ).trace := by
  rw [matLog_kronecker _ _ hσ hτ, Matrix.mul_add, Matrix.trace_add, kl_trace_mul_one_kronecker, ep_traceFst_ampl h, Matrix.zero_mul, Matrix.trace_zero,
    add_zero, Matrix.trace_mul_comm, em_trace_kron_one, ep_traceSnd_ampl, Matrix.trace_mul_comm]

end MemoryThermodynamics
