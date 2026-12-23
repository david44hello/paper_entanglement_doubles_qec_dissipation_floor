-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Mixing

/-!
# A GKLS generator as the derivative of channels

For `t ≥ 0` there is a channel `Φ_t(ρ) = (ρ + t 𝓛(ρ) + t² M(ρ)) / (1 + c t²)` with an explicit Kraus form.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- a generator annihilates the trace -/
lemma ep_gkls_trace {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (ρ : Matrix n n ℂ) : (𝓛 ρ).trace = 0 := by
  obtain ⟨H, m, L, -, h⟩ := h
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [qs_dissipator_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (L k * ρ), Matrix.trace_mul_comm ρ,
    ← Matrix.mul_assoc, smul_eq_mul]
  ring

/-- a generator commutes with the adjoint -/
lemma ep_gkls_adj {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (ρ : Matrix n n ℂ) : 𝓛 ρᴴ = (𝓛 ρ)ᴴ := by
  obtain ⟨H, m, L, hH, h⟩ := h
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [h, h, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH.eq, conjTranspose_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun k _ => ?_)
  · rw [show star (-Complex.I) = Complex.I by simp]; module
  · rw [qs_dissipator_apply, qs_dissipator_apply]
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, h2, Matrix.mul_assoc]
    module

/-- a positive matrix is at most its trace -/
lemma ep_trace_sub (A : Matrix n n ℂ) (hA : A.PosSemidef) : ((A.trace.re : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  obtain ⟨U, hU, e⟩ := eb_exists_diag A hA.isHermitian
  have hp := hA.eigenvalues_nonneg
  generalize hA.isHermitian.eigenvalues = d at e hp
  have ht : A.trace.re = ∑ i, d i := by rw [e, eb_trace_diag U hU, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hone : (1 : Matrix n n ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by rw [diagonal_one, Matrix.mul_one, mul_eq_one_comm.mp hU]
  have h1 : (A.trace.re : ℂ) • (1 : Matrix n n ℂ) - A = U * diagonal (fun i => ((∑ j, d j - d i : ℝ) : ℂ)) * Uᴴ := by
    rw [ht]
    conv_lhs => rw [e, hone]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_smul, diagonal_sub]
    refine em_diag_congr U _ _ fun i => ?_
    simp
  have h2 : (diagonal fun i => ((∑ j, d j - d i : ℝ) : ℂ)).PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    show (0 : ℂ) ≤ _
    exact_mod_cast sub_nonneg.2 (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i))
  rw [h1]; exact h2.mul_mul_conjTranspose_same U

/-- **A GKLS generator is the derivative of channels.** -/
lemma ep_approx {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) : ∃ (c : ℝ) (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ), 0 ≤ c ∧
    (∀ ρ, M ρᴴ = (M ρ)ᴴ) ∧ ∃ m : ℕ, ∀ t : ℝ, 0 ≤ t → ∃ K : Option (Option (Fin m)) → Matrix n n ℂ, ∑ k, (K k)ᴴ * K k = 1 ∧
      ∀ ρ, ∑ k, K k * ρ * (K k)ᴴ = (((1 + c * t ^ 2)⁻¹ : ℝ) : ℂ) • (ρ + (t : ℂ) • 𝓛 ρ + ((t ^ 2 : ℝ) : ℂ) • M ρ) := by
  obtain ⟨H, m, L, hH, h⟩ := h
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix n n ℂ, S = ∑ k, (L k)ᴴ * L k := ⟨_, rfl⟩
  have hS : Sᴴ = S := by rw [hSdef, conjTranspose_sum]; exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨G, hGdef⟩ : ∃ G : Matrix n n ℂ, G = -(Complex.I • H) - (2⁻¹ : ℂ) • S := ⟨_, rfl⟩
  have hG : Gᴴ = Complex.I • H - (2⁻¹ : ℂ) • S := by
    rw [hGdef, conjTranspose_sub, conjTranspose_neg, conjTranspose_smul, conjTranspose_smul, hH.eq, hS, show star Complex.I = -Complex.I by simp,
      show star (2⁻¹ : ℂ) = 2⁻¹ by simp]
    module
  have h𝓛 : ∀ ρ, 𝓛 ρ = G * ρ + ρ * Gᴴ + ∑ k, L k * ρ * (L k)ᴴ := fun ρ => by
    have h1 : ∑ k, dissipator (L k) ρ = ∑ k, L k * ρ * (L k)ᴴ - (2⁻¹ : ℂ) • (S * ρ + ρ * S) := by
      simp only [qs_dissipator_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hSdef]
    rw [h, h1, hG, hGdef]
    simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul]
    module
  have hGS : G + Gᴴ = -S := by rw [hG, hGdef]; module
  have hpos := posSemidef_conjTranspose_mul_self G
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Gᴴ * G).trace.re := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hcdef]; exact (Complex.nonneg_iff.1 hpos.trace_nonneg).1
  obtain ⟨R, hR, hRR⟩ := kl_exists_sqrt _ (ep_trace_sub _ hpos)
  rw [← hcdef] at hRR
  let M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulLeft ℂ G ∘ₗ LinearMap.mulRight ℂ Gᴴ + LinearMap.mulLeft ℂ R ∘ₗ LinearMap.mulRight ℂ R
  have hM : ∀ ρ, M ρ = G * ρ * Gᴴ + R * ρ * R := fun ρ => by simp [M, Matrix.mul_assoc]
  refine ⟨c, M, hc, fun ρ => ?_, m, fun t ht => ?_⟩
  · rw [hM, hM]; simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, hR, Matrix.mul_assoc]
  have h1 : 0 < 1 + c * t ^ 2 := by positivity
  let s : ℝ := √((1 + c * t ^ 2)⁻¹)
  have hs : s * s = (1 + c * t ^ 2)⁻¹ := Real.mul_self_sqrt (inv_pos.2 h1).le
  have hs2 : s * t * (s * t) = (1 + c * t ^ 2)⁻¹ * t ^ 2 := by rw [← hs]; ring
  have hs3 : s * √t * (s * √t) = (1 + c * t ^ 2)⁻¹ * t := by rw [mul_mul_mul_comm, hs, Real.mul_self_sqrt ht]
  have hw : (((1 + c * t ^ 2)⁻¹ : ℝ) : ℂ) * (1 + (c : ℂ) * (t : ℂ) ^ 2) = 1 := by
    have h2 : (1 + c * t ^ 2)⁻¹ * (1 + c * t ^ 2) = 1 := inv_mul_cancel₀ h1.ne'
    exact_mod_cast h2
  let K : Option (Option (Fin m)) → Matrix n n ℂ := fun k => match k with
    | none => (s : ℂ) • (1 + (t : ℂ) • G)
    | some none => ((s * t : ℝ) : ℂ) • R
    | some (some k) => ((s * √t : ℝ) : ℂ) • L k
  have kk : ∀ (r : ℝ) (A : Matrix n n ℂ), ((r : ℂ) • A)ᴴ * ((r : ℂ) • A) = ((r * r : ℝ) : ℂ) • (Aᴴ * A) := fun r A => by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have kr : ∀ (r : ℝ) (A ρ : Matrix n n ℂ), ((r : ℂ) • A) * ρ * ((r : ℂ) • A)ᴴ = ((r * r : ℝ) : ℂ) • (A * ρ * Aᴴ) := fun r A ρ => by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  have hK : (1 + (t : ℂ) • G)ᴴ = 1 + (t : ℂ) • Gᴴ := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  generalize (((1 + c * t ^ 2)⁻¹ : ℝ)) = v at hs hs2 hs3 hw ⊢
  refine ⟨K, ?_, fun ρ => ?_⟩
  · rw [Fintype.sum_option, Fintype.sum_option]
    simp only [K, kk]
    have h2 : (1 + (t : ℂ) • Gᴴ) * (1 + (t : ℂ) • G) = 1 + (t : ℂ) • G + ((t : ℂ) • Gᴴ + (t : ℂ) • (t : ℂ) • (Gᴴ * G)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]; module
    rw [← Finset.smul_sum, ← hSdef, hs, hs2, hs3, hR, hRR, hK, h2]
    have h3 : (t : ℂ) • G + (t : ℂ) • Gᴴ = -((t : ℂ) • S) := by rw [← smul_add, hGS, smul_neg]
    have h4 : 1 + (t : ℂ) • G + ((t : ℂ) • Gᴴ + (t : ℂ) • (t : ℂ) • (Gᴴ * G)) = 1 - (t : ℂ) • S + (t : ℂ) • (t : ℂ) • (Gᴴ * G) := by
      rw [sub_eq_add_neg, ← h3]; abel
    rw [h4]
    have h5 : (v : ℂ) • (1 - (t : ℂ) • S + (t : ℂ) • (t : ℂ) • (Gᴴ * G)) + (((v * t ^ 2 : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix n n ℂ) - Gᴴ * G) + ((v * t : ℝ) : ℂ) • S) =
        ((v : ℂ) * (1 + (c : ℂ) * (t : ℂ) ^ 2)) • (1 : Matrix n n ℂ) := by
      push_cast; module
    rw [h5, hw, one_smul]
  · rw [Fintype.sum_option, Fintype.sum_option]
    simp only [K, kr]
    rw [← Finset.smul_sum, hs, hs2, hs3, hR, hK, h𝓛, hM]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

/-! ### Blocks of a matrix on a pair of systems -/

/-- the block of a matrix on a pair of systems -/
@[expose] def epB (ρ : Matrix (n × a) (n × a) ℂ) (x y : a) : Matrix n n ℂ := .of fun i j => ρ (i, x) (j, y)

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] in
lemma epB_ext {ρ τ : Matrix (n × a) (n × a) ℂ} (h : ∀ x y, epB ρ x y = epB τ x y) : ρ = τ := by
  ext ⟨i, x⟩ ⟨j, y⟩; exact congrFun (congrFun (h x y) i) j

lemma epB_ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) (x y : a) : epB (ampl 𝓛 ρ) x y = 𝓛 (epB ρ x y) := rfl

lemma epB_left (A : Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) (x y : a) : epB ((A ⊗ₖ (1 : Matrix a a ℂ)) * ρ) x y = A * epB ρ x y := by
  ext i j; simp [epB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma epB_right (A : Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) (x y : a) : epB (ρ * (A ⊗ₖ (1 : Matrix a a ℂ))) x y = epB ρ x y * A := by
  ext i j; simp [epB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma epB_sum {κ : Type*} (s : Finset κ) (ρ : κ → Matrix (n × a) (n × a) ℂ) (x y : a) : epB (∑ k ∈ s, ρ k) x y = ∑ k ∈ s, epB (ρ k) x y := by
  ext i j; simp [epB, Matrix.sum_apply]

lemma epB_dissipator (L : Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) (x y : a) :
    epB (dissipator (L ⊗ₖ (1 : Matrix a a ℂ)) ρ) x y = dissipator L (epB ρ x y) := by
  rw [qs_dissipator_apply, qs_dissipator_apply, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, ← epB_left, ← epB_right,
    ← epB_left, ← epB_right]
  rfl

/-- `𝓛 ⊗ id` is a generator -/
lemma ep_ampl_gkls {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) : IsGKLS (ampl (a := a) 𝓛) := by
  obtain ⟨H, m, L, hH, h⟩ := h
  refine ⟨H ⊗ₖ 1, m, fun k => L k ⊗ₖ 1, ?_, fun ρ => epB_ext fun x y => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_one, hH.eq]
  · have h1 : epB (-Complex.I • ((H ⊗ₖ 1) * ρ - ρ * (H ⊗ₖ 1)) + ∑ k, dissipator (L k ⊗ₖ 1) ρ) x y =
        -Complex.I • (epB ((H ⊗ₖ 1) * ρ) x y - epB (ρ * (H ⊗ₖ 1)) x y) + epB (∑ k, dissipator (L k ⊗ₖ 1) ρ) x y := rfl
    rw [h1, epB_ampl, h, epB_left, epB_right, epB_sum]
    simp only [epB_dissipator]

lemma ep_ampl_adj {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : ∀ ρ, 𝓛 ρᴴ = (𝓛 ρ)ᴴ) (ρ : Matrix (n × a) (n × a) ℂ) : ampl 𝓛 ρᴴ = (ampl 𝓛 ρ)ᴴ := by
  refine epB_ext fun x y => ?_
  rw [epB_ampl]
  exact h (epB ρ y x)

lemma ep_traceSnd (ρ : Matrix (n × a) (n × a) ℂ) : traceSnd ρ = ∑ x, epB ρ x x := by ext i j; simp [traceSnd, epB, Matrix.sum_apply]

lemma ep_traceSnd_ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix (n × a) (n × a) ℂ) : traceSnd (ampl 𝓛 ρ) = 𝓛 (traceSnd ρ) := by
  rw [ep_traceSnd, ep_traceSnd, map_sum]; rfl

lemma ep_traceFst_apply (ρ : Matrix (n × a) (n × a) ℂ) (x y : a) : traceFst ρ x y = (epB ρ x y).trace := rfl

lemma ep_traceFst_ampl {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : ∀ ρ, (𝓛 ρ).trace = 0) (ρ : Matrix (n × a) (n × a) ℂ) : traceFst (ampl 𝓛 ρ) = 0 := by
  ext x y; rw [ep_traceFst_apply, epB_ampl, h]; rfl

lemma ep_ampl_kronecker (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix a a ℂ) : ampl 𝓛 (A ⊗ₖ B) = 𝓛 A ⊗ₖ B := by
  have h : ∀ (A : Matrix n n ℂ) x y, epB (A ⊗ₖ B) x y = B x y • A := fun A x y => by ext i j; simp [epB, mul_comm]
  refine epB_ext fun x y => ?_
  rw [epB_ampl, h, h, map_smul]

/-- a channel in Kraus form acts on the first system with the Kraus operators `K ⊗ 1` -/
lemma ep_ampl_kraus {κ : Type*} [Fintype κ] (K : κ → Matrix n n ℂ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h : ∀ ρ, ∑ k, K k * ρ * (K k)ᴴ = Φ ρ)
    (ρ : Matrix (n × a) (n × a) ℂ) : ∑ k, (K k ⊗ₖ (1 : Matrix a a ℂ)) * ρ * (K k ⊗ₖ (1 : Matrix a a ℂ))ᴴ = ampl Φ ρ := by
  refine epB_ext fun x y => ?_
  rw [epB_sum, epB_ampl, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, epB_right, epB_left]

end MemoryThermodynamics
