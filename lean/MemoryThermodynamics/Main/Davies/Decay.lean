-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Tracing
public import MemoryThermodynamics.Main.Davies.Positivity
public import MemoryThermodynamics.Main.Davies.ArakiLieb

/-!
# Exponential decay of the relative entropy, and the bound at the start

The logarithmic Sobolev inequality is asked for along the evolution only, so that the complete inequality can use the same lemma.
-/

public section

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-! ## The Hamiltonian part -/

lemma dv_commutator_apply (H ρ : Matrix n n ℂ) : commutator H ρ = -Complex.I • (H * ρ - ρ * H) := by
  simp [commutator]

lemma dv_commute_matLog {H σ : Matrix n n ℂ} (h : H * σ = σ * H) : H * matLog σ = matLog σ * H := by
  have h1 : Commute σ H := h.symm
  exact (h1.cfc_real Real.log).eq.symm

lemma dv_isGKLS_add {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {H : Matrix n n ℂ} (hH : H.IsHermitian) : IsGKLS (commutator H + 𝓛) := by
  obtain ⟨H', m, L, hH', h⟩ := h𝓛
  refine ⟨H + H', m, L, hH.add hH', fun ρ => ?_⟩
  rw [LinearMap.add_apply, h, dv_commutator_apply, Matrix.add_mul, Matrix.mul_add]
  module

/-- a Hamiltonian that commutes with the reference does not contribute to the entropy production -/
lemma dv_entProd_commutator (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (H σ ρ : Matrix n n ℂ) (hH : H * σ = σ * H) :
    entProd (commutator H + 𝓛) σ ρ = entProd 𝓛 σ ρ := by
  have h1 : (H * ρ * matLog ρ).trace = (ρ * H * matLog ρ).trace := by
    rw [Matrix.mul_assoc, dv_commute_matLog (H := ρ) (σ := ρ) rfl, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : (H * ρ * matLog σ).trace = (ρ * H * matLog σ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← dv_commute_matLog hH, Matrix.mul_assoc]
  have h3 : (commutator H ρ * (matLog ρ - matLog σ)).trace = 0 := by
    rw [dv_commutator_apply]
    simp only [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, h1, h2, sub_self, smul_zero]
  rw [entProd, entProd, LinearMap.add_apply, Matrix.add_mul, Matrix.trace_add, h3, zero_add]

/-- **exponential decay** -/
theorem dv_decay {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {σ : Matrix n n ℂ} (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hHσ : H * σ = σ * H) (α : ℝ) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution (commutator H + 𝓛) ρ)
    (h0 : IsFullState (ρ 0)) (hM : ∀ t, 0 ≤ t → IsFullState (ρ t) → 2 * α * relEnt (ρ t) σ ≤ entProd 𝓛 σ (ρ t)) (t : ℝ) (ht : 0 ≤ t) :
    IsFullState (ρ t) ∧ relEnt (ρ t) σ ≤ relEnt (ρ 0) σ * Real.exp (-(2 * α * t)) := by
  have hG := dv_isGKLS_add h𝓛 hH
  have hinv' : (commutator H + 𝓛) σ = 0 := by rw [LinearMap.add_apply, hinv, dv_commutator_apply, hHσ, sub_self, smul_zero, add_zero]
  have hF : ∀ s, 0 ≤ s → IsFullState (ρ s) := dv_evolution_full hG hev h0
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun u => relEnt (ρ u) σ) (-entProd 𝓛 σ (ρ s)) s := by
    intro s hs
    have h1 := (spohn _ hG σ hσ hinv' (fun u => ρ (s + u)) (dv_evolution_shift hev s) (by simpa using hF s hs)).2
    simp only [add_zero] at h1
    rw [dv_entProd_commutator 𝓛 H σ (ρ s) hHσ] at h1
    have h2 : HasDerivAt (fun u => relEnt (ρ (s + u)) σ) (-entProd 𝓛 σ (ρ s)) (s - s) := by rwa [sub_self]
    have h3 := h2.comp_sub_const s s
    simpa using h3
  refine ⟨hF t ht, ?_⟩
  have hg : ∀ s, 0 ≤ s → HasDerivAt (fun u => relEnt (ρ u) σ * Real.exp (2 * α * u))
      (-entProd 𝓛 σ (ρ s) * Real.exp (2 * α * s) + relEnt (ρ s) σ * (Real.exp (2 * α * s) * (2 * α))) s := by
    intro s hs
    refine (hd s hs).fun_mul ?_
    have h1 : HasDerivAt (fun u : ℝ => 2 * α * u) (2 * α) s := by simpa using (hasDerivAt_id s).const_mul (2 * α)
    exact h1.exp
  have hanti : AntitoneOn (fun u => relEnt (ρ u) σ * Real.exp (2 * α * u)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have h1 := hM s (interior_subset hs) (hF s (interior_subset hs))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * α * s)).le
    linarith
  have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-! ## The Gibbs state -/

/-- the Gibbs state in the eigenbasis of the Hamiltonian -/
lemma dv_gibbs_diag (β : ℝ) (H W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (d : n → ℝ) (h : H = W * diagonal (fun i => (d i : ℂ)) * Wᴴ) :
    gibbs β H = ((∑ i, Real.exp (-β * d i) : ℝ) : ℂ)⁻¹ • (W * diagonal (fun i => ((Real.exp (-β * d i) : ℝ) : ℂ)) * Wᴴ) := by
  rw [gibbs, h, eb_cfc_diag _ W hW, eb_trace_diag W hW, Complex.ofReal_sum]

/-- the Gibbs state is a state of full rank, and its logarithm is `-β H - ln Z` with `Z = Σ e^{-β λ}` -/
lemma dv_gibbs_full [Nonempty n] (β : ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    IsFullState (gibbs β H) ∧ matLog (gibbs β H) = -((Real.log (∑ i, Real.exp (-β * hH.eigenvalues i)) : ℝ) : ℂ) • 1 + -(β : ℂ) • H := by
  obtain ⟨W, hW, h⟩ := eb_exists_diag H hH
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hZ : 0 < ∑ i, Real.exp (-β * hH.eigenvalues i) := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hP : (W * diagonal (fun i => ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) * Wᴴ).PosDef := by
    have hU : IsUnit W := IsUnit.of_mul_eq_one Wᴴ hW'
    refine hU.posDef_star_right_conjugate_iff.2 (PosDef.diagonal fun i => ?_)
    exact_mod_cast Real.exp_pos _
  rw [dv_gibbs_diag β H W hW _ h]
  refine ⟨⟨hP.smul (by exact_mod_cast inv_pos.2 hZ), ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, eb_trace_diag W hW, ← Complex.ofReal_sum, smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast hZ.ne')]
  · have h1 := matLog_smul _ (inv_pos.2 hZ) _ hP
    rw [Complex.ofReal_inv] at h1
    rw [h1, Real.log_inv, eb_matLog_diag W hW]
    simp only [Real.log_exp]
    congr 1
    · push_cast
      rfl
    · conv_rhs => rw [h]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3
      ext i
      simp

omit [DecidableEq n] in
/-- the expectation value of a Hermitian matrix that is bounded by `h` -/
lemma dv_trace_le (h : ℝ) (H : Matrix n n ℂ) [DecidableEq n] (hH : ((h : ℂ) • 1 - H).PosSemidef) (ρ : Matrix n n ℂ) (hρ : IsState ρ) :
    (ρ * H).trace.re ≤ h := by
  obtain ⟨A, hA, hAA⟩ := kl_exists_sqrt ρ hρ.pos
  have h1 : (A * ((h : ℂ) • 1 - H) * Aᴴ).PosSemidef := hH.mul_mul_conjTranspose_same A
  have h2 := (Complex.nonneg_iff.1 h1.trace_nonneg).1
  have h3 : (A * ((h : ℂ) • 1 - H) * Aᴴ).trace = (h : ℂ) - (ρ * H).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, hAA, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      hρ.trace_one, smul_eq_mul, mul_one]
  rw [h3, Complex.sub_re, Complex.ofReal_re] at h2
  linarith

/-- the relative entropy to a Gibbs state is at most `ln dim + 2 β h` -/
lemma dv_relEnt_gibbs_le (β h : ℝ) (H : Matrix n n ℂ) (hβ : 0 ≤ β) (hH : H.IsHermitian) (h1 : ((h : ℂ) • 1 - H).PosSemidef)
    (h2 : ((h : ℂ) • 1 + H).PosSemidef) (ρ : Matrix n n ℂ) (hρ : IsState ρ) : relEnt ρ (gibbs β H) ≤ Real.log (Fintype.card n) + 2 * β * h := by
  have hne := dv_nonempty ρ hρ.trace_one
  have hE := dv_trace_le h H h1 ρ hρ
  -- the eigenvalues are at least `-h`
  have hev : ∀ i, -h ≤ hH.eigenvalues i := by
    intro i
    obtain ⟨W, hW, e⟩ := eb_exists_diag H hH
    have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
    have h3 : (Wᴴ * ((h : ℂ) • 1 + H) * W).PosSemidef := h2.conjTranspose_mul_mul_same W
    have h4 : Wᴴ * ((h : ℂ) • 1 + H) * W = diagonal fun i => ((h + hH.eigenvalues i : ℝ) : ℂ) := by
      have h5 : Wᴴ * H * W = diagonal fun i => (hH.eigenvalues i : ℂ) := by
        conv_lhs => rw [e]
        calc Wᴴ * (W * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Wᴴ) * W = Wᴴ * W * diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Wᴴ * W) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_add, Matrix.add_mul, h5, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW, smul_one_eq_diagonal, diagonal_add]
      congr 1
      ext i
      simp
    rw [h4] at h3
    have h6 := h3.diag_nonneg (i := i)
    rw [diagonal_apply_eq] at h6
    have h7 : 0 ≤ h + hH.eigenvalues i := by exact_mod_cast h6
    linarith
  have hZ : 0 < ∑ i, Real.exp (-β * hH.eigenvalues i) := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ1 : ∑ i, Real.exp (-β * hH.eigenvalues i) ≤ Fintype.card n * Real.exp (β * h) := by
    calc ∑ i, Real.exp (-β * hH.eigenvalues i) ≤ ∑ _i : n, Real.exp (β * h) := by
          refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left (hev i) hβ
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hZ2 := Real.log_le_log hZ hZ1
  rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at hZ2
  rw [relEnt_eq, (dv_gibbs_full β H hH).2, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.mul_one, hρ.trace_one]
  have h8 : (-((Real.log (∑ i, Real.exp (-β * hH.eigenvalues i)) : ℝ) : ℂ) • (1 : ℂ) + -(β : ℂ) • (ρ * H).trace).re =
      -Real.log (∑ i, Real.exp (-β * hH.eigenvalues i)) - β * (ρ * H).trace.re := by
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.neg_re, neg_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  rw [h8]
  have h9 := entropy_nonneg ρ hρ
  have h10 := mul_le_mul_of_nonneg_left hE hβ
  linarith

end MemoryThermodynamics
