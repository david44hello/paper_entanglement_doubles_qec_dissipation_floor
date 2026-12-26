-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Tracing
public import MemoryThermodynamics.Main.Sectors
public import MemoryThermodynamics.Main.Davies.Reference
public import MemoryThermodynamics.Main.Davies.Checks

/-!
# Theorem 3.4: logarithmic Sobolev inequalities, reference systems, passive decay
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {n a r : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]

/-- **Theorem 3.4 (1), the trade-off with a reference system.** System `n`, reference `r`, ancilla `a`. The noise `𝓛` acts on the system and
satisfies the complete inequality with the constant `α`, the recovery `𝓔` acts on system and ancilla. `D` is the rate at which the noise changes
the mutual information between the reference and the rest. For states of full rank the entropy production of the noise, plus the sum of the trace
expressions `entProd (𝓔 k) (σE k)` of the recovery, minus `D` is at least
`2 α (2 I_c + D(ρ_Q ‖ σ))` with the coherent information `I_c = S(ρ_Q) - S(ρ_{RQ})`. The steps of the chain are listed one by one. The
`𝓔 k` are any linear maps with reference states `σE k` of full rank, and the only other assumption is that this sum is not negative in this state.
For GKLS generators with the invariant states `σE k` it is the entropy production of the recovery, and `spohn` gives the assumption. -/
theorem reference_tradeoff (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (α : ℝ) (hα : 0 < α) (hC : IsCLSI 𝓛 σ α) (τ : Matrix a a ℂ) (hτ : IsFullState τ) (τ' : Matrix (r × a) (r × a) ℂ) (hτ' : IsFullState τ')
    {κ : Type*} [Fintype κ]
    (𝓔 : κ → Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ) (σE : κ → Matrix (n × a) (n × a) ℂ) (ρ : Matrix (n × r × a) (n × r × a) ℂ)
    (hρ : IsFullState ρ) (hσE : ∀ k, IsFullState (σE k)) (hE : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) (dropRef ρ))
    (ρt : ℝ → Matrix (n × r × a) (n × r × a) ℂ) (hev : IsEvolution (ampl 𝓛) ρt)
    (h0 : ρt 0 = ρ) :
    ∃ D : ℝ, HasDerivAt (fun t => entropy (traceFst (dropAnc (ρt t))) + entropy (dropRef (ρt t)) - entropy (ρt t)) D 0 ∧
      entProd (ampl 𝓛) (σ ⊗ₖ τ) (dropRef ρ) + ∑ k, entProd (𝓔 k) (σE k) (dropRef ρ) + -D = ∑ k, entProd (𝓔 k) (σE k) (dropRef ρ) + entProd (ampl 𝓛) (σ ⊗ₖ τ') ρ ∧
      entProd (ampl 𝓛) (σ ⊗ₖ traceFst (dropAnc ρ)) (dropAnc ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ τ') ρ ∧
      2 * α * relEnt (dropAnc ρ) (σ ⊗ₖ traceFst (dropAnc ρ)) ≤ entProd (ampl 𝓛) (σ ⊗ₖ traceFst (dropAnc ρ)) (dropAnc ρ) ∧
      relEnt (dropAnc ρ) (σ ⊗ₖ traceFst (dropAnc ρ)) = mutualInfo (dropAnc ρ) + relEnt (traceSnd (dropAnc ρ)) σ ∧
      2 * (entropy (traceSnd (dropAnc ρ)) - entropy (dropAnc ρ)) ≤ mutualInfo (dropAnc ρ) ∧
      2 * α * (2 * (entropy (traceSnd (dropAnc ρ)) - entropy (dropAnc ρ)) + relEnt (traceSnd (dropAnc ρ)) σ) ≤
        entProd (ampl 𝓛) (σ ⊗ₖ τ) (dropRef ρ) + ∑ k, entProd (𝓔 k) (σE k) (dropRef ρ) + -D := by
  have h𝓛' : IsGKLS (ampl (a := r × a) 𝓛) := h𝓛.ampl
  have h𝓛a : IsGKLS (ampl (a := a) 𝓛) := h𝓛.ampl
  have hA := dv_full_dropAnc hρ
  have hF := dv_full_dropRef hρ
  have hQ := dv_full_traceSnd hA
  have e1 : dropRef (ρt 0) = dropRef ρ := by rw [h0]
  have d1 := dv_hasDerivAt_entropy h𝓛' hev (by rw [h0]; exact hρ.pos)
  have d2 := dv_hasDerivAt_entropy h𝓛a (dv_evolution_dropRef hev) (by rw [e1]; exact hF.pos)
  have d3 : HasDerivAt (fun t => entropy (traceFst (dropAnc (ρt t)))) 0 0 := by
    have h : (fun t => entropy (traceFst (dropAnc (ρt t)))) = fun _ => entropy (traceFst (dropAnc (ρt 0))) :=
      funext fun t => congrArg entropy (dv_evolution_traceFst h𝓛 (dv_evolution_dropAnc hev) t)
    rw [h]
    exact hasDerivAt_const _ _
  have hd := (d3.fun_add d2).fun_sub d1
  rw [e1, h0] at hd
  have s1 := dv_entProd_ampl h𝓛 σ hσ.pos τ hτ.pos (dropRef ρ)
  have s2 := dv_entProd_ampl h𝓛 σ hσ.pos τ' hτ'.pos ρ
  rw [dv_traceSnd_dropRef] at s1
  have c1 := dv_entProd_dropAnc_le 𝓛 h𝓛 σ hσ hinv τ' hτ' ρ hρ
  have c2 := dv_clsi hσ hC (dropAnc ρ) hA
  have c3 := dv_relEnt_prod σ hσ.pos (dropAnc ρ) (dv_full_traceFst hA).pos
  have c4 := dv_coherent_le (dropAnc ρ) hA
  refine ⟨_, hd, by rw [s1, s2]; ring, c1, c2, c3, c4, ?_⟩
  have c5 : 2 * α * (2 * (entropy (traceSnd (dropAnc ρ)) - entropy (dropAnc ρ)) + relEnt (traceSnd (dropAnc ρ)) σ) ≤
      2 * α * relEnt (dropAnc ρ) (σ ⊗ₖ traceFst (dropAnc ρ)) := by
    rw [c3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Theorem 3.4 (2), the floor from the ordinary inequality,** for a stabilizer Hamiltonian, every set `A` of its checks and every
state of full rank. The noise is any GKLS generator that leaves the Gibbs state invariant, so in particular a Davies generator. The
entropy production of the noise, plus the sum of the trace expressions `entProd (𝓔 k) (σE k)` of the recovery, is at least the entropy production of
the noise on the reduced state, this is at least `2 α D(ρ_Q ‖ ρ_th)`, and the relative entropy is at least the divergence of the outcomes of the
checks. The `𝓔 k` are any linear maps with reference states `σE k` of full rank, and the only other assumption is that this sum is not negative
in this state. For GKLS generators with the invariant states `σE k` it is the entropy production of the recovery, and `spohn` gives the assumption. -/
theorem check_floor {N m : ℕ} (S : Checks N m) (J : Fin m → ℝ) (β : ℝ) (𝓛 : Op N →ₗ[ℂ] Op N) (h𝓛 : IsGKLS 𝓛)
    (hinv : 𝓛 (gibbs β (S.hamiltonian J)) = 0) (α : ℝ) (hα : 0 < α) (hM : IsMLSI 𝓛 (gibbs β (S.hamiltonian J)) α) (τ : Matrix a a ℂ)
    (hτ : IsFullState τ) {κ : Type*} [Fintype κ]
    (𝓔 : κ → Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ →ₗ[ℂ] Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ)
    (σE : κ → Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ) (ρ : Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ) (hρ : IsFullState ρ)
    (hσE : ∀ k, IsFullState (σE k)) (hE : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) ρ) (A : Finset (Fin m)) :
    entProd 𝓛 (gibbs β (S.hamiltonian J)) (traceSnd ρ) ≤ entProd (ampl 𝓛) (gibbs β (S.hamiltonian J) ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ ∧
    2 * α * relEnt (traceSnd ρ) (gibbs β (S.hamiltonian J)) ≤ entProd 𝓛 (gibbs β (S.hamiltonian J)) (traceSnd ρ) ∧
    klDivergence (S.outcomes (traceSnd ρ) A) (S.outcomes (gibbs β (S.hamiltonian J)) A) ≤ relEnt (traceSnd ρ) (gibbs β (S.hamiltonian J)) := by
  have : Nonempty (Fin N → Fin 2) := inferInstance
  have hσ := (dv_gibbs_full β _ (dv_hamiltonian_isHermitian S J)).1
  have hQ := dv_full_traceSnd hρ
  obtain ⟨-, -, h1, -⟩ := ancilla_tracing 𝓛 h𝓛 _ hσ hinv τ hτ 𝓔 σE ρ hρ hσE hE
  exact ⟨by linarith, hM _ hQ, dv_kl_outcomes_le S A _ _ hQ.pos hσ.pos⟩

/-- **Theorem 3.4 (3), a decoupled spectator.** For states of full rank a spectator in its equilibrium state changes neither `entProd` nor the
relative entropy. That `σ` is invariant under `𝓛` is not needed. If it is, `entProd` is the entropy production. -/
theorem spectator_invariance (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ)
    (𝓚 : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) (h𝓚 : IsGKLS 𝓚) (τ : Matrix a a ℂ) (hτ : IsFullState τ) (hinv : 𝓚 τ = 0) (ρ : Matrix n n ℂ)
    (hρ : IsFullState ρ) :
    entProd (ampl 𝓛 + amplSnd 𝓚) (σ ⊗ₖ τ) (ρ ⊗ₖ τ) = entProd 𝓛 σ ρ ∧ relEnt (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = relEnt ρ σ := by
  have h1 : matLog (ρ ⊗ₖ τ) - matLog (σ ⊗ₖ τ) = (matLog ρ - matLog σ) ⊗ₖ (1 : Matrix a a ℂ) := by
    rw [matLog_kronecker ρ τ hρ.pos hτ.pos, matLog_kronecker σ τ hσ.pos hτ.pos, add_sub_add_right_eq_sub]
    ext x y
    simp only [Matrix.sub_apply, kroneckerMap_apply, sub_mul]
  constructor
  · rw [entProd, entProd, h1, LinearMap.add_apply, dv_ampl_kronecker, dv_amplSnd_kronecker, hinv, kronecker_zero, add_zero, ← mul_kronecker_mul,
      trace_kronecker, Matrix.mul_one, hτ.trace_one, mul_one]
  · rw [relEnt, relEnt, h1, ← mul_kronecker_mul, trace_kronecker, Matrix.mul_one, hτ.trace_one, mul_one]

/-- **Theorem 3.4 (3), passive decay.** Without recovery, with a Hamiltonian that commutes with the invariant state and any initial state (pure,
rank-deficient, or full rank): if `𝓛` satisfies the ordinary inequality with the constant `α`, the evolved state remains a state and its relative
entropy to `σ` is at most its initial value times `e^{-2αt}` (full rank is also preserved when the initial state has full rank). This is a decay if
`α > 0`. If the invariant state is a Gibbs state of `H₀` with `β ≥ 0`, the initial value is at most `ln dim + 2 β h` for every bound `h` of `‖H₀‖`. -/
theorem passive_decay (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (hHσ : H * σ = σ * H) (α : ℝ) (hM : IsMLSI 𝓛 σ α) (ρ : ℝ → Matrix n n ℂ)
    (hev : IsEvolution (commutator H + 𝓛) ρ) (h0 : IsState (ρ 0)) :
    (∀ t, 0 ≤ t → IsState (ρ t) ∧ relEnt (ρ t) σ ≤ relEnt (ρ 0) σ * Real.exp (-(2 * α * t))) ∧
    (IsFullState (ρ 0) → ∀ t, 0 ≤ t → IsFullState (ρ t)) ∧
    ∀ (β h : ℝ) (H₀ : Matrix n n ℂ), 0 ≤ β → H₀.IsHermitian → ((h : ℂ) • 1 - H₀).PosSemidef → ((h : ℂ) • 1 + H₀).PosSemidef → σ = gibbs β H₀ →
      relEnt (ρ 0) σ ≤ Real.log (Fintype.card n) + 2 * β * h := by
  refine ⟨dv_decay_state h𝓛 hσ hinv hH hHσ α hM hev h0, fun hf => dv_evolution_full (dv_isGKLS_add h𝓛 hH) hev hf, ?_⟩
  rintro β h H₀ hβ hH₀ h1 h2 rfl
  exact dv_relEnt_gibbs_le β h H₀ hβ hH₀ h1 h2 _ h0

/-- coherent-information decay for an initial state of full rank -/
lemma passive_decay_coherent_full {k : ℕ} (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ)
    (hinv : 𝓛 σ = 0) (H : Matrix n n ℂ) (hH : H.IsHermitian) (hHσ : H * σ = σ * H) (α : ℝ) (hC : IsCLSI 𝓛 σ α)
    (ρ : ℝ → Matrix (n × Fin k) (n × Fin k) ℂ) (hev : IsEvolution (ampl (commutator H + 𝓛)) ρ) (h0 : IsFullState (ρ 0))
    (t : ℝ) (ht : 0 ≤ t) :
    entropy (traceSnd (ρ t)) - entropy (ρ t) ≤ relEnt (ρ 0) (σ ⊗ₖ traceFst (ρ 0)) / 2 * Real.exp (-(2 * α * t)) := by
  have hR := dv_full_traceFst h0
  have hσR := dv_full_kronecker hσ hR
  have hG := dv_isGKLS_add h𝓛 hH
  have hinv' : ampl 𝓛 (σ ⊗ₖ traceFst (ρ 0)) = 0 := by rw [dv_ampl_kronecker, hinv, zero_kronecker]
  have hH' : (H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)).IsHermitian := by rw [IsHermitian, conjTranspose_kronecker, hH.eq, conjTranspose_one]
  have hHσ' : H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) * (σ ⊗ₖ traceFst (ρ 0)) = σ ⊗ₖ traceFst (ρ 0) * H ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hHσ, Matrix.one_mul, Matrix.mul_one]
  have hfst := dv_evolution_traceFst hG hev
  obtain ⟨h1, h2⟩ := dv_decay h𝓛.ampl hσR hinv' hH' hHσ' α (by rwa [← dv_ampl_commutator]) h0
    (fun s _ hs => by rw [← hfst s]; exact hC k (ρ s) hs) t ht
  have h2' : relEnt (ρ t) (σ ⊗ₖ traceFst (ρ t)) ≤ relEnt (ρ 0) (σ ⊗ₖ traceFst (ρ 0)) * Real.exp (-(2 * α * t)) := by
    rwa [hfst t]
  rw [dv_relEnt_prod σ hσ.pos (ρ t) (dv_full_traceFst h1).pos] at h2'
  have h3 := dv_coherent_le (ρ t) h1
  have hQ := dv_full_traceSnd h1
  have h4 := relEnt_nonneg (traceSnd (ρ t)) σ hQ.pos.posSemidef hσ.pos (by rw [hQ.trace_one, hσ.trace_one])
  linarith

/-- **Theorem 3.4 (3), decay of the coherent information** `I_c = S(ρ_Q) - S(ρ_{RQ})` under the complete inequality with the constant `α > 0`
and a Hamiltonian that commutes with the invariant state. With `D₀ = D(ρ_{RQ}(0) ‖ σ ⊗ ρ_R(0))`:
for any initial joint state (pure, rank-deficient, or full rank) it is at most `D₀ / 2 · e^{-2αt}`, and it can stay above a threshold `I₀ > 0`
only until `ln (D₀ / (2 I₀)) / (2 α)`. -/
theorem passive_decay_coherent {k : ℕ} (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ)
    (hinv : 𝓛 σ = 0) (H : Matrix n n ℂ) (hH : H.IsHermitian) (hHσ : H * σ = σ * H) (α : ℝ) (hα : 0 < α) (hC : IsCLSI 𝓛 σ α)
    (ρ : ℝ → Matrix (n × Fin k) (n × Fin k) ℂ) (hev : IsEvolution (ampl (commutator H + 𝓛)) ρ) (h0 : IsState (ρ 0)) (D₀ : ℝ)
    (hD : D₀ = relEnt (ρ 0) (σ ⊗ₖ traceFst (ρ 0))) :
    ∀ t, 0 ≤ t → entropy (traceSnd (ρ t)) - entropy (ρ t) ≤ D₀ / 2 * Real.exp (-(2 * α * t)) ∧
      ∀ I₀ : ℝ, 0 < I₀ → I₀ ≤ entropy (traceSnd (ρ t)) - entropy (ρ t) → t ≤ Real.log (D₀ / (2 * I₀)) / (2 * α) := by
  intro t ht
  have hne : Nonempty (Fin k) := (dv_nonempty (ρ 0) h0.trace_one).map Prod.snd
  have hkpos : (0 : ℝ) < k := by
    have hcard : 0 < Fintype.card (Fin k) := Fintype.card_pos
    rw [Fintype.card_fin] at hcard
    exact_mod_cast hcard
  let τ : Matrix (Fin k) (Fin k) ℂ := (((k : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
  have hτ : IsFullState τ := by
    refine ⟨(PosDef.one (R := ℂ) (n := Fin k)).smul (by exact_mod_cast inv_pos.2 hkpos), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast inv_mul_cancel₀ hkpos.ne'
  let ω₀ : Matrix (n × Fin k) (n × Fin k) ℂ := σ ⊗ₖ τ
  have hω₀ : IsFullState ω₀ := dv_full_kronecker hσ hτ
  have hG := dv_isGKLS_add h𝓛 hH
  have hinv_G : (commutator H + 𝓛) σ = 0 := by
    rw [LinearMap.add_apply, hinv, dv_commutator_apply, hHσ, sub_self, smul_zero, add_zero]
  have hinv_ω : ampl (commutator H + 𝓛) ω₀ = 0 := by rw [dv_ampl_kronecker, hinv_G, zero_kronecker]
  have hHρ : ∀ s, (ρ s).IsHermitian := dv_evolution_hermitian hG.ampl hev h0.pos.isHermitian
  let ρe : ℝ → ℝ → Matrix (n × Fin k) (n × Fin k) ℂ := fun ε s => ((1 - ε : ℝ) : ℂ) • ρ s + (ε : ℂ) • ω₀
  have hHρe : ∀ s ε, (ρe ε s).IsHermitian := fun s ε =>
    ((hHρ s).smul (by simp [IsSelfAdjoint])).add (hω₀.pos.isHermitian.smul (by simp [IsSelfAdjoint]))
  have htraceSnd_H : ∀ A : Matrix (n × Fin k) (n × Fin k) ℂ, A.IsHermitian → (traceSnd A).IsHermitian := fun A hA => by
    ext i j
    simp only [conjTranspose_apply, traceSnd, of_apply, star_sum]
    exact Finset.sum_congr rfl fun x _ => hA.apply (i, x) (j, x)
  have htraceFst_H : ∀ A : Matrix (n × Fin k) (n × Fin k) ℂ, A.IsHermitian → (traceFst A).IsHermitian := fun A hA => by
    ext x y
    simp only [conjTranspose_apply, traceFst, of_apply, star_sum]
    exact Finset.sum_congr rfl fun i _ => hA.apply (i, x) (i, y)
  have hlim : ∀ s x y, Tendsto (fun ε : ℝ => ρe ε s x y) (𝓝[>] 0) (𝓝 (ρ s x y)) := fun s x y => by
    have hc : Continuous fun ε : ℝ => ρe ε s x y := by
      simp only [ρe, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [ρe] using h1
  have hlim_snd : ∀ s i j, Tendsto (fun ε : ℝ => traceSnd (ρe ε s) i j) (𝓝[>] 0) (𝓝 (traceSnd (ρ s) i j)) := fun s i j => by
    simp only [traceSnd, of_apply]
    exact tendsto_finsetSum _ fun x _ => hlim s (i, x) (j, x)
  have hlim_fst : ∀ s x y, Tendsto (fun ε : ℝ => traceFst (ρe ε s) x y) (𝓝[>] 0) (𝓝 (traceFst (ρ s) x y)) := fun s x y => by
    simp only [traceFst, of_apply]
    exact tendsto_finsetSum _ fun i _ => hlim s (i, x) (i, y)
  have hLHS : Tendsto (fun ε : ℝ => entropy (traceSnd (ρe ε t)) - entropy (ρe ε t)) (𝓝[>] 0)
      (𝓝 (entropy (traceSnd (ρ t)) - entropy (ρ t))) :=
    (entropy_tendsto (𝓝[>] 0) (fun ε => traceSnd (ρe ε t)) (traceSnd (ρ t))
        (fun ε => htraceSnd_H _ (hHρe t ε)) (hlim_snd t)).sub
      (entropy_tendsto (𝓝[>] 0) (fun ε => ρe ε t) (ρ t) (hHρe t) (hlim t))
  have hD0_eq : ∀ (A : Matrix (n × Fin k) (n × Fin k) ℂ), A.PosSemidef →
      relEnt A (σ ⊗ₖ traceFst A) = entropy (traceFst A) - entropy A - (traceSnd A * matLog σ).trace.re := fun A hA => by
    rw [dv_relEnt_prod_semidef σ hσ.pos A hA, mutualInfo, relEnt_eq]
    ring
  have hRHS_lim : Tendsto (fun ε : ℝ => (entropy (traceFst (ρe ε 0)) - entropy (ρe ε 0) - (traceSnd (ρe ε 0) * matLog σ).trace.re) / 2 *
      Real.exp (-(2 * α * t))) (𝓝[>] 0) (𝓝 (D₀ / 2 * Real.exp (-(2 * α * t)))) := by
    rw [hD, hD0_eq (ρ 0) h0.pos]
    have h1 := entropy_tendsto (𝓝[>] 0) (fun ε => traceFst (ρe ε 0)) (traceFst (ρ 0))
      (fun ε => htraceFst_H _ (hHρe 0 ε)) (hlim_fst 0)
    have h2 := entropy_tendsto (𝓝[>] 0) (fun ε => ρe ε 0) (ρ 0) (hHρe 0) (hlim 0)
    have h3 : Tendsto (fun ε : ℝ => (traceSnd (ρe ε 0) * matLog σ).trace.re) (𝓝[>] 0) (𝓝 ((traceSnd (ρ 0) * matLog σ).trace.re)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
        Complex.continuous_re.continuousAt.tendsto.comp ((hlim_snd 0 x y).mul_const _)
    exact (((h1.sub h2).sub h3).div_const 2).mul_const _
  have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have h5 : entropy (traceSnd (ρ t)) - entropy (ρ t) ≤ D₀ / 2 * Real.exp (-(2 * α * t)) := by
    refine le_of_tendsto_of_tendsto hLHS hRHS_lim (Filter.eventually_of_mem hmem fun ε hε => ?_)
    have hf := dv_full_mix h0 hω₀ hε.1 hε.2
    have hdec := passive_decay_coherent_full 𝓛 h𝓛 σ hσ hinv H hH hHσ α hC (ρe ε) (dv_evolution_mix hev hinv_ω ε) hf t ht
    rwa [hD0_eq (ρe ε 0) hf.pos.posSemidef] at hdec
  refine ⟨h5, fun I₀ hI h6 => ?_⟩
  have h7 := h6.trans h5
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α)]
  have h8 : Real.exp (2 * α * t) ≤ D₀ / (2 * I₀) := by
    rw [le_div_iff₀ (by positivity)]
    have h9 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (2 * α * t)).le
    rw [mul_assoc (D₀ / 2), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h9
    linarith
  have h9 := Real.log_le_log (Real.exp_pos _) h8
  rw [Real.log_exp] at h9
  linarith

/-- **Theorem 3.5 (2), the floor under depolarizing noise with recovery and ancillas,** for the entropy production of the noise plus the sum of the
trace expressions `entProd (𝓔 k) (σE k) ρ` of the recovery, for every state of full rank, `N > 0` and `γ ≥ 0`. `c i α` is a check that
anticommutes with `σ_i^α`. With `N = d²` this is the hypothesis `hX` of `lifetime_scaling`.
The `𝓔 k` are any linear maps with reference states `σE k` of full rank, and the only other assumption is that this sum is not negative in this
state. For GKLS generators with the invariant states `σE k` it is the entropy production of the recovery, and `spohn` gives the assumption. -/
theorem total_depolarizing_floor {N m : ℕ} (S : Checks N m) (c : Fin N → Fin 3 → Fin m)
    (hc : ∀ i α, pauliAt i α * S.check (c i α) = -(S.check (c i α) * pauliAt i α)) (τ : Matrix a a ℂ) (hτ : IsFullState τ) {κ : Type*}
    [Fintype κ] (𝓔 : κ → Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ →ₗ[ℂ] Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ)
    (σE : κ → Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ) (ρ : Matrix ((Fin N → Fin 2) × a) ((Fin N → Fin 2) × a) ℂ) (hρ : IsFullState ρ)
    (hσE : ∀ k, IsFullState (σE k)) (hE : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) ρ) (hN : 0 < N) (γ p : ℝ) (hγ : 0 ≤ γ) (hp : p = (∑ i, ∑ α, S.defect (traceSnd ρ) (c i α)) / (3 * N)) :
    3 / 4 * N * γ * checkCost p ≤ entProd (ampl (pauliNoise fun _ _ => γ / 4)) (maxMixed N ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ := by
  have hγ' : ∀ (_ : Fin N) (_ : Fin 3), 0 ≤ γ / 4 := fun _ _ => by positivity
  obtain ⟨h𝓛, hσ, hinv⟩ := pauliNoise_thermal (fun (_ : Fin N) (_ : Fin 3) => γ / 4) hγ'
  obtain ⟨-, h1, h2, -⟩ := ancilla_tracing _ h𝓛 _ hσ hinv τ hτ 𝓔 σE ρ hρ hσE hE
  exact (((binary_check_bound S c hc (traceSnd ρ) (dv_full_traceSnd hρ)).2.2 γ p hN hγ hp).trans h2).trans h1

end MemoryThermodynamics
