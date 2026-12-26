-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Identities
public import MemoryThermodynamics.Code.Stabilizer
public import MemoryThermodynamics.Main.Slope.Limit
public import MemoryThermodynamics.Main.Slope.Perm
public import MemoryThermodynamics.Main.Slope.Classical

/-!
# Theorem 3.2 (2): the slope at small error probability
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {N m : ℕ}

/-- **Theorem 3.2 (2), the slope at small error probability.** A family of states of full rank, diagonal in an eigenbasis, with error probability
`p → 0`. The code space has population `1 - O(p)`, every basis state in a triggered sector has the population `c p (1 + o(1))` with its own
`c > 0`, and the logarithms of the ratios of connected populations are `O(ln (1/p))`. A Pauli operator that triggers no check leaves the state
unchanged. Then `entProd` divided by `ln (1/p)` tends to the sum of the rates of all Pauli operators that trigger a check. This holds for all real
rates. For rates that are not negative `entProd` is the entropy production. -/
theorem slope_limit (S : Checks N m) (B : S.EigenBasis) {ι : Type*} (l : Filter ι) [l.NeBot] (p : ι → ℝ) (hp : Tendsto p l (𝓝[>] 0))
    (w : ι → (Fin N → Fin 2) → ℝ) (hw : ∀ t j, 0 < w t j) (hw1 : ∀ t, ∑ j, w t j = 1) (K : ℝ)
    (hcode : ∀ᶠ t in l, ∑ j with B.syn j ≠ 0, w t j ≤ K * p t)
    (hfirst : ∀ i α j, S.triggered i α ≠ 0 → B.syn j = S.triggered i α → ∃ c, 0 < c ∧ Tendsto (fun t => w t j / p t) l (𝓝 c))
    (hratio : ∀ i α j, ∀ᶠ t in l, |Real.log (w t (B.perm i α j) / w t j)| ≤ K * Real.log (1 / p t))
    (hzero : ∀ i α j, S.triggered i α = 0 → ∀ t, w t (B.perm i α j) = w t j) (γ : Fin N → Fin 3 → ℝ) :
    Tendsto (fun t => entProd (pauliNoise γ) (maxMixed N) (B.state (w t)) / Real.log (1 / p t)) l
      (𝓝 (∑ i, ∑ α, if S.triggered i α = 0 then 0 else γ i α)) := by
  have key : ∀ i α, Tendsto (fun t => γ i α * (relEnt (pauliAt i α * B.state (w t) * pauliAt i α) (B.state (w t)) / Real.log (1 / p t))) l
      (𝓝 (if S.triggered i α = 0 then 0 else γ i α)) := fun i α => by
    simp only [sl_relEnt]
    by_cases h : S.triggered i α = 0
    · simp [h, hzero i α _ h, tendsto_const_nhds]
    · have h1 := sl_limit (fun j => B.syn j = 0) (B.perm i α) hp w hw hw1 K hcode
        (fun j hj => hfirst i α _ h (by rw [sl_syn_perm, hj, zero_add])) (hratio i α)
      simpa [h] using h1.const_mul (γ i α)
  refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun α _ => key i α).congr fun t => ?_
  rw [pauli_identity γ _ (sl_isFullState B (w t) (hw t) (hw1 t))]
  simp only [Finset.sum_div, mul_div_assoc]

/-- **Theorem 3.2 (2), quantum against classical memory under biased noise: the limits of `slope_limit`.** This theorem only counts the rates
of the Pauli operators that trigger a check. The rates are `γ_⊥, γ_⊥, η γ_⊥` for `X, Y, Z`, with `γ_⊥ > 0`, `η ≥ 0` and `N > 0`. For a code of
distance at least two without a stabilizer of weight one every Pauli operator counts. For checks made of `Z` only that touch every qubit,
such as the repetition code on at least two bits, only `X` and `Y` count. The ratio of the two slopes is `1 + η/2`. -/
theorem slope_ratio (hN : 0 < N) (g η : ℝ) (hg : 0 < g) (hη : 0 ≤ η) :
    (∀ (S : Checks N m), S.sector 0 ≠ 0 → DistTwo (S.sector 0) → S.NoWeightOne →
      (∑ i : Fin N, ∑ α, if S.triggered i α = 0 then 0 else (![g, g, η * g] : Fin 3 → ℝ) α) = N * ((2 + η) * g)) ∧
    (∀ (S : Checks N m), (∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) → (∀ i, ∃ a, S.letters a i = 3) →
      (∑ i : Fin N, ∑ α, if S.triggered i α = 0 then 0 else (![g, g, η * g] : Fin 3 → ℝ) α) = N * (2 * g)) ∧
    N * ((2 + η) * g) / (N * (2 * g)) = 1 + η / 2 := by
  refine ⟨fun S hS hd hw => ?_, fun S hz hz' => ?_, ?_⟩
  · have h : ∀ i α, S.triggered i α ≠ 0 := fun i α => (anticommuting_check_aux S hS hd hw i α).2
    simp only [h, ite_false, Fin.sum_univ_three, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Matrix.cons_val]
    ring
  · have h0 : ∀ i, S.triggered i 0 ≠ 0 := fun i => sl_triggered_ne S hz i (hz' i) 0 (by decide)
    have h1 : ∀ i, S.triggered i 1 ≠ 0 := fun i => sl_triggered_ne S hz i (hz' i) 1 (by decide)
    simp only [Fin.sum_univ_three, h0, h1, sl_triggered_two S hz, ite_false, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Matrix.cons_val]
    ring
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp

/-- **Theorem 3.2 (2), classical memory.** For checks made of `Z` only the computational basis is an eigenbasis in the sense of `slope_limit`,
and `Z_i` maps each basis vector to a multiple of itself. -/
theorem classical_eigenBasis (S : Checks N m) (hz : ∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) :
    ∃ B : S.EigenBasis, B.U = 1 ∧ ∀ i j, B.perm i 2 j = j :=
  ⟨{  U := 1
      unitary := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
      syn := sl_syn S
      mem_sector := sl_mem_sector S hz
      perm := fun i α j => if α = 2 then j else sl_flip i j
      phase := fun i α j => pauli α.succ ((if α = 2 then j else sl_flip i j) i) (j i)
      pauli_map := sl_pauliAt_mulVec }, rfl, fun _ _ => rfl⟩

/-- **Theorem 3.2 (2), the ratio of the entropy productions** of a quantum and a classical memory on `N` qubits under the same biased Pauli
noise tends to `1 + η/2`. The rates are `γ_⊥, γ_⊥, η γ_⊥` for `X, Y, Z`, with `γ_⊥ > 0`, `η ≥ 0` and `N > 0`.
Both families fulfil the hypotheses of `slope_limit` for the same error probability. The quantum code has distance
at least two and no stabilizer of weight one. Classical means: the checks are made of `Z` only and touch every qubit, and a Pauli operator
that triggers no check leaves the state unchanged, as it does for states that are diagonal in the computational basis. -/
theorem biased_ratio {m' : ℕ} (hN : 0 < N) (g η : ℝ) (hg : 0 < g) (hη : 0 ≤ η) {ι : Type*} (l : Filter ι) [l.NeBot] (p : ι → ℝ)
    (hp : Tendsto p l (𝓝[>] 0)) (K : ℝ) (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw1 : S.NoWeightOne)
    (S' : Checks N m') (hz : ∀ a i, S'.letters a i = 0 ∨ S'.letters a i = 3) (hz' : ∀ i, ∃ a, S'.letters a i = 3) (B : S.EigenBasis)
    (B' : S'.EigenBasis) (w w' : ι → (Fin N → Fin 2) → ℝ) (hwpos : ∀ t j, 0 < w t j) (hwpos' : ∀ t j, 0 < w' t j)
    (hsum : ∀ t, ∑ j, w t j = 1) (hsum' : ∀ t, ∑ j, w' t j = 1)
    (hcode : ∀ᶠ t in l, ∑ j with B.syn j ≠ 0, w t j ≤ K * p t) (hcode' : ∀ᶠ t in l, ∑ j with B'.syn j ≠ 0, w' t j ≤ K * p t)
    (hfirst : ∀ i α j, B.syn j = S.triggered i α → ∃ c, 0 < c ∧ Tendsto (fun t => w t j / p t) l (𝓝 c))
    (hfirst' : ∀ i α j, S'.triggered i α ≠ 0 → B'.syn j = S'.triggered i α → ∃ c, 0 < c ∧ Tendsto (fun t => w' t j / p t) l (𝓝 c))
    (hratio : ∀ i α j, ∀ᶠ t in l, |Real.log (w t (B.perm i α j) / w t j)| ≤ K * Real.log (1 / p t))
    (hratio' : ∀ i α j, ∀ᶠ t in l, |Real.log (w' t (B'.perm i α j) / w' t j)| ≤ K * Real.log (1 / p t))
    (hzero' : ∀ i α j, S'.triggered i α = 0 → ∀ t, w' t (B'.perm i α j) = w' t j) :
    Tendsto (fun t => entProd (pauliNoise fun _ : Fin N => ![g, g, η * g]) (maxMixed N) (B.state (w t)) /
      entProd (pauliNoise fun _ : Fin N => ![g, g, η * g]) (maxMixed N) (B'.state (w' t))) l (𝓝 (1 + η / 2)) := by
  obtain ⟨r1, r2, r3⟩ := slope_ratio (m := m) hN g η hg hη
  obtain ⟨-, r2', -⟩ := slope_ratio (m := m') hN g η hg hη
  have h := slope_limit S B l p hp w hwpos hsum K hcode (fun i α j _ => hfirst i α j) hratio
    (fun i α _ h0 => absurd h0 (anticommuting_check_aux S hS hd hw1 i α).2) fun _ => ![g, g, η * g]
  have h' := slope_limit S' B' l p hp w' hwpos' hsum' K hcode' hfirst' hratio' hzero' fun _ => ![g, g, η * g]
  rw [r1 S hS hd hw1] at h
  rw [r2' S' hz hz'] at h'
  have hne : (N : ℝ) * (2 * g) ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') (by positivity)
  have hq := h.div h' hne
  rw [r3] at hq
  refine hq.congr' ?_
  filter_upwards [(sl_log_atTop hp).eventually_gt_atTop 0] with t ht
  exact div_div_div_cancel_right₀ ht.ne' _ _

end MemoryThermodynamics
