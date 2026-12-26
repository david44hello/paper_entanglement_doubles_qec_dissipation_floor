-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic
public import MemoryThermodynamics.Code.Stabilizer
public import MemoryThermodynamics.Main.IndependentChecks.Probability
public import MemoryThermodynamics.Main.IndependentChecks.Gibbs

/-!
# Theorem 3.4 (2): independent checks in the Gibbs state
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

/-- **Theorem 3.4 (2), independent checks.** The outcomes of independent checks are independent in the Gibbs state, with the defect
probabilities `1 / (1 + e^{2βJ_a})`, and for states of full rank the divergence is at least the sum of the binary ones. For
equal couplings on `A` this is at least `|A|` times the binary divergence of the mean defect probability. -/
theorem check_floor_independent {N m : ℕ} (S : Checks N m) (hS : S.Independent) (J : Fin m → ℝ) (β : ℝ) (ρ : Op N) (hρ : IsFullState ρ)
    (A : Finset (Fin m)) :
    (∀ a, S.defect (gibbs β (S.hamiltonian J)) a = 1 / (1 + Real.exp (2 * β * J a))) ∧
    (∀ t, S.outcomes (gibbs β (S.hamiltonian J)) A t =
      ∏ a : A, if t a = 0 then 1 - 1 / (1 + Real.exp (2 * β * J a)) else 1 / (1 + Real.exp (2 * β * J a))) ∧
    ∑ a ∈ A, binaryKL (S.defect ρ a) (1 / (1 + Real.exp (2 * β * J a))) ≤
      klDivergence (S.outcomes ρ A) (S.outcomes (gibbs β (S.hamiltonian J)) A) ∧
    ∀ J₀ : ℝ, (∀ a ∈ A, J a = J₀) → A.Nonempty →
      A.card * binaryKL ((∑ a ∈ A, S.defect ρ a) / A.card) (1 / (1 + Real.exp (2 * β * J₀))) ≤
        ∑ a ∈ A, binaryKL (S.defect ρ a) (1 / (1 + Real.exp (2 * β * J a))) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  set q : Fin m → ℝ := fun a => 1 / (1 + Real.exp (2 * β * J a)) with hq
  have hq01 : ∀ a, 0 < q a ∧ q a < 1 := by
    intro a
    have h := Real.exp_pos (2 * β * J a)
    exact ⟨by simp only [hq]; positivity, by simp only [hq]; rw [div_lt_one (by positivity)]; linarith⟩
  have hpop : ∀ s, S.pop (gibbs β (S.hamiltonian J)) s = ∏ a, if s a = 0 then 1 - q a else q a := S.ic_pop_gibbs hS J β
  have hv : ∀ a, (if (0 : ZMod 2) = 0 then 1 - q a else q a) + (if (1 : ZMod 2) = 0 then 1 - q a else q a) = 1 := by
    intro a
    rw [ite_eq_left rfl, ite_eq_right h10, sub_add_cancel]
  have hout : ∀ t, S.outcomes (gibbs β (S.hamiltonian J)) A t = ∏ a : A, if t a = 0 then 1 - q a else q a := by
    intro t
    simp only [Checks.outcomes, hpop]
    exact ic_marginal_prod (fun a b => if b = 0 then 1 - q a else q a) hv A t
  have hpos := S.ic_pop_nonneg ρ hρ.pos.posSemidef
  have hdef : ∀ a, S.defect ρ a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a
    have h1 : ∑ s, S.pop ρ s = 1 := by rw [S.ic_sum_pop, hρ.trace_one, Complex.one_re]
    rw [S.ic_defect_eq]
    constructor
    · refine Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact hpos s
      · exact le_rfl
    · rw [← h1]
      refine Finset.sum_le_sum fun s _ => ?_
      split_ifs
      · exact le_rfl
      · exact hpos s
  refine ⟨fun a => ?_, hout, ?_, fun J₀ hJ hA => ?_⟩
  · rw [S.ic_defect_eq]
    simp only [hpop]
    rw [ic_marginal_prod_one (fun a b => if b = 0 then 1 - q a else q a) hv a 1, ite_eq_right h10]
  · rw [funext hout, ← Finset.sum_coe_sort A]
    refine ic_superadditive (S.outcomes ρ A) (fun t => ?_) ?_ (fun a : A => S.defect ρ a) (fun a : A => q a) (fun a => ?_) fun a => hq01 a
    · refine Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact hpos s
      · exact le_rfl
    · have h := S.ic_sum_outcomes ρ A fun _ => 1
      simp only [one_mul] at h
      rw [h, S.ic_sum_pop, hρ.trace_one, Complex.one_re]
    · have h := S.ic_sum_outcomes ρ A fun t => if t a = 1 then 1 else 0
      simp only [ite_mul, one_mul, zero_mul] at h
      rw [h, S.ic_defect_eq]
  · have h : ∀ a ∈ A, binaryKL (S.defect ρ a) (q a) = binaryKL (S.defect ρ a) (1 / (1 + Real.exp (2 * β * J₀))) := by
      intro a ha
      simp only [hq, hJ a ha]
    rw [Finset.sum_congr rfl h]
    obtain ⟨a, ha⟩ := hA
    have h2 := hq01 a
    simp only [hq, hJ a ha] at h2
    exact ic_jensen A ⟨a, ha⟩ _ (fun a _ => hdef a) _ h2.1 h2.2

end MemoryThermodynamics
