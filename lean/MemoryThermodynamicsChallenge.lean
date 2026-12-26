-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Entropy production in quantum error correction: the compared statements

The definitions come first, with the same imports and the same text as in `MemoryThermodynamics/Defs.lean`. The theorems follow with
open proofs. The library `MemoryThermodynamics` proves them under the same names.

The definitions make sense for all matrices, linear maps and real parameters. Their physical names are right for states, for GKLS generators
with the invariant state `σ`, and for rates that are not negative.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker
namespace MemoryThermodynamics

/-! ## States, entropies and generators on a finite system -/

section General
variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
/-- A state: a positive semidefinite matrix with trace one. -/
structure IsState (ρ : Matrix n n ℂ) : Prop where
  pos : ρ.PosSemidef
  trace_one : ρ.trace = 1

/-- A state of full rank. -/
structure IsFullState (ρ : Matrix n n ℂ) : Prop where
  pos : ρ.PosDef
  trace_one : ρ.trace = 1

/-- The natural logarithm of a positive semidefinite matrix, with `ln 0 = 0` on the kernel. -/
noncomputable def matLog (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A

/-- The von Neumann entropy `S(ρ) = -Tr ρ ln ρ`. -/
noncomputable def entropy (ρ : Matrix n n ℂ) : ℝ := -(ρ * matLog ρ).trace.re

/-- `Tr ρ (ln ρ - ln τ)`, the relative entropy when `τ` has full rank. -/
noncomputable def relEnt (ρ τ : Matrix n n ℂ) : ℝ := (ρ * (matLog ρ - matLog τ)).trace.re

open Classical in
/-- The Umegaki relative entropy `D(ρ ‖ τ)`, which is `+∞` unless the support of `ρ` lies in the support of `τ`. -/
noncomputable def relEntropy (ρ τ : Matrix n n ℂ) : EReal :=
  if ∀ v, τ *ᵥ v = 0 → ρ *ᵥ v = 0 then (relEnt ρ τ : EReal) else ⊤

/-- The Gibbs state `e^{-βH} / Tr e^{-βH}`. -/
noncomputable def gibbs (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfc (fun x : ℝ => Real.exp (-β * x)) H).trace⁻¹ • cfc (fun x : ℝ => Real.exp (-β * x)) H

/-- The dissipator `𝓓[L](ρ) = L ρ L† - (L† L ρ + ρ L† L) / 2`. -/
noncomputable def dissipator (L : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  LinearMap.mulLeft ℂ L ∘ₗ LinearMap.mulRight ℂ Lᴴ
    - (2⁻¹ : ℂ) • (LinearMap.mulLeft ℂ (Lᴴ * L) + LinearMap.mulRight ℂ (Lᴴ * L))

/-- A GKLS generator: `𝓛(ρ) = -i[H, ρ] + Σ_k 𝓓[L_k](ρ)` with a Hermitian `H` and finitely many jump operators. -/
def IsGKLS (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (H : Matrix n n ℂ) (m : ℕ) (L : Fin m → Matrix n n ℂ), H.IsHermitian ∧
    ∀ ρ, 𝓛 ρ = -Complex.I • (H * ρ - ρ * H) + ∑ k, dissipator (L k) ρ

/-- The trace expression `-Tr 𝓛(ρ) (ln ρ - ln σ)`, defined for every linear map `𝓛`. It is the entropy production rate of the paper if `𝓛` is a
GKLS generator with the invariant state `σ`, and `ρ` and `σ` are states of full rank (`spohn`). For other linear maps it is only this number. The
theorems with a recovery use a sum of such numbers and assume only its sign. Without full rank the number has no meaning. -/
noncomputable def entProd (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ ρ : Matrix n n ℂ) : ℝ :=
  -(𝓛 ρ * (matLog ρ - matLog σ)).trace.re

/-- The curve `ρ_t` solves `dρ/dt = 𝓛(ρ)`, entry by entry. So `ρ_t = e^{t𝓛}(ρ_0)`. -/
def IsEvolution (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ → Matrix n n ℂ) : Prop :=
  ∀ t x y, HasDerivAt (fun s => ρ s x y) (𝓛 (ρ t) x y) t

/-- The linear map `𝓛 ⊗ id` on a system with an ancilla. -/
def ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ where
  toFun ρ := .of fun x y => 𝓛 (.of fun i j => ρ (i, x.2) (j, y.2)) x.1 y.1
  map_add' ρ τ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_add (.of fun i j => ρ (i, x.2) (j, y.2)) (.of fun i j => τ (i, x.2) (j, y.2))) x.1) y.1
  map_smul' c ρ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_smul c (.of fun i j => ρ (i, x.2) (j, y.2))) x.1) y.1

/-- The reduced state of the first system. -/
def traceSnd (ρ : Matrix (n × a) (n × a) ℂ) : Matrix n n ℂ := .of fun i j => ∑ x, ρ (i, x) (j, x)
/-- The reduced state of the second system. -/
def traceFst (ρ : Matrix (n × a) (n × a) ℂ) : Matrix a a ℂ := .of fun x y => ∑ i, ρ (i, x) (i, y)

/-- The mutual information `I = S(ρ_1) + S(ρ_2) - S(ρ_12)`. -/
noncomputable def mutualInfo (ρ : Matrix (n × a) (n × a) ℂ) : ℝ := entropy (traceSnd ρ) + entropy (traceFst ρ) - entropy ρ

/-- The linear map `id ⊗ 𝓛` on the second system. -/
def amplSnd (𝓛 : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) : Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ where
  toFun ρ := .of fun x y => 𝓛 (.of fun i j => ρ (x.1, i) (y.1, j)) x.2 y.2
  map_add' ρ τ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_add (.of fun i j => ρ (x.1, i) (y.1, j)) (.of fun i j => τ (x.1, i) (y.1, j))) x.2) y.2
  map_smul' c ρ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_smul c (.of fun i j => ρ (x.1, i) (y.1, j))) x.2) y.2

/-- The Hamiltonian part `-i[H, ρ]`. -/
noncomputable def commutator (H : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  -Complex.I • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)

/-- For a state of system, reference and ancilla: the reduced state of system and ancilla. -/
def dropRef {r : Type*} [Fintype r] (ρ : Matrix (n × r × a) (n × r × a) ℂ) : Matrix (n × a) (n × a) ℂ :=
  .of fun x y => ∑ k, ρ (x.1, k, x.2) (y.1, k, y.2)
/-- For a state of system, reference and ancilla: the reduced state of system and reference. -/
def dropAnc {r : Type*} (ρ : Matrix (n × r × a) (n × r × a) ℂ) : Matrix (n × r) (n × r) ℂ :=
  .of fun x y => ∑ k, ρ (x.1, x.2, k) (y.1, y.2, k)

/-- The modified logarithmic Sobolev inequality (MLSI) with the constant `α`, in the form `2 α D(ρ ‖ σ) ≤ entProd 𝓛 σ ρ` for all states `ρ` of full
rank. That `𝓛` is a GKLS generator with the invariant state `σ`, and that `α` is positive, stands as a hypothesis in the theorems that need it. -/
def IsMLSI (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix n n ℂ) (α : ℝ) : Prop :=
  ∀ ρ, IsFullState ρ → 2 * α * relEnt ρ σ ≤ entProd 𝓛 σ ρ

/-- The complete inequality (CLSI): the same for `𝓛 ⊗ id` with every finite reference system, relative to `σ ⊗ ρ_R`. -/
def IsCLSI (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix n n ℂ) (α : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (n × Fin r) (n × Fin r) ℂ), IsFullState ρ →
    2 * α * relEnt ρ (σ ⊗ₖ traceFst ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ traceFst ρ) ρ

/-- The trace norm of a Hermitian matrix. -/
noncomputable def traceNorm (A : Matrix n n ℂ) : ℝ := (cfc (fun x : ℝ => |x|) A).trace.re
end General

/-! ## Qubits, local noise -/

/-- Operators on `N` qubits, as matrices in the computational basis. -/
abbrev Op (N : ℕ) : Type := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

section Qubits
variable {N : ℕ}
/-- The basis state with the value `b` at the site `i` and the values `x` at the other sites. -/
def extend (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) : Fin N → Fin 2 := (Equiv.funSplitAt i (Fin 2)).symm (b, x)

/-- The reduced state `ρ_{Q∖i}` of all qubits but `i`. -/
def dropSite (i : Fin N) (ρ : Op N) : Matrix ({j // j ≠ i} → Fin 2) ({j // j ≠ i} → Fin 2) ℂ :=
  .of fun x y => ∑ b, ρ (extend i b x) (extend i b y)

/-- The reduced state `ρ_i` of the qubit `i`. -/
def marginal (i : Fin N) (ρ : Op N) : Matrix (Fin 2) (Fin 2) ℂ := .of fun b c => ∑ x, ρ (extend i b x) (extend i c x)

/-- The conditional entropy `S(i | Q∖i) = S(ρ) - S(ρ_{Q∖i})`. -/
noncomputable def condEntropy (i : Fin N) (ρ : Op N) : ℝ := entropy ρ - entropy (dropSite i ρ)

/-- The one-qubit operator `A` at the site `i`. -/
def siteOp (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op N := .of fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

/-- The reset `Φ_i(ρ) = σ ⊗ ρ_{Q∖i}` of the qubit `i`. -/
def reset (i : Fin N) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Op N →ₗ[ℂ] Op N where
  toFun ρ := .of fun x y => σ (x i) (y i) * dropSite i ρ (fun j => x j) (fun j => y j)
  map_add' ρ τ := by ext x y; simp [dropSite, Finset.sum_add_distrib, mul_add]
  map_smul' c ρ := by
    ext x y; simp only [dropSite, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [← Finset.mul_sum]; ring

/-- Local reset noise `Σ_i γ_i (Φ_i - id)`. -/
noncomputable def resetNoise (γ : Fin N → ℝ) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Op N →ₗ[ℂ] Op N :=
  ∑ i, (γ i : ℂ) • (reset i (σ i) - LinearMap.id)

/-- The product operator `σ_1 ⊗ … ⊗ σ_N`. -/
def productOp (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Op N := .of fun x y => ∏ i, σ i (x i) (y i)

/-- The Pauli matrices `1, X, Y, Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli operator `X`, `Y` or `Z` (`α = 0, 1, 2`) at the site `i`. -/
def pauliAt (i : Fin N) (α : Fin 3) : Op N := siteOp i (pauli α.succ)

/-- Local Pauli noise `Σ_i Σ_α γ_{i,α} (σ_i^α ρ σ_i^α - ρ)`. -/
noncomputable def pauliNoise (γ : Fin N → Fin 3 → ℝ) : Op N →ₗ[ℂ] Op N :=
  ∑ i, ∑ α, (γ i α : ℂ) • (LinearMap.mulLeft ℂ (pauliAt i α) ∘ₗ LinearMap.mulRight ℂ (pauliAt i α) - LinearMap.id)

/-- The maximally mixed state. -/
noncomputable def maxMixed (N : ℕ) : Op N := (2 ^ N : ℂ)⁻¹ • 1

/-- The forward-divergence part `Σ_i γ (ln 2 - S(i | Q∖i))` of the entropy production of depolarizing noise. For states of full rank
`depolarizing_split` gives both parts. This number is also defined for states without full rank, where the entropy production can be infinite. -/
noncomputable def entanglementPart (γ : ℝ) (ρ : Op N) : ℝ := γ * ∑ i, (Real.log 2 - condEntropy i ρ)

/-- A fully separable state: a convex combination of product states of all qubits. -/
def IsSeparable (ρ : Op N) : Prop := ρ ∈ convexHull ℝ {τ : Op N | ∃ σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, IsState (σ i)) ∧ τ = productOp σ}

/-- The lowering operator `σ^- = |0⟩⟨1|`. -/
def lowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Generalized amplitude damping `Σ_i (γ_↓ 𝓓[σ_i^-] + γ_↑ 𝓓[σ_i^+])`. -/
noncomputable def dampingNoise (down up : ℝ) : Op N →ₗ[ℂ] Op N :=
  ∑ i, ((down : ℂ) • dissipator (siteOp i lowering) + (up : ℂ) • dissipator (siteOp i loweringᴴ))

/-- The total excitation `Σ_i |1⟩⟨1|_i`. -/
def excitation : Op N := ∑ i, siteOp i !![0, 0; 0, 1]
end Qubits

/-! ## Codes -/

section Codes
variable {N m : ℕ}
/-- The projector onto a code space of any dimension at least one. -/
structure IsCode (P : Op N) : Prop where
  hermitian : P.IsHermitian
  idem : P * P = P
  ne_zero : P ≠ 0

/-- Distance at least two, by the Knill–Laflamme condition: `P E P = c P` for every operator `E` on one qubit.
For a code space of dimension one this always holds. -/
def DistTwo (P : Op N) : Prop := ∀ (i : Fin N) (E : Matrix (Fin 2) (Fin 2) ℂ), ∃ c : ℂ, P * siteOp i E * P = c • P

/-- A logical state of the code with the projector `P`, pure or mixed. -/
def IsLogical (P ρ : Op N) : Prop := IsState ρ ∧ P * ρ * P = ρ

/-- A Pauli string `σ_{p 1} ⊗ … ⊗ σ_{p N}`. -/
def pauliString (p : Fin N → Fin 4) : Op N := productOp fun i => pauli (p i)

/-- Stabilizer checks: `m` commuting Pauli strings with signs. -/
structure Checks (N m : ℕ) where
  letters : Fin m → Fin N → Fin 4
  sign : Fin m → ℤˣ
  commute : ∀ a b, pauliString (letters a) * pauliString (letters b) = pauliString (letters b) * pauliString (letters a)

namespace Checks
variable (S : Checks N m)
/-- The check `S_a`. -/
def check (a : Fin m) : Op N := ((S.sign a : ℤ) : ℂ) • pauliString (S.letters a)

/-- The product of the checks in `A`, in the order of their numbers. These products are the stabilizer group. -/
def elem (A : Finset (Fin m)) : Op N := ((List.finRange m).map fun a => if a ∈ A then S.check a else 1).prod

/-- The projector `Π_s = ∏_a (1 + (-1)^{s_a} S_a) / 2` onto the sector with the syndrome `s`. -/
noncomputable def sector (s : Fin m → ZMod 2) : Op N :=
  ((List.finRange m).map fun a => (2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ (s a).val • S.check a)).prod

open Classical in
/-- The syndrome `s(i, α)` that the Pauli operator `σ_i^α` triggers: 1 at the checks that anticommute with it. -/
noncomputable def triggered (i : Fin N) (α : Fin 3) : Fin m → ZMod 2 :=
  fun a => if pauliAt i α * S.check a = S.check a * pauliAt i α then 0 else 1

/-- The population `p_s = Tr Π_s ρ` of a sector. -/
noncomputable def pop (ρ : Op N) (s : Fin m → ZMod 2) : ℝ := (S.sector s * ρ).trace.re

/-- The defect probability `p_a = Tr ρ (1 - S_a) / 2` of a check. -/
noncomputable def defect (ρ : Op N) (a : Fin m) : ℝ := (ρ * ((2⁻¹ : ℂ) • (1 - S.check a))).trace.re

/-- The stabilizer group contains no Pauli operator of weight one, with either sign. -/
def NoWeightOne : Prop := ∀ (A : Finset (Fin m)) (i : Fin N) (α : Fin 3), S.elem A ≠ pauliAt i α ∧ S.elem A ≠ -pauliAt i α

/-- The checks are independent: no product of some of them is `1` or `-1`. -/
def Independent : Prop := ∀ A : Finset (Fin m), A.Nonempty → S.elem A ≠ 1 ∧ S.elem A ≠ -1

/-- The Hamiltonian `H₀ = -Σ_a J_a S_a`. -/
noncomputable def hamiltonian (J : Fin m → ℝ) : Op N := -∑ a, (J a : ℂ) • S.check a

/-- The joint distribution of the outcomes of the checks in `A`: the probability that check `a` has the outcome `t a` for all `a ∈ A`. -/
noncomputable def outcomes (ρ : Op N) (A : Finset (Fin m)) (t : A → ZMod 2) : ℝ :=
  ∑ s : Fin m → ZMod 2, if ∀ a : A, s a = t a then S.pop ρ s else 0

/-- An orthonormal basis of common eigenvectors of the checks that every one-qubit Pauli operator permutes up to phases: the columns of
`U`. The column `j` has the syndrome `syn j`, and `σ_i^α` maps it to the column `perm i α j`. The common eigenvectors of a maximal set of
commuting Pauli strings that contains the checks are such a basis. For checks made of `Z` this is `classical_eigenBasis`; for other codes the
basis is a hypothesis of the theorems that use it. -/
structure EigenBasis where
  U : Op N
  unitary : Uᴴ * U = 1
  syn : (Fin N → Fin 2) → Fin m → ZMod 2
  mem_sector : ∀ j, S.sector (syn j) *ᵥ (fun x => U x j) = fun x => U x j
  perm : Fin N → Fin 3 → (Fin N → Fin 2) → Fin N → Fin 2
  phase : Fin N → Fin 3 → (Fin N → Fin 2) → ℂ
  pauli_map : ∀ i α j, pauliAt i α *ᵥ (fun x => U x j) = phase i α j • fun x => U x (perm i α j)

/-- The matrix that is diagonal in an eigenbasis with the numbers `w`. It is a state if they are not negative and sum to one. -/
noncomputable def EigenBasis.state {S : Checks N m} (B : S.EigenBasis) (w : (Fin N → Fin 2) → ℝ) : Op N :=
  B.U * diagonal (fun j => (w j : ℂ)) * B.Uᴴ
end Checks
end Codes

/-! ## Divergences of probabilities, syndrome-reset cooling -/

/-- The Kullback–Leibler divergence of two distributions on a finite set. It is the usual divergence if `p i = 0` wherever `q i = 0`, and this
is so in all theorems below. -/
noncomputable def klDivergence {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- The binary divergence `p ln(p/q) + (1-p) ln((1-p)/(1-q))`, for `0 < q < 1`. -/
noncomputable def binaryKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The function `f(x) = (1 - 2x) ln((1-x)/x)`, used for `0 < x < 1`. -/
noncomputable def checkCost (x : ℝ) : ℝ := (1 - 2 * x) * Real.log ((1 - x) / x)

/-- The net recovery current `J = Γ₊ p - Γ₋ p_C` with `Γ₋ = Γ₊ e^{-Δ}`. -/
noncomputable def coolingCurrent (Γ Δ pC p : ℝ) : ℝ := Γ * p - Γ * Real.exp (-Δ) * pC

/-- The entropy production of the classical transitions between the error sectors `p α` and the code space `pC`, for `Γ₊ > 0` and
positive populations. -/
noncomputable def populationEP {r : ℕ} (Γ Δ pC : ℝ) (p : Fin r → ℝ) : ℝ :=
  ∑ α, coolingCurrent Γ Δ pC (p α) * Real.log (Γ * p α / (Γ * Real.exp (-Δ) * pC))

/-- Syndrome sectors with paired reset jumps: orthogonal projections `Q s` that sum to one, the code space `Q c ≠ 0`, and for each of the `r`
cooled sectors `Q (e α)` a partial isometry `V α` from the code space onto it. -/
structure ResetModel (n : Type*) [Fintype n] [DecidableEq n] (r : ℕ) where
  k : ℕ
  Q : Fin k → Matrix n n ℂ
  hermitian : ∀ s, (Q s).IsHermitian
  mul : ∀ s t, Q s * Q t = if s = t then Q s else 0
  sum : ∑ s, Q s = 1
  c : Fin k
  code_ne_zero : Q c ≠ 0
  e : Fin r → Fin k
  e_injective : Function.Injective e
  e_ne : ∀ α, e α ≠ c
  V : Fin r → Matrix n n ℂ
  V_source : ∀ α, (V α)ᴴ * V α = Q c
  V_range : ∀ α, V α * (V α)ᴴ = Q (e α)

namespace ResetModel
variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r)
/-- The recovery `Σ_α (Γ₊ 𝓓[V_α†] + Γ₋ 𝓓[V_α])` with `Γ₋ = Γ₊ e^{-Δ}`. -/
noncomputable def recovery (Γ Δ : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ α, ((Γ : ℂ) • dissipator (M.V α)ᴴ + ((Γ * Real.exp (-Δ) : ℝ) : ℂ) • dissipator (M.V α))

open Classical in
/-- An invariant state of the recovery: weight `e^{-Δ}` on the cooled sectors, `1` on the code space and the untouched sectors, normalized. -/
noncomputable def invariant (Δ : ℝ) : Matrix n n ℂ :=
  (∑ s, (if s ∈ Set.range M.e then ((Real.exp (-Δ) : ℝ) : ℂ) else 1) • M.Q s).trace⁻¹ •
    ∑ s, (if s ∈ Set.range M.e then ((Real.exp (-Δ) : ℝ) : ℂ) else 1) • M.Q s

/-- The pinching `𝓟(ρ) = Σ_s Q_s ρ Q_s`. -/
noncomputable def pinch (ρ : Matrix n n ℂ) : Matrix n n ℂ := ∑ s, M.Q s * ρ * M.Q s

/-- The population of the code space, and of a cooled sector. -/
noncomputable def popC (ρ : Matrix n n ℂ) : ℝ := (M.Q M.c * ρ).trace.re
noncomputable def popE (ρ : Matrix n n ℂ) (α : Fin r) : ℝ := (M.Q (M.e α) * ρ).trace.re

/-- The logical state of the code space, and the logical state of a cooled sector carried back to the code space. They are states if the
population of the sector is positive, as it is for `ρ` of full rank. -/
noncomputable def logicalC (ρ : Matrix n n ℂ) : Matrix n n ℂ := ((M.popC ρ : ℝ) : ℂ)⁻¹ • (M.Q M.c * ρ * M.Q M.c)
noncomputable def logicalE (ρ : Matrix n n ℂ) (α : Fin r) : Matrix n n ℂ := ((M.popE ρ α : ℝ) : ℂ)⁻¹ • ((M.V α)ᴴ * ρ * M.V α)
end ResetModel

open Filter
open scoped Topology

/-! ## Theorem 3.1 -/

section
variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
/-- **Spohn's inequality.** For a GKLS generator with an invariant state of full rank and an initial state of full rank, the entropy
production at time zero is not negative, and it is minus the derivative of the relative entropy along the evolution. -/
theorem spohn (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (ρ : ℝ → Matrix n n ℂ) (hev : IsEvolution 𝓛 ρ) (hρ : IsFullState (ρ 0)) :
    0 ≤ entProd 𝓛 σ (ρ 0) ∧ HasDerivAt (fun t => relEnt (ρ t) σ) (-entProd 𝓛 σ (ρ 0)) 0 := by sorry

/-- **Theorem 3.1 (1), tracing out the ancilla.** The noise acts on the first system only, the recovery maps `𝓔 k`, each with its own
reference state of full rank, on both. For every joint state of full rank the entropy production of the noise minus that on the reduced state is
minus the derivative of the mutual information under the noise. The recovery enters only through the sum of the trace expressions
`entProd (𝓔 k) (σE k) ρ`. The `𝓔 k` are any linear maps, and the only other assumption is that this sum is not negative in this state. For
GKLS generators with the invariant states `σE k` the sum is the entropy production of the recovery, and `spohn` gives the assumption. -/
theorem ancilla_tracing (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (τ : Matrix a a ℂ) (hτ : IsFullState τ) {κ : Type*} [Fintype κ]
    (𝓔 : κ → Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ) (σE : κ → Matrix (n × a) (n × a) ℂ)
    (ρ : Matrix (n × a) (n × a) ℂ) (hρ : IsFullState ρ) (hσE : ∀ k, IsFullState (σE k)) (hE : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) ρ) :
    ampl 𝓛 (σ ⊗ₖ τ) = 0 ∧
    entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ ≤ entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ ∧
    entProd 𝓛 σ (traceSnd ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ ∧
    ∀ ρt : ℝ → Matrix (n × a) (n × a) ℂ, IsEvolution (ampl 𝓛) ρt → ρt 0 = ρ →
      HasDerivAt (fun t => mutualInfo (ρt t)) (-(entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ - entProd 𝓛 σ (traceSnd ρ))) 0 := by sorry
end

section
variable {N m : ℕ}
/-- **Theorem 3.1 (2), the Jeffreys identity** for local reset noise and every state of full rank. Every one-qubit
state `σ i` of full rank is a Gibbs state. The identity for `entProd` holds for all real `γ i`. For rates that are not negative `entProd` is the
entropy production (`resetNoise_thermal`). -/
theorem jeffreys (γ : Fin N → ℝ) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsFullState (σ i)) (ρ : Op N) (hρ : IsFullState ρ) :
    entProd (resetNoise γ σ) (productOp σ) ρ = ∑ i, γ i * (relEnt ρ (reset i (σ i) ρ) + relEnt (reset i (σ i) ρ) ρ) := by sorry

/-- **Theorem 3.1 (3), local Pauli noise.** For every state of full rank `entProd` is `Σ_i Σ_α γ_{i,α} D(σ_i^α ρ σ_i^α ‖ ρ)`, for all
real `γ_{i,α}`. For rates that are not negative this is the entropy production (`pauliNoise_thermal`). -/
theorem pauli_identity (γ : Fin N → Fin 3 → ℝ) (ρ : Op N) (hρ : IsFullState ρ) :
    entProd (pauliNoise γ) (maxMixed N) ρ = ∑ i, ∑ α, γ i α * relEnt (pauliAt i α * ρ * pauliAt i α) ρ := by sorry

/-- **Theorem 3.1 (3), depolarizing noise.** With the rates `γ_i / 4` the Pauli noise is the reset to the maximally mixed qubit. For
states of full rank `entProd` splits into a forward part, given by the conditional entropy, and a reverse part. This holds for all real `γ_i`, and
for `γ_i ≥ 0` it is the entropy production. -/
theorem depolarizing_split (γ : Fin N → ℝ) (ρ : Op N) (hρ : IsFullState ρ) :
    pauliNoise (fun i _ => γ i / 4) = resetNoise γ (fun _ : Fin N => (2⁻¹ : ℂ) • 1) ∧
    (∀ i, relEnt ρ (reset i ((2⁻¹ : ℂ) • 1) ρ) = Real.log 2 - condEntropy i ρ) ∧
    entProd (pauliNoise fun i _ => γ i / 4) (maxMixed N) ρ =
      ∑ i, γ i * (Real.log 2 - condEntropy i ρ + relEnt (reset i ((2⁻¹ : ℂ) • 1) ρ) ρ) := by sorry

/-- **Theorem 3.1 (2), reset noise** with rates that are not negative is a GKLS generator, and it leaves the product state invariant. -/
theorem resetNoise_thermal (γ : Fin N → ℝ) (hγ : ∀ i, 0 ≤ γ i) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsFullState (σ i)) :
    IsGKLS (resetNoise γ σ) ∧ IsFullState (productOp σ) ∧ resetNoise γ σ (productOp σ) = 0 := by sorry

/-- **Theorem 3.1 (3), Pauli noise** with rates that are not negative is a GKLS generator, and it leaves the maximally mixed state
invariant. -/
theorem pauliNoise_thermal (γ : Fin N → Fin 3 → ℝ) (hγ : ∀ i α, 0 ≤ γ i α) :
    IsGKLS (pauliNoise γ) ∧ IsFullState (maxMixed N) ∧ pauliNoise γ (maxMixed N) = 0 := by sorry
end

/-! ## Theorem 3.2 (1) -/

section
variable {N m : ℕ}
/-- **Theorem 3.2 (1), the separable ceiling.** A fully separable state has `S(i | Q∖i) ≥ 0` at every qubit. So for a rate `γ ≥ 0` its forward
part is at most `N γ ln 2`. -/
theorem separable_ceiling (ρ : Op N) (hρ : IsSeparable ρ) :
    (∀ i, 0 ≤ condEntropy i ρ) ∧ ∀ γ : ℝ, 0 ≤ γ → entanglementPart γ ρ ≤ N * γ * Real.log 2 := by sorry

/-- **Theorem 3.2 (1), classical states.** States that are diagonal in the computational basis are fully separable. -/
theorem classical_separable (ρ : Op N) (hρ : IsState ρ) (hd : ρ.IsDiag) : IsSeparable ρ := by sorry

/-- **Theorem 3.2 (1), codes of distance at least two.** Every logical state, pure or mixed, has `S(i | Q∖i) = -S(ρ_i)`. -/
theorem code_condEntropy (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρ : Op N) (hρ : IsLogical P ρ) :
    (∀ i, condEntropy i ρ = -entropy (marginal i ρ)) ∧
    ∀ γ : ℝ, entanglementPart γ ρ = γ * ∑ i, (Real.log 2 + entropy (marginal i ρ)) := by sorry

/-- **Theorem 3.2 (1), decoupling.** Let the code have distance at least two. For every extension of a logical state by a finite reference
system, each single qubit and the reference are independent: `ρ_{Ri} = ρ_R ⊗ ρ_i`. -/
theorem reference_decoupling {r : Type*} [Fintype r] [DecidableEq r] (P : Op N) (hP : IsCode P) (hd : DistTwo P)
    (Ω : Matrix ((Fin N → Fin 2) × r) ((Fin N → Fin 2) × r) ℂ) (hΩ : IsState Ω) (hQ : IsLogical P (traceSnd Ω)) (i : Fin N) :
    (Matrix.of fun x y : Fin 2 × r => ∑ z, Ω (extend i x.1 z, x.2) (extend i y.1 z, y.2)) = marginal i (traceSnd Ω) ⊗ₖ traceFst Ω := by sorry

/-- **Theorem 3.2 (1), the universal upper bound** `2 N γ ln 2` for all states, for a rate `γ > 0`. For a code of distance at least two a logical
state attains it exactly when all its one-qubit marginals are maximally mixed. Without such a code state the bound need not be attained: for
`N = 1` the forward part of every state is at most `γ ln 2` (`separable_ceiling`). -/
theorem universal_maximum (γ : ℝ) (hγ : 0 < γ) :
    (∀ ρ : Op N, IsState ρ → entanglementPart γ ρ ≤ 2 * N * γ * Real.log 2) ∧
    ∀ (P : Op N) (_ : IsCode P) (_ : DistTwo P) (ρ : Op N) (_ : IsLogical P ρ),
      entanglementPart γ ρ = 2 * N * γ * Real.log 2 ↔ ∀ i, marginal i ρ = (2⁻¹ : ℂ) • 1 := by sorry

/-- **Theorem 3.2 (1), stabilizer codes.** For distance at least two the one-qubit marginals of a logical state are maximally mixed exactly
when the stabilizer group contains no Pauli operator of weight one. -/
theorem stabilizer_marginals (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (ρ : Op N) (hρ : IsLogical (S.sector 0) ρ) :
    IsCode (S.sector 0) ∧ ((∀ i, marginal i ρ = (2⁻¹ : ℂ) • 1) ↔ S.NoWeightOne) := by sorry

/-- **Theorem 3.2 (1), the main case.** Every logical state of a stabilizer code of distance at least two without a stabilizer of weight one has
`S(i | Q∖i) = -ln 2` at every qubit, and the forward part is `2 N γ ln 2`. For `γ > 0` this attains the upper bound of
`universal_maximum` and is twice the separable ceiling. -/
theorem stabilizer_forward_maximum (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw : S.NoWeightOne) (ρ : Op N)
    (hρ : IsLogical (S.sector 0) ρ) :
    (∀ i, condEntropy i ρ = -Real.log 2) ∧ ∀ γ : ℝ, entanglementPart γ ρ = 2 * N * γ * Real.log 2 := by sorry

/-- **Theorem 3.2 (1), states near the code.** `ρ` has trace distance at most `ε` from a logical state `ρC` of a code
of distance at least two, and `ρC` has maximally mixed one-qubit marginals. The rate is not negative. -/
theorem continuity_floor (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρC : Op N) (hC : IsLogical P ρC)
    (hm : ∀ i, marginal i ρC = (2⁻¹ : ℂ) • 1) (ρ : Op N) (hρ : IsState ρ) (ε : ℝ) (hε : traceNorm (ρ - ρC) / 2 ≤ ε) (γ : ℝ) (hγ : 0 ≤ γ) :
    2 * N * γ * Real.log 2 - N * γ * (2 * ε * Real.log 2 + (1 + ε) * Real.binEntropy (ε / (1 + ε))) ≤ entanglementPart γ ρ := by sorry

/-- **Theorem 3.2 (1), the forward divergence** of every state, also without full rank, as for the logical states of a code that is not
the whole space. -/
theorem forward_divergence (ρ : Op N) (hρ : IsState ρ) (i : Fin N) :
    relEntropy ρ (reset i ((2⁻¹ : ℂ) • 1) ρ) = ((Real.log 2 - condEntropy i ρ : ℝ) : EReal) := by sorry

/-- **Theorem 3.2 (1), reset noise at finite temperature.** The forward divergence of a logical state of a code of distance at least two
with maximally mixed one-qubit marginals, and the reverse one. That one is infinite, because the support of the state after the reset does not
lie in the support of the logical state. -/
theorem thermal_reset_floor (P : Op N) (hP : IsCode P) (hd : DistTwo P) (ρC : Op N) (hC : IsLogical P ρC)
    (hm : ∀ i, marginal i ρC = (2⁻¹ : ℂ) • 1) (β ω : ℝ) (i : Fin N) :
    relEntropy ρC (reset i (gibbs β ((ω / 2 : ℂ) • pauli 3)) ρC) = ((Real.log 2 + Real.log (2 * Real.cosh (β * ω / 2)) : ℝ) : EReal) ∧
    2 * Real.log 2 ≤ Real.log 2 + Real.log (2 * Real.cosh (β * ω / 2)) ∧
    relEntropy (reset i (gibbs β ((ω / 2 : ℂ) • pauli 3)) ρC) ρC = ⊤ := by sorry

/-- **Theorem 3.2 (1), a floor.** For states of full rank and `γ ≥ 0` the forward part is a lower bound for the entropy production of
depolarizing noise. -/
theorem entanglementPart_le_entProd (γ : ℝ) (hγ : 0 ≤ γ) (ρ : Op N) (hρ : IsFullState ρ) :
    entanglementPart γ ρ ≤ entProd (pauliNoise fun _ _ => γ / 4) (maxMixed N) ρ := by sorry
end

/-- **Theorem 3.2 (1), the threshold.** The correction reaches `ln 2`, where the floor meets the separable ceiling, at exactly one `ε₀ ≥ 0`,
which lies between `0.16177` and `0.16178`. -/
theorem continuity_threshold : ∃ ε₀ : ℝ, 0.16177 < ε₀ ∧ ε₀ < 0.16178 ∧ ∀ ε : ℝ, 0 ≤ ε →
    ((2 * ε * Real.log 2 + (1 + ε) * Real.binEntropy (ε / (1 + ε)) = Real.log 2 ↔ ε = ε₀) ∧
      (2 * ε * Real.log 2 + (1 + ε) * Real.binEntropy (ε / (1 + ε)) < Real.log 2 ↔ ε < ε₀)) := by sorry

/-! ## Theorem 3.2 (2) -/

section
variable {N m : ℕ}
/-- **Theorem 3.2 (2), the sector bound,** for every stabilizer code, every state of full rank and rates that are not negative: the entropy
production is at least `Σ_i Σ_α γ_{i,α} (p_C - p_s) ln (p_C / p_s)`, where `p_C` is the population of the code space and `p_s` that of the sector
that `σ_i^α` triggers. -/
theorem sector_bound (S : Checks N m) (hS : S.sector 0 ≠ 0) (γ : Fin N → Fin 3 → ℝ) (hγ : ∀ i α, 0 ≤ γ i α) (ρ : Op N) (hρ : IsFullState ρ) :
    0 < S.pop ρ 0 ∧
    (∀ i α, pauliAt i α * S.sector 0 * pauliAt i α = S.sector (S.triggered i α) ∧ 0 < S.pop ρ (S.triggered i α)) ∧
    ∑ i, ∑ α, γ i α * ((S.pop ρ 0 - S.pop ρ (S.triggered i α)) * Real.log (S.pop ρ 0 / S.pop ρ (S.triggered i α))) ≤
      entProd (pauliNoise γ) (maxMixed N) ρ := by sorry

/-- **Theorem 3.2 (2), every one-qubit Pauli operator triggers a check,** if the distance is at least two and the stabilizer group contains no
Pauli operator of weight one. -/
theorem anticommuting_check (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw : S.NoWeightOne) (i : Fin N) (α : Fin 3) :
    (∃ a, pauliAt i α * S.check a = -(S.check a * pauliAt i α)) ∧ S.triggered i α ≠ 0 := by sorry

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
      3 / 4 * N * γ * ((1 - 2 * p) * Real.log ((1 - p) / p)) ≤ entProd (pauliNoise fun _ _ => γ / 4) (maxMixed N) ρ := by sorry

/-- **Theorem 3.2 (2), equality in the sector bound** for states that are a positive multiple of the projector on every sector, with
equal weights on the sectors that a one-qubit Pauli operator connects outside the code space. The equation for `entProd` holds for all real `γ`. -/
theorem sector_bound_equality (S : Checks N m) (hS : S.sector 0 ≠ 0) (q : (Fin m → ZMod 2) → ℝ) (hq : ∀ s, 0 < q s)
    (heq : ∀ i α s, s ≠ 0 → s + S.triggered i α ≠ 0 → q (s + S.triggered i α) = q s) (γ : Fin N → Fin 3 → ℝ) (ρ : Op N)
    (hρ : ρ = ∑ s, (q s : ℂ) • S.sector s) :
    entProd (pauliNoise γ) (maxMixed N) ρ =
      ∑ i, ∑ α, γ i α * ((S.pop ρ 0 - S.pop ρ (S.triggered i α)) * Real.log (S.pop ρ 0 / S.pop ρ (S.triggered i α))) := by sorry

/-- **Theorem 3.2 (2), empty sectors.** If a one-qubit Pauli operator moves population into an empty sector, its divergence is infinite. -/
theorem sector_jump_infinite (S : Checks N m) (ρ : Op N) (hρ : IsState ρ) (i : Fin N) (α : Fin 3) (s : Fin m → ZMod 2) (hs : 0 < S.pop ρ s)
    (h0 : S.pop ρ (s + S.triggered i α) = 0) : relEntropy (pauliAt i α * ρ * pauliAt i α) ρ = ⊤ := by sorry

/-- **Theorem 3.2 (2), states without full rank.** If a state does not have full rank, then some one-qubit Pauli operator has the divergence
`D(σ_i^α ρ σ_i^α ‖ ρ) = +∞`. In the paper, where the entropy production of Pauli noise is the sum of these divergences, it is therefore
infinite for positive rates. This statement is about the divergence only. -/
theorem proper_support_infinite (ρ : Op N) (hρ : IsState ρ) (h : ¬ ρ.PosDef) :
    ∃ i α, relEntropy (pauliAt i α * ρ * pauliAt i α) ρ = ⊤ := by sorry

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
      (𝓝 (∑ i, ∑ α, if S.triggered i α = 0 then 0 else γ i α)) := by sorry

/-- **Theorem 3.2 (2), quantum against classical memory under biased noise: the limits of `slope_limit`.** This theorem only counts the rates
of the Pauli operators that trigger a check. The rates are `γ_⊥, γ_⊥, η γ_⊥` for `X, Y, Z`, with `γ_⊥ > 0`, `η ≥ 0` and `N > 0`. For a code of
distance at least two without a stabilizer of weight one every Pauli operator counts. For checks made of `Z` only that touch every qubit,
such as the repetition code on at least two bits, only `X` and `Y` count. The ratio of the two slopes is `1 + η/2`. -/
theorem slope_ratio (hN : 0 < N) (g η : ℝ) (hg : 0 < g) (hη : 0 ≤ η) :
    (∀ (S : Checks N m), S.sector 0 ≠ 0 → DistTwo (S.sector 0) → S.NoWeightOne →
      (∑ i : Fin N, ∑ α, if S.triggered i α = 0 then 0 else (![g, g, η * g] : Fin 3 → ℝ) α) = N * ((2 + η) * g)) ∧
    (∀ (S : Checks N m), (∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) → (∀ i, ∃ a, S.letters a i = 3) →
      (∑ i : Fin N, ∑ α, if S.triggered i α = 0 then 0 else (![g, g, η * g] : Fin 3 → ℝ) α) = N * (2 * g)) ∧
    N * ((2 + η) * g) / (N * (2 * g)) = 1 + η / 2 := by sorry

/-- **Theorem 3.2 (2), classical memory.** For checks made of `Z` only the computational basis is an eigenbasis in the sense of `slope_limit`,
and `Z_i` maps each basis vector to a multiple of itself. -/
theorem classical_eigenBasis (S : Checks N m) (hz : ∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) :
    ∃ B : S.EigenBasis, B.U = 1 ∧ ∀ i j, B.perm i 2 j = j := by sorry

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
      entProd (pauliNoise fun _ : Fin N => ![g, g, η * g]) (maxMixed N) (B'.state (w' t))) l (𝓝 (1 + η / 2)) := by sorry
end

/-! ## Theorem 3.2 (3) -/

section
variable {N m : ℕ}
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
        β * ω * ((down + up) * w - N * up) ≤ entProd (dampingNoise down up) (gibbs β ((ω : ℂ) • excitation)) ρ)) := by sorry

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
    ∀ g : ℝ, down - up = g → 0 < β * ω → down + up = g / Real.tanh (β * ω / 2) := by sorry

/-- **Theorem 3.2 (3), the normalized heat current of any state.** With `γ_↑ = γ_↓ e^{-βω}`, the total rate `γ₀ = γ_↓ + γ_↑ > 0`
and `βω > 0` it differs from the
excitation `w` by at most `N e^{-βω}`. The paper uses it for classical codes of constant weight `w` at low temperature. -/
theorem damping_low_temperature (β ω g : ℝ) (hω : 0 < β * ω) (hg : 0 < g) (down up : ℝ) (hsum : down + up = g)
    (hup : up = down * Real.exp (-(β * ω))) (ρ : Op N) (hρ : IsState ρ) (w : ℝ) (hw : w = (excitation * ρ).trace.re) :
    -β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re / (g * (β * ω)) = w - N / (1 + Real.exp (β * ω)) ∧
    |-β * (((ω : ℂ) • excitation) * dampingNoise down up ρ).trace.re / (g * (β * ω)) - w| ≤ N * Real.exp (-(β * ω)) := by sorry
end

/-! ## Theorem 3.4 -/

section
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
        entProd (ampl 𝓛) (σ ⊗ₖ τ) (dropRef ρ) + ∑ k, entProd (𝓔 k) (σE k) (dropRef ρ) + -D := by sorry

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
    klDivergence (S.outcomes (traceSnd ρ) A) (S.outcomes (gibbs β (S.hamiltonian J)) A) ≤ relEnt (traceSnd ρ) (gibbs β (S.hamiltonian J)) := by sorry

/-- **Theorem 3.4 (3), a decoupled spectator.** For states of full rank a spectator in its equilibrium state changes neither `entProd` nor the
relative entropy. That `σ` is invariant under `𝓛` is not needed. If it is, `entProd` is the entropy production. -/
theorem spectator_invariance (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ)
    (𝓚 : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) (h𝓚 : IsGKLS 𝓚) (τ : Matrix a a ℂ) (hτ : IsFullState τ) (hinv : 𝓚 τ = 0) (ρ : Matrix n n ℂ)
    (hρ : IsFullState ρ) :
    entProd (ampl 𝓛 + amplSnd 𝓚) (σ ⊗ₖ τ) (ρ ⊗ₖ τ) = entProd 𝓛 σ ρ ∧ relEnt (ρ ⊗ₖ τ) (σ ⊗ₖ τ) = relEnt ρ σ := by sorry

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
      relEnt (ρ 0) σ ≤ Real.log (Fintype.card n) + 2 * β * h := by sorry

/-- **Theorem 3.4 (3), decay of the coherent information** `I_c = S(ρ_Q) - S(ρ_{RQ})` under the complete inequality with the constant `α > 0`
and a Hamiltonian that commutes with the invariant state. With `D₀ = D(ρ_{RQ}(0) ‖ σ ⊗ ρ_R(0))`:
for any initial joint state (pure, rank-deficient, or full rank) it is at most `D₀ / 2 · e^{-2αt}`, and it can stay above a threshold `I₀ > 0`
only until `ln (D₀ / (2 I₀)) / (2 α)`. -/
theorem passive_decay_coherent {k : ℕ} (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ)
    (hinv : 𝓛 σ = 0) (H : Matrix n n ℂ) (hH : H.IsHermitian) (hHσ : H * σ = σ * H) (α : ℝ) (hα : 0 < α) (hC : IsCLSI 𝓛 σ α)
    (ρ : ℝ → Matrix (n × Fin k) (n × Fin k) ℂ) (hev : IsEvolution (ampl (commutator H + 𝓛)) ρ) (h0 : IsState (ρ 0)) (D₀ : ℝ)
    (hD : D₀ = relEnt (ρ 0) (σ ⊗ₖ traceFst (ρ 0))) :
    ∀ t, 0 ≤ t → entropy (traceSnd (ρ t)) - entropy (ρ t) ≤ D₀ / 2 * Real.exp (-(2 * α * t)) ∧
      ∀ I₀ : ℝ, 0 < I₀ → I₀ ≤ entropy (traceSnd (ρ t)) - entropy (ρ t) → t ≤ Real.log (D₀ / (2 * I₀)) / (2 * α) := by sorry
end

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
        ∑ a ∈ A, binaryKL (S.defect ρ a) (1 / (1 + Real.exp (2 * β * J a))) := by sorry

/-! ## Theorem 3.5 -/

/-- **Theorem 3.5 (1), cooling of the whole syndrome.** Let `Γ₊ > 0`. A sector is cooled exactly if the affinity `Δ` exceeds `ln (p_C / p_α)`, the recovery
costs `Σ_α J_α (Δ - ln (p_C / p_α)) ≥ 0`, with real numbers `g_α` that
balance every current, `g_α (p_C - p_α) = J_α`, the total is `Σ_α J_α Δ` (for `g_α ≥ 0` they are rates of unital noise),
and if the populations sum to at most one, a code population
of at least one half allows fewer than `e^Δ` sectors with a positive cooling current. All populations are positive. -/
theorem cooling_overhead {r : ℕ} (Γ Δ pC : ℝ) (hΓ : 0 < Γ) (hC : 0 < pC) (p : Fin r → ℝ) (hp : ∀ α, 0 < p α) :
    (∀ α, (0 < coolingCurrent Γ Δ pC (p α) ↔ Real.log (pC / p α) < Δ) ∧ (Real.log (pC / p α) < Δ ↔ pC * Real.exp (-Δ) < p α)) ∧
    populationEP Γ Δ pC p = ∑ α, coolingCurrent Γ Δ pC (p α) * (Δ - Real.log (pC / p α)) ∧
    0 ≤ populationEP Γ Δ pC p ∧
    (∀ g : Fin r → ℝ, (∀ α, g α * (pC - p α) = coolingCurrent Γ Δ pC (p α)) →
      populationEP Γ Δ pC p + ∑ α, g α * (pC - p α) * Real.log (pC / p α) = ∑ α, coolingCurrent Γ Δ pC (p α) * Δ) ∧
    (pC + ∑ α, p α ≤ 1 → (∀ α, 0 < coolingCurrent Γ Δ pC (p α)) → 1 / 2 ≤ pC → (r : ℝ) < Real.exp Δ) := by sorry

/-- **Theorem 3.5 (1), the reversible limit.** At a fixed current `J > 0` and fixed positive populations the forward rate diverges as `Δ`
falls to `ln (p_C / p)`. -/
theorem reversible_limit (J pC p : ℝ) (hJ : 0 < J) (hC : 0 < pC) (hp : 0 < p) (Γ : ℝ → ℝ)
    (hΓ : ∀ Δ, Real.log (pC / p) < Δ → coolingCurrent (Γ Δ) Δ pC p = J) : Tendsto Γ (𝓝[>] (Real.log (pC / p))) atTop := by sorry

/-- **Theorem 3.5 (1), cooling check by check,** for `Γ₊ > 0`. The condition concerns one check only. -/
theorem local_cooling (Γ Δ p : ℝ) (hΓ : 0 < Γ) (hp : 0 < p) (hp1 : p < 1) :
    (0 < coolingCurrent Γ Δ (1 - p) p ↔ Real.log ((1 - p) / p) < Δ) ∧ (Real.log ((1 - p) / p) < Δ ↔ 1 / (1 + Real.exp Δ) < p) := by sorry

/-- **Theorem 3.5 (2), local cooling at a fixed affinity** gives the floor `1 / (1 + e^Δ)` for the mean defect density,
whatever the size, if `Γ₊ > 0` and every check is cooled. -/
theorem local_cooling_floor {ι : Type*} [Fintype ι] [Nonempty ι] (Γ Δ : ℝ) (hΓ : 0 < Γ) (p : ι → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hJ : ∀ i, 0 < coolingCurrent Γ Δ (1 - p i) (p i)) : 1 / (1 + Real.exp Δ) < (∑ i, p i) / Fintype.card ι := by sorry

/-- **Theorem 3.5 (1), the quantum recovery.** For the paired reset jumps with `Γ₊ > 0` and every state of full rank the entropy production is
at least that of the pinched state. That one is the classical one plus the divergences between the logical states of the sectors, each weighted
with a rate and a population. -/
theorem quantum_cooling {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r) (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : Matrix n n ℂ)
    (hρ : IsFullState ρ) :
    IsGKLS (M.recovery Γ Δ) ∧ IsFullState (M.invariant Δ) ∧ M.recovery Γ Δ (M.invariant Δ) = 0 ∧
    entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) ≤ entProd (M.recovery Γ Δ) (M.invariant Δ) ρ ∧
    entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) = populationEP Γ Δ (M.popC ρ) (M.popE ρ) +
      ∑ α, (Γ * M.popE ρ α * relEnt (M.logicalE ρ α) (M.logicalC ρ) + Γ * Real.exp (-Δ) * M.popC ρ * relEnt (M.logicalC ρ) (M.logicalE ρ α)) ∧
    (∀ α, 0 ≤ relEnt (M.logicalE ρ α) (M.logicalC ρ) ∧ 0 ≤ relEnt (M.logicalC ρ) (M.logicalE ρ α) ∧
      (relEnt (M.logicalE ρ α) (M.logicalC ρ) = 0 → M.logicalE ρ α = M.logicalC ρ)) ∧
    populationEP Γ Δ (M.popC ρ) (M.popE ρ) ≤ entProd (M.recovery Γ Δ) (M.invariant Δ) ρ := by sorry

/-- **Theorem 3.5 (1), the excess over the pinched state.** Along the evolution under the recovery alone, for `Γ₊ > 0`, the entropy production in a state of
full rank minus the one of the pinched state is the rate at which the coherence `D(ρ ‖ 𝓟(ρ))` between the sectors decreases. So it is positive
exactly when this rate is positive. -/
theorem coherence_excess {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r) (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : ℝ → Matrix n n ℂ)
    (hev : IsEvolution (M.recovery Γ Δ) ρ) (h0 : IsFullState (ρ 0)) :
    HasDerivAt (fun t => relEnt (ρ t) (M.pinch (ρ t)))
      (-(entProd (M.recovery Γ Δ) (M.invariant Δ) (ρ 0) - entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch (ρ 0)))) 0 := by sorry

section
variable {n a r : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]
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
    3 / 4 * N * γ * checkCost p ≤ entProd (ampl (pauliNoise fun _ _ => γ / 4)) (maxMixed N ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ := by sorry
end

/-- **Theorem 3.5 (2), distance and lifetime.** `d²` qubits, the mean defect density `p` of the assigned checks, the lifetime `τ`, and the
assumed lower bound `hfail` for the logical failure rate, with `p < p_c < 1/2` and `c₁ γ τ > 1`. `X` stands for the sum of noise and
recovery in `total_depolarizing_floor`. Its only property here is the floor `hX`, which that theorem proves. (a) If `0 < pmin ≤ p`, then `X` is at least
`(3/4) γ f(p_c) (2 ln (c₁ γ τ) / ln (p_c / pmin) - 1)²` once the quotient is at least one; the leading coefficient is
`3 γ f(p_c) / ln² (p_c / pmin)`. For `d ≥ 3` the constant `27/16` in place of `3` holds without this condition. With local cooling at a fixed
affinity `local_cooling_floor` gives `pmin = 1 / (1 + e^Δ)`. (b) At a fixed distance `X` is at least linear in `ln (c₁ γ τ)`, and local
cooling needs `Δ > 2 ln (c₁ γ τ) / (d + 1)`. -/
theorem lifetime_scaling (d : ℕ) (hd : 1 ≤ d) (γ τ c₁ p pc X : ℝ) (hγ : 0 < γ) (hτ : 0 < τ) (hc : 0 < c₁) (hp : 0 < p) (hpc : p < pc)
    (hhalf : pc < 1 / 2) (hlong : 1 < c₁ * γ * τ) (hfail : c₁ * γ * (p / pc) ^ (((d : ℝ) + 1) / 2) ≤ 1 / τ)
    (hX : 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost p ≤ X) :
    2 * Real.log (c₁ * γ * τ) ≤ (d + 1) * Real.log (pc / p) ∧ 0 < checkCost pc ∧ checkCost pc ≤ checkCost p ∧
    (∀ pmin, 0 < pmin → pmin ≤ p → 2 * Real.log (c₁ * γ * τ) / Real.log (pc / pmin) ≤ d + 1 ∧ 3 / 4 * (d : ℝ) ^ 2 * γ * checkCost pc ≤ X ∧
      (1 ≤ 2 * Real.log (c₁ * γ * τ) / Real.log (pc / pmin) →
        3 / 4 * γ * checkCost pc * (2 * Real.log (c₁ * γ * τ) / Real.log (pc / pmin) - 1) ^ 2 ≤ X) ∧
      (3 ≤ d → 27 / 16 * γ * checkCost pc / Real.log (pc / pmin) ^ 2 * Real.log (c₁ * γ * τ) ^ 2 ≤ X)) ∧
    3 / 2 * γ * (1 - 2 * pc) * ((d : ℝ) ^ 2 / (d + 1)) * Real.log (c₁ * γ * τ) ≤ X ∧
    ∀ Δ, Real.log ((1 - p) / p) < Δ → 2 / (d + 1) * Real.log (c₁ * γ * τ) < Δ := by sorry

/-! ## Theorem 3.6 -/

section
variable {n : Type*} [Fintype n] [DecidableEq n]
section Families
variable {a : Type*} [Fintype a] [DecidableEq a] {ι : Type*}
/-- **Theorem 3.6 (1), families of codes with one constant.** The hypothesis `hM` says that `α₀ > 0` is a constant of the ordinary inequality for
all members of the family. That two-dimensional toric and surface codes and Abelian quantum doubles have one under the mixing hypotheses of
Stengele et al. is their theorem, it is not stated here. Then, for every initial state (pure, rank-deficient, or full rank), the relative entropy
to the Gibbs state falls at least as fast as `e^{-2 α₀ t}` under the passive evolution of every member. With recovery and ancillas the entropy
production of the noise, plus the sum of the trace expressions `entProd (𝓔 k) (σE k) ρ` of the recovery, is at least `2 α₀` times the divergence
of the joint distribution of the checks in `A`. If the checks are independent, the couplings on `A` are equal and the binary divergence of the mean
defect density is at least `c₀`, it is at least `2 α₀ |A| c₀`, which grows with the number of checks if `c₀ > 0`. In the Gibbs state the relative
entropy and the entropy production of the noise are zero. The `𝓔 k` are any linear maps with reference states `σE k` of full rank, and the only
other assumption is that this sum is not negative in this state. For GKLS generators with the invariant states `σE k` it is the entropy
production of the recovery, and `spohn` gives the assumption. -/
theorem uniform_floor (N m : ι → ℕ) (S : ∀ L, Checks (N L) (m L)) (J : ∀ L, Fin (m L) → ℝ) (β : ℝ) (𝓛 : ∀ L, Op (N L) →ₗ[ℂ] Op (N L))
    (h𝓛 : ∀ L, IsGKLS (𝓛 L)) (hinv : ∀ L, 𝓛 L (gibbs β ((S L).hamiltonian (J L))) = 0) (α₀ : ℝ) (hα : 0 < α₀)
    (hM : ∀ L, IsMLSI (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) α₀) (L : ι) :
    (∀ ρ : ℝ → Op (N L), IsEvolution (commutator ((S L).hamiltonian (J L)) + 𝓛 L) ρ → IsState (ρ 0) → ∀ t, 0 ≤ t →
      relEnt (ρ t) (gibbs β ((S L).hamiltonian (J L))) ≤ relEnt (ρ 0) (gibbs β ((S L).hamiltonian (J L))) * Real.exp (-(2 * α₀ * t))) ∧
    (∀ (τ : Matrix a a ℂ) (_ : IsFullState τ) {κ : Type*} [Fintype κ]
      (𝓔 : κ → Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ →ₗ[ℂ] Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ)
      (σE : κ → Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ) (ρ : Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ)
      (_ : IsFullState ρ) (_ : ∀ k, IsFullState (σE k)) (_ : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) ρ) (A : Finset (Fin (m L))),
      2 * α₀ * klDivergence ((S L).outcomes (traceSnd ρ) A) ((S L).outcomes (gibbs β ((S L).hamiltonian (J L))) A) ≤
        entProd (ampl (𝓛 L)) (gibbs β ((S L).hamiltonian (J L)) ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ ∧
      ∀ J₀ c₀ : ℝ, (S L).Independent → (∀ b ∈ A, J L b = J₀) → A.Nonempty →
        c₀ ≤ binaryKL ((∑ b ∈ A, (S L).defect (traceSnd ρ) b) / A.card) (1 / (1 + Real.exp (2 * β * J₀))) →
        2 * α₀ * A.card * c₀ ≤ entProd (ampl (𝓛 L)) (gibbs β ((S L).hamiltonian (J L)) ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ) ∧
    relEnt (gibbs β ((S L).hamiltonian (J L))) (gibbs β ((S L).hamiltonian (J L))) = 0 ∧
    entProd (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) (gibbs β ((S L).hamiltonian (J L))) = 0 := by sorry
end Families

/-- **Theorem 3.6 (2), the constant and the spectral gap** (Kastoryano and Temme, proved in the library). If a traceless Hermitian
`Y ≠ 0` decays with the rate `gap`, `𝓛(Y) = -gap Y`, then every constant in the modified logarithmic Sobolev inequality is at most `gap`.
This holds for every such rate, so in particular for the smallest one. For a generator that is self-adjoint for a weighted inner product and has
only one invariant state, this is the spectral gap. In general the gap can belong to a complex eigenvalue, and then the theorem does not speak about it. -/
theorem mlsi_le_gap (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0) (α : ℝ)
    (hM : IsMLSI 𝓛 σ α) (Y : Matrix n n ℂ) (hY : Y.IsHermitian) (hY0 : Y ≠ 0) (hYt : Y.trace = 0) (gap : ℝ) (hgap : 𝓛 Y = -(gap : ℂ) • Y) :
    α ≤ gap := by sorry

section Families
variable {a : Type*} [Fintype a] [DecidableEq a] {ι : Type*}
/-- **Theorem 3.6 (2), collapse of the bound.** `L ≥ 1` is the linear size. If a decay rate `gap L` is at most `C e^{-c β L^κ}` with
`β, c, κ > 0` (the paper has this for a free-energy bottleneck, which is not formalized), then every constant `α L` of the ordinary inequality is
at most that. If the number of qubits and the norm of the Hamiltonian are at most `C' L^D`, then for every family of states (pure, rank-deficient,
or full rank) the lower bound `2 α_L D(ρ ‖ ρ_th)` of Theorem 3.4 (2) is at most an explicit number that tends to zero. `Examples.lean` has a simple
growing family that fulfils all hypotheses: no checks, Hamiltonian zero, and a noise whose rate decays with `L`. -/
theorem mlsi_collapse (N m : ℕ → ℕ) (S : ∀ L, Checks (N L) (m L)) (J : ∀ L, Fin (m L) → ℝ) (β : ℝ) (hβ : 0 < β) (𝓛 : ∀ L, Op (N L) →ₗ[ℂ] Op (N L))
    (h𝓛 : ∀ L, IsGKLS (𝓛 L)) (hinv : ∀ L, 𝓛 L (gibbs β ((S L).hamiltonian (J L))) = 0) (α : ℕ → ℝ)
    (hM : ∀ L, IsMLSI (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) (α L)) (gap : ℕ → ℝ) (Y : ∀ L, Op (N L))
    (hY : ∀ L, (Y L).IsHermitian ∧ Y L ≠ 0 ∧ (Y L).trace = 0 ∧ 𝓛 L (Y L) = -(gap L : ℂ) • Y L) (C c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hgap : ∀ L : ℕ, 1 ≤ L → gap L ≤ C * Real.exp (-(c * β * (L : ℝ) ^ κ))) (h : ℕ → ℝ) (C' : ℝ) (D : ℕ)
    (hN : ∀ L : ℕ, 1 ≤ L → (N L : ℝ) ≤ C' * (L : ℝ) ^ D) (hh : ∀ L : ℕ, 1 ≤ L → h L ≤ C' * (L : ℝ) ^ D)
    (hH : ∀ L, ((h L : ℂ) • 1 - (S L).hamiltonian (J L)).PosSemidef ∧ ((h L : ℂ) • 1 + (S L).hamiltonian (J L)).PosSemidef) :
    (∀ L : ℕ, α L ≤ gap L) ∧ (∀ L : ℕ, 1 ≤ L → α L ≤ C * Real.exp (-(c * β * (L : ℝ) ^ κ))) ∧
    ∀ ρ : ∀ L, Op (N L), (∀ L, IsState (ρ L)) →
      (∀ L : ℕ, 1 ≤ L → 2 * α L * relEnt (ρ L) (gibbs β ((S L).hamiltonian (J L))) ≤
        2 * |C| * Real.exp (-(c * β * (L : ℝ) ^ κ)) * ((Real.log 2 + 2 * β) * (C' * (L : ℝ) ^ D))) ∧
      Tendsto (fun L : ℕ => 2 * |C| * Real.exp (-(c * β * (L : ℝ) ^ κ)) * ((Real.log 2 + 2 * β) * (C' * (L : ℝ) ^ D))) atTop (𝓝 0) := by sorry
end Families
end
end MemoryThermodynamics
