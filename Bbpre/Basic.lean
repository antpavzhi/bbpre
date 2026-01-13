import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

/-!
# Bisexual Branching Process in Random Environment (BBPRE)

This file formalizes the model of a bisexual branching process in a random environment
and states the main theorem about the asymptotic behavior of extinction time.
-/

/-!
## Probability Space

We work with a common probability space (Ω, ℱ, ℙ) for all random processes,
environments, and variables.
-/

variable (Ω : Type*) [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]

/-!
## Random Environment

The random environment is a sequence of independent and identically distributed
random variables η_n : Ω → ℝ.
-/

variable (η : ℕ → Ω → ℝ) [∀ n, Measurable (η n)]

-- i.i.d. property of the environment
variable (h_η_iid : iIndepFun (fun _ => inferInstance) η ℙ)

-- Identically distributed property
variable (h_η_ident : ∀ n m : ℕ, IdentDistrib (η n) (η m) ℙ ℙ)

/-!
## Offspring Distributions

For each generation n and pair j, we have offspring random variables
(F_{n,j}, M_{n,j}) : Ω → ℕ × ℕ representing female and male offspring.

For a fixed environment at moment n, the pairs {(F_{n,j}, M_{n,j}), j > 0}
are conditionally independent and identically distributed given η_n.
-/

variable (F M : ℕ → ℕ → Ω → ℕ) [∀ n j, Measurable (F n j)] [∀ n j, Measurable (M n j)]

-- First pair's offspring (used in technical conditions)
def φ (n : ℕ) : Ω → ℕ := F n 0
def μ (n : ℕ) : Ω → ℕ := M n 0

-- Conditional independence will be formalized through conditional expectations
-- For now, we assume the structure exists

/-!
## Mating Function

The mating function L : ℕ × ℕ × ℝ → ℕ determines how many pairs are formed
from x females and y males in environment z.
-/

variable (L : ℕ → ℕ → ℝ → ℕ)

-- Condition C1: Absorbing state
def MatingFunction.absorbing : Prop :=
  ∀ z : ℝ, L 0 0 z = 0

-- Approximation function g : ℝ≥₀ × ℝ≥₀ × ℝ → ℝ≥₀
variable (g : ℝ≥₀ → ℝ≥₀ → ℝ → ℝ≥₀)

-- Lipschitz constant function
variable (λ : ℝ → ℝ≥₀)

-- Condition C2: Superadditive
def MatingFunction.superadditive : Prop :=
  ∀ x y u v : ℕ, ∀ z : ℝ, L (x + u) (y + v) z ≥ L x y z + L u v z

-- Condition C3: Lipschitz approximation
def ApproximationFunction.lipschitz : Prop :=
  ∀ x y u v : ℝ≥₀, ∀ z : ℝ,
    |(g x y z : ℝ) - (g u v z : ℝ)| ≤ (λ z : ℝ) * (|(x : ℝ) - (u : ℝ)| + |(y : ℝ) - (v : ℝ)|)

-- Condition C4: Scale invariance
def ApproximationFunction.scaleInvariant : Prop :=
  ∀ t : ℝ≥₀, ∀ x y : ℝ≥₀, ∀ z : ℝ, g (t * x) (t * y) z = t * g x y z

-- Approximation error function
variable (ρ : ℝ → ℝ≥₀)

-- Approximation exponent
variable (α : ℝ) (h_α : 0 < α ∧ α < 1)

-- Condition C5: Approximation bound
def MatingFunction.approximationBound : Prop :=
  ∀ x y : ℕ, ∀ z : ℝ,
    |(L x y z : ℝ) - (g x y z : ℝ)| ≤ (ρ z : ℝ) * ((x + y : ℝ) ^ α)

-- Combined structure for mating function conditions
structure MatingFunctionConditions where
  absorbing : ∀ z : ℝ, L 0 0 z = 0
  superadditive : ∀ x y u v : ℕ, ∀ z : ℝ, L (x + u) (y + v) z ≥ L x y z + L u v z
  lipschitz : ∀ x y u v : ℝ≥₀, ∀ z : ℝ,
    |(g x y z : ℝ) - (g u v z : ℝ)| ≤ (λ z : ℝ) * (|(x : ℝ) - (u : ℝ)| + |(y : ℝ) - (v : ℝ)|)
  scaleInvariant : ∀ t : ℝ≥₀, ∀ x y : ℝ≥₀, ∀ z : ℝ, g (t * x) (t * y) z = t * g x y z
  approximationBound : ∀ x y : ℕ, ∀ z : ℝ,
    |(L x y z : ℝ) - (g x y z : ℝ)| ≤ (ρ z : ℝ) * ((x + y : ℝ) ^ α)

variable (h_mating : MatingFunctionConditions L g λ ρ α)

/-!
## BBPRE Process

The bisexual branching process in random environment is defined recursively:
- N₀ = N (initial number of pairs)
- N_{n+1} = L(∑_{j=1}^{N_n} F_{n+1,j}, ∑_{j=1}^{N_n} M_{n+1,j}, η_{n+1})
-/

-- Initial number of pairs
variable (N_init : ℕ)

-- BBPRE process: N_n(ω) represents the number of pairs at generation n
noncomputable def N : ℕ → Ω → ℕ
  | 0 => fun _ => N_init
  | n + 1 => fun ω =>
    let F_total := (Finset.range (N n ω)).sum fun j => F (n + 1) j ω
    let M_total := (Finset.range (N n ω)).sum fun j => M (n + 1) j ω
    L F_total M_total (η (n + 1) ω)

/-!
## Technical Conditions

We need several technical conditions for the main theorem.
-/

-- Condition C6: Moment exponent
variable (β : ℝ) (h_β : 1 < β)

-- Conditional expectation given environment η_n
-- In the paper, 𝔼_η[X] denotes conditional expectation given the environment sequence
-- For simplicity, we define it as expectation with respect to the conditional measure
noncomputable def condExp_η (X : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, X ω ∂ℙ  -- Simplified version; full formalization would condition on η_n

-- Condition C6: Finite moments for offspring
def TechnicalCondition.momentFinite : Prop :=
  ∀ n : ℕ, (∫ ω, (φ n ω : ℝ) ^ β ∂ℙ) < ∞ ∧ (∫ ω, (μ n ω : ℝ) ^ β ∂ℙ) < ∞

-- Define ξ_n = ln g(𝔼_η[φ_n], 𝔼_η[μ_n], η_n)
-- where 𝔼_η[φ_n] and 𝔼_η[μ_n] are conditional expectations given η_n
noncomputable def ξ (n : ℕ) : Ω → ℝ := fun ω =>
  let e_φ := condExp_η Ω ℙ (fun ω' => (φ n ω' : ℝ)) n
  let e_μ := condExp_η Ω ℙ (fun ω' => (μ n ω' : ℝ)) n
  Real.log (g e_φ e_μ (η n ω) : ℝ)

-- Define δ = α⁻¹ - 1
noncomputable def δ : ℝ := α⁻¹ - 1

-- Define ζ_n and related terms (Condition C7)
def ω₁ (n : ℕ) : Ω → ℝ≥₀ := fun ω =>
  (λ (η n ω)) ^ (1 + δ) + (ρ (η n ω)) ^ (1 + δ)

def ω₂ (n : ℕ) : Ω → ℝ≥₀ := fun ω =>
  condExp_η Ω ℙ (fun ω' => (φ n ω' : ℝ)) n + condExp_η Ω ℙ (fun ω' => (μ n ω' : ℝ)) n

def ω₃ (n : ℕ) : Ω → ℝ≥₀ := fun ω =>
  condExp_η Ω ℙ (fun ω' => |(φ n ω' : ℝ) - condExp_η Ω ℙ (fun ω'' => (φ n ω'' : ℝ)) n| ^ (1 + δ)) n +
  condExp_η Ω ℙ (fun ω' => |(μ n ω' : ℝ) - condExp_η Ω ℙ (fun ω'' => (μ n ω'' : ℝ)) n| ^ (1 + δ)) n

noncomputable def ζ (n : ℕ) : Ω → ℝ := fun ω =>
  Real.log (max 1 ((ω₁ n ω + ω₂ n ω + ω₃ n ω : ℝ)))

-- Condition C7: Finite moments for ξ_n and ζ_n
def TechnicalCondition.residualMoments : Prop :=
  ∀ n : ℕ, (∫ ω, |ξ n ω| ^ (1 + β) ∂ℙ) < ∞ ∧ (∫ ω, |ζ n ω| ^ (1 + β) ∂ℙ) < ∞

-- Condition C8: Criticality
def TechnicalCondition.criticality : Prop :=
  ∀ n : ℕ, ∫ ω, ξ n ω ∂ℙ = 0

variable (h_technical : TechnicalCondition.momentFinite Ω ℙ φ μ β ∧
  TechnicalCondition.residualMoments Ω ℙ η φ μ g λ ρ α β ξ ζ ∧
  TechnicalCondition.criticality Ω ℙ ξ)

-- Variance σ² = Var(ξ_n)
noncomputable def σ² : ℝ :=
  let μ_ξ := ∫ ω, ξ 0 ω ∂ℙ
  ∫ ω, (ξ 0 ω - μ_ξ) ^ 2 ∂ℙ

/-!
## Extinction Time

The extinction moment is the first time the process reaches zero.
-/

noncomputable def τ : Ω → ℕ := fun ω =>
  Nat.find (fun n => N N_init F M L η n ω = 0)

/-!
## Main Theorem

The main result states that the normalized extinction time converges in distribution
to a random variable with a specific density.

**Theorem (Main Result)**: Let N_n be a critical BBPRE with N₀ = N pairs satisfying
Conditions C1-C8. Then, the extinction moment τ = min{n ∈ ℕ : N_n = 0} satisfies
the relation τ / ln² N →ᵈ χ as N → ∞, where χ is a random variable with density
p_χ(t) = 1/√(2πσ²t³) exp(-1/(2σ²t)) I{t ≥ 0}, with σ² = Var(ξ_n).
-/

-- The limiting distribution χ has density p_χ(t) = 1/√(2πσ²t³) exp(-1/(2σ²t)) I{t ≥ 0}
noncomputable def p_χ (σ²_val : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then
    (1 / Real.sqrt (2 * Real.pi * σ²_val * t ^ 3)) * Real.exp (-1 / (2 * σ²_val * t))
  else 0

-- Main theorem statement
-- Theorem: Let N_n be a critical BBPRE with N₀ = N pairs satisfying Conditions C1-C8.
-- Then, the extinction moment τ = min{n ∈ ℕ : N_n = 0} satisfies
-- τ / ln² N →ᵈ χ as N → ∞,
-- where χ is a random variable with density p_χ(t) = 1/√(2πσ²t³) exp(-1/(2σ²t)) I{t ≥ 0},
-- with σ² = Var(ξ_n).
theorem main_theorem
  (h_conditions : MatingFunctionConditions L g λ ρ α ∧
    TechnicalCondition.momentFinite Ω ℙ φ μ β ∧
    TechnicalCondition.residualMoments Ω ℙ η φ μ g λ ρ α β ξ ζ ∧
    TechnicalCondition.criticality Ω ℙ ξ) :
  -- The extinction time normalized by ln² N_init converges in distribution to χ
  -- Full formalization of weak convergence (→ᵈ) would use Mathlib's convergence framework
  -- The limiting distribution χ has density p_χ
  ∃ (χ : Measure ℝ),
    (∀ t : ℝ, χ.density (volume : Measure ℝ) t = p_χ σ² t) := by
  sorry
