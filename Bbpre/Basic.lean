import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Prod.Basic

/-!
# Bisexual Branching Process in Random Environment (BBPRE)

This file formalizes the definition of a bisexual branching process in a random environment
with mating function L(x, y, z) = min(x, y), following the definition in the paper.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

-- Non-negative integers
abbrev ℕ₀ := ℕ

/-!
## Mating Function

The mating function L(x, y, z) = min(x, y) determines how many couples are formed
from x females and y males in environment z.
-/
def matingFunction (x y : ℕ₀) (_z : ℝ) : ℕ₀ := min x y

/-!
## Random Environment

A sequence of independent and identically distributed random variables
representing the random environment at each generation.
-/
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

structure RandomEnvironment (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] where
  η : ℕ → Ω → ℝ
  -- Each η n is measurable
  measurable : ∀ n, Measurable (η n)
  -- The sequence is mutually independent (all variables together are independent)
  indep : iIndepFun η volume
  -- All variables are identically distributed
  ident_distrib : ∀ n m, IdentDistrib (η n) (η m) volume volume

/-!
## Offspring Random Vectors

For each generation n and couple j, (F n j, M n j) represents the number of
female and male offspring produced by couple j in generation n.
-/
structure OffspringVectors (Ω : Type*) [MeasureSpace Ω] [StandardBorelSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (env : RandomEnvironment Ω) where
  F : ℕ → ℕ → Ω → ℕ₀  -- Female offspring
  M : ℕ → ℕ → Ω → ℕ₀  -- Male offspring
  -- Each F n j and M n j is measurable
  measurable_F : ∀ n j, Measurable (F n j)
  measurable_M : ∀ n j, Measurable (M n j)
  -- For fixed n, the pairs {(F n j, M n j) | j > 0} are conditionally independent
  -- given η_n. This means that for any distinct j, k, the pairs are independent
  -- when conditioned on the value of η_n.
  -- For fixed n, all pairs are conditionally independent given η_n
  cond_indep_given_env : ∀ n,
    let m' : MeasurableSpace Ω := MeasurableSpace.comap (env.η n) (borel ℝ)
    let hm' : m' ≤ MeasureSpace.toMeasurableSpace := Measurable.comap_le (env.measurable n)
    iCondIndepFun m' hm' (fun j => fun ω => (F n j ω, M n j ω)) volume
  -- For fixed n, all pairs are identically distributed given η_n.
  -- This means that for any j, k, the conditional distribution of (F n j, M n j)
  -- given η_n equals that of (F n k, M n k) given η_n.
  -- Formally: for any measurable set A, the conditional probability that
  -- (F n j, M n j) ∈ A given η_n equals the conditional probability that
  -- (F n k, M n k) ∈ A given η_n, almost everywhere.
  cond_ident_distrib : ∀ n j k,
    let m' : MeasurableSpace Ω := MeasurableSpace.comap (env.η n) (borel ℝ)
    ∀ A : Set (ℕ₀ × ℕ₀), MeasurableSet A →
      (volume⟦{ω | (F n j ω, M n j ω) ∈ A} | m'⟧) =ᵐ[volume]
      (volume⟦{ω | (F n k ω, M n k ω) ∈ A} | m'⟧)
  -- Vectors for different n are independent (unconditionally)
  indep_across_generations : ∀ n m, n ≠ m →
    ∀ j k, IndepFun (fun ω => (F n j ω, M n j ω)) (fun ω => (F m k ω, M m k ω)) volume

/-!
## BBPRE Process Definition

A bisexual branching process in a random environment (BBPRE) is defined as:
- N₀ = N (initial number of couples)
- N_{n+1} = L(∑_{j=1}^{N_n} F_{n+1,j}, ∑_{j=1}^{N_n} M_{n+1,j}, η_{n+1})

where L is the mating function (in our case, L(x, y, z) = min(x, y)).
-/
structure BBPRE (Ω : Type*) [MeasureSpace Ω] [StandardBorelSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] where
  env : RandomEnvironment Ω
  offspring : OffspringVectors Ω env
  N_init : ℕ₀  -- Initial number of couples N
  -- The process N : ℕ → Ω → ℕ₀
  N : ℕ → Ω → ℕ₀
  -- Initial condition: N 0 = N_init (constant function)
  N_zero : ∀ ω, N 0 ω = N_init
  -- Recurrence relation: N_{n+1} = L(∑_{j=1}^{N_n} F_{n+1,j}, ∑_{j=1}^{N_n} M_{n+1,j}, η_{n+1})
  -- We need to handle the sum with random upper bound N_n
  N_succ : ∀ n ω,
    let k := N n ω
    let total_F := Finset.sum (Finset.range k) (fun j => (offspring.F (n + 1) j) ω)
    let total_M := Finset.sum (Finset.range k) (fun j => (offspring.M (n + 1) j) ω)
    N (n + 1) ω = matingFunction total_F total_M ((env.η (n + 1)) ω)
