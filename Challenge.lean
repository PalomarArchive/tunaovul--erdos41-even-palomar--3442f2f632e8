/-
`Erdos41.NtupleCondition` below is copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjectures/ErdosProblems/41.lean`
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Erdős Problem #41 for even `h` (`B_{2k}` sets are thin): statement

Call `A ⊆ ℕ` a `B_h` set if any two multisets of `h` elements of `A` with the same sum are equal.
Erdős proved that an infinite `B_2` (Sidon) set satisfies
`liminf_{N → ∞} |A ∩ [1, N]| / N ^ (1/2) = 0`, Nash proved the analogue for `B_4` sets, and Chen
proved it for `B_{2k}` sets for every `k ≥ 1` (Acta Arith. 64 (1993), 325–330; the case is
credited on erdosproblems.com/41 to his note in J. Number Theory 56 (1996), 1–3). Erdős Problem
#41 asks the same question for `h = 3`; odd `h` is open.

`Erdos41Even.erdos_41_variants_even` states the even case: for every `k ≥ 1` and every infinite
`B_{2k}` set `A ⊆ ℕ`, `liminf_{N → ∞} |A ∩ [1, N]| / N ^ (1 / (2k)) = 0`.

## Conventions

* `Erdos41.NtupleCondition A n` means that any two multisets of `n` elements of `A` with equal sums
  are equal. It is the definition of google-deepmind/formal-conjectures (commit 54914c8e,
  `FormalConjectures/ErdosProblems/41.lean`), restated here in the same source form because a
  Challenge may import only Mathlib. Comparator checks that it is the same term as the copy used
  by the proof. Summands may repeat, as in the literature's definition of a `B_h` sequence.
* The `liminf` has the same form as in formal-conjectures' `Erdos41.erdos_41` (the open case
  `h = 3`). The count `(A ∩ Set.Icc 1 N).ncard` starts at `1`, so `0 ∈ A` changes nothing.
* Lean's `liminf` on `ℝ` is `0` by convention when the set of eventual lower bounds is unbounded.
  Here the ratio is bounded (`|A ∩ [1, N]| ^ (2k) ≤ (2k)! (2kN + 1)`), so the `liminf` has its
  usual meaning and the statement is not vacuous.
* `k = 0` is excluded: the condition is then empty and every set satisfies it. `k = 1` is Erdős's
  theorem, stated in formal-conjectures as `Erdos41.erdos_41.variants.pairwise` with `√N`.
* The type of `erdos_41_variants_even` is, byte for byte, the body of the proposition
  `Erdos41Even.statement` in `Erdos41Even/Statement.lean`, the statement the proof development
  proves (`Erdos41Even.erdos41_even : Erdos41Even.statement`). It is the type of the planned
  formal-conjectures declaration `Erdos41.erdos_41.variants.even`, written with `∀` and `→` in
  place of named binders.
-/

@[expose] public section

namespace Erdos41
variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.

Multisets allow a summand to occur more than once, while multiset equality identifies precisely the
trivial coincidences obtained by reordering the summands.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

end Erdos41

namespace Erdos41Even

/-- **Erdős Problem #41 for even `h` (Chen's theorem).** For every `k ≥ 1`, an infinite set
`A ⊆ ℕ` in which the sum of `2k` elements determines the summands (up to order, repetition
allowed) satisfies `liminf_{N → ∞} |A ∩ [1, N]| / N ^ (1 / (2k)) = 0`. -/
theorem erdos_41_variants_even :
  ∀ k : ℕ, 1 ≤ k → ∀ A : Set ℕ, Erdos41.NtupleCondition A (2 * k) → A.Infinite →
    Filter.atTop.liminf
      (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / (2 * k : ℝ))) = 0 := by
  sorry

end Erdos41Even
