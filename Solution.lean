module

public import Erdos41Even

/-!
# Erdős Problem #41 for even `h` (`B_{2k}` sets are thin): proof

The proof development is in `Erdos41Even/`, and `Erdos41Even/Proof.lean` proves
`Erdos41Even.erdos41_even : Erdos41Even.statement`. The type of
`Erdos41Even.erdos_41_variants_even` below is the body of `Erdos41Even.statement`
(`Erdos41Even/Statement.lean`), so the proof is that theorem. `Erdos41.NtupleCondition`, copied
from formal-conjectures, is in `Erdos41Even/Statement.lean`.

Comparator checks that `Erdos41Even.erdos_41_variants_even` has the same type here as in
`Challenge.lean`, that the definitions it uses agree, and that the proof uses only `propext`,
`Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos41Even

/-- **Erdős Problem #41 for even `h` (Chen's theorem).** See `Challenge.lean`. -/
theorem erdos_41_variants_even :
  ∀ k : ℕ, 1 ≤ k → ∀ A : Set ℕ, Erdos41.NtupleCondition A (2 * k) → A.Infinite →
    Filter.atTop.liminf
      (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / (2 * k : ℝ))) = 0 :=
  erdos41_even

end Erdos41Even
