module

public import Erdos41Even.Statement
public import Erdos41Even.Defs
public import Erdos41Even.Count
public import Erdos41Even.Energy
public import Erdos41Even.Analytic
public import Erdos41Even.Proof

/-!
# Erdős Problem #41 for even `h`

`Erdos41Even.statement` says that for every `k ≥ 1` an infinite `B_{2k}` set `A ⊆ ℕ` has
`liminf |A ∩ [1, N]| / N ^ (1 / (2k)) = 0`. `Erdos41Even.erdos41_even` is its proof.
-/
