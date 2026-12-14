# Erdős problem #41 for even h in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of the
even case of [Erdős problem #41](https://www.erdosproblems.com/41): for every $k \ge 1$, an
infinite $B_{2k}$ set $A \subseteq \mathbb{N}$ satisfies
$\liminf_{N\to\infty} |A \cap [1,N]| / N^{1/(2k)} = 0$. The theorem is due to Erdős ($h = 2$),
Nash ($h = 4$) and Chen (every even $h$). The odd case, which contains the question for $h = 3$ as
Erdős posed it, is open; this entry does not address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
def Erdos41.NtupleCondition {α : Type} [AddCommMonoid α] (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

theorem Erdos41Even.erdos_41_variants_even :
  ∀ k : ℕ, 1 ≤ k → ∀ A : Set ℕ, Erdos41.NtupleCondition A (2 * k) → A.Infinite →
    Filter.atTop.liminf
      (fun N => (A ∩ Set.Icc 1 N).ncard / (N : ℝ) ^ (1 / (2 * k : ℝ))) = 0
```

`Erdos41.NtupleCondition A n` says that two multisets of `n` elements of `A` with the same sum are
equal, so summands may repeat. It is the definition of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `54914c8e4fcb429392af49d784274db329ae9feb` (`FormalConjectures/ErdosProblems/41.lean`),
copied in the same source form. The `liminf` has the same form as in formal-conjectures'
`Erdos41.erdos_41`, the open case $h = 3$; the theorem's type is that of a planned
formal-conjectures declaration `Erdos41.erdos_41.variants.even`, written with `∀` and `→` in place
of named binders.

For $k = 1$ the statement is Erdős's theorem on Sidon sets. The set $A$ may contain $0$, which
changes nothing, since the count starts at $1$. Lean's `liminf` on $\mathbb{R}$ is $0$ by convention
when the set of eventual lower bounds is unbounded; here the ratio is bounded, because
$|A \cap [1,N]|^{2k} \le (2k)!\,(2kN + 1)$, so `liminf` has its usual meaning.

## Layout

- `Challenge.lean`: the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos41Even.erdos41_even`.
- `Erdos41Even/Statement.lean`: the copied definition and `Erdos41Even.statement`, whose body is the
  type of `erdos_41_variants_even`.
- `Erdos41Even/Defs.lean`, `Count.lean`, `Energy.lean`, `Analytic.lean`, `Proof.lean`: the proof
  (about 650 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

The proof follows Rackham and Šarka (*$B_h$ sequences in higher dimensions*, 2010, Theorem 3.1,
case $d = 1$), adapted to the statement $\liminf = 0$. Write $h = 2k$ and suppose that
$A(N)^h \ge \delta N$ for all large $N$, where $A(N) = |A \cap [1,N]|$ and $\delta > 0$.

1. A trivial bound. The $h$-multisets of $A \cap [1,N]$ have distinct sums at most $hN$, so
   $A(N)^h \le h!\,(hN + 1)$ (`Count.lean`).
2. Blocks. Fix $v$ and put $n = v^{2k-1}$. Sort the $k$-multisets of $A \cap [1, vn]$ into blocks
   by $\lfloor \Sigma X / (kn + 1) \rfloor$ and let $c_i$ be the size of block $i$. The first $j$
   blocks contain every $k$-multiset of $A \cap [1, jn]$, so
   $(c_0 + \dots + c_{j-1})^2 \ge (\delta n / k!^2)\, j$ for $1 \le j \le v$.
3. An energy bound. $\sum_i c_i^2 \le K n$ with $K$ depending only on $k$: two multisets in one block
   with no common element are determined by the difference of their sums, by the $B_{2k}$ property;
   pairs with a common element are few by step 1 (`Energy.lean`).
4. Summation by parts. Steps 2 and 3 give $\delta H_v \le 4\,k!^2 K$ for every large $v$, where $H_v$
   is the $v$-th harmonic number (`Analytic.lean`). This is false, so for every $\varepsilon > 0$
   the ratio is below $\varepsilon$ infinitely often, and the `liminf` is $0$ (`Proof.lean`).

The proof does not use the hypothesis that $A$ is infinite.

This repository is a port of
[erdos41-even-lean](https://github.com/tunaovul/erdos41-even-lean/tree/c3270acbcecfd21a73402d2869f71445d6ace4f9)
(Lean v4.33.1, built against formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the
module system. The mathematical argument and the proof text are unchanged. The changes are:

- `Erdos41.NtupleCondition` is copied into `Erdos41Even/Statement.lean` instead of being imported
  from formal-conjectures.
- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`#print axioms Erdos41Even.erdos_41_variants_even` gives exactly `propext`, `Classical.choice` and
`Quot.sound`.

## Provenance and AI use

The proof was written by AI agents (Claude Fable 5.2 for the proof; Claude Opus 5.5 for the
literature dossier, a review of the proof route, cleanup and this port) in Claude Code, inside a
research harness with a locked statement, kernel-checked verification and standard axioms only. No
human wrote the Lean proof; the human maintainer chose the target and approved the formal statement
before any proving. See `formalization.yaml` for details.

## References

- S. Chen, *On Sidon sequences of even orders*, Acta Arith. 64 (1993), 325–330.
  [doi:10.4064/aa-64-4-325-330](https://doi.org/10.4064/aa-64-4-325-330)
- S. Chen, *A note on $B_{2k}$ sequences*, J. Number Theory 56 (1996), 1–3.
  [doi:10.1006/jnth.1996.0001](https://doi.org/10.1006/jnth.1996.0001)
- J. C. M. Nash, *On $B_4$-sequences*, Canad. Math. Bull. 32 (1989), 446–449.
  [doi:10.4153/CMB-1989-064-2](https://doi.org/10.4153/CMB-1989-064-2)
- L. Rackham and P. Šarka, *$B_h$ sequences in higher dimensions*, Electron. J. Combin. 17 (2010),
  R35. [doi:10.37236/306](https://doi.org/10.37236/306)
- [Erdős problem #41](https://www.erdosproblems.com/41)

## Licence

Apache-2.0 (`LICENSE`). `Erdos41.NtupleCondition` is copied from formal-conjectures (Apache-2.0,
copyright The Formal Conjectures Authors).
