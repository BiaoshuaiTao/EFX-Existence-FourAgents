# Four agents and additive goods in Lean 4

**Result.** On a finite set of goods, any four nonnegative additive valuations admit a complete EFX allocation. All goods are assigned exactly once. For each ordered pair of agents, deleting any single good from the other receipt leaves a bundle worth no more than the observer's own receipt. Goods worth zero to that observer are included in the test. When there are at least four goods, the receipts can all be nonempty.

[FourEFX.lean](EFX4/FourEFX.lean) states both theorems using `Finset`, finite sums and real prices. There is no hypothesis of a bound on the number of goods, a ranking shared by the agents, distinct bundle prices, a fifth agent, or a spare good. In particular the statement uses the strong deletion convention.

```lean
theorem Fair.four_agent_efx (G : Type) [Fintype G] [DecidableEq G]
    (v : Fin 4 → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X : Fin 4 → Finset G, (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j : Fin 4, ∀ g ∈ X j,
        (∑ a ∈ (X j).erase g, v i a) ≤ ∑ a ∈ X i, v i a
```

See `Fair.four_agent_efx_seated` for the nonempty guarantee.

## Source and scope

This formalization verifies the argument of the supplied **EFX4 research project**, through the data-only version prepared during the review. Credit for the underlying argument belongs with that manuscript. The Lean checker, proof translation and reductions in this package were developed for the review. The proof below checks all 484 declarations in the supplied version, including later auxiliary declarations. The theorem of interest is declaration 471 in [the index](EFX4/data/names.tsv). The final argument uses only declarations up to and including 471.

The finite data encode proofs with arbitrary sets and arbitrary real prices. Checking their validity proves the universally quantified theorem. No finite-size extrapolation or appeal to a solver result is part of the proof. No general conclusion about five or more agents follows. The question of satisfying a chosen subset of counterexample conditions is a logically separate problem.

## Verify

Use Lean and Mathlib `v4.19.0`. In a fresh extraction, with Elan, Lake and Git available, run

```text
lake update
lake exe cache get
lake build
```

The initial dependency download can be large. [Reproduction notes](REPRODUCE.md) give a second entry point using an already provisioned Mathlib environment, a concurrency limit and a clean output directory. No SMT solver is needed. There is no need to run any file in `conversion/`.

## What is trusted

The development uses Lean's `native_decide` for the finite computations. This adds `Lean.ofReduceBool` to the standard foundational dependencies `propext`, `Classical.choice`, and `Quot.sound`. Verification therefore relies on Lean's evaluator and compiler for those computations. The correctness of the abstract proof checker (`Fair.Script.sound`) and the passage from the explicit generic claim to the full theorem (`Fair.from_certificate`) have only the three standard dependencies. The final module prints the axiom reports. No `sorry`, proof supplied by an external solver, or additional fair-division axiom is used.

The file generator and the data are untrusted inputs to a proved checker. A separate Python checker for the same research argument is in the companion `EFX4_exact.zip`. It can help audit the computations without using Lean. Both checks originate in the same mathematical proof. Independent scrutiny of the statement and the implementation remains valuable.

## Reading the result

1. Start with [FourEFX](EFX4/FourEFX.lean), [Generic](EFX4/Generic.lean), and [Target](EFX4/Target.lean). The target is specified independently of the proof file. [Marked](EFX4/Marked.lean) decodes the hypotheses and the four parts.
2. [Approximation](EFX4/Approximation.lean) and [Marker](EFX4/Marker.lean) handle arbitrary valuations, including ties and zero prices. [Nonempty](EFX4/Nonempty.lean) gives the stronger guarantee.
3. For a map of the formal proof and the central invariants see [DESIGN.md](DESIGN.md). For a mathematical exposition of the 471-declaration argument, use the companion review edition of the EFX4 manuscript.
