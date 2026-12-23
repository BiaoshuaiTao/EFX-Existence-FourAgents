# How the Lean proof works

The existence argument is the EFX4 argument in the research manuscript. The formalization is a verified proof reader. It is intended to let a reader separate three questions.

* Does an untrusted finite proof pass a precise calculus?
* Is every rule of the calculus valid for an arbitrary finite set and additive valuations?
* Does the conclusion of the exact statement checked imply complete EFX with ties and zero prices?

All three questions are answered inside Lean. The only specialized computational trust comes from `native_decide` in the individual batches, in identifying an explicitly written statement with a catalog entry, and in diagnostics on the catalog.

## The actual theorem

In `EFX4/FourEFX.lean` the agents form `Fin 4` and the goods form an arbitrary finite type `G` with decidable equality. This is the ordinary finite-set representation. The receipts form a function `X : Fin 4 → Finset G`. The clause `∀ g, ∃! i, g ∈ X i` expresses both full allocation and pairwise disjointness. The deletion inequality is stated on the raw individual prices, with neither strict positivity nor genericity assumptions. The same-agent comparison is harmless and is also proved.

## Extracting the 471st statement

`Target.lean` gives a short explicit term for the entry at zero-based index 470. The input sets are a supply \(M\) and a singleton \(Z\) outside it. For two disjoint subsets \(A,B\) of \(M\), in each row it rules out
\[
                  v(B)<v(A)\le v(B)+v(Z).
\]
The outputs are three successive subsets \(A,B,C\) of the remaining supply. The fourth is \(M\setminus(A\cup B\cup C)\). The twelve tests compare each receipt to every other receipt after its cheapest good is deleted, in the observing row. For the empty bundle the largest deletion value is defined as zero. The entry uses an unusual ordering of these tests because of proof-term sharing. `Generic.decoded`, spelled `Fair.Four.decoded` in Lean, proves that all ordered pairs of distinct agents are covered.

The extra good never belongs to \(M\). It cannot be used to make any of the four receipts larger. `Marker.lean` realizes this by representing genuine goods as `some g` and the extra good as `none`.

For each original row, take a positive number smaller than every strict gap between original bundle prices. Such a number exists by finiteness, even if there are no strict comparisons. Increase each good's price by less than this number divided by \(1+|M|\). At each successive good, avoid the countably many real prices that could create a nontrivial integer linear relation with prices already chosen. Every strict original comparison survives and all the resulting prices are positive and independent over the rationals. Choose the additional price by another countable avoidance, this time below all strict gaps between the perturbed bundle prices. This order of the two choices matters for ties.

Apply the generic theorem, remove the outer `Option` tagging, and suppose that a deletion inequality fails at the original prices. The failure is a strict comparison between two bundles and must survive. The perturbed EFX inequalities exclude this. Finally, if anyone is empty at the perturbed prices, every other part contains at most one good, precluding four or more goods. The same partition works at the original prices.

## What each proof file means

The scripts live in `EFX4/data/001.txt` through `484.txt`. They use a compact ASCII representation of proof syntax. `claims.txt` specifies the common catalog. The representation of each claim consists of sequential input domains, a premise, sequential output domains, and a conclusion. The semantic definition `Claim.TrueOn` in `Spec.lean` universally quantifies over all markets and legal input choices and existentially quantifies over legal output choices.

The data are not evaluated as Lean source. The readers in `Read`, `Syntax`, `Background` and `Load` always produce typed mathematical objects. Their correctness is unnecessary to the abstract proof. Whatever object is produced must pass `Script.check` and the separately specified target has to match. On malformed data the interpreted object may be different from what a human reader expected. A successful check still proves the displayed theorem. Use the hashes and index to identify this edition.

`Program.lean` proves `Fair.Script.sound`. It says that a successful check implies `TrueOn` if the earlier statements are true. `Certified.lean` supplies the induction and permits each proof to see only the earlier entries. `Batch01` through `Batch18` verify the first 471 statements and `Batch19` verifies 13 auxiliary ones. The closed proof in `Full.lean` uses `Certified.empty` as its base. No equality of hash values, solver output, or earlier unproved claim is ever an inference rule.

## Main invariants

* **Markets and set names.** `Prices` represents a positive row with no nonzero integer relation. `Diagram` and `Bounds` prove the truth tables of symbolic set operations and a bound on the raw variables they can inspect. Each fresh subset can be obtained by intersecting its domain with an arbitrary raw set. All references to set variables are independent of the cardinality of the goods. The index limit in `Ground` separates the names of free variables and tuple variables within one proof. It imposes no size bound on `G`.
* **Partitions inside quantifiers.** `Blocks` proves that any list of \(k\) disjoint subsets of a domain, with its residual as a final part, is represented by the raw variables. Permuting the first three parts preserves this representation, including when one is the residual. `Environment`, `Expr`, `Ground` and `Normal` prove soundness of the translations, including sorting associative commutative operations such as maximum. A named proposition receives the actual mathematical meaning of a representative expression. Hashes locate candidates and break ties in ordering. Successful name lookups compare the whole expression.
* **Facts about goods.** `Cover` checks each proposed disjoint cover of a symbolic set. `Cells`, `Direct`, `Mass`, `Support` and `Background` justify facts about cardinalities, minimum values, and the consequences of equalities of linear combinations. In particular a homogeneous relation in one row forces a zero total coefficient at each good and hence on every tested region. This justifies even the refinements concerning simultaneous price equalities and minimum-price deletions.
* **Exact arithmetic.** `Rational` and `Linear` handle rational multiples and signed sums using integers. The pool of named expressions in `Pool` is interpreted by well-founded recursion. `Primitive`, `Disj`, `Logic`, `Derived`, `Connectives` and `Compile` connect expression codes to real arithmetic and propositions. Missing codes are not facts. `Refute` and `Resolve` check linear contradictions, truth-table clauses and resolution in each refutation. Every premise used must come from proved facts, the negated goal, or a sound clause construction.
* **Choices and case splits.** `State` requires that retained facts stay true for every continuation agreeing on the previously assigned raw set variables. `Domains`, `Spec`, `Invoke` and `Close` check binding, instantiation, conditional conclusion and witnesses. `Selections`, `Threshold`, `Lex`, `Quantified` and `Witness` prove that the choices, including lexicographically optimal ones, actually exist. `Instruction` and `Program` handle local scopes. A local witness cannot justify a statement outside its case unless the discharged conclusion is expressible using the earlier variables.

The checker is intentionally incomplete. An unsuccessful check says only that the proposed derivation failed.
