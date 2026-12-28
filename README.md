# A uniform irrationality measure for rational-base Lambert values

For each positive power of a base in the strict Zudilin contour, only finitely
many pairs of integers with positive denominator can beat the stated exponent.
The bound is independent of the power. The exceptional pairs can depend on it.

* [Challenge.lean](Challenge.lean) states the result over Mathlib alone. Its
  deliberate placeholder is the question for Comparator.
* [Solution.lean](Solution.lean) proves the same statement and prints its axioms.
* [The proof modules](ErdosProblems/Erdos1049) are the dependencies of
  [SourceConsumers](ErdosProblems/Erdos1049/PaperR17/SourceConsumers.lean).
  [IrrationalityExponentR11](ErdosProblems/Erdos1049/IrrationalityExponentR11.lean)
  supplies the finite set argument, including unreduced fractions.
* [comparator.json](comparator.json) selects the single all-powers theorem.
* [formalization.yaml](formalization.yaml) records the scope, sources, authorship
  and relationship to the [earlier registry entry](https://palomar-registry.org/entry?id=PALOMAR-2026-10-22-000039&version=1).
  That entry's real supremum inequality allows an unbounded set of exponents.
  Here, the separation estimate excludes all sufficiently large denominators
  for each exponent above the bound. For each remaining positive denominator,
  the error inequality confines the numerator to a bounded interval.

This branch is a standalone proof snapshot for
[Formal Conjectures #6527](https://github.com/google-deepmind/formal-conjectures/pull/6527).
It ports the [earlier Lean development](https://github.com/wcook04/plectis-erdos-lean/tree/d1fe386ff1d6f6ca49bbad2e8a309fea2b58cb85/verification/FC1049ContourMeasureCurrent)
to Lean 4.36.0 and states the finite approximation property directly.
See [the paper](https://github.com/wcook04/plectis-erdos/blob/6917e15ec4abc2623512254da93221e446eeb707/paper/1049/erdos-1049-rational-base-lambert.tex#L407-L421)
for the uniform measure corollary. The result leaves the general rational-base question open.

With Elan installed, run

```sh
python3 scripts/check_layout.py
lake exe cache get
lake build Challenge Solution
```

The proof may use only `propext`, `Classical.choice` and `Quot.sound`.
The local build and the separate Palomar verification have different scopes.

Copyright 2026 Will Cook. Distributed under the [Apache 2.0 licence](LICENSE).
Claude Code and OpenAI Codex assisted in the original formalization. Codex
adapted the proof to the finite-pair statement and prepared this snapshot.
