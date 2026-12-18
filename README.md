# Rational independence of least-residue totient series under dilation

For fixed integers m ≥ 3 and B ≥ 2, let x(d) be the sum over n ≥ 1 of
(φ(n) mod m) / B^(dn). The family 1, x(1), x(2), … is linearly independent
over the rationals. Every relation involves finitely many terms. The proof
uses this to reduce to a finite set of dilations, where arithmetic isolation
rules out a nonzero coefficient.

The residues are essential. [Erdős 249](https://www.erdosproblems.com/249)
asks about the unreduced totient and remains open.

## Check the result

With elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Solution.lean
```

[Challenge.lean](Challenge.lean) states the claim over Mathlib. Its sole
placeholder is intentional. [Solution.lean](Solution.lean) proves it through
the adapter in Solutions and the arithmetic development in ErdosProblems.
The declaration is selected in comparator.json. The GitHub workflow runs
Palomar's full mechanical check. Metadata and limitations are in
formalization.yaml. [Palomar intake](https://submit.palomar-registry.org/).

This branch ports [Will Cook's proof](https://github.com/wcook04/plectis-erdos-lean/tree/c513ed5ed17985567bf55b6a191afcc21cceb028/verification/FC249CountableIndependenceCurrent)
for [Formal Conjectures PR 6577](https://github.com/google-deepmind/formal-conjectures/pull/6577).
The build configuration and manifest derive from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6).
Released under Apache-2.0.
