# Exponent-five unitary-perfect exclusion

This package is a reproducible Lean source release for the theorem
`FiveClosure.exponent_five_excluded`. It proves that a unitary perfect number
cannot have 3 as its only repeated odd prime with exponent five. The original
Erdős problem 1052 finiteness question remains open.

The proof is split into independent source modules so the finite arithmetic
searches can be checked in parallel. The certificate contains 255 exact small
exponent closures, fixed Fermat-seed searches for the dyadic valuations 1, 2,
and 3, and a high-exponent search. The final Lean audit reports only
`propext`, `Classical.choice`, and `Quot.sound`.

The `certificate/` directory contains an independent integer verifier. Run
`python3 certificate/verify.py` to check the recursive primality certificates,
small closures, fixed-seed trees, and the high tree. Run
`python3 certificate/verify.py --unrestricted` to check the separate
647,362-node unrestricted-support gap certificate.

## Rebuild

Use Python 3, Git, Elan, and the pinned Lean toolchain. Prepare the
formal-conjectures checkout at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean `v4.33.1`. The checkout
can be obtained from the open-math-agents `.oma/formal-conjectures` directory.

First verify the package's content hashes.

```sh
python3 rebuild.py --check-inputs
```

Then build the complete theorem. The first run builds the pinned
formal-conjectures module and may take substantial CPU time and memory. The
`--jobs` value controls parallel Lean processes.

```sh
python3 rebuild.py --fc /path/to/formal-conjectures --jobs 4
```

The final line must report
`FiveClosure.exponent_five_excluded accepted with axioms` followed by the
three standard Lean axioms above. Intermediate `.olean` files and logs are
stored under `lean-build/` and can be reused on later runs.

The source tree includes the five exact upstream reduction modules needed by
the proof under `source/OMAReductions/`. Their source hashes, together with
all authored modules, are recorded in `sources.json`. No generated `.olean`
files are required by the package.
