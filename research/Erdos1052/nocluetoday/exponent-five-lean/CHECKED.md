# Verification record

Checked on 2026-11-29 with the pinned formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean `leanprover/lean4:v4.33.1`.

```text
python3 rebuild.py --check-inputs
Verified source hashes for 53 modules

python3 rebuild.py --fc /path/to/formal-conjectures --jobs 4
FiveClosure.exponent_five_excluded accepted with axioms ['Classical.choice', 'Quot.sound', 'propext']
```

The numerical and structural modules passed local Lean compilation from source. The release check reused their content-addressed objects and rebuilt the final theorem from the packaged source. Its axiom list matched the fresh final compilation in the original build.
