# Derivation and verification log

1. Checked the six statement headers against `Challenge.lean` and used `Model` as the sole import.
2. Proved the projection identities and uniqueness, then constructed the unitary Kato solution using a bounded vector field.
3. Constructed the reduced inverse and established differentiability by two local difference identities. Integrated the noncommuting comparison derivative.
4. Bootstrapped spectral regularity, derived the transported-state estimate, and obtained the coefficient 7 from the three bounds 4, 2, and 1.
5. Iterated the endpoint-preserving correction through order `k - 1` and bounded the last derivative by compactness.
6. Ran `lake build Solution` after each rung. The completed module built without errors or warnings under Lean 4.35.0.
7. Checked all six full types by ascription against headers extracted from `Challenge.lean`. Each `#print axioms` returned only `propext`, `Classical.choice`, and `Quot.sound`.
8. Compared the packaged UTF-8 source byte-for-byte with the verified file: 56,909 bytes. SHA-256: `2a48a7d4dddf32ff9cfc3ef2d60441ce626f2517063c97c4815934d5b52d33ab`.
