# Iterated Binary Fusion Equals Direct $`m`$-Fold Fusion in the Enlarged Periodic Temperley–Lieb Algebra (`ORB-PHYS-71`)

[![Verify Lean 4](https://github.com/sntntHb/eptl-mfold-fusion-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/eptl-mfold-fusion-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24711430.svg)](https://doi.org/10.5281/zenodo.24711430)
[![Unsolved Science PR #3366](https://img.shields.io/badge/unsolved--science-PR%20%233366-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3366)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24711430](https://doi.org/10.5281/zenodo.24711430) ([Record 24711430](https://zenodo.org/records/24711430))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24711429](https://doi.org/10.5281/zenodo.24711429)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-71** inside OpenProblemBench (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): proving affirmatively in full generality the conjecture of Y. Ikhlef and A. Morin-Duchesne ([`arXiv:2509.11756`](https://arxiv.org/abs/2509.11756) / *SciPost Phys. Core* 9, 053 (2026), Section 5) on iterated binary vs. direct $`m`$-fold fusion for families of modules over $`\mathcal{E}PTL_N(\beta)`$.

---

## Main Theorems Verified in Lean 4

In [`EPTLFusion.lean`](EPTLFusion.lean) (8,548 lines, **2,435 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), universally over any commutative ring $`R`$, any loop parameter $`\beta \in R`$, and arbitrary families $`\mathsf{M}_1, \dots, \mathsf{M}_m`$ of arbitrary parities:

| Theorem | Mathematical Content |
|---|---|
| `mFoldFusion_well_defined` | **Part (i):** Direct $`m`$-fold fusion modulo generator-entry relations `(5.2a)`–`(5.2c)` respects the left $`\mathcal{L}(N', N)`$-action and defines a valid family of $`\mathcal{E}PTL_N(\beta)`$-modules. |
| `mFoldFusion_one` | **Base Case ($`m = 1`$):** Canonical family isomorphism `mFoldFusion [F] ≃ F`. |
| `mFoldFusion_snoc` | **Inductive Step:** Explicit inverse module-family homomorphisms $`\Phi, \Psi`$ proving `binFusion (mFoldFusion (F :: rest)) B ≃ mFoldFusion ((F :: rest) ++ [B])` via the cut-tracking splitting morphism $`\rho(\lambda) \in \mathcal{L}(N_A' + N_B, N_A + N_B + 2 r(\lambda))`$, compensating $`(c_0^\dagger)^{r(\lambda)}`$ action, and $`m`$-fold `cChainAt` commutation (`cChainAt_snoc`, `bin_pull_cChainAt_snoc`). |
| `iterated_eq_mFold` | **General Isomorphism ($`m \ge 1`$):** Left-iterated binary fusion `(((M_1 ×_f M_2) ×_f ...) ×_f M_m)` is canonically isomorphic to `mFoldFusion [M_1, ..., M_m]`. |
| `iterated_eq_mFold_m4`, `iterated_eq_mFold_ge4` | **Explicit $`m = 4`$ and All $`m \ge 4`$ Theorem:** Resolves Ikhlef–Morin-Duchesne Section 5 completely for every $`m \ge 4`$. |

---

## Repository Contents

- [`EPTLFusion.lean`](EPTLFusion.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py), [`eptl_diag.py`](eptl_diag.py), [`test_fusion_m4.py`](test_fusion_m4.py) — Independent pure-stdlib Python exact rational/diagrammatic verifier (1,684 assertions passed, exit code 0).
- [`paper/eptl_mfold_fusion.tex`](paper/eptl_mfold_fusion.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean EPTLFusion.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
