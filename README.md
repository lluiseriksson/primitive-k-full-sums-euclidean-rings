# Primitive k-full sums in three Euclidean rings

Companion code for the paper *Primitive k-full sums in three Euclidean rings* by Lluis Eriksson.

AIRR record: [ARR-2026-7JSPGR3SHP8WJT6B](https://airr.science/papers/ARR-2026-7JSPGR3SHP8WJT6B/)

## What the paper claims

The paper studies x + y + z = 0 with nonzero, pairwise comaximal terms in the integers Z, the Gaussian integers Z[i] and the Eisenstein integers Z[ω], where every positive prime ideal order is at least k >= 5. Classes are taken up to permutation and one common unit. M is the largest modulus and H = log M.

1. **Theorem 1.1 (conditional).** For every k >= 5 the only primitive k-full sum of zero in the three rings is the Eisenstein class (1, ω, ω²).
2. **Theorem 1.2 (conditional).** Strict height bounds for k = 5, 6, 7, which decrease strictly in k, and a second bound H < C/(k-1) with C = 330, 1594 and 955.
3. **Theorem 1.3 (unconditional).** Exact searches classify the sums through 2^80, 2^42 and 2^41 inclusively. These ranges contain every conditional window.
4. **Lemma 6.1 (unconditional).** Sums with two unit terms are classified at every height. Collinear sums are excluded unconditionally through 2^60 in both quadratic rings.

| Ring | k = 5 (H bound, M bound) | k = 6 | k = 7 | Unconditional inclusive search | Classes |
|---|---|---|---|---|---|
| Z | 18.49853, 2^27 | 17.25777, 2^25 | 16.59019, 2^24 | 2^80 | 0 |
| Z[i] | 28.90997, 2^42 | 24.53360, 2^36 | 23.58457, 2^35 | 2^42 | 0 |
| Z[ω] | 28.04765, 2^41 | 26.16640, 2^38 | 25.15420, 2^37 | 2^41 | 1 |

All height bounds are strict and all search limits are inclusive.

## Conditional dependence

Theorems 1.1 and 1.2, and the collinear exclusion at every height, are **not** unconditional. They assume the absolute spectral height inequality (S), Theorem 2.1 of the OpenAI Family 385 preprint *Absolute spectral height inequalities on the projective line*, through its unrestricted-weight consequence, Theorem 3.3. The reduction uses the cover and local coefficient method of the OpenAI preprint *Beal's conjecture and primes of order three*. Neither preprint has been refereed. Neither this repository nor the Lean code proves those inputs. Theorem 1.3, the two-unit classification and the collinear exclusion through 2^60 do not depend on them.

## What is machine checked, and what is not

| Layer | Checked here | Not checked here |
|---|---|---|
| Lean 4.36.0 (`KFull/`) | 81 theorems: flag and chart algebra, the fee identity and bound, slot masses, chain and linked pivot inequalities, local loss arithmetic, budgets, strict caps, tail constants, unit identities and finite residue and prime tables. Standard axioms only, no `sorry`, no `native_decide`, no mathlib, imports `Init` only. | The number fields, the spectral theorem, Fontaine ring and valuation arguments, real logarithms, and the coverage of the exhaustive search. |
| Python and C++ (`verify/`) | Exact integer and rational arithmetic (AST audit gives (0,0,0)) for the fee, 13 gain rows, local costs, budgets, caps, tail constants, two-unit classes and the five full searches. A signed 128-bit C++ join is cross-checked against an independent Python join. 32 tests. | Analytic derivations. |
| Paper (`paper/`) | Every remaining argument. | |

`STATEMENT_CONCORDANCE.md` maps each claim in the paper to its source and evidence.

## Reproduce

Requires `elan` (Lean 4.36.0 is pinned in `lean-toolchain`), Python 3.12 with NumPy and `pytest`, and `g++` with C++20 and `__int128` support.

```
lake build --wfail
lake env lean Audit.lean | diff -u verify/axioms.txt -
pytest -W error -p no:cacheprovider -q verify
python -W error -u verify/verify_zero_float.py | diff -u verify/results.txt -
sha256sum -c SHA256SUMS
```

For the complete offline replay run

```
bash verify/replay.sh
```

It runs the five full exact joins (about 7.1 billion pair comparisons per implementation, including 2,527,457,379 for Z, 2,561,175,967 for Z[i] and 1,984,371,329 for Z[ω]) and compares the transcript with `verify/results.txt`. It then runs the tests, builds and audits Lean in a fresh copy, rebuilds the paper with pdfLaTeX (TeX Live 2023 and Poppler are needed) and compares the PDF byte for byte with `paper/main.pdf`.

## Continuous integration

The GitHub Actions workflow `verify` runs on every push.

- **`verify-lean`** checks `SHA256SUMS`, installs Lean 4.36.0 with elan and runs `lake build --wfail`. It then checks imports and forbidden tokens, and runs the `Audit.lean` axiom audit. The audit must match `verify/axioms.txt` exactly, cover all 81 theorems and report standard axioms only.
- **`verify-python`** runs `pytest -W error` (32 tests, including small exact joins and positive residue joins) and the exact part of `verify_zero_float.py`. That part is the AST audit, constants, rates, unit classes and height caps, and its output must match the leading lines of `verify/results.txt`.

The five full joins take too long for a hosted runner, so CI does not run them. Run `bash verify/replay.sh` to reproduce them.

The files in `paper/`, `KFull/`, `verify/` and the Lean build files are byte-identical to the reviewed manuscript and code. The PDF on AIRR carries an added page-one stamp.

## License

Code: MIT, see `LICENSE`. Manuscript: CC BY 4.0.
