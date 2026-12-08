# A Codeword-Pair Criterion for Residual Minimum Distance with Applications to Optimal Binary Linear Codes

[Final manuscript (PDF)](best_known_residual_codes_from_good_codes.pdf) · [LaTeX source](best_known_residual_codes_from_good_codes.tex) · [Lean proof](ResidualMainTheoremCheck.lean)

## GitHub upload contents

| Material | Files |
|---|---|
| Manuscript | The PDF and TeX source above, plus `bklc_scan_coverage.pdf` and the three generated `bklc_n100_*.tex` files in the experiment directory |
| Formalization | `ResidualMainTheoremCheck.lean`, `lakefile.toml`, `lean-toolchain` |
| Survey inputs | The dated snapshot ZIP, `parent-certificate-final-report.json`, and the parent and scan records for lengths up to 100, plus the length-143 input for the separate cutoff example |
| Supporting computations | [Experiment directory](supplementary/parent_first_experiment/), including the figure/table generator, example check, additional deletion witnesses, Magma equivalence results, and the Magma script and recorded results for the 119 follow-up cases |
| File inventory | [SHA-256 checksums](SHA256SUMS.txt) |

## Reproduction

Run from this directory. The Python figure generator uses NumPy and Matplotlib.

```sh
exp=supplementary/parent_first_experiment
python3 "$exp/verify_joint_cutoff_example.py"
python3 "$exp/update_bklc_n100_paper.py" bklc-n100-completed-20261208-132851.zip --bounded-report parent-certificate-final-report.json --witnesses "$exp/bklc_n100_additional_improvement_witnesses.json"
latexmk -pdf best_known_residual_codes_from_good_codes.tex
```

Figure 1 records 2,854 strict improvements, including 430 optimal outcomes. Table 1 lists 168 parent pairs and 118 distinct residual parameter triples. To check the formal proof with the pinned Lean toolchain and Mathlib, run:

```sh
lake update
lake exe cache get
lake env lean ResidualMainTheoremCheck.lean
```
