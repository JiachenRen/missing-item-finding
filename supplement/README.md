# Optimal Deterministic Space for Finding Missing Items

Jiachen Ren · Southwest Petroleum University, China · [ORCID](https://orcid.org/0009-0003-6606-5413)

## Start here

Theorem 1 concerns one deterministic pass over a stream of length r from an alphabet of size m, with 1 ≤ r < m. Repetitions are allowed. The algorithm can return a missing symbol after every prefix. The lower bound only requires an answer at the end. The key idea is to compare two ordered groups of surviving intervals. At most one ancestor at each old depth can belong to both groups, so retaining the smaller forest controls the cost of representing the addresses.

The source is [missing-items.tex](outputs/missing-items/missing-items.tex). The [verification log](outputs/missing-items/verification.txt) records the selected Lean declarations, axiom reports and finite checks for this release.

## Reproduce the checks

Extract the entire supplement. In an arXiv source distribution, start inside the extracted ancillary directory. Run commands from the directory containing this guide. Use Python 3.9 or later with assertions enabled. The finite tests use the standard library.

```
python -B -X utf8 outputs/missing-items/verify.py --tests-only
```

For the full check, install Lean 4.12.0, a built Mathlib at tag v4.12.0, pdfLaTeX with the packages in the manuscript including TikZ and mathpazo, and Poppler with pdfinfo and pdftotext on PATH. Set LEAN to the absolute path of the Lean executable and MATHLIB to the absolute directory containing Mathlib's .lake folder. If Lean 4.12.0 is already on PATH, the following is one way to prepare Mathlib with Git and Lake.

```
git clone --depth 1 --branch v4.12.0 https://github.com/leanprover-community/mathlib4.git work/m
cd work/m
lake exe cache get
cd ../..
python -B -X utf8 outputs/missing-items/verify.py
```

The default Mathlib location is work/m. The full check runs the finite tests, compiles four modules from source, checks the reported declarations and their axioms, compares two compiled Lean routines against Python and builds the paper. It writes output/pdf/missing-items.pdf and replaces outputs/missing-items/verification.txt on success. Use a fresh extraction to preserve the supplied log. Tool banners and PDF metadata may differ.

## What the checks establish

- [ReplayedGates.lean](outputs/ReplayedGates.lean) contains the forest strategy and the missing-item results. In namespace MissingItems, optimalUpper provides a finite bit bound with correct readout after each prefix. The declarations lower and competitive compare against machines that only answer at the end. The finite construction permits fixed choices for the group and decoder. The paper gives the explicit algorithm and handles the asymptotic estimates.
- [MissingScans.lean](outputs/MissingScans.lean) treats the token representation, updates, queries and packed state. [MissingWide.lean](outputs/MissingWide.lean) treats the weighted pruning rule and static index. Theorem 13 also uses a written argument for building tables, allocating words, scheduling work and charging worst-case time. A word is a sufficiently large constant times the bit length of a symbol. The model charges unit cost for word arithmetic, including multiplication and integer division.
- [MissingFrequencies.lean](outputs/MissingFrequencies.lean) covers finite counting statements. Proposition 14 uses conditional Lean results on generated labels plus written proofs of balancing and attainment.
- The Python programs exercise finite instances, including transitions interrupted during index construction. Their runtime and memory consumption do not establish the word RAM bounds. The paper's section on formal proof gives the detailed correspondence.

## Rights

The author’s manuscript text and figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The author’s Lean sources and other code are available under the [Apache License 2.0](LICENSE). Third-party materials retain their own terms. Lean and Mathlib are external dependencies.
