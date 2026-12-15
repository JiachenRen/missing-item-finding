# Optimal Deterministic Space for Finding Missing Items

[**Jiachen Ren**](https://orcid.org/0009-0003-6606-5413) · Southwest Petroleum University, China · 15 December 2026

[Read the paper (PDF)](https://zenodo.org/records/25224671/files/missing-items.pdf?download=1) · [Zenodo DOI 10.5281/zenodo.25224671](https://doi.org/10.5281/zenodo.25224671) · [Download v1.0.0](https://github.com/JiachenRen/missing-item-finding/releases/tag/v1.0.0) · [BibTeX](CITATION.bib)

A stream contains $r$ symbols drawn from a universe of size $m$, with $1 \le r < m$. Symbols can repeat. After one pass, how much memory does a deterministic algorithm need to name a symbol that never appeared?

$$
\Theta\left(\sqrt r + \frac{r}{1+\log_2(m/r)}\right) \text{ bits}
$$

The algorithm can answer after **every prefix**. The matching lower bound applies even if the algorithm only answers once, at the end. The key step is to split the surviving intervals into two ordered groups and keep the one with the smaller prefix forest. At each earlier depth, the groups share at most one ancestor.

> [!IMPORTANT]
> **Citation required.** If you use these results, proofs or software in a publication, presentation or software project, you must cite **Jiachen Ren** and link the [Zenodo DOI](https://doi.org/10.5281/zenodo.25224671). Use [BibTeX](CITATION.bib) or GitHub’s **Cite this repository** button.

## From the paper to Lean

Start with [`MissingItems.competitive`](supplement/outputs/ReplayedGates.lean#L876). For any correct final-answer machine with $2^n$ states, the prefix algorithm needs at most $147n$ bits. The [manuscript](supplement/outputs/missing-items/missing-items.tex#L1219) explains how the finite statements relate to the paper.

| Result | Lean entry points |
| --- | --- |
| One missing item, upper and lower bounds | [`optimalUpper`](supplement/outputs/ReplayedGates.lean#L627) · [`lower`](supplement/outputs/ReplayedGates.lean#L840) |
| Several distinct missing items | [`regionalLists`](supplement/outputs/ReplayedGates.lean#L1250) · [`bucketLists`](supplement/outputs/ReplayedGates.lean#L1340) |
| Final answer determined by the set of observed symbols | [`canonicalStates`](supplement/outputs/ReplayedGates.lean#L224) |
| Stream updates, queries and packed state | [`lists`](supplement/outputs/MissingScans.lean#L2472) · [`encoded_single`](supplement/outputs/MissingScans.lean#L2744) |
| Weighted pruning and the static index | [`Ready.switch`](supplement/outputs/MissingWide.lean#L297) · [`packed_index`](supplement/outputs/MissingWide.lean#L1591) |
| Frequency counts and conditional bounds on generated labels | [`profile_bound`](supplement/outputs/MissingFrequencies.lean#L325) · [`full`](supplement/outputs/MissingFrequencies.lean#L587) |

The paper supplies the asymptotic estimates, the full word RAM analysis in Theorem 13, and the balancing and attainment arguments in Proposition 14. The constant-time update bound assumes sufficiently wide words and unit-cost word arithmetic, including multiplication and integer division.

## Reproduce the results

Run the finite tests from the repository root with Python 3.9 or later. They use the standard library. Their operation counts describe the tested instances. The paper proves the worst-case bounds.

```sh
python -B -X utf8 supplement/outputs/missing-items/verify.py --tests-only
```

For the full check, use a fresh checkout. The [driver](supplement/outputs/missing-items/verify.py) replaces the [archived verification log](supplement/outputs/missing-items/verification.txt) on success. It runs the tests, compiles all four Lean modules, checks selected declarations and their axioms, compares two Lean routines with Python and rebuilds the paper in `supplement/output/pdf/`.

Install Git, Lean 4.12.0 with Lake, pdfLaTeX with TikZ and mathpazo, and Poppler with `pdfinfo` and `pdftotext`. With these tools on your path, run the following from the repository root.

```sh
cd supplement
git clone --depth 1 --branch v4.12.0 https://github.com/leanprover-community/mathlib4.git work/m
cd work/m
lake exe cache get
cd ../..
python -B -X utf8 outputs/missing-items/verify.py
```

To use an existing Lean and Mathlib installation, see the [environment instructions](supplement/README.md).

## Verify the archived files

The [supplement](supplement/) preserves the paths and bytes of all 14 files in the Zenodo ZIP. The [release](https://github.com/JiachenRen/missing-item-finding/releases/tag/v1.0.0) includes the original PDF and ZIP. GitHub’s automatically generated source archives contain the entire repository.

Before rebuilding, run `python -B scripts/verify.py` from the repository root. It downloads both files from Zenodo, checks their SHA-256 digests and compares every ZIP member with the checkout without writing any files. For offline verification, put `missing-items.pdf` and `missing-items-supplement.zip` together and pass `--from-dir PATH`.

## Credit and licensing

Jiachen Ren (2026). *Optimal Deterministic Space for Finding Missing Items*. Zenodo, preprint and supplementary materials. [https://doi.org/10.5281/zenodo.25224671](https://doi.org/10.5281/zenodo.25224671) · [Citation metadata](CITATION.cff)

Jiachen Ren supplied the main mathematical ideas. AI assisted with algorithm and proof development, writing, literature review, figures, code and Lean formalization.

| Material | Terms |
| --- | --- |
| Author’s text and figures | [CC BY 4.0](LICENSE-CC-BY). Credit Jiachen Ren, link the [source](https://doi.org/10.5281/zenodo.25224671) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate changes when sharing. |
| Author’s Lean sources and other code | [Apache License 2.0](LICENSE). Retain applicable [notices](NOTICE) when redistributing. |

The scholarly citation policy leaves both licenses unchanged. Third-party material retains its original terms.
