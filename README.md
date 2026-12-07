# Sharper Impossibilities and Public-Ranking Mechanisms for Truthful Maximin Share Allocation

**Yuanhongde Wang** · cs.GT · 7 December 2026 · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24927845.svg)](https://doi.org/10.5281/zenodo.24927845)

The [paper](paper/main.pdf) follows Moshe Babaioff and Gefen Frosh’s *On the Limitations of Truthful Maximin Share Approximation*. It studies three agents with nonnegative additive values and an ex-post maximin share (MMS) guarantee. [Original preprint, v1](https://arxiv.org/abs/2611.41740v1)

| Report domain | Result |
| --- | --- |
| Unrestricted values | Six goods rule out every truthful-in-expectation (TIE) factor above 5/6, even with disposal. Attainment of 5/6 remains open. |
| Public rankings | A deterministic strategyproof menu guarantees 2/3-MMS for every number of goods, including when rankings differ. The optimal common-ranking TIE factor lies in [2/3, 9/10]. |
| Common ranking with cyclic-unit-quota marginals | The best ex-post implementation factor is exactly 1/2. |

Twelve named deviations prove the first bound for all target factors above 5/6. At the particular target 17/20 with perturbation 1/20, enumeration of 4,096 partial allocations and a matching primal lottery certify exact worst additive regret 1/120. The endpoint certificate at 5/6 concerns the finite three-type cube.

## Reproduce the rational certificates

From the repository root, use Python 3.10 or later with its standard library. The first command checks the saved certificates. The second solves all 28 finite problems from scratch. Each checks the complete output against the [reference transcript](scripts/results.txt) with `diff -u` and sets `OPENBLAS_NUM_THREADS=1`.

```sh
scripts/check.sh
scripts/check.sh solve
```

For direct access to the verifier or to regenerate the machine-readable lotteries and dual weights, run:

```sh
mkdir -p .build
OPENBLAS_NUM_THREADS=1 python3 scripts/verify_probe.py --replay scripts/certificates.json > .build/replay.txt
diff -u scripts/results.txt .build/replay.txt
OPENBLAS_NUM_THREADS=1 python3 scripts/verify_probe.py --write .build/certificates.json > .build/solve.txt
diff -u scripts/results.txt .build/solve.txt
cmp scripts/certificates.json .build/certificates.json
```

Each certificate contains the valuation classes, admissible profiles, directed deviations, support lotteries, and a dual distribution with a zero-gain row. The verifier recomputes the MMS thresholds and prices every feasible outcome. A separate labeled check uses all 27 profiles and all 162 unilateral deviations on the six-good cube. [Certificates](scripts/certificates.json) · [Verifier](scripts/verify_probe.py) · [Exact LP solver](scripts/switching_lp.py)

The public-ranking implementation takes three value rows in fixed agent order (chooser, P, Q). In `allocate_public(reports, rankings)`, a value row is indexed by good identifier minus one. Each public ranking lists the identifiers 1 through *m* in favorite-first order, with any ties resolved publicly. The result is a tuple of three bundles of those identifiers. [Mechanism and prefix counts](scripts/ranked_menu.py)

## Verify the Lean proofs

The file checks six-good support and dual bounds, the balancing identity, inequalities for arbitrary prefixes of the four menu words, the residual picks after deleting ranks 3 and 4, and the CUQ support and marginal argument. The manuscript supplies the MMS partition exchange and the distinct-order proof. [Lean source](lean/TruthfulMMS.lean) · [Checked axiom output](lean/verification.log)

With the preinstalled mathlib project specified for this build, run from the repository root:

```sh
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/TruthfulMMS.lean
```

For a separate checkout, the root Lake configuration pins Lean 4.33.1 and the mathlib commit. The Lake manifest locks transitive dependencies. With Elan installed:

```sh
lake exe cache get
lake env lean lean/TruthfulMMS.lean
```

## Build the paper

Use pdfLaTeX and BibTeX. The final typesetting log is `paper/main.log`.

```sh
cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

[TeX source](paper/main.tex) · [Bibliography](paper/references.bib) · [Build results](BUILD_STATUS.txt)

## Citation

Cite Yuanhongde Wang, *Sharper Impossibilities and Public-Ranking Mechanisms for Truthful Maximin Share Allocation* (2026), [https://doi.org/10.5281/zenodo.24927845](https://doi.org/10.5281/zenodo.24927845). [Citation metadata](CITATION.cff)

The preprint and its sources are © 2026 Yuanhongde Wang and carry CC BY 4.0. The verification code, formal proofs and certificates carry the MIT license. [Paper license](paper/LICENSE) · [Code license](LICENSE)
