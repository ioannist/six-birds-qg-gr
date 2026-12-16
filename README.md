# Observational Underdetermination and Interventional Identifiability at the Quantum-Gravity Interface

This repository holds the LaTeX manuscript, pure-grayscale figures, Lean 4.28.0 formalization, Stage 4 symbolic outcome table, and standalone exact symbolic verification scripts accompanying:

> **Observational Underdetermination and Interventional Identifiability at the Quantum-Gravity Interface**
> **Author:** Ioannis Tsiokos, Automorph Inc. (`ioannis@automorph.io`, ORCID [0009-0009-7659-5964](https://orcid.org/0009-0009-7659-5964))
> **Preprint DOI:** [10.5281/zenodo.24815086](https://doi.org/10.5281/zenodo.24815086)
> **Repository:** <https://github.com/ioannist/six-birds-qg-gr>

> **Physical Scope Ruling (`PHYSICAL_QUESTION: UNSETTLED`):** No experimental laboratory measurements were performed or analyzed in this work. All `1,215` symbolic outcome combinations remain undetermined under passive observation (`0/1,215` conclusive rows). Every result is a model-relative mathematical theorem or formally specified prospective experimental design, not an empirical verdict on whether gravity is classical or quantum.

---

## What the paper shows

Modeling quantum and gravitational descriptions as two coarse readouts $(q_Q, q_G)$ on a shared operational state space $Z$, the paper separates four structural classes (one-sided shadows $\mathsf{Shadow}_Q$, $\mathsf{Shadow}_G$, strict joins $\mathsf{Join}$, and direct-interaction foreclosure $\mathsf{Foreclosure}$) from unclassified residuals while tracking five classicality comparators ($\mathsf{GPT}, \mathsf{Alg}, \mathsf{Sec}, \mathsf{NCart}, \mathsf{QFT}$) independently:

1. **Passive observational underdetermination (Section 3):** Across all `1,215` symbolic outcome rows (`4` sensors, `3` mechanisms, `5` comparators), two model-selection rules decide `0/1,215` cases. On every row, an actively sourced same-statistics pair with opposite $\mathsf{Join}$ status forces worst-case passive record-only join-decision error $\ge 1/2$.
2. **Finite-error factorization exclusions and the unified crossed apparatus (Section 4):** Unrestricted finite-error factorization admits arbitrarily steep interpolators ($2t/\varepsilon$), whereas monotone continuity moduli and uniform quotient separation yield sharp exclusion thresholds (tight at $13/50$ for $K = 2$). One finite crossed-preparation apparatus ($m_*$) realizes opposite parent splits ($1/3$ and $1$), a strict causal witness gap of $2$ ($-1/16$ vs. $31/16$), and post-arrival buffered gravitational-clock timing $(3/8, 2]$, while its mediator-locked twin ($m_{\mathrm{twin}}$) remains passively indistinguishable yet fits none of the four classes on its mediated row.
3. **Non-circular active interventions and operational frame transfer (Section 5):** Outcome-based diagonal-preparation checks ($h_w = 1/8$) and independently calibrated opposite-parent readout intervals ($\eta_Q = 1/8, \eta_G = 1/24$) isolate $m_*$ from $m_{\mathrm{twin}}$ and exclude both shadows across record-compatible models, while a calibrated augmented-law discriminator achieves error $\le \alpha$ for all $\alpha \in [0, 1]$. Forward operational frame-transfer laws establish opposite readout-injectivity orientations for splits versus positive factorization alongside four finite non-transfer counterexamples and quantitative margin-survival bounds.
4. **Prospective calibrated exclusion benchmarks (Section 6):** Two Cartesian-decoupled parameter blocks yield explicit calibrated tests for ideal two-qubit BMV entanglement negativity ($\mathcal{N}(\phi) = \frac{1}{2}|\sin(\phi/2)|$), depolarized temporal CHSH visibility ($v > 201/(200\sqrt{2})$), buffered clock timing, and environmental classical–quantum strain noise where two individually feasible frequencies ($\Omega_1 = 100, \Omega_2 = 300$, $\mu = 30$, $u = 13/12$) are jointly disjoint ($d_+(300) < d_-(100)$) for every Planck-mass parameter $m_p > 0$.
5. **Supporting foundations and Six Birds methodology (Sections 7–8, Appendix A):** Finite operator-algebra codes, Schur-channel mediation, operational Bloch-ball tomography, 64-dimensional quantum switch cones, dynamical comparator controls (including a 17-step quantum-field mediator witness with $\mathcal{N} = (\sqrt{3}-1)/4$), and four scoped continuum bridges (including a prepared radiation-era FLRW Einstein return at $\Lambda = 0$).

---

## Evidence grades

Every numbered claim in the paper carries an explicit evidence badge (Box 1 and Table G.1 of the manuscript) grounded solely in public files inside this repository:

| Badge | Full Grade | Backing in This Repository |
|---|---|---|
| `[S]` | `Lean-isolated-strict` | Lean 4.28.0 isolated strict compilation (`-DwarningAsError=true`, zero `sorry`, standard three axioms `propext`, `Classical.choice`, `Quot.sound` only) in [`lean/SixBirdsQGGR/Completion/`](lean/SixBirdsQGGR/Completion/) |
| `[B]` | `Lean-baseline` | Baseline Lean 4.28.0 reference corpus in [`lean/SixBirdsQGGR/`](lean/SixBirdsQGGR/) (verified across four module groups under standard axioms; see build caveats below) |
| `[S+E]` / `[B+E]` | `Lean + exact-code` | Lean 4 theorem paired with standalone exact symbolic/rational corroboration in [`scripts/public_verify/`](scripts/public_verify/) or [`physics_atlas/stage4_verdict/`](physics_atlas/stage4_verdict/) |
| `[R]` | `Reviewed-analysis` | Self-contained written mathematical derivation or audited control in [`paper/manuscript/`](paper/manuscript/) |
| `[W]` | `Written-only` | Unmechanized written remark explicitly marked in the manuscript |

See [`verification/EVIDENCE_INDEX.tsv`](verification/EVIDENCE_INDEX.tsv) for the file-level SHA-256 concordance across all public Lean modules, exact scripts, data tables, and manuscript sections.

---

## How to verify

### Prerequisites
- **Python 3.11+** with `sympy>=1.12`
- **Lean 4.28.0** via `elan` (toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain); Mathlib revision pinned in [`lean/lakefile.toml`](lean/lakefile.toml))
- **LaTeX (`pdflatex` / `latexmk` + `bibtex`)** to build the manuscript

### Quick verification (single commands)

See [`verification/PAPER_CHECKS.md`](verification/PAPER_CHECKS.md) for a clickable line-by-line map from every paper section to its Lean 4.28.0 theorems and exact symbolic scripts.

| Goal | Single Command |
|---|---|
| **Verify all 16 strict Lean return modules & 29 endpoints** *(auto-fetches prebuilt Mathlib cache, checks `-DwarningAsError=true`, and runs literal `#print axioms` — standard 3 axioms only)* | `./verify.sh --lean` |
| **Verify a single paper theorem family in Lean** *(e.g., `R1`, `R2`, `R3`, `R4`, `R5`, `stage4`, `d2`, `continuum`; run `./verify.sh --list` for all IDs)* | `./verify.sh --claim R1` |
| **Fast exact symbolic & 1,215-row Stage 4 table checks (~15–30 s)** | `./verify.sh --quick` |
| **Run everything (exact Python + Stage 4 table + full strict Lean)** | `./verify.sh --all` |
| **Include ported diagnostic & relocated F05 `CoherentJournal` Lean modules** | `./verify.sh --lean --include-diagnostics` |
| **Build the LaTeX manuscript (requires TeX Live)** | `cd paper/manuscript && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex` |

---

## Mandatory scope and build caveats

1. **No empirical settlement (`PHYSICAL_QUESTION: UNSETTLED`):** Zero laboratory measurements were performed. Every Stage 4 row returns `UNDETERMINED` under passive observation.
2. **Open graph-reachability problem (`F23`, Proposition A.7):** Bounded one-way span exclusion holds for 19 depth-0 graph-pair separations, while 38 positive-depth pairs remain open; unrestricted legal move reachability is not settled.
3. **Withheld unbuffered clock schedule (`Proposition 4.3`):** An earlier unbuffered Newtonian schedule triggered prematurely in `(-5/8, 0)` when the source was off and remains explicitly withheld. Ten shared supporting Lean modules confer zero acceptance on it.
4. **Monolithic baseline build caveats (`F30–F32`, Appendix F.2):** While all `112` isolated strict completion and extension modules compile cleanly under `-DwarningAsError=true` with standard axioms only, importing all `5,923` referenced baseline declarations into a single monolithic Lean environment hits three recorded diagnostics: (i) an `Inhabited` instance collision between `Process/D4LawfulLikelihoodPath.lean` and `Continuum/EinsteinLocal.lean`, (ii) strict-warning failures in `Certificates/RelativeRecords.lean`, and (iii) default thread-stack exhaustion in `Certificates/RelativeBytes.lean` (ordinary compilation succeeds with raised stack limits `ulimit -s 262144` and Lean `-s262144`). No completed whole-repository single-import kernel replay is claimed.

---

## Repository layout

| Path | Contents |
|---|---|
| `paper/manuscript/` | LaTeX manuscript (`main.tex`), section sources, pure-grayscale vector figures (`figures/`), and bibliography (`references.bib`) |
| `lean/` | Lean 4.28.0 formalization (`SixBirdsQGGR/`), vendored upstream libraries (`vendor/`), toolchain, and Lake manifest |
| `scripts/public_verify/` | Standalone exact SymPy/rational scripts (`ext_*.py`, `dynamics_controls.py`, `switch_controls.py`, `exact_feedback_score.py`, `exact_stage4_witness.py`), strict Lean verifier (`check_lean_public.py`), and unified runner (`run_all_public.py`) |
| `physics_atlas/stage4_verdict/` | Preregistered 1,215-row Stage 4 outcome table (`rows.csv`) and standalone checker (`check_rows.py`) |
| `verify.sh` | Single-command public verification entrypoint (`--quick`, `--claim <ID>`, `--lean`, `--all`, `--list`) |
| `verification/` | Clickable paper-to-Lean map ([`PAPER_CHECKS.md`](verification/PAPER_CHECKS.md)) and file-level SHA-256 concordance ([`EVIDENCE_INDEX.tsv`](verification/EVIDENCE_INDEX.tsv)) |
| `LICENSE`, `CITATION.cff` | CC BY 4.0 license and Zenodo-compatible citation metadata |

---

## License

[Creative Commons Attribution 4.0 International](LICENSE) (**CC BY 4.0**). Vendored upstream packages under `lean/vendor/` retain their respective original licenses and attribution notices (see [`lean/SHARED_MODULES.md`](lean/SHARED_MODULES.md)).
