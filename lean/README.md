# Lean 4 Development (`SixBirdsQGGR`)

This directory contains the Lean 4.28.0 formalization accompanying *Observational Underdetermination and Interventional Identifiability at the Quantum--Gravity Interface: Machine-Checked Obstructions and Prospective Tests of Classical Gravity*.

## Toolchain & Dependencies

- **Lean:** `4.28.0` (pinned in `lean-toolchain`)
- **Mathlib:** pinned in `lakefile.toml` and `lake-manifest.json`
- **Vendored upstream libraries (`lean/vendor/`):** `xi`, `tower`, `quantum`, `locality`, and `born` (preserving upstream attribution and licenses), plus project-authored standalone helper packages (`standalone`, `xiv`).

## Reproducing the Strict Isolated Proofs

From the repository root, run the standalone public verifier:

```bash
python3 -I scripts/public_verify/check_lean_public.py
```

This builds and runs literal `#print axioms` verification (checking Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, under `-DwarningAsError=true`) across:

- All **5** additive falsification & frame-transfer extension return modules (`21` strict modules, `10` universe-monomorphic `Prop` endpoints under `SixBirdsQGGR.Completion.Ext.*`),
- All **11** passed Stage 2--4 completion return modules (`91` strict modules including `10` shared supporting modules for the explicitly withheld unbuffered clock schedule, `19` audited endpoints),
- The ported diagnostic checks (`Verdict.Diagnostics.AdmissionTest`, `Verdict.Diagnostics.BackgroundTest`) and relocated variable-matter coherent journal chain (`Verdict.CoherentJournal.*`).

## Baseline Build Scope & Caveats

See the top-level `README.md` and Appendix F.2 of the manuscript for the three baseline monolithic-import diagnostics (`F30` duplicate `Inhabited` instance collision between `Process.D4LawfulLikelihoodPath` and `Continuum.EinsteinLocal`, `F31` strict-warning failure in `Certificates.RelativeRecords`, and `F32` default-stack exhaustion in `Certificates.RelativeBytes`). All `5,923` referenced baseline declarations were verified across four module groups under standard axioms only; no completed whole-repository single-import kernel replay is claimed.
