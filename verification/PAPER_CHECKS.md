# Where Each Checked Paper Result Lives

For every mechanized section and theorem family in the paper, this index lists its claim ID, the exact Lean 4.28.0 declaration with clickable file/line links, and the single command to verify it under `-DwarningAsError=true` with literal `#print axioms` checking (standard three axioms `propext`, `Classical.choice`, `Quot.sound` only).

- Verify **one claim** in seconds: `./verify.sh --claim <ID>` (e.g., `./verify.sh --claim R1`)
- Verify **all 16 strict return modules & 29 endpoints**: `./verify.sh --lean`
- Verify **all exact Python & Stage 4 table checks (~20 s)**: `./verify.sh --quick`
- List all claim IDs: `./verify.sh --list`

---

## Core Tabletop & Extension Theorems (Sections 4–6)

- **`R1` — Section 4.1–4.2 (Robust parent-factorization exclusions & tight `13/50` Lipschitz bound):** `./verify.sh --claim R1`
  - [`Ext.robust_parent_exclusion`](../lean/SixBirdsQGGR/Completion/ExtShadowExclusion.lean#L62) (re-exported via [`ExtRobustReturn.lean`](../lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean))
  - [`Ext.robust_parent_return`](../lean/SixBirdsQGGR/Completion/ExtRobustReturn.lean#L191)
  - Exact SymPy check: [`scripts/public_verify/ext_robust_parent.py`](../scripts/public_verify/ext_robust_parent.py)

- **`R2` — Section 4.3–4.4 (Unified crossed-preparation apparatus & locked-mediator unclassified twin):** `./verify.sh --claim R2`
  - [`Ext.crossed_apparatus`](../lean/SixBirdsQGGR/Completion/ExtCrossedFuture.lean#L285) (re-exported via [`ExtCrossedReturn.lean`](../lean/SixBirdsQGGR/Completion/ExtCrossedReturn.lean))
  - [`Ext.crossed_apparatus_return`](../lean/SixBirdsQGGR/Completion/ExtCrossedReturn.lean#L126)
  - Exact SymPy check: [`scripts/public_verify/ext_crossed_apparatus.py`](../scripts/public_verify/ext_crossed_apparatus.py)

- **`R3` — Section 5.1–5.2 (Non-circular interventional adequacy & calibrated error $\le \alpha$):** `./verify.sh --claim R3`
  - [`Ext.intervention_adequacy`](../lean/SixBirdsQGGR/Completion/ExtInterventionAdequacy.lean#L468) (re-exported via [`ExtInterventionReturn.lean`](../lean/SixBirdsQGGR/Completion/ExtInterventionReturn.lean))
  - [`Ext.intervention_return`](../lean/SixBirdsQGGR/Completion/ExtInterventionReturn.lean#L117)
  - Exact SymPy check: [`scripts/public_verify/ext_intervention_adequacy.py`](../scripts/public_verify/ext_intervention_adequacy.py)

- **`R4` — Section 5.3–5.4 (Operational frame transfer, non-transfer counterexamples & margin survival):** `./verify.sh --claim R4`
  - [`Ext.operational_frame_transfer`](../lean/SixBirdsQGGR/Completion/ExtFrameMargins.lean#L370) (re-exported via [`ExtFrameReturn.lean`](../lean/SixBirdsQGGR/Completion/ExtFrameReturn.lean))
  - [`Ext.operational_frame_return`](../lean/SixBirdsQGGR/Completion/ExtFrameReturn.lean#L183)
  - Exact SymPy check: [`scripts/public_verify/ext_frame_transfer.py`](../scripts/public_verify/ext_frame_transfer.py)

- **`R5` — Section 6 (Prospective calibrated exclusion benchmarks: BMV, temporal CHSH, two-frequency CQ noise):** `./verify.sh --claim R5`
  - [`Ext.calibrated_exclusion_regions`](../lean/SixBirdsQGGR/Completion/ExtJointRegions.lean#L494) (re-exported via [`ExtExperimentReturn.lean`](../lean/SixBirdsQGGR/Completion/ExtExperimentReturn.lean))
  - [`Ext.experiment_return`](../lean/SixBirdsQGGR/Completion/ExtExperimentReturn.lean#L136)
  - Exact SymPy check: [`scripts/public_verify/ext_calibrated_regions.py`](../scripts/public_verify/ext_calibrated_regions.py)

---

## Stage 4 Settlement, Census, Acquisition & Buffered Transport (Sections 3 & 4.2)

- **`stage4-rows` — Section 3.1 (Earned 1,215-row Stage 4 admission & realization equivalence):** `./verify.sh --claim stage4-rows`
  - [`Earned.realization_equivalence`](../lean/SixBirdsQGGR/Completion/EarnedRows.lean#L80)
  - [`Earned.full_row_return`](../lean/SixBirdsQGGR/Completion/EarnedRows.lean#L91)
  - Exact 1,215-row checker: [`physics_atlas/stage4_verdict/check_rows.py`](../physics_atlas/stage4_verdict/check_rows.py)

- **`stage4-census` — Section 3.1 Table 1 (Ordered underdetermination census):** `./verify.sh --claim stage4-census`
  - [`Reasons.ordered_census`](../lean/SixBirdsQGGR/Completion/PrimaryReasons.lean#L78)

- **`stage4-acq` — Section 3.2 (Finite-shot measurement acquisition & classified assay coverage):** `./verify.sh --claim stage4-acq`
  - [`Tomography.uniform_sampling`](../lean/SixBirdsQGGR/Completion/NativeInterval.lean#L39)
  - [`Parity.joint_sampling`](../lean/SixBirdsQGGR/Completion/TemporalInterval.lean#L116)
  - [`Assay.joint_acquisition`](../lean/SixBirdsQGGR/Completion/CheckedAssayRealizations.lean#L178) (re-exported via [`CheckedAssayCoverage.lean`](../lean/SixBirdsQGGR/Completion/CheckedAssayCoverage.lean))
  - [`Assay.classified_acquisition`](../lean/SixBirdsQGGR/Completion/CheckedAssayCoverage.lean#L25)

- **`stage4-floor` — Section 3.2 (Passive record-only minimax $1/2$ join-decision floor):** `./verify.sh --claim stage4-floor`
  - [`Assay.Capability.same_record`](../lean/SixBirdsQGGR/Completion/OrderPairedReturn.lean#L28)

- **`stage4-grav` — Section 4.2 (Buffered gravitational transport headline):** `./verify.sh --claim stage4-grav`
  - [`Gravity.buffered_headline`](../lean/SixBirdsQGGR/Completion/TransportHeadline.lean#L17)

- **`stage4-int` — Sections 3 & 4.2 (Integrated Stage 4 settlement return & buffered gate):** `./verify.sh --claim stage4-int`
  - [`Stage4.buffered_headline_assay`](../lean/SixBirdsQGGR/Completion/Stage4BufferedWitness.lean#L369) (re-exported via [`Stage4BufferedReturn.lean`](../lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean))
  - [`Stage4.buffered_coverage`](../lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean#L37)
  - [`Stage4.bufferedGateDelivery`](../lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean#L59)
  - [`Stage4.stage4_no_question_settlement_integrated`](../lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean#L75)
  - [`Stage4.stage4_buffered_return`](../lean/SixBirdsQGGR/Completion/Stage4BufferedReturn.lean#L93)

*(Shortcut: `./verify.sh --claim stage4` verifies all six Stage 4 claims together.)*

---

## Supporting Foundations: Dynamics & Continuum (Section 7, Appendix A.7–A.8)

- **`d2` — Section 7 / Appendix A.7 (D2 QFT field comparator control, $\mathcal{N} = (\sqrt{3}-1)/4$):** `./verify.sh --claim d2`
  - [`CheckedField.qft_control`](../lean/SixBirdsQGGR/Completion/CheckedFieldControl.lean#L64)
  - [`CheckedField.both_deliveries`](../lean/SixBirdsQGGR/Completion/CheckedFieldControl.lean#L74)
  - Exact SymPy check: [`scripts/public_verify/dynamics_controls.py`](../scripts/public_verify/dynamics_controls.py)

- **`continuum-bh` — Section 7 / Appendix A.8 (C2 three black-hole families joint convergence):** `./verify.sh --claim continuum-bh`
  - [`Continuum.C2Spherical.family_joint`](../lean/SixBirdsQGGR/Completion/FamilyJoint.lean#L29)

- **`continuum-rad` — Section 7 / Appendix A.8 (C4 prepared curved radiation FLRW Einstein return, $\Lambda = 0$):** `./verify.sh --claim continuum-rad`
  - [`Continuum.Radiation.prepared`](../lean/SixBirdsQGGR/Completion/RadiationPrepared.lean#L67) (re-exported via [`RadiationGlobal.lean`](../lean/SixBirdsQGGR/Completion/RadiationGlobal.lean))
  - [`Continuum.Radiation.global_return`](../lean/SixBirdsQGGR/Completion/RadiationGlobal.lean#L13)

*(Shortcut: `./verify.sh --claim continuum` verifies both continuum claims together.)*
