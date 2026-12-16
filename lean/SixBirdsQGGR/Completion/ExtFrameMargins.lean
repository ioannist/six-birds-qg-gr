import SixBirdsQGGR.Completion.ExtFrameProcess
import SixBirdsQGGR.Completion.ExtFrameControls
import SixBirdsQGGR.Integration.Stage3Permission
import SixBirdsQGGR.Completion.FamilyJoint
import SixBirdsQGGR.Completion.RadiationGlobal

/-! Route R4 (`ROUTE-EXT-OPERATIONAL-FRAME-TRANSFER`), Module 4 (Target):
Concrete Return D — quantitative discrete-to-continuum margin transfer
`|Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal`, strict separation and sign survival
when `|Δ_N| > e_disc + e_model + e_cal`, endpoint-to-contrast error accumulation,
the exact `3/16` fixture and `total_error = 1/2` zero-contrast boundary control,
binding to `Integration.Stage3Permission.c1_instantiated_vanishes` and
`InteriorFamilyApplication.full_norm_budget`, honest companion citations to
`Continuum.C2Spherical.family_joint` and `Continuum.Radiation.global_return`,
and the registered R4 target `OperationalFrameTransfer` / `operational_frame_transfer`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical Topology
open Filter

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Operational SixBirdsQGGR.Operational.Experiments
open SixBirdsQGGR.Operational.Experiments.Physical
open SixBirdsQGGR.Process.CausalCompletion
open SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open SixBirdsQGGR.Completion

attribute [local instance] Continuum.InteriorFamilyApplication.comparisonNormedGroup

/-- Endpoint-to-contrast error accumulation: individual reading errors add into
the contrast error bound. -/
theorem contrast_error_of_endpoint_errors
    (a_phys a_N b_phys b_N e_a e_b : ℝ)
    (ha : |a_phys - a_N| ≤ e_a) (hb : |b_phys - b_N| ≤ e_b) :
    |(a_phys - b_phys) - (a_N - b_N)| ≤ e_a + e_b := by
  have hrewrite : (a_phys - b_phys) - (a_N - b_N) = (a_phys - a_N) + -(b_phys - b_N) := by ring
  rw [hrewrite]
  calc
    |(a_phys - a_N) + -(b_phys - b_N)|
        ≤ |a_phys - a_N| + |-(b_phys - b_N)| := abs_add_le _ _
    _ = |a_phys - a_N| + |b_phys - b_N| := by rw [abs_neg]
    _ ≤ e_a + e_b := add_le_add ha hb

/-- Quantitative margin lower bound from `|Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal`. -/
theorem margin_lower_bound
    (Δ_phys Δ_N e_disc e_model e_cal : ℝ)
    (h : |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal) :
    |Δ_N| - (e_disc + e_model + e_cal) ≤ |Δ_phys| := by
  have htri : |Δ_N| - |Δ_phys| ≤ |Δ_N - Δ_phys| := abs_sub_abs_le_abs_sub Δ_N Δ_phys
  rw [abs_sub_comm] at htri
  linarith

/-- Strict contrast separation survives whenever `|Δ_N| > e_disc + e_model + e_cal`. -/
theorem strict_separation_survival
    (Δ_phys Δ_N e_disc e_model e_cal : ℝ)
    (h : |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal)
    (hgt : e_disc + e_model + e_cal < |Δ_N|) :
    0 < |Δ_phys| ∧ Δ_phys ≠ 0 := by
  have hlb := margin_lower_bound Δ_phys Δ_N e_disc e_model e_cal h
  have hpos : 0 < |Δ_phys| := by linarith
  exact ⟨hpos, abs_pos.mp hpos⟩

/-- Positive sign survival whenever `Δ_N > e_disc + e_model + e_cal`. -/
theorem strict_pos_sign_survival
    (Δ_phys Δ_N e_disc e_model e_cal : ℝ)
    (h : |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal)
    (hgt : e_disc + e_model + e_cal < Δ_N) :
    0 < Δ_N - (e_disc + e_model + e_cal) ∧
    Δ_N - (e_disc + e_model + e_cal) ≤ Δ_phys ∧
    0 < Δ_phys := by
  have hle : -(e_disc + e_model + e_cal) ≤ Δ_phys - Δ_N := (abs_le.mp h).1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Negative sign survival whenever `-Δ_N > e_disc + e_model + e_cal`. -/
theorem strict_neg_sign_survival
    (Δ_phys Δ_N e_disc e_model e_cal : ℝ)
    (h : |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal)
    (hgt : e_disc + e_model + e_cal < -Δ_N) :
    Δ_phys ≤ Δ_N + (e_disc + e_model + e_cal) ∧ Δ_phys < 0 := by
  have hle : Δ_phys - Δ_N ≤ e_disc + e_model + e_cal := (abs_le.mp h).2
  exact ⟨by linarith, by linarith⟩

/-- Explicit Phase 0A fixture: `Δ_N = 1/2`, `e_disc = 1/8`, `e_model = 1/8`,
`e_cal = 1/16` leaves guaranteed residual margin `3/16 > 0`. -/
theorem margin_fixture_three_sixteenths :
    ∀ Δ_phys : ℝ, |Δ_phys - (1/2 : ℝ)| ≤ (1/8 : ℝ) + 1/8 + 1/16 →
      (3/16 : ℝ) ≤ Δ_phys ∧ 0 < Δ_phys := by
  intro Δ_phys h
  have hs := strict_pos_sign_survival Δ_phys (1/2) (1/8) (1/8) (1/16) h (by norm_num)
  exact ⟨by linarith [hs.2.1], hs.2.2⟩

/-- Sharp boundary counterexample: at equality `total_error = 1/2 = |Δ_N|`,
zero physical contrast `Δ_phys = 0` is permitted. -/
theorem margin_boundary_zero_contrast :
    ∃ Δ_phys : ℝ, |Δ_phys - (1/2 : ℝ)| ≤ (1/4 : ℝ) + 3/16 + 1/16 ∧ Δ_phys = 0 := by
  refine ⟨0, ?_, rfl⟩
  norm_num

/-- Concrete Return D (C1): applying `Integration.Stage3Permission.c1_instantiated_vanishes`
and `InteriorFamilyApplication.full_norm_budget` to any `L`-Lipschitz scalar diagnostic `φ`
on the C1 comparison vector yields:
1. Per-stage quantitative error control by `L * (errors delta hd).budget N`;
2. Finite-stage strict excess certifies nonzero continuum diagnostic;
3. Conversely, any independently established nonzero continuum diagnostic is
   eventually strictly separated with preserved sign at finite stages `N ≥ N₀`. -/
theorem c1_lipschitz_diagnostic_transfer
    (delta : ℝ) (hd : 0 < delta)
    (x : Continuum.InteriorFamilyAdmission.Family delta)
    (φ : Continuum.InteriorFamilyApplication.Comparison → ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ u v, |φ u - φ v| ≤ L * ‖u - v‖) :
    (∀ N : ℕ,
      |φ (Continuum.InteriorFamilyApplication.payload delta hd x) -
       φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)| ≤
        L * (Continuum.InteriorFamilyApplication.errors delta hd).budget N) ∧
    (∀ N : ℕ,
      L * (Continuum.InteriorFamilyApplication.errors delta hd).budget N <
        |φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)| →
      φ (Continuum.InteriorFamilyApplication.payload delta hd x) ≠ 0) ∧
    (φ (Continuum.InteriorFamilyApplication.payload delta hd x) ≠ 0 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        L * (Continuum.InteriorFamilyApplication.errors delta hd).budget N <
          |φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)| ∧
        0 < φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x) *
            φ (Continuum.InteriorFamilyApplication.payload delta hd x)) := by
  let Δ_phys := φ (Continuum.InteriorFamilyApplication.payload delta hd x)
  let Δ_N : ℕ → ℝ := fun N => φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)
  let B : ℕ → ℝ := (Continuum.InteriorFamilyApplication.errors delta hd).budget
  have hbound : ∀ N : ℕ, |Δ_phys - Δ_N N| ≤ L * B N := by
    intro N
    calc
      |Δ_phys - Δ_N N|
          ≤ L * ‖Continuum.InteriorFamilyApplication.payload delta hd x -
                Continuum.InteriorFamilyApplication.approximation delta hd N N x‖ :=
            hLip _ _
      _ ≤ L * Continuum.InteriorFamilyApplication.residual delta hd N N :=
            mul_le_mul_of_nonneg_left
              (Continuum.InteriorFamilyApplication.full_norm_budget delta hd N N x) hL
      _ = L * B N := by
            rw [← Continuum.InteriorFamilyApplication.budget_eq delta hd N]
  have hcert : ∀ N : ℕ, L * B N < |Δ_N N| → Δ_phys ≠ 0 := by
    intro N hlt
    have h0 : |Δ_phys - Δ_N N| ≤ L * B N + 0 + 0 := by
      simpa only [add_zero] using hbound N
    exact (strict_separation_survival Δ_phys (Δ_N N) (L * B N) 0 0 h0
      (by simpa only [add_zero] using hlt)).2
  have hevent : Δ_phys ≠ 0 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      L * B N < |Δ_N N| ∧ 0 < Δ_N N * Δ_phys := by
    intro hne
    have hvan : Tendsto B atTop (𝓝 0) :=
      Integration.Stage3Permission.c1_instantiated_vanishes delta hd
    have hLvan : Tendsto (fun N => (2 * L) * B N) atTop (𝓝 0) := by
      have hm := hvan.const_mul (2 * L)
      simpa only [mul_zero] using hm
    have hpos : 0 < |Δ_phys| := abs_pos.mpr hne
    have hev : ∀ᶠ N in atTop, (2 * L) * B N < |Δ_phys| :=
      (tendsto_order.mp hLvan).2 |Δ_phys| hpos
    rcases eventually_atTop.mp hev with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have h2 : 2 * (L * B N) < |Δ_phys| := by
      have := hN₀ N hN
      linarith
    have hbN : |Δ_phys - Δ_N N| ≤ L * B N := hbound N
    have hBN_nonneg : 0 ≤ L * B N := by
      have : 0 ≤ |Δ_phys - Δ_N N| := abs_nonneg _
      linarith
    have htri : |Δ_phys| - |Δ_N N| ≤ |Δ_phys - Δ_N N| := abs_sub_abs_le_abs_sub _ _
    have hgt : L * B N < |Δ_N N| := by linarith
    have hsign : 0 < Δ_N N * Δ_phys := by
      rcases lt_or_gt_of_ne hne with hneg | hpos'
      · have habs : |Δ_phys| = -Δ_phys := abs_of_neg hneg
        have hle : Δ_phys - Δ_N N ≥ -(L * B N) := (abs_le.mp hbN).1
        have hDN_neg : Δ_N N < 0 := by linarith
        exact mul_pos_of_neg_of_neg hDN_neg hneg
      · have habs : |Δ_phys| = Δ_phys := abs_of_pos hpos'
        have hle : Δ_phys - Δ_N N ≤ L * B N := (abs_le.mp hbN).2
        have hDN_pos : 0 < Δ_N N := by linarith
        exact mul_pos hDN_pos hpos'
    exact ⟨hgt, hsign⟩
  exact ⟨hbound, hcert, hevent⟩

/-- Complete R4 target proposition covering generic operational frame transfer,
non-transfer counterexamples, actual R2/chronological process transfer,
causal-order & comparator non-transfer controls, quantitative discrete-to-continuum
margin survival (bound to C1 `c1_instantiated_vanishes`), and exact companion
citations to C2 `family_joint` and C4 `global_return`. -/
def OperationalFrameTransfer : Prop :=
  -- Part A: Generic frame-map laws and explicit non-transfer counterexamples
  ((∀ (F F' : OperationalFrame) (φ : FrameMap F F') (u : List F.Op) (x : F.State),
      φ.T (F.run u x) = F'.run (u.map φ.τ) (φ.T x)) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F'),
      SplitPair F.q F.g → Function.Injective φ.R_G → SplitPair F'.q F'.g) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F'),
      StrictObservable F.q F.g F.w → Function.Injective φ.R_W → StrictObservable F'.q F'.g F'.w) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F') (C C' S S' : Type)
      (c : F.State → C) (c' : F'.State → C') (R_C : C → C')
      (s : F.State → S) (s' : F'.State → S') (R_S : S → S'),
      (∀ x, c' (φ.T x) = R_C (c x)) → (∀ x, s' (φ.T x) = R_S (s x)) →
      StrictObservable F.q F.g F.w → SplitPair c F.w → SplitPair s F.w →
      Function.Injective φ.R_W →
      StrictObservable F'.q F'.g F'.w ∧ ¬ FactorsOnImage c' F'.w ∧ ¬ FactorsOnImage s' F'.w) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F'),
      FactorsOnImage F.q F.g → Function.Surjective φ.T → Function.Injective φ.R_Q →
      FactorsOnImage F'.q F'.g) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F') (ExtraCert' : Prop),
      StrictObservable F.q F.g F.w → Function.Injective φ.R_W → ExtraCert' →
      StrictObservable F'.q F'.g F'.w ∧ ExtraCert') ∧
   (∃ (F F' : OperationalFrame) (φ : FrameMap F F') (cost cap cost' cap' : ℕ),
      StrictObservable F.q F.g F.w ∧ Function.Injective φ.R_W ∧
      StrictObservable F'.q F'.g F'.w ∧ cost ≤ cap ∧
      ¬ (StrictObservable F'.q F'.g F'.w ∧ cost' ≤ cap')) ∧
   (∃ (F F' : OperationalFrame) (φ : FrameMap F F'),
      StrictObservable F.q F.g F.w ∧ Function.Surjective φ.T ∧
      ¬ StrictObservable F'.q F'.g F'.w ∧ FactorsOnImage (pair F'.q F'.g) F'.w) ∧
   (∃ (F F' : OperationalFrame) (φ : FrameMap F F'),
      FactorsOnImage F.q F.g ∧ Function.Surjective φ.T ∧ Function.Injective φ.R_G ∧
      ¬ FactorsOnImage F'.q F'.g) ∧
   (∃ (F F' : OperationalFrame) (φ : FrameMap F F'),
      FactorsOnImage F.q F.g ∧ Function.Injective φ.R_Q ∧ Function.Injective φ.R_G ∧
      ¬ FactorsOnImage F'.q F'.g) ∧
   (∃ (F F' : OperationalFrame)
      (T : F.State → F'.State) (R_Q : F.QVal → F'.QVal)
      (R_G : F.GVal → F'.GVal) (R_W : F.WVal → F'.WVal)
      (op : F.Op) (op' : F'.Op),
      Function.Bijective T ∧ Function.Bijective R_W ∧
      (∀ x, F'.q (T x) = R_Q (F.q x) ∧ F'.g (T x) = R_G (F.g x) ∧ F'.w (T x) = R_W (F.w x)) ∧
      (∃ x, F'.w (F'.step op' (T x)) ≠ R_W (F.w (F.step op x))))) ∧
  -- Part B: Concrete Return A — R2 process, affine rescaling, chronological adapter & subsystems
  ((crossedAffineReadout coherentPoint = (23/8 : ℝ) ∧
    crossedAffineReadout classicalPoint = (55/8 : ℝ) ∧
    crossedAffineReadout classicalPoint - crossedAffineReadout coherentPoint = 4 ∧
    StrictObservable (quantum crossedModel) (geometry crossedModel) crossedAffineReadout ∧
    ¬ FactorsOnImage (comparison crossedModel) crossedAffineReadout ∧
    ¬ FactorsOnImage (schedule crossedModel) crossedAffineReadout) ∧
   ((∀ j : State crossedModel,
      (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf j)).val = j.val.2) ∧
    (∀ j : State crossedModel,
      assayValue crossedModel crossedAssay j =
        OriginalStrictWitness.terminalProbe (OriginalTOPlusCore.JoinReturn.nominalOf j))) ∧
   ((∀ (P Q : List Operational.TrustedLab.Symbol) (ψ : Qubit → ℂ) (ρ : Density Qubit)
      (w : Operational.TrustedLab.Outcomes P) (v : Operational.TrustedLab.Outcomes Q),
      Chronological.Fixed.qprime (Chronological.Fixed.wordReports P)
        (Chronological.Fixed.wordReports Q) (Chronological.Fixed.wordFallback P)
        (Operational.History.Output.targetOuter ψ ⊗ₖ ρ.matrix) w v =
      Operational.History.Output.processOutput (Operational.TrustedLab.wordChoi P w)
        (Operational.TrustedLab.wordChoi Q v) (switch ψ ρ.matrix)) ∧
    (∀ (ψ : Qubit → ℂ) (ρ : Density Qubit) (r : ProductFrame.Settings) (a b f : Qubit),
      Chronological.Fixed.witnessBehavior ψ ρ.matrix r a b f =
        MeasurementReturn.probability r a b f (switch ψ ρ.matrix)) ∧
    (∀ (ψ : Qubit → ℂ) (ρ : Density Qubit),
      Chronological.witnessFunctional (Chronological.Fixed.witnessBehavior ψ ρ.matrix) =
        Matrix.trace (WitnessModel.witness * switch ψ ρ.matrix))) ∧
   ((Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target WitnessModel.control.matrix)).re =
        assayValue crossedModel crossedAssay coherentPoint ∧
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target dephasedControl.matrix)).re =
        assayValue crossedModel crossedAssay classicalPoint ∧
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target dephasedControl.matrix)).re -
    (Chronological.witnessFunctional
      (Chronological.Fixed.witnessBehavior WitnessModel.target WitnessModel.control.matrix)).re = 2 ∧
    StrictObservable chronologicalFrame.q chronologicalFrame.g chronologicalFrame.w ∧
    StrictObservable crossedStaticFrame.q crossedStaticFrame.g crossedStaticFrame.w) ∧
   (TimeDelocalized.inputAlgebra TimeDelocalized.bitFlip ≠
      (TimeDelocalized.bitFlip ⊗ₖ
        (1 : CMatrix (TimeDelocalized.Complement Qubit) (TimeDelocalized.Complement Qubit))).submatrix
        TimeDelocalized.inputLocal TimeDelocalized.inputLocal ∧
    TimeDelocalized.outputAlgebra TimeDelocalized.bitFlip ≠
      (TimeDelocalized.bitFlip ⊗ₖ
        (1 : CMatrix (TimeDelocalized.Complement Qubit) (TimeDelocalized.Complement Qubit))).submatrix
        TimeDelocalized.outputLocal TimeDelocalized.outputLocal)) ∧
  -- Part C: Concrete Return B (causal-order non-transfer) & Return C (QFT-vs-GPT comparator non-transfer)
  ((DescriptorDevice.callA (DescriptorDevice.prepare referenceSource true)
        DescriptorDevice.flipInstrument () =
      some (1, DescriptorDevice.afterA referenceSource true
        (DescriptorDevice.flipInstrument.operation ())) ∧
    (DescriptorDevice.afterA referenceSource true
      (DescriptorDevice.flipInstrument.operation ())).finalState.matrix ≠
        DescriptorDevice.advertisedFlipOutput ∧
    Matrix.trace (DescriptorDevice.targetZero *
      (DescriptorDevice.afterA referenceSource true
        (DescriptorDevice.flipInstrument.operation ())).finalState.matrix) = 1 ∧
    Matrix.trace (DescriptorDevice.targetZero * DescriptorDevice.advertisedFlipOutput) = 0 ∧
    runtimeStatistic = -(1/16 : ℝ)) ∧
   ((∃ (p : Qubit → ℝ) (c : Qubit → Comb.Branch),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ Comb.mixture p c = ProcessEscapes.dropRS.seed) ∧
    Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropRS) =
      Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropFO) ∧
    Physical.Nominal.geometry (Physical.Nominal.prepare ProcessEscapes.dropRS) =
      Physical.Nominal.geometry (Physical.Nominal.prepare ProcessEscapes.dropFO) ∧
    dephase ProcessEscapes.dropRS.seed = dephase ProcessEscapes.dropFO.seed ∧
    (Operational.Experiments.probability
        (ProcessEscapes.model ProcessEscapes.dropFO [] [] InstrumentBranchObservability.hTree)
        () () InstrumentBranchObservability.hLeaf (sectorEffect 0) -
     Operational.Experiments.probability
        (ProcessEscapes.model ProcessEscapes.dropRS [] [] InstrumentBranchObservability.hTree)
        () () InstrumentBranchObservability.hLeaf (sectorEffect 0) = 1/2) ∧
    Physical.CalibratedWitness.statistic
      (Physical.state (Physical.initialPublic ProcessEscapes.dropFO)) = -(1/16 : ℝ) ∧
    Physical.CalibratedWitness.statistic
      (Physical.state (Physical.initialPublic ProcessEscapes.dropRS)) = 31/16) ∧
   (CheckedField.Control ∧
    (1/8 : ℝ) ≤ entanglementSignal CheckedField.model ∧
    (∃ m : Model,
      m ∈ B CheckedField.row ∧
      classicality .qft m ∧
      ¬ classicality .gpt m ∧
      (1/100 : ℝ) + 1/1000 < entanglementSignal m ∧
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        Mediation.D2ActualAdapters.QFT.quantumOutput Mediation.D2ActualAdapters.QFT.actual) ∧
    (¬ ∀ m : Model, classicality .qft m → classicality .gpt m))) ∧
  -- Part D: Concrete Return D — quantitative margin transfer, C1 vanishing budget, and C2/C4 companions
  ((∀ (a_phys a_N b_phys b_N e_a e_b : ℝ),
      |a_phys - a_N| ≤ e_a → |b_phys - b_N| ≤ e_b →
      |(a_phys - b_phys) - (a_N - b_N)| ≤ e_a + e_b) ∧
   (∀ (Δ_phys Δ_N e_disc e_model e_cal : ℝ),
      |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal →
      |Δ_N| - (e_disc + e_model + e_cal) ≤ |Δ_phys|) ∧
   (∀ (Δ_phys Δ_N e_disc e_model e_cal : ℝ),
      |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal →
      e_disc + e_model + e_cal < |Δ_N| →
      0 < |Δ_phys| ∧ Δ_phys ≠ 0) ∧
   (∀ (Δ_phys Δ_N e_disc e_model e_cal : ℝ),
      |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal →
      e_disc + e_model + e_cal < Δ_N →
      0 < Δ_N - (e_disc + e_model + e_cal) ∧
      Δ_N - (e_disc + e_model + e_cal) ≤ Δ_phys ∧ 0 < Δ_phys) ∧
   (∀ Δ_phys : ℝ, |Δ_phys - (1/2 : ℝ)| ≤ (1/8 : ℝ) + 1/8 + 1/16 →
      (3/16 : ℝ) ≤ Δ_phys ∧ 0 < Δ_phys) ∧
   (∃ Δ_phys : ℝ, |Δ_phys - (1/2 : ℝ)| ≤ (1/4 : ℝ) + 3/16 + 1/16 ∧ Δ_phys = 0) ∧
   (∀ (delta : ℝ) (hd : 0 < delta),
      Continuum.GenericCompactWitness.Vanishes
        (Continuum.InteriorFamilyApplication.errors delta hd).budget) ∧
   (∀ (delta : ℝ) (hd : 0 < delta)
      (x : Continuum.InteriorFamilyAdmission.Family delta)
      (φ : Continuum.InteriorFamilyApplication.Comparison → ℝ)
      (L : ℝ), 0 ≤ L → (∀ u v, |φ u - φ v| ≤ L * ‖u - v‖) →
      (∀ N : ℕ,
        |φ (Continuum.InteriorFamilyApplication.payload delta hd x) -
         φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)| ≤
          L * (Continuum.InteriorFamilyApplication.errors delta hd).budget N) ∧
      (∀ N : ℕ,
        L * (Continuum.InteriorFamilyApplication.errors delta hd).budget N <
          |φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)| →
        φ (Continuum.InteriorFamilyApplication.payload delta hd x) ≠ 0) ∧
      (φ (Continuum.InteriorFamilyApplication.payload delta hd x) ≠ 0 →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          L * (Continuum.InteriorFamilyApplication.errors delta hd).budget N <
            |φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x)| ∧
          0 < φ (Continuum.InteriorFamilyApplication.approximation delta hd N N x) *
              φ (Continuum.InteriorFamilyApplication.payload delta hd x))) ∧
   (∀ t : Continuum.C2CausalFamilyOriginalReturn.Member,
      Continuum.C2Spherical.Joint t ∧
      Tendsto (Continuum.C2CausalFamilyOriginalReturn.finiteMeasureReadout t) atTop
        (𝓝 (Continuum.C2CausalFamilyOriginalReturn.targetMeasureReadout t))) ∧
   (∀ q : Continuum.Radiation.Data,
      (∃ Ψ : Continuum.Radiation.Charts q, Continuum.Radiation.Realization q Ψ) ∧
      ∃ c : ℝ,
        (∀ x ∈ Continuum.Radiation.domain,
          Continuum.EinsteinGlobal.einstein (Continuum.Radiation.metric q)
            (Continuum.Radiation.inverse q) x + c • Continuum.Radiation.metric q x =
            (8 * Real.pi * q.GN) • Continuum.Radiation.stress q x) ∧
        c = 0))

/-- Registered R4 target theorem (0 universe parameters). -/
theorem operational_frame_transfer : OperationalFrameTransfer := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ φ u x => φ.comm_run u x,
      fun _ _ φ hs hi => φ.splitPair_transfer_qg hs hi,
      fun _ _ φ hs hi => φ.strict_transfer hs hi,
      fun _ _ φ _ _ _ _ c c' R_C s s' R_S hc hs hst hcomp hsched hi =>
        φ.strict_comparison_schedule_transfer c c' R_C s s' R_S hc hs hst hcomp hsched hi,
      fun _ _ φ hf hs hi => φ.factors_transfer_qg hf hs hi,
      fun _ _ φ _ hst hi hex => φ.membership_transfer_conditional hst hi hex,
      membership_extra_cert_necessary,
      counterexample_collapsed_readout,
      counterexample_collapsed_parent,
      counterexample_unreached_state,
      counterexample_passive_equal_incompatible_intervention⟩
  · exact ⟨crossedAffine_values_and_strict,
      crossedModel_nominal_pullback,
      ⟨Chronological.Fixed.all_original_words_return,
       Chronological.Fixed.witness_behavior_return,
       Chronological.Fixed.named_fS_factor⟩,
      ⟨chronological_witness_contrast_return.1,
       chronological_witness_contrast_return.2.1,
       chronological_witness_contrast_return.2.2.2.2,
       chronologicalFrame_strict_and_transfer.1,
       chronologicalFrame_strict_and_transfer.2⟩,
      ⟨subsystem_transfer_and_boundary.2.2.2.2.1,
       subsystem_transfer_and_boundary.2.2.2.2.2⟩⟩
  · have hdt := causal_order_dropped_trust_control
    have hdr := causal_order_dropRS_control
    have hcm := comparator_qft_not_gpt_control
    exact ⟨⟨hdt.1, hdt.2.1, hdt.2.2.1, hdt.2.2.2.1, hdt.2.2.2.2.1⟩,
      ⟨hdr.1, hdr.2.1, hdr.2.2.1, hdr.2.2.2.1, hdr.2.2.2.2.1,
       hdr.2.2.2.2.2.1, hdr.2.2.2.2.2.2.1⟩,
      ⟨hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1⟩⟩
  · exact ⟨contrast_error_of_endpoint_errors,
      margin_lower_bound,
      strict_separation_survival,
      strict_pos_sign_survival,
      margin_fixture_three_sixteenths,
      margin_boundary_zero_contrast,
      Integration.Stage3Permission.c1_instantiated_vanishes,
      fun delta hd x φ L hL hLip => c1_lipschitz_diagnostic_transfer delta hd x φ L hL hLip,
      Continuum.C2Spherical.family_joint,
      Continuum.Radiation.global_return⟩

end SixBirdsQGGR.Completion.Ext
