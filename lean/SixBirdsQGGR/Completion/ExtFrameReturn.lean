import SixBirdsQGGR.Completion.ExtFrameMargins

/-! Route R4 (`ROUTE-EXT-OPERATIONAL-FRAME-TRANSFER`), Module 5 (Downstream Return):
Consumes `operational_frame_transfer`, `Packages.strict_iff_pair_split`,
R2 `crossed_apparatus_return`, and R1 `robust_parent_return` to establish the
complete scoped operational frame-transfer return:
1. Generic frame-map laws (word induction, split-pair & strictness transfer via
   `strict_iff_pair_split`, positive factorization under surjective `T` +
   injective `R_Q`, side-certificate necessity, and all 4 non-transfer controls);
2. Concrete Return A — R2 buffered apparatus & chronological pullback (witness
   `-1/16` vs `31/16`, gap `2`, affine rescaling `2w+3` gap `4`, R1 exact shadow
   exclusions on `crossedModel`, and `TimeDelocalized` non-time-local boundary);
3. Concrete Returns B & C — causal-order non-transfer (dropped-trust calibration
   failure `1` vs `0`; dephased/drop-RS passive agreement with future diff `1/2`
   & witness gap `2`) and same-model QFT-vs-GPT comparator non-transfer
   preserving entanglement margin and field marginal;
4. Concrete Return D — quantitative discrete-to-continuum margin survival
   (`|Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal`, strict excess, `3/16` fixture,
   `total_error = 1/2` zero-contrast boundary, C1 `c1_instantiated_vanishes` &
   Lipschitz diagnostic transfer, plus exact companion statements of C2
   `family_joint` and C4 `global_return`). -/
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

/-- Complete R4 downstream return proposition. -/
def OperationalFrameReturn : Prop :=
  -- 1. Generic frame-map transfer laws and non-transfer boundaries
  ((∀ (F F' : OperationalFrame) (φ : FrameMap F F') (u : List F.Op) (x : F.State),
      φ.T (F.run u x) = F'.run (u.map φ.τ) (φ.T x)) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F'),
      SplitPair F.q F.g → Function.Injective φ.R_G → SplitPair F'.q F'.g) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F'),
      StrictObservable F.q F.g F.w → Function.Injective φ.R_W → StrictObservable F'.q F'.g F'.w) ∧
   (∀ (F F' : OperationalFrame) (φ : FrameMap F F'),
      FactorsOnImage F.q F.g → Function.Surjective φ.T → Function.Injective φ.R_Q →
      FactorsOnImage F'.q F'.g) ∧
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
  -- 2. Concrete Return A: R2 apparatus, chronological pullback, R1 shadow exclusions & subsystem boundary
  (Gravity.Buffered crossedModel ∧
   JoinPredicate crossedModel ∧
   StrictObservable (quantum crossedModel) (geometry crossedModel)
     (assayValue crossedModel crossedAssay) ∧
   SplitPair (pair (quantum crossedModel) (geometry crossedModel))
     (assayValue crossedModel crossedAssay) ∧
   ¬ ShadowQPredicate crossedModel ∧
   ¬ ShadowGPredicate crossedModel ∧
   crossedAffineReadout coherentPoint = (23/8 : ℝ) ∧
   crossedAffineReadout classicalPoint = (55/8 : ℝ) ∧
   crossedAffineReadout classicalPoint - crossedAffineReadout coherentPoint = 4 ∧
   StrictObservable (quantum crossedModel) (geometry crossedModel) crossedAffineReadout ∧
   (∀ j : State crossedModel,
     (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf j)).val = j.val.2) ∧
   (∀ j : State crossedModel,
     assayValue crossedModel crossedAssay j =
       OriginalStrictWitness.terminalProbe (OriginalTOPlusCore.JoinReturn.nominalOf j)) ∧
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
    StrictObservable chronologicalFrame.q chronologicalFrame.g chronologicalFrame.w) ∧
   (TimeDelocalized.inputAlgebra TimeDelocalized.bitFlip ≠
      (TimeDelocalized.bitFlip ⊗ₖ
        (1 : CMatrix (TimeDelocalized.Complement Qubit) (TimeDelocalized.Complement Qubit))).submatrix
        TimeDelocalized.inputLocal TimeDelocalized.inputLocal ∧
    TimeDelocalized.outputAlgebra TimeDelocalized.bitFlip ≠
      (TimeDelocalized.bitFlip ⊗ₖ
        (1 : CMatrix (TimeDelocalized.Complement Qubit) (TimeDelocalized.Complement Qubit))).submatrix
        TimeDelocalized.outputLocal TimeDelocalized.outputLocal)) ∧
  -- 3. Concrete Returns B & C: causal-order non-transfer & QFT-vs-GPT comparator non-transfer
  (((DescriptorDevice.afterA referenceSource true
       (DescriptorDevice.flipInstrument.operation ())).finalState.matrix ≠
         DescriptorDevice.advertisedFlipOutput ∧
    Matrix.trace (DescriptorDevice.targetZero *
      (DescriptorDevice.afterA referenceSource true
        (DescriptorDevice.flipInstrument.operation ())).finalState.matrix) = 1 ∧
    Matrix.trace (DescriptorDevice.targetZero * DescriptorDevice.advertisedFlipOutput) = 0 ∧
    runtimeStatistic = -(1/16 : ℝ)) ∧
   (Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropRS) =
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
  -- 4. Concrete Return D: quantitative margin survival, C1 vanishing budget & C2/C4 companions
  ((∀ (Δ_phys Δ_N e_disc e_model e_cal : ℝ),
      |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal →
      e_disc + e_model + e_cal < |Δ_N| →
      0 < |Δ_phys| ∧ Δ_phys ≠ 0) ∧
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

/-- Registered R4 return theorem (0 universe parameters), explicitly consuming
`operational_frame_transfer`, `Packages.strict_iff_pair_split`, R2
`crossed_apparatus_return`, and R1 `robust_parent_return`. -/
theorem operational_frame_return : OperationalFrameReturn := by
  have hT : OperationalFrameTransfer := operational_frame_transfer
  have hR2 : CrossedApparatusReturn := crossed_apparatus_return
  have hR1 : RobustParentReturn := robust_parent_return
  have hStrict : StrictObservable (quantum crossedModel) (geometry crossedModel)
      (assayValue crossedModel crossedAssay) := hR2.2.2.2.1
  have hPairSplit : SplitPair (pair (quantum crossedModel) (geometry crossedModel))
      (assayValue crossedModel crossedAssay) :=
    (strict_iff_pair_split (quantum crossedModel) (geometry crossedModel)
      (assayValue crossedModel crossedAssay)).mp hStrict
  have hSibSplits := (siblings_iff_opposite_splits (quantum crossedModel) (geometry crossedModel)).mp
    hR2.2.2.1
  have hNoSQ : ¬ ShadowQPredicate crossedModel := hR1.1 crossedModel hSibSplits.1
  have hNoSG : ¬ ShadowGPredicate crossedModel := hR1.2.1 crossedModel hSibSplits.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hT.1.1, hT.1.2.1, hT.1.2.2.1, hT.1.2.2.2.2.1,
      hT.1.2.2.2.2.2.2.1, hT.1.2.2.2.2.2.2.2.1, hT.1.2.2.2.2.2.2.2.2.1,
      hT.1.2.2.2.2.2.2.2.2.2.1, hT.1.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨hR2.1, hR2.2.1, hStrict, hPairSplit, hNoSQ, hNoSG,
      hT.2.1.1.1, hT.2.1.1.2.1, hT.2.1.1.2.2.1, hT.2.1.1.2.2.2.1,
      hT.2.1.2.1.1, hT.2.1.2.1.2,
      ⟨hT.2.1.2.2.2.1.1, hT.2.1.2.2.2.1.2.1, hT.2.1.2.2.2.1.2.2.1, hT.2.1.2.2.2.1.2.2.2.1⟩,
      hT.2.1.2.2.2.2⟩
  · exact ⟨⟨hT.2.2.1.1.2.1, hT.2.2.1.1.2.2.1, hT.2.2.1.1.2.2.2.1, hT.2.2.1.1.2.2.2.2⟩,
      ⟨hT.2.2.1.2.1.2.1, hT.2.2.1.2.1.2.2.1, hT.2.2.1.2.1.2.2.2.1,
       hT.2.2.1.2.1.2.2.2.2.1, hT.2.2.1.2.1.2.2.2.2.2.1, hT.2.2.1.2.1.2.2.2.2.2.2⟩,
      hT.2.2.1.2.2⟩
  · exact ⟨hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1,
      hT.2.2.2.2.2.2.2.2.2.1,
      fun delta hd x φ L hL hLip =>
        ⟨(hT.2.2.2.2.2.2.2.2.2.2.1 delta hd x φ L hL hLip).2.1,
         (hT.2.2.2.2.2.2.2.2.2.2.1 delta hd x φ L hL hLip).2.2⟩,
      hT.2.2.2.2.2.2.2.2.2.2.2.1,
      hT.2.2.2.2.2.2.2.2.2.2.2.2⟩

end SixBirdsQGGR.Completion.Ext
