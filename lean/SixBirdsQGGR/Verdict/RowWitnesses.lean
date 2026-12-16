import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.RowTransports

/-! Explicit base-box witnesses closing the remaining `(gie, order)` regimes
for V2.V.ROWS in the unchanged frozen ConcreteSemantics universe:
1. `NegNegQuantumShadowQ`: `.quantum` `(gie=.neg, order=.neg)` `SHADOW_Q` witness
   (admitting `attachDirectId` for `.direct` rows).
2. `NegPosJoin`: repointed `OriginalTOPlusCore.model` at `|00⟩⟨00|` giving
   `(gie=.neg, order=.pos)` `JOIN` + `BaseLawful` + `Within`.
3. `NegPosShadowQ`: repointed `SharedShadowQNative.model` at `|+⟩_c ⊗ |0⟩_s`
   giving `(gie=.neg, order=.pos)` `SHADOW_Q`.
4. `BlockDiagShadowG`: 4-letter block-diagonal `SHADOW_G` witness parameterized
   by `direct : Option FrozenCarrier.DirectPrimitive`, giving `(gie=.neg, order=.pos)`
   for `none` (`seqAGBG`) and `(gie=.pos, order=.pos)` for `some cz` (`direct`/`unresolved`).
5. `headline_shadowG_transport`: bidirectional reduction of `.shadowG` across all
   45 rows with `r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos` to the
   single row `OriginalDisjointControl.row .gpt`. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 500000
set_option maxRecDepth 1400
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.RowWitnesses
open Process Mediation Packages ConcreteSemantics FixedMediatorWords RowTransports

/-! ### Helper: `|00⟩⟨00|` separability, CZ invariance, and zero negativity -/

def basis00 : Density Classification.Path := Density.basis ((0, 0) : Classification.Path)

theorem basis00_separable : Classification.SeparableMatrix basis00.matrix := by
  refine ⟨1, fun _ => 1, fun _ => Density.basis 0, fun _ => Density.basis 0,
    fun _ => zero_le_one, by simp, ?_⟩
  simpa [basis00] using ConcreteTier3Records.basis_tensor (0 : Process.Qubit) (0 : Process.Qubit)

theorem cz_fixes_basis00 :
    PositiveBusBridge.cz * basis00.matrix * PositiveBusBridge.czᴴ = basis00.matrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [PositiveBusBridge.cz, RetainedQubitFamilies.phaseSign, basis00, Density.basis_matrix,
      Matrix.diagonal_apply, Matrix.single_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem negativity_zero_of_separable (R : Density Classification.Path)
    (hsep : Classification.SeparableMatrix R.matrix) :
    negativity (Classification.partialTranspose R.matrix) = 0 := by
  have hp := Classification.separable_partialTranspose_positive _ hsep
  have ht : Matrix.trace (Classification.partialTranspose R.matrix) = 1 := R.trace_one
  rw [negativity_eq_sum_negative _ hp.isHermitian ht]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hp.eigenvalues_nonneg i))

theorem basis00_negativity_zero :
    negativity (Classification.partialTranspose basis00.matrix) = 0 :=
  negativity_zero_of_separable basis00 basis00_separable

/-! ### Section 1: `.quantum` `(gie=.neg, order=.neg)` `SHADOW_Q` witness -/

namespace NegNegQuantumShadowQ

def model : Model :=
  {OriginalShadowQ.model with point := {OriginalShadowQ.model.point with matter := basis00}}

def row : Row := ⟨.pos, .seqAGBG, .neg, .neg, .neg, .gpt⟩

theorem actual_shadowQ : ShadowQPredicate model := OriginalShadowQ.actual_shadowQ

private theorem temporal_density_eq :
    (temporalDensity model model.point).matrix =
      PositiveBusBridge.halfMediator.matrix ⊗ₖ basis00.matrix := by
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path)) *
    ((FrozenCarrier.orderControl PositiveBusBridge.core model.point).matrix ⊗ₖ basis00.matrix) * 1ᴴ = _
  rw [PositiveBusBridge.control_matrix]
  simp
  rfl

private theorem temporal_selected_eq (z : Process.Qubit) :
    temporalSelected model model.point z = (1/2 : ℂ) • basis00.matrix := by
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) *
      (temporalDensity model model.point).matrix *
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm) = _
  rw [temporal_density_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have htr : Matrix.trace (TemporalTest.orderProjector z * PositiveBusBridge.halfMediator.matrix *
      (TemporalTest.orderProjector z)ᴴ) = (1/2 : ℂ) := by
    have he (i j : Process.Qubit) : PositiveBusBridge.halfMediator.matrix i j =
        if i = j then (1/2 : ℂ) else 0 := by
      by_cases h : i = j
      · subst j; simpa only [if_pos rfl] using OriginalShadowGControl.half_diagonal i
      · rw [OriginalShadowGControl.half_offdiagonal i j h, if_neg h]
    delta TemporalTest.orderProjector
    fin_cases z <;>
      norm_num [Classification.plusDensity, he, Matrix.trace, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        map_ofNat, map_div₀, Complex.mul_re, Complex.mul_im, Complex.ext_iff]
  ext i j
  change (∑ c : Process.Qubit, (TemporalTest.orderProjector z * PositiveBusBridge.halfMediator.matrix *
    (TemporalTest.orderProjector z)ᴴ) c c * basis00.matrix i j) = _
  rw [← Finset.sum_mul]
  change Matrix.trace _ * basis00.matrix i j = _
  rw [htr]
  rfl

private theorem basis00_chsh :
    (Matrix.trace (TemporalTest.chshOperator * basis00.matrix)).re = -Real.sqrt 2 := by
  rw [show basis00.matrix = Matrix.single ((0, 0) : Classification.Path) (0, 0) (1 : ℂ)
    from Density.basis_matrix _, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  have root_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have square : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  norm_num [TemporalTest.chshOperator, TemporalTest.c10, TemporalTest.c11, TemporalTest.c20,
    TemporalTest.c21, TemporalTest.y, TemporalTest.z, Classification.pauliZ, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, ← Complex.ofReal_inv]
  field_simp
  nlinarith [square]

private theorem temporal_neg : temporalCompatible .neg model := by
  have mass (z : Process.Qubit) : bellMass model model.point z = 1/2 := by
    change (Matrix.trace (temporalSelected model model.point z)).re = _
    rw [temporal_selected_eq, Matrix.trace_smul, basis00.trace_one]
    norm_num [smul_eq_mul, Complex.div_re]
  refine ⟨⟨0, by rw [mass]; norm_num [TemporalTest.branchSensitivity]⟩, ?_⟩
  intro z _
  change |(Matrix.trace (TemporalTest.chshOperator * temporalSelected model model.point z)).re /
      (Matrix.trace (temporalSelected model model.point z)).re| + (1/100 : ℝ) ≤ 2
  rw [temporal_selected_eq, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, basis00.trace_one]
  have scalar (w : ℂ) : ((1/2 : ℂ) • w).re = (1/2 : ℝ) * w.re := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_one, ← Complex.ofReal_div]
    simp [smul_eq_mul, Complex.mul_re]
  rw [scalar, scalar, basis00_chsh, Complex.one_re, mul_one]
  have cancel : (1/2 : ℝ) * -Real.sqrt 2 / (1/2) = -Real.sqrt 2 := by ring
  rw [cancel, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have sq2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem actual_compatible : model ∈ B row := by
  refine ⟨⟨trivial, ?_, PositivePackage.Core.actual_admitted.2.2.1, ?_⟩, ?_, ?_⟩
  · exact (OriginalShadowQ.allowed_iff model.point).mpr rfl
  · intro q hq
    have hl := PositivePackage.Core.actual_admitted.2.2.2 q hq
    cases q <;> exact hl
  · exact ⟨⟨rfl, fun _ => basis00_separable⟩, PositivePackage.Physics.actual_newton,
      PositivePackage.Physics.actual_generator_law,
      fun _ => ⟨OriginalNullWitness.actual_zych_law, PositivePackage.Physics.actual_shared_temporal,
        basis00_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩
  · refine ⟨?_, ?_, temporal_neg, ?_⟩
    · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
      rw [PositivePackage.Physics.actual_force_signal]; norm_num
    · change negativity (Classification.partialTranspose
          (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.matrix) +
        (1/1000 : ℝ) ≤ 1/100
      rw [PositiveBusBridge.native_matter]
      change negativity (Classification.partialTranspose
          (PositiveBusBridge.cz * basis00.matrix * PositiveBusBridge.czᴴ)) + (1/1000 : ℝ) ≤ 1/100
      rw [cz_fixes_basis00, basis00_negativity_zero]; norm_num
    · change predictedPSD OriginalNullWitness.spectral 100 +
        (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
      rw [OriginalNullWitness.spectral_signal_zero]; norm_num

end NegNegQuantumShadowQ

/-! ### Section 2: `(gie=.neg, order=.pos)` `JOIN` + `Within` + `BaseLawful` witness -/

namespace NegPosJoin

def model : Model :=
  {OriginalTOPlusCore.model with point := {OriginalTOPlusCore.model.point with matter := basis00}}

def row : Row := ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩

theorem actual_within : refinementFamily.Within model :=
  OriginalTOPlusCore.actual_within_original_family

theorem actual_join : JoinPredicate model := by
  obtain ⟨shared, assay, d, matching, refinement, schedule, program, probe, sources,
    preparationCost, readoutCost, paid, unit, debit, rq, rg, prep, cert⟩ :=
    OriginalTOPlusCore.JoinReturn.actual_JoinPredicate
  cases assay with
  | mk entries =>
    have qsame (q : Query OriginalTOPlusCore.core) (j : State model) :
        queryValue model q j = queryValue OriginalTOPlusCore.model q j := by cases q <;> rfl
    have csame (q : Query OriginalTOPlusCore.core) :
        queryCost model q = queryCost OriginalTOPlusCore.model q := by cases q <;> rfl
    have cost_same : assayCost model ⟨entries⟩ = assayCost OriginalTOPlusCore.model ⟨entries⟩ := by
      unfold assayCost
      apply congrArg (fun x => 1 + x)
      apply congrArg List.sum
      apply List.map_congr_left
      intro e _; exact csame (model.menu.get e.1)
    have assay_same : assayValue model ⟨entries⟩ = assayValue OriginalTOPlusCore.model ⟨entries⟩ := by
      funext j; unfold assayValue; apply congrArg List.sum; apply List.map_congr_left
      intro e _; exact congrArg (fun v => e.2 * v) (qsame (model.menu.get e.1) j)
    have ans_same : geometryAnswer model = geometryAnswer OriginalTOPlusCore.model := by
      funext q v
      rcases q with ((i | e) | (c | (t | t))) <;> obtain ⟨g, w⟩ := v <;> cases g <;> rfl
    have claim_same : claimAnswer model = claimAnswer OriginalTOPlusCore.model := by
      funext q j
      cases q with
      | inl q => rfl
      | inr q => simp only [claimAnswer, ans_same]; rfl
    have tab_same (j : State model) :
        (fun i => queryValue model (model.menu.get i) j) =
          (fun i => queryValue OriginalTOPlusCore.model (OriginalTOPlusCore.model.menu.get i) j) :=
      funext fun i => qsame (model.menu.get i) j
    refine ⟨shared, ⟨entries⟩, d, ?_, refinement, schedule, program, ?_, sources,
      preparationCost, ?_, ?_, unit, ?_, ?_, ?_, prep, cert⟩
    · simpa only [Matching, ans_same, claim_same] using matching
    · rw [assay_same]; exact probe
    · rw [cost_same]; exact readoutCost
    · intro j; rw [cost_same]; exact paid j
    · rw [cost_same]; exact debit
    · obtain ⟨dec, hdec⟩ := rq; exact ⟨dec, fun j => (congrArg dec (tab_same j)).trans (hdec j)⟩
    · obtain ⟨dec, hdec⟩ := rg; exact ⟨dec, fun j => (congrArg dec (tab_same j)).trans (hdec j)⟩

theorem actual_baseLawful : ∃ d : Package model, BaseLawful model d := by
  obtain ⟨_, _, d, matching, _, _, _, _, _, _, _, _, _, _, _, _, _, cert⟩ := actual_join
  have hfr : d.package.formedR = Set.univ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fr, _⟩ := matching
    exact fr
  refine ⟨d.package, matching, cert.1.1, cert.1.2.1, cert.1.2.2.1, cert.1.2.2.2.1,
    cert.1.2.2.2.2.2.2.2.1, fun j => by
      have hER := cert.1.2.1.2.2 j (by rw [hfr]; trivial)
      rw [hER]; exact ⟨rfl, rfl⟩⟩

private def ketIn : Process.Qubit × Classification.Path → ℂ :=
  fun q => if q.2 = (0, 0) then 1 else 0

private def ketOut : Process.Qubit × Classification.Path → ℂ :=
  fun q => if q.1 = 0 then Complex.I / 2 else if q.2.1 = q.2.2 then Complex.I / 2 else -(Complex.I / 2)

private theorem local_col0 (c i : Process.Qubit) :
    OriginalTOPlusCore.localBranch c i 0 =
      if c = 1 ∧ i = 0 then -(1 + Complex.I) / 2 else (1 + Complex.I) / 2 := by
  fin_cases c <;> fin_cases i <;>
    norm_num [OriginalTOPlusCore.localBranch, OriginalTOPlusCore.a, OriginalTOPlusCore.b,
      Classification.pauliX, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem temporal_mul_ketIn :
    OriginalTOPlusCore.temporalOperation *ᵥ ketIn = ketOut := by
  funext ⟨c, ⟨a, b⟩⟩
  change (∑ q : Process.Qubit × Classification.Path,
    OriginalTOPlusCore.temporalOperation (c, (a, b)) q * ketIn q) = ketOut (c, (a, b))
  have hsum : (∑ q : Process.Qubit × Classification.Path,
      OriginalTOPlusCore.temporalOperation (c, (a, b)) q * ketIn q) =
      OriginalTOPlusCore.localBranch c a 0 * OriginalTOPlusCore.localBranch c b 0 := by
    rw [Fintype.sum_prod_type]
    simp [OriginalTOPlusCore.temporalOperation, ControlledSchur.controlled, ketIn,
      Matrix.kroneckerMap_apply]
  rw [hsum, local_col0, local_col0]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    norm_num [ketOut, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem input_rank_one :
    (FrozenCarrier.orderControl OriginalTOPlusCore.core model.point).matrix ⊗ₖ basis00.matrix =
      (1/2 : ℂ) • Matrix.vecMulVec ketIn (star ketIn) := by
  rw [OriginalTOPlusCore.control_matrix]
  ext ⟨c, x⟩ ⟨d, y⟩
  change WitnessModel.control.matrix c d * basis00.matrix x y = _
  rw [WitnessModel.control_entry]
  simp only [basis00, Density.basis_matrix, Matrix.single_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ketIn]
  by_cases hx : x = (0, 0) <;> by_cases hy : y = (0, 0) <;> simp [hx, hy, eq_comm]

private theorem temporal_density_eq :
    (temporalDensity model model.point).matrix =
      (1/2 : ℂ) • Matrix.vecMulVec ketOut (star ketOut) := by
  change OriginalTOPlusCore.temporalOperation *
      ((FrozenCarrier.orderControl OriginalTOPlusCore.core model.point).matrix ⊗ₖ basis00.matrix) *
      OriginalTOPlusCore.temporalOperationᴴ = _
  rw [input_rank_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star, temporal_mul_ketIn]

private theorem temporal_selected_zero :
    temporalSelected model model.point 0 = OriginalTOPlusCore.selected 0 := by
  unfold temporalSelected
  rw [temporal_density_eq]
  delta TemporalTest.orderProjector
  ext ⟨i, j⟩ ⟨l, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases n <;>
    norm_num [map_ofNat, map_div₀, Complex.div_re, Complex.div_im, OriginalTOPlusCore.selected,
      ketOut, Classification.plusDensity, partialTraceRight, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Equiv.prodComm_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem temporal_pos : temporalCompatible .pos model := by
  obtain ⟨_, hm, hs⟩ := OriginalTOPlusCore.actual_temporal_positive
  have hmass : bellMass model model.point 0 = bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0 := by
    change TemporalTest.mass (temporalSelected model model.point 0) =
      TemporalTest.mass (temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0)
    rw [temporal_selected_zero, OriginalTOPlusCore.temporal_selected]
  have hscore : bellScore model model.point 0 = bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0 := by
    change TemporalTest.conditionalCHSH (temporalSelected model model.point 0) =
      TemporalTest.conditionalCHSH (temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0)
    rw [temporal_selected_zero, OriginalTOPlusCore.temporal_selected]
  refine ⟨0, ?_, ?_⟩
  · rw [hmass, OriginalTOPlusCore.actual_bell_mass]; norm_num [TemporalTest.branchSensitivity]
  · rw [hscore, OriginalTOPlusCore.actual_bell_score]
    change 2 + (1/100 : ℝ) < |-2 * Real.sqrt 2|
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn := Real.sqrt_nonneg (2 : ℝ)
    rw [abs_of_nonpos (by nlinarith : -2 * Real.sqrt 2 ≤ 0)]
    norm_num; nlinarith

theorem actual_compatible : model ∈ B row := by
  refine ⟨⟨trivial, ?_, OriginalTOPlusCore.actual_admitted.2.2.1, ?_⟩, ?_, ?_⟩
  · apply (OriginalTOPlusCore.allowed_iff model.point).mpr
    exact PositivePackage.Core.actual_admitted.2.1
  · intro q hq
    have hl := OriginalTOPlusCore.actual_admitted.2.2.2 q hq
    cases q <;> exact hl
  · exact ⟨⟨rfl, fun _ => basis00_separable⟩, PositivePackage.Physics.actual_newton,
      OriginalTOPlusCore.actual_generator_law,
      fun _ => ⟨OriginalTOPlusCore.actual_zych_law, OriginalTOPlusCore.actual_shared_temporal,
        basis00_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩
  · refine ⟨?_, ?_, temporal_pos, ?_⟩
    · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
      rw [PositivePackage.Physics.actual_force_signal]; norm_num
    · change negativity (Classification.partialTranspose
          (FrozenCarrier.nativeOutput OriginalTOPlusCore.core model.point).marginalRight.matrix) +
        (1/1000 : ℝ) ≤ 1/100
      have hnat := congrArg partialTraceRight (OriginalTOPlusCore.native_matrix model.point)
      change (FrozenCarrier.nativeOutput OriginalTOPlusCore.core model.point).marginalRight.matrix =
        (FrozenCarrier.nativeOutput PositiveBusBridge.core
          (OriginalTOPlusCore.toOldPreparation model.point)).marginalRight.matrix at hnat
      rw [hnat, PositiveBusBridge.native_matter]
      change negativity (Classification.partialTranspose
          (PositiveBusBridge.cz * basis00.matrix * PositiveBusBridge.czᴴ)) + (1/1000 : ℝ) ≤ 1/100
      rw [cz_fixes_basis00, basis00_negativity_zero]; norm_num
    · change predictedPSD OriginalNullWitness.spectral 100 +
        (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
      rw [OriginalNullWitness.spectral_signal_zero]; norm_num

end NegPosJoin

/-! ### Section 3: `(gie=.neg, order=.pos)` `SHADOW_Q` witness -/

namespace NegPosShadowQ

def equalMediator : Density SharedShadowQNative.M :=
  (WitnessModel.control.tensor (Density.basis (0 : Process.Qubit))).reindex
    SharedShadowQNative.layout.symm

def model : Model :=
  {SharedShadowQNative.model with
    point := {SharedShadowQNative.rawPoint with mediator := equalMediator}}

def row : Row := ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩

theorem actual_shadowQ : ShadowQPredicate model := SharedShadowQCertificate.actual_shadowQ

private theorem equalMediator_entry (i j : SharedShadowQNative.M) :
    equalMediator.matrix i j =
      if (i.val = 0 ∨ i.val = 2) ∧ (j.val = 0 ∨ j.val = 2) then (1/2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [equalMediator, Density.reindex, Density.tensor, WitnessModel.control_entry,
      Density.basis_matrix, Matrix.single_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      SharedShadowQNative.layout, finProdFinEquiv, Fin.divNat, Fin.modNat]

private theorem order_control_eq :
    (FrozenCarrier.orderControl SharedShadowQNative.core model.point).matrix =
      WitnessModel.control.matrix := by
  ext c d
  rw [SharedShadowQNative.actual_order_control]
  change (∑ k : Fin 2, equalMediator.matrix (SharedShadowQNative.layout.symm (c, k))
      (SharedShadowQNative.layout.symm (d, k))) = WitnessModel.control.matrix c d
  fin_cases c <;> fin_cases d <;>
    norm_num [equalMediator_entry, WitnessModel.control_entry, SharedShadowQNative.layout,
      finProdFinEquiv, Fin.sum_univ_two]

private theorem equal_pinched :
    pinching SharedShadowQNative.order equalMediator.matrix =
      Matrix.diagonal (fun i : SharedShadowQNative.M => if i.val = 0 ∨ i.val = 2 then (1/2 : ℂ) else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Sbtq.recordPinch, SharedShadowQNative.order, SharedShadowQNative.layout,
      finProdFinEquiv, Fin.divNat, Fin.modNat, equalMediator_entry, Matrix.diagonal_apply]

private theorem encoded_entry (a b : Process.Qubit) (i : SharedShadowQNative.M) :
    SharedShadowQNative.encodedBasis (a, b) i =
      if b + a = SharedShadowQNative.bus i then
        SharedShadowQNative.H a (SharedShadowQNative.order i)
      else 0 := by
  change (SharedShadowQNative.matterPermutation.permMatrix ℂ *
      (SharedShadowQNative.H ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)))
    (a, b) (SharedShadowQNative.layout i) = _
  rw [PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]
  simp [SharedShadowQNative.matterPermutation, SharedShadowQNative.matterFlip,
    Matrix.kroneckerMap_apply, Matrix.one_apply, SharedShadowQNative.order,
    SharedShadowQNative.bus, mul_ite]

private def diagBell : CMatrix Classification.Path Classification.Path :=
  Matrix.diagonal (fun x : Classification.Path => if x.1 = x.2 then (1/2 : ℂ) else 0)

set_option maxHeartbeats 900000 in
private theorem native_marginal_eq :
    (FrozenCarrier.nativeOutput SharedShadowQNative.core model.point).marginalRight.matrix =
      diagBell := by
  change partialTraceRight (FrozenCarrier.nativeOutput SharedShadowQNative.core model.point).matrix = _
  rw [SharedShadowQNative.actual_native_marginal model.point rfl]
  change SharedShadowQNative.encodedBasis *
      pinching SharedShadowQNative.order equalMediator.matrix *
      SharedShadowQNative.encodedBasisᴴ = _
  rw [equal_pinched]
  have o0 : SharedShadowQNative.order (0 : SharedShadowQNative.M) = 0 := by decide
  have o2 : SharedShadowQNative.order (2 : SharedShadowQNative.M) = 1 := by decide
  have b0 : SharedShadowQNative.bus (0 : SharedShadowQNative.M) = 0 := by decide
  have b2 : SharedShadowQNative.bus (2 : SharedShadowQNative.M) = 0 := by decide
  have one_one : (1 : Process.Qubit) + 1 = 0 := by decide
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  simp only [encoded_entry, o0, o2, b0, b2]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [one_one, diagBell, Matrix.diagonal_apply, P2574.hadamard,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [P2574.hadamardCoefficient_sq]

private theorem diagBell_separable : Classification.SeparableMatrix diagBell := by
  refine ⟨2, fun _ => 1/2, fun i => Density.basis i, fun i => Density.basis i,
    fun _ => by norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [diagBell, Matrix.diagonal_apply, Fin.sum_univ_two, Density.basis_matrix,
      Matrix.single_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul]

private theorem temporal_density_eq :
    (temporalDensity model model.point).matrix = OriginalTOPlusCore.ghz := by
  change SharedShadowQNative.temporalMatrix *
      ((FrozenCarrier.orderControl SharedShadowQNative.core model.point).matrix ⊗ₖ
        (Density.basis ((0, 0) : Classification.Path)).matrix) *
      SharedShadowQNative.temporalMatrixᴴ = OriginalTOPlusCore.ghz
  rw [order_control_eq]
  let vIn : Process.Qubit × Classification.Path → ℂ := fun q => if q.2 = (0, 0) then 1 else 0
  let vOut : Process.Qubit × Classification.Path → ℂ := fun q => if q.2 = (q.1, q.1) then 1 else 0
  have hin : WitnessModel.control.matrix ⊗ₖ (Density.basis ((0, 0) : Classification.Path)).matrix =
      (1/2 : ℂ) • Matrix.vecMulVec vIn (star vIn) := by
    ext ⟨c, x⟩ ⟨d, y⟩
    simp only [Matrix.kroneckerMap_apply, WitnessModel.control_entry, Density.basis_matrix,
      Matrix.single_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, vIn]
    by_cases hx : x = (0, 0) <;> by_cases hy : y = (0, 0) <;> simp [hx, hy, eq_comm]
  have hmul : SharedShadowQNative.temporalMatrix *ᵥ vIn = vOut := by
    funext ⟨c, ⟨a, b⟩⟩
    change (∑ q : Process.Qubit × Classification.Path,
      SharedShadowQNative.temporalMatrix (c, (a, b)) q * vIn q) = vOut (c, (a, b))
    rw [Fintype.sum_prod_type]
    simp only [SharedShadowQNative.temporalMatrix, ControlledSchur.controlled, vIn,
      Matrix.kroneckerMap_apply, mul_ite, mul_one, mul_zero]
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      norm_num [vOut, SharedShadowQNative.timeBranch, SharedShadowQNative.Z,
        SharedShadowQNative.X, Classification.pauliZ, Classification.pauliX,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hin, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose, star_star, hmul]
  ext ⟨c, x⟩ ⟨d, y⟩
  by_cases hx : x = (c, c) <;> by_cases hy : y = (d, d) <;>
    simp [OriginalTOPlusCore.ghz, vOut, hx, hy, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]

private theorem temporal_pos : temporalCompatible .pos model := by
  have hsel (z : Process.Qubit) :
      temporalSelected model model.point z = OriginalTOPlusCore.selected z := by
    unfold temporalSelected
    rw [temporal_density_eq, ← OriginalTOPlusCore.temporal_density]
    exact OriginalTOPlusCore.temporal_selected z
  have hmass : bellMass model model.point 0 = 1/2 := by
    change TemporalTest.mass (temporalSelected model model.point 0) = 1/2
    rw [hsel, ← OriginalTOPlusCore.temporal_selected]
    exact OriginalTOPlusCore.actual_bell_mass 0
  have hscore : bellScore model model.point 0 = -2 * Real.sqrt 2 := by
    change TemporalTest.conditionalCHSH (temporalSelected model model.point 0) = -2 * Real.sqrt 2
    rw [hsel, ← OriginalTOPlusCore.temporal_selected]
    simpa using OriginalTOPlusCore.actual_bell_score 0
  refine ⟨0, by rw [hmass]; norm_num [TemporalTest.branchSensitivity], ?_⟩
  rw [hscore]
  change 2 + (1/100 : ℝ) < |-2 * Real.sqrt 2|
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnn := Real.sqrt_nonneg (2 : ℝ)
  rw [abs_of_nonpos (by nlinarith : -2 * Real.sqrt 2 ≤ 0)]
  norm_num; nlinarith

theorem actual_compatible : model ∈ B row := by
  refine ⟨⟨trivial, ?_, (SharedShadowQCertificate.actual_admitted row).2.2.1, ?_⟩, ?_, ?_⟩
  · refine ⟨rfl, rfl, trivial, trivial, ?_⟩
    intro _ c
    change 0 < ((FrozenCarrier.orderControl SharedShadowQNative.core model.point).matrix c c).re
    rw [order_control_eq, WitnessModel.control_entry]
    norm_num
  · intro q hq
    have hl := SharedShadowQCertificate.actual_menu_legal q hq
    cases q <;> exact hl
  · exact ⟨⟨rfl, fun _ => basis00_separable⟩, PositivePackage.Physics.actual_newton,
      SharedShadowQGenerators.actual_generator_law,
      fun _ => ⟨SharedShadowQNative.actual_zych_law, SharedShadowQNative.actual_shared_word,
        basis00_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩
  · refine ⟨?_, ?_, temporal_pos, ?_⟩
    · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
      rw [PositivePackage.Physics.actual_force_signal]; norm_num
    · change negativity (Classification.partialTranspose
          (FrozenCarrier.nativeOutput SharedShadowQNative.core model.point).marginalRight.matrix) +
        (1/1000 : ℝ) ≤ 1/100
      rw [native_marginal_eq]
      have hneg := negativity_zero_of_separable
        ⟨diagBell, by
          have hp := Classification.separable_partialTranspose_positive _ diagBell_separable
          have hpt : Classification.partialTranspose diagBell = diagBell := by
            ext ⟨a, b⟩ ⟨c, d⟩
            by_cases h1 : a = c <;> by_cases h2 : b = d <;>
              simp [Classification.partialTranspose, diagBell, h1, h2, eq_comm]
          rw [← hpt]; exact hp,
          by norm_num [diagBell, Matrix.trace, Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two]⟩
        diagBell_separable
      rw [hneg]; norm_num
    · change predictedPSD OriginalNullWitness.spectral 100 +
        (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
      rw [OriginalNullWitness.spectral_signal_zero]; norm_num

end NegPosShadowQ

/-! ### Section 4: 4-letter block-diagonal `SHADOW_G` witness -/

namespace BlockDiagShadowG

abbrev Pair := Process.Qubit × Process.Qubit
abbrev Native := Classification.Path × Process.Qubit

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 4) Process.Qubit where
  lab c := if c = 0 ∨ c = 2 then .a else .b
  operation c :=
    if c = 0 ∨ c = 1 then PositiveBusBridge.alphabet.operation 0
    else OriginalTOPlusCore.kmatter
  unitary c := by
    fin_cases c
    · exact PositiveBusBridge.alphabet.unitary 0
    · exact PositiveBusBridge.alphabet.unitary 0
    · exact OriginalTOPlusCore.kmatter_unitary
    · exact OriginalTOPlusCore.kmatter_unitary

def temporalWord : List (Fin 4) := [2, 2, 2, 2, 2, 0, 2, 0, 2, 3, 1, 3, 1, 3]

private theorem letter_blocks (c : Fin 4) :
    ∃ U : Process.Qubit → CMatrix Classification.Path Classification.Path,
      (∀ b, IsEncoding (U b)) ∧
      ProcessEmbedding.globalOperation alphabet c = OriginalTOPlusCore.p6189_blocks U := by
  have hz : ∀ b, IsEncoding (OriginalTOPlusCore.p6189_zBranch b) := by
    intro b; fin_cases b
    · simp [OriginalTOPlusCore.p6189_zBranch, IsEncoding]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [OriginalTOPlusCore.p6189_zBranch, Classification.pauliZ, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases c
  · refine ⟨fun b => OriginalTOPlusCore.p6189_zBranch b ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit),
      fun b => OriginalTOPlusCore.tensor_unitary _ _ (hz b) (by simp [IsEncoding]), ?_⟩
    change OriginalTOPlusCore.embedA (PositiveBusBridge.alphabet.operation 0) = _
    rw [OriginalTOPlusCore.p6189_z_blocks, OriginalTOPlusCore.p6189_embedA_blocks]
  · refine ⟨fun b => (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ OriginalTOPlusCore.p6189_zBranch b,
      fun b => OriginalTOPlusCore.tensor_unitary _ _ (by simp [IsEncoding]) (hz b), ?_⟩
    change OriginalTOPlusCore.embedB (PositiveBusBridge.alphabet.operation 0) = _
    rw [OriginalTOPlusCore.p6189_z_blocks, OriginalTOPlusCore.p6189_embedB_blocks]
  · refine ⟨fun _ => OriginalTOPlusCore.k ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit),
      fun _ => OriginalTOPlusCore.tensor_unitary _ _ OriginalTOPlusCore.k_unitary (by simp [IsEncoding]), ?_⟩
    change OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter = _
    rw [OriginalTOPlusCore.p6189_kmatter_blocks, OriginalTOPlusCore.p6189_embedA_blocks]
  · refine ⟨fun _ => (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ OriginalTOPlusCore.k,
      fun _ => OriginalTOPlusCore.tensor_unitary _ _ (by simp [IsEncoding]) OriginalTOPlusCore.k_unitary, ?_⟩
    change OriginalTOPlusCore.embedB OriginalTOPlusCore.kmatter = _
    rw [OriginalTOPlusCore.p6189_kmatter_blocks, OriginalTOPlusCore.p6189_embedB_blocks]

theorem circuit_blocks (u : List (Fin 4)) :
    ∃ U : Process.Qubit → CMatrix Classification.Path Classification.Path,
      (∀ b, IsEncoding (U b)) ∧
      ProcessEmbedding.circuit alphabet u = OriginalTOPlusCore.p6189_blocks U := by
  induction u with
  | nil =>
    refine ⟨fun _ => 1, fun _ => by simp [IsEncoding], ?_⟩
    ext ⟨x, c⟩ ⟨y, d⟩
    by_cases h : c = d <;>
      simp [ProcessEmbedding.circuit, OriginalTOPlusCore.p6189_blocks, ControlledSchur.controlled,
        Matrix.one_apply, Matrix.submatrix_apply, Prod.mk.injEq, h]
  | cons c u ih =>
    obtain ⟨U, hU, hcu⟩ := ih
    obtain ⟨V, hV, hcv⟩ := letter_blocks c
    refine ⟨fun b => U b * V b, fun b => encoding_mul _ _ (hU b) (hV b), ?_⟩
    change ProcessEmbedding.circuit alphabet u * ProcessEmbedding.globalOperation alphabet c = _
    rw [hcu, hcv, OriginalTOPlusCore.p6189_blocks_mul]

private theorem blocks_conj_tensor
    (U : Process.Qubit → CMatrix Classification.Path Classification.Path)
    (R : CMatrix Classification.Path Classification.Path) (ρ : CMatrix Process.Qubit Process.Qubit) :
    OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ ρ) * (OriginalTOPlusCore.p6189_blocks U)ᴴ =
      fun x y => ρ x.2 y.2 * (U x.2 * R * (U y.2)ᴴ) x.1 y.1 := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [OriginalTOPlusCore.p6189_blocks, ControlledSchur.controlled,
    Matrix.mul_apply, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Classification.Path) (α₂ := Process.Qubit)]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, apply_ite star, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    (∑ i : Classification.Path, (∑ j : Classification.Path, U c a j * (R j i * ρ c d)) * star (U d b i))
      = ∑ i : Classification.Path, ∑ j : Classification.Path, ρ c d * (U c a j * R j i * star (U d b i)) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
    _ = ρ c d * (U c * R * (U d)ᴴ) a b := by
          simp_rw [← Finset.mul_sum]
          congr 1
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]

private theorem blocks_partialTraceRight
    (U : Process.Qubit → CMatrix Classification.Path Classification.Path)
    (R : CMatrix Classification.Path Classification.Path) (ρ : CMatrix Process.Qubit Process.Qubit) :
    partialTraceRight
      (OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ ρ) * (OriginalTOPlusCore.p6189_blocks U)ᴴ) =
      ∑ c : Process.Qubit, ρ c c • (U c * R * (U c)ᴴ) := by
  rw [blocks_conj_tensor]
  ext a b
  simp [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem blocks_mediator_diag
    (U : Process.Qubit → CMatrix Classification.Path Classification.Path) (hU : ∀ b, IsEncoding (U b))
    (R : Density Classification.Path) (ρ : Density Process.Qubit) (c : Process.Qubit) :
    (partialTraceRight ((OriginalTOPlusCore.p6189_blocks U * (R.matrix ⊗ₖ ρ.matrix) *
      (OriginalTOPlusCore.p6189_blocks U)ᴴ).submatrix
      (Equiv.prodComm Classification.Path Process.Qubit).symm
      (Equiv.prodComm Classification.Path Process.Qubit).symm) c c).re = (ρ.matrix c c).re := by
  rw [blocks_conj_tensor]
  change (∑ x : Classification.Path, ρ.matrix c c * (U c * R.matrix * (U c)ᴴ) x x).re = _
  rw [← Finset.mul_sum]
  have htr : Matrix.trace (U c * R.matrix * (U c)ᴴ) = 1 := (R.encode (U c) (hU c)).trace_one
  change (ρ.matrix c c * Matrix.trace (U c * R.matrix * (U c)ᴴ)).re = _
  rw [htr, mul_one]

private theorem temporal_operator :
    ProcessEmbedding.circuit alphabet temporalWord =
      OriginalTOPlusCore.temporalOperation.submatrix
        (Equiv.prodComm Classification.Path Process.Qubit)
        (Equiv.prodComm Classification.Path Process.Qubit) := by
  have ha1 : ProcessEmbedding.circuit alphabet [2, 0, 2, 0, 2] =
      OriginalTOPlusCore.embedA (Complex.I • OriginalTOPlusCore.temporalGate) := by
    change (((((1 : CMatrix Native Native) * OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedA (PositiveBusBridge.alphabet.operation 0)) *
      OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedA (PositiveBusBridge.alphabet.operation 0)) *
      OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter = _
    simp only [Matrix.one_mul, ← OriginalTOPlusCore.embedA_mul]
    rw [← OriginalTOPlusCore.local_a_synthesis]; rfl
  have hb1 : ProcessEmbedding.circuit alphabet [3, 1, 3, 1, 3] =
      OriginalTOPlusCore.embedB (Complex.I • OriginalTOPlusCore.temporalGate) := by
    change (((((1 : CMatrix Native Native) * OriginalTOPlusCore.embedB OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedB (PositiveBusBridge.alphabet.operation 0)) *
      OriginalTOPlusCore.embedB OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedB (PositiveBusBridge.alphabet.operation 0)) *
      OriginalTOPlusCore.embedB OriginalTOPlusCore.kmatter = _
    simp only [Matrix.one_mul, ← OriginalTOPlusCore.embedB_mul]
    rw [← OriginalTOPlusCore.local_a_synthesis]; rfl
  have hneg : ProcessEmbedding.circuit alphabet [2, 2, 2, 2] = (-1 : ℂ) • (1 : CMatrix Native Native) := by
    change ((((1 : CMatrix Native Native) * OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter) *
      OriginalTOPlusCore.embedA OriginalTOPlusCore.kmatter = _
    simp only [Matrix.one_mul,
      OriginalTOPlusCore.p6189_kmatter_blocks, OriginalTOPlusCore.p6189_embedA_blocks,
      OriginalTOPlusCore.p6189_blocks_mul]
    have h4 : (OriginalTOPlusCore.k ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) *
        (OriginalTOPlusCore.k ⊗ₖ 1) * (OriginalTOPlusCore.k ⊗ₖ 1) * (OriginalTOPlusCore.k ⊗ₖ 1) =
        (-1 : ℂ) • (1 : CMatrix Classification.Path Classification.Path) := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc OriginalTOPlusCore.k OriginalTOPlusCore.k,
        OriginalTOPlusCore.p6189_k_sq, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, Complex.I_mul_I, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    ext ⟨x, c⟩ ⟨y, d⟩
    by_cases hcd : c = d
    · subst d
      by_cases hxy : x = y <;>
        simp [OriginalTOPlusCore.p6189_blocks, ControlledSchur.controlled, h4, hxy]
    · simp [OriginalTOPlusCore.p6189_blocks, ControlledSchur.controlled, hcd]
  have happ (s t : List (Fin 4)) : ProcessEmbedding.circuit alphabet (s ++ t) =
      ProcessEmbedding.circuit alphabet t * ProcessEmbedding.circuit alphabet s := by
    induction s with
    | nil => change ProcessEmbedding.circuit alphabet t = ProcessEmbedding.circuit alphabet t * 1; simp
    | cons c s ih =>
      change ProcessEmbedding.circuit alphabet (s ++ t) * ProcessEmbedding.globalOperation alphabet c = _
      rw [ih, Matrix.mul_assoc]; rfl
  have hsplit : temporalWord = ([2, 2, 2, 2] ++ [2, 0, 2, 0, 2]) ++ [3, 1, 3, 1, 3] := rfl
  rw [hsplit, happ, happ, hb1, ha1, hneg,
    OriginalTOPlusCore.p6189_embedB_smul, OriginalTOPlusCore.p6189_embedA_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have hphase : (-1 : ℂ) * Complex.I * Complex.I = 1 := by norm_num [Complex.I_mul_I]
  rw [hphase, one_smul]
  change OriginalTOPlusCore.embedB (OriginalTOPlusCore.p6189_blocks OriginalTOPlusCore.localBranch) *
      OriginalTOPlusCore.embedA (OriginalTOPlusCore.p6189_blocks OriginalTOPlusCore.localBranch) =
    OriginalTOPlusCore.p6189_blocks (fun c => OriginalTOPlusCore.localBranch c ⊗ₖ OriginalTOPlusCore.localBranch c)
  exact OriginalTOPlusCore.p6189_local_tensor OriginalTOPlusCore.localBranch OriginalTOPlusCore.localBranch

abbrev core (d : Option FrozenCarrier.DirectPrimitive) : FrozenCarrier.Theory :=
  ⟨2, by norm_num, 4, alphabet, [], d, .shared 1 PositiveBusBridge.layout, .quantum⟩

def fixedMatter (d : Option FrozenCarrier.DirectPrimitive) : Density Classification.Path :=
  match d with
  | none => Classification.productInput
  | some dp => Classification.productInput.encode dp.operation dp.unitary

def point (d : Option FrozenCarrier.DirectPrimitive) : FrozenCarrier.Preparation (core d) :=
  ⟨Classification.productInput, WitnessModel.control, Parents.basisTarget 0,
    Parents.basisTarget_normalized 0⟩

def menuQuery (d : Option FrozenCarrier.DirectPrimitive) : Query (core d) :=
  .native ((1 : CMatrix Classification.Path Classification.Path) ⊗ₖ
    Matrix.single (0 : Process.Qubit) 0 (1 : ℂ))

abbrev model (d : Option FrozenCarrier.DirectPrimitive) : Model where
  core := core d
  point := point d
  domain := ⟨some Classification.productInput,
    some ⟨Parents.basisTarget 0, Parents.basisTarget_normalized 0⟩, none, true⟩
  referenceMediator := PositiveBusBridge.halfMediator
  temporal := OriginalTOPlusCore.temporal
  temporalWord := temporalWord
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator c := if c = 0 ∨ c = 1 then PositivePackage.Physics.zGenerator else 0
  gravityCode c := if c = 0 ∨ c = 1 then true else false
  duration c := if c = 0 ∨ c = 1 then Real.pi else 0
  contextCount := 0
  contexts := Fin.elim0
  menu := [menuQuery d]
  capacity := 16

theorem control_matrix (d : Option FrozenCarrier.DirectPrimitive)
    (p : FrozenCarrier.Preparation (core d)) :
    (FrozenCarrier.orderControl (core d) p).matrix = p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1, p.mediator.matrix i j) = p.mediator.matrix i j
  simp

theorem native_matrix (d : Option FrozenCarrier.DirectPrimitive)
    (p : Preparation (model d)) :
    (FrozenCarrier.nativeOutput (core d) p.val).matrix =
      (fixedMatter d).matrix ⊗ₖ p.val.mediator.matrix := by
  have hm : p.val.matter = Classification.productInput := p.property.1
  change (1 : CMatrix Native Native) * (FrozenCarrier.directInput (core d) p.val).matrix * 1ᴴ = _
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, FrozenCarrier.directInput, core, hm]
  cases d <;> simp only [FrozenCarrier.initial, fixedMatter, Density.tensor, hm]

theorem prep_target (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    p.val.target = Parents.basisTarget 0 :=
  congrArg Subtype.val p.property.2.1

theorem prep_diag_pos (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d))
    (c : Process.Qubit) : 0 < (p.val.mediator.matrix c c).re := by
  have h := p.property.2.2.2.2 rfl c
  change 0 < ((FrozenCarrier.orderControl (core d) {point d with mediator := p.val.mediator}).matrix c c).re at h
  rw [control_matrix] at h
  exact h

theorem quantum_const (d : Option FrozenCarrier.DirectPrimitive) (j : State (model d)) :
    quantum (model d) j =
      ((fixedMatter d).matrix, fun c => branch (Parents.basisTarget 0) c,
        deltaD OriginalNullWitness.spectral) := by
  obtain ⟨p, hp⟩ := j.property
  rw [← show actualState (model d) p = j from Subtype.ext hp]
  apply Prod.ext
  · change partialTraceRight (FrozenCarrier.nativeOutput (core d) p.val).matrix = _
    rw [native_matrix]
    ext a b
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    rw [show (∑ c : Process.Qubit, p.val.mediator.matrix c c) = 1 from p.val.mediator.trace_one, mul_one]
  · apply Prod.ext
    · funext c
      change conditionalComb (switch p.val.target (FrozenCarrier.orderControl (core d) p.val).matrix) c = _
      rw [control_matrix]
      have hnz : p.val.mediator.matrix c c ≠ 0 := fun hz => by
        have hp := prep_diag_pos d p c; rw [hz] at hp; exact lt_irrefl 0 hp
      rw [conditionalComb_switch_nonzero _ p.val.target_normalized _ c hnz, prep_target d p]
    · rfl

theorem geometry_val (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    geometry (model d) (actualState (model d) p) =
      (.inl (fun c => (p.val.mediator.matrix c c).re),
        fun c => p.val.mediator.matrix c c,
        PositivePackage.Physics.force.potential, deltaN OriginalNullWitness.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun c => (partialTraceRight ((FrozenCarrier.nativeOutput (core d) p.val).matrix.submatrix
      (Equiv.prodComm Classification.Path Process.Qubit).symm
      (Equiv.prodComm Classification.Path Process.Qubit).symm) c c).re) = _
    rw [native_matrix]
    congr 1; funext c
    simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    rw [show (∑ x : Classification.Path, (fixedMatter d).matrix x x) = 1 from (fixedMatter d).trace_one,
      one_mul]
  · apply Prod.ext
    · funext c
      change sectorWeight (switch p.val.target (FrozenCarrier.orderControl (core d) p.val).matrix) c = _
      rw [sectorWeight_switch _ p.val.target_normalized, control_matrix]
    · rfl

private theorem diag_re_eq (ρ : Density Process.Qubit) (c : Process.Qubit) :
    ρ.matrix c c = ((ρ.matrix c c).re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := c))).2.symm

private theorem diag_bounds (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    0 ≤ (p.val.mediator.matrix 0 0).re ∧ (p.val.mediator.matrix 0 0).re ≤ 1 := by
  have h0 := (prep_diag_pos d p 0).le
  have h1 := (prep_diag_pos d p 1).le
  have htr : (p.val.mediator.matrix 0 0).re + (p.val.mediator.matrix 1 1).re = 1 := by
    have ht := congrArg Complex.re p.val.mediator.trace_one
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  exact ⟨h0, by linarith⟩

private def diagMediator (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    Density Process.Qubit :=
  Parents.diagonalMix (p.val.mediator.matrix 0 0).re (diag_bounds d p).1 (diag_bounds d p).2

private theorem diagMediator_eq (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    (diagMediator d p).matrix = diagonalControl p.val.mediator.matrix := by
  have htr : (p.val.mediator.matrix 0 0).re + (p.val.mediator.matrix 1 1).re = 1 := by
    have ht := congrArg Complex.re p.val.mediator.trace_one
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  ext i j
  fin_cases i <;> fin_cases j
  · rw [diagMediator, Parents.diagonalMix_diag]
    simpa [diagonalControl] using (diag_re_eq p.val.mediator 0).symm
  · change ((p.val.mediator.matrix 0 0).re : ℂ) * (0 : ℂ) +
        ((1 - (p.val.mediator.matrix 0 0).re : ℝ) : ℂ) * (0 : ℂ) = 0
    ring
  · change ((p.val.mediator.matrix 0 0).re : ℂ) * (0 : ℂ) +
        ((1 - (p.val.mediator.matrix 0 0).re : ℝ) : ℂ) * (0 : ℂ) = 0
    ring
  · rw [diagMediator, Parents.diagonalMix_diag]
    have h1 : 1 - (p.val.mediator.matrix 0 0).re = (p.val.mediator.matrix 1 1).re := by linarith
    simp only [diagonalControl, Matrix.diagonal_apply_eq]
    change (if (1 : Process.Qubit) = 0 then ((p.val.mediator.matrix 0 0).re : ℂ)
      else 1 - ((p.val.mediator.matrix 0 0).re : ℂ)) = p.val.mediator.matrix 1 1
    rw [if_neg (by decide : (1 : Process.Qubit) ≠ 0), ← Complex.ofReal_one, ← Complex.ofReal_sub, h1]
    exact (diag_re_eq p.val.mediator 1).symm

private def diagPrep (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    Preparation (model d) := by
  refine ⟨⟨Classification.productInput, diagMediator d p, Parents.basisTarget 0,
    Parents.basisTarget_normalized 0⟩, rfl, rfl, trivial, trivial, ?_⟩
  intro _ c
  change 0 < ((FrozenCarrier.orderControl (core d) _).matrix c c).re
  rw [control_matrix, diagMediator_eq]
  simpa [diagonalControl] using prep_diag_pos d p c

private theorem dephase_eq_diag (d : Option FrozenCarrier.DirectPrimitive) (p : Preparation (model d)) :
    dephaseObject (model d) (actualState (model d) p).val =
      (actualState (model d) (diagPrep d p)).val := by
  apply Prod.ext
  · ext ⟨a, c⟩ ⟨b, e⟩
    change (if c = e then (FrozenCarrier.nativeOutput (core d) p.val).matrix (a, c) (b, e) else 0) =
      (FrozenCarrier.nativeOutput (core d) (diagPrep d p).val).matrix (a, c) (b, e)
    rw [native_matrix d p, native_matrix d (diagPrep d p)]
    simp only [diagPrep, diagMediator_eq, Matrix.kroneckerMap_apply, diagonalControl, Matrix.diagonal_apply]
    split_ifs with hce <;> simp [hce]
  · change dephase (switch p.val.target (FrozenCarrier.orderControl (core d) p.val).matrix) =
      switch (Parents.basisTarget 0) (FrozenCarrier.orderControl (core d) (diagPrep d p).val).matrix
    rw [prep_target d p, control_matrix, control_matrix, dephase_switch]
    simp only [diagPrep, diagMediator_eq]

private def refPrep (d : Option FrozenCarrier.DirectPrimitive) : Preparation (model d) := by
  refine ⟨⟨Classification.productInput, PositiveBusBridge.halfMediator, Parents.basisTarget 0,
    Parents.basisTarget_normalized 0⟩, rfl, rfl, trivial, trivial, ?_⟩
  intro _ c
  change 0 < ((FrozenCarrier.orderControl (core d) _).matrix c c).re
  rw [control_matrix]
  change 0 < (PositiveBusBridge.halfMediator.matrix c c).re
  rw [OriginalShadowGControl.half_diagonal]
  norm_num

private def diagStateOf (d : Option FrozenCarrier.DirectPrimitive) (j : State (model d)) :
    State (model d) :=
  actualState (model d) (diagPrep d (Classical.choose j.property))

private theorem diagStateOf_val (d : Option FrozenCarrier.DirectPrimitive) (j : State (model d)) :
    (diagStateOf d j).val = dephaseObject (model d) j.val := by
  have hspec := Classical.choose_spec j.property
  have hj : actualState (model d) (Classical.choose j.property) = j := Subtype.ext hspec
  dsimp only [diagStateOf]
  rw [← dephase_eq_diag d (Classical.choose j.property), hj]

private def liftB (d : Option FrozenCarrier.DirectPrimitive)
    (a : Set.range (geometry (model d))) : State (model d) :=
  diagStateOf d (Classical.choose a.property)

private theorem liftB_section (d : Option FrozenCarrier.DirectPrimitive)
    (a : Set.range (geometry (model d))) : geometry (model d) (liftB d a) = a.val := by
  have hspec := Classical.choose_spec a.property
  change geometryObject (model d) (diagStateOf d (Classical.choose a.property)).val = a.val
  rw [diagStateOf_val, geometryObject_dephaseObject]
  exact hspec

private theorem formedB_empty (d : Option FrozenCarrier.DirectPrimitive) (j : State (model d))
    (hj : j ∈ formedB (model d)) : False := by
  obtain ⟨p, hmat, _, _, _⟩ := hj
  have h1 : p.val.matter = Classification.productInput := p.property.1
  have h2 : Classification.productInput = Density.basis ((0, 0) : Classification.Path) :=
    h1.symm.trans hmat
  have he := congrArg (fun ρ : Density Classification.Path => ρ.matrix (0, 0) (0, 0)) h2
  norm_num [Classification.productInput_matrix, Density.basis_matrix, Matrix.single_apply] at he

private def pkg (d : Option FrozenCarrier.DirectPrimitive) : Package (model d) where
  laws := {
    qU := represented (model d)
    interpretA := id
    observeA := quantum (model d)
    interpretB := id
    observeB := geometry (model d)
    πA := quantumObject (model d)
    πB := geometryObject (model d)
    routeUA := dephaseObject (model d)
    routeUB := dephaseObject (model d)
    routeA := id
    routeB := id
    claimA := Sum.inl
    claimB := Sum.inr
    statusA := quantumAnswer
    statusB := geometryAnswer (model d)
    statusU := claimAnswer (model d)
    translateA := fun f => f ∘ quantum (model d)
    translateB := fun f => f ∘ geometry (model d)
    parentFormed :=
      (∀ j ∈ formedA (model d), actualState (model d) (refPrep d) = j) ∧
      (∀ j ∈ formedB (model d), liftB d ⟨geometry (model d) j, j, rfl⟩ = j)
    rolePreserved :=
      Function.Injective (Sum.inl : QuantumQuestion → Claim (model d)) ∧
      Function.Injective (Sum.inr : GeometryQuestion (model d) → Claim (model d)) ∧
      (∀ a b, (Sum.inl a : Claim (model d)) ≠ Sum.inr b)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject (model d) (dephaseObject (model d) j.val) = quantum (model d) j ∧
      geometryObject (model d) (dephaseObject (model d) j.val) = geometry (model d) j }
  liftA := fun _ => actualState (model d) (refPrep d)
  liftB := liftB d
  liftR := fun r => Classical.choose r.property
  formedA := formedA (model d)
  formedB := formedB (model d)
  formedR := Set.univ
  action _ := diagStateOf d
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Block-diagonal temporal model with fixed matter/target and free mediator"
  auditEntries := [7001]

private theorem formedA_unique (d : Option FrozenCarrier.DirectPrimitive) (j : State (model d))
    (hj : j ∈ formedA (model d)) : actualState (model d) (refPrep d) = j := by
  obtain ⟨p, hmed, hp⟩ := hj
  rw [← hp]
  apply Subtype.ext
  have hm : p.val.matter = Classification.productInput := p.property.1
  have ht : p.val.target = Parents.basisTarget 0 := prep_target d p
  change FrozenCarrier.jointReadout (core d) (refPrep d).val = FrozenCarrier.jointReadout (core d) p.val
  have heq : p.val = (refPrep d).val := by
    cases h : p.val with
    | mk mat med tar htn =>
      simp only [h] at hm ht hmed
      subst hm; subst ht; subst hmed
      rfl
  rw [heq]

theorem actual_baseLawful (d : Option FrozenCarrier.DirectPrimitive) :
    BaseLawful (model d) (pkg d) := by
  have hER (j : State (model d)) : (pkg d).ER j = j :=
    Subtype.ext (Classical.choose_spec
      (show represented (model d) j ∈ Set.range (represented (model d)) from ⟨j, rfl⟩))
  have hsec : (pkg d).Sections := by
    refine ⟨?_, liftB_section d, fun r => Classical.choose_spec r.property⟩
    rintro ⟨v, j, rfl⟩
    exact (quantum_const d _).trans (quantum_const d j).symm
  have hform : (pkg d).Formed :=
    ⟨formedA_unique d, fun j hj => (formedB_empty d j hj).elim, fun j _ => hER j⟩
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,diagStateOf_val d⟩,
    hsec, hform,
    ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨⟨formedA_unique d, fun j hj => (formedB_empty d j hj).elim⟩,
        ⟨quantumObject_dephaseObject _, geometryObject_dephaseObject _⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
        fun _ j => comparison_parent_return _ j⟩⟩,
    ⟨fun j => (diagStateOf_val d j).symm, fun j => (diagStateOf_val d j).symm⟩,
    by change ("Block-diagonal temporal model with fixed matter/target and free mediator" : String) ≠ "" ∧
        ([7001] : List ℕ) ≠ []; decide,
    fun j => by rw [hER]; exact ⟨rfl, rfl⟩⟩

theorem actual_dynamicsThroughG (d : Option FrozenCarrier.DirectPrimitive) :
    DynamicsThroughG (model d) := by
  intro u v
  have hv : v = [] := by
    cases v with
    | nil => rfl
    | cons x _ => exact Fin.elim0 x
  subst hv
  obtain ⟨U, hU, hcirc⟩ := circuit_blocks u
  refine ⟨fun g =>
    ((∑ c : Process.Qubit, g.val.2.1 c • (U c * (fixedMatter d).matrix * (U c)ᴴ),
      fun c => branch (Parents.basisTarget 0) c, deltaD OriginalNullWitness.spectral),
     g.val), ?_⟩
  intro j
  obtain ⟨p, hp⟩ := j.property
  rw [← show actualState (model d) p = j from Subtype.ext hp]
  apply Prod.ext
  · apply Prod.ext
    · change ∑ c : Process.Qubit, (geometry (model d) (actualState (model d) p)).2.1 c •
          (U c * (fixedMatter d).matrix * (U c)ᴴ) =
        partialTraceRight (ProcessEmbedding.circuit alphabet u *
          (FrozenCarrier.nativeOutput (core d) p.val).matrix *
          (ProcessEmbedding.circuit alphabet u)ᴴ)
      rw [geometry_val, hcirc, native_matrix, blocks_partialTraceRight]
    · apply Prod.ext
      · funext c
        change branch (Parents.basisTarget 0) c =
          conditionalComb (switch p.val.target (FrozenCarrier.orderControl (core d) p.val).matrix) c
        rw [control_matrix]
        have hnz : p.val.mediator.matrix c c ≠ 0 := fun hz => by
          have hp := prep_diag_pos d p c; rw [hz] at hp; exact lt_irrefl 0 hp
        rw [conditionalComb_switch_nonzero _ p.val.target_normalized _ c hnz, prep_target d p]
      · rfl
  · apply Prod.ext
    · dsimp only
      rw [geometry_val]
      change Sum.inl (fun c => (p.val.mediator.matrix c c).re) =
        Sum.inl (fun c => (partialTraceRight ((ProcessEmbedding.circuit alphabet u *
          (FrozenCarrier.nativeOutput (core d) p.val).matrix *
          (ProcessEmbedding.circuit alphabet u)ᴴ).submatrix
          (Equiv.prodComm Classification.Path Process.Qubit).symm
          (Equiv.prodComm Classification.Path Process.Qubit).symm) c c).re)
      congr 1; funext c
      rw [hcirc, native_matrix, blocks_mediator_diag U hU]
    · dsimp only
      rw [geometry_val]
      apply Prod.ext
      · funext c
        change p.val.mediator.matrix c c =
          sectorWeight (switch p.val.target (FrozenCarrier.orderControl (core d) p.val).matrix) c
        rw [sectorWeight_switch _ p.val.target_normalized, control_matrix]
      · rfl

theorem actual_shadowG (d : Option FrozenCarrier.DirectPrimitive) : ShadowGPredicate (model d) := by
  refine ⟨⟨fun _ => ((fixedMatter d).matrix, fun c => branch (Parents.basisTarget 0) c,
      deltaD OriginalNullWitness.spectral), fun j => quantum_const d j⟩,
    ⟨pkg d, actual_baseLawful d⟩, actual_dynamicsThroughG d,
    ⟨fun _ => ((fixedMatter d).matrix, fun c => branch (Parents.basisTarget 0) c,
      deltaD OriginalNullWitness.spectral), fun j => (quantum_const d j).symm⟩,
    ?_, fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  let idx0 : Fin (model d).menu.length := ⟨0, by simp [model]⟩
  refine ⟨fun t =>
    (.inl (fun c => if c = 0 then t idx0 else 1 - t idx0),
     fun c => if c = 0 then (t idx0 : ℂ) else (1 - t idx0 : ℂ),
     PositivePackage.Physics.force.potential, deltaN OriginalNullWitness.spectral), ?_⟩
  intro j
  obtain ⟨p, hp⟩ := j.property
  rw [← show actualState (model d) p = j from Subtype.ext hp, geometry_val]
  have hread : queryValue (model d) ((model d).menu.get idx0) (actualState (model d) p) =
      (p.val.mediator.matrix 0 0).re := by
    change (Matrix.trace (((1 : CMatrix Classification.Path Classification.Path) ⊗ₖ
      Matrix.single (0 : Process.Qubit) 0 (1 : ℂ)) *
      (FrozenCarrier.nativeOutput (core d) p.val).matrix)).re = _
    rw [native_matrix, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
      (fixedMatter d).trace_one, one_mul, Matrix.trace_single_mul]
    simp
  have htr : (p.val.mediator.matrix 0 0).re + (p.val.mediator.matrix 1 1).re = 1 := by
    have ht := congrArg Complex.re p.val.mediator.trace_one
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have h1 : 1 - (p.val.mediator.matrix 0 0).re = (p.val.mediator.matrix 1 1).re := by linarith
  dsimp only
  simp only [hread]
  refine Prod.ext (congrArg Sum.inl (funext fun c => by fin_cases c <;> simp [h1]))
    (Prod.ext (funext fun c => ?_) rfl)
  fin_cases c
  · simpa using (diag_re_eq p.val.mediator 0).symm
  · change (if (1 : Process.Qubit) = 0 then ((p.val.mediator.matrix 0 0).re : ℂ)
      else 1 - ((p.val.mediator.matrix 0 0).re : ℂ)) = p.val.mediator.matrix 1 1
    rw [if_neg (by decide : (1 : Process.Qubit) ≠ 0), ← Complex.ofReal_one, ← Complex.ofReal_sub, h1]
    exact (diag_re_eq p.val.mediator 1).symm

private theorem actual_shared_word (d : Option FrozenCarrier.DirectPrimitive) :
    SharedWordLaw (model d) := by
  refine ⟨1, PositiveBusBridge.layout, rfl, ?_⟩
  change ProcessEmbedding.circuit alphabet temporalWord = _
  rw [temporal_operator]
  ext ⟨x, c⟩ ⟨y, e⟩
  change OriginalTOPlusCore.temporalOperation (c, x) (e, y) =
    OriginalTOPlusCore.temporalOperation (c, x) (e, y) * (1 : ℂ)
  exact (mul_one _).symm

private theorem actual_generator_law (d : Option FrozenCarrier.DirectPrimitive) :
    GeneratorLaw (model d) := by
  intro c
  fin_cases c
  · exact PositivePackage.Physics.actual_generator_law (0 : Process.Qubit)
  · exact PositivePackage.Physics.actual_generator_law (0 : Process.Qubit)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (0 : CMatrix Pair Pair).IsHermitian; exact Matrix.isHermitian_zero
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · intro h; simp [model] at h
    · intro _; exact ⟨OriginalTOPlusCore.k, 1, OriginalTOPlusCore.k_unitary, by simp [IsEncoding], rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (0 : CMatrix Pair Pair).IsHermitian; exact Matrix.isHermitian_zero
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · intro h; simp [model] at h
    · intro _; exact ⟨OriginalTOPlusCore.k, 1, OriginalTOPlusCore.k_unitary, by simp [IsEncoding], rfl⟩

private theorem actual_admitted (r : Row) (d : Option FrozenCarrier.DirectPrimitive) :
    admitted r (model d) := by
  refine ⟨trivial, ⟨rfl, rfl, trivial, trivial, ?_⟩, fun _ _ _ _ _ => StarSubalgebra.mem_top, ?_⟩
  · intro _ c
    change 0 < ((FrozenCarrier.orderControl (core d) (point d)).matrix c c).re
    rw [control_matrix, point, WitnessModel.control_entry]
    norm_num
  · intro q hq
    simp only [model, List.mem_singleton] at hq
    subst hq
    have hp0 : (Matrix.single (0 : Process.Qubit) 0 (1 : ℂ)).PosSemidef := by
      have h := (Density.basis (0 : Process.Qubit)).positive
      simpa only [Density.basis_matrix] using h
    have hp := (Matrix.PosSemidef.one : (1 : CMatrix Classification.Path Classification.Path).PosSemidef).kronecker hp0
    refine ⟨hp, ?_⟩
    have hcomp : (1 : CMatrix Native Native) -
        ((1 : CMatrix Classification.Path Classification.Path) ⊗ₖ Matrix.single (0 : Process.Qubit) 0 1) =
        (1 : CMatrix Classification.Path Classification.Path) ⊗ₖ Matrix.single (1 : Process.Qubit) 1 1 := by
      ext ⟨a, c⟩ ⟨b, e⟩
      fin_cases c <;> fin_cases e <;>
        simp [Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
    rw [hcomp]
    have hp1 : (Matrix.single (1 : Process.Qubit) 1 (1 : ℂ)).PosSemidef := by
      have h := (Density.basis (1 : Process.Qubit)).positive
      simpa only [Density.basis_matrix] using h
    exact (Matrix.PosSemidef.one : (1 : CMatrix Classification.Path Classification.Path).PosSemidef).kronecker hp1

private theorem actual_temporal_pos (d : Option FrozenCarrier.DirectPrimitive) :
    temporalCompatible .pos (model d) := by
  have htd : (temporalDensity (model d) (point d)).matrix =
      (temporalDensity OriginalTOPlusCore.model OriginalTOPlusCore.model.point).matrix := by
    change OriginalTOPlusCore.temporalOperation *
        ((FrozenCarrier.orderControl (core d) (point d)).matrix ⊗ₖ Classification.productInput.matrix) *
        OriginalTOPlusCore.temporalOperationᴴ =
      OriginalTOPlusCore.temporalOperation *
        ((FrozenCarrier.orderControl OriginalTOPlusCore.core OriginalTOPlusCore.model.point).matrix ⊗ₖ
          Classification.productInput.matrix) *
        OriginalTOPlusCore.temporalOperationᴴ
    rw [control_matrix, OriginalTOPlusCore.control_matrix]; rfl
  obtain ⟨z, hm, hs⟩ := OriginalTOPlusCore.actual_temporal_positive
  have hsel : temporalSelected (model d) (point d) z =
      temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point z := by
    unfold temporalSelected; rw [htd]
  refine ⟨z, ?_, ?_⟩
  · change TemporalTest.branchSensitivity ≤ TemporalTest.mass (temporalSelected (model d) (point d) z)
    rw [hsel]; exact hm
  · change 2 + TemporalTest.scoreError < |TemporalTest.conditionalCHSH (temporalSelected (model d) (point d) z)|
    rw [hsel]; exact hs

theorem compatible_none : model none ∈ B ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩ := by
  refine ⟨actual_admitted ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩ none,
    ⟨⟨rfl, fun _ => Classification.productInput_separable⟩, PositivePackage.Physics.actual_newton,
      actual_generator_law none,
      fun _ => ⟨OriginalTOPlusCore.actual_zych_law, actual_shared_word none,
        Classification.productInput_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    ?_, ?_, actual_temporal_pos none, ?_⟩
  · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
    rw [PositivePackage.Physics.actual_force_signal]; norm_num
  · change negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput (core none) (point none)).marginalRight.matrix) + (1/1000 : ℝ) ≤ 1/100
    have hmarg : (FrozenCarrier.nativeOutput (core none) (point none)).marginalRight.matrix =
        Classification.productInput.matrix := by
      have hp : allowed (model none) (point none) :=
        (actual_admitted ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩ none).2.1
      have hq := congrArg Prod.fst (quantum_const none (actualState (model none) ⟨point none, hp⟩))
      exact hq
    rw [hmarg, negativity_zero_of_separable _ Classification.productInput_separable]
    norm_num
  · change predictedPSD OriginalNullWitness.spectral 100 +
      (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]; norm_num

def czDirect : FrozenCarrier.DirectPrimitive := ⟨PositiveBusBridge.cz, PositiveBusBridge.cz_isometry⟩

theorem compatible_cz : model (some czDirect) ∈ B ⟨.pos, .direct, .pos, .pos, .neg, .gpt⟩ := by
  refine ⟨actual_admitted ⟨.pos, .direct, .pos, .pos, .neg, .gpt⟩ (some czDirect),
    ⟨⟨⟨czDirect, rfl⟩, fun h => by cases h⟩, PositivePackage.Physics.actual_newton,
      actual_generator_law (some czDirect),
      fun _ => ⟨OriginalTOPlusCore.actual_zych_law, actual_shared_word (some czDirect),
        Classification.productInput_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    ?_, ?_, actual_temporal_pos (some czDirect), ?_⟩
  · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
    rw [PositivePackage.Physics.actual_force_signal]; norm_num
  · change (1/100 : ℝ) + 1/1000 < negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput (core (some czDirect)) (point (some czDirect))).marginalRight.matrix)
    have hmarg : (FrozenCarrier.nativeOutput (core (some czDirect)) (point (some czDirect))).marginalRight.matrix =
        PositiveBusBridge.cz * Classification.productInput.matrix * PositiveBusBridge.czᴴ := by
      have hp : allowed (model (some czDirect)) (point (some czDirect)) :=
        (actual_admitted ⟨.pos, .direct, .pos, .pos, .neg, .gpt⟩ (some czDirect)).2.1
      exact congrArg Prod.fst (quantum_const (some czDirect) (actualState (model (some czDirect)) ⟨_, hp⟩))
    have hold : entanglementSignal PositivePackage.Physics.model = 1/2 := PositivePackage.Physics.actual_negativity
    change negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput PositiveBusBridge.core PositivePackage.Physics.model.point).marginalRight.matrix) = 1/2 at hold
    rw [PositiveBusBridge.native_matter] at hold
    change negativity (Classification.partialTranspose
        (PositiveBusBridge.cz * Classification.productInput.matrix * PositiveBusBridge.czᴴ)) = 1/2 at hold
    rw [hmarg, hold]
    norm_num
  · change predictedPSD OriginalNullWitness.spectral 100 +
      (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]; norm_num

end BlockDiagShadowG

/-! ### Section 5: Bidirectional reduction of all 45 `(seqAGBG, GIE+, TO+)` rows -/

theorem headline_shadowG_iff (r : Row) (hmech : r.mechanism = .seqAGBG)
    (hgie : r.gie = .pos) (horder : r.order = .pos) :
    (Label.shadowG ∈ V r) ↔ (Label.shadowG ∈ V (OriginalDisjointControl.row .gpt)) := by
  constructor
  · rintro ⟨m, hm, hsg⟩
    have hm' := resetForce_compatible r m hm .pos .unknown .gpt
    have hrow : {r with med := .pos, hybrid := .unknown, comparator := .gpt} =
        OriginalDisjointControl.row .gpt := by
      cases r; simp only [OriginalDisjointControl.row] at *; simp_all
    rw [hrow] at hm'
    exact ⟨_, hm', resetForce_shadowG m 1 OriginalNullWitness.spectral hsg⟩
  · rintro ⟨m, hm, hsg⟩
    have hm' := resetForce_compatible (OriginalDisjointControl.row .gpt) m hm r.med r.hybrid r.comparator
    have hrow : {OriginalDisjointControl.row .gpt with med := r.med, hybrid := r.hybrid, comparator := r.comparator} = r := by
      cases r; simp only [OriginalDisjointControl.row] at *; simp_all
    rw [hrow] at hm'
    exact ⟨_, hm', resetForce_shadowG m _ _ hsg⟩

end SixBirdsQGGR.Verdict.RowWitnesses
end
