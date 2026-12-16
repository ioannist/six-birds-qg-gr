import SixBirdsQGGR.Continuum.ControlBalancing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Compact

/-! SOURCE ONLY. The original four control-entry masks act on the ENTIRE
existing StrongMatrices lp1 space, with its existing Elementwise stage norms.
No weights, comparison norm or parent carrier are changed. Actual fixed-B
balance curves and every finite q-derivative are returned in this norm.
The growing encoded Wire-times-spectator p,q lift and original C1 remain open. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology ContDiff

namespace SixBirdsQGGR.Continuum.GrowingControlAnalytic
open ActualCorrelatedStages

abbrev Strong := ActualCorrelatedStages.StrongMatrices
abbrev Operators := Strong →L[ℝ] Strong

/-- Retain a control matrix entry and EVERY original spectator entry. -/
def maskMatrix (r c : Process.Qubit) (n : ℕ)
    (A : CMatrix (Source n) (Source n)) : CMatrix (Source n) (Source n) :=
  fun i j => if i.1 = r ∧ j.1 = c then A i j else 0

theorem maskMatrix_norm_le (r c : Process.Qubit) (n : ℕ)
    (A : CMatrix (Source n) (Source n)) : ‖maskMatrix r c n A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  by_cases h : i.1 = r ∧ j.1 = c
  · simpa only [maskMatrix,if_pos h] using
      (Matrix.norm_entry_le_entrywise_sup_norm A (i := i) (j := j))
  · simp only [maskMatrix,if_neg h,norm_zero]
    exact norm_nonneg A

/-- lp membership follows from the original summable stage norms. -/
def masked (r c : Process.Qubit) (A : Strong) : Strong :=
  ⟨fun n => maskMatrix r c n (A n), by
    apply memℓp_gen
    have hs : Summable (fun n : ℕ => ‖A n‖) := by
      simpa only [ENNReal.toReal_one,Real.rpow_one] using
        (lp.memℓp A).summable (by norm_num : 0 < (1 : ENNReal).toReal)
    have ht : Summable (fun n : ℕ => ‖maskMatrix r c n (A n)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _)
        (fun n => maskMatrix_norm_le r c n (A n)) hs
    simpa only [ENNReal.toReal_one,Real.rpow_one] using ht⟩

theorem masked_apply (r c : Process.Qubit) (A : Strong) (n : ℕ) :
    masked r c A n = maskMatrix r c n (A n) := rfl

theorem masked_norm_le (r c : Process.Qubit) (A : Strong) :
    ‖masked r c A‖ ≤ ‖A‖ := by
  apply lp.norm_le_of_forall_sum_le
    (by norm_num : 0 < (1 : ENNReal).toReal) (norm_nonneg A)
  intro s
  have hsum : (∑ n ∈ s, ‖masked r c A n‖) ≤ ∑ n ∈ s, ‖A n‖ :=
    Finset.sum_le_sum (fun n _ => maskMatrix_norm_le r c n (A n))
  have hb : (∑ n ∈ s, ‖A n‖) ≤ ‖A‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using
      lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (1 : ENNReal).toReal) A s
  simpa only [ENNReal.toReal_one,Real.rpow_one] using hsum.trans hb

def maskLinear (r c : Process.Qubit) : Strong →ₗ[ℝ] Strong where
  toFun := masked r c
  map_add' A B := by
    apply lp.ext
    funext n
    ext i j
    change maskMatrix r c n (A n + B n) i j =
      maskMatrix r c n (A n) i j + maskMatrix r c n (B n) i j
    dsimp only [maskMatrix]
    split_ifs <;> simp only [Matrix.add_apply,zero_add]
  map_smul' a A := by
    apply lp.ext
    funext n
    ext i j
    change maskMatrix r c n (a • A n) i j = a • maskMatrix r c n (A n) i j
    simp only [maskMatrix,Matrix.smul_apply,smul_ite,smul_zero]

def mask (r c : Process.Qubit) : Operators :=
  (maskLinear r c).mkContinuous 1 (fun A => by simpa only [one_mul] using masked_norm_le r c A)

theorem mask_apply (r c : Process.Qubit) (A : Strong) (n : ℕ) (i j : Source n) :
    mask r c A n i j = if i.1 = r ∧ j.1 = c then A n i j else 0 := rfl

theorem mask_norm_le_one (r c : Process.Qubit) : ‖mask r c‖ ≤ 1 :=
  (maskLinear r c).mkContinuous_norm_le (by norm_num)
    (fun A => by simpa only [one_mul] using masked_norm_le r c A)

/-- A FINITE scalar combination of bounded operators on the INFINITE space. -/
def balanceOperator (q : ℝ) : Operators :=
  ∑ r : Process.Qubit, ∑ c : Process.Qubit,
    (ControlBalancing.amplitude q r * ControlBalancing.amplitude q c) • mask r c

theorem balanceOperator_entry (q : ℝ) (A : Strong) (n : ℕ) (i j : Source n) :
    balanceOperator q A n i j =
      (ControlBalancing.amplitude q i.1 * ControlBalancing.amplitude q j.1) • A n i j := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,v⟩
  simp only [balanceOperator,Fin.sum_univ_two,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
    Matrix.add_apply,Matrix.smul_apply,mask_apply]
  fin_cases a <;> fin_cases b <;> simp [Fin.mk_eq_zero]

theorem coefficient_diagonal {q : ℝ} (hq : 0 < q ∧ q < 1) (c : Process.Qubit) :
    ControlBalancing.amplitude q c * ControlBalancing.amplitude q c =
      2 * ControlBalancing.mass q c := ControlBalancing.amplitude_square hq c

theorem balanceOperator_analyticAt {q : ℝ} (hq : 0 < q ∧ q < 1) :
    AnalyticAt ℝ balanceOperator q := by
  change AnalyticAt ℝ (fun t : ℝ =>
    ∑ r : Process.Qubit, ∑ c : Process.Qubit,
      (ControlBalancing.amplitude t r * ControlBalancing.amplitude t c) • mask r c) q
  apply Finset.analyticAt_fun_sum
  intro r _
  apply Finset.analyticAt_fun_sum
  intro c _
  exact ((ControlBalancing.amplitude_analyticAt hq r).mul
    (ControlBalancing.amplitude_analyticAt hq c)).smul analyticAt_const

def evaluation : Strong →L[ℝ] (Operators →L[ℝ] Strong) :=
  ContinuousLinearMap.apply ℝ Strong

def curve (q : ℝ) (A : Strong) : Strong := balanceOperator q A

theorem curve_analyticAt (A : Strong) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    AnalyticAt ℝ (fun t : ℝ => curve t A) q :=
  ((evaluation A).analyticAt (balanceOperator q)).comp
    (f := balanceOperator) (x := q) (balanceOperator_analyticAt hq)

/-- The existing fixed weights 2^-n are retained, not replaced by a new norm. -/
def familyCurve (q : ℝ) (B : Witness) : Strong := curve q (strong B)

theorem familyCurve_coordinate (q : ℝ) (B : Witness) (n : ℕ) :
    familyCurve q B n = ((1/2 : ℝ)^n) • ControlBalancing.balance q B.val n := by
  ext i j
  change balanceOperator q (strong B) n i j = _
  rw [balanceOperator_entry,strong_coordinate]
  change (ControlBalancing.amplitude q i.1 * ControlBalancing.amplitude q j.1) •
      ((((1/2 : ℝ)^n) • B.val n) i j) =
    (((1/2 : ℝ)^n) • ControlBalancing.stage n (ControlBalancing.amplitude q) (B.val n)) i j
  simp only [Matrix.smul_apply,ControlBalancing.stage_entry,Complex.real_smul,
    Complex.ofReal_mul,smul_eq_mul]
  ring

theorem familyCurve_analyticAt (B : Witness) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    AnalyticAt ℝ (fun t : ℝ => familyCurve t B) q := curve_analyticAt (strong B) hq

def balancedWitness (q : ℝ) (hq : 0 < q ∧ q < 1) (B : Witness)
    (hB : ControlBalancing.Centered B.val) : Witness :=
  ⟨ControlBalancing.balance q B.val,(ControlBalancing.balance_mem hq B.val hB).1⟩

/-- Equality in the ACTUAL lp1 space, not only equality of a chosen finite prefix. -/
theorem familyCurve_eq_strong_balanced (q : ℝ) (hq : 0 < q ∧ q < 1) (B : Witness)
    (hB : ControlBalancing.Centered B.val) :
    familyCurve q B = strong (balancedWitness q hq B hB) := by
  apply lp.ext
  funext n
  rw [familyCurve_coordinate,strong_coordinate]
  rfl

/-- Every independently lawful fiber member is an actual point of such a
norm-analytic curve; no analytic dependence of an arbitrary chosen B(q) is asserted. -/
theorem every_fiber_strong_covered {q : ℝ} (hq : 0 < q ∧ q < 1)
    (A : SourceMatrices) (hA : ControlBalancing.Fiber q A) :
    ∃ B : Witness, ControlBalancing.Centered B.val ∧
      ControlBalancing.balance q B.val = A ∧ familyCurve q B = strong ⟨A,hA.1⟩ := by
  obtain ⟨Braw,hB,he⟩ := ControlBalancing.every_fiber_covered hq A hA
  let B : Witness := ⟨Braw,hB.1⟩
  refine ⟨B,hB,he,?_⟩
  rw [familyCurve_eq_strong_balanced q hq B hB]
  apply congrArg strong
  apply Subtype.ext
  exact he

theorem centered_nonempty : ∃ B : Witness, ControlBalancing.Centered B.val :=
  ⟨⟨(fun n => (noise n).matrix),noise_compatible⟩,ControlBalancing.noise_centered⟩

abbrev OperatorJet (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) Operators
abbrev StrongJet (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) Strong

def operatorDerivative (k : ℕ) (q : ℝ) : OperatorJet k := iteratedFDeriv ℝ k balanceOperator q

theorem operatorDerivative_continuousAt (k : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    ContinuousAt (operatorDerivative k) q := by
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞) balanceOperator q :=
    (balanceOperator_analyticAt hq).contDiffAt
  exact hc.continuousAt_iteratedFDeriv le_rfl

theorem curve_derivative (A : Strong) (k : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    iteratedFDeriv ℝ k (fun t : ℝ => curve t A) q =
      (evaluation A).compContinuousMultilinearMap (operatorDerivative k q) := by
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞) balanceOperator q :=
    (balanceOperator_analyticAt hq).contDiffAt
  exact (evaluation A).iteratedFDeriv_comp_left hc le_rfl

abbrev ScalarPoint (delta : ℝ) := {q : ℝ // q ∈ Set.Icc delta (1-delta)}

instance scalarPointCompactSpace (delta : ℝ) : CompactSpace (ScalarPoint delta) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

theorem scalarPoint_nonempty (delta : ℝ) (hu : delta ≤ 1/2) : Nonempty (ScalarPoint delta) :=
  ⟨⟨1/2,by constructor <;> linarith⟩⟩

theorem scalarPoint_interior (delta : ℝ) (hd : 0 < delta) (q : ScalarPoint delta) :
    0 < q.val ∧ q.val < 1 :=
  ⟨lt_of_lt_of_le hd q.property.1,by linarith [q.property.2]⟩

def operatorJetMap (delta : ℝ) (hd : 0 < delta) (k : ℕ) : C(ScalarPoint delta,OperatorJet k) where
  toFun q := operatorDerivative k q.val
  continuous_toFun := continuous_iff_continuousAt.mpr fun q =>
    (operatorDerivative_continuousAt k (scalarPoint_interior delta hd q)).comp
      continuous_subtype_val.continuousAt

/-- Joint continuity over the ENTIRE independent compact compatible carrier;
the centered subfamily is not assumed to be an image or a finite proxy. -/
def jointDerivativeMap (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    C(ScalarPoint delta × Witness,StrongJet k) where
  toFun x := (evaluation (strong x.2)).compContinuousMultilinearMap
    (operatorDerivative k x.1.val)
  continuous_toFun := by
    have he : Continuous (fun x : ScalarPoint delta × Witness => evaluation (strong x.2)) :=
      evaluation.continuous.comp (strong_continuous.comp continuous_snd)
    have hj : Continuous (fun x : ScalarPoint delta × Witness => operatorDerivative k x.1.val) :=
      (operatorJetMap delta hd k).continuous.comp continuous_fst
    exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k => ℝ) Operators Strong).continuous.comp he).clm_apply hj

theorem jointDerivative_actual (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (q : ScalarPoint delta) (B : Witness) :
    jointDerivativeMap delta hd k (q,B) =
      iteratedFDeriv ℝ k (fun t : ℝ => familyCurve t B) q.val :=
  (curve_derivative (strong B) k (scalarPoint_interior delta hd q)).symm

theorem familyDerivative_continuous (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    Continuous (fun x : ScalarPoint delta × Witness =>
      iteratedFDeriv ℝ k (fun t : ℝ => familyCurve t x.2) x.1.val) := by
  have he : (fun x : ScalarPoint delta × Witness =>
      iteratedFDeriv ℝ k (fun t : ℝ => familyCurve t x.2) x.1.val) =
      jointDerivativeMap delta hd k :=
    funext fun x => (jointDerivative_actual delta hd k x.1 x.2).symm
  rw [he]
  exact (jointDerivativeMap delta hd k).continuous

/-- The bound is derived from the genuine compact-family derivative map,
not supplied as a field or a per-sample assumption. -/
def derivativeBound (delta : ℝ) (hd : 0 < delta) (k : ℕ) : ℝ :=
  ‖jointDerivativeMap delta hd k‖

theorem derivativeBound_nonneg (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    0 ≤ derivativeBound delta hd k := norm_nonneg (jointDerivativeMap delta hd k)

theorem uniform_actual_derivative_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (q : ScalarPoint delta) (B : Witness) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ => familyCurve t B) q.val‖ ≤ derivativeBound delta hd k := by
  rw [← jointDerivative_actual delta hd k q B]
  exact (jointDerivativeMap delta hd k).norm_coe_le_norm (q,B)

theorem actual_derivative_graph_compact (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    IsCompact (Set.range (fun x : ScalarPoint delta × Witness =>
      (x,iteratedFDeriv ℝ k (fun t : ℝ => familyCurve t x.2) x.1.val))) :=
  isCompact_range (continuous_id.prodMk (familyDerivative_continuous delta hd k))

end SixBirdsQGGR.Continuum.GrowingControlAnalytic

#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.mask_norm_le_one
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.balanceOperator_analyticAt
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.familyCurve_coordinate
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.familyCurve_eq_strong_balanced
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.every_fiber_strong_covered
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.familyCurve_analyticAt
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.jointDerivative_actual
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.uniform_actual_derivative_bound
#print axioms SixBirdsQGGR.Continuum.GrowingControlAnalytic.actual_derivative_graph_compact
