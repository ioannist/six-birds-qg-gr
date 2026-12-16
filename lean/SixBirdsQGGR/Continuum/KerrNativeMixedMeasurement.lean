import SixBirdsQGGR.Continuum.KerrNativeMixedContinuum
import SixBirdsQGGR.Continuum.KerrNativeMeasurementLimit

/-!
P5709, ORIGINAL V2.C2.JOINT / V2.C2.CONSUMPTION. SOURCE ONLY.
KerrNativeMixedContinuum is the ACCEPTED canonical P5699 parent.
KerrNativeMeasurementLimit is the FROZEN P5701/P5703 PENDING dependency:
this packet assumes no acceptance and earns zero checked credit until root
qualification of both consumers. No import of P5704 is needed.

Actual original all-label normalized-source outcome updates and positive-mass
posteriors converge for every FIXED finite positional zero-boundary-region
select/TRUE-reject word. Tannery is dominated by INITIAL ensemble energy;
no domination by possibly zero limiting post-amplitudes is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace Matrix ComplexOrder

namespace SixBirdsQGGR.Continuum.C2KerrNativeMixedMeasurement
open C2KerrCornerAttachment C2KerrNativeCellQuantum C2KerrNativeMixedContinuum
open C2KerrNativeMeasurementLimit

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

theorem stageWord_contractive (n : ℕ) (w : List (Letter P)) (x : K P Mat) :
    ‖stageWord P Mat n w x‖ ≤ ‖x‖ := by
  have fold_step {A B : Type} (f : A → B → A) (a : A) (v : List B) (b : B) :
      (v++[b]).foldl f a = f (v.foldl f a) b := by
    rw [List.foldl_append]
    rfl
  induction w using List.reverseRecOn with
  | nil => simp (config := {congrConsts := false}) [stageWord]
  | @append_singleton w l ih =>
    have hc := (stageLetter_lipschitz P Mat n l).dist_le_mul
      (stageWord P Mat n w x) 0
    simp (config := {congrConsts := false}) only [map_zero,dist_zero_right,NNReal.coe_one,one_mul] at hc
    have hs : stageWord P Mat n (w++[l]) =
        (stageLetter P Mat n l).comp (stageWord P Mat n w) := fold_step _ _ w l
    rw [hs]
    exact hc.trans ih

def targetAmplitude (v : ℕ → K P Mat) (w : List (Letter P)) (i : ℕ) : K P Mat :=
  limitWord P Mat w (v i)

def postInput (v : ℕ → K P Mat) (w : List (Letter P)) (n i : ℕ) : K P Mat :=
  stageWord P Mat n w (fieldStage P Mat n (v i))

theorem targetAmplitude_contractive (v : ℕ → K P Mat) (w : List (Letter P)) (i : ℕ) :
    ‖targetAmplitude P Mat v w i‖ ≤ ‖v i‖ :=
  le_of_tendsto ((coarse_word_tendsto P Mat w (v i)).norm)
    (Eventually.of_forall (fun n => stageWord_contractive P Mat n w (v i)))

theorem postInput_contractive (v : ℕ → K P Mat) (w : List (Letter P)) (n i : ℕ) :
    ‖postInput P Mat v w n i‖ ≤ ‖v i‖ :=
  (stageWord_contractive P Mat n w _).trans (fieldStage_contractive P Mat n _)

theorem postInput_tendsto (v : ℕ → K P Mat) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (i : ℕ) :
    Tendsto (fun n => postInput P Mat v w n i) atTop
      (𝓝 (targetAmplitude P Mat v w i)) := by
  have hi : Tendsto (fun n => fieldStage P Mat n (v i)) atTop (𝓝 (v i)) := by
    simpa (config := {congrConsts := false}) only [hbulk i] using fieldStage_tendsto P Mat (v i)
  have hd : Tendsto (fun n => dist (stageWord P Mat n w (v i))
      (postInput P Mat v w n i)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg)
      (fun n => show dist _ _ ≤ dist (v i) (fieldStage P Mat n (v i)) from by
        change dist (stageWord P Mat n w (v i))
          (stageWord P Mat n w (fieldStage P Mat n (v i))) ≤
          dist (v i) (fieldStage P Mat n (v i))
        rw [dist_eq_norm,dist_eq_norm,←map_sub]
        exact stageWord_contractive P Mat n w _)
    exact (tendsto_iff_dist_tendsto_zero.mp hi).congr
      (fun n => dist_comm (fieldStage P Mat n (v i)) (v i))
  exact (coarse_word_tendsto P Mat w (v i)).congr_dist hd

/-- No target-bearing support field: original word intertwining earns the
post-input's actual code representation, keeping all original/null labels. -/
theorem postInput_encoded (v : ℕ → K P Mat) (w : List (Letter P)) (n i : ℕ) :
    postInput P Mat v w n i = fieldIsometry P Mat n
      (sourceWord P Mat n w (sourceAmplitude P Mat v n i)) := by
  have h := congrArg (fun T => T (sourceAmplitude P Mat v n i))
    (original_word_intertwines P Mat n w)
  change stageWord P Mat n w (fieldIsometry P Mat n (sourceAmplitude P Mat v n i)) = _ at h
  have hs : fieldIsometry P Mat n (sourceAmplitude P Mat v n i) =
      fieldStage P Mat n (v i) := by rw [fieldStage_is_J_adjoint]; rfl
  simpa (config := {congrConsts := false}) only [hs] using h

theorem post_sourceAmplitude (v : ℕ → K P Mat) (w : List (Letter P)) (n i : ℕ) :
    sourceAmplitude P Mat (postInput P Mat v w n) n i =
      sourceWord P Mat n w (sourceAmplitude P Mat v n i) := by
  change (fieldIsometry P Mat n).toContinuousLinearMap.adjoint
    (postInput P Mat v w n i) = _
  rw [postInput_encoded]
  exact congrArg (fun T => T (sourceWord P Mat n w (sourceAmplitude P Mat v n i)))
    (FiniteOperator.adjoint_left_inverse (fieldIsometry P Mat n))

theorem postInput_code_fixed (v : ℕ → K P Mat) (w : List (Letter P)) (n i : ℕ) :
    fieldStage P Mat n (postInput P Mat v w n i) = postInput P Mat v w n i := by
  rw [fieldStage_is_J_adjoint]
  change fieldIsometry P Mat n (sourceAmplitude P Mat (postInput P Mat v w n) n i) = _
  rw [post_sourceAmplitude,postInput_encoded]

def sourceLetterMatrix (n : ℕ) (l : Letter P) : CMatrix (Source P Mat n) (Source P Mat n) :=
  Matrix.diagonal (fun r =>
    if (sourceSelected P Mat n l.1 l.2.1.val r ↔ l.2.2 = true) then (1 : ℂ) else 0)

def sourceWordMatrix (n : ℕ) (w : List (Letter P)) : CMatrix (Source P Mat n) (Source P Mat n) :=
  w.foldl (fun M l => sourceLetterMatrix P Mat n l * M) 1

theorem sourceWordMatrix_operator (n : ℕ) (w : List (Letter P)) :
    FiniteOperator.matrixOperator (sourceWordMatrix P Mat n w) = sourceWord P Mat n w := by
  have fold_step {A B : Type} (f : A → B → A) (a : A) (v : List B) (b : B) :
      (v++[b]).foldl f a = f (v.foldl f a) b := by
    rw [List.foldl_append]
    rfl
  induction w using List.reverseRecOn with
  | nil =>
    ext x r
    simp (config := {congrConsts := false}) [sourceWordMatrix,sourceWord,FiniteOperator.matrixOperator,Matrix.toEuclideanLin_apply]
  | @append_singleton w l ih =>
    have hs : sourceWordMatrix P Mat n (w++[l]) =
        sourceLetterMatrix P Mat n l * sourceWordMatrix P Mat n w := fold_step _ _ w l
    have ht : sourceWord P Mat n (w++[l]) =
        (sourceLetter P Mat n l).comp (sourceWord P Mat n w) := fold_step _ _ w l
    rw [hs,ht,FiniteOperator.matrixOperator_mul,ih]
    rfl

theorem sourceWord_contractive (n : ℕ) (w : List (Letter P))
    (c : EuclideanSpace ℂ (Source P Mat n)) : ‖sourceWord P Mat n w c‖ ≤ ‖c‖ := by
  have h := congrArg (fun T => T c) (original_word_intertwines P Mat n w)
  change stageWord P Mat n w (fieldIsometry P Mat n c) =
    fieldIsometry P Mat n (sourceWord P Mat n w c) at h
  rw [← (fieldIsometry P Mat n).norm_map (sourceWord P Mat n w c),←h]
  exact (stageWord_contractive P Mat n w _).trans_eq ((fieldIsometry P Mat n).norm_map c)

def postMatrix (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    CMatrix (Source P Mat n) (Source P Mat n) :=
  sourceMatrix P Mat (postInput P Mat v w n) n N

def postMass (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) : ℝ :=
  sourceMass P Mat (postInput P Mat v w n) n N

/-- Exact OUTCOME UPDATE of the original raw source matrix, not a different
resampling: every complex source coefficient transforms by the original mask. -/
theorem postMatrix_actual_update (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    postMatrix P Mat v w n N = sourceWordMatrix P Mat n w *
      sourceMatrix P Mat v n N * (sourceWordMatrix P Mat n w).conjTranspose := by
  unfold postMatrix sourceMatrix
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [post_sourceAmplitude,←sourceWordMatrix_operator]
  simp (config := {congrConsts := false}) only [FiniteOperator.matrixOperator,Matrix.toEuclideanLin_apply]
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,←Matrix.star_mulVec]
  rfl

theorem postMatrix_positive (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    (postMatrix P Mat v w n N).PosSemidef := sourceMatrix_positive P Mat _ n N

theorem postMatrix_trace (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    Matrix.trace (postMatrix P Mat v w n N) = (postMass P Mat v w n N : ℂ) :=
  sourceMatrix_trace P Mat _ n N

theorem postMatrix_lift (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    FiniteOperator.lift (fieldIsometry P Mat n) (postMatrix P Mat v w n N) =
      density (cutoff (postInput P Mat v w n) N) := by
  simpa (config := {congrConsts := false}) only [postMatrix,postInput_code_fixed] using sourceMatrix_lift P Mat
    (postInput P Mat v w n) n N

theorem postMatrix_readout (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ)
    (A : K P Mat →L[ℂ] K P Mat) :
    FiniteOperator.readout (fieldIsometry P Mat n) A (postMatrix P Mat v w n N) =
      born (cutoff (postInput P Mat v w n) N) A := by
  simpa (config := {congrConsts := false}) only [postMatrix,postInput_code_fixed] using sourceMatrix_readout P Mat
    (postInput P Mat v w n) n N A

theorem postMass_actual (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    postMass P Mat v w n N = mass (cutoff (postInput P Mat v w n) N) := by
  simpa (config := {congrConsts := false}) only [postMass,postInput_code_fixed] using sourceMass_actual P Mat
    (postInput P Mat v w n) n N

private theorem rankOne_error (x y : K P Mat) :
    ‖InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y‖ ≤
      (‖x‖+‖y‖)*‖x-y‖ := by
  have he : InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y =
      InnerProductSpace.rankOne ℂ (x-y) x + InnerProductSpace.rankOne ℂ y (x-y) := by
    simp (config := {congrConsts := false}) only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_eq (by simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne]; ring)

private theorem born_term_bound (A : K P Mat →L[ℂ] K P Mat) (x : K P Mat) :
    ‖inner ℂ x (A x)‖ ≤ ‖A‖*‖x‖^2 := by
  calc
    _ ≤ ‖x‖*‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖A‖*‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem target_summable (v : Ensemble (K P Mat)) (w : List (Letter P)) :
    Summable (energy (targetAmplitude P Mat v.amplitude w)) :=
  energy_contractive v.amplitude v.summable_energy _ (targetAmplitude_contractive P Mat _ w)

/-- The limit is the actual continuum word update of the SAME initial
mixture, rather than an independently named target density. -/
theorem target_density_actual_update (v : Ensemble (K P Mat)) (w : List (Letter P)) :
    density (targetAmplitude P Mat v.amplitude w) =
      ((limitWord P Mat w).comp (density v.amplitude)).comp (limitWord P Mat w).adjoint :=
  density_map v.amplitude v.summable_energy (limitWord P Mat w)

theorem target_born_actual_update (v : Ensemble (K P Mat)) (w : List (Letter P))
    (A : K P Mat →L[ℂ] K P Mat) :
    born (targetAmplitude P Mat v.amplitude w) A =
      born v.amplitude (((limitWord P Mat w).adjoint.comp A).comp (limitWord P Mat w)) :=
  born_map v.amplitude (limitWord P Mat w) A

/-- All three limits use INITIAL energy as common summable majorant.
The target post-amplitude may vanish while finite post-amplitudes do not. -/
theorem raw_mixed_measurement_return (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (postMatrix P Mat v.amplitude w n (N n))) atTop
        (𝓝 (density (targetAmplitude P Mat v.amplitude w))) ∧
    (∀ A : K P Mat →L[ℂ] K P Mat, Tendsto (fun n =>
      FiniteOperator.readout (fieldIsometry P Mat n) A (postMatrix P Mat v.amplitude w n (N n)))
        atTop (𝓝 (born (targetAmplitude P Mat v.amplitude w) A))) ∧
    Tendsto (fun n => postMass P Mat v.amplitude w n (N n)) atTop
      (𝓝 (mass (targetAmplitude P Mat v.amplitude w))) := by
  let z := fun n => cutoff (postInput P Mat v.amplitude w n) (N n)
  have hz (i : ℕ) : Tendsto (fun n => z n i) atTop
      (𝓝 (targetAmplitude P Mat v.amplitude w i)) :=
    cutoff_tendsto _ _ (postInput_tendsto P Mat _ w hbulk) N hN i
  have hb (n i : ℕ) : ‖z n i‖ ≤ ‖v.amplitude i‖ := by
    dsimp only [z,cutoff]
    split_ifs
    · exact postInput_contractive P Mat _ w n i
    · simpa (config := {congrConsts := false}) only [norm_zero] using norm_nonneg (v.amplitude i)
  constructor
  · simp (config := {congrConsts := false}) only [postMatrix_lift]
    apply tendsto_tsum_of_dominated_convergence v.summable_energy
    · intro i
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have ht := ((hz i).norm.add (tendsto_const_nhds (x := ‖targetAmplitude P Mat v.amplitude w i‖))).mul
        (((hz i).sub (tendsto_const_nhds (x := targetAmplitude P Mat v.amplitude w i))).norm)
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => rankOne_error P Mat _ _)
      simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using ht
    · exact Eventually.of_forall (fun n i => by
        simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne,energy]
        nlinarith [hb n i,norm_nonneg (z n i),norm_nonneg (v.amplitude i)])
  constructor
  · intro A
    simp (config := {congrConsts := false}) only [postMatrix_readout]
    apply tendsto_tsum_of_dominated_convergence (v.summable_energy.mul_left ‖A‖)
    · intro i
      exact (hz i).inner (A.continuous.tendsto _ |>.comp (hz i))
    · exact Eventually.of_forall (fun n i => (born_term_bound P Mat A _).trans
        (mul_le_mul_of_nonneg_left (by
          change ‖z n i‖^2 ≤ ‖v.amplitude i‖^2
          nlinarith [hb n i,norm_nonneg (z n i),norm_nonneg (v.amplitude i)]) (norm_nonneg A)))
  · simp (config := {congrConsts := false}) only [postMass_actual]
    apply tendsto_tsum_of_dominated_convergence v.summable_energy
    · intro i; exact (hz i).norm.pow 2
    · exact Eventually.of_forall (fun n i => by
        change ‖‖z n i‖^2‖ ≤ ‖v.amplitude i‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hb n i,norm_nonneg (z n i),norm_nonneg (v.amplitude i)])

def outcomeMatrix (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    CMatrix (Source P Mat n) (Source P Mat n) :=
  ((sourceMass P Mat v n N)⁻¹ : ℂ) • postMatrix P Mat v w n N

def probability (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) : ℝ :=
  postMass P Mat v w n N / sourceMass P Mat v n N

theorem postMass_nonneg (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    0 ≤ postMass P Mat v w n N := by
  unfold postMass sourceMass
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem postMass_le_initial (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    postMass P Mat v w n N ≤ sourceMass P Mat v n N := by
  unfold postMass sourceMass
  apply Finset.sum_le_sum
  intro i hi
  rw [post_sourceAmplitude]
  have h := sourceWord_contractive P Mat n w (sourceAmplitude P Mat v n i)
  nlinarith [norm_nonneg (sourceWord P Mat n w (sourceAmplitude P Mat v n i)),
    norm_nonneg (sourceAmplitude P Mat v n i)]

theorem probability_mem_Icc (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ)
    (hm : 0 < sourceMass P Mat v n N) : probability P Mat v w n N ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (postMass_nonneg P Mat v w n N) hm.le,
    (div_le_one hm).mpr (postMass_le_initial P Mat v w n N)⟩

theorem outcomeMatrix_positive (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ)
    (hm : 0 < sourceMass P Mat v n N) : (outcomeMatrix P Mat v w n N).PosSemidef := by
  exact (postMatrix_positive P Mat v w n N).smul (by
    rw [←Complex.ofReal_inv]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr hm.le))

theorem outcomeMatrix_actual_update (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    outcomeMatrix P Mat v w n N = sourceWordMatrix P Mat n w *
      normalizedSourceMatrix P Mat v n N * (sourceWordMatrix P Mat n w).conjTranspose := by
  rw [outcomeMatrix,postMatrix_actual_update,normalizedSourceMatrix]
  simp (config := {congrConsts := false}) only [Matrix.mul_smul,Matrix.smul_mul]

/-- Exact native full-K update of the SAME original normalized input lift. -/
theorem outcome_lift_actual_update (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    FiniteOperator.lift (fieldIsometry P Mat n) (outcomeMatrix P Mat v w n N) =
      (stageWord P Mat n w).comp ((FiniteOperator.lift (fieldIsometry P Mat n)
        (normalizedSourceMatrix P Mat v n N)).comp (stageWord P Mat n w).adjoint) := by
  have lift_update {I F : Type} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (T : F →L[ℂ] F)
      (M X : CMatrix I I)
      (h : T.comp J.toContinuousLinearMap =
        J.toContinuousLinearMap.comp (FiniteOperator.matrixOperator M)) :
      FiniteOperator.lift J (M*X*M.conjTranspose) =
        T.comp ((FiniteOperator.lift J X).comp T.adjoint) := by
    have ha := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp] at ha
    unfold FiniteOperator.lift
    rw [FiniteOperator.matrixOperator_mul,FiniteOperator.matrixOperator_mul,
      ←FiniteOperator.matrixOperator_adjoint]
    symm
    calc
      _ = ((T.comp J.toContinuousLinearMap).comp (FiniteOperator.matrixOperator X)).comp
        (J.toContinuousLinearMap.adjoint.comp T.adjoint) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = ((J.toContinuousLinearMap.comp (FiniteOperator.matrixOperator M)).comp
        (FiniteOperator.matrixOperator X)).comp
        ((FiniteOperator.matrixOperator M).adjoint.comp J.toContinuousLinearMap.adjoint) := by
          rw [h,ha]
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
  let J := fieldIsometry P Mat n
  let T := stageWord P Mat n w
  let M := sourceWordMatrix P Mat n w
  have h : T.comp J.toContinuousLinearMap =
      J.toContinuousLinearMap.comp (FiniteOperator.matrixOperator M) :=
    (original_word_intertwines P Mat n w).trans
      (congrArg (fun A : EuclideanSpace ℂ (Source P Mat n) →L[ℂ]
        EuclideanSpace ℂ (Source P Mat n) => J.toContinuousLinearMap.comp A)
        (sourceWordMatrix_operator P Mat n w).symm)
  rw [outcomeMatrix_actual_update]
  exact lift_update J T M (normalizedSourceMatrix P Mat v n N) h

theorem outcome_probability_actual (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ) :
    Matrix.trace (outcomeMatrix P Mat v w n N) = (probability P Mat v w n N : ℂ) := by
  rw [outcomeMatrix,Matrix.trace_smul,postMatrix_trace]
  simp (config := {congrConsts := false}) [probability,div_eq_mul_inv,smul_eq_mul,mul_comm]

private theorem lift_scale (n : ℕ) (c : ℂ) (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    FiniteOperator.lift (fieldIsometry P Mat n) (c • X) =
      c • FiniteOperator.lift (fieldIsometry P Mat n) X := by
  ext x
  simp (config := {congrConsts := false}) only [FiniteOperator.lift,FiniteOperator.matrixOperator,map_smul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]

private theorem readout_scale (n : ℕ) (c : ℂ) (X : CMatrix (Source P Mat n) (Source P Mat n))
    (A : K P Mat →L[ℂ] K P Mat) :
    FiniteOperator.readout (fieldIsometry P Mat n) A (c • X) =
      c * FiniteOperator.readout (fieldIsometry P Mat n) A X := by
  simp (config := {congrConsts := false}) only [FiniteOperator.readout,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

/-- Outcome from the NORMALIZED ORIGINAL input has normalization 1/m_n,
not 1/p_n. Its trace p_n/m_n converges even when the limiting outcome is zero. -/
theorem normalized_outcome_return (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (outcomeMatrix P Mat v.amplitude w n (N n))) atTop
        (𝓝 (density (targetAmplitude P Mat v.amplitude w))) ∧
    (∀ A : K P Mat →L[ℂ] K P Mat, Tendsto (fun n =>
      FiniteOperator.readout (fieldIsometry P Mat n) A (outcomeMatrix P Mat v.amplitude w n (N n)))
        atTop (𝓝 (born (targetAmplitude P Mat v.amplitude w) A))) ∧
    Tendsto (fun n => probability P Mat v.amplitude w n (N n)) atTop
      (𝓝 (mass (targetAmplitude P Mat v.amplitude w))) := by
  have hr := raw_mixed_measurement_return P Mat v w hbulk N hN
  have hm := sourceMass_tendsto_one P Mat v hbulk N hN
  have hc : Tendsto (fun n => ((sourceMass P Mat v.amplitude n (N n))⁻¹ : ℂ)) atTop (𝓝 1) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv,inv_one,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  refine ⟨?_,?_,?_⟩
  · simpa (config := {congrConsts := false}) only [outcomeMatrix,lift_scale,one_smul] using hc.smul hr.1
  · intro A
    simpa (config := {congrConsts := false}) only [outcomeMatrix,readout_scale,one_mul] using hc.mul (hr.2.1 A)
  · simpa (config := {congrConsts := false}) only [probability,div_one] using hr.2.2.div hm (by norm_num : (1 : ℝ) ≠ 0)

theorem target_probability_mem_Icc (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    mass (targetAmplitude P Mat v.amplitude w) ∈ Icc (0 : ℝ) 1 := by
  have hl := (normalized_outcome_return P Mat v w hbulk N hN).2.2
  have hm := sourceMass_eventually_positive P Mat v hbulk N hN
  exact ⟨ge_of_tendsto hl (hm.mono (fun n hn => (probability_mem_Icc P Mat _ w n (N n) hn).1)),
    le_of_tendsto hl (hm.mono (fun n hn => (probability_mem_Icc P Mat _ w n (N n) hn).2))⟩

theorem postMass_eventually_positive (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P Mat v.amplitude w)) :
    ∀ᶠ n in atTop, 0 < postMass P Mat v.amplitude w n (N n) :=
  (raw_mixed_measurement_return P Mat v w hbulk N hN).2.2.eventually (Ioi_mem_nhds hp)

/-- The actual finite posterior is the parent's positive trace-one source
constructor applied to the EARNED code-supported post-input, with mass p_n. -/
def posterior (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ)
    (hp : 0 < postMass P Mat v w n N) : Density (Source P Mat n) :=
  normalizedSource P Mat (postInput P Mat v w n) n N hp

theorem posterior_bayes (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ)
    (hm : 0 < sourceMass P Mat v n N) (hp : 0 < postMass P Mat v w n N) :
    (posterior P Mat v w n N hp).matrix =
      ((probability P Mat v w n N)⁻¹ : ℂ) • outcomeMatrix P Mat v w n N := by
  have scalar (m p : ℝ) (hm : m ≠ 0) (hp : p ≠ 0) :
      (p : ℂ)⁻¹ = ((p/m : ℝ) : ℂ)⁻¹ * (m : ℂ)⁻¹ := by
    rw [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hm,Complex.ofReal_ne_zero.mpr hp]
  change ((postMass P Mat v w n N)⁻¹ : ℂ) • postMatrix P Mat v w n N = _
  rw [outcomeMatrix,smul_smul]
  exact congrArg (fun c : ℂ => c • postMatrix P Mat v w n N)
    (scalar _ _ hm.ne' hp.ne')

/-- Total algebraic posterior matrices are used only to express the limit.
Their positive trace-one interpretation is EARNED eventually when p>0. -/
theorem positive_posterior_return (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P Mat v.amplitude w)) :
    (∀ᶠ n in atTop, 0 < sourceMass P Mat v.amplitude n (N n) ∧
      0 < postMass P Mat v.amplitude w n (N n)) ∧
    Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (normalizedSourceMatrix P Mat (postInput P Mat v.amplitude w n) n (N n))) atTop
        (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ) •
          density (targetAmplitude P Mat v.amplitude w))) ∧
    ∀ A : K P Mat →L[ℂ] K P Mat, Tendsto (fun n =>
      FiniteOperator.readout (fieldIsometry P Mat n) A
        (normalizedSourceMatrix P Mat (postInput P Mat v.amplitude w n) n (N n))) atTop
      (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ) *
        born (targetAmplitude P Mat v.amplitude w) A)) := by
  have hr := raw_mixed_measurement_return P Mat v w hbulk N hN
  have hc : Tendsto (fun n => ((postMass P Mat v.amplitude w n (N n))⁻¹ : ℂ)) atTop
      (𝓝 (((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ))) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto _).comp (hr.2.2.inv₀ hp.ne')
  refine ⟨(sourceMass_eventually_positive P Mat v hbulk N hN).and
    (postMass_eventually_positive P Mat v w hbulk N hN hp),?_,?_⟩
  · simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,postMass,postMatrix,lift_scale] using hc.smul hr.1
  · intro A
    simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,postMass,postMatrix,readout_scale] using hc.mul (hr.2.1 A)

theorem target_posterior_positive_unit (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hp : 0 < mass (targetAmplitude P Mat v.amplitude w)) :
    ((((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ) •
      density (targetAmplitude P Mat v.amplitude w)).IsPositive) ∧
    ((mass (targetAmplitude P Mat v.amplitude w))⁻¹ : ℂ) *
      born (targetAmplitude P Mat v.amplitude w) 1 = 1 := by
  constructor
  · exact (density_positive _ (target_summable P Mat v w)).smul_of_nonneg (by
      rw [←Complex.ofReal_inv]
      exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr hp.le))
  · rw [born_identity _ (target_summable P Mat v w)]
    exact_mod_cast inv_mul_cancel₀ hp.ne'

/-- Zero limiting probability gives vanishing unnormalized update/readout;
no posterior convergence or normalization at zero is inferred. -/
theorem zero_probability_return (v : Ensemble (K P Mat)) (w : List (Letter P))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : mass (targetAmplitude P Mat v.amplitude w) = 0) :
    Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (outcomeMatrix P Mat v.amplitude w n (N n))) atTop (𝓝 0) ∧
    (∀ A : K P Mat →L[ℂ] K P Mat, Tendsto (fun n =>
      FiniteOperator.readout (fieldIsometry P Mat n) A (outcomeMatrix P Mat v.amplitude w n (N n)))
        atTop (𝓝 0)) ∧
    Tendsto (fun n => probability P Mat v.amplitude w n (N n)) atTop (𝓝 0) := by
  have hd : density (targetAmplitude P Mat v.amplitude w) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa (config := {congrConsts := false}) only [hp] using density_norm_le_mass _ (target_summable P Mat v w)
  have hb (A : K P Mat →L[ℂ] K P Mat) : born (targetAmplitude P Mat v.amplitude w) A = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa (config := {congrConsts := false}) only [hp,mul_zero] using born_norm_le _ (target_summable P Mat v w) A
  simpa (config := {congrConsts := false}) only [hd,hb,hp] using normalized_outcome_return P Mat v w hbulk N hN

/-- Nonvacuous support return for EVERY countable arbitrary entangled actual
BulkField ensemble. No product/pure-state or physical-preparation field. -/
theorem native_bulk_mixed_measurement_return (v : Ensemble (BulkField P Mat))
    (w : List (Letter P)) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P Mat v
    (Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (outcomeMatrix P Mat e.amplitude w n (N n))) atTop
        (𝓝 (density (targetAmplitude P Mat e.amplitude w)))) ∧
    (∀ A : K P Mat →L[ℂ] K P Mat, Tendsto (fun n =>
      FiniteOperator.readout (fieldIsometry P Mat n) A (outcomeMatrix P Mat e.amplitude w n (N n)))
        atTop (𝓝 (born (targetAmplitude P Mat e.amplitude w) A))) ∧
    Tendsto (fun n => probability P Mat e.amplitude w n (N n)) atTop
      (𝓝 (mass (targetAmplitude P Mat e.amplitude w))) := by
  exact normalized_outcome_return P Mat (bulkFieldEnsemble P Mat v) w
    (bulkFieldEnsemble_supported P Mat v) N hN

theorem native_bulk_positive_posterior_return (v : Ensemble (BulkField P Mat))
    (w : List (Letter P)) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude w)) :
    let e := bulkFieldEnsemble P Mat v
    (∀ᶠ n in atTop, 0 < sourceMass P Mat e.amplitude n (N n) ∧
      0 < postMass P Mat e.amplitude w n (N n)) ∧
    Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (normalizedSourceMatrix P Mat (postInput P Mat e.amplitude w n) n (N n))) atTop
      (𝓝 (((mass (targetAmplitude P Mat e.amplitude w))⁻¹ : ℂ) •
        density (targetAmplitude P Mat e.amplitude w))) ∧
    ∀ A : K P Mat →L[ℂ] K P Mat, Tendsto (fun n =>
      FiniteOperator.readout (fieldIsometry P Mat n) A
        (normalizedSourceMatrix P Mat (postInput P Mat e.amplitude w n) n (N n))) atTop
      (𝓝 (((mass (targetAmplitude P Mat e.amplitude w))⁻¹ : ℂ) *
        born (targetAmplitude P Mat e.amplitude w) A)) := by
  exact positive_posterior_return P Mat (bulkFieldEnsemble P Mat v) w
    (bulkFieldEnsemble_supported P Mat v) N hN hp

end SixBirdsQGGR.Continuum.C2KerrNativeMixedMeasurement
end
