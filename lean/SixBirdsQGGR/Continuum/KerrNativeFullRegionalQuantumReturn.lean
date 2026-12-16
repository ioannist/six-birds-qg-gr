import SixBirdsQGGR.Continuum.KerrNativeRegionalQuantumAdapter
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-!
P5824 SOURCE ONLY. Full finite original regional q_Q history square, including
all eight occupancy sectors; genuine native completed spatial Stinespring
isometry and strong/ensemble return. The final material-regrouping/regional
reduction compatibility arrow is NOT claimed. P5800/P5804 remain frozen.
Original V2.C2.JOINT / FAMILY / CONSUMPTION. No full C2 closure claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology BigOperators Matrix ComplexOrder Kronecker InnerProductSpace TensorProduct

attribute [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace SixBirdsQGGR.Continuum.C2KerrNativeFullRegionalQuantumReturn

/-! Complete finite distinguished-token histories, with genuine vacancies. -/
abbrev History (D M : Type*) := Option (M × D) × (Option (M × D) × Option D)

/-- Fix the equality data used by both the history isometry and Density.encode. -/
local instance historyDecidableEq (D M : Type*) : DecidableEq (History D M) :=
  Classical.typeDecidableEq _

section FiniteHistory
variable {E M : Type*} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]

def optionalToken {D : Type*} [DecidableEq D] (q : Option (M × D)) (t : D) : Option M :=
  q.elim none (fun ae => if t = ae.2 then some ae.1 else none)

def optionalMarker {D : Type*} [DecidableEq D] (q : Option D) (t : D) : Fin 2 :=
  q.elim 0 (fun e => if t = e then 1 else 0)

theorem optionalToken_injective {D : Type*} [Fintype D] [DecidableEq D] :
    Function.Injective (optionalToken (M := M) (D := D)) := by
  intro q r h
  cases q with
  | none =>
    cases r with
    | none => rfl
    | some ae => have ht := congrFun h ae.2; simp (config := {congrConsts := false}) [optionalToken] at ht
  | some ae =>
    cases r with
    | none => have ht := congrFun h ae.2; simp (config := {congrConsts := false}) [optionalToken] at ht
    | some bf =>
      apply congrArg some
      exact C2D3DistributedField.token_injective (by
        simpa (config := {congrConsts := false}) only [optionalToken, Option.elim_some, C2D3DistributedField.token] using h)

theorem optionalMarker_injective {D : Type*} [Fintype D] [DecidableEq D] :
    Function.Injective (optionalMarker (D := D)) := by
  intro q r h
  cases q with
  | none =>
    cases r with
    | none => rfl
    | some e => have ht := congrFun h e; simp (config := {congrConsts := false}) [optionalMarker] at ht
  | some e =>
    cases r with
    | none => have ht := congrFun h e; simp (config := {congrConsts := false}) [optionalMarker] at ht
    | some f =>
      apply congrArg some
      exact C2SiteTensor.oneHot_injective (by
        simpa (config := {congrConsts := false}) only [optionalMarker, Option.elim_some, C2SiteTensor.oneHot] using h)

def historyPlacement {D : Type*} [DecidableEq D] (h : History D M) :
    D → C2D3DistributedField.Local (P := M) := fun t =>
  (optionalToken h.1 t, optionalToken h.2.1 t, optionalMarker h.2.2 t)

theorem historyPlacement_injective {D : Type*} [Fintype D] [DecidableEq D] :
    Function.Injective (historyPlacement (M := M) (D := D)) := by
  intro h k he
  apply Prod.ext
  · apply optionalToken_injective
    funext t
    exact congrArg Prod.fst (congrFun he t)
  · apply Prod.ext
    · apply optionalToken_injective
      funext t
      exact congrArg (fun x : C2D3DistributedField.Local (P := M) => x.2.1) (congrFun he t)
    · apply optionalMarker_injective
      funext t
      exact congrArg (fun x : C2D3DistributedField.Local (P := M) => x.2.2) (congrFun he t)

def historyEncoder {D : Type*} [Fintype D] [DecidableEq D] :
    CMatrix (D → C2D3DistributedField.Local (P := M)) (History D M) :=
  basisEncoding historyPlacement

theorem historyEncoder_isometry {D : Type*} [Fintype D] [DecidableEq D] :
    IsEncoding (historyEncoder (M := M) (D := D)) :=
  basisEncoding_isometry _ historyPlacement_injective

def restrictToken (Q : E → Prop) (ae : M × E) : Option (M × {e : E // Q e}) :=
  if he : Q ae.2 then some (ae.1, ⟨ae.2, he⟩) else none

def restrictMarker (Q : E → Prop) (e : E) : Option {e : E // Q e} :=
  if he : Q e then some ⟨e, he⟩ else none

theorem optionalToken_restrict (Q : E → Prop) (a : M) (e : E) (t : {e : E // Q e}) :
    optionalToken (restrictToken Q (a, e)) t = C2D3DistributedField.token a e t.val := by
  by_cases he : Q e
  · simp (config := {congrConsts := false}) [restrictToken, optionalToken, C2D3DistributedField.token, he, Subtype.ext_iff]
  · have ht : t.val ≠ e := fun h => he (by simpa (config := {congrConsts := false}) only [h] using t.property)
    simp (config := {congrConsts := false}) [restrictToken, optionalToken, C2D3DistributedField.token, he, ht]

theorem optionalMarker_restrict (Q : E → Prop) (e : E) (t : {e : E // Q e}) :
    optionalMarker (restrictMarker Q e) t = C2SiteTensor.oneHot e t.val := by
  by_cases he : Q e
  · simp (config := {congrConsts := false}) [restrictMarker, optionalMarker, C2SiteTensor.oneHot, he, Subtype.ext_iff]
  · have ht : t.val ≠ e := fun h => he (by simpa (config := {congrConsts := false}) only [h] using t.property)
    simp (config := {congrConsts := false}) [restrictMarker, optionalMarker, C2SiteTensor.oneHot, he, ht]

def sourceHistory (Q : E → Prop) (r : C2D3DistributedField.Source (E := E) (P := M)) :
    History {e : E // Q e} M :=
  (restrictToken Q (r.1.1, r.2.1), restrictToken Q (r.1.2, r.2.2.1), restrictMarker Q r.2.2.2)

def sourceHistorySplit (R : Finset E) (r : C2D3DistributedField.Source (E := E) (P := M)) :
    History {e : E // e ∈ R} M × History {e : E // e ∉ R} M :=
  (sourceHistory (fun e => e ∈ R) r, sourceHistory (fun e => e ∉ R) r)

theorem split_history_placement (R : Finset E)
    (r : C2D3DistributedField.Source (E := E) (P := M)) :
    C2TensorRegions.split R (C2D3DistributedField.placement r) =
      (historyPlacement (sourceHistorySplit R r).1, historyPlacement (sourceHistorySplit R r).2) := by
  apply Prod.ext
  all_goals
    funext t
    apply Prod.ext
    · exact (optionalToken_restrict _ _ _ t).symm
    · apply Prod.ext
      · exact (optionalToken_restrict _ _ _ t).symm
      · exact (optionalMarker_restrict _ _ t).symm

theorem sourceHistorySplit_injective (R : Finset E) :
    Function.Injective (sourceHistorySplit (M := M) R) := by
  intro r s h
  apply C2D3DistributedField.placement_injective
  apply (C2TensorRegions.split R).injective
  rw [split_history_placement, split_history_placement, h]

def splitHistoryEncoder (R : Finset E) :
    CMatrix (History {e : E // e ∈ R} M × History {e : E // e ∉ R} M)
      (C2D3DistributedField.Source (E := E) (P := M)) := basisEncoding (sourceHistorySplit R)

theorem splitHistoryEncoder_isometry (R : Finset E) : IsEncoding (splitHistoryEncoder (M := M) R) :=
  basisEncoding_isometry _ (sourceHistorySplit_injective R)

def splitHistoryState (ρ : Density (C2D3DistributedField.Source (E := E) (P := M))) (R : Finset E) :
    Density (History {e : E // e ∈ R} M × History {e : E // e ∉ R} M) :=
  ρ.encode (splitHistoryEncoder R) (splitHistoryEncoder_isometry R)

def regionalHistoryState (ρ : Density (C2D3DistributedField.Source (E := E) (P := M))) (R : Finset E) :
    Density (History {e : E // e ∈ R} M) := (splitHistoryState ρ R).marginalRight

private theorem basisEncoding_comp {I J K : Type*} [Fintype J] [DecidableEq J] [DecidableEq K]
    (f : J → K) (g : I → J) : basisEncoding f * basisEncoding g = basisEncoding (f ∘ g) := by
  ext k i
  rw [mul_basisEncoding]
  rfl

private theorem basisEncoding_product {I J K L : Type*} [DecidableEq K] [DecidableEq L]
    (f : I → K) (g : J → L) :
    basisEncoding (fun p : I × J => (f p.1, g p.2)) = basisEncoding f ⊗ₖ basisEncoding g := by
  ext ⟨k, l⟩ ⟨i, j⟩
  by_cases hk : k = f i <;> by_cases hl : l = g j <;>
    simp (config := {congrConsts := false}) [basisEncoding, Matrix.kroneckerMap_apply, Prod.mk.injEq, hk, hl]

theorem full_history_split_square (ρ : Density (C2D3DistributedField.Source (E := E) (P := M)))
    (R : Finset E) :
    ((ρ.encode C2D3DistributedField.siteEncoder C2D3DistributedField.siteEncoder_isometry).reindex
      (C2TensorRegions.split R)).matrix =
      ((historyEncoder (M := M) (D := {e : E // e ∈ R})) ⊗ₖ
        (historyEncoder (M := M) (D := {e : E // e ∉ R}))) *
        (splitHistoryState ρ R).matrix *
        ((historyEncoder (M := M) (D := {e : E // e ∈ R})) ⊗ₖ
          (historyEncoder (M := M) (D := {e : E // e ∉ R}))).conjTranspose := by
  change (basisEncoding C2D3DistributedField.placement * ρ.matrix *
    (basisEncoding C2D3DistributedField.placement).conjTranspose).submatrix
      (C2TensorRegions.split R).symm (C2TensorRegions.split R).symm = _
  rw [C2SiteTensor.reindex_basis_encoded]
  have hf : (C2TensorRegions.split R) ∘ C2D3DistributedField.placement =
      (fun p : History {e : E // e ∈ R} M × History {e : E // e ∉ R} M =>
        (historyPlacement p.1, historyPlacement p.2)) ∘ sourceHistorySplit R := by
    funext r
    exact split_history_placement R r
  have he : basisEncoding ((C2TensorRegions.split R) ∘ C2D3DistributedField.placement) =
      ((historyEncoder (M := M) (D := {e : E // e ∈ R})) ⊗ₖ
        (historyEncoder (M := M) (D := {e : E // e ∉ R}))) * splitHistoryEncoder R := by
    rw [hf, ← basisEncoding_comp]
    apply congrArg (fun U => U * splitHistoryEncoder (M := M) R)
    ext ⟨k,l⟩ ⟨i,j⟩
    by_cases hk : k = historyPlacement i <;> by_cases hl : l = historyPlacement j <;>
      simp (config := {congrConsts := false}) [basisEncoding,historyEncoder,
        Matrix.kroneckerMap_apply,Prod.mk.injEq,hk,hl]
  simp (config := {congrConsts := false}) only [he, splitHistoryState, Density.encode, splitHistoryEncoder, historyEncoder,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- ALL original regional matrix entries, including every partial occupancy,
are returned by the smaller history carrier and its actual site isometry. -/
theorem full_history_regional_square
    (ρ : Density (C2D3DistributedField.Source (E := E) (P := M))) (R : Finset E) :
    (C2TensorRegions.marginal
      (ρ.encode C2D3DistributedField.siteEncoder C2D3DistributedField.siteEncoder_isometry) R).matrix =
      historyEncoder * (regionalHistoryState ρ R).matrix * (historyEncoder).conjTranspose := by
  change partialTraceRight _ = _
  rw [full_history_split_square]
  exact partialTraceRight_local_isometry
    (historyEncoder (M := M) (D := {e : E // e ∈ R}))
    (historyEncoder (M := M) (D := {e : E // e ∉ R}))
    (historyEncoder_isometry (M := M) (D := {e : E // e ∉ R}))
    (splitHistoryState ρ R).matrix

/-- The complete regional history matrix is itself recoverable. The bridge
does not preserve only occupancies or a diagonal observational surrogate. -/
theorem full_history_regional_recovery
    (ρ : Density (C2D3DistributedField.Source (E := E) (P := M))) (R : Finset E) :
    (historyEncoder).conjTranspose *
      (C2TensorRegions.marginal
        (ρ.encode C2D3DistributedField.siteEncoder C2D3DistributedField.siteEncoder_isometry) R).matrix *
      historyEncoder = (regionalHistoryState ρ R).matrix := by
  rw [full_history_regional_square]
  simp (config := {congrConsts := false}) only [← Matrix.mul_assoc, historyEncoder_isometry, Matrix.one_mul]
  rw [Matrix.mul_assoc, historyEncoder_isometry, Matrix.mul_one, Matrix.one_mul]

def occupancy {D : Type*} (h : History D M) : Fin 3 → Bool := fun k =>
  if k = 0 then h.1.isSome else if k = 1 then h.2.1.isSome else h.2.2.isSome

theorem occupancy_patterns_card : Fintype.card (Fin 3 → Bool) = 8 := by decide

theorem source_history_occupancy_complement (R : Finset E)
    (r : C2D3DistributedField.Source (E := E) (P := M)) :
    occupancy (sourceHistorySplit R r).1 = fun k => !(occupancy (sourceHistorySplit R r).2 k) := by
  funext k
  fin_cases k <;>
    simp (config := {congrConsts := false}) only [occupancy, sourceHistorySplit, sourceHistory, restrictToken, restrictMarker]
  all_goals
    split_ifs <;> simp_all (config := {congrConsts := false})

end FiniteHistory

/-! An actual completed Stinespring ISOMETRY. This does not require the
unavailable generic bounded tensor-map API. Orthogonal sectors earn the norm. -/
section OccupationSplitting
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev Occupation := WithLp 2 (ℂ × F)
abbrev SplitSpace := C2CompletedHilbertTensor.Completed
  (A := ℂ) (B := Occupation (F := F)) (C := Occupation (F := F)) (D := ℂ)

def vacuum : Occupation (F := F) := WithLp.toLp 2 (1, 0)
def occupied (x : F) : Occupation (F := F) := WithLp.toLp 2 (0, x)

def leftOccupation : F →ₗᵢ[ℂ] SplitSpace (F := F) :=
  ({ toFun := fun x => C2CompletedHilbertTensor.pure (1 : ℂ) (occupied x) vacuum (1 : ℂ)
     map_add' := by
       intro x y
       have he : occupied (x+y) = occupied x + occupied y := by
         simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_add]
       rw [he]
       simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
         TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
     map_smul' := by
       intro c x
       have he : occupied (c • x) = c • occupied x := by
         simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_smul]
       rw [he]
       simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
         ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, RingHom.id_apply] } :
    F →ₗ[ℂ] SplitSpace (F := F)).isometryOfInner (by
      intro x y
      simp (config := {congrConsts := false}) [C2CompletedHilbertTensor.pure_inner, occupied, vacuum, WithLp.prod_inner_apply])

def rightOccupation : F →ₗᵢ[ℂ] SplitSpace (F := F) :=
  ({ toFun := fun x => C2CompletedHilbertTensor.pure (1 : ℂ) vacuum (occupied x) (1 : ℂ)
     map_add' := by
       intro x y
       have he : occupied (x+y) = occupied x + occupied y := by
         simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_add]
       rw [he]
       simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
         TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
     map_smul' := by
       intro c x
       have he : occupied (c • x) = c • occupied x := by
         simp (config := {congrConsts := false}) [occupied, ← WithLp.toLp_smul]
       rw [he]
       simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
         ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, RingHom.id_apply] } :
    F →ₗ[ℂ] SplitSpace (F := F)).isometryOfInner (by
      intro x y
      simp (config := {congrConsts := false}) [C2CompletedHilbertTensor.pure_inner, occupied, vacuum, WithLp.prod_inner_apply])

theorem occupation_cross_inner (x y : F) :
    inner ℂ (leftOccupation x) (rightOccupation y) = 0 ∧
      inner ℂ (rightOccupation x) (leftOccupation y) = 0 := by
  constructor <;>
    simp (config := {congrConsts := false}) [leftOccupation, rightOccupation, C2CompletedHilbertTensor.pure_inner,
      occupied, vacuum, WithLp.prod_inner_apply]

def splitOperator (Q : F →L[ℂ] F) : F →L[ℂ] SplitSpace (F := F) :=
  leftOccupation.toContinuousLinearMap.comp Q +
    rightOccupation.toContinuousLinearMap.comp (1 - Q)

theorem splitOperator_inner (Q : F →L[ℂ] F) (hsa : Q.adjoint = Q) (hid : Q.comp Q = Q)
    (x y : F) : inner ℂ (splitOperator Q x) (splitOperator Q y) = inner ℂ x y := by
  have hself (u v : F) : inner ℂ (Q u) v = inner ℂ u (Q v) := by
    simpa (config := {congrConsts := false}) only [hsa] using (ContinuousLinearMap.adjoint_inner_right Q u v).symm
  have hyy : Q (Q y) = Q y := congrArg (fun T : F →L[ℂ] F => T y) hid
  have hlr (u v : F) : inner ℂ (leftOccupation u) (rightOccupation v) = 0 :=
    (occupation_cross_inner u v).1
  have hrl (u v : F) : inner ℂ (rightOccupation u) (leftOccupation v) = 0 :=
    (occupation_cross_inner u v).2
  change inner ℂ (leftOccupation (Q x) + rightOccupation (x-Q x))
    (leftOccupation (Q y) + rightOccupation (y-Q y)) = inner ℂ x y
  simp (config := {congrConsts := false}) only [inner_add_left,inner_add_right,hlr,hrl,
    leftOccupation.inner_map_map,rightOccupation.inner_map_map,add_zero,zero_add]
  simp (config := {congrConsts := false}) only [inner_sub_left, inner_sub_right, hself, hyy]
  ring

def splitIsometry (Q : F →L[ℂ] F) (hsa : Q.adjoint = Q) (hid : Q.comp Q = Q) :
    F →ₗᵢ[ℂ] SplitSpace (F := F) :=
  (splitOperator Q).toLinearMap.isometryOfInner (splitOperator_inner Q hsa hid)

theorem splitOperator_tendsto (Q : ℕ → F →L[ℂ] F) (Q0 : F →L[ℂ] F)
    (hQ : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 (Q0 x))) (x : F) :
    Tendsto (fun n => splitOperator (Q n) x) atTop (𝓝 (splitOperator Q0 x)) := by
  change Tendsto (fun n => leftOccupation (Q n x) + rightOccupation (x - Q n x)) atTop
    (𝓝 (leftOccupation (Q0 x) + rightOccupation (x - Q0 x)))
  exact (leftOccupation.continuous.tendsto _ |>.comp (hQ x)).add
    (rightOccupation.continuous.tendsto _ |>.comp (tendsto_const_nhds.sub (hQ x)))

end OccupationSplitting

open C2KerrCornerAttachment C2KerrNativeCellQuantum C2KerrNativeGlobalMeasure
open C2KerrNativeSampling C2KerrNativeMeasurementLimit C2KerrNativeMixedContinuum
open C2KerrNativeBulkProjection C2KerrNativeTripleInstrument C2KerrNativeMixedMeasurement

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-! Earned zero-label compatibility for actual native bulk ensembles and
EVERY fixed original diagonal select/reject word. No label is deleted. -/
def zeroPosition (n : ℕ) (r : Source P Mat n) : Prop :=
  weight P n r.2.1 = 0 ∨ weight P n r.2.2.1 = 0 ∨ weight P n r.2.2.2 = 0

theorem fieldBulk_selfadjoint : (fieldBulk P Mat).adjoint = fieldBulk P Mat := by
  unfold fieldBulk C2KerrNativeMixedContinuum.tripleCut
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.adjoint_comp, factorCut_adjoint]
  apply pure_ext P Mat
  intro a u v w
  simp (config := {congrConsts := false}) [ContinuousLinearMap.comp_apply, factorCut_pure]

theorem fieldBulk_zero_column (n : ℕ) (r : Source P Mat n) (hr : zeroPosition P Mat n r) :
    fieldBulk P Mat (fieldColumn P Mat n r) = 0 := by
  have ha (i : Sample P n) :
    bulkProjector P (WithLp.toLp 2 (0, lp.single 2 ⟨n,i⟩ (1 : ℂ))) = 0 := by
    change bulkEmbedding P (0 : Bulk P) = 0
    exact map_zero _
  rw [fieldColumn_actual, fieldBulk, C2KerrNativeMixedContinuum.tripleCut_pure]
  rcases hr with hr | hr | hr
  · rw [basis_zero_weight P n r.2.1 hr, ha]
    simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  · rw [basis_zero_weight P n r.2.2.1 hr, ha]
    simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  · rw [basis_zero_weight P n r.2.2.2 hr, ha]
    simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]

theorem sourceAmplitude_zero_label (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (n i : ℕ)
    (r : Source P Mat n) (hr : zeroPosition P Mat n r) : sourceAmplitude P Mat v n i r = 0 := by
  have hsingle : fieldIsometry P Mat n (EuclideanSpace.single r 1) = fieldColumn P Mat n r := by
    change (∑ s : Source P Mat n, (EuclideanSpace.single r (1 : ℂ)) s • fieldColumn P Mat n s) = _
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply]
  have hc : sourceAmplitude P Mat v n i r = inner ℂ (fieldColumn P Mat n r) (v i) := by
    change ((fieldIsometry P Mat n).toContinuousLinearMap.adjoint (v i)) r =
      inner ℂ (fieldColumn P Mat n r) (v i)
    have h := ContinuousLinearMap.adjoint_inner_right
      (fieldIsometry P Mat n).toContinuousLinearMap (EuclideanSpace.single r 1) (v i)
    simpa (config := {congrConsts := false}) only [EuclideanSpace.inner_single_left, map_one, one_mul,
      LinearIsometry.coe_toContinuousLinearMap, hsingle] using h
  rw [hc, ← hbulk i]
  have h := ContinuousLinearMap.adjoint_inner_right (fieldBulk P Mat) (fieldColumn P Mat n r) (v i)
  rw [fieldBulk_selfadjoint P Mat, fieldBulk_zero_column P Mat n r hr, inner_zero_left] at h
  exact h

theorem sourceMatrix_zero_label (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (n N : ℕ)
    (r s : Source P Mat n) (hr : zeroPosition P Mat n r) :
    sourceMatrix P Mat v n N r s = 0 ∧ sourceMatrix P Mat v n N s r = 0 := by
  have hz (i : ℕ) := sourceAmplitude_zero_label P Mat v hbulk n i r hr
  constructor <;> simp (config := {congrConsts := false}) only [sourceMatrix,Matrix.sum_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,hz,zero_mul,mul_zero,star_zero,Finset.sum_const_zero]

theorem sourceWord_preserves_zero_coordinate (n : ℕ) (w : List (Letter P))
    (r : Source P Mat n) (c : EuclideanSpace ℂ (Source P Mat n)) (hc : c r = 0) :
    sourceWord P Mat n w c r = 0 := by
  induction w using List.reverseRecOn with
  | nil => simpa (config := {congrConsts := false}) [sourceWord] using hc
  | @append_singleton w l ih =>
    have he : sourceWord P Mat n (w ++ [l]) =
        (sourceLetter P Mat n l).comp (sourceWord P Mat n w) := by
      unfold sourceWord
      rw [List.foldl_append]
      rfl
    rw [he]
    simp (config := {congrConsts := false}) [sourceLetter, FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply,
      Matrix.mulVec_diagonal, ih]

theorem post_sourceAmplitude_zero_label (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P)) (n i : ℕ)
    (r : Source P Mat n) (hr : zeroPosition P Mat n r) :
    sourceAmplitude P Mat (postInput P Mat v w n) n i r = 0 := by
  rw [post_sourceAmplitude]
  exact sourceWord_preserves_zero_coordinate P Mat n w r _
    (sourceAmplitude_zero_label P Mat v hbulk n i r hr)

theorem postMatrix_zero_label (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P)) (n N : ℕ)
    (r s : Source P Mat n) (hr : zeroPosition P Mat n r) :
    postMatrix P Mat v w n N r s = 0 ∧ postMatrix P Mat v w n N s r = 0 := by
  have hz (i : ℕ) := post_sourceAmplitude_zero_label P Mat v hbulk w n i r hr
  constructor <;> simp (config := {congrConsts := false}) only [postMatrix,sourceMatrix,Matrix.sum_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,hz,zero_mul,mul_zero,star_zero,Finset.sum_const_zero]

theorem normalized_post_source_zero_label (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P)) (n N : ℕ)
    (r s : Source P Mat n) (hr : zeroPosition P Mat n r) :
    normalizedSourceMatrix P Mat (postInput P Mat v w n) n N r s = 0 ∧
      normalizedSourceMatrix P Mat (postInput P Mat v w n) n N s r = 0 := by
  have h := postMatrix_zero_label P Mat v hbulk w n N r s hr
  constructor
  · change ((postMass P Mat v w n N)⁻¹ : ℂ) * postMatrix P Mat v w n N r s = 0
    rw [h.1, mul_zero]
  · change ((postMass P Mat v w n N)⁻¹ : ℂ) * postMatrix P Mat v w n N s r = 0
    rw [h.2, mul_zero]

def literalSourceMask (n : ℕ) (k : Fin 3) (B : Set (Attached P)) :
    EuclideanSpace ℂ (Source P Mat n) →L[ℂ] EuclideanSpace ℂ (Source P Mat n) :=
  FiniteOperator.matrixOperator (Matrix.diagonal (fun r =>
    if site P n (positionAt P Mat k n r) ∈ B then (1 : ℂ) else 0))

theorem literal_physical_mask_agree (n : ℕ) (k : Fin 3)
    (B : C2KerrNativeMeasurementLimit.Region P)
    (c : EuclideanSpace ℂ (Source P Mat n))
    (hz : ∀ r, zeroPosition P Mat n r → c r = 0) :
    literalSourceMask P Mat n k B.val c = sourceLetter P Mat n (k, B, true) c := by
  ext r
  by_cases hp : 0 < (weight P n (positionAt P Mat k n r)).toReal
  · simp (config := {congrConsts := false}) [literalSourceMask, sourceLetter, sourceSelected, hp, FiniteOperator.matrixOperator,
      Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal]
  · have hw : weight P n (positionAt P Mat k n r) = 0 := by
      by_contra hn
      exact hp (ENNReal.toReal_pos hn (weight_lt_top P n _).ne)
    have hr : zeroPosition P Mat n r := by
      fin_cases k <;> simp (config := {congrConsts := false}) only [positionAt] at hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
    simp (config := {congrConsts := false}) [literalSourceMask, sourceLetter, sourceSelected, hp, hz r hr,
      FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal]

/-- The ACTUAL native region multiplier implements literal membership on
the earned native-source support, even after any fixed original word. -/
theorem native_literal_mask_after_word (v : ℕ → K P Mat)
    (hbulk : ∀ i, fieldBulk P Mat (v i) = v i) (w : List (Letter P))
    (n i : ℕ) (k : Fin 3) (B : C2KerrNativeMeasurementLimit.Region P) :
    fieldRegionCut P Mat n k B.val
      (fieldIsometry P Mat n (sourceAmplitude P Mat (postInput P Mat v w n) n i)) =
      fieldIsometry P Mat n (literalSourceMask P Mat n k B.val
        (sourceAmplitude P Mat (postInput P Mat v w n) n i)) := by
  let c := sourceAmplitude P Mat (postInput P Mat v w n) n i
  have hz (r : Source P Mat n) (hr : zeroPosition P Mat n r) : c r = 0 :=
    post_sourceAmplitude_zero_label P Mat v hbulk w n i r hr
  have h := congrArg (fun T => T c) (original_letter_intertwines P Mat n (k, B, true))
  change fieldRegionCut P Mat n k B.val (fieldIsometry P Mat n c) =
    fieldIsometry P Mat n (sourceLetter P Mat n (k, B, true) c) at h
  rw [← literal_physical_mask_agree P Mat n k B c hz] at h
  exact h

/-- The actual native full-source -> ALL-occupancy regional/environment
history square. Source and site label sets are unchanged, including zeros. -/
theorem actual_full_regional_history_square (n : ℕ) (ρ : Density (Source P Mat n))
    (R : Finset (Sample P n)) :
    (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R).matrix =
      historyEncoder * (regionalHistoryState ρ R).matrix * (historyEncoder).conjTranspose ∧
    (historyEncoder).conjTranspose *
      (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R).matrix * historyEncoder =
        (regionalHistoryState ρ R).matrix :=
  ⟨full_history_regional_square ρ R, full_history_regional_recovery ρ R⟩

theorem actual_full_regional_history_nesting (n : ℕ) (ρ : Density (Source P Mat n))
    {R S : Finset (Sample P n)} (h : S ⊆ R) :
    (C2TensorRegions.restrict h
      ((regionalHistoryState ρ R).encode historyEncoder historyEncoder_isometry)).matrix =
      (((regionalHistoryState ρ S).encode historyEncoder historyEncoder_isometry)).matrix := by
  have hR := (actual_full_regional_history_square P Mat n ρ R).1
  have hS := (actual_full_regional_history_square P Mat n ρ S).1
  have eR : (regionalHistoryState ρ R).encode historyEncoder historyEncoder_isometry =
      C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R :=
    C2TensorRegions.density_ext hR.symm
  have eS : (regionalHistoryState ρ S).encode historyEncoder historyEncoder_isometry =
      C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ S :=
    C2TensorRegions.density_ext hS.symm
  rw [eR, eS, C2KerrNativeRegionalQuantumAdapter.regional_restriction]

/-- The actual common regional Fock carrier: one vacancy-or-occupied factor
for EACH distinguishable material species, plus the geometric marker. -/
abbrev MaterialParticle := lp (fun _ : Mat => H P) 2
abbrev RegionalAmbient := C2CompletedHilbertTensor.Completed
  (A := ℂ) (B := Occupation (F := MaterialParticle P Mat))
  (C := Occupation (F := MaterialParticle P Mat)) (D := Occupation (F := H P))
abbrev RegionalEnvironmentAmbient := C2CompletedHilbertTensor.Completed
  (A := ℂ) (B := RegionalAmbient P Mat) (C := RegionalAmbient P Mat) (D := ℂ)

def materialHistoryColumn (n : ℕ) {D : Type*} (j : D ↪ Sample P n)
    (q : Option (Mat × D)) : Occupation (F := MaterialParticle P Mat) :=
  q.elim vacuum (fun ad => occupied (lp.single 2 ad.1 (basis P n (j ad.2))))

def markerHistoryColumn (n : ℕ) {D : Type*} (j : D ↪ Sample P n)
    (q : Option D) : Occupation (F := H P) :=
  q.elim vacuum (fun d => occupied (basis P n (j d)))

theorem materialHistoryColumn_inner (n : ℕ) {D : Type*} [DecidableEq D]
    (j : D ↪ Sample P n) (q r : Option (Mat × D)) :
    inner ℂ (materialHistoryColumn P Mat n j q) (materialHistoryColumn P Mat n j r) =
      if q = r then 1 else 0 := by
  have hb (i k : Sample P n) : inner ℂ (basis P n i) (basis P n k) =
      if i = k then 1 else 0 := orthonormal_iff_ite.mp (basis_orthonormal P n) i k
  cases q with
  | none => cases r <;> simp (config := {congrConsts := false}) [materialHistoryColumn, vacuum, occupied, WithLp.prod_inner_apply]
  | some ad =>
    cases r with
    | none => simp (config := {congrConsts := false}) [materialHistoryColumn, vacuum, occupied, WithLp.prod_inner_apply]
    | some bf =>
      rcases ad with ⟨a, d⟩
      rcases bf with ⟨b, e⟩
      by_cases hab : a = b <;> by_cases hde : d = e <;>
        simp (config := {congrConsts := false}) [materialHistoryColumn, vacuum, occupied, WithLp.prod_inner_apply,
          lp.inner_single_left, lp.single_apply, Pi.single_apply, hb, j.injective.eq_iff,
          Prod.mk.injEq, (basis_orthonormal P n).norm_eq_one, hab, hde]

theorem markerHistoryColumn_inner (n : ℕ) {D : Type*} [DecidableEq D]
    (j : D ↪ Sample P n) (q r : Option D) :
    inner ℂ (markerHistoryColumn P n j q) (markerHistoryColumn P n j r) = if q = r then 1 else 0 := by
  have hb (i k : Sample P n) : inner ℂ (basis P n i) (basis P n k) =
      if i = k then 1 else 0 := orthonormal_iff_ite.mp (basis_orthonormal P n) i k
  cases q with
  | none => cases r <;> simp (config := {congrConsts := false}) [markerHistoryColumn, vacuum, occupied, WithLp.prod_inner_apply]
  | some d =>
    cases r with
    | none => simp (config := {congrConsts := false}) [markerHistoryColumn, vacuum, occupied, WithLp.prod_inner_apply]
    | some e =>
      simp (config := {congrConsts := false}) [markerHistoryColumn, vacuum, occupied, WithLp.prod_inner_apply, hb, j.injective.eq_iff]

def regionalHistoryColumn (n : ℕ) {D : Type*} (j : D ↪ Sample P n) (h : History D Mat) :
    RegionalAmbient P Mat := C2CompletedHilbertTensor.pure (1 : ℂ)
      (materialHistoryColumn P Mat n j h.1) (materialHistoryColumn P Mat n j h.2.1)
      (markerHistoryColumn P n j h.2.2)

theorem regionalHistoryColumn_orthonormal (n : ℕ) {D : Type*} [DecidableEq D]
    (j : D ↪ Sample P n) : Orthonormal ℂ (regionalHistoryColumn P Mat n j) := by
  rw [orthonormal_iff_ite]
  intro h k
  simp (config := {congrConsts := false}) only [regionalHistoryColumn,C2CompletedHilbertTensor.pure_inner,
    RCLike.inner_apply,map_one,mul_one,one_mul]
  rw [materialHistoryColumn_inner,materialHistoryColumn_inner,markerHistoryColumn_inner]
  split_ifs <;> simp_all (config := {congrConsts := false}) [Prod.ext_iff]

def regionalHistoryIsometry (n : ℕ) (R : Finset (Sample P n)) :
    EuclideanSpace ℂ (History {i : Sample P n // i ∈ R} Mat) →ₗᵢ[ℂ] RegionalAmbient P Mat :=
  C2CommonHilbert.synthesisIsometry
    (regionalHistoryColumn P Mat n ⟨Subtype.val, Subtype.val_injective⟩)
    (regionalHistoryColumn_orthonormal P Mat n ⟨Subtype.val, Subtype.val_injective⟩)

def originalRegionalAmbientDensity (n : ℕ) (ρ : Density (Source P Mat n))
    (R : Finset (Sample P n)) : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat :=
  FiniteOperator.lift (regionalHistoryIsometry P Mat n R) (regionalHistoryState ρ R).matrix

def ambientHistoryKernel (n : ℕ) (R : Finset (Sample P n))
    (X : RegionalAmbient P Mat →L[ℂ] RegionalAmbient P Mat) :
    CMatrix (History {i : Sample P n // i ∈ R} Mat) (History {i : Sample P n // i ∈ R} Mat) :=
  fun h k => inner ℂ
    (regionalHistoryIsometry P Mat n R (EuclideanSpace.single h 1))
    (X (regionalHistoryIsometry P Mat n R (EuclideanSpace.single k 1)))

theorem ambientHistoryKernel_return (n : ℕ) (ρ : Density (Source P Mat n))
    (R : Finset (Sample P n)) :
    ambientHistoryKernel P Mat n R (originalRegionalAmbientDensity P Mat n ρ R) =
      (regionalHistoryState ρ R).matrix := by
  ext h k
  exact FiniteOperator.lift_coefficient _ _ h k

/-- Full finite original q_Q is recoverable from the genuine COMMON regional
ambient operator. Every within-sector complex coherence and zero label stays. -/
theorem original_regional_ambient_recovery (n : ℕ) (ρ : Density (Source P Mat n))
    (R : Finset (Sample P n)) :
    (C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R).matrix =
      historyEncoder * ambientHistoryKernel P Mat n R
        (originalRegionalAmbientDensity P Mat n ρ R) * (historyEncoder).conjTranspose := by
  rw [ambientHistoryKernel_return]
  exact (actual_full_regional_history_square P Mat n ρ R).1

theorem original_regional_ambient_faithful (n : ℕ) (ρ σ : Density (Source P Mat n))
    (R : Finset (Sample P n)) :
    originalRegionalAmbientDensity P Mat n ρ R = originalRegionalAmbientDensity P Mat n σ R ↔
      C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n ρ R =
        C2KerrNativeRegionalQuantumAdapter.regionalState P Mat n σ R := by
  constructor
  · intro h
    apply C2TensorRegions.density_ext
    rw [original_regional_ambient_recovery P Mat n ρ R,
      original_regional_ambient_recovery P Mat n σ R, h]
  · intro h
    have hρ := (actual_full_regional_history_square P Mat n ρ R).2
    have hσ := (actual_full_regional_history_square P Mat n σ R).2
    have hk : (regionalHistoryState ρ R).matrix = (regionalHistoryState σ R).matrix := by
      rw [← hρ, ← hσ, h]
    simp (config := {congrConsts := false}) only [originalRegionalAmbientDensity, hk]

abbrev SpatialSplitCarrier := C2CompletedHilbertTensor.Completed
  (A := EuclideanSpace ℂ (Material Mat)) (B := SplitSpace (F := H P))
  (C := SplitSpace (F := H P)) (D := SplitSpace (F := H P))

def nativeSpatialSplit (B : C2KerrNativeMeasurementLimit.Region P) :
    K P Mat →ₗᵢ[ℂ] SpatialSplitCarrier P Mat :=
  C2CompletedHilbertTensor.completedMap (.id)
    (splitIsometry (nativeCut P B.val B.property.1) (nativeCut_adjoint P _ _) (nativeCut_self P _ _))
    (splitIsometry (nativeCut P B.val B.property.1) (nativeCut_adjoint P _ _) (nativeCut_self P _ _))
    (splitIsometry (nativeCut P B.val B.property.1) (nativeCut_adjoint P _ _) (nativeCut_self P _ _))

def stageSpatialSplit (n : ℕ) (B : C2KerrNativeMeasurementLimit.Region P) :
    K P Mat →ₗᵢ[ℂ] SpatialSplitCarrier P Mat :=
  C2CompletedHilbertTensor.completedMap (.id)
    (splitIsometry (regionCut P n B.val) (nativeCut_adjoint P _ _) (nativeCut_self P _ _))
    (splitIsometry (regionCut P n B.val) (nativeCut_adjoint P _ _) (nativeCut_self P _ _))
    (splitIsometry (regionCut P n B.val) (nativeCut_adjoint P _ _) (nativeCut_self P _ _))

theorem native_single_split_tendsto (B : C2KerrNativeMeasurementLimit.Region P) (x : H P) :
    Tendsto (fun n => splitOperator (regionCut P n B.val) x) atTop
      (𝓝 (splitOperator (nativeCut P B.val B.property.1) x)) :=
  splitOperator_tendsto _ _ (native_region_tendsto P B.val B.property.1 B.property.2) x

theorem spatial_split_pure_tendsto (B : C2KerrNativeMeasurementLimit.Region P)
    (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    Tendsto (fun n => stageSpatialSplit P Mat n B (C2CompletedHilbertTensor.pure a u v w)) atTop
      (𝓝 (nativeSpatialSplit P Mat B (C2CompletedHilbertTensor.pure a u v w))) := by
  simp (config := {congrConsts := false}) only [stageSpatialSplit, nativeSpatialSplit, C2CompletedHilbertTensor.completedMap_pure]
  exact C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds
    (native_single_split_tendsto P B u) (native_single_split_tendsto P B v)
    (native_single_split_tendsto P B w)

private theorem closed_strong_zero {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : ℕ → F →L[ℂ] G) (hb : ∀ n y, ‖T n y‖ ≤ 2 * ‖y‖) :
    IsClosed {y | Tendsto (fun n => T n y) atTop (𝓝 0)} := by
  apply isClosed_of_closure_subset
  intro y hy
  change Tendsto (fun n => T n y) atTop (𝓝 (0 : G))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 4) (by positivity)
  have hz' := Metric.tendsto_nhds.mp hz (ε / 2) (by positivity)
  filter_upwards [hz'] with n hn
  rw [dist_zero_right] at hn ⊢
  have he : T n y = T n (y - z) + T n z := by rw [map_sub]; abel
  rw [he]
  have hyz' : ‖y - z‖ < ε / 4 := by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hyz
  exact (norm_add_le _ _).trans_lt (by linarith [hb n (y - z)])

theorem spatial_split_strong_tendsto (B : C2KerrNativeMeasurementLimit.Region P) (x : K P Mat) :
    Tendsto (fun n => stageSpatialSplit P Mat n B x) atTop (𝓝 (nativeSpatialSplit P Mat B x)) := by
  have halg (y : C2CompletedHilbertTensor.Algebraic
      (EuclideanSpace ℂ (Material Mat)) (H P) (H P) (H P)) :
      Tendsto (fun n => stageSpatialSplit P Mat n B (y : K P Mat)) atTop
        (𝓝 (nativeSpatialSplit P Mat B (y : K P Mat))) := by
    induction y using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [UniformSpace.Completion.coe_zero, map_zero]; exact tendsto_const_nhds
    | tmul ab w =>
      induction ab using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero, map_zero]; exact tendsto_const_nhds
      | tmul av v =>
        induction av using TensorProduct.induction_on with
        | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero, map_zero]; exact tendsto_const_nhds
        | tmul a u => exact spatial_split_pure_tendsto P Mat B a u v w
        | add av bv ha hb =>
          simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add] using ha.add hb
      | add ab bb ha hb =>
        simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add] using ha.add hb
    | add y z hy hz => simpa (config := {congrConsts := false}) only [UniformSpace.Completion.coe_add, map_add] using hy.add hz
  have hc : IsClosed {y : K P Mat | Tendsto
      (fun n => stageSpatialSplit P Mat n B y - nativeSpatialSplit P Mat B y) atTop (𝓝 0)} :=
    closed_strong_zero
      (fun n => (stageSpatialSplit P Mat n B).toContinuousLinearMap -
        (nativeSpatialSplit P Mat B).toContinuousLinearMap) (by
          intro n y
          change ‖stageSpatialSplit P Mat n B y - nativeSpatialSplit P Mat B y‖ ≤ 2 * ‖y‖
          exact (norm_sub_le _ _).trans_eq (by
            rw [(stageSpatialSplit P Mat n B).norm_map, (nativeSpatialSplit P Mat B).norm_map]
            ring))
  have hz : Tendsto (fun n => stageSpatialSplit P Mat n B x - nativeSpatialSplit P Mat B x)
      atTop (𝓝 0) := by
    refine UniformSpace.Completion.induction_on x hc ?_
    intro y
    simpa (config := {congrConsts := false}) only [sub_self] using (halg y).sub
      (tendsto_const_nhds (x := nativeSpatialSplit P Mat B (y : K P Mat)))
  exact tendsto_sub_nhds_zero_iff.mp hz

/-- Genuine summable-ensemble convergence of the completed PURIFICATION.
It is not a claim that infinite partial trace is continuous in operator norm. -/
theorem spatial_split_ensemble_return (v : Ensemble (K P Mat))
    (B : C2KerrNativeMeasurementLimit.Region P) :
    Tendsto (fun n => density (fun i => stageSpatialSplit P Mat n B (v.amplitude i))) atTop
      (𝓝 (density (fun i => nativeSpatialSplit P Mat B (v.amplitude i)))) ∧
    (∀ T : SpatialSplitCarrier P Mat →L[ℂ] SpatialSplitCarrier P Mat,
      Tendsto (fun n => born (fun i => stageSpatialSplit P Mat n B (v.amplitude i)) T) atTop
        (𝓝 (born (fun i => nativeSpatialSplit P Mat B (v.amplitude i)) T))) := by
  have hv : Summable (energy (fun i => nativeSpatialSplit P Mat B (v.amplitude i))) := by
    change Summable (fun i : ℕ => ‖nativeSpatialSplit P Mat B (v.amplitude i)‖^2)
    simpa (config := {congrConsts := false}) only [(nativeSpatialSplit P Mat B).norm_map] using
      (show Summable (fun i : ℕ => ‖v.amplitude i‖^2) from v.summable_energy)
  refine ⟨density_tendsto _ hv _ (fun i => spatial_split_strong_tendsto P Mat B (v.amplitude i)) ?_, ?_⟩
  · intro n i
    simpa (config := {congrConsts := false}) only [(stageSpatialSplit P Mat n B).norm_map, (nativeSpatialSplit P Mat B).norm_map] using
      le_refl ‖v.amplitude i‖
  · intro T
    exact born_tendsto _ hv _ (fun i => spatial_split_strong_tendsto P Mat B (v.amplitude i))
      (fun n i => by
        simpa (config := {congrConsts := false}) only [(stageSpatialSplit P Mat n B).norm_map, (nativeSpatialSplit P Mat B).norm_map] using
          le_refl ‖v.amplitude i‖) T

/-- The actual original finite SOURCE approximation, not merely applying a
native multiplier to an unprojected vector. Bulk support is the accepted
native domain; no moving-limit premise is supplied. -/
theorem spatial_split_sampled_tendsto (B : C2KerrNativeMeasurementLimit.Region P)
    (x : K P Mat) (hx : fieldBulk P Mat x = x) :
    Tendsto (fun n => stageSpatialSplit P Mat n B (fieldStage P Mat n x)) atTop
      (𝓝 (nativeSpatialSplit P Mat B x)) := by
  have hs : Tendsto (fun n => fieldStage P Mat n x) atTop (𝓝 x) := by
    simpa (config := {congrConsts := false}) only [hx] using fieldStage_tendsto P Mat x
  have hd : Tendsto (fun n => dist (stageSpatialSplit P Mat n B x)
      (stageSpatialSplit P Mat n B (fieldStage P Mat n x))) atTop (𝓝 0) := by
    have hd0 : Tendsto (fun n => dist x (fieldStage P Mat n x)) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hs).congr (fun n => dist_comm _ _)
    exact hd0.congr (fun n => ((stageSpatialSplit P Mat n B).dist_map x (fieldStage P Mat n x)).symm)
  exact (spatial_split_strong_tendsto P Mat B x).congr_dist hd

/-- Every cofinal ensemble cutoff, with INITIAL summable energy domination.
This is a completed spatial PURIFICATION return, not the unpaid regional
partial-trace limit. It cannot be promoted by operator-norm continuity alone. -/
theorem spatial_split_sampled_ensemble_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => density (cutoff
      (fun i => stageSpatialSplit P Mat n B (fieldStage P Mat n (v.amplitude i))) (N n))) atTop
      (𝓝 (density (fun i => nativeSpatialSplit P Mat B (v.amplitude i)))) ∧
    (∀ T : SpatialSplitCarrier P Mat →L[ℂ] SpatialSplitCarrier P Mat,
      Tendsto (fun n => born (cutoff
        (fun i => stageSpatialSplit P Mat n B (fieldStage P Mat n (v.amplitude i))) (N n)) T) atTop
        (𝓝 (born (fun i => nativeSpatialSplit P Mat B (v.amplitude i)) T))) := by
  have hv : Summable (energy (fun i => nativeSpatialSplit P Mat B (v.amplitude i))) := by
    change Summable (fun i : ℕ => ‖nativeSpatialSplit P Mat B (v.amplitude i)‖^2)
    simpa (config := {congrConsts := false}) only [(nativeSpatialSplit P Mat B).norm_map] using
      (show Summable (fun i : ℕ => ‖v.amplitude i‖^2) from v.summable_energy)
  have hw (i : ℕ) : Tendsto (fun n => cutoff
      (fun j => stageSpatialSplit P Mat n B (fieldStage P Mat n (v.amplitude j))) (N n) i) atTop
      (𝓝 (nativeSpatialSplit P Mat B (v.amplitude i))) :=
    cutoff_tendsto _ _ (fun j => spatial_split_sampled_tendsto P Mat B _ (hbulk j)) N hN i
  have hd (n i : ℕ) : ‖cutoff
      (fun j => stageSpatialSplit P Mat n B (fieldStage P Mat n (v.amplitude j))) (N n) i‖ ≤
      ‖nativeSpatialSplit P Mat B (v.amplitude i)‖ := by
    dsimp only [cutoff]
    split_ifs
    · rw [(stageSpatialSplit P Mat n B).norm_map, (nativeSpatialSplit P Mat B).norm_map]
      exact fieldStage_contractive P Mat n _
    · rw [norm_zero]
      exact norm_nonneg _
  exact ⟨density_tendsto _ hv _ hw hd, fun T => born_tendsto _ hv _ hw hd T⟩

/-! A dimension-free normal-functional error budget. This is the estimate
needed for a future genuine regional/environment reduction, rather than an
invalid inference from purification operator norm to reduced-state continuity. -/
section UniformBorn
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def bornErrorBudget (u z : ℕ → F) : ℝ :=
  ∑' i, (‖u i‖ + ‖z i‖) * ‖u i - z i‖

private theorem single_born_difference (T : F →L[ℂ] F) (x y : F) :
    ‖inner ℂ x (T x) - inner ℂ y (T y)‖ ≤ ‖T‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have he : inner ℂ x (T x) - inner ℂ y (T y) =
      inner ℂ (x - y) (T x) + inner ℂ y (T (x - y)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [he]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (x - y) (T x)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) y (T (x - y))
  have h3 := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg (x - y))
  have h4 := mul_le_mul_of_nonneg_left (T.le_opNorm (x - y)) (norm_nonneg y)
  calc
    _ ≤ ‖inner ℂ (x - y) (T x)‖ + ‖inner ℂ y (T (x - y))‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * (‖T‖ * ‖x‖) + ‖y‖ * (‖T‖ * ‖x - y‖) :=
      add_le_add (h1.trans h3) (h2.trans h4)
    _ = _ := by ring

theorem uniform_born_error_return (z : ℕ → F) (hz : Summable (energy z))
    (u : ℕ → ℕ → F) (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (z i)))
    (hdom : ∀ n i, ‖u n i‖ ≤ ‖z i‖) :
    Tendsto (fun n => bornErrorBudget (u n) z) atTop (𝓝 0) ∧
    ∀ n (T : F →L[ℂ] F), ‖born (u n) T - born z T‖ ≤ ‖T‖ * bornErrorBudget (u n) z := by
  let b := fun n i => (‖u n i‖ + ‖z i‖) * ‖u n i - z i‖
  have hb0 (n i : ℕ) : 0 ≤ b n i := mul_nonneg (by positivity) (norm_nonneg _)
  have hb (n i : ℕ) : b n i ≤ 4 * energy z i := by
    have hsum : ‖u n i‖ + ‖z i‖ ≤ 2 * ‖z i‖ := by linarith [hdom n i]
    have hdiff : ‖u n i - z i‖ ≤ 2 * ‖z i‖ := by
      linarith [norm_sub_le (u n i) (z i), hdom n i]
    calc
      _ ≤ (2 * ‖z i‖) * (2 * ‖z i‖) :=
        mul_le_mul hsum hdiff (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [energy]; ring
  have hbs (n : ℕ) : Summable (b n) := by
    apply (hz.mul_left 4).of_norm_bounded
    intro i
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs, abs_of_nonneg (hb0 n i)] using hb n i
  have ht : Tendsto (fun n => ∑' i, b n i) atTop (𝓝 (∑' _i : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hz.mul_left 4)
    · intro i
      simpa (config := {congrConsts := false}) only [b, sub_self, norm_zero, mul_zero] using
        ((hu i).norm.add (tendsto_const_nhds (x := ‖z i‖))).mul
          (((hu i).sub (tendsto_const_nhds (x := z i))).norm)
    · exact Eventually.of_forall (fun n i => by
        simpa (config := {congrConsts := false}) only [Real.norm_eq_abs, abs_of_nonneg (hb0 n i)] using hb n i)
  refine ⟨by simpa (config := {congrConsts := false}) only [bornErrorBudget, b, tsum_zero] using ht, ?_⟩
  intro n T
  have hus : Summable (energy (u n)) := energy_contractive z hz (u n) (hdom n)
  have hs1 := (born_absolutely_summable (u n) hus T).of_norm
  have hs2 := (born_absolutely_summable z hz T).of_norm
  change ‖(∑' i, inner ℂ (u n i) (T (u n i))) - ∑' i, inner ℂ (z i) (T (z i))‖ ≤ _
  rw [← hs1.tsum_sub hs2]
  simpa (config := {congrConsts := false}) only [bornErrorBudget, b, tsum_mul_left, mul_assoc] using
    tsum_of_norm_bounded ((hbs n).mul_left ‖T‖).hasSum
      (fun i => by simpa (config := {congrConsts := false}) only [b, mul_assoc] using single_born_difference T (u n i) (z i))

end UniformBorn

/-- Uniform over ALL bounded purification tests with their explicit norm,
including moving tests. This remains a purification statement until the
actual full regional/environment reduction intertwiner is constructed. -/
theorem actual_sampled_uniform_born_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (B : C2KerrNativeMeasurementLimit.Region P) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let z := fun i => nativeSpatialSplit P Mat B (v.amplitude i)
    let u := fun n => cutoff
      (fun i => stageSpatialSplit P Mat n B (fieldStage P Mat n (v.amplitude i))) (N n)
    Tendsto (fun n => bornErrorBudget (u n) z) atTop (𝓝 0) ∧
      ∀ n (T : SpatialSplitCarrier P Mat →L[ℂ] SpatialSplitCarrier P Mat),
        ‖born (u n) T - born z T‖ ≤ ‖T‖ * bornErrorBudget (u n) z := by
  dsimp only
  apply uniform_born_error_return
  · change Summable (fun i : ℕ => ‖nativeSpatialSplit P Mat B (v.amplitude i)‖^2)
    simpa (config := {congrConsts := false}) only [(nativeSpatialSplit P Mat B).norm_map] using
      (show Summable (fun i : ℕ => ‖v.amplitude i‖^2) from v.summable_energy)
  · intro i
    exact cutoff_tendsto _ _ (fun j => spatial_split_sampled_tendsto P Mat B _ (hbulk j)) N hN i
  · intro n i
    dsimp only [cutoff]
    split_ifs
    · rw [(stageSpatialSplit P Mat n B).norm_map, (nativeSpatialSplit P Mat B).norm_map]
      exact fieldStage_contractive P Mat n _
    · rw [norm_zero]
      exact norm_nonneg _

end SixBirdsQGGR.Continuum.C2KerrNativeFullRegionalQuantumReturn

attribute [default_instance 100] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
