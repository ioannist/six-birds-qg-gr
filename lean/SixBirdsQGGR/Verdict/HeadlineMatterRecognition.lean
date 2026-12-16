import SixBirdsQGGR.Verdict.HeadlineSharedAuditControl

/-! Recognition for the actual shared-source headline with the entire order
assay and fifteen of its original native matter settings. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1000
open scoped Classical Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineMatterRecognition
open ConcreteSemantics Process

private abbrev full := OriginalTOPlusCore.model
private abbrev Frame := LocalFrame.Setting
private abbrev Matter := LocalFrame.Local

def keep (i : Fin 15) : Frame := (3 : Frame).succAbove i

def nativeQuery (i : Frame) : Query full.core :=
  .native (LocalFrame.projector i ⊗ₖ (1 : CMatrix Qubit Qubit))

def menu : List (Query full.core) :=
  List.ofFn (fun i : Fin 15 => nativeQuery (keep i)) ++
    HeadlineSharedAuditControl.originalProgram.map Prod.fst

def model : Model := Closure.withInterface full full.domain menu

private def localProb (M : CMatrix Matter Matter) (i : Frame) : ℝ :=
  (Matrix.trace (LocalFrame.projector i * M)).re

private theorem basis_partition :
    LocalFrame.projector 0 + LocalFrame.projector 1 +
      LocalFrame.projector 2 + LocalFrame.projector 3 = (1 : CMatrix Matter Matter) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [LocalFrame.projector, LocalFrame.vector, LocalFrame.weight, LocalFrame.coordinate,
      Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, Pi.star_apply]

private theorem population_sum (M : CMatrix Matter Matter) (hM : Matrix.trace M = 1) :
    localProb M 0 + localProb M 1 + localProb M 2 + localProb M 3 = 1 := by
  have h := congrArg (fun P : CMatrix Matter Matter => (Matrix.trace (P * M)).re) basis_partition
  simpa only [localProb, Matrix.add_mul, Matrix.trace_add, Complex.add_re, Matrix.one_mul,
    hM, Complex.one_re] using h

/-- The omitted fourth population is supplied by physical trace-one
normalization. The other fifteen original effects distinguish all states. -/
theorem fifteen_matter_settings_faithful (A B : Density Matter)
    (h : ∀ i : Fin 15, localProb A.matrix (keep i) = localProb B.matrix (keep i)) :
    A.matrix = B.matrix := by
  apply PositivePackage.Frame.trace_real_faithful _ _ A.positive B.positive
  suffices all : ∀ i : Frame, localProb A.matrix i = localProb B.matrix i by exact all
  have retained (i : Frame) (hi : i ≠ 3) : localProb A.matrix i = localProb B.matrix i := by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
    simpa only [keep, hj] using h j
  intro i
  by_cases hi : i = 3
  · subst i
    linarith only [population_sum _ A.trace_one, population_sum _ B.trace_one,
      retained 0 (by decide), retained 1 (by decide), retained 2 (by decide)]
  · exact retained i hi

private def table (j : State model) (i : Fin model.menu.length) : ℝ :=
  queryValue model (model.menu.get i) j

private theorem equal_query (j k : State model) (h : table j = table k)
    (q : Query full.core) (hq : q ∈ menu) : queryValue model q j = queryValue model q k := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
  rw [← hi]
  exact congrFun h i

private theorem order_query_mem (r : ProductFrame.Settings) :
    Query.order (T := full.core) (ProductFrame.primal r) ∈ menu := by
  rw [menu]
  apply List.mem_append_right
  change Query.order (T := full.core) (ProductFrame.primal r) ∈
    HeadlineSharedAuditControl.originalProgram.map Prod.fst
  unfold HeadlineSharedAuditControl.originalProgram OriginalTOPlusCore.assay PositivePackage.Frame.assay
  simp only [List.map_map, Function.comp_def, List.mem_map]
  refine ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  rw [OriginalTOPlusCore.menu_get, PositivePackage.Frame.slot_query]
  rfl

private theorem reached_positive (j : State model) : j.val.1.PosSemidef ∧ j.val.2.PosSemidef :=
  PositivePackage.Frame.state_positive (OriginalTOPlusCore.stateEquiv j)

private theorem reached_trace (j : State model) : Matrix.trace j.val.1 = 1 := by
  obtain ⟨p, hp⟩ := j.property
  rw [← hp]
  exact (FrozenCarrier.nativeOutput full.core p.val).trace_one

private def matter (j : State model) : Density Matter :=
  ⟨partialTraceRight j.val.1, partialTraceRight_positive _ (reached_positive j).1,
    (trace_partialTraceRight _).trans (reached_trace j)⟩

theorem exact_matter_and_order (j k : State model) (h : table j = table k) :
    partialTraceRight j.val.1 = partialTraceRight k.val.1 ∧ j.val.2 = k.val.2 := by
  constructor
  · apply fifteen_matter_settings_faithful (matter j) (matter k)
    intro i
    have hm : nativeQuery (keep i) ∈ menu := by
      rw [menu]
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa only [nativeQuery, queryValue, trace_tensor_identity, matter, localProb] using
      equal_query j k h _ hm
  · apply (TomographyFaithful.selected_real_iff _ _ (reached_positive j).2 (reached_positive k).2).mp
    intro r
    have hr := equal_query j k h _ (order_query_mem r)
    change (Matrix.trace (ProductFrame.primal r * j.val.2)).re / 4 =
      (Matrix.trace (ProductFrame.primal r * k.val.2)).re / 4 at hr
    rw [MeasurementReturn.selected_return, MeasurementReturn.selected_return]
    norm_num at hr ⊢
    linarith only [hr]

theorem quantum_recognition : RecognizesQuantum model := by
  refine ⟨fun t => if h : ∃ j : State model, table j = t then
    quantum model (Classical.choose h) else 0, ?_⟩
  intro j
  change (if h : ∃ k : State model, table k = table j then
    quantum model (Classical.choose h) else 0) = quantum model j
  let present : ∃ k : State model, table k = table j := ⟨j,rfl⟩
  rw [dif_pos present]
  obtain ⟨hm, ho⟩ := exact_matter_and_order _ j (Classical.choose_spec present)
  exact Prod.ext hm (Prod.ext (congrArg conditionalComb ho) rfl)

end SixBirdsQGGR.Verdict.HeadlineMatterRecognition
