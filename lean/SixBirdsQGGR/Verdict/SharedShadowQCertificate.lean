import SixBirdsQGGR.Verdict.SharedShadowQNative

/-! The literal quantum-shadow predicate of the shared mediator model.
Both numerical decoders read the declared native menu. The comparison
action reaches a physical preparation of the same model. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQCertificate
open ConcreteSemantics Mediation Packages Process SharedShadowQNative

theorem prepared_target (p : Preparation model) : p.val.target = Parents.basisTarget 1 := by
  have h : (⟨p.val.target, p.val.target_normalized⟩ : {v : Process.Qubit → ℂ // Normalized v}) =
    ⟨Parents.basisTarget 1, Parents.basisTarget_normalized 1⟩ := p.property.2.1
  exact congrArg Subtype.val h

def controlVector (c : Process.Qubit) : ℂ := if c = 0 then 20/29 else 21/29

private theorem point_vector (c s : Process.Qubit) :
    pointVector (layout.symm (c,s)) = if s = 0 then controlVector c else 0 := by
  have h₀ : layout.symm (c,s) = (0 : M) ↔ c=0 ∧ s=0 := by
    rw [← layout.injective.eq_iff, Equiv.apply_symm_apply, show layout (0 : M) = (0,0) by decide]
    exact Prod.ext_iff
  have h₂ : layout.symm (c,s) = (2 : M) ↔ c=1 ∧ s=0 := by
    rw [← layout.injective.eq_iff, Equiv.apply_symm_apply, show layout (2 : M) = (1,0) by decide]
    exact Prod.ext_iff
  simp only [pointVector, h₀, h₂]
  by_cases hc : c=0
  · simp [hc, controlVector]
  · have hi : c=1 := by fin_cases c <;> simp_all
    simp [hi, controlVector]

/-- Exact pure order input obtained by reducing the actual four-level mediator. -/
theorem point_control_matrix :
    (FrozenCarrier.orderControl core rawPoint).matrix =
      Matrix.vecMulVec controlVector (star controlVector) := by
  ext c d
  rw [actual_order_control]
  change (∑ s : Process.Qubit, pointVector (layout.symm (c,s)) *
    star (pointVector (layout.symm (d,s)))) = _
  simp [point_vector, Matrix.vecMulVec_apply]

def pointPreparation : Preparation model := by
  refine ⟨rawPoint, rfl, rfl, trivial, trivial, ?_⟩
  intro _ c
  change 0 < ((FrozenCarrier.orderControl core rawPoint).matrix c c).re
  rw [point_control_matrix]
  fin_cases c <;>
    norm_num [Matrix.vecMulVec_apply, controlVector, Complex.mul_re, Complex.mul_im,
       Complex.div_re, Complex.div_im]

theorem actual_menu_legal : ∀ q ∈ model.menu, match q with
    | .native E => E.PosSemidef ∧ (1-E).PosSemidef
    | .order E => E.PosSemidef ∧ (1-E).PosSemidef := by
  intro q hq
  change q ∈ menu at hq
  rw [menu, List.mem_ofFn] at hq
  obtain ⟨r,rfl⟩ := hq
  have hp := (LocalFrame.projector_positive r).kronecker
    (Matrix.PosSemidef.one : (1 : CMatrix M M).PosSemidef)
  refine ⟨hp, PositivePackage.Frame.complement_positive _ hp ?_⟩
  rw [← Matrix.mul_kronecker_mul, LocalFrame.projector_square, Matrix.one_mul]

theorem actual_admitted (r : Row) : admitted r model := by
  refine ⟨trivial, pointPreparation.property, ?_, ?_⟩
  · intro c U h a b
    exact StarSubalgebra.mem_top
  · intro q hq
    have legal := actual_menu_legal q hq
    cases q <;> exact legal

private theorem menu_length : model.menu.length = 16 := by
  change (List.ofFn (fun r : LocalFrame.Setting =>
    Query.native (T := core) (LocalFrame.projector r ⊗ₖ (1 : CMatrix M M)))).length = _
  exact List.length_ofFn

def slot (r : LocalFrame.Setting) : Fin model.menu.length := Fin.cast menu_length.symm r

theorem slot_query (r : LocalFrame.Setting) :
    model.menu.get (slot r) = .native (LocalFrame.projector r ⊗ₖ (1 : CMatrix M M)) := by
  change (List.ofFn (fun r : LocalFrame.Setting =>
    Query.native (T := core) (LocalFrame.projector r ⊗ₖ (1 : CMatrix M M)))).get (slot r) = _
  rw [List.get_ofFn]
  rfl

def table (j : State model) : Fin model.menu.length → ℝ :=
  fun i => queryValue model (model.menu.get i) j

theorem actual_native_probability (j : State model) (r : LocalFrame.Setting) :
    table j (slot r) = (Matrix.trace (LocalFrame.projector r * partialTraceRight j.val.1)).re := by
  unfold table
  rw [slot_query]
  exact congrArg Complex.re (trace_tensor_identity _ _)

private theorem native_positive (j : State model) : j.val.1.PosSemidef := by
  obtain ⟨p,hp⟩ := j.property
  rw [← hp]
  exact (FrozenCarrier.nativeOutput core p.val).positive

def reconstructMatter (t : Fin model.menu.length → ℝ) : CMatrix Classification.Path Classification.Path :=
  fun i j => ∑ r : LocalFrame.Setting, LocalFrame.dual r i j * (t (slot r) : ℂ)

theorem actual_matter_reconstruction (j : State model) :
    reconstructMatter (table j) = partialTraceRight j.val.1 := by
  have hs := partialTraceRight_positive _ (native_positive j)
  have h (r : LocalFrame.Setting) :
      (table j (slot r) : ℂ) = Matrix.trace (LocalFrame.projector r * partialTraceRight j.val.1) :=
    Complex.ext (actual_native_probability j r)
      (Complex.nonneg_iff.mp (trace_psd_pairing _ _ (LocalFrame.projector_positive r) hs)).2
  ext i k
  simp only [reconstructMatter,h]
  exact PositivePackage.Frame.local_reconstruction _ _ _

theorem actual_conditional_comb (j : State model) :
    (quantum model j).2.1 = branch (Parents.basisTarget 1) := by
  obtain ⟨p,hp⟩ := j.property
  rw [← show actualState model p = j from Subtype.ext hp]
  funext c
  have hw := p.property.2.2.2.2 rfl c
  change 0 < ((FrozenCarrier.orderControl core p.val).matrix c c).re at hw
  have hn : (FrozenCarrier.orderControl core p.val).matrix c c ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hw
    exact (lt_irrefl _) hw
  change conditionalComb (switch p.val.target
    (FrozenCarrier.orderControl core p.val).matrix) c = _
  rw [conditionalComb_switch_nonzero _ p.val.target_normalized _ _ hn, prepared_target p]

def decodeQuantum (t : Fin model.menu.length → ℝ) : QValue :=
  (reconstructMatter t, branch (Parents.basisTarget 1), deltaD model.spectral)

theorem actual_decode_quantum (j : State model) :
    decodeQuantum (table j) = quantum model j :=
  Prod.ext (actual_matter_reconstruction j) (Prod.ext (actual_conditional_comb j).symm rfl)

def comparisonFromQuantum (y : QValue) : Object model :=
  let P := encodedBasisᴴ * y.1 * encodedBasis
  (outputEmbedding * P * outputEmbeddingᴴ,
    switch (Parents.basisTarget 1)
      (fun c d => ∑ s, P (layout.symm (c,s)) (layout.symm (d,s))))

/-- Reconstruction returns the full canonical comparison object, with
the native blocks and the order weights carried by the same mediator. -/
theorem actual_comparison_decoder (j : State model) :
    comparisonFromQuantum (quantum model j) = comparison model j := by
  obtain ⟨p,hp⟩ := j.property
  rw [← show actualState model p = j from Subtype.ext hp, ← actual_reached_comparison]
  unfold comparisonFromQuantum
  rw [actual_quantum_block_decode]
  apply Prod.ext
  · exact (actual_native_matrix (preparePinched p).val
      (show (preparePinched p).val.matter = matter from p.property.1)).symm
  · change switch (Parents.basisTarget 1) _ =
      switch p.val.target (FrozenCarrier.orderControl core (preparePinched p).val).matrix
    rw [prepared_target p]
    congr 1

def decodeGeometry (t : Fin model.menu.length → ℝ) : GValue model :=
  geometryObject model (comparisonFromQuantum (decodeQuantum t))

theorem actual_decode_geometry (j : State model) :
    decodeGeometry (table j) = geometry model j := by
  rw [decodeGeometry, actual_decode_quantum, actual_comparison_decoder]
  exact (comparison_parent_return model j).2

theorem actual_quantum_recognition : RecognizesQuantum model :=
  ⟨decodeQuantum, actual_decode_quantum⟩

theorem actual_geometry_recognition : RecognizesGeometry model :=
  ⟨decodeGeometry, actual_decode_geometry⟩

theorem actual_preparation_return : PreparationReturn model := by
  intro j
  obtain ⟨p,hp⟩ := j.property
  exact ⟨p,Subtype.ext hp⟩

private theorem fixed_mediator_state (p q : Preparation model)
    (h : p.val.mediator = q.val.mediator) : actualState model p = actualState model q := by
  have hm : p.val.matter = q.val.matter :=
    (show p.val.matter = matter from p.property.1).trans
      (show q.val.matter = matter from q.property.1).symm
  have ht := (prepared_target p).trans (prepared_target q).symm
  have same : p.val = q.val := by
    rcases p with ⟨⟨pm,pM,pt,ph⟩,_⟩
    rcases q with ⟨⟨qm,qM,qt,qh⟩,_⟩
    dsimp only at hm h ht ⊢
    subst qm qM qt
    rfl
  exact congrArg (actualState model) (Subtype.ext same)

theorem actual_formedA_unique (j k : State model) (hj : j ∈ formedA model) (hk : k ∈ formedA model) :
    j=k := by
  obtain ⟨p,hp,rfl⟩ := hj
  obtain ⟨q,hq,rfl⟩ := hk
  exact fixed_mediator_state p q (hp.trans hq.symm)

theorem actual_formedA_inhabited : ∃ j, j ∈ formedA model :=
  ⟨actualState model (preparePinched pointPreparation),
    preparePinched pointPreparation,rfl,rfl⟩

theorem actual_formedB_empty (j : State model) : j ∉ formedB model := by
  rintro ⟨p,_,hp,_,_⟩
  change p.val.target = Parents.basisTarget 0 at hp
  have impossible := congrFun (hp.symm.trans (prepared_target p)) (0 : Process.Qubit)
  norm_num [Parents.basisTarget] at impossible

def liftA (x : Set.range (quantum model)) : State model :=
  if h : ∃ j ∈ formedA model, quantum model j=x.val
  then Classical.choose h else Classical.choose x.property

def liftB (x : Set.range (geometry model)) : State model := Classical.choose x.property
def liftR (x : Set.range (represented model)) : State model := Classical.choose x.property

private theorem liftA_section (x : Set.range (quantum model)) : quantum model (liftA x) = x.val := by
  unfold liftA
  split
  · rename_i h
    exact (Classical.choose_spec h).2
  · exact Classical.choose_spec x.property

private theorem liftA_fixes (j : State model) (h : j ∈ formedA model) :
    liftA ⟨quantum model j,j,rfl⟩ = j := by
  have reachable : ∃ k ∈ formedA model, quantum model k = quantum model j := ⟨j,h,rfl⟩
  change (if hr : ∃ k ∈ formedA model, quantum model k = quantum model j
    then Classical.choose hr else _) = j
  rw [dif_pos reachable]
  exact actual_formedA_unique _ j (Classical.choose_spec reachable).1 h

private def prepare (j : State model) : Preparation model := Classical.choose j.property

private theorem prepare_returns (j : State model) : actualState model (prepare j) = j :=
  Subtype.ext (Classical.choose_spec j.property)

def compareStep (j : State model) : State model := actualState model (preparePinched (prepare j))

theorem actual_comparison_step (j : State model) :
    represented model (compareStep j) = dephaseObject model (represented model j) := by
  change (actualState model (preparePinched (prepare j))).val = comparison model j
  rw [actual_reached_comparison, prepare_returns]

def package : Package model where
  laws := {
    qU := represented model
    interpretA := id
    observeA := quantum model
    interpretB := id
    observeB := geometry model
    πA := quantumObject model
    πB := geometryObject model
    routeUA := dephaseObject model
    routeUB := dephaseObject model
    routeA := id
    routeB := id
    claimA := Sum.inl
    claimB := Sum.inr
    statusA := quantumAnswer
    statusB := geometryAnswer model
    statusU := claimAnswer model
    translateA := fun f => f ∘ quantum model
    translateB := fun f => f ∘ geometry model
    parentFormed := (∀ j∈formedA model,liftA ⟨quantum model j,j,rfl⟩=j) ∧
      (∀ j∈formedB model,liftB ⟨geometry model j,j,rfl⟩=j)
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim model) ∧
      Function.Injective (Sum.inr : GeometryQuestion model → Claim model) ∧
      (∀ a b,(Sum.inl a : Claim model)≠Sum.inr b)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action _ := compareStep
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Fixed 00 matter and target 1; shared order and bus; positive sector weights"
  auditEntries := [6909,6910]

private theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact actual_comparison_step

private theorem package_sections : package.Sections :=
  ⟨liftA_section, fun x => Classical.choose_spec x.property, fun x => Classical.choose_spec x.property⟩

private theorem package_ER (j : State model) : package.ER j=j :=
  Subtype.ext (package_sections.2.2 ⟨represented model j,j,rfl⟩)

private theorem package_formed : package.Formed :=
  ⟨liftA_fixes, fun j h => (actual_formedB_empty j h).elim, fun j _ => package_ER j⟩

private theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨⟨liftA_fixes, fun j h => (actual_formedB_empty j h).elim⟩,
      ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
      ⟨fun _ => rfl,fun _ => rfl⟩,
      ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
  exact fun _ j => comparison_parent_return model j

private theorem package_declared : package.Declared := by
  change ("Fixed 00 matter and target 1; shared order and bus; positive sector weights" : String) ≠ "" ∧
    ([6909,6910] : List ℕ) ≠ []
  decide

theorem actual_base_lawful : BaseLawful model package := by
  refine ⟨package_matching, package_sections, package_formed, package_exact,
    ⟨fun j => (actual_comparison_step j).symm, fun j => (actual_comparison_step j).symm⟩,
    package_declared, ?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

/-- The full literal certificate on this concrete same-mediator model.
The row-specific positive observations are a separate compatibility test. -/
theorem actual_shadowQ : ShadowQPredicate model :=
  ⟨actual_geometry_factors, ⟨package,actual_base_lawful⟩, actual_dynamics_through_quantum,
    actual_quantum_recognition, actual_geometry_recognition, actual_preparation_return⟩

end SixBirdsQGGR.Verdict.SharedShadowQCertificate
