import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Mediation.ProcessEmbedding
import SixBirdsQGGR.Process.ParentFormed
import SixBirdsQGGR.Process.WitnessControls

/-! P6145 SOURCE ONLY. Actual four-operation entangling/restoring native bus,
its corrected classical-order range return, and a target-facing obstruction
in the current geometry-formed face. This is not a positive physical row:
Newton/generator/Zych/Bell/assay/payment/recognition are not asserted fields.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.PositiveBusBridge
open Process Mediation Packages ConcreteSemantics FixedMediatorWords
open FixedMediatorWords.RetainedQubitFamilies

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 2) Process.Qubit where
  lab c := if c=0 then .a else .b
  operation c := if c=0 then ControlledSchur.controlled zSwitch
    else ControlledSchur.controlled xSwitch
  unitary c := by
    split_ifs
    · exact ControlledSchur.controlled_isometry _ zSwitch_valid
    · exact ControlledSchur.controlled_isometry _ xSwitch_valid

def letter (c : Fin 2) : Letter Process.Qubit := if c=0 then .ag zSwitch else .bg xSwitch
def word : List (Fin 2) := [0,1,0,1]
def cz : CMatrix Classification.Path Classification.Path := Matrix.diagonal phaseSign

theorem letter_dictionary (c : Fin 2) : ProcessEmbedding.globalOperation alphabet c=gate (letter c) := by
  fin_cases c <;> rfl

theorem circuit_dictionary (w : List (Fin 2)) :
    ProcessEmbedding.circuit alphabet w=wordMatrix (w.map letter) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change ProcessEmbedding.circuit alphabet w*ProcessEmbedding.globalOperation alphabet c=
      wordMatrix (w.map letter)*gate (letter c)
    rw [ih,letter_dictionary]

theorem exact_accepted_word : word.map letter=phaseWord := rfl

theorem controlled_phase_tensor : ControlledSchur.controlled phaseBranch=
    cz ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) := by
  ext ⟨x,g⟩ ⟨y,h⟩
  by_cases hxy : x=y
  · subst y
    simp [ControlledSchur.controlled,phaseBranch,ControlledSchur.phased,cz,
      Matrix.diagonal_apply,Matrix.kroneckerMap_apply]
  · simp [ControlledSchur.controlled,phaseBranch,ControlledSchur.phased,cz,
      Matrix.diagonal_apply,Matrix.kroneckerMap_apply,hxy]

/-- Exact FULL operator equality; not merely one path density or a Born table. -/
theorem actual_bus_operator : ProcessEmbedding.circuit alphabet word=
    cz ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) := by
  rw [circuit_dictionary,exact_accepted_word,word_dictionary,phaseWord_table,
    controlled_phase_tensor]

theorem cz_isometry : IsEncoding cz := by
  change czᴴ*cz=1
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [cz,phaseSign,Matrix.diagonal_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

/-- Same M is restored on ALL complex product matrices, without positivity. -/
theorem all_complex_product_return (R : CMatrix Classification.Path Classification.Path) (S : CMatrix Process.Qubit Process.Qubit) :
    ProcessEmbedding.circuit alphabet word*(R ⊗ₖ S)*
      (ProcessEmbedding.circuit alphabet word)ᴴ=(cz*R*czᴴ) ⊗ₖ S := by
  rw [actual_bus_operator,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

/-- The displayed physical circuit is local and legal, with original product
input entanglement and exact restoration independent of the M density. -/
theorem actual_entangling_core (sigma : Density Process.Qubit) :
    Classification.SeparableMatrix Classification.productInput.matrix ∧
    ¬ Classification.SeparableMatrix (cz*Classification.productInput.matrix*czᴴ) := by
  refine ⟨Classification.productInput_separable,?_⟩
  have h := phase_output_not_separable sigma
  have he : (phaseOutput sigma).matrix=cz*Classification.productInput.matrix*czᴴ := by
    rw [phase_output_matrix]
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [cz,phaseSign,Classification.productInput_matrix,Matrix.diagonal_apply,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  exact he ▸ h

def layout : Fin 2 ≃ Process.Qubit × Fin 1 where
  toFun i := (i,0)
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨i,j⟩; have h : j=0 := Subsingleton.elim _ _; subst j; rfl

def core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,2,alphabet,word,none,.shared 1 layout,.quantum⟩
def halfMediator : Density Process.Qubit := Parents.diagonalMix (1/2) (by norm_num) (by norm_num)
def identityPrimitive : LocalPrimitive := ⟨1,by simp [IsEncoding]⟩
/-- Raw auxiliary fields make a literal frozen Model for the package test.
They do not assert gravitational source hypotheses or positive observations. -/
def temporal : TemporalSource where
  a1 := identityPrimitive
  b1 := identityPrimitive
  a2 := identityPrimitive
  b2 := identityPrimitive
  operation := 1
  legal := by simp [IsEncoding]
  events _ _ := (0,fun _ => 0)
  choiceX _ := 1/2
  choiceY _ := 1/2
  jointChoices _ _ := 1/4
  jointChoicesGivenSource _ _ _ := 1/4
  localizationRadius _ _ := 0

def preparation (rho : Density Classification.Path) (psi : Process.Qubit → ℂ) (hpsi : Normalized psi)
    (sigma : Density Process.Qubit) : FrozenCarrier.Preparation core := ⟨rho,sigma,psi,hpsi⟩
def model : Model where
  core := core
  point := preparation Classification.productInput WitnessModel.target
    WitnessModel.target_normalized WitnessModel.control
  domain := ⟨none,none,none,true⟩
  referenceMediator := halfMediator
  temporal := temporal
  temporalWord := []
  force := ⟨0,1,1,1,fun _ => 0,1⟩
  spectral := ⟨.otherNoise,1,1,0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := 0
  gravityCode _ := false
  duration _ := 0
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 32768

theorem native_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).matrix=
      (cz*p.matter.matrix*czᴴ) ⊗ₖ p.mediator.matrix :=
  all_complex_product_return _ _

theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1, p.mediator.matrix i j)=p.mediator.matrix i j
  simp

theorem allowed_iff (p : FrozenCarrier.Preparation core) : allowed model p ↔
    ∀ c, 0<(p.mediator.matrix c c).re := by
  change (True ∧ True ∧ True ∧ True ∧ (true=true → ∀ c,
    0 < ((FrozenCarrier.orderControl core {model.point with mediator := p.mediator}).matrix c c).re)) ↔ _
  rw [control_matrix]
  simp only [true_and,true_implies] <;> rfl

theorem native_matter (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).marginalRight.matrix=cz*p.matter.matrix*czᴴ := by
  change partialTraceRight (FrozenCarrier.nativeOutput core p).matrix=_
  rw [native_matrix]
  ext i j
  simp only [partialTraceRight,Matrix.kroneckerMap_apply,← Finset.mul_sum]
  rw [show (∑ b, p.mediator.matrix b b)=1 from p.mediator.trace_one,mul_one]

theorem native_mediator (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.mediatorOutput core p).matrix=p.mediator.matrix := by
  change partialTraceRight ((FrozenCarrier.nativeOutput core p).matrix.submatrix
    (Equiv.prodComm Classification.Path Process.Qubit).symm (Equiv.prodComm Classification.Path Process.Qubit).symm)=_
  rw [native_matrix]
  ext i j
  change (∑ b : Classification.Path, (cz*p.matter.matrix*czᴴ) b b*p.mediator.matrix i j)=p.mediator.matrix i j
  rw [← Finset.sum_mul,
    show (∑ b : Classification.Path, (cz*p.matter.matrix*czᴴ) b b)=1 from
      (p.matter.encode cz cz_isometry).trace_one,one_mul]

theorem quantum_parent_noninterference (p q : Preparation model)
    (hrho : p.val.matter=q.val.matter) (hpsi : p.val.target=q.val.target) :
    FrozenCarrier.quantumParent core p.val=FrozenCarrier.quantumParent core q.val := by
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core p.val).marginalRight.matrix=
      (FrozenCarrier.nativeOutput core q.val).marginalRight.matrix
    rw [native_matter,native_matter,hrho]
  · change conditionalComb (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)=
      conditionalComb (switch q.val.target (FrozenCarrier.orderControl core q.val).matrix)
    rw [control_matrix,control_matrix]
    funext c
    have hp : p.val.mediator.matrix c c≠0 := by
      intro hz; have hs := (allowed_iff p.val).mp p.property c
      rw [hz] at hs; exact (lt_irrefl 0) hs
    have hq : q.val.mediator.matrix c c≠0 := by
      intro hz; have hs := (allowed_iff q.val).mp q.property c
      rw [hz] at hs; exact (lt_irrefl 0) hs
    rw [conditionalComb_switch_nonzero _ p.val.target_normalized _ c hp,
      conditionalComb_switch_nonzero _ q.val.target_normalized _ c hq,hpsi]

theorem geometry_parent_noninterference (p q : FrozenCarrier.Preparation core)
    (hM : p.mediator=q.mediator) :
    FrozenCarrier.geometryParent.{0} core p=FrozenCarrier.geometryParent.{0} core q := by
  apply Prod.ext
  · change Sum.inl (fun i => ((FrozenCarrier.mediatorOutput core p).matrix i i).re)=
      Sum.inl (fun i => ((FrozenCarrier.mediatorOutput core q).matrix i i).re)
    rw [native_mediator,native_mediator,hM]
  · funext c
    change sectorWeight (switch p.target (FrozenCarrier.orderControl core p).matrix) c=
      sectorWeight (switch q.target (FrozenCarrier.orderControl core q).matrix) c
    rw [sectorWeight_switch _ p.target_normalized,sectorWeight_switch _ q.target_normalized,
      control_matrix,control_matrix,hM]

theorem pinched_native (p : FrozenCarrier.Preparation core) :
    nativeOrderPinch model (FrozenCarrier.nativeOutput core p).matrix=
      (cz*p.matter.matrix*czᴴ) ⊗ₖ diagonalControl p.mediator.matrix := by
  rw [native_matrix]
  ext ⟨a,g⟩ ⟨b,h⟩
  rw [nativeOrderPinch_entry]
  change (if g=h then (cz*p.matter.matrix*czᴴ) a b*p.mediator.matrix g h else 0)=_
  by_cases he : g=h
  · subst h; simp [diagonalControl,Matrix.kroneckerMap_apply]
  · simp [he,diagonalControl,Matrix.kroneckerMap_apply,Matrix.diagonal_apply]

def dephasedPreparation (p : Preparation model) : Preparation model :=
  ⟨{p.val with mediator := diagonalDensity p.val.mediator},(allowed_iff _).mpr
    (fun c => by
      change 0 < (Matrix.diagonal (fun i => p.val.mediator.matrix i i) c c).re
      rw [Matrix.diagonal_apply_eq]
      exact (allowed_iff p.val).mp p.property c)⟩

theorem actual_coupled_range_return (p : Preparation model) :
    FrozenCarrier.jointReadout core (dephasedPreparation p).val=
      dephaseObject model (FrozenCarrier.jointReadout core p.val) := by
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core (dephasedPreparation p).val).matrix=
      nativeOrderPinch model (FrozenCarrier.nativeOutput core p.val).matrix
    rw [native_matrix,pinched_native]
    rfl
  · change switch p.val.target (FrozenCarrier.orderControl core (dephasedPreparation p).val).matrix=
      dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)
    rw [control_matrix,control_matrix,dephase_switch]
    rfl

def action (j : State model) : State model :=
  actualState model (dephasedPreparation (Classical.choose j.property))
theorem actual_coupled_action (j : State model) :
    represented model (action j)=dephaseObject model (represented model j) := by
  have hp : FrozenCarrier.jointReadout core (Classical.choose j.property).val=j.val :=
    Classical.choose_spec j.property
  change FrozenCarrier.jointReadout core (dephasedPreparation (Classical.choose j.property)).val=_
  rw [actual_coupled_range_return,hp]
  rfl

/-! Historical exact P6142 face, retained as a VERSIONED countercontrol.
Its three necessary Matching/Formed clauses below do not change meaning when
ROOT adopts the corrected main. The direct old BaseLawful wrapper is separate.
-/
def preRepairGeometryFace (m : Model) : Set (State m) := {j | ∃ p : Preparation m,
  p.val.matter=(FrozenCarrier.referencePreparation m.core).matter ∧
  p.val.target=(FrozenCarrier.referencePreparation m.core).target ∧ actualState m p=j}

def referencePreparation (sigma : Density Process.Qubit) : FrozenCarrier.Preparation core :=
  {FrozenCarrier.referencePreparation core with mediator := sigma}
def plusPreparation : Preparation model :=
  ⟨referencePreparation WitnessModel.control,(allowed_iff _).mpr
    (fun c => by
      change 0 < (WitnessModel.control.matrix c c).re
      rw [WitnessModel.control_entry]
      norm_num)⟩
def diagonalPreparation : Preparation model :=
  ⟨referencePreparation (diagonalDensity WitnessModel.control),(allowed_iff _).mpr
    (fun c => by
      change 0 < (Matrix.diagonal (fun i => WitnessModel.control.matrix i i) c c).re
      rw [Matrix.diagonal_apply_eq,WitnessModel.control_entry]
      norm_num)⟩
def plusState : State model := actualState model plusPreparation
def diagonalState : State model := actualState model diagonalPreparation

theorem plus_in_current_geometry_face : plusState∈preRepairGeometryFace model :=
  ⟨plusPreparation,rfl,rfl,rfl⟩
theorem diagonal_in_current_geometry_face : diagonalState∈preRepairGeometryFace model :=
  ⟨diagonalPreparation,rfl,rfl,rfl⟩

theorem actual_geometry_equal : geometry model plusState=geometry model diagonalState := by
  apply Prod.ext
  · change Sum.inl (fun i => ((FrozenCarrier.mediatorOutput core plusPreparation.val).matrix i i).re)=
      Sum.inl (fun i => ((FrozenCarrier.mediatorOutput core diagonalPreparation.val).matrix i i).re)
    rw [native_mediator,native_mediator]
    apply congrArg Sum.inl
    funext i
    change (WitnessModel.control.matrix i i).re=
      (Matrix.diagonal (fun k => WitnessModel.control.matrix k k) i i).re
    rw [Matrix.diagonal_apply_eq]
  · apply Prod.ext
    · funext c
      change sectorWeight (switch plusPreparation.val.target
        (FrozenCarrier.orderControl core plusPreparation.val).matrix) c=
          sectorWeight (switch diagonalPreparation.val.target
            (FrozenCarrier.orderControl core diagonalPreparation.val).matrix) c
      rw [sectorWeight_switch _ plusPreparation.val.target_normalized,
        sectorWeight_switch _ diagonalPreparation.val.target_normalized,control_matrix,control_matrix]
      change WitnessModel.control.matrix c c=Matrix.diagonal (fun k => WitnessModel.control.matrix k k) c c
      rw [Matrix.diagonal_apply_eq]
    · rfl

theorem actual_states_different : plusState≠diagonalState := by
  intro h
  have hp := congrArg (fun j : State model => j.val.2) h
  change switch (Parents.basisTarget 0) (FrozenCarrier.orderControl core plusPreparation.val).matrix=
    switch (Parents.basisTarget 0) (FrozenCarrier.orderControl core diagonalPreparation.val).matrix at hp
  rw [control_matrix,control_matrix] at hp
  have hM := switch_injective _ (Parents.basisTarget_normalized 0) hp
  have he := congrArg (fun X : CMatrix Process.Qubit Process.Qubit => X 0 1) hM
  change WitnessModel.control.matrix 0 1=
    Matrix.diagonal (fun i => WitnessModel.control.matrix i i) 0 1 at he
  rw [Matrix.diagonal_apply_ne _ (by decide),WitnessModel.control_entry] at he
  norm_num at he

/-- Formed reconstructions are functions of the original parent value. The
premises are used only to derive an impossibility, never as a witness input. -/
theorem pre_repair_geometry_injective (d : Package model)
    (hIB : d.laws.interpretB=id) (hOB : d.laws.observeB=geometry model)
    (hFB : d.formedB=preRepairGeometryFace model) (hf : d.Formed) (j k : State model)
    (hj : j∈preRepairGeometryFace model) (hk : k∈preRepairGeometryFace model)
    (he : geometry model j=geometry model k) : j=k := by
  have hq : d.qB j=d.qB k := by
    change d.laws.observeB (d.laws.interpretB j)=d.laws.observeB (d.laws.interpretB k)
    rw [hIB,hOB]
    exact he
  have hEB : d.EB j=d.EB k := congrArg d.liftB (Subtype.ext hq)
  rw [hf.2.1 j (hFB.symm ▸ hj),hf.2.1 k (hFB.symm ▸ hk)] at hEB
  exact hEB

/-- Every PRE-repair BaseLawful package would satisfy these exact three
Matching clauses and Formed. Their conjunction is impossible on THIS regime.
The direct old BaseLawful corollary is versioned in PRE_REPAIR_ONLY.lean. -/
theorem no_pre_repair_geometry_package (d : Package model) :
    ¬ (d.laws.interpretB=id ∧ d.laws.observeB=geometry model ∧
      d.formedB=preRepairGeometryFace model ∧ d.Formed) := by
  intro h
  exact actual_states_different (pre_repair_geometry_injective d h.1 h.2.1 h.2.2.1 h.2.2.2
    plusState diagonalState plus_in_current_geometry_face diagonal_in_current_geometry_face
    actual_geometry_equal)

/-! Minimal geometry-face candidate. This changes designated canonical formed
objects only. Every coherent M remains in the SAME Model/Preparation/State. -/
def canonicalGeometryFace (m : Model) : Set (State m) := {j | ∃ p : Preparation m,
  p.val.matter=(FrozenCarrier.referencePreparation m.core).matter ∧
  p.val.target=(FrozenCarrier.referencePreparation m.core).target ∧
  (∀ i k, i≠k → p.val.mediator.matrix i k=0) ∧ actualState m p=j}

theorem joint_return (p : FrozenCarrier.Preparation core) : FrozenCarrier.jointReadout core p=
    ((cz*p.matter.matrix*czᴴ) ⊗ₖ p.mediator.matrix,switch p.target p.mediator.matrix) :=
  Prod.ext (native_matrix p) (congrArg (switch p.target) (control_matrix p))

def canonicalPreparation (d : Parents.Data) : Preparation model :=
  ⟨referencePreparation (diagonalDensity d.control),(allowed_iff _).mpr (fun c => by
    have hp := (Complex.pos_iff.mp ((density_nonzero_iff_positive d.control c).mp (d.nonzero c))).1
    change 0 < (Matrix.diagonal (fun i => d.control.matrix i i) c c).re
    rw [Matrix.diagonal_apply_eq]
    exact hp)⟩
def canonicalState (d : Parents.Data) : State model := actualState model (canonicalPreparation d)

theorem canonical_state_in_face (d : Parents.Data) : canonicalState d∈canonicalGeometryFace model := by
  refine ⟨canonicalPreparation d,rfl,rfl,?_,rfl⟩
  intro i k hik
  change Matrix.diagonal (fun i => d.control.matrix i i) i k=0
  exact Matrix.diagonal_apply_ne _ hik

/-- EXACT accepted geometryReset, including the original fixed basis target
and actual diagonalDensity control. Native matter is carried separately. -/
theorem original_geometryReset_return (d : Parents.Data) :
    (canonicalState d).val.2=(Parents.geometryReset d).point.val := by
  change FrozenCarrier.orderProcess core (canonicalPreparation d).val=_
  change switch (Parents.basisTarget 0) (FrozenCarrier.orderControl core (canonicalPreparation d).val).matrix=_
  rw [control_matrix]
  rfl

theorem canonical_face_exact : canonicalGeometryFace model=Set.range canonicalState := by
  apply Set.ext
  intro j
  constructor
  · rintro ⟨p,hrho,hpsi,hdiag,rfl⟩
    let d : Parents.Data := ⟨p.val.target,p.val.target_normalized,p.val.mediator,fun c => by
      intro hz
      have hp := (allowed_iff p.val).mp p.property c
      rw [hz] at hp
      exact (lt_irrefl 0) hp⟩
    refine ⟨d,?_⟩
    have hD : diagonalControl p.val.mediator.matrix=p.val.mediator.matrix := by
      ext i k
      by_cases hik : i=k
      · subst k; simp [diagonalControl]
      · simp [diagonalControl,Matrix.diagonal_apply,hik,hdiag i k hik]
    apply Subtype.ext
    change FrozenCarrier.jointReadout core (canonicalPreparation d).val=
      FrozenCarrier.jointReadout core p.val
    rw [joint_return,joint_return]
    change ((cz*(FrozenCarrier.referencePreparation core).matter.matrix*czᴴ) ⊗ₖ
      diagonalControl p.val.mediator.matrix,
      switch (FrozenCarrier.referencePreparation core).target (diagonalControl p.val.mediator.matrix))=
      ((cz*p.val.matter.matrix*czᴴ) ⊗ₖ p.val.mediator.matrix,
        switch p.val.target p.val.mediator.matrix)
    rw [hD,hrho,hpsi]
    rfl
  · rintro ⟨d,rfl⟩
    exact canonical_state_in_face d

/-- Full image/coverage in BOTH directions, not one chosen canonical state. -/
theorem original_geometry_face_exact :
    (∀ j∈canonicalGeometryFace model, ∃ W∈Parents.geometryFormed,j.val.2=W.val) ∧
    (∀ W∈Parents.geometryFormed, ∃ j∈canonicalGeometryFace model,j.val.2=W.val) := by
  constructor
  · intro j hj
    rw [canonical_face_exact] at hj
    obtain ⟨d,rfl⟩ := hj
    exact ⟨(Parents.geometryReset d).point,⟨d,rfl⟩,original_geometryReset_return d⟩
  · rintro W ⟨d,rfl⟩
    exact ⟨canonicalState d,canonical_state_in_face d,original_geometryReset_return d⟩

theorem canonical_face_retains_geometry (d : Parents.Data) :
    Parents.qG (Parents.geometryReset d).point=Parents.qG d.point :=
  Parents.geometryReset_retains d

/-! Quantum-face assessment: referenceMediator is independently selected to be
the accepted fair diagonal halfData control in THIS route. -/
def quantumPreparation (psi : Process.Qubit → ℂ) (hpsi : Normalized psi) : Preparation model :=
  ⟨preparation (FrozenCarrier.referencePreparation core).matter psi hpsi halfMediator,
    (allowed_iff _).mpr (fun c => by
      change 0 < (halfMediator.matrix c c).re
      rw [halfMediator,Parents.diagonalMix_diag]
      split_ifs <;> norm_num)⟩

theorem original_quantum_face_return :
    (∀ j∈formedA model, ∃ W∈Parents.quantumFormed,j.val.2=W.val) ∧
    (∀ W∈Parents.quantumFormed, ∃ j∈formedA model,j.val.2=W.val) := by
  constructor
  · rintro j ⟨p,hM,rfl⟩
    refine ⟨(Parents.halfData p.val.target p.val.target_normalized).point,
      ⟨⟨p.val.target,p.val.target_normalized⟩,rfl⟩,?_⟩
    change FrozenCarrier.orderProcess core p.val=_
    change switch p.val.target (FrozenCarrier.orderControl core p.val).matrix=_
    rw [control_matrix]
    change p.val.mediator=halfMediator at hM
    rw [hM]
    rfl
  · rintro W ⟨psi,rfl⟩
    refine ⟨actualState model (quantumPreparation psi.val psi.property),
      ⟨quantumPreparation psi.val psi.property,rfl,rfl⟩,?_⟩
    change switch psi.val (FrozenCarrier.orderControl core (quantumPreparation psi.val psi.property).val).matrix=_
    rw [control_matrix]
    rfl

/-- Coherent references are NOT silently identified with the accepted halfData
face. This does not say such a different section is logically impossible. -/
def coherentReferenceModel : Model := {model with referenceMediator := WitnessModel.control}
theorem coherent_reference_quantum_formed : plusState∈formedA coherentReferenceModel :=
  ⟨plusPreparation,rfl,rfl⟩

theorem accepted_quantum_face_dephased (W : Parents.Nominal) (hW : W∈Parents.quantumFormed) :
    dephase W.val=W.val := by
  obtain ⟨psi,rfl⟩ := hW
  change dephase (switch psi.val (Parents.diagonalMix (1/2) (by norm_num) (by norm_num)).matrix)=_
  rw [dephase_switch,Parents.diagonalMix_fixed]
  rfl

theorem coherent_reference_not_original_quantum_face :
    ¬ ∃ W∈Parents.quantumFormed,plusState.val.2=W.val := by
  rintro ⟨W,hW,he⟩
  have hd := accepted_quantum_face_dephased W hW
  rw [← he] at hd
  change dephase (switch (Parents.basisTarget 0) (FrozenCarrier.orderControl core plusPreparation.val).matrix)=
    switch (Parents.basisTarget 0) (FrozenCarrier.orderControl core plusPreparation.val).matrix at hd
  rw [control_matrix,dephase_switch] at hd
  have hM := switch_injective _ (Parents.basisTarget_normalized 0) hd
  have hx := congrArg (fun X : CMatrix Process.Qubit Process.Qubit => X 0 1) hM
  change Matrix.diagonal (fun i => WitnessModel.control.matrix i i) 0 1=
    WitnessModel.control.matrix 0 1 at hx
  rw [Matrix.diagonal_apply_ne _ (by decide),WitnessModel.control_entry] at hx
  norm_num at hx

/-- Separate scientific returns: actual entangling/restoring operator and
actual range law; actual current-face obstruction; candidate canonical-face
return. No repaired full package or observed positive row is asserted. -/
theorem original_positive_row_hinge :
    ProcessEmbedding.circuit alphabet word=cz ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit) ∧
    (∀ p : Preparation model, FrozenCarrier.jointReadout core (dephasedPreparation p).val=
      dephaseObject model (FrozenCarrier.jointReadout core p.val)) ∧
    (∀ d : Package model, ¬ (d.laws.interpretB=id ∧ d.laws.observeB=geometry model ∧
      d.formedB=preRepairGeometryFace model ∧ d.Formed)) ∧
    canonicalGeometryFace model=Set.range canonicalState ∧
    (∀ d : Parents.Data,(canonicalState d).val.2=(Parents.geometryReset d).point.val) :=
  ⟨actual_bus_operator,actual_coupled_range_return,no_pre_repair_geometry_package,
    canonical_face_exact,original_geometryReset_return⟩

end SixBirdsQGGR.Verdict.PositiveBusBridge
end

#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.actual_bus_operator
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.all_complex_product_return
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.actual_coupled_action
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.no_pre_repair_geometry_package
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.original_geometry_face_exact
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.original_quantum_face_return
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.coherent_reference_not_original_quantum_face
#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.original_positive_row_hinge


/-! P6145 SOURCE ONLY. This binds the literal FIRST ADOPTED corrected Main.
The proposed one-conjunct formedB patch is required. The historical direct
old-BaseLawful wrapper is not an import or prerequisite of this module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
namespace SixBirdsQGGR.Verdict.PositiveBusBridge.AdoptedFaceReturn
open Process Mediation Packages ConcreteSemantics

theorem actual_formedB_identity : formedB model=canonicalGeometryFace model := rfl

theorem actual_original_geometry_face_return :
    (∀ j∈formedB model, ∃ W∈Parents.geometryFormed,j.val.2=W.val) ∧
    (∀ W∈Parents.geometryFormed, ∃ j∈formedB model,j.val.2=W.val) := by
  rw [actual_formedB_identity]
  exact original_geometry_face_exact

end SixBirdsQGGR.Verdict.PositiveBusBridge.AdoptedFaceReturn
end

#print axioms SixBirdsQGGR.Verdict.PositiveBusBridge.AdoptedFaceReturn.actual_original_geometry_face_return
