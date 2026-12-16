import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournal
import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStateGenerators

/-! A two-letter represented local word whose actual ready columns are the
coherent journal. Each letter is an orthonormal completion on one laboratory
and its journal. This proves the native realization, not a physical gate cost. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Mediation ProcessEmbedding

private theorem complete_columns {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Nonempty A] (e : A ↪ I) (V : CMatrix I A)
    (hV : Vᴴ * V = 1) :
    ∃ U : CMatrix I I, IsEncoding U ∧ ∀ i a, U i (e a) = V i a := by
  classical
  let f : I → EuclideanSpace ℂ I := fun i => WithLp.toLp 2 (fun j => V j (Function.invFun e i))
  have hcol (a : A) : f (e a) = WithLp.toLp 2 (fun i => V i a) := by
    unfold f
    rw [Function.leftInverse_invFun e.injective a]
  have hf : Orthonormal ℂ ((Set.range e).restrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩
    change inner ℂ (f (e a)) (f (e b)) = _
    rw [hcol, hcol, EuclideanSpace.inner_eq_star_dotProduct]
    have hf := congrArg (fun M : CMatrix A A => M a b) hV
    have hleft : (∑ i : I, V i b * star (V i a)) = (1 : CMatrix A A) a b := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using hf
    change (∑ i : I, V i b * star (V i a)) = _
    rw [hleft]
    by_cases h : a = b
    · subst b
      simp
    · have hn : (e a : I) ≠ e b := fun h' => h (e.injective h')
      simp [h, Subtype.ext_iff, hn]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ I) (ι := I) (by simp) hf
  let a := EuclideanSpace.basisFun I ℂ
  let U : CMatrix I I := a.toBasis.toMatrix b
  refine ⟨U, a.toMatrix_orthonormalBasis_conjTranspose_mul_self b, ?_⟩
  intro i j
  change (a.toBasis.repr (b (e j))) i = V i j
  rw [hb _ ⟨j,rfl⟩, hcol]
  rfl

private abbrev WireLocal := Bit × Fin 4
private abbrev JournalSite := Bit × Label

private def cutEmbedding : Bit ↪ WireLocal :=
  ⟨fun a => (a,3), fun _ _ h => congrArg Prod.fst h⟩

private def localEncoding : CMatrix WireLocal Bit := fun i a => localRoot i.2 i.1 a

private theorem local_gram : localEncodingᴴ * localEncoding = 1 := by
  calc
    localEncodingᴴ * localEncoding = ∑ i : Fin 4, (localRoot i)ᴴ * localRoot i := by
      ext a b
      simp only [localEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = ∑ i : Fin 4, effect i := Finset.sum_congr rfl (fun i _ =>
      InstrumentEnvironment.root_gram _ (effect_posDef i).posSemidef)
    _ = 1 := effect_sum

private def completion : {U : CMatrix WireLocal WireLocal //
    IsEncoding U ∧ ∀ (i : WireLocal) (a : Bit), U i (a,3) = localRoot i.2 i.1 a} := by
  have h := complete_columns cutEmbedding localEncoding local_gram
  exact ⟨Classical.choose h,Classical.choose_spec h⟩

def localGate : CMatrix WireLocal WireLocal := completion.val

private theorem localGate_cut (i : WireLocal) (a : Bit) :
    localGate i (a,3) = localRoot i.2 i.1 a := completion.property.2 i a

private def siteA : JournalSite ≃ WireLocal × Fin 4 := (Equiv.prodAssoc Bit (Fin 4) (Fin 4)).symm

private def siteB : JournalSite ≃ WireLocal × Fin 4 :=
  (Equiv.prodCongr (Equiv.refl Bit) (Equiv.prodComm (Fin 4) (Fin 4))).trans siteA

private def liftSite (e : JournalSite ≃ WireLocal × Fin 4) : CMatrix JournalSite JournalSite :=
  (localGate ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))).submatrix e e

private theorem liftSite_unitary (e : JournalSite ≃ WireLocal × Fin 4) : IsEncoding (liftSite e) := by
  change (liftSite e)ᴴ * liftSite e = 1
  unfold liftSite
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    show localGateᴴ * localGate = 1 from completion.property.1,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

def nativeAlphabet : NativeAlphabet Bit Label where
  lab b := if b = 0 then .a else .b
  operation b := liftSite (if b = 0 then siteA else siteB)
  unitary _ := liftSite_unitary _

def nativeWord : List Bit := [0,1]

private def layout : Matter × Label ≃ WireLocal × WireLocal :=
  Equiv.prodProdProdComm Bit Bit (Fin 4) (Fin 4)

private theorem actual_a : globalOperation nativeAlphabet 0 =
    (localGate ⊗ₖ (1 : CMatrix WireLocal WireLocal)).submatrix layout layout := by
  ext ⟨⟨a,b⟩,i,j⟩ ⟨⟨c,d⟩,k,l⟩
  simp [nativeAlphabet, globalOperation, liftSite, siteA, FixedMediatorWords.agLayout,
    layout, Equiv.prodProdProdComm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_comm]
  split_ifs <;> simp_all

private theorem actual_b : globalOperation nativeAlphabet 1 =
    ((1 : CMatrix WireLocal WireLocal) ⊗ₖ localGate).submatrix layout layout := by
  ext ⟨⟨a,b⟩,i,j⟩ ⟨⟨c,d⟩,k,l⟩
  simp [nativeAlphabet, globalOperation, liftSite, siteB, siteA, FixedMediatorWords.bgLayout,
    layout, Equiv.prodProdProdComm, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_comm]
  split_ifs <;> simp_all

theorem actual_circuit : circuit nativeAlphabet nativeWord =
    (localGate ⊗ₖ localGate).submatrix layout layout := by
  simp only [nativeWord, circuit, Matrix.one_mul, actual_a, actual_b, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem actual_ready_column (p : Matter × Label) (a : Matter) :
    circuit nativeAlphabet nativeWord p (a,(3,3)) = encoding p a := by
  rw [actual_circuit]
  change localGate (p.1.1,p.2.1) (a.1,3) * localGate (p.1.2,p.2.2) (a.2,3) = _
  rw [localGate_cut, localGate_cut]
  rfl

private def readyEmbedding : CMatrix (Matter × Label) Matter := fun p a =>
  if p = (a,(3,3)) then 1 else 0

private theorem ready_image : circuit nativeAlphabet nativeWord * readyEmbedding = encoding := by
  ext i a
  simpa [readyEmbedding, Matrix.mul_apply, Fintype.sum_prod_type, Prod.mk.injEq, mul_ite] using
    actual_ready_column i a

private theorem ready_tensor (R : Density Matter) :
    (R.tensor (Density.basis ((3,3) : Label))).matrix = readyEmbedding * R.matrix * readyEmbeddingᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hi' : ((3,3) : Label) = i ↔ i = (3,3) := eq_comm
  have hj' : ((3,3) : Label) = j ↔ j = (3,3) := eq_comm
  by_cases hi : i = (3,3) <;> by_cases hj : j = (3,3) <;>
    simp [Density.tensor, Density.basis_matrix, Matrix.kroneckerMap_apply,
      readyEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply, Prod.mk.injEq,
      hi, hj, hi', hj', Finset.sum_ite_eq, mul_ite, ite_mul]

/-- The actual original native word realizes precisely the constructed
journal on every allowed matter density at its fixed ready source. -/
theorem actual_native_journal (R : Density Matter) :
    (nativeState nativeAlphabet nativeWord (R.tensor (Density.basis ((3,3) : Label)))).matrix =
      (journalDensity R).matrix := by
  change circuit nativeAlphabet nativeWord * (R.tensor (Density.basis ((3,3) : Label))).matrix *
    (circuit nativeAlphabet nativeWord)ᴴ = journalOutput R.matrix
  rw [ready_tensor]
  calc
    _ = (circuit nativeAlphabet nativeWord * readyEmbedding) * R.matrix *
        (circuit nativeAlphabet nativeWord * readyEmbedding)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [ready_image]; rfl

open ConcreteSemantics Process

def labelLayout : Fin 16 ≃ Label := (finProdFinEquiv (m := 4) (n := 4)).symm

private def wholeLayout : Matter × Fin 16 ≃ Matter × Label :=
  Equiv.prodCongr (Equiv.refl Matter) labelLayout

private def localLayout : Bit × Fin 16 ≃ Bit × Label :=
  Equiv.prodCongr (Equiv.refl Bit) labelLayout

def alphabet16 : NativeAlphabet Bit (Fin 16) where
  lab := nativeAlphabet.lab
  operation i := (nativeAlphabet.operation i).submatrix localLayout localLayout
  unitary i := by
    change ((nativeAlphabet.operation i).submatrix localLayout localLayout)ᴴ *
      (nativeAlphabet.operation i).submatrix localLayout localLayout = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      show (nativeAlphabet.operation i)ᴴ * nativeAlphabet.operation i = 1 from nativeAlphabet.unitary i,
      Matrix.submatrix_one_equiv]

private theorem global16 (i : Bit) : globalOperation alphabet16 i =
    (globalOperation nativeAlphabet i).submatrix wholeLayout wholeLayout := by
  unfold globalOperation
  change (match nativeAlphabet.lab i with
    | .a => _
    | .b => _) = _
  cases h : nativeAlphabet.lab i <;> rfl

private theorem circuit16 (s : List Bit) : circuit alphabet16 s =
    (circuit nativeAlphabet s).submatrix wholeLayout wholeLayout := by
  induction s with
  | nil => simp [circuit, Matrix.submatrix_one_equiv]
  | cons i s ih =>
    simp only [circuit, ih, global16, Matrix.submatrix_mul_equiv]

def core16 (control : Density Qubit) : FrozenCarrier.Theory where
  mediatorSize := 16
  mediator_positive := by decide
  primitiveCount := 2
  alphabet := alphabet16
  word := nativeWord
  direct := none
  order := .disjoint control
  background := .quantum

def ready16 : Density (Fin 16) := Density.basis (labelLayout.symm (3,3))

private theorem tensor16 (R : Density Matter) : (R.tensor ready16).matrix =
    (R.tensor (Density.basis ((3,3) : Label))).matrix.submatrix wholeLayout wholeLayout := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change R.matrix a b * (Density.basis (labelLayout.symm (3,3))).matrix i j =
    R.matrix a b * (Density.basis ((3,3) : Label)).matrix (labelLayout i) (labelLayout j)
  have label_eq (k : Fin 16) :
      labelLayout.symm (3,3) = k ↔ (3,3) = labelLayout k := by
    constructor
    · intro h
      rw [← h, labelLayout.apply_symm_apply]
    · intro h
      apply labelLayout.injective
      simpa only [labelLayout.apply_symm_apply] using h
  simp only [Density.basis_matrix, Matrix.single_apply, label_eq]

theorem actual_native_journal16 (R : Density Matter) :
    (nativeState alphabet16 nativeWord (R.tensor ready16)).matrix =
      (journalDensity R).matrix.submatrix wholeLayout wholeLayout := by
  change circuit alphabet16 nativeWord * (R.tensor ready16).matrix * (circuit alphabet16 nativeWord)ᴴ = _
  rw [circuit16, tensor16, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  exact congrArg (fun X : CMatrix (Matter × Label) (Matter × Label) =>
    X.submatrix wholeLayout wholeLayout) (actual_native_journal R)

private def projector16 (i : Fin 16) : CMatrix (Matter × Fin 16) (Matter × Fin 16) :=
  Matrix.diagonal (fun p => if p.2 = i then 1 else 0)

/-- All nonmatter physical data remain fixed parameters. This constructor
supplies the full original `Model` on the ready and fixed-target domain. -/
def representedModel (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
    (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource) : Model where
  core := core16 control
  point := ⟨Density.basis (0,0),ready16,target.val,target.property⟩
  domain := ⟨none,some target,some ready16,false⟩
  referenceMediator := ready16
  temporal := temporal
  temporalWord := []
  force := force
  spectral := spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator i := QuantumSixStateGenerators.unitaryGenerator (alphabet16.operation i)
  gravityCode _ := true
  duration _ := force.coupling⁻¹
  contextCount := 0
  contexts := Fin.elim0
  menu := List.ofFn (fun i : Fin 16 => .native (projector16 i))
  capacity := 131072

theorem model_cut (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
    (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource) :
    ∀ j : State (representedModel control target force spectral temporal), ∃ R : Density Matter,
      j.val.1 = relabel (representedModel control target force spectral temporal) labelLayout (journalDensity R).matrix ∧
      j.val.2 = switch target.val control.matrix := by
  rintro ⟨_,⟨p,rfl⟩⟩
  have hM : p.val.mediator = ready16 := p.property.2.2.1
  have hT : p.val.target = target.val := congrArg Subtype.val p.property.2.1
  refine ⟨p.val.matter, ?_, ?_⟩
  · change (nativeState alphabet16 nativeWord (p.val.matter.tensor p.val.mediator)).matrix = _
    rw [hM]
    exact actual_native_journal16 _
  · change switch p.val.target control.matrix = _
    rw [hT]

theorem journal_model_original_dynamics (control : Density Qubit)
    (target : {v : Qubit → ℂ // Normalized v}) (force : ForceSource)
    (spectral : SpectralSource) (temporal : TemporalSource) :
    DynamicsThroughG (representedModel control target force spectral temporal) :=
  original_dynamics_through_journal_geometry _ labelLayout rfl _ (model_cut control target force spectral temporal)

#print axioms actual_circuit
#print axioms actual_ready_column
#print axioms actual_native_journal
#print axioms actual_native_journal16
#print axioms model_cut
#print axioms journal_model_original_dynamics

end SixBirdsQGGR.Verdict.CoherentJournal
