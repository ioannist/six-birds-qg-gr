import SixBirdsQGGR.Verdict.OriginalTOPlusCore
import SixBirdsQGGR.Verdict.SectorPreservingShadow
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Physical carrier of the positive-headline quantum-shadow construction.
The order qubit and the native bus qubit are distinct factors of one
declared mediator, and each of the six operations respects the order sectors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQNative
open ConcreteSemantics Mediation Process
open FixedMediatorWords (encoding_mul agLayout bgLayout)

abbrev M := Fin 4
abbrev L := Process.Qubit × M
abbrev Native := Classification.Path × M

abbrev H := SixBirdsQGGR.P2574.hadamard
abbrev X := Classification.pauliX
abbrev Z := Classification.pauliZ

def layout : M ≃ Process.Qubit × Process.Qubit :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

def order (g : M) : Process.Qubit := (layout g).1
def bus (g : M) : Process.Qubit := (layout g).2

private theorem z_hermitian : Zᴴ = Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Classification.pauliZ, Matrix.conjTranspose_apply]

private theorem z_unitary : IsEncoding Z := by
  change Zᴴ * Z = 1
  rw [z_hermitian, SixBirdsQGGR.P2574.pauliZ_sq]

private theorem h_unitary : IsEncoding H := SixBirdsQGGR.P2574.hadamard_valid
private theorem x_unitary : IsEncoding X := OriginalTOPlusCore.a_unitary

private theorem perm_isometry {I : Type*} [Fintype I] [DecidableEq I] (p : Equiv.Perm I) :
    IsEncoding (p.permMatrix ℂ) := by
  change (p.permMatrix ℂ)ᴴ * p.permMatrix ℂ = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

private theorem twice_zero (a : Process.Qubit) : a + a = 0 := by
  fin_cases a <;> decide

def flip (i : L) : L := (i.1, layout.symm (order i.2, bus i.2 + i.1))
def swap (i : L) : L := (bus i.2, layout.symm (order i.2, i.1))

def flipPermutation : Equiv.Perm L where
  toFun := flip
  invFun := flip
  left_inv i := by
    rcases i with ⟨a,g⟩
    simp [flip, order, bus, add_assoc, twice_zero]
  right_inv i := by
    rcases i with ⟨a,g⟩
    simp [flip, order, bus, add_assoc, twice_zero]

def swapPermutation : Equiv.Perm L where
  toFun := swap
  invFun := swap
  left_inv i := by rcases i with ⟨a,g⟩; simp [swap, order, bus]
  right_inv i := by rcases i with ⟨a,g⟩; simp [swap, order, bus]

def localControlled (A : M → CMatrix Process.Qubit Process.Qubit) : CMatrix L L :=
  (ControlledSchur.controlled A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private theorem local_controlled_valid (A : M → CMatrix Process.Qubit Process.Qubit)
    (hA : ∀ g, IsEncoding (A g)) : IsEncoding (localControlled A) :=
  OriginalTOPlusCore.reindex_unitary _ (ControlledSchur.controlled_isometry _ hA) _

def copyBranch (c : Process.Qubit) : CMatrix Process.Qubit Process.Qubit :=
  if c = 0 then 1 else Z

def timeBranch (c : Process.Qubit) : CMatrix Process.Qubit Process.Qubit :=
  if c = 0 then Z else X

private theorem copy_branch_valid (c : Process.Qubit) : IsEncoding (copyBranch c) := by
  unfold copyBranch
  split_ifs
  · simp [IsEncoding]
  · exact z_unitary

private theorem time_branch_valid (c : Process.Qubit) : IsEncoding (timeBranch c) := by
  unfold timeBranch
  split_ifs
  · exact z_unitary
  · exact x_unitary

def operation (i : Fin 6) : CMatrix L L :=
  if i = 0 then localControlled (fun _ => H)
  else if i = 1 then localControlled (fun g => copyBranch (order g))
  else if i = 2 then flipPermutation.permMatrix ℂ
  else if i = 3 then swapPermutation.permMatrix ℂ
  else localControlled (fun g => timeBranch (order g))

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 6) M where
  lab i := if i = 3 ∨ i = 5 then .b else .a
  operation := operation
  unitary i := by
    unfold operation
    split_ifs
    · exact local_controlled_valid _ (fun _ => h_unitary)
    · exact local_controlled_valid _ (fun _ => copy_branch_valid _)
    · exact perm_isometry _
    · exact perm_isometry _
    · exact local_controlled_valid _ (fun _ => time_branch_valid _)

def nativeWord : List (Fin 6) := [0, 1, 2, 3]
def temporalWord : List (Fin 6) := [4, 5]

abbrev core : FrozenCarrier.Theory :=
  ⟨4, by decide, 6, alphabet, nativeWord, none, .shared 2 layout, .quantum⟩

def pointVector (g : M) : ℂ :=
  if g = 0 then 20/29 else if g = 2 then 21/29 else 0

def pointMediator : Density M :=
  Density.pure pointVector (by
    have h10 : (1 : M) ≠ 0 := by decide
    have h12 : (1 : M) ≠ 2 := by decide
    have h20 : (2 : M) ≠ 0 := by decide
    have h30 : (3 : M) ≠ 0 := by decide
    have h32 : (3 : M) ≠ 2 := by decide
    norm_num [pointVector, Fin.sum_univ_four, h10, h12, h20, h30, h32, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im])

def matter : Density Classification.Path := Density.basis (0,0)

def rawPoint : FrozenCarrier.Preparation core :=
  ⟨matter, pointMediator, Parents.basisTarget 1, Parents.basisTarget_normalized 1⟩

def temporalMatrix : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path) :=
  ControlledSchur.controlled (fun c => timeBranch c ⊗ₖ timeBranch c)

private theorem time_matrix_valid : IsEncoding temporalMatrix := by
  apply ControlledSchur.controlled_isometry
  intro c
  exact OriginalTOPlusCore.tensor_unitary _ _ (time_branch_valid c) (time_branch_valid c)

def temporal : TemporalSource := { OriginalNullWitness.temporal with
  a1 := ⟨H * Z, encoding_mul _ _ h_unitary z_unitary⟩
  b1 := ⟨H, h_unitary⟩
  a2 := ⟨H * Z, encoding_mul _ _ h_unitary z_unitary⟩
  b2 := ⟨H, h_unitary⟩
  operation := temporalMatrix
  legal := time_matrix_valid }

def menu : List (Query core) :=
  List.ofFn (fun r : LocalFrame.Setting => .native (LocalFrame.projector r ⊗ₖ (1 : CMatrix M M)))

def model : Model where
  core := core
  point := rawPoint
  domain := ⟨some matter, some ⟨Parents.basisTarget 1, Parents.basisTarget_normalized 1⟩, none, true⟩
  referenceMediator := pointMediator.pinch order
  temporal := temporal
  temporalWord := temporalWord
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector := fun _ => 0
  generator i := if i = 0 then 0 else (1/2 : ℂ) • (1 - operation i)
  gravityCode i := decide (i ≠ 0)
  duration i := if i = 0 then 0 else Real.pi
  contextCount := 0
  contexts := Fin.elim0
  menu := menu
  capacity := 128

theorem actual_zych_law : ZychPrimitiveLaw model.temporal := by
  refine ⟨?_, OriginalNullWitness.actual_zych_law.2⟩
  change temporalMatrix = ControlledSchur.controlled (orderBranch temporal)
  unfold temporalMatrix
  congr 1
  funext c
  have hzero : H * (H * Z) = Z := by
    rw [← Matrix.mul_assoc, SixBirdsQGGR.P2574.hadamard_sq, Matrix.one_mul]
  simp only [timeBranch, orderBranch, temporal, hzero, SixBirdsQGGR.P2574.hadamard_Z_hadamard]
  split_ifs <;> rfl

private def nativeControlled (A : M → CMatrix Classification.Path Classification.Path) : CMatrix Native Native :=
  (ControlledSchur.controlled A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private theorem native_controlled_mul (A B : M → CMatrix Classification.Path Classification.Path) :
    nativeControlled A * nativeControlled B = nativeControlled (fun g => A g * B g) := by
  unfold nativeControlled
  rw [Matrix.submatrix_mul_equiv, ControlledSchur.controlled_mul]

private theorem embed_left (A : M → CMatrix Process.Qubit Process.Qubit) :
    ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ localControlled A).submatrix agLayout agLayout =
      nativeControlled (fun g => A g ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨x,y⟩,h⟩
  by_cases he : g=h <;> by_cases hb : b=y <;>
    simp [agLayout, localControlled, nativeControlled, ControlledSchur.controlled,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, he, hb]

private theorem embed_right (A : M → CMatrix Process.Qubit Process.Qubit) :
    ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ localControlled A).submatrix bgLayout bgLayout =
      nativeControlled (fun g => (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ A g) := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨x,y⟩,h⟩
  by_cases he : g=h <;>
    simp [bgLayout, localControlled, nativeControlled, ControlledSchur.controlled,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, he]

private theorem temporal_native_operator :
    ProcessEmbedding.circuit alphabet temporalWord =
      nativeControlled (fun g => timeBranch (order g) ⊗ₖ timeBranch (order g)) := by
  change (1 * ProcessEmbedding.globalOperation alphabet 5) *
    ProcessEmbedding.globalOperation alphabet 4 = _
  rw [Matrix.one_mul]
  have left : ProcessEmbedding.globalOperation alphabet 4 =
      nativeControlled (fun g => timeBranch (order g) ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) :=
    embed_left _
  have right : ProcessEmbedding.globalOperation alphabet 5 =
      nativeControlled (fun g => (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ timeBranch (order g)) :=
    embed_right _
  rw [left,right,native_controlled_mul]
  congr 1
  funext g
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem actual_shared_word : SharedWordLaw model := by
  refine ⟨2,layout,rfl,?_⟩
  change ProcessEmbedding.circuit alphabet temporalWord =
    (temporalMatrix ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)).submatrix
      (sharedLayout model layout) (sharedLayout model layout)
  rw [temporal_native_operator]
  ext ⟨p,g⟩ ⟨q,h⟩
  change (if g=h then (timeBranch (order g) ⊗ₖ timeBranch (order g)) p q else 0) =
    (if order g=order h then (timeBranch (order g) ⊗ₖ timeBranch (order g)) p q else 0) *
    (1 : CMatrix Process.Qubit Process.Qubit) (bus g) (bus h)
  by_cases hh : g=h
  · subst h
    simp
  · by_cases hc : order g=order h
    · have hb : bus g ≠ bus h := fun hb => hh (layout.injective (Prod.ext hc hb))
      simp [hh,hc,hb]
    · simp [hh,hc]

private def embedPermutation (e : Native ≃ Process.Qubit × L) (p : Equiv.Perm L) :
    Equiv.Perm Native :=
  (e.trans ((Equiv.refl Process.Qubit).prodCongr p)).trans e.symm

private theorem embed_perm (e : Native ≃ Process.Qubit × L) (p : Equiv.Perm L) :
    ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ p.permMatrix ℂ).submatrix e e =
      (embedPermutation e p).permMatrix ℂ := by
  ext i j
  have eq : e (embedPermutation e p i) = ((e i).1, p (e i).2) := by
    simp [embedPermutation, Prod.map]
  have he : embedPermutation e p i = j ↔ (e i).1 = (e j).1 ∧ p (e i).2 = (e j).2 := by
    rw [← e.injective.eq_iff, eq]
    exact Prod.ext_iff
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
  by_cases a : (e i).1 = (e j).1 <;> by_cases b : p (e i).2 = (e j).2 <;>
    simp [he, a, b]

private theorem perm_row {I J : Type*} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) (B : CMatrix I J) (i : I) (j : J) :
    (p.permMatrix ℂ * B) i j = B (p i) j := by
  rw [PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]

def matterFlip (i : Classification.Path) : Classification.Path := (i.1, i.2 + i.1)

def matterPermutation : Equiv.Perm Classification.Path where
  toFun := matterFlip
  invFun := matterFlip
  left_inv i := by rcases i with ⟨a,b⟩; simp [matterFlip, add_assoc, twice_zero]
  right_inv i := by rcases i with ⟨a,b⟩; simp [matterFlip, add_assoc, twice_zero]

def matterBasis : CMatrix Classification.Path Classification.Path :=
  matterPermutation.permMatrix ℂ * (H ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))

theorem matter_basis_unitary : IsEncoding matterBasis :=
  encoding_mul _ _ (perm_isometry _)
    (OriginalTOPlusCore.tensor_unitary _ _ h_unitary (by simp [IsEncoding]))

private theorem matter_basis_entry (a b c s : Process.Qubit) :
    matterBasis (a,b) (c,s) = if b+a=s then H a c else 0 := by
  rw [matterBasis, perm_row]
  simp [matterPermutation, matterFlip, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite]

def inputEmbedding : CMatrix Native M := fun i g => if i = ((0,0),g) then 1 else 0

def outputEmbedding : CMatrix Native M := fun i g =>
  if i.2 = layout.symm (order g,0) then matterBasis i.1 (layout g) else 0

private theorem first_two_operator :
    ProcessEmbedding.globalOperation alphabet 1 * ProcessEmbedding.globalOperation alphabet 0 =
      nativeControlled
        (fun g => (copyBranch (order g) * H) ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) := by
  have h₀ : ProcessEmbedding.globalOperation alphabet 0 =
      nativeControlled (fun _ => H ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) :=
    embed_left _
  have h₁ : ProcessEmbedding.globalOperation alphabet 1 =
      nativeControlled (fun g => copyBranch (order g) ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)) :=
    embed_left _
  rw [h₁,h₀,native_controlled_mul]
  congr 1
  funext g
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem copied_hadamard_column (c a : Process.Qubit) :
    (copyBranch c * H) a 0 = H a c := by
  fin_cases c <;> fin_cases a <;>
    norm_num [copyBranch, Classification.pauliZ, SixBirdsQGGR.P2574.hadamard,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem first_two_column (i : Native) (g : M) :
    ((ProcessEmbedding.globalOperation alphabet 1 * ProcessEmbedding.globalOperation alphabet 0)
      * inputEmbedding) i g =
      if i.2=g ∧ i.1.2=0 then H i.1.1 (order g) else 0 := by
  rw [first_two_operator]
  have h : ∀ (T : CMatrix Native Native), (T * inputEmbedding) i g = T i ((0,0),g) := by
    intro T
    simp [Matrix.mul_apply, inputEmbedding, mul_ite]
  rw [h]
  rcases i with ⟨⟨a,b⟩,f⟩
  by_cases hf : f=g
  · subst f
    simp [nativeControlled, ControlledSchur.controlled, Matrix.kroneckerMap_apply,
      Matrix.one_apply, copied_hadamard_column, mul_ite]
  · simp [nativeControlled, ControlledSchur.controlled, hf]

/-- The actual native circuit acts on every input column of the fixed
matter preparation by the declared matter basis and restored bus slot. -/
theorem actual_four_column_return :
    ProcessEmbedding.circuit alphabet nativeWord * inputEmbedding = outputEmbedding := by
  have flip_eq : ProcessEmbedding.globalOperation alphabet 2 =
      (embedPermutation agLayout flipPermutation).permMatrix ℂ := embed_perm _ _
  have swap_eq : ProcessEmbedding.globalOperation alphabet 3 =
      (embedPermutation bgLayout swapPermutation).permMatrix ℂ := embed_perm _ _
  change (((1 * ProcessEmbedding.globalOperation alphabet 3) *
    ProcessEmbedding.globalOperation alphabet 2) * ProcessEmbedding.globalOperation alphabet 1) *
    ProcessEmbedding.globalOperation alphabet 0 * inputEmbedding = _
  rw [Matrix.one_mul, swap_eq, flip_eq]
  simp only [Matrix.mul_assoc]
  ext ⟨⟨a,b⟩,f⟩ g
  rw [perm_row, perm_row, ← Matrix.mul_assoc, first_two_column]
  obtain ⟨⟨c,s⟩,rfl⟩ := layout.symm.surjective f
  obtain ⟨⟨d,t⟩,rfl⟩ := layout.symm.surjective g
  by_cases hc : c=d <;> by_cases hs : s=0 <;> by_cases ht : b+a=t <;>
    simp [embedPermutation, agLayout, bgLayout, flipPermutation, swapPermutation, flip, swap,
      outputEmbedding, order, bus, matter_basis_entry, Prod.ext_iff, hc, hs, ht]

private theorem input_density_return (ρ : CMatrix M M) :
    inputEmbedding * ρ * inputEmbeddingᴴ = matter.matrix ⊗ₖ ρ := by
  ext ⟨a,g⟩ ⟨b,h⟩
  by_cases ha : a=(0,0) <;> by_cases hb : b=(0,0) <;>
    simp [inputEmbedding, matter, Density.basis_matrix,
      Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite,
      ite_mul, Matrix.kroneckerMap_apply, Prod.mk.injEq, ha, hb, eq_comm]

/-- Literal all-density native readout in the original carrier. -/
theorem actual_native_matrix (p : FrozenCarrier.Preparation core) (hp : p.matter = matter) :
    (FrozenCarrier.nativeOutput core p).matrix =
      outputEmbedding * p.mediator.matrix * outputEmbeddingᴴ := by
  change ProcessEmbedding.circuit alphabet nativeWord * (p.matter.matrix ⊗ₖ p.mediator.matrix) *
    (ProcessEmbedding.circuit alphabet nativeWord)ᴴ = _
  rw [hp, ← input_density_return, ← actual_four_column_return, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem controlled_blocks (A : M → CMatrix Classification.Path Classification.Path) :
    BlockKraus.BlockDiagonal (fun p : Native => order p.2) (nativeControlled A) := by
  intro i j h
  have hf : i.2 ≠ j.2 := fun eq => h (congrArg order eq)
  change (if i.2=j.2 then A i.2 i.1 j.1 else 0) = 0
  exact if_neg hf

private theorem permutation_blocks (p : Equiv.Perm Native)
    (hp : ∀ i, order (p i).2 = order i.2) :
    BlockKraus.BlockDiagonal (fun i : Native => order i.2) (p.permMatrix ℂ) := by
  intro i j h
  have hne : j ≠ p i := fun he => h ((hp i).symm.trans (congrArg (fun x : Native => order x.2) he).symm)
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hne]

/-- Every actual letter preserves the literal shared order sectors.
This supplies the native alphabet premise for the all-word return. -/
theorem actual_sector_preserving (i : Fin model.core.primitiveCount) :
    BlockKraus.BlockDiagonal (fun p : Native => mediatorOrderLabel model p.2)
      (ProcessEmbedding.globalOperation model.core.alphabet i) := by
  change BlockKraus.BlockDiagonal (fun p : Native => order p.2)
    (ProcessEmbedding.globalOperation alphabet i)
  fin_cases i
  · change BlockKraus.BlockDiagonal (fun p : Native => order p.2) (ProcessEmbedding.globalOperation alphabet 0)
    rw [show ProcessEmbedding.globalOperation alphabet 0 = _ from embed_left (fun _ => H)]
    exact controlled_blocks _
  · change BlockKraus.BlockDiagonal (fun p : Native => order p.2) (ProcessEmbedding.globalOperation alphabet 1)
    rw [show ProcessEmbedding.globalOperation alphabet 1 = _ from embed_left (fun g => copyBranch (order g))]
    exact controlled_blocks _
  · change BlockKraus.BlockDiagonal (fun p : Native => order p.2) (ProcessEmbedding.globalOperation alphabet 2)
    rw [show ProcessEmbedding.globalOperation alphabet 2 = _ from embed_perm agLayout flipPermutation]
    apply permutation_blocks
    rintro ⟨⟨a,b⟩,g⟩
    simp [embedPermutation, agLayout, flipPermutation, flip, order]
  · change BlockKraus.BlockDiagonal (fun p : Native => order p.2) (ProcessEmbedding.globalOperation alphabet 3)
    rw [show ProcessEmbedding.globalOperation alphabet 3 = _ from embed_perm bgLayout swapPermutation]
    apply permutation_blocks
    rintro ⟨⟨a,b⟩,g⟩
    simp [embedPermutation, bgLayout, swapPermutation, swap, order]
  · change BlockKraus.BlockDiagonal (fun p : Native => order p.2) (ProcessEmbedding.globalOperation alphabet 4)
    rw [show ProcessEmbedding.globalOperation alphabet 4 = _ from embed_left (fun g => timeBranch (order g))]
    exact controlled_blocks _
  · change BlockKraus.BlockDiagonal (fun p : Native => order p.2) (ProcessEmbedding.globalOperation alphabet 5)
    rw [show ProcessEmbedding.globalOperation alphabet 5 = _ from embed_right (fun g => timeBranch (order g))]
    exact controlled_blocks _

def encodedBasis : CMatrix Classification.Path M :=
  fun a i => matterBasis a (layout i)

theorem encoded_basis_isometry : IsEncoding encodedBasis := by
  ext i j
  have h := congrArg (fun A : CMatrix Classification.Path Classification.Path =>
    A (layout i) (layout j)) matter_basis_unitary
  change (matterBasisᴴ * matterBasis) (layout i) (layout j) =
    (1 : CMatrix Classification.Path Classification.Path) (layout i) (layout j) at h
  change (matterBasisᴴ * matterBasis) (layout i) (layout j) = (1 : CMatrix M M) i j
  rw [h]
  simp [Matrix.one_apply, layout.injective.eq_iff]

private theorem spectator_contraction (a b : Classification.Path) (i j : M) :
    (∑ g, outputEmbedding (a,g) i * star (outputEmbedding (b,g) j)) =
      if order i=order j then encodedBasis a i * star (encodedBasis b j) else 0 := by
  by_cases h : order i=order j
  · simp [outputEmbedding, encodedBasis, h, ite_mul]
  · have hs : layout.symm (order i, (0 : Process.Qubit)) ≠ layout.symm (order j,0) := by
      intro he
      have hp : (order i, (0 : Process.Qubit)) = (order j,0) := layout.symm.injective he
      have hp₁ := congrArg (fun x : Process.Qubit × Process.Qubit => x.1) hp
      exact h hp₁
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g _
    by_cases hg : g=layout.symm (order i,0)
    · subst g
      simp [outputEmbedding, hs]
    · simp [outputEmbedding, hg]

/-- The original AB marginal is a unitary image of the whole pinched
mediator input, with every within-sector matrix entry retained. -/
theorem actual_native_marginal (p : FrozenCarrier.Preparation core) (hp : p.matter = matter) :
    partialTraceRight (FrozenCarrier.nativeOutput core p).matrix =
      encodedBasis * pinching order p.mediator.matrix * encodedBasisᴴ := by
  rw [actual_native_matrix p hp]
  ext a b
  calc
    _ = ∑ j, ∑ i, p.mediator.matrix i j *
        (∑ g, outputEmbedding (a,g) i * star (outputEmbedding (b,g) j)) := by
      simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = _ := by
      simp only [spectator_contraction, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      change p.mediator.matrix i j *
        (if order i=order j then encodedBasis a i * star (encodedBasis b j) else 0) =
        encodedBasis a i * (if order i=order j then p.mediator.matrix i j else 0) *
          star (encodedBasis b j)
      split_ifs <;> ring

/-- Recovery uses the frozen quantum parent of the actual model. It
returns all of the mediator's retained blocks from every admitted source. -/
theorem actual_quantum_block_decode (p : Preparation model) :
    encodedBasisᴴ * (quantum model (actualState model p)).1 * encodedBasis =
      pinching order p.val.mediator.matrix := by
  change encodedBasisᴴ * partialTraceRight (FrozenCarrier.nativeOutput core p.val).matrix *
    encodedBasis = _
  have matter_fixed : p.val.matter = matter := p.property.1
  rw [actual_native_marginal p.val matter_fixed]
  calc
    _ = (encodedBasisᴴ * encodedBasis) * pinching order p.val.mediator.matrix *
        (encodedBasisᴴ * encodedBasis) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [show encodedBasisᴴ * encodedBasis = 1 from encoded_basis_isometry,
      Matrix.one_mul, Matrix.mul_one]

theorem actual_order_control (p : FrozenCarrier.Preparation core) (c d : Process.Qubit) :
    (FrozenCarrier.orderControl core p).matrix c d =
      ∑ s, p.mediator.matrix (layout.symm (c,s)) (layout.symm (d,s)) := rfl

/-- The same preparation pinching returns the dephased shared-order source,
without replacing the native mediator with a second source. -/
theorem actual_pinched_order_control (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core {p with mediator := p.mediator.pinch order}).matrix =
      diagonalControl (FrozenCarrier.orderControl core p).matrix := by
  ext c d
  rw [actual_order_control]
  by_cases h : c=d
  · subst d
    simp [Density.pinch, Sbtq.recordPinch, order, diagonalControl, actual_order_control]
  · simp [Density.pinch, Sbtq.recordPinch, order, diagonalControl, h]

private theorem native_word_in_blocks (u : List (Fin 6)) :
    BlockKraus.BlockDiagonal (fun x : Native => order x.2)
      (ProcessEmbedding.circuit alphabet u) := by
  change ProcessEmbedding.circuit alphabet u ∈ BlockCenter.blockAlgebra (fun x : Native => order x.2)
  induction u with
  | nil => exact (BlockCenter.blockAlgebra _).one_mem
  | cons i u ih => exact (BlockCenter.blockAlgebra _).mul_mem ih (actual_sector_preserving i)

theorem actual_native_prepared_pinch (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core {p with mediator := p.mediator.pinch order}).matrix =
      nativeOrderPinch model (FrozenCarrier.nativeOutput core p).matrix := by
  let U := ProcessEmbedding.circuit alphabet nativeWord
  let labels := fun x : Native => order x.2
  have block := BlockKraus.pinch_kraus labels (fun _ : Unit => U)
    (fun _ => native_word_in_blocks nativeWord) (p.matter.matrix ⊗ₖ p.mediator.matrix)
  simp only [krausMap, Fintype.sum_unique] at block
  have tensor_return : pinching labels (p.matter.matrix ⊗ₖ p.mediator.matrix) =
      p.matter.matrix ⊗ₖ pinching order p.mediator.matrix := by
    ext ⟨a,g⟩ ⟨b,h⟩
    by_cases eq : order g = order h <;>
      simp [Sbtq.recordPinch, Matrix.kroneckerMap_apply, labels, eq]
  rw [tensor_return] at block
  exact block.symm

def preparePinched (p : Preparation model) : Preparation model := by
  refine ⟨{p.val with mediator := p.val.mediator.pinch order}, ?_⟩
  refine ⟨p.property.1, p.property.2.1, p.property.2.2.1, p.property.2.2.2.1, ?_⟩
  intro h c
  have h0 := p.property.2.2.2.2 h c
  change 0 < ((FrozenCarrier.orderControl core
    {model.point with mediator := p.val.mediator.pinch order}).matrix c c).re
  rw [show (FrozenCarrier.orderControl core
    {model.point with mediator := p.val.mediator.pinch order}).matrix =
    diagonalControl (FrozenCarrier.orderControl core {model.point with mediator := p.val.mediator}).matrix
    from actual_pinched_order_control {model.point with mediator := p.val.mediator}]
  simpa [diagonalControl] using h0

/-- The canonical comparison is an actual reached preparation in the same
domain, using the same positive order weights. -/
theorem actual_reached_comparison (p : Preparation model) :
    (actualState model (preparePinched p)).val = comparison model (actualState model p) := by
  apply Prod.ext
  · exact actual_native_prepared_pinch p.val
  · change switch p.val.target
      (FrozenCarrier.orderControl core {p.val with mediator := p.val.mediator.pinch order}).matrix =
      dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)
    rw [actual_pinched_order_control, dephase_switch]

theorem actual_comparison_fibre :
    Packages.FiberConstant (quantum model) (comparison model) := by
  intro j k h
  obtain ⟨p, hp⟩ := j.property
  obtain ⟨q, hq⟩ := k.property
  have hj : actualState model p = j := Subtype.ext hp
  have hk : actualState model q = k := Subtype.ext hq
  rw [← hj, ← hk] at h ⊢
  have he := congrArg (fun y : QValue => encodedBasisᴴ * y.1 * encodedBasis) h
  have hblocks := (actual_quantum_block_decode p).symm.trans (he.trans (actual_quantum_block_decode q))
  rw [← actual_reached_comparison, ← actual_reached_comparison]
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core (preparePinched p).val).matrix =
      (FrozenCarrier.nativeOutput core (preparePinched q).val).matrix
    rw [actual_native_matrix (preparePinched p).val
          (show (preparePinched p).val.matter = matter from p.property.1),
        actual_native_matrix (preparePinched q).val
          (show (preparePinched q).val.matter = matter from q.property.1)]
    change outputEmbedding * pinching order p.val.mediator.matrix * outputEmbeddingᴴ =
      outputEmbedding * pinching order q.val.mediator.matrix * outputEmbeddingᴴ
    rw [hblocks]
  · have hp' : (⟨p.val.target, p.val.target_normalized⟩ : {v : Process.Qubit → ℂ // Normalized v}) =
        ⟨Parents.basisTarget 1, Parents.basisTarget_normalized 1⟩ := p.property.2.1
    have hq' : (⟨q.val.target, q.val.target_normalized⟩ : {v : Process.Qubit → ℂ // Normalized v}) =
        ⟨Parents.basisTarget 1, Parents.basisTarget_normalized 1⟩ := q.property.2.1
    have ht : p.val.target = q.val.target := congrArg Subtype.val (hp'.trans hq'.symm)
    have ho : (FrozenCarrier.orderControl core (preparePinched p).val).matrix =
        (FrozenCarrier.orderControl core (preparePinched q).val).matrix := by
      ext a b
      rw [actual_order_control, actual_order_control]
      change (∑ s, pinching order p.val.mediator.matrix (layout.symm (a,s)) (layout.symm (b,s))) =
        ∑ s, pinching order q.val.mediator.matrix (layout.symm (a,s)) (layout.symm (b,s))
      rw [hblocks]
    change switch p.val.target (FrozenCarrier.orderControl core (preparePinched p).val).matrix =
      switch q.val.target (FrozenCarrier.orderControl core (preparePinched q).val).matrix
    rw [ht, ho]

theorem actual_geometry_factors :
    Packages.FactorsOnImage (quantum model) (geometry model) :=
  SectorPreservingShadow.geometry_factors_through_quantum model actual_comparison_fibre

theorem actual_dynamics_through_quantum : DynamicsThroughQ model := by
  apply SectorPreservingShadow.dynamics_through_quantum model actual_sector_preserving _ actual_comparison_fibre
  intro i
  exact Fin.elim0 i

end SixBirdsQGGR.Verdict.SharedShadowQNative
