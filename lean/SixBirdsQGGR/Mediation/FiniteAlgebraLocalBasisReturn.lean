import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.FiniteAlgebraRestriction
import SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification
import SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition
import SixBirdsQGGR.Mediation.NativeMediatorBasisTransport

/-! P6094 SOURCE ONLY. No compiler run.
Actual standard spectator amplification of arbitrary complex-linear maps;
local observable-algebra invariance earns joint invariance. Unitary basis
transport acts on arbitrary physical inputs and arbitrary linear channels.
No coefficient-in-D, canonical-section, SEP or joint-invariance premise is
added by the constructors in this module.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Mediation.FiniteAlgebraLocalBasisReturn
open FixedMediatorWords
open FiniteAlgebraRestriction
open FiniteAlgebraObservableIdentification

universe u v w x

section StandardExtension
variable {J : Type u} {S : Type v} {K : Type w}
  [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
  [Fintype K] [DecidableEq K]

/-- The actual spectator matrix block, retaining both spectator indices. -/
def spectatorBlock (e : K ≃ S × J) (X : CMatrix K K) (s t : S) : CMatrix J J :=
  X.submatrix (fun j => e.symm (s,j)) (fun j => e.symm (t,j))

/-- Standard id_S tensor F, in the original physical layout. This is
constructed entrywise for EVERY complex-linear F, without a Kraus premise. -/
def extend (e : K ≃ S × J) (F : CMatrix J J →ₗ[ℂ] CMatrix J J) :
    CMatrix K K →ₗ[ℂ] CMatrix K K where
  toFun X i j := F (spectatorBlock e X (e i).1 (e j).1) (e i).2 (e j).2
  map_add' X Y := by
    ext i j
    change F (spectatorBlock e X (e i).1 (e j).1 +
      spectatorBlock e Y (e i).1 (e j).1) (e i).2 (e j).2 = _
    rw [map_add]
    rfl
  map_smul' c X := by
    ext i j
    change F (c • spectatorBlock e X (e i).1 (e j).1) (e i).2 (e j).2 = _
    rw [map_smul]
    rfl

theorem block_extend (e : K ≃ S × J) (F : CMatrix J J →ₗ[ℂ] CMatrix J J)
    (X : CMatrix K K) (s t : S) :
    spectatorBlock e (extend e F X) s t = F (spectatorBlock e X s t) := by
  ext i j
  simp [spectatorBlock, extend]

theorem block_place (e : K ≃ S × J) (b : CMatrix S S) (X : CMatrix J J) (s t : S) :
    spectatorBlock e ((b ⊗ₖ X).submatrix e e) s t = b s t • X := by
  ext i j
  simp [spectatorBlock, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]

/-- Actual local spectator tensor law, proved from the constructed extension,
not supplied as a field about the reached classical process. -/
theorem extend_place (e : K ≃ S × J) (F : CMatrix J J →ₗ[ℂ] CMatrix J J)
    (b : CMatrix S S) (X : CMatrix J J) :
    extend e F ((b ⊗ₖ X).submatrix e e) = (b ⊗ₖ F X).submatrix e e := by
  ext i j
  change F (spectatorBlock e ((b ⊗ₖ X).submatrix e e) (e i).1 (e j).1)
    (e i).2 (e j).2 = _
  rw [block_place, map_smul]
  rfl

theorem block_adjoint (e : K ≃ S × J) (X : CMatrix K K) (s t : S) :
    spectatorBlock e Xᴴ s t = (spectatorBlock e X t s)ᴴ := by
  ext i j
  rfl

def StarPreserving (F : CMatrix J J →ₗ[ℂ] CMatrix J J) : Prop :=
  ∀ X, F Xᴴ = (F X)ᴴ

theorem extend_star (e : K ≃ S × J) (F : CMatrix J J →ₗ[ℂ] CMatrix J J)
    (hstar : StarPreserving F) : StarPreserving (extend e F) := by
  intro X
  ext i j
  change F (spectatorBlock e Xᴴ (e i).1 (e j).1) (e i).2 (e j).2 =
    star (F (spectatorBlock e X (e j).1 (e i).1) (e j).2 (e i).2)
  rw [block_adjoint, hstar]
  rfl

/-- Full finite block trace identity; no positivity/state restriction. -/
theorem trace_mul_blocks (e : K ≃ S × J) (X Y : CMatrix K K) :
    Matrix.trace (X * Y) =
      ∑ s, ∑ t, Matrix.trace (spectatorBlock e X s t * spectatorBlock e Y t s) := by
  change (∑ i, ∑ j, X i j * Y j i) = _
  calc
    _ = ∑ p : S × J, ∑ q : S × J,
        X (e.symm p) (e.symm q) * Y (e.symm q) (e.symm p) := by
      apply Fintype.sum_equiv e _ _
      intro i
      apply Fintype.sum_equiv e _ _
      intro j
      simp only [Equiv.symm_apply_apply]
    _ = ∑ s, ∑ i, ∑ t, ∑ j,
        X (e.symm (s,i)) (e.symm (t,j)) * Y (e.symm (t,j)) (e.symm (s,i)) := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ s, ∑ t, ∑ i, ∑ j,
        X (e.symm (s,i)) (e.symm (t,j)) * Y (e.symm (t,j)) (e.symm (s,i)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = _ := rfl

/-- Ordinary trace adjoint is preserved by the ACTUAL standard extension.
Local Heisenberg closure can therefore be amplified independently of GGS. -/
theorem extend_adjoint (e : K ≃ S × J)
    (F G : CMatrix J J →ₗ[ℂ] CMatrix J J)
    (hadj : ∀ O X, Matrix.trace (O * F X) = Matrix.trace (G O * X))
    (O X : CMatrix K K) :
    Matrix.trace (O * extend e F X) = Matrix.trace (extend e G O * X) := by
  rw [trace_mul_blocks e, trace_mul_blocks e]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [block_extend, block_extend]
  exact hadj _ _

/-- Real Hermitian restriction of an ACTUAL complex-linear physical map. -/
def hermitianMap (F : CMatrix J J →ₗ[ℂ] CMatrix J J) (hstar : StarPreserving F) :
    NativeClassicalWire.Hermitian J →ₗ[ℝ] NativeClassicalWire.Hermitian J where
  toFun h := ⟨F (NativeClassicalWire.matrix h), by
    change (F (NativeClassicalWire.matrix h))ᴴ = F (NativeClassicalWire.matrix h)
    rw [← hstar, NativeClassicalWire.matrix_hermitian h]⟩
  map_add' h k := by
    apply Subtype.ext
    exact F.map_add _ _
  map_smul' r h := by
    apply Subtype.ext
    change F (r • NativeClassicalWire.matrix h) = r • F (NativeClassicalWire.matrix h)
    exact F.map_smul_of_tower r _

end StandardExtension

section AlgebraAmplification
variable {M : Type u} {L : Type v} {A : Type w} {S : Type x} {P : Type*}
  [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
  [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [Fintype P] [DecidableEq P]
variable (label : M → L)

/-- Lab-layout lift retains the same original mediator M. -/
def mediatorLayout (e : P ≃ S × A) : (P × M) ≃ S × (A × M) where
  toFun i := ((e i.1).1, ((e i.1).2, i.2))
  invFun i := (e.symm (i.1, i.2.1), i.2.2)
  left_inv i := by cases i; simp
  right_inv i := by rcases i with ⟨s,a,m⟩; simp

def localCoefficient (e : P ≃ S × A) (E : L → CMatrix P P) (s t : S) : L → CMatrix A A :=
  fun a => (E a).submatrix (fun i => e.symm (s,i)) (fun j => e.symm (t,j))

theorem block_observable (e : P ≃ S × A) (E : L → CMatrix P P) (s t : S) :
    spectatorBlock (mediatorLayout e)
      (NativeClassicalWire.embedMatrix (fun m => E (label m))) s t =
      NativeClassicalWire.embedMatrix (fun m => localCoefficient e E s t (label m)) := by
  ext ⟨i,m⟩ ⟨j,n⟩
  by_cases hmn : m = n
  · subst n
    simp [spectatorBlock, mediatorLayout, NativeClassicalWire.embedMatrix,
      Matrix.blockDiagonal_apply, localCoefficient]
  · simp [spectatorBlock, mediatorLayout, NativeClassicalWire.embedMatrix,
      Matrix.blockDiagonal_apply, localCoefficient, hmn]

/-- The FULL complex observable algebra is preserved by actual amplification.
Output sector coefficients are constructed from all spectator matrix blocks;
there is no Hermitian-product-span or joint-invariance premise. -/
theorem extend_closed (e : P ≃ S × A)
    (G : CMatrix (A × M) (A × M) →ₗ[ℂ] CMatrix (A × M) (A × M))
    (hG : ∀ X, InObservableAlgebra label X → InObservableAlgebra label (G X)) :
    ∀ X, InObservableAlgebra label X →
      InObservableAlgebra label (extend (mediatorLayout e) G X) := by
  intro X hX
  obtain ⟨E, rfl⟩ := hX
  have hh : ∀ s t : S, ∃ d : L → CMatrix A A,
      G (NativeClassicalWire.embedMatrix (fun m => localCoefficient e E s t (label m))) =
        NativeClassicalWire.embedMatrix (fun m => d (label m)) := by
    intro s t
    exact hG _ ⟨localCoefficient e E s t, rfl⟩
  choose d hd using hh
  refine ⟨fun a i j => d (e i).1 (e j).1 a (e i).2 (e j).2, ?_⟩
  ext ⟨i,m⟩ ⟨j,n⟩
  change G (spectatorBlock (mediatorLayout e)
    (NativeClassicalWire.embedMatrix (fun m => E (label m))) (e i).1 (e j).1)
      ((e i).2,m) ((e j).2,n) = _
  rw [block_observable, hd]
  by_cases hmn : m = n
  · subst n
    simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply]
  · simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply, hmn]

end AlgebraAmplification

section EarnedPhysicalLetters
variable {M : Type u} {L : Type v} [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]
variable (label : M → L) (hs : Function.Surjective label)

/-- PhysicalA constructor from an arbitrary complex-linear channel and its
trace adjoint. Positivity/TP are ordinary local channel laws. The ONLY algebra
closure input concerns the LOCAL full observable algebra. Joint closure,
actual spectator action and the old joint invariant field are all derived. -/
def physicalAOfComplexChannel
    (F G : CMatrix (Qubit × M) (Qubit × M) →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M))
    (hF : StarPreserving F) (hG : StarPreserving G)
    (hp : NativeClassicalWire.PreservesPositive (hermitianMap F hF))
    (ht : ∀ h, NativeClassicalWire.unit (Qubit × M) (hermitianMap F hF h) =
      NativeClassicalWire.unit (Qubit × M) h)
    (hadj : ∀ O X, Matrix.trace (O * F X) = Matrix.trace (G O * X))
    (hclosed : ∀ X, InObservableAlgebra label X → InObservableAlgebra label (G X)) :
    PhysicalA label where
  localOperation := hermitianMap F hF
  jointOperation := hermitianMap (extend agLayout F) (extend_star agLayout F hF)
  positive := hp
  discard := ht
  local_rule := by
    intro b h
    apply Subtype.ext
    exact extend_place agLayout F (NativeClassicalWire.matrix b) (NativeClassicalWire.matrix h)
  invariant := by
    apply observableInvariant_of_matrix_heisenberg label hs
      (hermitianMap (extend agLayout F) (extend_star agLayout F hF))
      (hermitianMap (extend agLayout G) (extend_star agLayout G hG))
    · intro O tau
      exact congrArg Complex.re (extend_adjoint agLayout F G hadj
        (NativeClassicalWire.matrix O) (NativeClassicalWire.matrix tau))
    · intro O hO
      change InObservableAlgebra label (extend agLayout G (NativeClassicalWire.matrix O))
      exact extend_closed label (Equiv.prodComm Qubit Qubit) G hclosed
        (NativeClassicalWire.matrix O) hO

def physicalBOfComplexChannel
    (F G : CMatrix (Qubit × M) (Qubit × M) →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M))
    (hF : StarPreserving F) (hG : StarPreserving G)
    (hp : NativeClassicalWire.PreservesPositive (hermitianMap F hF))
    (ht : ∀ h, NativeClassicalWire.unit (Qubit × M) (hermitianMap F hF h) =
      NativeClassicalWire.unit (Qubit × M) h)
    (hadj : ∀ O X, Matrix.trace (O * F X) = Matrix.trace (G O * X))
    (hclosed : ∀ X, InObservableAlgebra label X → InObservableAlgebra label (G X)) :
    PhysicalB label where
  localOperation := hermitianMap F hF
  jointOperation := hermitianMap (extend bgLayout F) (extend_star bgLayout F hF)
  positive := hp
  discard := ht
  local_rule := by
    intro a h
    apply Subtype.ext
    exact extend_place bgLayout F (NativeClassicalWire.matrix a) (NativeClassicalWire.matrix h)
  invariant := by
    apply observableInvariant_of_matrix_heisenberg label hs
      (hermitianMap (extend bgLayout F) (extend_star bgLayout F hF))
      (hermitianMap (extend bgLayout G) (extend_star bgLayout G hG))
    · intro O tau
      exact congrArg Complex.re (extend_adjoint bgLayout F G hadj
        (NativeClassicalWire.matrix O) (NativeClassicalWire.matrix tau))
    · intro O hO
      change InObservableAlgebra label (extend bgLayout G (NativeClassicalWire.matrix O))
      exact extend_closed label (Equiv.refl (Qubit × Qubit)) G hclosed
        (NativeClassicalWire.matrix O) hO

end EarnedPhysicalLetters

section ArbitraryChannelBasisTransport
variable {M : Type u} {N : Type v} [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N]
open NativeMediatorBasisTransport

/-- Actual V^H T V coordinate map, on ALL original Hermitian inputs. -/
def toBasis (V : CMatrix M M) :
    NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M) :=
  NativeClassicalWire.conjugation (basisLift (N := N) V)ᴴ

def fromBasis (V : CMatrix M M) :
    NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M) :=
  NativeClassicalWire.conjugation (basisLift (N := N) V)

theorem from_toBasis (V : CMatrix M M) (hV : IsEncoding V)
    (h : NativeClassicalWire.Hermitian (N × M)) : fromBasis V (toBasis V h) = h := by
  apply Subtype.ext
  change basisLift V * ((basisLift V)ᴴ * NativeClassicalWire.matrix h * ((basisLift V)ᴴ)ᴴ) *
    (basisLift V)ᴴ = NativeClassicalWire.matrix h
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (basisLift V * (basisLift V)ᴴ) * NativeClassicalWire.matrix h *
        (basisLift V * (basisLift V)ᴴ) := by repeat rw [Matrix.mul_assoc]
    _ = _ := by rw [unitary_right _ (basisLift_valid V hV), Matrix.one_mul, Matrix.mul_one]

theorem to_fromBasis (V : CMatrix M M) (hV : IsEncoding V)
    (h : NativeClassicalWire.Hermitian (N × M)) : toBasis V (fromBasis V h) = h := by
  apply Subtype.ext
  change (basisLift V)ᴴ * (basisLift V * NativeClassicalWire.matrix h * (basisLift V)ᴴ) *
    ((basisLift V)ᴴ)ᴴ = NativeClassicalWire.matrix h
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((basisLift V)ᴴ * basisLift V) * NativeClassicalWire.matrix h *
        ((basisLift V)ᴴ * basisLift V) := by repeat rw [Matrix.mul_assoc]
    _ = _ := by rw [show (basisLift (N := N) V)ᴴ * basisLift (N := N) V = 1 from basisLift_valid (N := N) V hV,
        Matrix.one_mul, Matrix.mul_one]

def basisEquiv (V : CMatrix M M) (hV : IsEncoding V) :
    NativeClassicalWire.Hermitian (N × M) ≃ₗ[ℝ] NativeClassicalWire.Hermitian (N × M) where
  toLinearMap := toBasis V
  invFun := fromBasis V
  left_inv := from_toBasis V hV
  right_inv := to_fromBasis V hV

/-- General channel conjugation; this is not restricted to unitary opcodes. -/
def channelInBasis (V : CMatrix M M) (hV : IsEncoding V)
    (Phi : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M)) :
    NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M) :=
  (toBasis V).comp (Phi.comp (fromBasis V))

theorem channelInBasis_return (V : CMatrix M M) (hV : IsEncoding V)
    (Phi : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M))
    (h : NativeClassicalWire.Hermitian (N × M)) :
    channelInBasis V hV Phi (toBasis V h) = toBasis V (Phi h) := by
  change toBasis V (Phi (fromBasis V (toBasis V h))) = _
  rw [from_toBasis V hV]

theorem toBasis_positive (V : CMatrix M M) :
    NativeClassicalWire.PreservesPositive (toBasis (N := N) V) :=
  NativeClassicalWire.conjugation_positive _

theorem fromBasis_positive (V : CMatrix M M) :
    NativeClassicalWire.PreservesPositive (fromBasis (N := N) V) :=
  NativeClassicalWire.conjugation_positive _

theorem channelInBasis_positive (V : CMatrix M M) (hV : IsEncoding V)
    (Phi : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M))
    (hp : NativeClassicalWire.PreservesPositive Phi) :
    NativeClassicalWire.PreservesPositive (channelInBasis V hV Phi) := by
  intro h hh
  change (NativeClassicalWire.matrix
    (toBasis (N := N) V (Phi (fromBasis (N := N) V h)))).PosSemidef
  have hf : (NativeClassicalWire.matrix (fromBasis (N := N) V h)).PosSemidef :=
    fromBasis_positive (N := N) V h hh
  have hp' : (NativeClassicalWire.matrix (Phi (fromBasis (N := N) V h))).PosSemidef :=
    hp (fromBasis (N := N) V h) hf
  exact toBasis_positive (N := N) V (Phi (fromBasis (N := N) V h)) hp' 

theorem toBasis_discard (V : CMatrix M M) (hV : IsEncoding V)
    (h : NativeClassicalWire.Hermitian (N × M)) :
    NativeClassicalWire.unit (N × M) (toBasis V h) = NativeClassicalWire.unit (N × M) h :=
  NativeClassicalWire.conjugation_discard _ (unitary_adjoint _ (basisLift_valid V hV)) h

theorem fromBasis_discard (V : CMatrix M M) (hV : IsEncoding V)
    (h : NativeClassicalWire.Hermitian (N × M)) :
    NativeClassicalWire.unit (N × M) (fromBasis V h) = NativeClassicalWire.unit (N × M) h :=
  NativeClassicalWire.conjugation_discard _ (basisLift_valid V hV) h

theorem channelInBasis_discard (V : CMatrix M M) (hV : IsEncoding V)
    (Phi : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M))
    (ht : ∀ h, NativeClassicalWire.unit (N × M) (Phi h) = NativeClassicalWire.unit (N × M) h)
    (h : NativeClassicalWire.Hermitian (N × M)) :
    NativeClassicalWire.unit (N × M) (channelInBasis V hV Phi h) =
      NativeClassicalWire.unit (N × M) h := by
  change NativeClassicalWire.unit (N × M) (toBasis V (Phi (fromBasis V h))) = _
  rw [toBasis_discard V hV, ht, fromBasis_discard V hV]

theorem toBasis_actual_discard (V : CMatrix M M) (hV : IsEncoding V)
    (h : NativeClassicalWire.Hermitian (N × M)) :
    partialTraceRight (NativeClassicalWire.matrix (toBasis V h)) =
      partialTraceRight (NativeClassicalWire.matrix h) := by
  change partialTraceRight ((basisLift V)ᴴ * NativeClassicalWire.matrix h * ((basisLift V)ᴴ)ᴴ) = _
  rw [Matrix.conjTranspose_conjTranspose]
  exact partialTrace_basisConjugate V hV _

/-- Physical original restriction and section retain every original state. -/
def representedRestriction {L : Type*} [Fintype L] [DecidableEq L]
    (label : M → L) (V : CMatrix M M) :
    NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] (L → NativeClassicalWire.Hermitian N) :=
  (restrict label).comp (toBasis V)

def representedSection {L : Type*} [Fintype L] [DecidableEq L]
    (label : M → L) (V : CMatrix M M) :
    (L → NativeClassicalWire.Hermitian N) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M) :=
  (fromBasis V).comp (sectionMap label)

theorem representedRestriction_section {L : Type*} [Fintype L] [DecidableEq L]
    (label : M → L) (hs : Function.Surjective label) (V : CMatrix M M) (hV : IsEncoding V)
    (f : L → NativeClassicalWire.Hermitian N) :
    representedRestriction label V (representedSection label V f) = f := by
  change restrict label (toBasis V (fromBasis V (sectionMap label f))) = _
  rw [to_fromBasis V hV, restrict_section label hs]

theorem represented_actual_discard {L : Type*} [Fintype L] [DecidableEq L]
    (label : M → L) (V : CMatrix M M) (hV : IsEncoding V)
    (h : NativeClassicalWire.Hermitian (N × M)) :
    partialTraceRight (NativeClassicalWire.matrix h) =
      NativeClassicalWire.matrix (∑ a, representedRestriction label V h a) := by
  rw [← toBasis_actual_discard V hV h]
  exact actual_discard_dictionary label (toBasis V h)

end ArbitraryChannelBasisTransport

section MatrixBasisTransport
variable {M : Type u} {N : Type v} [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N]
open NativeMediatorBasisTransport

def matrixConjugation {K : Type*} [Fintype K] [DecidableEq K] (U : CMatrix K K) :
    CMatrix K K →ₗ[ℂ] CMatrix K K where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def matrixToBasis (V : CMatrix M M) :
    CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M) :=
  matrixConjugation (basisLift (N := N) V)ᴴ

def matrixFromBasis (V : CMatrix M M) :
    CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M) :=
  matrixConjugation (basisLift (N := N) V)

theorem matrixFrom_toBasis (V : CMatrix M M) (hV : IsEncoding V)
    (X : CMatrix (N × M) (N × M)) : matrixFromBasis V (matrixToBasis V X) = X := by
  change basisLift V * ((basisLift V)ᴴ * X * ((basisLift V)ᴴ)ᴴ) * (basisLift V)ᴴ = X
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (basisLift V * (basisLift V)ᴴ) * X * (basisLift V * (basisLift V)ᴴ) := by
      repeat rw [Matrix.mul_assoc]
    _ = _ := by rw [unitary_right _ (basisLift_valid V hV), Matrix.one_mul, Matrix.mul_one]

theorem matrixTo_fromBasis (V : CMatrix M M) (hV : IsEncoding V)
    (X : CMatrix (N × M) (N × M)) : matrixToBasis V (matrixFromBasis V X) = X := by
  change (basisLift V)ᴴ * (basisLift V * X * (basisLift V)ᴴ) * ((basisLift V)ᴴ)ᴴ = X
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((basisLift V)ᴴ * basisLift V) * X * ((basisLift V)ᴴ * basisLift V) := by
      repeat rw [Matrix.mul_assoc]
    _ = _ := by rw [show (basisLift (N := N) V)ᴴ * basisLift (N := N) V = 1 from basisLift_valid (N := N) V hV,
        Matrix.one_mul, Matrix.mul_one]

theorem matrixConjugation_star {K : Type*} [Fintype K] [DecidableEq K] (U : CMatrix K K) :
    StarPreserving (matrixConjugation U) := by
  intro X
  simp only [matrixConjugation, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Exact physical trace-dual basis transport, without any state restriction. -/
theorem trace_pair_toBasis (V : CMatrix M M) (O X : CMatrix (N × M) (N × M)) :
    Matrix.trace (O * matrixToBasis V X) = Matrix.trace (matrixFromBasis V O * X) := by
  change Matrix.trace (O * ((basisLift V)ᴴ * X * ((basisLift V)ᴴ)ᴴ)) =
    Matrix.trace ((basisLift V * O * (basisLift V)ᴴ) * X)
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = Matrix.trace ((O * (basisLift V)ᴴ * X) * basisLift V) := by
      repeat rw [Matrix.mul_assoc]
    _ = Matrix.trace (basisLift V * (O * (basisLift V)ᴴ * X)) := Matrix.trace_mul_comm _ _
    _ = _ := by repeat rw [Matrix.mul_assoc]

/-- General physical complex channel in the common basis. -/
def complexChannelInBasis (V : CMatrix M M)
    (F : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M)) :
    CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M) :=
  (matrixToBasis V).comp (F.comp (matrixFromBasis V))

theorem complexChannelInBasis_star (V : CMatrix M M)
    (F : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M))
    (hF : StarPreserving F) : StarPreserving (complexChannelInBasis V F) := by
  intro X
  change matrixConjugation (basisLift (N := N) V)ᴴ
      (F (matrixConjugation (basisLift (N := N) V) Xᴴ)) =
    (matrixConjugation (basisLift (N := N) V)ᴴ
      (F (matrixConjugation (basisLift (N := N) V) X)))ᴴ
  rw [matrixConjugation_star, hF, matrixConjugation_star]

theorem complexChannelInBasis_adjoint (V : CMatrix M M) (hV : IsEncoding V)
    (F G : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M))
    (hadj : ∀ O X, Matrix.trace (O * F X) = Matrix.trace (G O * X))
    (O X : CMatrix (N × M) (N × M)) :
    Matrix.trace (O * complexChannelInBasis V F X) =
      Matrix.trace (complexChannelInBasis V G O * X) := by
  change Matrix.trace (O * matrixToBasis V (F (matrixFromBasis V X))) =
    Matrix.trace (matrixToBasis V (G (matrixFromBasis V O)) * X)
  rw [trace_pair_toBasis, hadj]
  have h := trace_pair_toBasis V X (G (matrixFromBasis V O))
  rw [Matrix.trace_mul_comm X, Matrix.trace_mul_comm (matrixFromBasis V X)] at h
  exact h.symm

/-- Original full D-observable algebra in spectral coordinates, not a
coupling-coefficient condition. P6087/P6093 identify this with B(N) tensor D. -/
def InRepresentedObservableAlgebra {L : Type*} [Fintype L] [DecidableEq L]
    (label : M → L) (V : CMatrix M M) (X : CMatrix (N × M) (N × M)) : Prop :=
  InObservableAlgebra label (matrixToBasis V X)

theorem complexChannelInBasis_closed {L : Type*} [Fintype L] [DecidableEq L]
    (label : M → L) (V : CMatrix M M) (hV : IsEncoding V)
    (G : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M))
    (hG : ∀ X, InRepresentedObservableAlgebra label V X →
      InRepresentedObservableAlgebra label V (G X)) :
    ∀ X, InObservableAlgebra label X →
      InObservableAlgebra label (complexChannelInBasis V G X) := by
  intro X hX
  apply hG (matrixFromBasis V X)
  change InObservableAlgebra label (matrixToBasis V (matrixFromBasis V X))
  rw [matrixTo_fromBasis V hV]
  exact hX

/-- Actual Hermitian realization of the complex basis-transformed channel. -/
theorem hermitian_channelInBasis (V : CMatrix M M) (hV : IsEncoding V)
    (F : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M))
    (hF : StarPreserving F) :
    hermitianMap (complexChannelInBasis V F) (complexChannelInBasis_star V F hF) =
      channelInBasis V hV (hermitianMap F hF) := by
  apply LinearMap.ext
  intro h
  apply Subtype.ext
  rfl

theorem complexChannelInBasis_positive (V : CMatrix M M) (hV : IsEncoding V)
    (F : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M))
    (hF : StarPreserving F)
    (hp : NativeClassicalWire.PreservesPositive (hermitianMap F hF)) :
    NativeClassicalWire.PreservesPositive
      (hermitianMap (complexChannelInBasis V F) (complexChannelInBasis_star V F hF)) := by
  rw [hermitian_channelInBasis V hV F hF]
  exact channelInBasis_positive V hV _ hp

theorem complexChannelInBasis_discard (V : CMatrix M M) (hV : IsEncoding V)
    (F : CMatrix (N × M) (N × M) →ₗ[ℂ] CMatrix (N × M) (N × M))
    (hF : StarPreserving F)
    (ht : ∀ h, NativeClassicalWire.unit (N × M) (hermitianMap F hF h) =
      NativeClassicalWire.unit (N × M) h) :
    ∀ h, NativeClassicalWire.unit (N × M)
      (hermitianMap (complexChannelInBasis V F) (complexChannelInBasis_star V F hF) h) =
      NativeClassicalWire.unit (N × M) h := by
  rw [hermitian_channelInBasis V hV F hF]
  exact channelInBasis_discard V hV _ ht

end MatrixBasisTransport

section BasisSpectatorCoherence
variable {M : Type u} {A : Type v} {S : Type w} {P : Type x}
  [Fintype M] [DecidableEq M] [Fintype A] [DecidableEq A]
  [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
open NativeMediatorBasisTransport

theorem matrixToBasis_eq (V : CMatrix M M) (X : CMatrix (A × M) (A × M)) :
    matrixToBasis V X = basisConjugate (basisLift V) X := by
  change (basisLift V)ᴴ * X * ((basisLift V)ᴴ)ᴴ = basisConjugate (basisLift V) X
  rw [Matrix.conjTranspose_conjTranspose]
  rfl

theorem matrixFromBasis_eq (V : CMatrix M M) (X : CMatrix (A × M) (A × M)) :
    matrixFromBasis V X = matrixToBasis Vᴴ X := by
  rw [matrixToBasis_eq]
  change basisLift V * X * (basisLift V)ᴴ = (basisLift Vᴴ)ᴴ * X * basisLift Vᴴ
  rw [← basisLift_adjoint, Matrix.conjTranspose_conjTranspose]

/-- Basis change commutes with EVERY spectator block, including off-diagonal
spectator and mediator coherences. Reuses accepted all-complex coefficient
covariance; no product-input span or canonical state hypothesis. -/
theorem block_matrixToBasis (e : P ≃ S × A) (V : CMatrix M M)
    (X : CMatrix (P × M) (P × M)) (s t : S) :
    spectatorBlock (mediatorLayout e) (matrixToBasis V X) s t =
      matrixToBasis V (spectatorBlock (mediatorLayout e) X s t) := by
  rw [matrixToBasis_eq, matrixToBasis_eq]
  ext ⟨i,m⟩ ⟨j,n⟩
  change coefficient (basisConjugate (basisLift V) X) (e.symm (s,i)) (e.symm (t,j)) m n =
    coefficient (basisConjugate (basisLift V) (spectatorBlock (mediatorLayout e) X s t)) i j m n
  rw [coefficient_basisConjugate, coefficient_basisConjugate]
  rfl

theorem block_matrixFromBasis (e : P ≃ S × A) (V : CMatrix M M)
    (X : CMatrix (P × M) (P × M)) (s t : S) :
    spectatorBlock (mediatorLayout e) (matrixFromBasis V X) s t =
      matrixFromBasis V (spectatorBlock (mediatorLayout e) X s t) := by
  rw [matrixFromBasis_eq, matrixFromBasis_eq]
  exact block_matrixToBasis e Vᴴ X s t

theorem spectatorBlock_ext {J : Type*} {S : Type*} {K : Type*}
    [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K]
    (e : K ≃ S × J) {X Y : CMatrix K K}
    (h : ∀ s t, spectatorBlock e X s t = spectatorBlock e Y s t) : X = Y := by
  ext i j
  have he := congrArg (fun Z => Z (e i).2 (e j).2) (h (e i).1 (e j).1)
  change X (e.symm (e i)) (e.symm (e j)) = Y (e.symm (e i)) (e.symm (e j)) at he
  simpa only [Equiv.symm_apply_apply] using he

/-- Actual standard local extension commutes with the common mediator basis
on ALL complex matrices, not just product/section inputs or unitary opcodes. -/
theorem standard_basis_covariance (e : P ≃ S × A) (V : CMatrix M M) (hV : IsEncoding V)
    (F : CMatrix (A × M) (A × M) →ₗ[ℂ] CMatrix (A × M) (A × M))
    (X : CMatrix (P × M) (P × M)) :
    matrixToBasis V (extend (mediatorLayout e) F X) =
      extend (mediatorLayout e) (complexChannelInBasis V F) (matrixToBasis V X) := by
  apply spectatorBlock_ext (mediatorLayout e)
  intro s t
  rw [block_matrixToBasis, block_extend, block_extend, block_matrixToBasis]
  change matrixToBasis V (F (spectatorBlock (mediatorLayout e) X s t)) =
    matrixToBasis V (F (matrixFromBasis V (matrixToBasis V (spectatorBlock (mediatorLayout e) X s t))))
  rw [matrixFrom_toBasis V hV]

/-- The corresponding actual Hermitian channel return, in the original
physical spectator layout. -/
theorem hermitian_standard_basis_covariance (e : P ≃ S × A)
    (V : CMatrix M M) (hV : IsEncoding V)
    (F : CMatrix (A × M) (A × M) →ₗ[ℂ] CMatrix (A × M) (A × M))
    (hF : StarPreserving F) (h : NativeClassicalWire.Hermitian (P × M)) :
    toBasis V (hermitianMap (extend (mediatorLayout e) F) (extend_star _ F hF) h) =
      hermitianMap (extend (mediatorLayout e) (complexChannelInBasis V F))
        (extend_star _ _ (complexChannelInBasis_star V F hF)) (toBasis V h) := by
  apply Subtype.ext
  exact standard_basis_covariance e V hV F (NativeClassicalWire.matrix h)

end BasisSpectatorCoherence

section OriginalRepresentedWords
variable {M : Type u} {L : Type v} [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]
variable (label : M → L) (hs : Function.Surjective label)
  (V : CMatrix M M) (hV : IsEncoding V)

/-- Full original operational data. No finite-Kraus realization is required.
The fields are only the original LOCAL positive/TP channel, its ordinary
trace adjoint and local B(lab) tensor D Heisenberg law. Actual CP primitives
satisfy the independent channel/adjoint/positivity laws; no GGS/dictionary,
joint-law, final-return or SEP field appears. -/
structure RepresentedChannel where
  operation : CMatrix (Qubit × M) (Qubit × M) →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M)
  adjoint : CMatrix (Qubit × M) (Qubit × M) →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M)
  operation_star : StarPreserving operation
  adjoint_star : StarPreserving adjoint
  positive : NativeClassicalWire.PreservesPositive (hermitianMap operation operation_star)
  discard : ∀ h, NativeClassicalWire.unit (Qubit × M) (hermitianMap operation operation_star h) =
    NativeClassicalWire.unit (Qubit × M) h
  trace_adjoint : ∀ O X, Matrix.trace (O * operation X) = Matrix.trace (adjoint O * X)
  local_closed : ∀ X, InRepresentedObservableAlgebra label V X →
    InRepresentedObservableAlgebra label V (adjoint X)

/-- A/B typing is the only instruction alphabet; original M is retained. -/
inductive RepresentedLetter where
  | ag : RepresentedChannel label V → RepresentedLetter
  | bg : RepresentedChannel label V → RepresentedLetter

def representedBasisA (p : RepresentedChannel label V) : PhysicalA label :=
  physicalAOfComplexChannel label hs (complexChannelInBasis V p.operation)
    (complexChannelInBasis V p.adjoint)
    (complexChannelInBasis_star V p.operation p.operation_star)
    (complexChannelInBasis_star V p.adjoint p.adjoint_star)
    (complexChannelInBasis_positive V hV p.operation p.operation_star p.positive)
    (complexChannelInBasis_discard V hV p.operation p.operation_star p.discard)
    (complexChannelInBasis_adjoint V hV p.operation p.adjoint p.trace_adjoint)
    (complexChannelInBasis_closed label V hV p.adjoint p.local_closed)

def representedBasisB (p : RepresentedChannel label V) : PhysicalB label :=
  physicalBOfComplexChannel label hs (complexChannelInBasis V p.operation)
    (complexChannelInBasis V p.adjoint)
    (complexChannelInBasis_star V p.operation p.operation_star)
    (complexChannelInBasis_star V p.adjoint p.adjoint_star)
    (complexChannelInBasis_positive V hV p.operation p.operation_star p.positive)
    (complexChannelInBasis_discard V hV p.operation p.operation_star p.discard)
    (complexChannelInBasis_adjoint V hV p.operation p.adjoint p.trace_adjoint)
    (complexChannelInBasis_closed label V hV p.adjoint p.local_closed)

def representedBasisLetter : RepresentedLetter label V → PhysicalLetter label
  | .ag p => .ag (representedBasisA label hs V hV p)
  | .bg p => .bg (representedBasisB label hs V hV p)

def representedPhysical : RepresentedLetter label V →
    NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)
  | .ag p => hermitianMap (extend agLayout p.operation) (extend_star agLayout _ p.operation_star)
  | .bg p => hermitianMap (extend bgLayout p.operation) (extend_star bgLayout _ p.operation_star)

theorem represented_letter_covariance (p : RepresentedLetter label V)
    (h : NativeClassicalWire.Hermitian (Whole M)) :
    toBasis V (representedPhysical label V p h) =
      letterPhysical label (representedBasisLetter label hs V hV p) (toBasis V h) := by
  cases p with
  | ag p =>
    exact hermitian_standard_basis_covariance (Equiv.prodComm Qubit Qubit)
      V hV p.operation p.operation_star h
  | bg p =>
    exact hermitian_standard_basis_covariance (Equiv.refl (Qubit × Qubit))
      V hV p.operation p.operation_star h

/-- Original actual chronological word, every physical input. -/
theorem represented_word_covariance :
    ∀ (word : List (RepresentedLetter label V)) (h : NativeClassicalWire.Hermitian (Whole M)),
      toBasis V (physicalRun (representedPhysical label V) word h) =
        physicalRun (letterPhysical label)
          (word.map (representedBasisLetter label hs V hV)) (toBasis V h) := by
  intro word
  induction word with
  | nil => intro h; rfl
  | cons p word ih =>
    intro h
    change toBasis V (physicalRun (representedPhysical label V) word (representedPhysical label V p h)) = _
    rw [ih, represented_letter_covariance label hs V hV p h]
    rfl

/-- SAME independent original preparation with arbitrary mediator Density. -/
theorem represented_initial_covariance (rho : Density Path) (sigma : Density M) :
    toBasis V (HermitianGPTSeparability.product Path M
      (HermitianGPTSeparability.ofDensity rho) (HermitianGPTSeparability.ofDensity sigma)) =
      HermitianGPTSeparability.product Path M (HermitianGPTSeparability.ofDensity rho)
        (HermitianGPTSeparability.ofDensity (NativeMediatorBasisTransport.basisDensity V hV sigma)) := by
  apply Subtype.ext
  change matrixToBasis V (rho.tensor sigma).matrix =
    (rho.tensor (NativeMediatorBasisTransport.basisDensity V hV sigma)).matrix
  rw [matrixToBasis_eq]
  exact NativeMediatorBasisTransport.product_preparation_covariance V hV rho sigma

include hs hV

/-- Original represented physical AB exclusion, all finite words, arbitrary
label-changing/multiplicity channels and arbitrary original mediator density.
Every joint invariant and matrix/output bridge is earned in the construction.
The exact spectral algebra identification is the P6087/P6093 join. -/
theorem original_represented_separable (word : List (RepresentedLetter label V))
    (rho : Density Path) (hrho : Classification.SeparableMatrix rho.matrix) (sigma : Density M) :
    Classification.SeparableMatrix (partialTraceRight (NativeClassicalWire.matrix
      (physicalRun (representedPhysical label V) word
        (HermitianGPTSeparability.product Path M
          (HermitianGPTSeparability.ofDensity rho) (HermitianGPTSeparability.ofDensity sigma))))) := by
  rw [← toBasis_actual_discard V hV,
    represented_word_covariance label hs V hV,
    represented_initial_covariance V hV]
  exact same_physical_separable label hs
    (word.map (representedBasisLetter label hs V hV)) rho hrho
    (NativeMediatorBasisTransport.basisDensity V hV sigma)

end OriginalRepresentedWords

section ExactSpectralAlgebraJoin
variable {M : Type u} {N : Type v} [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N]
open NativeMediatorBasisTransport

/-- A statement about OBSERVABLES in the full composite algebra, never about
channel/Kraus/coupling coefficients. It identifies exactly B(N) tensor D. -/
theorem represented_observable_iff_coefficients_mem
    {n : ℕ} (label : M → Fin n) (V : CMatrix M M)
    (D : StarSubalgebra ℂ (CMatrix M M))
    (hD : ∀ Y : CMatrix M M, Y ∈ D ↔ ∃ c : Fin n → ℂ,
      Vᴴ * Y * V = Matrix.diagonal (fun m => c (label m)))
    (X : CMatrix (N × M) (N × M)) :
    InRepresentedObservableAlgebra label V X ↔
      ∀ i j : N, coefficient X i j ∈ D := by
  constructor
  · rintro ⟨F, hF⟩ i j
    apply (hD _).mpr
    refine ⟨fun a => F a i j, ?_⟩
    have hh := congrArg (fun Y => coefficient Y i j) hF
    change coefficient (matrixToBasis V X) i j =
      coefficient (NativeClassicalWire.embedMatrix (fun m => F (label m))) i j at hh
    rw [matrixToBasis_eq, coefficient_basisConjugate] at hh
    change Vᴴ * coefficient X i j * V = _ at hh
    rw [hh]
    ext m k
    change NativeClassicalWire.embedMatrix (fun m => F (label m)) (i,m) (j,k) =
      Matrix.diagonal (fun m => F (label m) i j) m k
    by_cases hmk : m = k
    · subst k
      simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply,
        Matrix.diagonal_apply]
    · simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply,
        Matrix.diagonal_apply, hmk]
  · intro hX
    have hh : ∀ i j : N, ∃ c : Fin n → ℂ,
        Vᴴ * coefficient X i j * V = Matrix.diagonal (fun m => c (label m)) :=
      fun i j => (hD _).mp (hX i j)
    choose c hc using hh
    refine ⟨fun a i j => c i j a, ?_⟩
    rw [matrixToBasis_eq]
    ext ⟨i,m⟩ ⟨j,k⟩
    have hi := coefficient_basisConjugate V X i j
    have he := congrArg (fun Y : CMatrix M M => Y m k) hi
    rw [show basisConjugate V (coefficient X i j) =
      Matrix.diagonal (fun m => c i j (label m)) from hc i j] at he
    change basisConjugate (basisLift V) X (i,m) (j,k) = _ at he
    rw [he]
    by_cases hmk : m = k
    · subst k
      simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    · simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply, Matrix.diagonal_apply, hmk]

/-- Exact tensor-sum form with the supplied minimal spectral projections. -/
theorem matrixFromBasis_tensor (V : CMatrix M M) (A : CMatrix N N) (B : CMatrix M M) :
    matrixFromBasis V (A ⊗ₖ B) = A ⊗ₖ (V * B * Vᴴ) := by
  change ((1 : CMatrix N N) ⊗ₖ V) * (A ⊗ₖ B) * ((1 : CMatrix N N) ⊗ₖ V)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- This consumes P6087's actual projection definition, retaining every rank. -/
theorem represented_observable_iff_spectral_tensor_sum
    {n : ℕ} (label : M → Fin n) (V : CMatrix M M) (hV : IsEncoding V)
    (X : CMatrix (N × M) (N × M)) :
    InRepresentedObservableAlgebra label V X ↔ ∃ E : Fin n → CMatrix N N,
      X = ∑ a, E a ⊗ₖ FiniteAlgebraSpectralPartition.spectralProjection label V a := by
  have hf (E : Fin n → CMatrix N N) :
      matrixFromBasis V (NativeClassicalWire.embedMatrix (fun m => E (label m))) =
        ∑ a, E a ⊗ₖ FiniteAlgebraSpectralPartition.spectralProjection label V a := by
    rw [FiniteAlgebraObservableIdentification.embed_label_tensor_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact matrixFromBasis_tensor V (E a) _
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨E, ?_⟩
    rw [← hf]
    have hh := congrArg (matrixFromBasis V) hE
    rw [matrixFrom_toBasis V hV] at hh
    exact hh
  · rintro ⟨E, hE⟩
    change InObservableAlgebra label (matrixToBasis V X)
    rw [hE, ← hf, matrixTo_fromBasis V hV]
    exact ⟨E, rfl⟩

end ExactSpectralAlgebraJoin

section SameOriginalBornReadout
variable {M : Type u} {N : Type v} {L : Type w}
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype L] [DecidableEq L]
open NativeMediatorBasisTransport

def representedEffect (label : M → L) (V : CMatrix M M) (e : L → ℝ) : CMatrix M M :=
  V * NativeClassicalWire.effectMatrix (e ∘ label) * Vᴴ

theorem representedEffect_toBasis (label : M → L) (V : CMatrix M M) (hV : IsEncoding V)
    (e : L → ℝ) : basisConjugate V (representedEffect label V e) =
      NativeClassicalWire.effectMatrix (e ∘ label) := by
  change Vᴴ * (V * NativeClassicalWire.effectMatrix (e ∘ label) * Vᴴ) * V = _
  calc
    _ = (Vᴴ * V) * NativeClassicalWire.effectMatrix (e ∘ label) * (Vᴴ * V) := by
      repeat rw [Matrix.mul_assoc]
    _ = _ := by rw [show Vᴴ * V = 1 from hV, Matrix.one_mul, Matrix.mul_one]

/-- Exact SAME physical output for every original scalar algebra effect and
EVERY full Hermitian input, before positivity/normalization are considered. -/
theorem represented_actual_effect (label : M → L) (V : CMatrix M M) (hV : IsEncoding V)
    (e : L → ℝ) (h : NativeClassicalWire.Hermitian (N × M)) :
    partialTraceRight (((1 : CMatrix N N) ⊗ₖ representedEffect label V e) * NativeClassicalWire.matrix h) =
      NativeClassicalWire.matrix (∑ a, e a • representedRestriction label V h a) := by
  rw [← partialTrace_basisConjugate V hV
    (((1 : CMatrix N N) ⊗ₖ representedEffect label V e) * NativeClassicalWire.matrix h)]
  rw [← basisConjugate_mul _ (basisLift_valid V hV), basisConjugate_tensor,
    representedEffect_toBasis label V hV]
  have hto : NativeClassicalWire.matrix (toBasis (N := N) V h) =
      basisConjugate (basisLift (N := N) V) (NativeClassicalWire.matrix h) := by
    change (basisLift V)ᴴ * NativeClassicalWire.matrix h * ((basisLift V)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]
    rfl
  rw [← hto]
  exact actual_effect_dictionary label e (toBasis V h)

/-- Scalar Born output is the trace of the SAME returned conditional state. -/
theorem represented_actual_born (label : M → L) (V : CMatrix M M) (hV : IsEncoding V)
    (e : L → ℝ) (h : NativeClassicalWire.Hermitian (N × M)) :
    (Matrix.trace (((1 : CMatrix N N) ⊗ₖ representedEffect label V e) * NativeClassicalWire.matrix h)).re =
      (Matrix.trace (NativeClassicalWire.matrix (∑ a, e a • representedRestriction label V h a))).re := by
  have ht := trace_partialTraceRight
    (((1 : CMatrix N N) ⊗ₖ representedEffect label V e) * NativeClassicalWire.matrix h)
  rw [represented_actual_effect label V hV] at ht
  exact (congrArg Complex.re ht).symm

end SameOriginalBornReadout

section OriginalDAlgebraEndpoint
variable {M : Type u} [Fintype M] [DecidableEq M]
open NativeMediatorBasisTransport

/-- The original standard full observable composite B(lab) tensor D. This
coefficient test concerns the TEST OBSERVABLE, not any physical primitive's
coupling/Kraus/operator coefficients. It permits all normalizers/instruments. -/
def InStandardObservableComposite (D : StarSubalgebra ℂ (CMatrix M M))
    (O : CMatrix (Qubit × M) (Qubit × M)) : Prop := ∀ i j, coefficient O i j ∈ D

structure AlgebraChannel (D : StarSubalgebra ℂ (CMatrix M M)) where
  operation : CMatrix (Qubit × M) (Qubit × M) →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M)
  adjoint : CMatrix (Qubit × M) (Qubit × M) →ₗ[ℂ] CMatrix (Qubit × M) (Qubit × M)
  operation_star : StarPreserving operation
  adjoint_star : StarPreserving adjoint
  positive : NativeClassicalWire.PreservesPositive (hermitianMap operation operation_star)
  discard : ∀ h, NativeClassicalWire.unit (Qubit × M) (hermitianMap operation operation_star h) =
    NativeClassicalWire.unit (Qubit × M) h
  trace_adjoint : ∀ O X, Matrix.trace (O * operation X) = Matrix.trace (adjoint O * X)
  local_observable_closed : ∀ O, InStandardObservableComposite D O →
    InStandardObservableComposite D (adjoint O)

inductive AlgebraLetter (D : StarSubalgebra ℂ (CMatrix M M)) where
  | ag : AlgebraChannel D → AlgebraLetter D
  | bg : AlgebraChannel D → AlgebraLetter D

def algebraPhysical (D : StarSubalgebra ℂ (CMatrix M M)) : AlgebraLetter D →
    NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)
  | .ag p => hermitianMap (extend agLayout p.operation) (extend_star agLayout _ p.operation_star)
  | .bg p => hermitianMap (extend bgLayout p.operation) (extend_star bgLayout _ p.operation_star)

def channelToSpectral {n : ℕ} (D : StarSubalgebra ℂ (CMatrix M M))
    (label : M → Fin n) (V : CMatrix M M)
    (hD : ∀ Y : CMatrix M M, Y ∈ D ↔ ∃ c : Fin n → ℂ,
      Vᴴ * Y * V = Matrix.diagonal (fun m => c (label m)))
    (p : AlgebraChannel D) : RepresentedChannel label V where
  operation := p.operation
  adjoint := p.adjoint
  operation_star := p.operation_star
  adjoint_star := p.adjoint_star
  positive := p.positive
  discard := p.discard
  trace_adjoint := p.trace_adjoint
  local_closed := by
    intro O hO
    apply (represented_observable_iff_coefficients_mem label V D hD _).mpr
    exact p.local_observable_closed O
      ((represented_observable_iff_coefficients_mem label V D hD O).mp hO)

def letterToSpectral {n : ℕ} (D : StarSubalgebra ℂ (CMatrix M M))
    (label : M → Fin n) (V : CMatrix M M)
    (hD : ∀ Y : CMatrix M M, Y ∈ D ↔ ∃ c : Fin n → ℂ,
      Vᴴ * Y * V = Matrix.diagonal (fun m => c (label m))) :
    AlgebraLetter D → RepresentedLetter label V
  | .ag p => .ag (channelToSpectral D label V hD p)
  | .bg p => .bg (channelToSpectral D label V hD p)

theorem original_algebra_word_identity {n : ℕ} (D : StarSubalgebra ℂ (CMatrix M M))
    (label : M → Fin n) (V : CMatrix M M)
    (hD : ∀ Y : CMatrix M M, Y ∈ D ↔ ∃ c : Fin n → ℂ,
      Vᴴ * Y * V = Matrix.diagonal (fun m => c (label m))) :
    ∀ (word : List (AlgebraLetter D)) (h : NativeClassicalWire.Hermitian (Whole M)),
      physicalRun (algebraPhysical D) word h =
        physicalRun (representedPhysical label V) (word.map (letterToSpectral D label V hD)) h := by
  intro word
  induction word with
  | nil => intro h; rfl
  | cons p word ih =>
    intro h
    change physicalRun (algebraPhysical D) word (algebraPhysical D p h) = _
    rw [ih]
    cases p <;> rfl

/-- Full finite commutative-algebra operational exclusion on the ORIGINAL
physical carrier, with its SAME full state, actual local standard channels,
arbitrary label changes/multiplicities and physical AB discard. This is a
SOURCE CANDIDATE, not a checked Lean completion. CP is used only through its
ordinary positive/star/trace-adjoint properties; the theorem is stronger for
this SEP-input endpoint and assumes no finite Kraus representation. -/
theorem original_commuting_algebra_exclusion
    (D : StarSubalgebra ℂ (CMatrix M M)) (hcomm : ∀ a b : D, a * b = b * a)
    (word : List (AlgebraLetter D)) (rho : Density Path)
    (hrho : Classification.SeparableMatrix rho.matrix) (sigma : Density M) :
    Classification.SeparableMatrix (partialTraceRight (NativeClassicalWire.matrix
      (physicalRun (algebraPhysical D) word (HermitianGPTSeparability.product Path M
        (HermitianGPTSeparability.ofDensity rho) (HermitianGPTSeparability.ofDensity sigma))))) := by
  obtain ⟨n, label, V, hs, hV, _hVr, hD⟩ :=
    FiniteAlgebraSpectralPartition.exists_starAlgebra_spectral_partition D hcomm
  have hh := original_represented_separable label hs V hV
    (word.map (letterToSpectral D label V hD)) rho hrho sigma
  rw [← original_algebra_word_identity D label V hD] at hh
  exact hh

end OriginalDAlgebraEndpoint
end SixBirdsQGGR.Mediation.FiniteAlgebraLocalBasisReturn

end
