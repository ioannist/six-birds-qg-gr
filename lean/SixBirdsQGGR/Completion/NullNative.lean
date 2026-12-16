import SixBirdsQGGR.Completion.EarnedRows
import SixBirdsQGGR.Mediation.SeparableOperation

/-! No direct entangling gate can be hidden in a null description.
At zero coupling each letter splits. Cancel the entire word on the left,
then restrict the remaining tensor equation to one mediator coordinate.
This argument requires no bound on the alphabet, word length or mediator size.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Reasons
open Verdict Process Mediation Packages Verdict.ConcreteSemantics


open ProcessEmbedding

private theorem letter_split (m : Model) (hgen : GeneratorLaw m)
    (hz : m.force.coupling = 0) (c : Fin m.core.primitiveCount) :
    ∃ (X Y : CMatrix Qubit Qubit) (G : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)),
      globalOperation m.core.alphabet c = (X ⊗ₖ Y) ⊗ₖ G := by
  have ht : ∃ (U : CMatrix Qubit Qubit)
      (G : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)),
      m.core.alphabet.operation c = U ⊗ₖ G := by
    cases hc : m.gravityCode c with
    | false =>
      obtain ⟨U,G,_,_,he⟩ := (hgen c).2.2.2 hc
      exact ⟨U,G,he⟩
    | true =>
      refine ⟨1,1,?_⟩
      rw [(hgen c).2.2.1 hc, Matrix.one_kronecker_one]
      simp [hz]
  obtain ⟨U,G,h⟩ := ht
  rcases globalOperation_local m.core.alphabet c with ha | hb
  · refine ⟨U,1,G,?_⟩
    rw [ha,h]
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨x,y⟩,j⟩
    change (1 : CMatrix Qubit Qubit) b y * (U a x * G i j) =
      U a x * (1 : CMatrix Qubit Qubit) b y * G i j
    ring
  · refine ⟨1,U,G,?_⟩
    rw [hb,h]
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨x,y⟩,j⟩
    change (1 : CMatrix Qubit Qubit) a x * (U b y * G i j) =
      (1 : CMatrix Qubit Qubit) a x * U b y * G i j
    exact (mul_assoc _ _ _).symm

theorem word_split (m : Model) (hgen : GeneratorLaw m) (hz : m.force.coupling = 0)
    (w : List (Fin m.core.primitiveCount)) :
    ∃ (X Y : CMatrix Qubit Qubit) (G : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize)),
      circuit m.core.alphabet w = (X ⊗ₖ Y) ⊗ₖ G := by
  induction w with
  | nil =>
    refine ⟨1,1,1,?_⟩
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    rfl
  | cons c w ih =>
    obtain ⟨U,V,G,hw⟩ := ih
    obtain ⟨A,B,F,hc⟩ := letter_split m hgen hz c
    exact ⟨U*A,V*B,G*F,by
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← hw, ← hc]
      rfl⟩

theorem direct_split (m : Model) (hgen : GeneratorLaw m) (hn : NullDescription m)
    (d : FrozenCarrier.DirectPrimitive) (hd : m.core.direct = some d) :
    ∃ A B : CMatrix Qubit Qubit, d.operation = A ⊗ₖ B := by
  obtain ⟨U,V,G,hw⟩ := word_split m hgen hn.1 m.core.word
  obtain ⟨A,B,F,_,_,_,hab⟩ := hn.2.1
  unfold fullNativeCircuit at hab
  rw [hd] at hab
  have hc := congrArg (fun S => (circuit m.core.alphabet m.core.word)ᴴ * S) hab
  dsimp only at hc
  rw [← Matrix.mul_assoc,
    show (circuit m.core.alphabet m.core.word)ᴴ * circuit m.core.alphabet m.core.word = 1 from
      circuit_valid _ _, Matrix.one_mul,hw,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul] at hc
  let k : Fin m.core.mediatorSize := ⟨0,m.core.mediator_positive⟩
  refine ⟨((Gᴴ * F) k k) • (Uᴴ * A),Vᴴ * B,?_⟩
  ext i j
  have hx := congrArg (fun T => T (i,k) (j,k)) hc
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,mul_one] at hx
  rw [hx, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem direct_excluded (r : Row) (m : Model) (hb : m ∈ B r) (ht : Earned.tests r m)
    (hn : NullDescription m) : r.mechanism ≠ .direct := by
  intro hd
  obtain ⟨d,hslot,x,y,hne⟩ := ht.2 hd
  obtain ⟨A,B,he⟩ := direct_split m hb.2.1.2.2.1 hn d hslot
  apply hne
  have ht' := ((x.tensor y).encode d.operation d.unitary).trace_one
  change Matrix.trace (d.operation * (x.tensor y).matrix * d.operationᴴ) = 1 at ht'
  change Classification.SeparableMatrix (d.operation * (x.tensor y).matrix * d.operationᴴ)
  rw [he] at ht' ⊢
  exact SeparableOperation.separable_local_congruence A B _ (Classification.product_density_separable x y)
    x y ht'

theorem native_product (m : Model) (hn : NullDescription m)
    (hp : Classification.SeparableMatrix m.point.matter.matrix) :
    Classification.SeparableMatrix (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨A,B,G,_,_,hG,hprod⟩ := hn.2.1
  have h : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      SeparableOperation.localCongruence A B m.point.matter.matrix := by
    rw [← nativeMatterChannel_density_return m m.point.matter]
    change partialTraceRight (fullNativeCircuit m * (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
      (fullNativeCircuit m)ᴴ) = _
    rw [hprod,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    ext i j
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    rw [show (∑ k, (G * m.point.mediator.matrix * Gᴴ) k k) = 1 from
      (m.point.mediator.encode G hG).trace_one, mul_one]
    rfl
  have ht := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.trace_one
  rw [h] at ht ⊢
  exact SeparableOperation.separable_local_congruence A B _ hp (Density.basis 0) (Density.basis 0) ht

end SixBirdsQGGR.Completion.Reasons
