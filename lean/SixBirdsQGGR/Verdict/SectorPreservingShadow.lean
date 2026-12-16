import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.OperatorAlgebra.BlockCenter
import SixBirdsQGGR.Process.FinalBlockChannels

/-! One all-word return in the frozen verdict semantics. Recover the
canonical dephased object from the quantum parent, and preserve its
sectors under each declared native gate and final context. -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder Matrix

namespace SixBirdsQGGR.Verdict.SectorPreservingShadow
open ConcreteSemantics Packages Process Mediation

private abbrev Native (m : Model) := Classification.Path × Fin m.core.mediatorSize

private def nativeSector (m : Model) (j : Native m) : Qubit :=
  mediatorOrderLabel m j.2

private theorem native_word_block (m : Model)
    (h : ∀ i, BlockKraus.BlockDiagonal (nativeSector m)
      (ProcessEmbedding.globalOperation m.core.alphabet i))
    (u : List (Fin m.core.primitiveCount)) :
    BlockKraus.BlockDiagonal (nativeSector m) (ProcessEmbedding.circuit m.core.alphabet u) := by
  change ProcessEmbedding.circuit m.core.alphabet u ∈ BlockCenter.blockAlgebra (nativeSector m)
  induction u with
  | nil => exact (BlockCenter.blockAlgebra (nativeSector m)).one_mem
  | cons i u ih =>
    exact (BlockCenter.blockAlgebra (nativeSector m)).mul_mem ih (h i)

private theorem native_conjugation_return (m : Model) (U X : CMatrix (Native m) (Native m))
    (h : BlockKraus.BlockDiagonal (nativeSector m) U) :
    nativeOrderPinch m (U * X * Uᴴ) = U * nativeOrderPinch m X * Uᴴ := by
  have pinched := BlockKraus.pinch_kraus (nativeSector m) (fun _ : Unit => U)
    (fun _ => h) X
  simpa [krausMap, nativeOrderPinch, nativeSector] using pinched

private theorem order_hermitian (m : Model) (j : State m) : j.val.2.IsHermitian := by
  obtain ⟨p, hp⟩ := j.property
  rw [← hp]
  exact (Process.switch_positive p.val.target (FrozenCarrier.orderControl m.core p.val)).isHermitian

/-- Equality of the canonical comparison objects survives every actual
native and final continuation word with sector-preserving letters. -/
theorem future_comparison_of_initial (m : Model)
    (hnative : ∀ i, BlockKraus.BlockDiagonal
      (fun p : Native m => mediatorOrderLabel m p.2)
      (ProcessEmbedding.globalOperation m.core.alphabet i))
    (hfinal : ∀ i r, BlockKraus.BlockDiagonal Prod.snd ((m.contexts i).operator r))
    (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (j k : State m) (same : comparison m j = comparison m k) :
    dephaseObject m (futureObject m u v j) = dephaseObject m (futureObject m u v k) := by
  apply Prod.ext
  · have h := congrArg Prod.fst same
    change nativeOrderPinch m j.val.1 = nativeOrderPinch m k.val.1 at h
    change nativeOrderPinch m (_ * j.val.1 * _) = nativeOrderPinch m (_ * k.val.1 * _)
    have blocks := native_word_block m hnative u
    rw [native_conjugation_return m _ _ blocks, native_conjugation_return m _ _ blocks, h]
  · have h := congrArg Prod.snd same
    change dephase j.val.2 = dephase k.val.2 at h
    let word : List FinalBlockChannels.Alphabet :=
      v.map (fun i => ⟨m.contexts i, hfinal i⟩)
    have next := FinalBlockChannels.raw_no_future_split _ _ (order_hermitian m j)
      (order_hermitian m k) h word
    simpa only [word, List.map_map, Function.comp_def] using next

/-- This comparison criterion returns both original parent readouts through
the quantum parent, for arbitrary lengths of the two actual alphabets. -/
theorem dynamics_through_quantum (m : Model)
    (hnative : ∀ i, BlockKraus.BlockDiagonal
      (fun p : Native m => mediatorOrderLabel m p.2)
      (ProcessEmbedding.globalOperation m.core.alphabet i))
    (hfinal : ∀ i r, BlockKraus.BlockDiagonal Prod.snd ((m.contexts i).operator r))
    (hcomparison : FiberConstant (quantum m) (comparison m)) :
    DynamicsThroughQ m := by
  intro u v
  have same_fibre : FiberConstant (quantum m)
      (fun j => (futureQuantum m u v j, futureGeometry m u v j)) := by
    intro j k h
    have he := future_comparison_of_initial m hnative hfinal u v j k (hcomparison j k h)
    have hQ := congrArg (quantumObject m) he
    have hG := congrArg (geometryObject m) he
    simp only [quantumObject_dephaseObject] at hQ
    simp only [geometryObject_dephaseObject] at hG
    exact Prod.ext hQ hG
  obtain ⟨f, hf⟩ := (factorsOnImage_iff_fiberConstant _ _).mpr same_fibre
  exact ⟨f, fun j => (hf j).symm⟩

theorem geometry_factors_through_quantum (m : Model)
    (hcomparison : FiberConstant (quantum m) (comparison m)) :
    FactorsOnImage (quantum m) (geometry m) := by
  apply (factorsOnImage_iff_fiberConstant _ _).mpr
  intro j k h
  have he := congrArg (geometryObject m) (hcomparison j k h)
  exact (comparison_parent_return m j).2.symm.trans
    (he.trans (comparison_parent_return m k).2)

/-- The finite comparison fit and the declared block laws supply precisely
the factor and dynamics slots of the original quantum-shadow predicate. -/
theorem quantum_shadow (m : Model)
    (hnative : ∀ i, BlockKraus.BlockDiagonal
      (fun p : Native m => mediatorOrderLabel m p.2)
      (ProcessEmbedding.globalOperation m.core.alphabet i))
    (hfinal : ∀ i r, BlockKraus.BlockDiagonal Prod.snd ((m.contexts i).operator r))
    (hcomparison : FiberConstant (quantum m) (comparison m))
    (lawful : ∃ d : Package m, BaseLawful m d)
    (quantumRecognition : RecognizesQuantum m) (geometryRecognition : RecognizesGeometry m)
    (preparation : PreparationReturn m) :
    ShadowQPredicate m :=
  ⟨geometry_factors_through_quantum m hcomparison, lawful,
    dynamics_through_quantum m hnative hfinal hcomparison,
    quantumRecognition, geometryRecognition, preparation⟩

end SixBirdsQGGR.Verdict.SectorPreservingShadow
