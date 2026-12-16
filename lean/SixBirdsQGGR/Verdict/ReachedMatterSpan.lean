import SixBirdsQGGR.Mediation.EntangledMatterSpan
import SixBirdsQGGR.Verdict.Semantics

/-! The literal positive GIE observation returns both local block spans
of the matter density reached by the original native word. -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker

namespace SixBirdsQGGR.Verdict.ReachedMatterSpan
open ConcreteSemantics Mediation SpanningMatterReadout

theorem both_spans_of_positive_gie (m : Model) (r : Row)
    (hgie : r.gie = .pos) (hobs : ObsCompatible m r) :
    let matter := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix
    SpansLocal matter ∧
      SpansLocal (matter.submatrix (Equiv.prodComm (Fin 2) (Fin 2))
        (Equiv.prodComm (Fin 2) (Fin 2))) := by
  have signal := hobs.2.1
  rw [hgie] at signal
  change (1 / 100 : ℝ) + 1 / 1000 < entanglementSignal m at signal
  have pos : 0 < entanglementSignal m := lt_trans (by norm_num) signal
  exact EntangledMatterSpan.both_local_spans_of_positive_negativity
    (FrozenCarrier.nativeOutput m.core m.point).marginalRight pos

/-- On the same reached geometry fibre, an actual local continuation
that hides a mediator variation on the entangled output hides it on
every local input. The factorized native difference is supplied on
the original reached states. -/
theorem left_response_zero_of_positive_gie (m : Model) (r : Row)
    (hgie : r.gie = .pos) (hobs : ObsCompatible m r) (hG : DynamicsThroughG m)
    (word : List (Fin m.core.primitiveCount))
    (U : CMatrix (Fin 2 × Fin m.core.mediatorSize) (Fin 2 × Fin m.core.mediatorSize))
    (hword : ProcessEmbedding.circuit m.core.alphabet word = localLift (B := Fin 2) U)
    (j k : State m) (hg : geometry m j = geometry m k)
    (S : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
    (hdiff : j.val.1 - k.val.1 =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix ⊗ₖ S)
    (input : CMatrix (Fin 2) (Fin 2)) :
    partialTraceRight (U * (input ⊗ₖ S) * Uᴴ) = 0 := by
  let matter := (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix
  have spans : SpansLocal matter := (both_spans_of_positive_gie m r hgie hobs).1
  obtain ⟨decode, hdecode⟩ := hG word []
  have sources : (⟨geometry m j, j, rfl⟩ : Set.range (geometry m)) =
      ⟨geometry m k, k, rfl⟩ := Subtype.ext hg
  have equal := congrArg decode sources
  rw [hdecode j, hdecode k] at equal
  let V := ProcessEmbedding.circuit m.core.alphabet word
  have readout := congrArg (fun output : QValue × GValue m => output.1.1) equal
  change partialTraceRight (V * j.val.1 * Vᴴ) =
    partialTraceRight (V * k.val.1 * Vᴴ) at readout
  have traceSub (X Y : CMatrix (Classification.Path × Fin m.core.mediatorSize)
      (Classification.Path × Fin m.core.mediatorSize)) :
      partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
    ext a b
    simp [partialTraceRight, Matrix.sub_apply, Finset.sum_sub_distrib]
  have hidden :
      partialTraceRight (localLift (B := Fin 2) U * (matter ⊗ₖ S) *
        (localLift (B := Fin 2) U)ᴴ) = 0 := by
    change j.val.1 - k.val.1 = matter ⊗ₖ S at hdiff
    rw [← hdiff, ← hword]
    change partialTraceRight (V * (j.val.1 - k.val.1) * Vᴴ) = 0
    rw [Matrix.mul_sub, Matrix.sub_mul, traceSub, readout, sub_self]
  exact spanning_blocks_force_local_blindness matter spans U S hidden input

end SixBirdsQGGR.Verdict.ReachedMatterSpan

#print axioms SixBirdsQGGR.Verdict.ReachedMatterSpan.both_spans_of_positive_gie
#print axioms SixBirdsQGGR.Verdict.ReachedMatterSpan.left_response_zero_of_positive_gie
