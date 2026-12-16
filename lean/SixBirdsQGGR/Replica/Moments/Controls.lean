import SixBirdsQGGR.Replica.Moments

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments.Controls
open FiniteDesign

def loopGraph : CutGraph.Graph Unit Unit := ⟨fun _ => (),fun _ => ()⟩
def noLeg : Empty→Unit := fun z => nomatch z
abbrev LoopLocal := Local loopGraph noLeg (fun _ : Unit => Fin 2) (fun _ : Empty => Fin 2) ()

/-- Both loop ports belong to the same vertex but are independent coordinates
of its full local Hilbert space, whose dimension is four rather than two. -/
def loopLocalEquiv : LoopLocal ≃ Fin 2×Fin 2 where
  toFun a := (a ⟨Sum.inl ((),false),rfl⟩,a ⟨Sum.inl ((),true),rfl⟩)
  invFun a := fun p => match p.val with
    | .inl (_,false) => a.1
    | .inl (_,true) => a.2
    | .inr z => nomatch z
  left_inv a := by
    funext p
    rcases p with ⟨p,hp⟩
    cases p with
    | inl e => rcases e with ⟨u,s⟩; cases u; cases s <;> rfl
    | inr z => exact nomatch z
  right_inv a := rfl

theorem loop_full_dimension : Fintype.card LoopLocal=4 := by
  rw [Fintype.card_congr loopLocalEquiv]
  norm_num

def badBasis : LoopLocal := loopLocalEquiv.symm (0,1)
def badSample : Sample loopGraph noLeg (fun _ : Unit => Fin 2) (fun _ : Empty => Fin 2) := by
  intro v
  cases v
  exact Sum.inl badBasis

theorem offdiagonal_loop_killed (k : Unit→Fin 2) (x : Empty→Fin 2) :
    view loopGraph noLeg (diagonalConfig k x) ()≠badBasis := by
  intro h
  have h0 := congrFun h ⟨Sum.inl ((),false),rfl⟩
  have h1 := congrFun h ⟨Sum.inl ((),true),rfl⟩
  change k ()=(0 : Fin 2) at h0
  change k ()=(1 : Fin 2) at h1
  exact zero_ne_one (h0.symm.trans h1)

theorem zero_native_amplitude (x : Empty→Fin 2) : amplitude loopGraph noLeg badSample x=0 := by
  unfold amplitude
  have hz : ∀ k : Unit→Fin 2,∏ v : Unit,FiniteDesign.vector (badSample v)
      (view loopGraph noLeg (diagonalConfig k x) v)=0 := by
    intro k
    simp [badSample,FiniteDesign.vector,offdiagonal_loop_killed k x]
  simp_rw [hz]
  simp

theorem zero_native_operator : boundaryOperator loopGraph noLeg badSample=0 := by
  ext x y
  simp [boundaryOperator,raw,Matrix.vecMulVec_apply,zero_native_amplitude]

theorem zero_sample_positive_probability :
    0<probability loopGraph noLeg badSample ∧ denominator (boundaryOperator loopGraph noLeg badSample)=0 := by
  refine ⟨probability_positive _ _ _,?_⟩
  rw [zero_native_operator,denominator,Matrix.trace_zero]
  norm_num

theorem samplewise_nonzero_rejected :
    ¬∀ s : Sample loopGraph noLeg (fun _ : Unit => Fin 2) (fun _ : Empty => Fin 2),
      boundaryOperator loopGraph noLeg s≠0 := by
  intro h
  exact h badSample zero_native_operator

theorem loop_single_port_dimension_rejected : Fintype.card LoopLocal≠2 := by
  rw [loop_full_dimension]
  norm_num

theorem epr_normalization_retained :
    (∑ p : Quad (Fin 2),edgeConstraint false true p)=2 ∧
    ((dim (Fin 2) : ℂ)⁻¹)^2*(∑ p : Quad (Fin 2),edgeConstraint false true p)=1/2 := by
  constructor
  · rw [internal_count]
    norm_num [dim]
  · rw [normalized_internal]
    norm_num [dim]

theorem missing_epr_normalization_rejected :
    (∑ p : Quad (Fin 2),edgeConstraint false true p)≠(1/2 : ℂ) := by
  rw [epr_normalization_retained.1]
  norm_num

theorem physical_boundary_field_retained :
    (∑ p : Fin 2×Fin 2,outputConstraint false true p)=2 ∧
    (∑ p : Fin 2×Fin 2,outputConstraint false false p)=4 := by
  constructor <;> rw [physical_count] <;> norm_num [dim]

theorem physical_field_deletion_rejected :
    (∑ p : Fin 2×Fin 2,outputConstraint false true p)≠(dim (Fin 2) : ℂ)^2 := by
  rw [physical_boundary_field_retained.1]
  norm_num [dim]
end SixBirdsQGGR.Replica.NativeMoments.Controls
