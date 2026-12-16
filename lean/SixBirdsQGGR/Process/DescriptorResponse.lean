import SixBirdsQGGR.Process.DescriptorGuardedFinal

/-! Counterfactual q probes are fresh invocations, not repeated physical lab
calls on a completed Memory. A source plus one finite CP descriptor retains
all final-prefix response information. Protocol syntax remains an external
label; equal channels do not identify those original labels. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
open LocalOperation Operational.History.Output

@[ext] structure ResponseState where
  source : Source
  descriptor : Signature (I:=Final) (O:=Final)

abbrev ResponseAmbient := (Qubit → ℂ) × CMatrix Qubit Qubit × CMatrix (Final×Final) (Final×Final)

def responseCoordinates (q : ResponseState) : ResponseAmbient :=
  (q.source.target,q.source.control.matrix,q.descriptor.val)

theorem response_ambient_finite : FiniteDimensional ℝ ResponseAmbient := inferInstance

theorem responseCoordinates_injective : Function.Injective responseCoordinates := by
  intro s t h
  simp only [responseCoordinates,Prod.mk.injEq] at h
  rcases h with ⟨hψ,hρ,hΦ⟩
  have hm : coordinates (prepare s.source true)=coordinates (prepare t.source true) := by
    simp only [coordinates,prepare]
    rw [hψ,hρ]
  have hs : s.source=t.source := congrArg Memory.source (coordinates_injective hm)
  exact ResponseState.ext hs (Subtype.ext hΦ)

def identityFinal : History Final Final := ofFamily (fun _ : Unit => (1:CMatrix Final Final))

def freshResponse (p : Source) : ResponseState := ⟨p,identityFinal.signature⟩
def resetResponse (_q : ResponseState) (p : Source) : ResponseState := freshResponse p

def updateResponse (q : ResponseState) (g : History Final Final) : ResponseState :=
  {q with descriptor := postSignature g q.descriptor}

def responseWord (q : ResponseState) : List (History Final Final) → ResponseState
  | [] => q
  | g::u => responseWord (updateResponse q g) u

/-- This actual evaluator always creates a fresh legal two-slot invocation.
The same source/CP-prefix state is fixed before every choice of q's probes. -/
def responseOutput {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (q : ResponseState) (I : Instrument A) (J : Instrument B) (a : A) (b : B) : CMatrix Final Final :=
  (realize q.descriptor).output (execute q.source I J a b)

def responseMatrix (q : ResponseState) : CMatrix Wire Wire :=
  FinalOperations.apply (realize q.descriptor).operator (switch q.source.target q.source.control.matrix)

theorem response_output_return {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (q : ResponseState) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    responseOutput q I J a b=processOutput (I.operation a).val (J.operation b).val (responseMatrix q) := by
  rw [responseOutput,execute_return,responseMatrix,process_output_update]
  exact (evolve_return _ _).symm

theorem realize_post_output (Φ : Signature (I:=Final) (O:=Final))
    (g : History Final Final) (X : CMatrix Final Final) :
    (realize (postSignature g Φ)).output X=g.output ((realize Φ).output X) := by
  have h : (realize (postSignature g Φ)).signature=(compose g (realize Φ)).signature :=
    realize_signature (postSignature g Φ)
  rw [(signature_eq_iff_output _ _).mp h X,compose_output]

/-- All probe choices remain universally quantified after an abstract update. -/
theorem response_update_square {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (q : ResponseState) (g : History Final Final) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    responseOutput (updateResponse q g) I J a b=g.output (responseOutput q I J a b) :=
  realize_post_output q.descriptor g _

private theorem block_response (q : ResponseState) (i j : Lab) :
    FinalOperations.block (responseMatrix q) i j=
      (realize q.descriptor).output (FinalOperations.block
        (switch q.source.target q.source.control.matrix) i j) := by
  ext f g
  rfl

theorem response_representation_update (q : ResponseState) (g : History Final Final) :
    responseMatrix (updateResponse q g)=FinalOperations.apply g.operator (responseMatrix q) := by
  ext i j
  change (realize (postSignature g q.descriptor)).output
    (FinalOperations.block (switch q.source.target q.source.control.matrix) (labIndex i) (labIndex j))
      (finalIndex i) (finalIndex j)=
    g.output (FinalOperations.block (responseMatrix q) (labIndex i) (labIndex j))
      (finalIndex i) (finalIndex j)
  rw [realize_post_output,block_response]

theorem responseWord_append (q : ResponseState) (u v : List (History Final Final)) :
    responseWord q (u++v)=responseWord (responseWord q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons g u ih => exact ih (updateResponse q g)

theorem responseWord_output {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (q : ResponseState) (u : List (History Final Final)) (I : Instrument A) (J : Instrument B)
    (a : A) (b : B) :
    responseOutput (responseWord q u) I J a b=wordLinear u (responseOutput q I J a b) := by
  induction u generalizing q with
  | nil => rfl
  | cons g u ih =>
    rw [responseWord,ih,response_update_square]
    rfl

theorem resetResponse_independent (q r : ResponseState) (p : Source) :
    resetResponse q p=resetResponse r p := rfl

theorem resetResponse_composition (q : ResponseState) (p r : Source) :
    resetResponse (resetResponse q p) r=resetResponse q r := rfl

/-- Equal finite prefix descriptors agree on every retuned probe and full
quantum readout, without erasing their separately retained protocol labels. -/
theorem response_prefix_congr {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (s t : ResponseState) (hs : s.source=t.source) (hp : s.descriptor=t.descriptor)
    (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    responseOutput s I J a b=responseOutput t I J a b := by
  simp only [responseOutput,hs,hp]

end SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
