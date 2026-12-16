import SixBirdsQGGR.Foundation.BlockKraus
import SixBirdsQGGR.Process.ContinuationHS
import SixBirdsQGGR.Process.FinalInstrumentControls

/-! Non-recombination control on an explicit nontrivial alphabet: all complete
final channels with sector-preserving Kraus operators. Computational dephasing
is an actual member. The native observation span is invariant under all words. -/
noncomputable section
namespace SixBirdsQGGR.Process.FinalBlockChannels
open BlockKraus FinalOperations ContinuationHS QuantumObservability

theorem lift_block (K : CMatrix Final Final) (hK : BlockDiagonal Prod.snd K) :
    BlockDiagonal controlLabel (lift K) := by
  intro i j hij
  change K (finalIndex i) (finalIndex j) *
    (1 : CMatrix Lab Lab) (labIndex i) (labIndex j) = 0
  rw [hK _ _ hij,zero_mul]

def Alphabet := {C : KrausChannel Final // ∀ r, BlockDiagonal Prod.snd (C.operator r)}

def restricted (a : Alphabet) : HS.HermitianSpace Wire →L[ℝ] HS.HermitianSpace Wire :=
  schrodinger a.val

theorem native_invariant : Observability.Invariant (heisenberg restricted) native := by
  exact heisenberg_invariant (fun a : Alphabet => liftChannel a.val) controlLabel
    (fun a r => lift_block _ (a.property r))

theorem closure_eq_native : Observability.closure (heisenberg restricted) native = native :=
  QuantumObservability.closure_eq_initial_of_invariant restricted controlLabel native_invariant

theorem no_future_split (ρ σ : HS.HermitianSpace Wire)
    (he : HS.pinch controlLabel ρ = HS.pinch controlLabel σ) (u : List Alphabet) :
    HS.pinch controlLabel (forward restricted u ρ) = HS.pinch controlLabel (forward restricted u σ) := by
  apply (closure_iff_future_pinched restricted controlLabel ρ σ).mp _ u
  change Observability.closure (heisenberg restricted) native ≤ (stateDifference ρ σ).ker
  rw [closure_eq_native]
  intro x hx
  exact (native_readout_iff controlLabel ρ σ).mp he x hx

theorem sector_effect_block (c : Qubit) : BlockDiagonal Prod.snd (sectorEffect c) := by
  intro f g hfg
  have hne : f ≠ g := fun h => hfg (congrArg Prod.snd h)
  simp [sectorEffect,Matrix.diagonal_apply,hne]

def computational : Alphabet := ⟨computationalInstrument.channel,by
  intro r
  exact sector_effect_block _⟩

theorem computational_update (W : CMatrix Wire Wire) :
    apply computational.val.operator W = dephase W := by
  ext i j
  change krausMap (KrausChannel.ofFamily computationalInstrument.totalFamily
    computationalInstrument.total_complete).operator (block W (labIndex i) (labIndex j))
      (finalIndex i) (finalIndex j) = _
  rw [KrausChannel.ofFamily_krausMap]
  exact congrArg (fun A : CMatrix Wire Wire => A i j) (computational_total W)

theorem forward_restricted (u : List Alphabet) (ρ : HS.HermitianSpace Wire) :
    forward restricted u ρ = forward schrodinger (u.map Subtype.val) ρ := by
  induction u generalizing ρ with
  | nil => rfl
  | cons a u ih => exact ih _

theorem raw_no_future_split (W V : CMatrix Wire Wire) (hW : W.IsHermitian) (hV : V.IsHermitian)
    (he : dephase W = dephase V) (u : List Alphabet) :
    dephase (Continuation.run W (u.map Subtype.val)) =
      dephase (Continuation.run V (u.map Subtype.val)) := by
  have hp : HS.pinch controlLabel (rawState W hW) = HS.pinch controlLabel (rawState V hV) := by
    apply HS.toMatrix_injective
    exact he
  have hf := congrArg HS.toMatrix (no_future_split _ _ hp u)
  simpa only [HS.toMatrix_pinch,forward_restricted,forward_matrix,raw_state_matrix,pinching_return]
    using hf

end SixBirdsQGGR.Process.FinalBlockChannels
