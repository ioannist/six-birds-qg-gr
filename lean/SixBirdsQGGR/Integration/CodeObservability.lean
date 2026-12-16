import SixBirdsQGGR.OperatorAlgebra.Classification
import SixBirdsQGGR.OperatorAlgebra.HierarchyOrder
import SixBirdsQGGR.OperatorAlgebra.RelativeTransport
import SixBirdsQGGR.Codes.RecoveredNormalForm
import SixBirdsQGGR.Join.Invariant
import SixBirdsQGGR.Join.Blindness
import SixBirdsQGGR.Adequacy.LinearRepair
import SixBirdsQGGR.Integration.CodeMediation

/-! Component 1 of the ORIGINAL finite conditional integration theorem.
The normal-frame carrier is the arbitrary occupied finite direct sum
`Σ a, A a × B a`. Physical recovery is the strong, adjoint-compatible recovery
premise on an arbitrary isometric encoder, not an assumed encoder normal form.
`q` is actual sector pinching. Every finite word in the declared Kraus alphabet
is allowed. The nonlinear target, future native observable and linear witness
are separate data; none supplies the other's gap. Arbitrary represented-algebra
extraction and relative product identifications are exposed at their exact APIs.
No common graph/tensor/mediator model is asserted by this module. -/
noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace
namespace SixBirdsQGGR.Integration.CodeObservability
open QuantumObservability
open SixBirdsNeedles.XiCore

section Observations
variable {ι X U : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

abbrev q (labels : ι → X) (ρ : Density ι) := pinching labels ρ.matrix
abbrev W0 (labels : ι → X) := LinearMap.range (HS.pinch labels)
abbrev Wstar (C : U → KrausChannel ι) (labels : ι → X) :=
  Observability.closure (heisenberg (fun u => (C u).onHS)) (W0 labels)

/-- The same Xi on the genuine Hilbert direct-sum supplement response space.
All carrier arguments are explicit to keep instance elaboration finite. -/
abbrev jointResidual {k m : ℕ} (labels : ι → X)
    (D : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin k))
    (M : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  xi (𝕜 := ℝ) (E := HS.TracelessSpace ι)
    (F := WithLp 2 (HS.TracelessSpace ι × EuclideanSpace ℝ (Fin m)))
    (G := EuclideanSpace ℝ (Fin k)) D
    (joint (𝕜 := ℝ) (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
      (H := EuclideanSpace ℝ (Fin m)) (Adequacy.native labels) M)

/-- The HS witness is exactly the real trace expectation difference on densities. -/
theorem density_difference_trace (ρ σ : Density ι) (O : HS.HermitianSpace ι) :
    stateDifference (stateOfDensity ρ) (stateOfDensity σ) O =
      Strictness.expectation (HS.toMatrix O) ρ -
        Strictness.expectation (HS.toMatrix O) σ := by
  change inner ℝ (stateOfDensity ρ - stateOfDensity σ) O = _
  rw [inner_sub_left, HS.inner_eq_trace, HS.inner_eq_trace]
  rfl

/-- A CURRENT q-split pair and a FUTURE q-visible trace gap force strict growth.
O is Hermitian by its carrier, and lies in the INITIAL native observable space.
No arbitrary target-functional gap is used in this argument. -/
theorem future_visible_strict (C : U → KrausChannel ι) (labels : ι → X)
    (ρ σ : Density ι) (hnow : q labels ρ = q labels σ)
    (w : List U) (O : HS.HermitianSpace ι) (hO : O ∈ W0 labels)
    (hgap : 0 < |Strictness.expectation (HS.toMatrix O) (forwardDensity C w ρ) -
      Strictness.expectation (HS.toMatrix O) (forwardDensity C w σ)|) :
    W0 labels < Wstar C labels := by
  have hp : HS.pinch labels (stateOfDensity ρ) =
      HS.pinch labels (stateOfDensity σ) := by
    apply HS.toMatrix_injective
    exact hnow
  have hz := (native_readout_iff labels (stateOfDensity ρ) (stateOfDensity σ)).mp hp
  refine lt_of_le_of_ne (Observability.initial_le_closure _ _) ?_
  intro he
  have hc : Wstar C labels ≤ (stateDifference (stateOfDensity ρ) (stateOfDensity σ)).ker := by
    rw [← he]
    exact hz
  have hf := (Observability.future_readout_iff _ _ _).mp hc w O hO
  rw [← difference_after_forward] at hf
  rw [← stateOfDensity_forward, ← stateOfDensity_forward, density_difference_trace] at hf
  rw [hf, abs_zero] at hgap
  exact (lt_irrefl 0) hgap

/-- The accepted invariant-protocol control forbids future native revelation,
without making any statement about an arbitrary nonlinear evolved target. -/
theorem invariant_no_future_gap (C : U → KrausChannel ι) (labels : ι → X)
    (hinv : Observability.Invariant (heisenberg (fun u => (C u).onHS)) (W0 labels))
    (ρ σ : Density ι) (hnow : q labels ρ = q labels σ) :
    Wstar C labels = W0 labels ∧
    ∀ w : List U, q labels (forwardDensity C w ρ) = q labels (forwardDensity C w σ) := by
  have he := closure_eq_initial_of_invariant (fun u => (C u).onHS) labels hinv
  refine ⟨he, (closure_iff_future_density C labels ρ σ).mp ?_⟩
  rw [he]
  have hp : HS.pinch labels (stateOfDensity ρ) =
      HS.pinch labels (stateOfDensity σ) := by
    apply HS.toMatrix_injective
    exact hnow
  exact (native_readout_iff labels (stateOfDensity ρ) (stateOfDensity σ)).mp hp

/-- Independent evolved-target blindness: an arbitrary nonlinear real target is
allowed, but is not identified with an observable or a residual map. -/
theorem target_blindness (labels : ι → X) (ρ σ : Density ι)
    (hnow : q labels ρ = q labels σ) (F : Density ι → ℝ)
    (evolve : Density ι → Density ι) (γF : ℝ)
    (hγ : γF = |F (evolve ρ) - F (evolve σ)|) (hpos : 0 < γF) :
    ∀ predictor : CMatrix ι ι → ℝ,
      γF / 2 ≤ max |F (evolve ρ) - predictor (q labels ρ)|
        |F (evolve σ) - predictor (q labels σ)| ∧
      0 < max |F (evolve ρ) - predictor (q labels ρ)|
        |F (evolve σ) - predictor (q labels σ)| := by
  intro predictor
  have hb := predictor_half_gap (q labels) (F ∘ evolve) ρ σ hnow predictor
  change |F (evolve ρ) - F (evolve σ)| / 2 ≤ _ at hb
  rw [← hγ] at hb
  exact ⟨hb, lt_of_lt_of_le (half_pos hpos) hb⟩

/- Native traceless-Hermitian L and a separately declared finite linear D give
PSD/nonzero Xi, an exactly adequate row-selected repair M=R D PkerL, the singular
Schur return, and a lower bound against EVERY exact scalar linear supplement. -/
/-- Full original residual/selected-row/Schur/minimality output, transparently
factored to separate statement elaboration from its checked derivation. -/
def LinearRepairConclusion {k : ℕ} (labels : ι → X)
    (D : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin k)) : Prop :=
    Loewner 0 (Adequacy.residual labels D) ∧
    Adequacy.residual labels D ≠ 0 ∧
    (∃ idx : Fin (MinimumRepair.hiddenRank (Adequacy.native labels).toLinearMap D.toLinearMap)
        ↪ Fin k,
      LinearIndependent ℝ (MinimumRepair.coordinateRows (E := HS.TracelessSpace ι)
        (MinimumRepair.residualCoordinates (E := HS.TracelessSpace ι)
          (F := HS.TracelessSpace ι) (Adequacy.native labels) D) ∘ idx) ∧
      jointResidual labels D (MinimumRepair.addedMeasurement (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
          (Adequacy.native labels) D idx) = 0 ∧
      Adequacy.residual labels D -
        conditionalCross D (MinimumRepair.addedMeasurement (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
          (Adequacy.native labels) D idx)
          (Adequacy.native labels) ∘L
        pinv (Adequacy.residual labels
          (MinimumRepair.addedMeasurement (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
          (Adequacy.native labels) D idx)) ∘L
        (conditionalCross D (MinimumRepair.addedMeasurement (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
          (Adequacy.native labels) D idx)
          (Adequacy.native labels)).adjoint = 0) ∧
    (∀ (m : ℕ) (M : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin m)),
      jointResidual labels D M = 0 →
      MinimumRepair.hiddenRank (Adequacy.native labels).toLinearMap D.toLinearMap ≤ m)

theorem linear_residual_repair {k : ℕ} (labels : ι → X)
    (D : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hhidden : ¬ (Adequacy.native labels).ker ≤ D.ker) : LinearRepairConclusion labels D := by
  obtain ⟨idx, hi, hz⟩ := MinimumRepair.native_minimum_repair (ι := ι) (X := X) (k := k) labels D
  refine ⟨Adequacy.residual_nonnegative labels D,
    (Adequacy.residual_nonzero_iff_kernel labels D).mpr hhidden, ⟨idx, hi, hz, ?_⟩, ?_⟩
  · have hchain := Adequacy.native_chain_rule (ι := ι) (X := X)
      (G := EuclideanSpace ℝ (Fin k))
      (H := EuclideanSpace ℝ (Fin (MinimumRepair.hiddenRank
        (Adequacy.native labels).toLinearMap D.toLinearMap))) labels D
      (MinimumRepair.addedMeasurement (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
          (Adequacy.native labels) D idx)
    rw [← hchain]
    exact hz
  · intro m M hm
    exact MinimumRepair.any_exact_repair_lower_bound (E := HS.TracelessSpace ι)
      (F := HS.TracelessSpace ι) (Adequacy.native labels) D M hm
end Observations

section WedgeCode
variable {α P Q : Type*} [Fintype α] [Fintype P] [Fintype Q]
  [DecidableEq α] [DecidableEq P] [DecidableEq Q]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

/-- Occupied sectors, not unused external labels, count toward m. -/
theorem strict_iff_sector_count :
    (∃ H : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B),
      H.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst H) ↔ 2 ≤ Fintype.card α := by
  have h := NormalForm.nontrivial_geometric_center_iff_strict A B
  rw [NormalForm.finrank_left_center] at h
  exact h.symm.trans (by omega)

/-- q is the actual pairing refinement of BOTH represented complementary wedges. -/
theorem q_pairing_refinement (M : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B)) :
    NormalForm.leftAlgebra A B ⊔ NormalForm.rightAlgebra A B =
      BlockCenter.blockAlgebra (Sigma.fst : NormalForm.Carrier A B → α) ∧
    ∀ H ∈ NormalForm.leftAlgebra A B ⊔ NormalForm.rightAlgebra A B,
      Matrix.trace (pinching Sigma.fst M * H) = Matrix.trace (M * H) := by
  refine ⟨NormalForm.left_sup_right_eq_blockAlgebra A B, ?_⟩
  intro H hH
  rw [NormalForm.left_sup_right_eq_blockAlgebra] at hH
  have hfix : pinching Sigma.fst H = H :=
    (Sbtq.recordPinch_fixed_iff Sigma.fst H).mpr hH
  rw [← trace_pinching_adjoint, hfix]

/-- The code-extraction endpoint consumes the ACTUAL accepted normal-form
recognition theorem. Its only scientific premises are isometry and strong
complementary recovery for the supplied represented sector algebra. -/
theorem code_extraction (V : CMatrix (P × Q) (OAQEC.Logical A B))
    (hV : IsEncoding V) (hL : AbstractRecovery.LeftAlgebra V)
    (hR : AbstractRecovery.RightAlgebra V) :
    IsEncoding (AbstractRecovery.recoveryEmbedding V) ∧
    IsEncoding (AbstractRecovery.rightRecoveryEmbedding V) ∧
    (∀ a, ∑ x, AbstractRecovery.recoveredEdge V a x *
      star (AbstractRecovery.recoveredEdge V a x) = 1) ∧
    V = (AbstractRecovery.recoveryEmbedding V ⊗ₖ AbstractRecovery.rightRecoveryEmbedding V) *
      OAQEC.encoding (AbstractRecovery.recoveredEdge V) (A := A) (B := B) :=
  AbstractRecovery.normalized_recovered_normal_form V hV hL hR

/-- Original T1/T2 dynamic conclusion assembled on the SAME normal-frame carrier
and pinching as the supplied arbitrary physical complementary-recovery code.
The center is the meet for EVERY readout/codomain; native q refines both wedges;
strictness is classified for ALL expectation observables. -/
theorem wedge_observability_component {U Y : Type*}
    (V : CMatrix (P × Q) (OAQEC.Logical A B)) (hV : IsEncoding V)
    (hL : AbstractRecovery.LeftAlgebra V) (hR : AbstractRecovery.RightAlgebra V)
    (C : U → KrausChannel (NormalForm.Carrier A B))
    (ρ σ : Density (NormalForm.Carrier A B))
    (hnow : q (Sigma.fst : NormalForm.Carrier A B → α) ρ = q Sigma.fst σ)
    (w : List U) (O : HS.HermitianSpace (NormalForm.Carrier A B))
    (hO : O ∈ W0 (Sigma.fst : NormalForm.Carrier A B → α))
    (hgap : 0 < |Strictness.expectation (HS.toMatrix O) (forwardDensity C w ρ) -
      Strictness.expectation (HS.toMatrix O) (forwardDensity C w σ)|)
    (readout : Density (NormalForm.Carrier A B) → Y) :
    (IsEncoding (AbstractRecovery.recoveryEmbedding V) ∧
      IsEncoding (AbstractRecovery.rightRecoveryEmbedding V)) ∧
    (Hierarchy.Factors (Hierarchy.centerState A B) readout ↔
      Hierarchy.Factors (Hierarchy.leftState A B) readout ∧
        Hierarchy.Factors (Hierarchy.rightState A B) readout) ∧
    ((∃ H : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B),
      H.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst H) ↔ 2 ≤ Fintype.card α) ∧
    (∀ τ : Density (NormalForm.Carrier A B),
      (Hierarchy.leftState A B (Hierarchy.pinchingState A B τ),
        Hierarchy.rightState A B (Hierarchy.pinchingState A B τ)) =
      (Hierarchy.leftState A B τ, Hierarchy.rightState A B τ)) ∧
    W0 (Sigma.fst : NormalForm.Carrier A B → α) < Wstar C Sigma.fst := by
  have he := code_extraction A B V hV hL hR
  exact ⟨⟨he.1, he.2.1⟩, Hierarchy.center_meet A B readout,
    strict_iff_sector_count A B, Hierarchy.q_refines_pair A B,
    future_visible_strict C Sigma.fst ρ σ hnow w O hO hgap⟩
end WedgeCode

section Relative
variable {L M ι : Type*} [Fintype L] [Fintype M] [Fintype ι]
  [DecidableEq L] [DecidableEq M] [DecidableEq ι] [Nonempty L] [Nonempty M]

/-- The alternative relative parent branch requires an ACTUAL two-sided unitary
identification and compatible sector projectors. The native q=sum P rho P and
both parent comparison maps are derived, rather than merely named. -/
theorem relative_parent_component (V : CMatrix ι (L × M))
    (hV : IsEncoding V) (hOnto : V * Vᴴ = 1)
    (P : L → CMatrix ι ι)
    (hP : ∀ g, P g = unitaryPush V (RelativePackages.labelProjector L M g))
    (hL : 2 ≤ Fintype.card L) (hM : 2 ≤ Fintype.card M) :
    (¬ Hierarchy.Factors (RelativePackages.Transport.labelState V hV hOnto)
      (RelativePackages.Transport.matterState V hV hOnto) ∧
     ¬ Hierarchy.Factors (RelativePackages.Transport.matterState V hV hOnto)
      (RelativePackages.Transport.labelState V hV hOnto)) ∧
    (∀ N : CMatrix ι ι,
      krausMap (RelativePackages.Transport.qChannel V hV hOnto).operator N =
        ∑ g, P g * N * P g) ∧
    (∀ τ : Density ι,
      (RelativePackages.Transport.labelState V hV hOnto
          (RelativePackages.Transport.qState V hV hOnto τ),
        RelativePackages.Transport.matterState V hV hOnto
          (RelativePackages.Transport.qState V hV hOnto τ)) =
      (RelativePackages.Transport.labelState V hV hOnto τ,
        RelativePackages.Transport.matterState V hV hOnto τ)) :=
  ⟨RelativePackages.Transport.siblings V hV hOnto hL hM,
    RelativePackages.Transport.native_q_sum V hV hOnto P hP,
    RelativePackages.Transport.q_refines_pair V hV hOnto⟩
end Relative

section FrameTransport
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Strong recovery transports BOTH the observable and its adjoint through the
actual logical isometry. This is a matrix bridge, not a recovery premise. -/
theorem strong_change_frame (V : CMatrix K I) (T : CMatrix I J)
    (hT : IsEncoding T) (R : CMatrix K K) (O : CMatrix J J)
    (h : AbstractRecovery.StrongIntertwines V R (unitaryPush T O)) :
    AbstractRecovery.StrongIntertwines (V * T) R O := by
  have hp (N : CMatrix J J) : unitaryPush T N * T = T * N := by
    simp only [unitaryPush, Matrix.mul_assoc]
    rw [hT, Matrix.mul_one]
  constructor
  · calc
      R * (V * T) = (R * V) * T := (Matrix.mul_assoc _ _ _).symm
      _ = (V * unitaryPush T O) * T := by rw [h.1]
      _ = V * (T * O) := by rw [Matrix.mul_assoc, hp]
      _ = (V * T) * O := (Matrix.mul_assoc _ _ _).symm
  · have ha := h.2
    rw [unitaryPush_adjoint] at ha
    calc
      Rᴴ * (V * T) = (Rᴴ * V) * T := (Matrix.mul_assoc _ _ _).symm
      _ = (V * unitaryPush T Oᴴ) * T := by rw [ha]
      _ = V * (T * Oᴴ) := by rw [Matrix.mul_assoc, hp]
      _ = (V * T) * Oᴴ := (Matrix.mul_assoc _ _ _).symm
end FrameTransport

section ArbitraryRepresentation
universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
open OperatorAlgebra.TotalFiniteNormalForm

/-- No normal-form-shaped input: the original arbitrary represented unital finite
complex star algebra produces its actual chart. The same chart carries the
strict-expectation iff m>=2 return. The native CompleteReturn includes the actual
unitary and original-algebra compression, commutant, and center dictionaries.
This endpoint retains the empty original-H branch. -/
theorem arbitrary_represented_frame (A : StarSubalgebra ℂ (CMatrix H H)) :
    ∃ S : SectorData A, Nonempty (CompleteReturn S) ∧
      Module.finrank ℂ (Subalgebra.center ℂ A.toSubalgebra) = S.n ∧
      ((∃ O : CMatrix S.B S.B, O.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst O) ↔
        2 ≤ S.n) ∧
      A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H)) =
        Subalgebra.centralizer ℂ
          (NormalForm.ambientCenter A.toSubalgebra : Set (CMatrix H H)) := by
  obtain ⟨S, hS, _, _, _, hjoin⟩ := exists_total_classification A
  letI : ∀ i, Nonempty (Fin (S.d i)) := fun i => ⟨S.o i⟩
  letI : ∀ i, Nonempty (Fin (S.m i)) := fun i => ⟨⟨0, S.multiplicity_positive i⟩⟩
  refine ⟨S, hS, original_finrank_center S, ?_, hjoin⟩
  have hs := strict_iff_sector_count (fun i => Fin (S.d i)) (fun i => Fin (S.m i))
  rw [Fintype.card_fin] at hs
  exact hs

/-- Arbitrary ORIGINAL represented recovery is connected to the SAME classifier
chart, rather than assuming an unrelated normal-frame code. The right premise
ranges over the WHOLE actual original commutant. Both adjoint-compatible
recovery statements, encoder isometry and exact original-frame return are
DERIVED for V*C.U. This bridge permits direct application of
`code_observability_component` on the produced chart. -/
theorem arbitrary_complementary_code_frame {P Q : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (A : StarSubalgebra ℂ (CMatrix H H)) (V : CMatrix (P × Q) H)
    (hV : IsEncoding V)
    (hL : ∀ a : A, AbstractRecovery.Left V (a : CMatrix H H))
    (hR : ∀ T : CMatrix H H,
      OperatorAlgebra.NativeMatrixNormalForm.OriginalMatrixCommutes A T →
        AbstractRecovery.Right V T) :
    ∃ (S : SectorData A) (C : CompleteReturn S),
      IsEncoding (V * C.U) ∧
      AbstractRecovery.LeftAlgebra (V * C.U) ∧
      AbstractRecovery.RightAlgebra (V * C.U) ∧
      V = (V * C.U) * C.Uᴴ := by
  obtain ⟨⟨S, C⟩⟩ := exists_total_normal_form A
  letI : ∀ i, Nonempty (Fin (S.d i)) := fun i => ⟨S.o i⟩
  letI : ∀ i, Nonempty (Fin (S.m i)) := fun i => ⟨⟨0, S.multiplicity_positive i⟩⟩
  have hCU : IsEncoding C.U := C.U_left
  refine ⟨S, C, ?_, ?_, ?_, ?_⟩
  · change (V * C.U)ᴴ * (V * C.U) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      (C.Uᴴ * Vᴴ) * (V * C.U) = C.Uᴴ * (Vᴴ * V) * C.U := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, C.U_left]
  · intro O
    obtain ⟨R, h⟩ := hL (S.Q.symm O)
    refine ⟨R, strong_change_frame V C.U hCU _ _ ?_⟩
    have he := C.expansion O
    change (S.Q.symm O : CMatrix H H) = unitaryPush C.U _ at he
    rw [he] at h
    exact h
  · intro O
    let T : CMatrix H H := unitaryPush C.U
      (NormalForm.rightHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) O)
    have hc : OperatorAlgebra.NativeMatrixNormalForm.OriginalMatrixCommutes A T :=
      (C.commutant T).mpr ⟨O, rfl⟩
    obtain ⟨R, h⟩ := hR T hc
    exact ⟨R, strong_change_frame V C.U hCU _ _ h⟩
  · rw [Matrix.mul_assoc, C.U_right, Matrix.mul_one]

end ArbitraryRepresentation

/-- Both original physical family returns use their actual 8D/16D code adapters,
not an arbitrary Xi. All six SAU fields are consumed from accepted constructors.
The promoted readout is actual coherence; the target is intrinsic negativity of
the specified mediated/reduced output, with its fixed PT register. -/
theorem both_family_returns (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1 / 4) :
    (∀ p : SAU.AParameter,
      negativity (TwoQubit.partialTranspose
        (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch
          CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
          (SAU.aInput p).matrix)) = |SAU.aCoherence p| / 2) ∧
    (∀ p : SAU.BParameter,
      negativity (TwoQubit.partialTranspose
        (CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch
          CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
          (SAU.bInput matter p).matrix)) = max 0 ((3 * SAU.bCoherence matter p - 1) / 4)) ∧
    SAU.Certificate SAU.familyA ε ∧ SAU.Certificate (SAU.familyB matter) ε := by
  refine ⟨?_, ?_, (CodeMediation.both_family_certificates matter ε hε).1,
    (CodeMediation.both_family_certificates matter ε hε).2⟩
  · intro p
    rw [CodeMediation.familyA_physical_target, SAU.a_coherence]
  · intro p
    rw [CodeMediation.familyB_physical_target, SAU.b_coherence]


section Assembly
variable {α P Q U Y : Type*} [Fintype α] [Fintype P] [Fintype Q]
  [DecidableEq α] [DecidableEq P] [DecidableEq Q]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

/-- ORIGINAL INT.THEOREM component 1, assembled from RAW independent premises.
The same code carrier/sector map is used for the current split pair, actual
future Kraus word, arbitrary evolved target, and traceless linear witness.
The specific 8D/16D family conclusions retain their own accepted physical
adapters; no common all-component model is assumed or concluded. -/
theorem code_observability_component {k : ℕ}
    (V : CMatrix (P × Q) (OAQEC.Logical A B)) (hV : IsEncoding V)
    (hL : AbstractRecovery.LeftAlgebra V) (hR : AbstractRecovery.RightAlgebra V)
    (C : U → KrausChannel (NormalForm.Carrier A B))
    (ρ σ : Density (NormalForm.Carrier A B))
    (hnow : q (Sigma.fst : NormalForm.Carrier A B → α) ρ = q Sigma.fst σ)
    (w : List U) (O : HS.HermitianSpace (NormalForm.Carrier A B))
    (hO : O ∈ W0 (Sigma.fst : NormalForm.Carrier A B → α))
    (hgap : 0 < |Strictness.expectation (HS.toMatrix O) (forwardDensity C w ρ) -
      Strictness.expectation (HS.toMatrix O) (forwardDensity C w σ)|)
    (readout : Density (NormalForm.Carrier A B) → Y)
    (F : Density (NormalForm.Carrier A B) → ℝ) (γF : ℝ)
    (hγ : γF = |F (forwardDensity C w ρ) - F (forwardDensity C w σ)|)
    (hγpos : 0 < γF)
    (D : HS.TracelessSpace (NormalForm.Carrier A B) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hhidden : ¬ (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)).ker ≤ D.ker)
    (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1 / 4) :
    (V = (AbstractRecovery.recoveryEmbedding V ⊗ₖ AbstractRecovery.rightRecoveryEmbedding V) *
      OAQEC.encoding (AbstractRecovery.recoveredEdge V) (A := A) (B := B)) ∧
    (Hierarchy.Factors (Hierarchy.centerState A B) readout ↔
      Hierarchy.Factors (Hierarchy.leftState A B) readout ∧
        Hierarchy.Factors (Hierarchy.rightState A B) readout) ∧
    ((∃ H : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B),
      H.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst H) ↔ 2 ≤ Fintype.card α) ∧
    (∀ τ : Density (NormalForm.Carrier A B),
      (Hierarchy.leftState A B (Hierarchy.pinchingState A B τ),
        Hierarchy.rightState A B (Hierarchy.pinchingState A B τ)) =
      (Hierarchy.leftState A B τ, Hierarchy.rightState A B τ)) ∧
    W0 (Sigma.fst : NormalForm.Carrier A B → α) < Wstar C Sigma.fst ∧
    (∀ predictor : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B) → ℝ,
      γF / 2 ≤ max |F (forwardDensity C w ρ) - predictor (q Sigma.fst ρ)|
        |F (forwardDensity C w σ) - predictor (q Sigma.fst σ)|) ∧
    Loewner 0 (Adequacy.residual (Sigma.fst : NormalForm.Carrier A B → α) D) ∧
    Adequacy.residual (Sigma.fst : NormalForm.Carrier A B → α) D ≠ 0 ∧
    (∃ idx : Fin (MinimumRepair.hiddenRank
        (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)).toLinearMap D.toLinearMap)
        ↪ Fin k,
      LinearIndependent ℝ (MinimumRepair.coordinateRows (E := HS.TracelessSpace (NormalForm.Carrier A B))
        (MinimumRepair.residualCoordinates (E := HS.TracelessSpace (NormalForm.Carrier A B))
          (F := HS.TracelessSpace (NormalForm.Carrier A B))
          (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)) D) ∘ idx) ∧
      jointResidual (Sigma.fst : NormalForm.Carrier A B → α) D (MinimumRepair.addedMeasurement (E := HS.TracelessSpace (NormalForm.Carrier A B))
          (F := HS.TracelessSpace (NormalForm.Carrier A B))
          (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)) D idx) = 0) ∧
    (∀ (m : ℕ) (M : HS.TracelessSpace (NormalForm.Carrier A B) →L[ℝ]
        EuclideanSpace ℝ (Fin m)),
      jointResidual (Sigma.fst : NormalForm.Carrier A B → α) D M = 0 →
      MinimumRepair.hiddenRank (Adequacy.native Sigma.fst).toLinearMap D.toLinearMap ≤ m) ∧
    (∀ p : SAU.AParameter,
      negativity (TwoQubit.partialTranspose
        (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch
          CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
          (SAU.aInput p).matrix)) = |SAU.aCoherence p| / 2) ∧
    (∀ p : SAU.BParameter,
      negativity (TwoQubit.partialTranspose
        (CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch
          CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
          (SAU.bInput matter p).matrix)) = max 0 ((3 * SAU.bCoherence matter p - 1) / 4)) ∧
    SAU.Certificate SAU.familyA ε ∧ SAU.Certificate (SAU.familyB matter) ε := by
  have he := code_extraction A B V hV hL hR
  have ho := wedge_observability_component A B V hV hL hR C ρ σ hnow w O hO hgap readout
  have hb := target_blindness (Sigma.fst : NormalForm.Carrier A B → α) ρ σ hnow
    F (forwardDensity C w) γF hγ hγpos
  have hr := linear_residual_repair (Sigma.fst : NormalForm.Carrier A B → α) D hhidden
  obtain ⟨idx, hi, hz, _⟩ := hr.2.2.1
  have hf := both_family_returns matter ε hε
  exact ⟨he.2.2.2, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2,
    fun predictor => (hb predictor).1, hr.1, hr.2.1, ⟨idx, hi, hz⟩,
    hr.2.2.2, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩
end Assembly

end SixBirdsQGGR.Integration.CodeObservability
