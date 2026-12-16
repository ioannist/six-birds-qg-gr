import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Mediation.SchurDual
import SixBirdsQGGR.Mediation.RecordSeparation
import SixBirdsQGGR.Mediation.SevenWitnessesExecution
import SixBirdsQGGR.Mediation.NoisyRecords
import SixBirdsQGGR.Routes.Conditioning
import SixBirdsQGGR.Routes.TaylorQuantum
import SixBirdsQGGR.Routes.Commutator
import SixBirdsQGGR.Routes.NestedTower
import SixBirdsQGGR.Routes.SwitchBudget

/-!
SOURCE ONLY: original INT.THEOREM component 3 (proposal 3.1(3)).
Every controlled finite complex mediator is quantified below. Physical record
bounds use their actual equal-prior binary task, with the pure product and
uniform-family adapters explicitly retained. The seven witnessed classifications
are OUTPUTS of the accepted construction, never hypotheses of this theorem.

The mean-field source/probe system can be a separate finite object. No common
code/mediator/tensor realization is asserted here. There is no region/tangent
family in this component. The protocols are controlled/tensor/discard Schur
mediation, diagonal report Kraus instruments, and declared probe encodings.
All analytic results have real parameters; none is replaced by rational data.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Integration.MediationRoutes
open Mediation Routes.Jensen Routes.Conditioning

universe u v w
abbrev Path := Fin 2 × Fin 2

/-- The independent six complex entries in native 00,01,10,11 order. -/
def sixEntries (G : CMatrix Path Path) : Fin 6 → ℂ :=
  ![G (0,0) (0,1), G (0,0) (1,0), G (0,0) (1,1),
    G (0,1) (1,0), G (0,1) (1,1), G (1,0) (1,1)]

def reconstructedSix (G : CMatrix Path Path) : CMatrix Path Path :=
  P598.nativeSix (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
    (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1))

def sixPT (G : CMatrix Path Path) : CMatrix Path Path :=
  P598.nativeSixPT (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
    (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1))

section Controlled
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- Semantic tuple, with no Boolean tags standing in for mathematical claims.
Coordinates: PPT, SEP, entangling power on the FULL mixed separable class,
accessible mediator binary record, actual product-input spin CHSH violation,
actual Gram, LOCC status. Unknown LOCC carries no positive/negative LOCC claim.
The separate seven constructions carry positive specific local-protocol evidence.
-/
def classificationTuple (σ : Density M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (x y : Path) (δ : ℝ) :
    Prop × Prop × Prop × Prop × Prop × CMatrix Path Path × SevenWitnesses.LOCCStatus :=
  ((P523.ptRight (ControlledSchur.gram σ.matrix U)).PosSemidef,
    P598.SeparableOperation (ControlledSchur.gram σ.matrix U),
    ¬ P598.Nonentangling (ControlledSchur.gram σ.matrix U),
    Classification.HasBinaryRecord (σ.encode (U x) (hU x)) (σ.encode (U y) (hU y)) δ,
    ∃ b ∈ SevenWitnesses.physicalSpinValues
      (ControlledSchur.schur (ControlledSchur.gram σ.matrix U) Classification.productInput.matrix),
      2 < b,
    ControlledSchur.gram σ.matrix U, .unestablished)

/-- The tuple's PPT/SEP and entangling-power coordinates agree by proved
operational equivalences; record and CHSH coordinates receive no false bridge. -/
theorem classification_return (σ : Density M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (x y : Path) (δ : ℝ) :
    ((classificationTuple σ U hU x y δ).1 ↔ (classificationTuple σ U hU x y δ).2.1) ∧
    ((classificationTuple σ U hU x y δ).2.2.1 ↔
      ¬ (classificationTuple σ U hU x y δ).2.1) := by
  have hp := ControlledSchur.gram_positive σ U
  have hd := ControlledSchur.gram_diagonal σ U hU
  exact ⟨(P598.separableOperation_iff_ppt _ hp hd).symm,
    not_congr (P598.separableOperation_iff_full_nonentangling _ hp hd).symm⟩

/-- Full output on the actual Gram. CPTP means every finite ancillary matrix,
not only states, and every complex input retains the actual dilation dictionary.
The classification tuple is computed from this same Gram, conditional mediator
states and physical product-input output; its coordinates remain distinct.
-/
def ControlledReturn (σ : Density M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : Prop :=
  let G := ControlledSchur.gram σ.matrix U
  G.PosSemidef ∧ (∀ x, G x x = 1) ∧ reconstructedSix G = G ∧
  sixPT G = P523.ptRight G ∧
  (∀ A : CMatrix Path Path,
    partialTraceRight (ControlledSchur.controlled U * (A ⊗ₖ σ.matrix) *
      (ControlledSchur.controlled U)ᴴ) =
        krausMap (ControlledSchur.channel σ U hU).operator A) ∧
  (∀ A : CMatrix Path Path,
    krausMap (ControlledSchur.channel σ U hU).operator A = ControlledSchur.schur G A) ∧
  (∀ A : CMatrix Path Path, Matrix.trace (ControlledSchur.schur G A) = Matrix.trace A) ∧
  (∀ (K : Type u) [Fintype K] [DecidableEq K]
    (B : CMatrix (Path × K) (Path × K)), B.PosSemidef →
      (matrixAmplification (ControlledSchur.schur G) B).PosSemidef) ∧
  (P598.SeparableOperation G ↔ (sixPT G).PosSemidef) ∧
  (P598.SeparableOperation G ↔ P598.Nonentangling G) ∧
  ((∀ x y, x ≠ y → ‖G x y‖ ≤ (1 / 3 : ℝ)) →
    P598.SeparableOperation G ∧ P598.Nonentangling G) ∧
  (SchurDual.schurHS G).adjoint = SchurDual.schurHS (SchurDual.conjugateKernel G) ∧
  (∀ x y, (SchurDual.schurHS G).adjoint (SchurDual.matrixUnit x y) =
    star (Matrix.trace (σ.matrix * (U y)ᴴ * U x)) • SchurDual.matrixUnit x y) ∧
  (∀ x y μ, (SchurDual.schurHS G).adjoint (SchurDual.matrixUnit x y) =
    μ • SchurDual.matrixUnit x y ↔ μ = star (G x y)) ∧
  (∀ x y, (SchurDual.schurHS G).adjoint (SchurDual.matrixUnit x y) =
    SchurDual.matrixUnit x y ↔ G x y = 1) ∧
  (∀ x y, (∃ μ : ℂ, ‖μ‖ = 1 ∧ (SchurDual.schurHS G).adjoint
    (SchurDual.matrixUnit x y) = μ • SchurDual.matrixUnit x y) ↔ ‖G x y‖ = 1)

theorem controlled_return (σ : Density M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : ControlledReturn σ U hU := by
  let G := ControlledSchur.gram σ.matrix U
  have hp : G.PosSemidef := ControlledSchur.gram_positive σ U
  have hd : ∀ x, G x x = 1 := ControlledSchur.gram_diagonal σ U hU
  refine ⟨hp, hd, P598.nativeSix_reconstruct G hp.isHermitian hd,
    P598.nativeSixPT_reconstruct G hp.isHermitian hd, ?_,
    ControlledSchur.channel_on_all_matrices σ U hU,
    ControlledSchur.schur_trace_preserving σ U hU, ?_,
    P598.arbitrary_six_entry_criterion G hp hd,
    P598.separableOperation_iff_full_nonentangling G hp hd, ?_,
    SchurDual.schurHS_adjoint G,
    SchurDual.controlled_adjoint_matrixUnit σ U,
    SchurDual.matrixUnit_eigenvalue_iff G,
    SchurDual.matrixUnit_fixed_iff G, SchurDual.matrixUnit_peripheral_iff G⟩
  · intro A
    rw [ControlledSchur.partial_trace_schur, ControlledSchur.channel_on_all_matrices]
  · intro K _ _ B hB
    exact ControlledSchur.schur_completely_positive σ U B hB
  · intro hb
    exact ⟨P2523.modulus_third_separableOperation G hp hd hb,
      P2523.modulus_third_full_nonentangling G hp hd hb⟩
end Controlled

/-- Exact all-real phase threshold. The accepted complete spectrum already
has both signed sine eigenvalues. Its negative member gives the necessary
absolute-sine inequality; accepted RecordSeparation gives sufficiency.
-/
theorem uniform_absolute_threshold (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (UniformPhase.pt r (UniformPhase.phase φ)).PosSemidef ↔
      r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|) := by
  constructor
  · intro h
    rw [← UniformPhase.phase_half φ,
      UniformPhase.psd_iff_values r _ _ (UniformPhase.half_circle φ)] at h
    have h2 := h 2
    have h3 := h 3
    change 0 ≤ (1-r)/4 + r*(Real.sin (φ/2)/2) at h2
    change 0 ≤ (1-r)/4 + r*(-Real.sin (φ/2)/2) at h3
    have hd : 0 < 1 + 2 * |Real.sin (φ / 2)| := by positivity
    apply (le_div_iff₀ hd).mpr
    by_cases hs : 0 ≤ Real.sin (φ / 2)
    · rw [abs_of_nonneg hs]
      nlinarith
    · rw [abs_of_neg (lt_of_not_ge hs)]
      nlinarith
  · exact P2545.Uniform.ppt_of_absolute_threshold r φ hr0 hr1

/-- Native operation threshold uses the same actual analytic family, through
positive scaling and the accepted native PT dictionary. No phase restriction.
-/
theorem uniform_operation_threshold (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    P598.SeparableOperation (P567.pairNative (UniformPhase.gram r (UniformPhase.phase φ))) ↔
      r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|) := by
  constructor
  · intro h
    have hp := (UniformPhase.gram_positive r (UniformPhase.phase φ) hr0 hr1).submatrix
      (finProdFinEquiv (m := 2) (n := 2))
    have hd := fun x => P2545.Uniform.diagonal r φ
      (finProdFinEquiv (m := 2) (n := 2) x)
    have hpt := (P598.separableOperation_iff_ppt _ hp hd).mp h
    change (P523.ptRight (P567.pairNative (UniformPhase.gram r (UniformPhase.phase φ)))).PosSemidef at hpt
    rw [P567.pt_pairNative] at hpt
    have hf := hpt.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
    change (P567.flattenNative (P567.pairNative
      (TwoQubit.partialTranspose (UniformPhase.gram r (UniformPhase.phase φ))))).PosSemidef at hf
    rw [P567.flatten_pairNative] at hf
    have hout : (UniformPhase.pt r (UniformPhase.phase φ)).PosSemidef := by
      change ((1 / 4 : ℝ) • TwoQubit.partialTranspose
        (UniformPhase.gram r (UniformPhase.phase φ))).PosSemidef
      exact hf.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
    exact (uniform_absolute_threshold r φ hr0 hr1).mp hout
  · exact P2545.Uniform.separable_of_absolute_threshold r φ hr0 hr1

section RecordScope
variable {n : ℕ} {F : Fin n → Type*}
  [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

/-- Same physical pure-product record experiment, two legal implications.
All-six tasks may use different selected fragments. The single pair needs the
WHOLE Gram family equality, not merely a scalar identification of its entry.
-/
def RecordReturn (u : ∀ k, F k → ℂ) (z : Path → ℂ)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (δ : ℝ) : Prop :=
  ((2 * Real.sqrt (δ * (1-δ)) ≤ (1/3 : ℝ)) →
    (∀ x y : Path,
      finProdFinEquiv (m := 2) (n := 2) x < finProdFinEquiv (m := 2) (n := 2) y →
      ∃ S : Finset (Fin n), Records.FragmentPOVMEligibility.povmEligible
        (P2545.observedKet u U S x) (P2545.observedKet u U S y) δ) →
    P598.SeparableOperation (P2545.actualGram u z U) ∧
      P598.Nonentangling (P2545.actualGram u z U)) ∧
  (∀ (r φ : ℝ), 0 ≤ r → r ≤ 1 →
    P2545.actualGram u z U = P567.pairNative (UniformPhase.gram r (UniformPhase.phase φ)) →
    ∀ (S : Finset (Fin n)) (x y : Path), x ≠ y →
    ∀ E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val),
    P579.LegalEffect E →
    Records.FragmentPOVMEligibility.effectError E
      (P2545.observedKet u U S x) (P2545.observedKet u U S y) ≤ δ →
    (2 * Real.sqrt (δ * (1-δ)) ≤ 1/(1+2*|Real.sin (φ/2)|)) →
    P598.SeparableOperation (P2545.actualGram u z U) ∧
      P598.Nonentangling (P2545.actualGram u z U)) ∧
  (∀ (S : Finset (Fin n)) (x y : Path), x ≠ y →
    ∀ E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val),
    P579.LegalEffect E →
    Records.FragmentPOVMEligibility.effectError E
      (P2545.observedKet u U S x) (P2545.observedKet u U S y) ≤ δ →
    ‖P2545.actualGram u z U x y‖ ≤
      ‖P579.pairing (P2545.observedKet u U S x) (P2545.observedKet u U S y)‖ ∧
    ‖P579.pairing (P2545.observedKet u U S x) (P2545.observedKet u U S y)‖ ≤
      2*Real.sqrt (δ*(1-δ)))

theorem record_return (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Path → ℂ) (hz : ∀ x, star (z x)*z x = 1)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1/2) : RecordReturn u z U δ := by
  refine ⟨?_, ?_, ?_⟩
  · exact P2545.six_pair_records_separable u hu z hz U hU δ hδ0 hδhalf
  · intro r φ hr0 hr1 hf S x y hxy E hE he hcap
    exact P2545.one_pair_uniform_record_separable u hu z hz U hU
      r φ hr0 hr1 hf S x y hxy δ hδ0 hδhalf E hE he hcap
  · intro S x y hxy E hE he
    exact P2545.same_pair_record_bound u hu z hz U hU S x y hxy δ hδ0 hδhalf E hE he
end RecordScope

section MeanField
variable {I : Type u} {A : Type v} {B : Type w}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B]

/-- Exact instrument return and derived residual conditional source variance.
Zero reports are excluded only from normalization. Repeated source values are
allowed, so source resolution does not assert sector-label resolution.
-/
def RouteReturn (labels : I → A) (ρ : Density I) (s : A → ℝ)
    (R : RecordChannel A B) (d : B → ℝ) (c₀ c₁ κ lo hi : ℝ) : Prop :=
  let p := sectorLaw labels ρ
  defect p s (quadratic c₀ c₁ κ) = (κ/2)*variance p s ∧
  sectorLaw labels (ρ.pinch labels) = p ∧
  variance (sectorLaw labels (ρ.pinch labels)) s = variance p s ∧
  defect (sectorLaw labels (ρ.pinch labels)) s (quadratic c₀ c₁ κ) =
    defect p s (quadratic c₀ c₁ κ) ∧
  (∀ b (hb : 0 < reportMass p R b),
    sectorLaw labels (conditionedDensity labels R b ρ hb) = posterior p R b hb) ∧
  ((∀ b a, 0 < joint p R b a → s a = d b) →
    ∀ b (hb : 0 < reportMass p R b),
      variance (sectorLaw labels (conditionedDensity labels R b ρ hb)) s = 0 ∧
      defect (sectorLaw labels (conditionedDensity labels R b ρ hb)) s (quadratic c₀ c₁ κ) = 0) ∧
  ((∀ b a, 0 < joint p R b a → s a = d b) → Function.Injective s →
    ∀ b (hb : 0 < reportMass p R b),
      CenterPure (sectorLaw labels (conditionedDensity labels R b ρ hb))) ∧
  (∀ b (hb : 0 < reportMass p R b),
    variance (sectorLaw labels (conditionedDensity labels R b ρ hb)) s ≤
      (hi-lo)^2 * posteriorError p R s d b hb ∧
    |defect (sectorLaw labels (conditionedDensity labels R b ρ hb)) s (quadratic c₀ c₁ κ)| ≤
      (|κ|/2)*(hi-lo)^2 * posteriorError p R s d b hb)

theorem route_return (labels : I → A) (ρ : Density I) (s : A → ℝ)
    (R : RecordChannel A B) (d : B → ℝ) (c₀ c₁ κ lo hi : ℝ)
    (hs : ∀ a, lo ≤ s a ∧ s a ≤ hi) (hd : ∀ b, lo ≤ d b ∧ d b ≤ hi) :
    RouteReturn labels ρ s R d c₀ c₁ κ lo hi := by
  refine ⟨quadratic_defect _ _ _ _ _, sectorLaw_dephasing labels ρ,
    dephasing_variance labels ρ s, dephasing_defect labels ρ s _,
    fun b hb => conditioned_posterior_return labels R b ρ hb, ?_, ?_, ?_⟩
  · intro hr b hb
    rw [conditioned_posterior_return]
    have hv := (exact_source_posterior (sectorLaw labels ρ) R s d hr b hb).2
    exact ⟨hv, by rw [quadratic_defect, hv, mul_zero]⟩
  · intro hr hinj b hb
    rw [conditioned_posterior_return]
    exact resolved_posterior_centerPure _ R s d hr hinj b hb
  · intro b hb
    rw [conditioned_posterior_return]
    have hv := posterior_variance_conditional_error (sectorLaw labels ρ) R s d lo hi hs hd b hb
    refine ⟨hv, ?_⟩
    rw [quadratic_defect, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (variance_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left hv (div_nonneg (abs_nonneg κ) (by norm_num))).trans_eq
      (by ring)
end MeanField

/-- Actual normalized probe preparations give the same quadratic defect.
Calibration is at source values and their mean, never an assumed defect law. -/
theorem physical_quadratic_return
    {I A K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]
    (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
    (V : ℝ → CMatrix K K) (O : CMatrix K K) (hO : O.IsHermitian)
    (hV : ∀ a, IsEncoding (V (s a)))
    (hVm : IsEncoding (V (mean (sectorLaw labels ρ) s))) (c₀ c₁ κ : ℝ)
    (hsector : ∀ a, response τ V O (s a) = quadratic c₀ c₁ κ (s a))
    (hmean : response τ V O (mean (sectorLaw labels ρ) s) =
      quadratic c₀ c₁ κ (mean (sectorLaw labels ρ) s)) :
    (Matrix.trace (((1 : CMatrix I I) ⊗ₖ O) *
      (probeOutput ρ τ (fun i => V (s (labels i))) (fun i => hV (labels i))).matrix)).re -
    (Matrix.trace (O * (τ.encode (V (mean (sectorLaw labels ρ) s)) hVm).matrix)).re =
      (κ/2) * variance (sectorLaw labels ρ) s :=
  physical_quantum_defect labels ρ τ s V O hO hV hVm c₀ c₁ κ hsector hmean

/-- Exact source resolution kills the actual conditioned comparison even
without quadratic calibration. It says nothing about sector-label purity. -/
theorem physical_resolved_return
    {I A B K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype K] [DecidableEq K]
    (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
    (R : RecordChannel A B) (d : B → ℝ)
    (hr : ∀ b a, 0 < joint (sectorLaw labels ρ) R b a → s a = d b)
    (b : B) (hb : 0 < reportMass (sectorLaw labels ρ) R b)
    (V : ℝ → CMatrix K K) (O : CMatrix K K) :
    branchGap labels R b ρ hb τ s V O = 0 :=
  resolved_branch_exact labels R b ρ hb τ s d hr V O

/-- Actual quantum C² readout: the original 1/6 Taylor coefficient, actual
source convex hull, and radial curvature premise remain visible. -/
theorem physical_taylor_return
    {I A K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]
    (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
    (V : ℝ → CMatrix K K) (O : CMatrix K K) (hO : O.IsHermitian)
    (hV : ∀ z ∈ Routes.TaylorRemainder.sourceHull s, IsEncoding (V z))
    (κ C : ℝ) (hC : 0 ≤ C) (N : Set ℝ) (hN : IsOpen N)
    (hhull : Routes.TaylorRemainder.sourceHull s ⊆ N)
    (hf : ContDiffOn ℝ 2 (response τ V O) N)
    (hcurv : ∀ t ∈ Routes.TaylorRemainder.sourceHull s,
      |deriv (deriv (response τ V O)) t - κ| ≤ C * |t - mean (sectorLaw labels ρ) s|) :
    |(actualReadout ρ τ (fun i => V (s (labels i))) O -
      response τ V O (mean (sectorLaw labels ρ) s)) -
        (κ/2)*variance (sectorLaw labels ρ) s| ≤
      (C/6)*Routes.TaylorRemainder.thirdMoment (sectorLaw labels ρ) s :=
  Routes.TaylorRemainder.quantum_readout_remainder labels ρ τ s V O κ C hC N hN hhull hf hcurv

/-- Commuting STATIC packages; inserted evolution may still produce mismatch. -/
theorem commuting_static_return {R : Type*} [Ring R] (G Q T : R)
    (hcomm : G*Q = Q*G) :
    G*T*Q-Q*T*G = (G*T-T*G)*Q-(Q*T-T*Q)*G :=
  package_evolution_commutator G Q T hcomm

section Staged
open Imported.RealTower Routes.NestedTower

/-- Genuine nested reached two-segment routes and their actual row-TV maxima. -/
theorem nested_tower_return
    {Z X Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z) (U : BlockLift Z X T.fine) :
    T.sequentialRouteViaMacro A B U = T.sequentialRoute A B U ∧
    T.routeDifference A B U = T.closedFormDifference A B U ∧
    mismatch T A B U ≤ prototypeMisfit T A U * relativeExposure T B ∧
    prototypeMisfit T A U * relativeExposure T B ≤
      prototypeMisfit T A U * ordinaryExposure T B := by
  have he := Q14a_actual_routes T A B U
  have hb := Q14c_actual_product T A B U
  exact ⟨he.1, he.2, hb.1, hb.2⟩

/-- Every insertion in an actual finite reached tower contributes to the
original Q19a telescoping sum and generated local product budget. -/
theorem multirung_return
    {Z X : Type u} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {f : ReachedLens Z X} (T : Tower Z f) :
    T.macroRoute.val = T.lower.sequentialRoute f.qKernel ∧
    kernelListSum (T.lower.localRouteTerms f.qKernel) = T.lower.routeDifference f.qKernel ∧
    rowTVNorm (T.lower.routeDifference f.qKernel) ≤ termBudget (T.lower.localRouteTerms f.qKernel) ∧
    termBudget (T.lower.localRouteTerms f.qKernel) ≤ localProductBudget (T.budgets f.stochasticKernel) ∧
    (T.lower.localRouteTerms f.qKernel).length = T.insertionCount ∧
    (T.budgets f.stochasticKernel).length = T.insertionCount :=
  T.full_accumulation
end Staged

/-- Package-only recurrence: no physical evolution step is interleaved. -/
theorem switch_return {α : Type u} (p : ℕ → Routes.SwitchBudget.Package α)
    (trajectory : ℕ → α) (hstep : ∀ n, trajectory (n+1) = (p n).step (trajectory n))
    (n : ℕ) :
    Routes.SwitchBudget.stateChanges trajectory (n+1) ≤ 1 + Routes.SwitchBudget.switches p n :=
  Routes.SwitchBudget.trajectory_budget p trajectory hstep n

section IdealAndNoise
open PublicObjectivity PublicObjectivity.General P751PureTensorBlocks
open Records.XIVFragmentApplication Records.FragmentPOVMEligibility
open Records.FragmentEndpointMaxima Records.XIVConcreteFragmentFault

/-- Measured maximum on actual normalized conditional kets, mapped to the
original pointer target in the declared independent-source fault program.
This is an ideal transcript statement, separate from noisy Born execution. -/
theorem ideal_record_return {n : ℕ} {F : Fin n → Type u}
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (a : ∀ i, Path → F i → ℂ) (ha : ∀ i z, normalized (a i z))
    (x y : Path) (hxy : x ≠ y) {δ : ℝ} (hδ : δ < 1/2) (b : ℕ) :
    targetDistance (registerPublic (selectedBlocks a x y δ))
      (owner (selectedBlocks a x y δ)) (pathLabel x y) = (measuredRedundancy a x y δ : ℕ∞) ∧
    (ProgramErasureDecodable (selectedBlocks a x y δ) (pathLabel x y) b ↔
      b+1 ≤ measuredRedundancy a x y δ) ∧
    (ProgramCorruptionDecodable (selectedBlocks a x y δ) (pathLabel x y) b ↔
      2*b+1 ≤ measuredRedundancy a x y δ) := by
  obtain ⟨_, _, _, _, hD, hE, hC⟩ := measured_concrete_ideal_return a ha x y hxy hδ b
  exact ⟨hD, hE, hC⟩

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Actual product Born table measure, common majority decoder, exact iid
count/tail and real Hoeffding bound. Equal wrong probabilities are a separate
premise for EACH target, not an equal-prior average-error shortcut. M=0 remains.
-/
theorem noisy_born_return {M : ℕ} {H : Fin M → Type u}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (ρ : Bool → ∀ i, Density (H i)) (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (hcomplete : ∀ i, E i false + E i true = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1/2)
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1) (hpδ : ∀ x, (p x : ℝ) ≤ δ)
    (hactual : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) = (p x : ℝ)) :
    ∀ x,
      (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).map
        (NoisyRecords.errorCount x (P776BornMeasureDecoder.votes M)) =
        (PMF.binomial (p x) (hp x) M).toMeasure ∧
      P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x
        (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) =
        P661NoiseComposition.binomialTail M x (p x) ∧
      (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).real
        (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) ≤
        Real.exp (-2*(M : ℝ)*(1/2-δ)^2) :=
  NoisyRecords.born_iid_exact_tail_and_hoeffding ρ E hE hcomplete hδ0 hδ p hp hpδ hactual
end IdealAndNoise

/-- The perfect SAME-pair countercontrol is kept alongside the implications. -/
theorem one_pair_record_entangled_control :
    Classification.HasBinaryRecord (Classification.onePairConditional (0,0))
      (Classification.onePairConditional (1,1)) 0 ∧
    ¬ Classification.SeparableMatrix Classification.onePairOutput.matrix ∧
    Classification.onePairNegativeEigenvalue < 0 ∧ Classification.onePairEigenvector ≠ 0 ∧
    Classification.partialTranspose Classification.onePairOutput.matrix *ᵥ Classification.onePairEigenvector =
      (Classification.onePairNegativeEigenvalue : ℂ) • Classification.onePairEigenvector :=
  P2545.single_pair_counterexample

/-- Original seven actual witness classes, with output records retaining the
actual Gram/controlled output, redundancy, spin readout, and specific local
protocol evidence (or unestablished status). No input classification fields.
-/
def SevenClassifications : Prop :=
  Nonempty (SevenWitnesses.UniformRecord 1 (1/2) (1/100) 0 (1/8)
    (Real.sqrt 2) .ent .localBound) ∧
  Nonempty (SevenWitnesses.UniformRecord 1 (4/5) (1/100) 0 (7/20)
    (8*Real.sqrt 2/5) .ent .violation) ∧
  Nonempty SevenWitnesses.CoherentRecord ∧ Nonempty SevenWitnesses.MixedPauliRecord ∧
  Nonempty (SevenWitnesses.UniformRecord 11 (9/10) (1/100) 0 0
    (2*Real.sqrt 2*(9/10)^11) .sep .localBound) ∧
  Nonempty (SevenWitnesses.UniformRecord 11 (9/10) (1/20) 1 0
    (2*Real.sqrt 2*(9/10)^11) .sep .localBound) ∧
  Nonempty (SevenWitnesses.UniformRecord 22 (9/10) (1/20) 2 0
    (2*Real.sqrt 2*(9/10)^22) .sep .localBound)

theorem seven_classifications : SevenClassifications :=
  SevenWitnesses.seven_frozen_source_constructions

/-- The universal controlled-mediator and sector-instrument outputs, assembled
from raw finite data. All-family analytic threshold and seven actual witnesses
are conclusions. Separate finite objects are intentional at INT.THEOREM;
INT.INSTANCE owns a common-carrier construction and adapter existence.
-/
theorem finite_mediation_routes
    {M : Type u} [Fintype M] [DecidableEq M]
    {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [Fintype A] [DecidableEq A]
    {B : Type w} [Fintype B]
    (σ : Density M) (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (labels : I → A) (ρ : Density I) (s : A → ℝ)
    (R : RecordChannel A B) (d : B → ℝ) (c₀ c₁ κ lo hi : ℝ)
    (hs : ∀ a, lo ≤ s a ∧ s a ≤ hi) (hd : ∀ b, lo ≤ d b ∧ d b ≤ hi)
    {n : ℕ} {F : Fin n → Type u}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Path → ℂ) (hz : ∀ x, star (z x)*z x = 1)
    (V : ∀ k, Path → CMatrix (F k) (F k)) (hV : ∀ k x, IsEncoding (V k x))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1/2) :
    ControlledReturn σ U hU ∧ RouteReturn labels ρ s R d c₀ c₁ κ lo hi ∧
    (∀ r φ : ℝ, 0 ≤ r → r ≤ 1 →
      ((UniformPhase.pt r (UniformPhase.phase φ)).PosSemidef ↔
        r ≤ 1/(1+2*|Real.sin (φ/2)|))) ∧
    RecordReturn u z V δ ∧ SevenClassifications ∧
    (∀ x y ε,
      ((classificationTuple σ U hU x y ε).1 ↔ (classificationTuple σ U hU x y ε).2.1) ∧
      ((classificationTuple σ U hU x y ε).2.2.1 ↔
        ¬ (classificationTuple σ U hU x y ε).2.1)) ∧
    (Classification.HasBinaryRecord (Classification.onePairConditional (0,0))
      (Classification.onePairConditional (1,1)) 0 ∧
      ¬ Classification.SeparableMatrix Classification.onePairOutput.matrix) :=
  ⟨controlled_return σ U hU, route_return labels ρ s R d c₀ c₁ κ lo hi hs hd,
    uniform_absolute_threshold, record_return u hu z hz V hV δ hδ0 hδhalf,
    seven_classifications, classification_return σ U hU,
    one_pair_record_entangled_control.1, one_pair_record_entangled_control.2.1⟩

end SixBirdsQGGR.Integration.MediationRoutes
