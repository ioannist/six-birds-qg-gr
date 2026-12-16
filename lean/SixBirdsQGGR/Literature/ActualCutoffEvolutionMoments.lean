import SixBirdsQGGR.Literature.BoundedVolterraEvolution
import SixBirdsQGGR.Literature.PhysicalOccupationGenerators
import Mathlib.Analysis.ODE.Gronwall

/-! P6395 SOURCE ONLY / UNCOMPILED. Actual occupation-cutoff evolution on
the SAME full infinite-mode Fock, its exact number-domain return, and
occupation-cap-independent moments. ROOT alone owns compilation/acceptance.
No propagator, invariance, moment estimate, finite rank or modal cap is input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open Set

namespace SixBirdsQGGR.Literature.ActualCutoffEvolutionMoments
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution

local instance evolutionFockNormed : NormedAddCommGroup Fock := generatorFockNormed
local instance evolutionFockSeminormed : SeminormedAddCommGroup Fock := generatorFockSeminormed
local instance evolutionFockAddGroup : AddCommGroup Fock := generatorFockAddGroup
local instance evolutionFockAddMonoid : AddCommMonoid Fock := generatorFockAddMonoid
local instance evolutionFockInner : InnerProductSpace ℂ Fock := generatorFockInner
local instance evolutionFockComplex : NormedSpace ℂ Fock := generatorFockComplex
local instance evolutionFockModule : Module ℂ Fock := generatorFockModule
local instance evolutionFockReal : NormedSpace ℝ Fock := generatorFockReal
local instance evolutionFockRealModule : Module ℝ Fock := generatorFockRealModule
local instance evolutionPairComplex : NormedSpace ℂ PairTensor := generatorPairComplex
local instance evolutionPairModule : Module ℂ PairTensor := generatorPairModule

abbrev OneOp := OneParticle →L[ℂ] OneParticle

/-- The actual Schroedinger coefficient, with physical hbar retained once. -/
def phaseRate (hbar : ℝ) : ℂ := -Complex.I / (hbar : ℂ)

private theorem phaseRate_conj (hbar : ℝ) :
    starRingEnd ℂ (phaseRate hbar) = -phaseRate hbar := by
  simp [phaseRate, map_div₀, neg_div]

private theorem phaseRate_norm (hbar : ℝ) (hhbar : 0 < hbar) :
    ‖phaseRate hbar‖ = 1 / hbar := by
  simp [phaseRate, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hhbar]

variable {T : ℝ}

/-- Independent full-Fock generator path: (-i/hbar) R_L H(t) R_L. -/
def physicalGenerator (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor) :
    Curves T (Fock →L[ℂ] Fock) :=
  ⟨fun t => phaseRate hbar • cutoffHamiltonian L (nu t) (A t) (B t) (C t),
    continuous_const.smul (continuous_cutoffHamiltonian L nu A B C
      nu.continuous A.continuous B.continuous C.continuous)⟩

/-- Independently built bounded generator on each complete weighted graph. -/
def graphGenerator (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor) :
    Curves T (Graph q →L[ℂ] Graph q) :=
  ⟨fun t => phaseRate hbar • cutoffSameGraph q L (nu t) (A t) (B t) (C t),
    continuous_const.smul (continuous_cutoffSameGraph q L nu A B C
      nu.continuous A.continuous B.continuous C.continuous)⟩

theorem physicalGenerator_skew (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t))
    (t : Window T) (u v : Fock) :
    inner ℂ (physicalGenerator hbar L nu A B C t u) v +
      inner ℂ u (physicalGenerator hbar L nu A B C t v) = 0 := by
  change inner ℂ (phaseRate hbar • (cutoffHamiltonian L (nu t) (A t) (B t) (C t) u)) v +
    inner ℂ u (phaseRate hbar • (cutoffHamiltonian L (nu t) (A t) (B t) (C t) v)) = 0
  have hs : inner ℂ (cutoffHamiltonian L (nu t) (A t) (B t) (C t) u) v =
      inner ℂ u (cutoffHamiltonian L (nu t) (A t) (B t) (C t) v) :=
    (cutoffHamiltonian_selfAdjoint L (nu t) (A t) (B t) (C t) (hA t) (hB t)).isSymmetric u v
  rw [inner_smul_left, inner_smul_right, phaseRate_conj, hs]
  ring

/-- Only generator intertwining is used; evolution intertwining is earned below. -/
theorem graphGenerator_physical (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (t : Window T) (v : Graph q) :
    embedGraph q (graphGenerator hbar q L nu A B C t v) =
      physicalGenerator hbar L nu A B C t (embedGraph q v) := by
  change embedGraph q (phaseRate hbar • (cutoffSameGraph q L (nu t) (A t) (B t) (C t) v)) =
    phaseRate hbar • (cutoffHamiltonian L (nu t) (A t) (B t) (C t) (embedGraph q v))
  exact ((embedGraph q).map_smul (phaseRate hbar)
    (cutoffSameGraph q L (nu t) (A t) (B t) (C t) v)).trans
      (congrArg (fun z : Fock => phaseRate hbar • z)
        (cutoffSameGraph_physical q L (nu t) (A t) (B t) (C t) v))

/-- The compact-time budget retains only the pair tensor, never ||H_L||. -/
def momentRate (hbar : ℝ) (q : ℕ) (C : Curves T PairTensor) : ℝ :=
  2 * ((3 : ℝ)^q - 1) * ‖C‖ / hbar

theorem momentRate_nonneg (hbar : ℝ) (hhbar : 0 < hbar) (q : ℕ)
    (C : Curves T PairTensor) : 0 ≤ momentRate hbar q C := by
  unfold momentRate
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (norm_nonneg C)) hhbar.le

@[simp] theorem momentRate_zero (hbar : ℝ) (C : Curves T PairTensor) :
    momentRate hbar 0 C = 0 := by simp [momentRate]

/-- Both Graph q and Fock are the SAME coordinate Hilbert carrier here.
The subtraction is G^q H_L G^-q - H_L, not a comparison of different physics. -/
theorem generator_difference_bound (hbar : ℝ) (hhbar : 0 < hbar) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (t : Window T) :
    ‖graphGenerator hbar q L nu A B C t - physicalGenerator hbar L nu A B C t‖ ≤
      momentRate hbar q C := by
  have he : graphGenerator hbar q L nu A B C t - physicalGenerator hbar L nu A B C t =
      phaseRate hbar • cutoffCommutator q L (nu t) (A t) (B t) (C t) := by
    ext v
    change phaseRate hbar • (cutoffSameGraph q L (nu t) (A t) (B t) (C t) v) -
      phaseRate hbar • (cutoffHamiltonian L (nu t) (A t) (B t) (C t) v) =
      phaseRate hbar • (cutoffCommutator q L (nu t) (A t) (B t) (C t) v)
    exact (smul_sub (phaseRate hbar)
      (cutoffSameGraph q L (nu t) (A t) (B t) (C t) v)
      (cutoffHamiltonian L (nu t) (A t) (B t) (C t) v)).symm.trans
        (congrArg (fun z : Fock => phaseRate hbar • z)
          (cutoffCommutator_identity q L (nu t) (A t) (B t) (C t) v))
  rw [he, norm_smul, phaseRate_norm hbar hhbar]
  calc
    _ ≤ (1 / hbar) * commutatorSize q (C t) :=
      mul_le_mul_of_nonneg_left
        (cutoffCommutator_norm_le q L (nu t) (A t) (B t) (C t)) (by positivity)
    _ ≤ (1 / hbar) * (2 * ((3 : ℝ)^q - 1) * ‖C‖) := by
      unfold commutatorSize
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (C.norm_coe_le_norm t)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))))
        (by positivity)
    _ = momentRate hbar q C := by unfold momentRate; ring

section EnergyEstimate
set_option maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

private theorem energy_norm (y : H) : ‖inner ℂ y y‖ = ‖y‖^2 := by
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- Independent energy law: a skew generator plus a bounded perturbation
has exponential growth with the PERTURBATION norm. Scalar Gronwall is applied
to the complex energy, avoiding any derivative of ||y|| at y=0. -/
private theorem propagator_norm_le_of_skew_difference (hT : 0 ≤ T)
    (B K : Curves T (H →L[ℂ] H)) (k : ℝ) (hk : 0 ≤ k)
    (hskew : ∀ t : Window T, ∀ u v : H,
      inner ℂ (K t u) v + inner ℂ u (K t v) = 0)
    (hbound : ∀ t : Window T, ‖B t - K t‖ ≤ k)
    (x : H) (t : Window T) :
    ‖propagator hT B t x‖ ≤ Real.exp (k * (t : ℝ)) * ‖x‖ := by
  let f : C(ℝ, H) := extend hT (solutionMap hT B x)
  let d : ℝ → H := fun u => (extend hT B u - extend hT K u) (f u)
  let e : ℝ → ℂ := fun u => inner ℂ (f u) (f u)
  let e' : ℝ → ℂ := fun u => inner ℂ (f u) (d u) + inner ℂ (d u) (f u)
  have hf0 : f 0 = x :=
    (extend_on_window hT _ (initialPoint T hT)).trans (propagator_zero hT B x)
  have hft (s : Window T) : f s = propagator hT B s x := extend_on_window hT _ s
  have hd (u : ℝ) (hu : u ∈ Window T) :
      HasDerivWithinAt e (e' u) (Window T) u := by
    let s : Window T := ⟨u, hu⟩
    have hf := solution_hasDerivWithinAt hT B x s
    rw [← hft s] at hf
    have hi := hf.inner ℂ hf
    have hdval : d u = (B s - K s) (f u) := by
      dsimp [d]
      rw [extend_on_window hT B s, extend_on_window hT K s]
    have hsplit : B s (f u) = K s (f u) + d u := by
      rw [hdval, ContinuousLinearMap.sub_apply]
      abel
    have hc : inner ℂ (f u) (B s (f u)) + inner ℂ (B s (f u)) (f u) = e' u := by
      rw [hsplit, inner_add_right, inner_add_left]
      calc
        _ = (inner ℂ (K s (f u)) (f u) + inner ℂ (f u) (K s (f u))) +
            (inner ℂ (f u) (d u) + inner ℂ (d u) (f u)) := by abel
        _ = e' u := by rw [hskew s (f u) (f u), zero_add]
    change HasDerivWithinAt e
      (inner ℂ (f u) (B s (f u)) + inner ℂ (B s (f u)) (f u)) (Window T) u at hi
    exact hc ▸ hi
  have hd_bound (u : ℝ) (hu : u ∈ Window T) : ‖d u‖ ≤ k * ‖f u‖ := by
    let s : Window T := ⟨u, hu⟩
    have hdval : d u = (B s - K s) (f u) := by
      dsimp [d]
      rw [extend_on_window hT B s, extend_on_window hT K s]
    rw [hdval]
    exact ((B s - K s).le_opNorm (f u)).trans
      (mul_le_mul_of_nonneg_right (hbound s) (norm_nonneg _))
  have he_bound (u : ℝ) (hu : u ∈ Window T) : ‖e' u‖ ≤ (2*k)*‖e u‖+0 := by
    calc
      _ ≤ ‖inner ℂ (f u) (d u)‖ + ‖inner ℂ (d u) (f u)‖ := norm_add_le _ _
      _ ≤ ‖f u‖ * ‖d u‖ + ‖d u‖ * ‖f u‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖f u‖ * (k * ‖f u‖) + (k * ‖f u‖) * ‖f u‖ := by
        gcongr <;> exact hd_bound u hu
      _ = (2*k)*‖e u‖+0 := by dsimp [e]; rw [energy_norm]; ring
  have he_cont : ContinuousOn e (Icc 0 T) :=
    (f.continuous.inner f.continuous).continuousOn
  have he_right : ∀ u ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt e (e' u) (Ici u) u := by
    intro u hu
    exact (hd u ⟨hu.1,hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have he0 : ‖e 0‖ ≤ ‖x‖^2 := by dsimp [e]; rw [hf0, energy_norm]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le he_cont he_right he0
    (fun u hu => he_bound u ⟨hu.1,hu.2.le⟩) (t : ℝ) t.property
  have hs : ‖propagator hT B t x‖^2 ≤ ‖x‖^2 * Real.exp ((2*k)*(t : ℝ)) := by
    simpa only [gronwallBound_ε0, sub_zero, e, energy_norm, hft] using hg
  have hexp : Real.exp ((2*k)*(t : ℝ)) = Real.exp (k*(t : ℝ))^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hs
  apply (sq_le_sq₀ (norm_nonneg (propagator hT B t x))
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg x))).mp
  simpa only [mul_pow, mul_comm] using hs

end EnergyEstimate

/-- Actual full-Fock evolution, obtained by the accepted factorial Volterra
construction AFTER the physical coefficient path has been constructed. -/
def physicalEvolution (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (t : Window T) : Fock →L[ℂ] Fock :=
  propagator hT (physicalGenerator hbar L nu A B C) t

def graphEvolution (hT : 0 ≤ T) (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (t : Window T) : Graph q →L[ℂ] Graph q :=
  propagator hT (graphGenerator hbar q L nu A B C) t

/-- Strong equation of the constructed curve, including both window ends
in the within-window sense; no differentiability of the supplied paths is needed. -/
theorem physicalEvolution_hasDerivWithinAt (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (v : Fock) (t : Window T) :
    HasDerivWithinAt
      (extend hT (solutionMap hT (physicalGenerator hbar L nu A B C) v))
      (phaseRate hbar • cutoffHamiltonian L (nu t) (A t) (B t) (C t)
        (physicalEvolution hT hbar L nu A B C t v)) (Window T) (t : ℝ) :=
  solution_hasDerivWithinAt hT (physicalGenerator hbar L nu A B C) v t

/-- Exact physical return, with no invariance premise. -/
theorem graphEvolution_physical (hT : 0 ≤ T) (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (v : Graph q) (t : Window T) :
    embedGraph q (graphEvolution hT hbar q L nu A B C t v) =
      physicalEvolution hT hbar L nu A B C t (embedGraph q v) :=
  propagator_intertwining hT (graphGenerator hbar q L nu A B C)
    (physicalGenerator hbar L nu A B C) (embedGraph q)
    (graphGenerator_physical hbar q L nu A B C) v t

theorem physicalEvolution_zero (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor) (v : Fock) :
    physicalEvolution hT hbar L nu A B C (initialPoint T hT) v = v :=
  propagator_zero hT _ v

theorem physicalEvolution_norm (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t))
    (v : Fock) (t : Window T) :
    ‖physicalEvolution hT hbar L nu A B C t v‖ = ‖v‖ :=
  propagator_norm hT _ (physicalGenerator_skew hbar L nu A B C hA hB) v t

/-- Onto unitary: BOTH inverse products come from the independently
constructed reverse generator in BoundedVolterraEvolution. -/
def physicalEndpointUnitary (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t)) :
    Fock ≃ₗᵢ[ℂ] Fock :=
  endpointUnitary hT _ (physicalGenerator_skew hbar L nu A B C hA hB)

@[simp] theorem physicalEndpointUnitary_apply (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t)) (v : Fock) :
    physicalEndpointUnitary hT hbar L nu A B C hA hB v =
      physicalEvolution hT hbar L nu A B C (terminalPoint T hT) v := rfl

/-- The original occupation-independent compact-time moment estimate.
All q,L are quantified, including q=0 and L=0; no modal dimension occurs. -/
theorem graphEvolution_norm_le (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t))
    (v : Graph q) (t : Window T) :
    ‖graphEvolution hT hbar q L nu A B C t v‖ ≤
      Real.exp (momentRate hbar q C * (t : ℝ)) * ‖v‖ :=
  propagator_norm_le_of_skew_difference hT
    (graphGenerator hbar q L nu A B C) (physicalGenerator hbar L nu A B C)
    (momentRate hbar q C) (momentRate_nonneg hbar hhbar q C)
    (physicalGenerator_skew hbar L nu A B C hA hB)
    (generator_difference_bound hbar hhbar q L nu A B C) v t

theorem graphEvolution_norm_le_exp_T (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t))
    (v : Graph q) (t : Window T) :
    ‖graphEvolution hT hbar q L nu A B C t v‖ ≤
      Real.exp (momentRate hbar q C * T) * ‖v‖ :=
  (graphEvolution_norm_le hT hbar hhbar q L nu A B C hA hB v t).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2
        (momentRate_nonneg hbar hhbar q C))) (norm_nonneg v))

theorem physicalEvolution_inDomain (hT : 0 ≤ T) (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (v : Fock) (hv : InDomain q v) (t : Window T) :
    InDomain q (physicalEvolution hT hbar L nu A B C t v) := by
  obtain ⟨w, hw⟩ := (inDomain_iff_range q v).mp hv
  apply (inDomain_iff_range q _).mpr
  refine ⟨graphEvolution hT hbar q L nu A B C t w, ?_⟩
  exact (graphEvolution_physical hT hbar q L nu A B C w t).trans
    (congrArg (fun z : Fock => physicalEvolution hT hbar L nu A B C t z) hw)

/-- The endpoint maps D_q ONTO D_q, not merely into D_q: conjugate the
earned graph endpoint equivalence by the exact physical domain equivalence. -/
def domainEndpointEquiv (hT : 0 ≤ T) (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor) :
    actualDomain q ≃ₗ[ℂ] actualDomain q :=
  (graphDomainEquiv q).symm.trans
    ((endpointEquiv hT (graphGenerator hbar q L nu A B C)).toLinearEquiv.trans
      (graphDomainEquiv q))

theorem domainEndpointEquiv_physical (hT : 0 ≤ T) (hbar : ℝ) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (v : actualDomain q) :
    (domainEndpointEquiv hT hbar q L nu A B C v : Fock) =
      physicalEvolution hT hbar L nu A B C (terminalPoint T hT) v := by
  change embedGraph q (graphEvolution hT hbar q L nu A B C (terminalPoint T hT)
    (numberPower q v)) = _
  exact (graphEvolution_physical hT hbar q L nu A B C (numberPower q v)
    (terminalPoint T hT)).trans
      (congrArg (fun z : Fock => physicalEvolution hT hbar L nu A B C
        (terminalPoint T hT) z) (numberPower_physical q v))

/-- Literal number moment ||G^q U_L(t)v||, with G^q an actual unbounded
number power on its earned domain. The right side is uniform in L. -/
theorem physicalEvolution_number_moment (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (q L : ℕ)
    (nu : Curves T ℝ) (A B : Curves T OneOp) (C : Curves T PairTensor)
    (hA : ∀ t, IsSelfAdjoint (A t)) (hB : ∀ t, IsSelfAdjoint (B t))
    (v : actualDomain q) (t : Window T) :
    ‖numberPower q ⟨physicalEvolution hT hbar L nu A B C t v,
        (actualDomain_mem_iff q _).mpr
          (physicalEvolution_inDomain hT hbar q L nu A B C v
            ((actualDomain_mem_iff q _).mp v.property) t)⟩‖ ≤
      Real.exp (momentRate hbar q C * (t : ℝ)) * ‖numberPower q v‖ := by
  have he : (⟨physicalEvolution hT hbar L nu A B C t v,
        (actualDomain_mem_iff q _).mpr
          (physicalEvolution_inDomain hT hbar q L nu A B C v
            ((actualDomain_mem_iff q _).mp v.property) t)⟩ : actualDomain q) =
      graphDomainEquiv q (graphEvolution hT hbar q L nu A B C t (numberPower q v)) := by
    apply Subtype.ext
    simpa only [numberPower_physical] using
      (graphEvolution_physical hT hbar q L nu A B C (numberPower q v) t).symm
  rw [he, numberPower_graph]
  exact graphEvolution_norm_le hT hbar hhbar q L nu A B C hA hB (numberPower q v) t

end SixBirdsQGGR.Literature.ActualCutoffEvolutionMoments
end
