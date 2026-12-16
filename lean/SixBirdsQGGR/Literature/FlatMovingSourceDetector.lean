import SixBirdsQGGR.Literature.ActualFiniteSourceReadout

/-! P6318 SOURCE ONLY / ROOT SOLE COMPILER.
The flattened free one-particle Hamiltonian is mc² times identity. Its actual
scalar unitary is lifted by the accepted positive tensor functor to the genuine
fixed-degree source, THEN injected into the SAME active Joint at time0. The
source's common phase is a theorem, never the definition of a free source.
Interaction output, scalar epsilon, P6313 readout and P6314 dynamics are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators InnerProductSpace TensorProduct

namespace SixBirdsQGGR.Literature.FlatMovingSourceDetector
open SourceModeFockIsometry ActualFreeOccupationReturn
open ActualCellSourceReturn ActualJointSourceContraction ActualFiniteSourceReadout
open FiniteTimeScalarAdapter

abbrev Spin := ActualFiniteSourceReadout.Spin

/-- Independent scalar exponential of the FLATTENED one-particle free rest
Hamiltonian mc² I, with the source's negative Schrodinger phase convention. -/
def freePhase (m c hbar t : ℝ) : ℂ :=
  Complex.exp (((-m*c^2*t/hbar:ℝ):ℂ)*Complex.I)

theorem freePhase_norm (m c hbar t : ℝ) : ‖freePhase m c hbar t‖=1 := by
  exact Complex.norm_exp_ofReal_mul_I (-m*c^2*t/hbar)

private theorem freePhase_star_mul (m c hbar t : ℝ) :
    star (freePhase m c hbar t)*freePhase m c hbar t=1 := by
  change (starRingEnd ℂ) (freePhase m c hbar t)*freePhase m c hbar t=1
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    freePhase_norm,one_pow,Complex.ofReal_one]

/-- Actual one-particle free unitary, independently lifted below to genuine
positive source tensors; no source degree or detector amplitude is read here. -/
def flatFree (m c hbar t : ℝ) : OneParticle ≃ₗᵢ[ℂ] OneParticle where
  toFun u := freePhase m c hbar t • u
  invFun u := star (freePhase m c hbar t) • u
  left_inv u := by
    change star (freePhase m c hbar t) • (freePhase m c hbar t • u)=u
    rw [smul_smul,freePhase_star_mul,one_smul]
  right_inv u := by
    change freePhase m c hbar t • (star (freePhase m c hbar t) • u)=u
    rw [smul_smul,mul_comm,freePhase_star_mul,one_smul]
  map_add' u v := smul_add _ _ _
  map_smul' a u := by simp (config := {congrConsts := false}) only [smul_smul,mul_comm,RingHom.id_apply]
  norm_map' u := by
    change ‖freePhase m c hbar t • u‖=‖u‖
    calc
      _=‖freePhase m c hbar t‖*‖u‖ := norm_smul _ _
      _=_ := by rw [freePhase_norm,one_mul]

private theorem pure_common_scalar (z : ℂ) : ∀ k (f : Fin k→OneParticle),
    SourceModeFockIsometry.pure k (fun i => z • f i)=z^k • SourceModeFockIsometry.pure k f
  | 0,_ => by
    change (1:ℂ)=z^0 • (1:ℂ)
    simp (config := {congrConsts := false}) only [pow_zero,one_smul]
  | k+1,f => by
    change (z • f 0) ⊗ₜ[ℂ] SourceModeFockIsometry.pure k (fun i => z • f i.succ)=_
    rw [pure_common_scalar]
    change (z • f 0) ⊗ₜ[ℂ] (z^k • SourceModeFockIsometry.pure k (fun i => f i.succ))=
      z^(k+1) • (f 0 ⊗ₜ[ℂ] SourceModeFockIsometry.pure k (fun i => f i.succ))
    simp (config := {congrConsts := false}) only [TensorProduct.smul_tmul,TensorProduct.tmul_smul,
      smul_smul,pow_succ,mul_comm]

private theorem completePure_common_scalar (z : ℂ) (k : ℕ) (f : Fin k→OneParticle) :
    completePure k (fun i => z • f i)=z^k • completePure k f := by
  change (UniformSpace.Completion.toComplₗᵢ : Power k→ₗᵢ[ℂ]
    UniformSpace.Completion (Power k)) (SourceModeFockIsometry.pure k (fun i => z • f i))=_
  rw [pure_common_scalar,map_smul]
  rfl

private theorem normalizedWord_common_scalar (z : ℂ) (q : Fin 2→OneParticle)
    (k : ℕ) (a : Fin k→Fin 2) :
    normalizedWord (fun r => z • q r) k a=z^k • normalizedWord q k a := by
  change (normalization a:ℂ) •
    ((1/(k.factorial:ℂ)) • ∑ s : Equiv.Perm (Fin k),
      completePure k (fun i => z • q (a (s i))))=_
  simp_rw (config := {congrConsts := false}) [completePure_common_scalar]
  rw [← Finset.smul_sum]
  change (normalization a:ℂ) • ((1/(k.factorial:ℂ)) •
    (z^k • ∑ s : Equiv.Perm (Fin k),completePure k (fun i => q (a (s i)))))=
    z^k • ((normalization a:ℂ) • ((1/(k.factorial:ℂ)) •
      ∑ s : Equiv.Perm (Fin k),completePure k (fun i => q (a (s i)))))
  simp (config := {congrConsts := false}) only [smul_smul,mul_comm,mul_left_comm,mul_assoc]

/-- The independent accepted second-quantization word law earns the same
fixed-degree scalar on the ORIGINAL full symmetric Fock source word. -/
theorem full_fock_free_source_phase (m c hbar t : ℝ) (R : ℝ)
    (A B : Source.Space) (N : ℕ) :
    secondQuantization (flatFree m c hbar t)
      (fockWord (actualPair R A B) (N+N) (blockWord N N))=
    freePhase m c hbar t^(N+N) •
      fockWord (actualPair R A B) (N+N) (blockWord N N) := by
  rw [second_quantization_word]
  apply lp.ext
  funext k
  by_cases hk : k=N+N
  · subst k
    simp (config := {congrConsts := false}) only
      [fockWord,lp.single_apply_self,lp.coeFn_smul,Pi.smul_apply]
    apply Subtype.ext
    exact normalizedWord_common_scalar _ _ _ _
  · simp (config := {congrConsts := false}) only [fockWord,lp.single_apply,
      Pi.single_eq_of_ne hk,smul_zero,lp.coeFn_smul,Pi.smul_apply]

variable {d : ℕ} {R : ℝ} {centers : Fin 4→Source.Space}
variable (p : BallPartition R centers (Fin d))

/-- The ACTUAL freely evolved source in its genuine positive fixed-degree
carrier: tensor functor applied to the independently specified flat free U. -/
def freeSourceAmbient (m c hbar t : ℝ) (a b : Fin 4) (N : ℕ) :
    UniformSpace.Completion (Power (N+N)) :=
  completedTensorUnitary (flatFree m c hbar t) (N+N)
    (sourceAmbient (R:=R) (centers:=centers) a b N)

/-- Exact degree2N return, all source masses/times and every adapted partition.
This theorem, rather than a phase definition, pays the free-source obligation. -/
theorem free_source_phase (m c hbar t : ℝ) (a b : Fin 4) (N : ℕ) :
    freeSourceAmbient (R:=R) (centers:=centers) m c hbar t a b N=
      freePhase m c hbar t^(N+N) •
        sourceAmbient (R:=R) (centers:=centers) a b N := by
  change completedTensorUnitary (flatFree m c hbar t) (N+N)
    ((normalization (blockWord N N):ℂ) •
      symTensor (N+N) (fun i => actualPair R (centers a) (centers b) (blockWord N N i)))=_
  rw [map_smul,completed_tensor_symmetric]
  exact normalizedWord_common_scalar _ _ _ _

def freePreparedSource (hR : 0 < R) (m c hbar t : ℝ) (a b : Fin 4) (N : ℕ) :
    InitialSector p (k:=N+N) :=
  ⟨freeSourceAmbient (R:=R) (centers:=centers) m c hbar t a b N,by
    rw [free_source_phase]
    exact (InitialSector p).smul_mem _ (original_source_mem_initial p hR a b N)⟩

theorem free_prepared_source_phase (hR : 0 < R) (m c hbar t : ℝ)
    (a b : Fin 4) (N : ℕ) :
    freePreparedSource p hR m c hbar t a b N=
      freePhase m c hbar t^(N+N) • preparedSource p hR a b N := by
  apply Subtype.ext
  exact free_source_phase m c hbar t a b N

/-- The B4 freely evolved detector source, in the SAME active Joint carrier.
Only its actual initial-degree source subspace is transported; no universal
particle/antiparticle occupation identification is assumed. -/
def movingSource (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) : Joint d :=
  sourceJointIsometry p cells 0 (freePreparedSource p hR m c hbar t a b N)

theorem moving_source_phase (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) :
    movingSource p hR cells m c hbar a b N t=
      freePhase m c hbar t^(N+N) • jointSource p hR cells a b N 0 := by
  change sourceJointIsometry p cells 0 (freePreparedSource p hR m c hbar t a b N)=_
  rw [free_prepared_source_phase,map_smul]
  rfl

def detectorPhase (m c hbar : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  star (freePhase m c hbar t^(N+N))

theorem detectorPhase_norm (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    ‖detectorPhase m c hbar N t‖=1 := by
  simp (config := {congrConsts := false}) only
    [detectorPhase,norm_star,norm_pow,freePhase_norm,one_pow]

/-- Actual moving-bra amplitude against the UNCHANGED full interaction output. -/
def movingAmplitude (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (movingSource p hR cells m c hbar a b N t)
    (jointSource p hR cells a b N t)

theorem moving_amplitude_return (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) :
    movingAmplitude p hR cells m c hbar a b N t=
      detectorPhase m c hbar N t*sourceAmplitude p hR cells a b N t := by
  change inner ℂ (movingSource p hR cells m c hbar a b N t) _=_
  rw [moving_source_phase,inner_smul_left]
  rfl

def movingProjection (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) (v : TaggedJoint d) : Spin :=
  WithLp.toLp 2 (fun ij => inner ℂ
    (movingSource p hR cells m c hbar (firstLabel ij.1) (secondLabel ij.2) N t) (v ij))

def movingSuccessfulSpin (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) : Spin :=
  movingProjection p hR cells m c hbar N t (actualTaggedOutput p hR cells N t)

theorem moving_successful_spin_return (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    movingSuccessfulSpin p hR cells m c hbar N t=
      detectorPhase m c hbar N t • sourceSuccessfulSpin p hR cells N t := by
  ext ij
  change inner ℂ (movingSource p hR cells m c hbar
      (firstLabel ij.1) (secondLabel ij.2) N t)
    ((1/2:ℂ) • jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N t)=
      detectorPhase m c hbar N t*(branchAmplitude p hR cells N t ij/2)
  rw [moving_source_phase,inner_smul_left,inner_smul_right]
  change detectorPhase m c hbar N t*((1/2:ℂ)*
    sourceAmplitude p hR cells (firstLabel ij.1) (secondLabel ij.2) N t)=_
  change detectorPhase m c hbar N t*((1/2:ℂ)*branchAmplitude p hR cells N t ij)=_
  ring

def movingSuccess (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ‖movingSuccessfulSpin p hR cells m c hbar N t‖^2

/-- Same actual Born success, including unsuccessful times; no positivity
premise or division is used to establish this identity. -/
theorem moving_success_eq (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    movingSuccess p hR cells m c hbar N t=sourceSuccess p hR cells N t := by
  change ‖movingSuccessfulSpin p hR cells m c hbar N t‖^2=_
  rw [moving_successful_spin_return,norm_smul,detectorPhase_norm,one_mul]
  rfl

def movingNormalizedSpin (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) : Spin :=
  ((1/‖movingSuccessfulSpin p hR cells m c hbar N t‖:ℝ):ℂ) •
    movingSuccessfulSpin p hR cells m c hbar N t

theorem moving_normalized_spin_return (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    movingNormalizedSpin p hR cells m c hbar N t=
      detectorPhase m c hbar N t • sourceNormalizedSpin p hR cells N t := by
  change ((1/‖movingSuccessfulSpin p hR cells m c hbar N t‖:ℝ):ℂ) •
    movingSuccessfulSpin p hR cells m c hbar N t=_
  rw [moving_successful_spin_return,norm_smul,detectorPhase_norm,one_mul]
  change _=detectorPhase m c hbar N t •
    (((1/‖sourceSuccessfulSpin p hR cells N t‖:ℝ):ℂ) • sourceSuccessfulSpin p hR cells N t)
  exact smul_comm _ _ _

theorem static_success_pos (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < movingSuccess p hR cells m c hbar N t) :
    0 < sourceSuccess p hR cells N t := by
  rwa [moving_success_eq] at hp

theorem moving_normalized_spin_norm (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < movingSuccess p hR cells m c hbar N t) :
    ‖movingNormalizedSpin p hR cells m c hbar N t‖=1 := by
  rw [moving_normalized_spin_return,norm_smul,detectorPhase_norm,
    source_normalized_spin_norm p hR cells N t (static_success_pos p hR cells m c hbar N t hp),
    one_mul]

def movingConditionalDensity (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < movingSuccess p hR cells m c hbar N t) : Density (Fin 4) :=
  ActualSourceOperationReturn.PureNegativity.pureState
    (movingNormalizedSpin p hR cells m c hbar N t)
    (moving_normalized_spin_norm p hR cells m c hbar N t hp)

private theorem pureMatrix_unit_phase (z : ℂ) (hz : ‖z‖=1) (v : Spin) :
    ActualSourceOperationReturn.PureNegativity.pureMatrix (z • v)=
      ActualSourceOperationReturn.PureNegativity.pureMatrix v := by
  have hzz : z*star z=1 := by
    change z*(starRingEnd ℂ) z=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  ext i j
  change (z*v (TwoQubit.first i,TwoQubit.second i))*
      star (z*v (TwoQubit.first j,TwoQubit.second j))=
    v (TwoQubit.first i,TwoQubit.second i)*star (v (TwoQubit.first j,TwoQubit.second j))
  rw [star_mul]
  calc
    _=(z*star z)*(v (TwoQubit.first i,TwoQubit.second i)*
        star (v (TwoQubit.first j,TwoQubit.second j))) := by ring
    _=_ := by rw [hzz,one_mul]

private theorem density_eq_of_matrix_eq (rho sigma : Density (Fin 4))
    (h : rho.matrix=sigma.matrix) : rho=sigma := by
  cases rho
  cases sigma
  cases h
  rfl

/-- EXACT same actual successful normalized density, not only the same Neg. -/
theorem moving_density_eq (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < movingSuccess p hR cells m c hbar N t) :
    movingConditionalDensity p hR cells m c hbar N t hp=
      sourceConditionalDensity p hR cells N t (static_success_pos p hR cells m c hbar N t hp) := by
  apply density_eq_of_matrix_eq
  change ActualSourceOperationReturn.PureNegativity.pureMatrix
    (movingNormalizedSpin p hR cells m c hbar N t)=
      ActualSourceOperationReturn.PureNegativity.pureMatrix (sourceNormalizedSpin p hR cells N t)
  rw [moving_normalized_spin_return,pureMatrix_unit_phase _ (detectorPhase_norm m c hbar N t)]

theorem moving_native_neg_zero (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < movingSuccess p hR cells m c hbar N t) :
    negativity (TwoQubit.partialTranspose
      (movingConditionalDensity p hR cells m c hbar N t hp).matrix)=0 := by
  rw [moving_density_eq]
  exact actual_source_native_neg_zero p hR cells N t _

/-- Physical common-m,c,hbar specialization, all N and real t. The original
successful-time premise is unchanged and exactly matches the moving event. -/
theorem actual_flat_b4_return {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) (N : ℕ) (t : ℝ) :
    let cells := actualSourceCells p hG hM hR hm hc hhbar hweak
    movingSuccess p hR cells m c hbar N t=sourceSuccess p hR cells N t ∧
    ∀ hp : 0 < movingSuccess p hR cells m c hbar N t,
      movingConditionalDensity p hR cells m c hbar N t hp=
        sourceConditionalDensity p hR cells N t (static_success_pos p hR cells m c hbar N t hp) ∧
      negativity (TwoQubit.partialTranspose
        (movingConditionalDensity p hR cells m c hbar N t hp).matrix)=0 := by
  dsimp only
  refine ⟨moving_success_eq p hR _ m c hbar N t,?_⟩
  intro hp
  exact ⟨moving_density_eq p hR _ m c hbar N t hp,
    moving_native_neg_zero p hR _ m c hbar N t hp⟩

end SixBirdsQGGR.Literature.FlatMovingSourceDetector
end
