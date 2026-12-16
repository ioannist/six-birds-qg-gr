import SixBirdsQGGR.Literature.ActualJointSourceContraction
import SixBirdsQGGR.Literature.ActualSourceOperationReturn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
P6313 SOURCE ONLY / UNCOMPILED. The amplitude remains P6309's genuine joint
Hilbert source-bra matrix element. Its product formula is derived, never a
field or definition. Accepted permanent_binomial_GROUP is used on an arbitrary
complex matrix with earned cross entries0; no passive-unitary premise.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFiniteSourceReadout
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualCellSourceReturn
open SixBirdsQGGR.Literature.ActualJointSourceContraction
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping

variable {d : ℕ} {R : ℝ} {centers : Fin 4→Source.Space}
variable (p : BallPartition R centers (Fin d))

def packetMoment (cells : Fin d→ActualPairOrbit.Cell) (j : Fin 4) (t : ℝ) : ℂ :=
  ∑ c,star (sourceWeight p j c)*sourceWeight p j c*
    ActualPairOrbit.conditionalMultiplier (cells c) t

private def labelWeight (a b : Fin 4) (r : Fin 2) (c : Fin d) : ℂ :=
  if r=0 then sourceWeight p a c else sourceWeight p b c

def packetMatrix (cells : Fin d→ActualPairOrbit.Cell) (a b : Fin 4) (t : ℝ)
    (r s : Fin 2) : ℂ :=
  ∑ c,star (labelWeight p a b r c)*labelWeight p a b s c*
    ActualPairOrbit.conditionalMultiplier (cells c) t

private theorem occupation_product_words (cells : Fin d→ActualPairOrbit.Cell)
    {k : ℕ} (w : Word d k) (t : ℝ) :
    occupationProduct cells (counts w) t=
      ∏ i,ActualPairOrbit.conditionalMultiplier (cells (w i)) t := by
  unfold occupationProduct counts
  simp_rw (config := {congrConsts := false}) [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  simp (config := {congrConsts := false}) only [pow_ite,pow_one,pow_zero]
  exact Fintype.prod_ite_eq (w i) _

private theorem packet_inner_cell (hR : 0 < R) (a : Fin 4) (c : Fin d) :
    inner ℂ (Source.packet R (centers a)) (cellMode p c)=star (sourceWeight p a c) := by
  rw [actual_packet_cell_expansion p hR a]
  exact (cell_modes_orthonormal p).inner_left_fintype (sourceWeight p a) c

private theorem source_leg_inner_cell (hR : 0 < R) (a b : Fin 4) (N : ℕ)
    (i : Fin (N+N)) (c : Fin d) :
    inner ℂ (actualPair R (centers a) (centers b) (blockWord N N i)) (cellMode p c)=
      star (sourceLegWeight p a b N i c) := by
  by_cases hi : blockWord N N i=0
  · simp (config := {congrConsts := false}) only [actualPair,sourceLegWeight,hi,if_true]
    exact packet_inner_cell p hR a c
  · simp (config := {congrConsts := false}) only [actualPair,sourceLegWeight,hi,if_false]
    exact packet_inner_cell p hR b c

private theorem bra_word_sum (hR : 0 < R) (a b : Fin 4) (N : ℕ)
    (v : Word d (N+N)) :
    (∑ u:Word d (N+N),star (sourceWordCoefficient p a b N u)*
      inner ℂ (rawWord p u) (rawWord p v))=
      inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N) (rawWord p v) := by
  have h := congrArg (fun f : InitialSector p (k:=N+N) =>
      inner ℂ f.1 (rawWord p v)) (prepared_source_expansion p hR a b N)
  change inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N) (rawWord p v)=_ at h
  simpa (config := {congrConsts := false}) only [wordInInitial,Submodule.coe_sum,Submodule.coe_smul,
    sum_inner,inner_smul_left] using h.symm

private theorem source_bra_cell_word (hR : 0 < R) (a b : Fin 4) (N : ℕ)
    (v : Word d (N+N)) :
    inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N) (rawWord p v)=
      star (normalization (blockWord N N):ℂ)*(1/((N+N).factorial:ℂ))*
        ∑ sigma:Equiv.Perm (Fin (N+N)),∏ i,star (sourceLegWeight p a b N (sigma i) (v i)) := by
  change inner ℂ
    ((normalization (blockWord N N):ℂ) • symTensor (N+N)
      (fun i => actualPair R (centers a) (centers b) (blockWord N N i)))
    (symTensor (N+N) (fun i => cellMode p (v i)))=_
  rw [inner_smul_left,ActualFreeOccupationReturn.symmetric_permanent]
  simp_rw (config := {congrConsts := false}) [source_leg_inner_cell p hR a b N]
  simp only [starRingEnd_apply]
  ring

private theorem source_contraction_single_word_sum (hR : 0 < R)
    (cells : Fin d→ActualPairOrbit.Cell) (a b : Fin 4) (N : ℕ) (t : ℝ) :
    sourceAmplitude p hR cells a b N t=
      vacuumProduct cells t*∑ v:Word d (N+N),sourceWordCoefficient p a b N v*
        occupationProduct cells (counts v) t*
        inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N) (rawWord p v) := by
  rw [actual_source_bra_contraction,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [← bra_word_sum p hR a b N v,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem source_normalization_budget (N : ℕ) :
    (normalization (blockWord N N):ℂ)*star (normalization (blockWord N N):ℂ)*
      (1/((N+N).factorial:ℂ))=1/(N.factorial:ℂ)^2 := by
  have hk : ((N+N).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (N+N)
  have hn : (N.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hs : star (normalization (blockWord N N):ℂ)=(normalization (blockWord N N):ℂ) := by
    change (starRingEnd ℂ) (normalization (blockWord N N):ℂ)=_
    exact Complex.conj_ofReal _
  rw [hs,← pow_two,normalization_sq,block_stabilizer]
  push_cast
  field_simp [hk,hn] <;> ring

private theorem weighted_word_sum (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) (sigma : Equiv.Perm (Fin (N+N))) :
    (∑ v:Word d (N+N),(∏ i,sourceLegWeight p a b N i (v i))*
        (∏ i,ActualPairOrbit.conditionalMultiplier (cells (v i)) t)*
        (∏ i,star (sourceLegWeight p a b N (sigma i) (v i))))=
      ∏ i,packetMatrix p cells a b t (blockWord N N (sigma i)) (blockWord N N i) := by
  have h := Fintype.prod_sum (fun i:Fin (N+N) => fun c:Fin d =>
    star (sourceLegWeight p a b N (sigma i) c)*sourceLegWeight p a b N i c*
      ActualPairOrbit.conditionalMultiplier (cells c) t)
  calc
    _=∑ v:Word d (N+N),∏ i,
        (star (sourceLegWeight p a b N (sigma i) (v i))*sourceLegWeight p a b N i (v i)*
          ActualPairOrbit.conditionalMultiplier (cells (v i)) t) := by
      apply Finset.sum_congr rfl
      intro v _
      simp (config := {congrConsts := false}) only [Finset.prod_mul_distrib]
      ring
    _=∏ i,∑ c:Fin d,star (sourceLegWeight p a b N (sigma i) c)*
        sourceLegWeight p a b N i c*ActualPairOrbit.conditionalMultiplier (cells c) t := h.symm
    _=_ := by
      apply Finset.prod_congr rfl
      intro i _
      rfl

/-- The original actual source-bra Hilbert contraction returned to the exact
arbitrary-complex2x2 block permanent with ORIGINAL factorial normalization. -/
theorem actual_source_block_permanent (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    sourceAmplitude p hR cells a b N t=
      vacuumProduct cells t*((1/(N.factorial:ℂ)^2)*
        ∑ sigma:Equiv.Perm (Fin (N+N)),∏ i,
          packetMatrix p cells a b t (blockWord N N (sigma i)) (blockWord N N i)) := by
  rw [source_contraction_single_word_sum]
  congr 1
  simp_rw (config := {congrConsts := false}) [source_bra_cell_word p hR a b N,occupation_product_words,
    sourceWordCoefficient,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=((normalization (blockWord N N):ℂ)*star (normalization (blockWord N N):ℂ)*
        (1/((N+N).factorial:ℂ)))*
        ∑ sigma:Equiv.Perm (Fin (N+N)),∏ i,
          packetMatrix p cells a b t (blockWord N N (sigma i)) (blockWord N N i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro sigma _
      rw [← weighted_word_sum p cells a b N t sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _=_ := by rw [source_normalization_budget,Finset.mul_sum]

theorem packet_matrix_diagonal (cells : Fin d→ActualPairOrbit.Cell) (a b : Fin 4) (t : ℝ) :
    packetMatrix p cells a b t 0 0=packetMoment p cells a t ∧
    packetMatrix p cells a b t 1 1=packetMoment p cells b t := by
  simp (config := {congrConsts := false}) [packetMatrix,packetMoment,labelWeight]

theorem packet_matrix_cross_zero (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (hab : a≠b) (t : ℝ) :
    packetMatrix p cells a b t 0 1=0 ∧ packetMatrix p cells a b t 1 0=0 := by
  have hzero : ∀ c:Fin d,
      star (sourceWeight p a c)*sourceWeight p b c=0 ∧
      star (sourceWeight p b c)*sourceWeight p a c=0 := by
    intro c
    by_cases ha : p.label c=a
    · have hb : p.label c≠b := by intro hh; exact hab (ha.symm.trans hh)
      simp (config := {congrConsts := false}) [sourceWeight,ha,hb,hab]
    · simp (config := {congrConsts := false}) [sourceWeight,ha]
  constructor
  · unfold packetMatrix
    apply Finset.sum_eq_zero
    intro c _
    simpa (config := {congrConsts := false}) only [labelWeight,if_pos rfl,if_neg (by decide : (1:Fin 2)≠0),zero_mul] using
      congrArg (fun z:ℂ => z*ActualPairOrbit.conditionalMultiplier (cells c) t) (hzero c).1
  · unfold packetMatrix
    apply Finset.sum_eq_zero
    intro c _
    simpa (config := {congrConsts := false}) only [labelWeight,if_pos rfl,if_neg (by decide : (1:Fin 2)≠0),zero_mul] using
      congrArg (fun z:ℂ => z*ActualPairOrbit.conditionalMultiplier (cells c) t) (hzero c).2

/-- Original all-N source product return, DERIVED from the genuine joint
Hilbert contraction. No output table, local K or normalization is a premise. -/
theorem actual_source_product_return (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (a b : Fin 4) (hab : a≠b) (N : ℕ) (t : ℝ) :
    sourceAmplitude p hR cells a b N t=
      vacuumProduct cells t*packetMoment p cells a t^N*packetMoment p cells b t^N := by
  rw [actual_source_block_permanent,permanent_binomial_GROUP]
  obtain ⟨ha,hb⟩ := packet_matrix_diagonal p cells a b t
  obtain ⟨hab0,hba0⟩ := packet_matrix_cross_zero p cells a b hab t
  rw [ha,hb,hab0,hba0]
  rw [Finset.sum_eq_single 0]
  · simp (config := {congrConsts := false}) [mul_pow]
    ring
  · intro r hr hr0
    simp (config := {congrConsts := false}) [zero_pow hr0]
  · simp (config := {congrConsts := false})

def firstLabel (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩
def secondLabel (j : Fin 2) : Fin 4 := ⟨2+j.val,by omega⟩

private theorem first_ne_second (i j : Fin 2) : firstLabel i≠secondLabel j := by
  intro h
  have hh := congrArg Fin.val h
  dsimp [firstLabel,secondLabel] at hh
  omega

abbrev Branch := ActualFreeOccupationReturn.Branch
abbrev Spin := ActualFreeOccupationReturn.Spin

def branchAmplitude (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) (ij : Branch) : ℂ :=
  sourceAmplitude p hR cells (firstLabel ij.1) (secondLabel ij.2) N t

/-- The actual selected source-spin amplitude, before normalization. Its
coefficients are the genuine joint-Hilbert amplitudes, not a rank-one table. -/
def sourceSuccessfulSpin (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) : Spin :=
  WithLp.toLp 2 (fun ij => branchAmplitude p hR cells N t ij/2)

abbrev TaggedJoint (d : ℕ) := PiLp 2 (fun _ : Branch => Joint d)

def actualTaggedOutput (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) : TaggedJoint d :=
  WithLp.toLp 2 (fun ij => (1/2:ℂ) •
    jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N t)

def matchedSourceProjection (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (v : TaggedJoint d) : Spin :=
  WithLp.toLp 2 (fun ij => inner ℂ
    (jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N 0) (v ij))

/-- The actual branch-matched no-antiparticle/source-bra projection of the
tagged full-pair output IS the spin that is normalized below. -/
theorem actual_source_projection_return (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) :
    matchedSourceProjection p hR cells N (actualTaggedOutput p hR cells N t)=
      sourceSuccessfulSpin p hR cells N t := by
  ext ij
  simp (config := {congrConsts := false}) only [matchedSourceProjection,actualTaggedOutput,sourceSuccessfulSpin,
    PiLp.toLp_apply,inner_smul_right,branchAmplitude,sourceAmplitude]
  ring

theorem actual_tagged_output_normalized (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (hsep : ∀ a b:Fin 4,a≠b→2*R<dist (centers a) (centers b)) (N : ℕ) (t : ℝ) :
    ‖actualTaggedOutput p hR cells N t‖^2=1 := by
  have hn : ∀ ij:Branch,
      ‖jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N t‖=1 := by
    intro ij
    exact joint_source_norm p hR cells _ _ (hsep _ _ (first_ne_second ij.1 ij.2)) N t
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ ij:Branch,‖(1/2:ℂ) •
    jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N t‖^2)=1
  simp (config := {congrConsts := false}) only [norm_smul,hn]
  norm_num

def sourceSuccess (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) : ℝ := ‖sourceSuccessfulSpin p hR cells N t‖^2

theorem source_success_probability (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) :
    sourceSuccess p hR cells N t=(∑ ij:Branch,‖branchAmplitude p hR cells N t ij‖^2)/4 := by
  rw [sourceSuccess,EuclideanSpace.norm_sq_eq]
  simp (config := {congrConsts := false}) only [sourceSuccessfulSpin,norm_div,Complex.norm_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij _
  ring

theorem actual_source_success_bounds (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (hsep : ∀ a b:Fin 4,a≠b→2*R<dist (centers a) (centers b)) (N : ℕ) (t : ℝ) :
    0 ≤ sourceSuccess p hR cells N t ∧ sourceSuccess p hR cells N t≤1 := by
  have hb : ∀ ij:Branch,‖branchAmplitude p hR cells N t ij‖≤1 := by
    intro ij
    have hs := hsep _ _ (first_ne_second ij.1 ij.2)
    have hi := norm_inner_le_norm (𝕜:=ℂ)
      (jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N 0)
      (jointSource p hR cells (firstLabel ij.1) (secondLabel ij.2) N t)
    simpa (config := {congrConsts := false}) only [branchAmplitude,sourceAmplitude,joint_source_norm p hR cells _ _ hs N,
      one_mul] using hi
  constructor
  · exact sq_nonneg _
  · rw [source_success_probability]
    have hsum : (∑ ij:Branch,‖branchAmplitude p hR cells N t ij‖^2)≤4 := by
      calc
        _≤∑ ij:Branch,(1:ℝ) := by
          apply Finset.sum_le_sum
          intro ij _
          nlinarith [hb ij,norm_nonneg (branchAmplitude p hR cells N t ij)]
        _=4 := by norm_num
    linarith

def sourceNormalizedSpin (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) : Spin :=
  ((1/‖sourceSuccessfulSpin p hR cells N t‖:ℝ):ℂ) • sourceSuccessfulSpin p hR cells N t

theorem source_normalized_spin_norm (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) (hp : 0 < sourceSuccess p hR cells N t) :
    ‖sourceNormalizedSpin p hR cells N t‖=1 := by
  have hn : ‖sourceSuccessfulSpin p hR cells N t‖≠0 := by
    intro hz
    simp (config := {congrConsts := false}) [sourceSuccess,hz] at hp
  rw [sourceNormalizedSpin,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0≤1/‖sourceSuccessfulSpin p hR cells N t‖)]
  exact div_mul_cancel₀ 1 hn

theorem source_branch_product_return (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) (ij : Branch) :
    branchAmplitude p hR cells N t ij=
      vacuumProduct cells t*packetMoment p cells (firstLabel ij.1) t^N*
        packetMoment p cells (secondLabel ij.2) t^N :=
  actual_source_product_return p hR cells _ _ (first_ne_second ij.1 ij.2) N t

theorem actual_normalized_source_det_zero (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) :
    ActualFreeOccupationReturn.spinDet (sourceNormalizedSpin p hR cells N t)=0 := by
  unfold ActualFreeOccupationReturn.spinDet
  change
    (((1/‖sourceSuccessfulSpin p hR cells N t‖:ℝ):ℂ)*(branchAmplitude p hR cells N t (0,0)/2))*
      (((1/‖sourceSuccessfulSpin p hR cells N t‖:ℝ):ℂ)*(branchAmplitude p hR cells N t (1,1)/2))-
    (((1/‖sourceSuccessfulSpin p hR cells N t‖:ℝ):ℂ)*(branchAmplitude p hR cells N t (0,1)/2))*
      (((1/‖sourceSuccessfulSpin p hR cells N t‖:ℝ):ℂ)*(branchAmplitude p hR cells N t (1,0)/2))=0
  simp_rw (config := {congrConsts := false}) [source_branch_product_return]
  ring

/-- Actual positive trace-one density of the successfully normalized source
Spin. Normalization is proved from its actual Born success, not supplied. -/
def sourceConditionalDensity (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) (hp : 0 < sourceSuccess p hR cells N t) : Density (Fin 4) :=
  ActualSourceOperationReturn.PureNegativity.pureState (sourceNormalizedSpin p hR cells N t)
    (source_normalized_spin_norm p hR cells N t hp)

/-- Native partial-transpose/CFC negativity of the ACTUAL normalized density.
The universal accepted pure-state spectral law is reused unchanged. -/
theorem actual_source_native_neg_zero (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) (t : ℝ) (hp : 0 < sourceSuccess p hR cells N t) :
    negativity (TwoQubit.partialTranspose (sourceConditionalDensity p hR cells N t hp).matrix)=0 := by
  rw [sourceConditionalDensity,ActualSourceOperationReturn.PureNegativity.pureState_negativity,
    actual_normalized_source_det_zero,norm_zero]

private theorem continuous_multiplier (s : ActualPairOrbit.Cell) :
    Continuous (ActualPairOrbit.conditionalMultiplier s) := by
  have hq : Continuous (ActualPairOrbit.q s) :=
    continuous_iff_continuousAt.2 (fun t => (ActualPairOrbit.q_hasDerivAt s t).continuousAt)
  exact hq.inv₀ (ActualPairOrbit.q_ne_zero s)

private theorem continuous_cell_vacuum (s : ActualPairOrbit.Cell) : Continuous (cellVacuum s) := by
  have hq : Continuous (ActualPairOrbit.q s) :=
    continuous_iff_continuousAt.2 (fun t => (ActualPairOrbit.q_hasDerivAt s t).continuousAt)
  have hph : Continuous (ActualPairOrbit.phase s) :=
    continuous_iff_continuousAt.2 (fun t => (ActualPairOrbit.phase_hasDerivAt s t).continuousAt)
  have hf : Continuous (cellPhase s) := by unfold cellPhase; fun_prop
  exact hf.mul (hph.div hq (ActualPairOrbit.q_ne_zero s))

private theorem continuous_vacuum_product (cells : Fin d→ActualPairOrbit.Cell) :
    Continuous (vacuumProduct cells) := by
  unfold vacuumProduct
  exact continuous_finset_prod Finset.univ (fun c _ => continuous_cell_vacuum (cells c))

private theorem continuous_packet_moment (cells : Fin d→ActualPairOrbit.Cell) (j : Fin 4) :
    Continuous (packetMoment p cells j) := by
  unfold packetMoment
  apply continuous_finset_sum
  intro c _
  exact continuous_const.mul (continuous_multiplier (cells c))

theorem actual_source_success_continuous (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (N : ℕ) : Continuous (sourceSuccess p hR cells N) := by
  have ha : ∀ ij:Branch,Continuous (fun t => branchAmplitude p hR cells N t ij) := by
    intro ij
    have he : (fun t => branchAmplitude p hR cells N t ij)=
        (fun t => vacuumProduct cells t*packetMoment p cells (firstLabel ij.1) t^N*
          packetMoment p cells (secondLabel ij.2) t^N) :=
      funext (fun t => source_branch_product_return p hR cells N t ij)
    rw [he]
    exact ((continuous_vacuum_product cells).mul
      ((continuous_packet_moment p cells (firstLabel ij.1)).pow N)).mul
        ((continuous_packet_moment p cells (secondLabel ij.2)).pow N)
  have he : sourceSuccess p hR cells N=
      (fun t => (∑ ij:Branch,‖branchAmplitude p hR cells N t ij‖^2)/4) :=
    funext (source_success_probability p hR cells N)
  rw [he]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro ij _
  exact (ha ij).norm.pow 2

theorem actual_source_success_at_zero (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (hsep : ∀ a b:Fin 4,a≠b→2*R<dist (centers a) (centers b)) (N : ℕ) :
    sourceSuccess p hR cells N 0=1 := by
  have ha : ∀ ij:Branch,branchAmplitude p hR cells N 0 ij=1 := by
    intro ij
    have hn := joint_source_norm p hR cells (firstLabel ij.1) (secondLabel ij.2)
      (hsep _ _ (first_ne_second ij.1 ij.2)) N 0
    change inner ℂ (jointSource p hR cells _ _ N 0) (jointSource p hR cells _ _ N 0)=1
    rw [inner_self_eq_norm_sq_to_K,hn]
    norm_num
  rw [source_success_probability]
  simp (config := {congrConsts := false}) [ha,Fintype.sum_prod_type,Fin.sum_univ_succ]

/-- An EARNED nonempty positive-time success regime for every finite physical
cell model and N. No arbitrary stronger success margin is a prerequisite. -/
theorem actual_source_positive_time_success (hR : 0 < R) (cells : Fin d→ActualPairOrbit.Cell)
    (hsep : ∀ a b:Fin 4,a≠b→2*R<dist (centers a) (centers b)) (N : ℕ) :
    ∃ epsilon:ℝ,0 < epsilon ∧ ∀ t:ℝ,0 < t→t<epsilon→0 < sourceSuccess p hR cells N t := by
  have hc := actual_source_success_continuous p hR cells N
  have ho : IsOpen {t:ℝ | 0 < sourceSuccess p hR cells N t} :=
    isOpen_lt continuous_const hc
  have hz : (0:ℝ)∈{t:ℝ | 0 < sourceSuccess p hR cells N t} := by
    change 0 < sourceSuccess p hR cells N 0
    rw [actual_source_success_at_zero p hR cells hsep N]
    norm_num
  obtain ⟨epsilon,hepsilon,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  refine ⟨epsilon,hepsilon,?_⟩
  intro t ht hte
  apply hball
  simpa (config := {congrConsts := false}) [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using hte

/-- Full source-parameter instantiation. The source amplitude and density use
the actual averaged printed potential through actualSourceCells. -/
theorem actual_physical_source_positive_native_return
    {G M m c hbar:ℝ} (hG:0 < G) (hM:0 < M) (hR:0 < R) (hm:0 < m) (hc:0 < c)
    (hhbar:0 < hbar) (hweak:3*G*M/R<c^2/4)
    (hsep:∀ a b:Fin 4,a≠b→2*R<dist (centers a) (centers b))
    (N:ℕ) (hMass:M=(N:ℝ)*m) :
    ∃ epsilon:ℝ,0 < epsilon ∧ ∀ t:ℝ,0 < t→t<epsilon→
      ∃ hp:0 < sourceSuccess p hR (actualSourceCells p hG hM hR hm hc hhbar hweak) N t,
        negativity (TwoQubit.partialTranspose
          (sourceConditionalDensity p hR (actualSourceCells p hG hM hR hm hc hhbar hweak) N t hp).matrix)=0 := by
  obtain ⟨epsilon,hepsilon,hpos⟩ := actual_source_positive_time_success p hR
    (actualSourceCells p hG hM hR hm hc hhbar hweak) hsep N
  refine ⟨epsilon,hepsilon,?_⟩
  intro t ht hte
  exact ⟨hpos t ht hte,actual_source_native_neg_zero p hR
    (actualSourceCells p hG hM hR hm hc hhbar hweak) N t (hpos t ht hte)⟩

end SixBirdsQGGR.Literature.ActualFiniteSourceReadout
end

