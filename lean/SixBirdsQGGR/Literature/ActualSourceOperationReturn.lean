import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualFreeReadoutWitness
import SixBirdsQGGR.Foundation.Quantum
import SixBirdsQGGR.Foundation.TwoQubit
import SixBirdsQGGR.Foundation.Negativity
import SixBirdsQGGR.Literature.ActualFreeBaselineObstruction
import SixBirdsQGGR.Mediation.Classification
import SixBirdsQGGR.Mediation.SienickiChannelReturn
import Mathlib.Analysis.Matrix.PosDef


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped Topology InnerProductSpace BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Literature.ActualSourceOperationReturn.SourceFilter
open SourceModeFockIsometry ActualFreeOccupationReturn ActualFreePhysicalScaling
open FiniteTimeScalarAdapter

/-- Arbitrary spin amplitudes are encoded into the SAME literal matter
preparation used by the original equal-superposition source. -/
def encode (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    Spin →ₗ[ℂ] TaggedMatter where
  toFun v := WithLp.toLp 2 (fun b => v b • blockFock (input b) (N,N))
  map_add' v w := by
    apply PiLp.ext
    intro b
    simp only [PiLp.toLp_apply,PiLp.add_apply,add_smul]
  map_smul' z v := by
    apply PiLp.ext
    intro b
    change (z*v b) • blockFock (input b) (N,N) = z • (v b • blockFock (input b) (N,N))
    exact mul_smul z (v b) _

def evolve (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    TaggedMatter →ₗ[ℂ] TaggedMatter where
  toFun v := WithLp.toLp 2 (fun b => secondQuantization U (v b))
  map_add' v w := by
    apply PiLp.ext
    intro b
    simp only [PiLp.toLp_apply,PiLp.add_apply,map_add]
  map_smul' z v := by
    apply PiLp.ext
    intro b
    change secondQuantization U (z • v b) = z • secondQuantization U (v b)
    exact map_smul (secondQuantization U) z (v b)

/-- The actual branch-matched Fock bra, applied to arbitrary tagged matter.
No preservation of the preparation image by the full evolution is assumed. -/
def decode (out : Branch → Fin 2 → OneParticle) (N : ℕ) :
    TaggedMatter →ₗ[ℂ] Spin where
  toFun v := WithLp.toLp 2 (fun b => inner ℂ (blockFock (out b) (N,N)) (v b))
  map_add' v w := by
    apply PiLp.ext
    intro b
    simp only [PiLp.toLp_apply,PiLp.add_apply,inner_add_right]
  map_smul' z v := by
    apply PiLp.ext
    intro b
    change inner ℂ (blockFock (out b) (N,N)) (z • v b) = z * inner ℂ (blockFock (out b) (N,N)) (v b)
    exact inner_smul_right _ _ _

def sourceFilter (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : Spin →ₗ[ℂ] Spin :=
  (decode out N).comp ((evolve U).comp (encode input N))

theorem source_filter_apply (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) (v : Spin) (b : Branch) :
    sourceFilter U out input N v b = branchCoefficient U out input N b * v b := by
  change inner ℂ (blockFock (out b) (N,N))
      (secondQuantization U (v b • blockFock (input b) (N,N))) =
    inner ℂ (blockFock (out b) (N,N))
      (secondQuantization U (blockFock (input b) (N,N))) * v b
  rw [map_smul,inner_smul_right]
  exact mul_comm _ _

theorem encode_norm_sq (input : Branch → Fin 2 → OneParticle)
    (hi : ∀ b, Orthonormal ℂ (input b)) (N : ℕ) (v : Spin) :
    ‖encode input N v‖^2 = ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro b _
  change ‖v b • blockFock (input b) (N,N)‖^2 = ‖v b‖^2
  rw [norm_smul,(block_fock_orthonormal _ (hi b)).norm_eq_one, mul_one]

theorem evolve_norm_sq (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (v : TaggedMatter) :
    ‖evolve U v‖^2 = ‖v‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,evolve,LinearMap.coe_mk,AddHom.coe_mk,
    PiLp.toLp_apply,LinearIsometryEquiv.norm_map]

theorem decode_norm_sq_le (out : Branch → Fin 2 → OneParticle)
    (ho : ∀ b, Orthonormal ℂ (out b)) (N : ℕ) (v : TaggedMatter) :
    ‖decode out N v‖^2 ≤ ‖v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro b _
  change ‖inner ℂ (blockFock (out b) (N,N)) (v b)‖^2 ≤ ‖v b‖^2
  have h := norm_inner_le_norm (𝕜 := ℂ) (blockFock (out b) (N,N)) (v b)
  rw [(block_fock_orthonormal _ (ho b)).norm_eq_one,one_mul] at h
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith

theorem source_filter_contractive (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle)
    (ho : ∀ b, Orthonormal ℂ (out b)) (hi : ∀ b, Orthonormal ℂ (input b))
    (N : ℕ) (v : Spin) : ‖sourceFilter U out input N v‖ ≤ ‖v‖ := by
  have h : ‖sourceFilter U out input N v‖^2 ≤ ‖v‖^2 := by
    calc
      _ ≤ ‖evolve U (encode input N v)‖^2 := decode_norm_sq_le out ho N _
      _ = ‖encode input N v‖^2 := evolve_norm_sq U _
      _ = ‖v‖^2 := encode_norm_sq input hi N v
  nlinarith [norm_nonneg (sourceFilter U out input N v),norm_nonneg v]

def plusSpin : Spin := WithLp.toLp 2 (fun _ => (1/2:ℂ))

theorem encode_plus (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    encode input N plusSpin = preparedTagged input N := rfl

theorem evolve_prepared (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    evolve U (preparedTagged input N) = propagatedTagged U input N := rfl

theorem source_filter_plus (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    sourceFilter U out input N plusSpin = successfulSpin U out input N := rfl

def filterMatrix (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : CMatrix Branch Branch :=
  Matrix.diagonal (branchCoefficient U out input N)

/-- Equality on EVERY complex spin input, not only the equal superposition. -/
theorem source_filter_matrix (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    sourceFilter U out input N = Matrix.toEuclideanLin (filterMatrix U out input N) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro b
  rw [source_filter_apply]
  change _ = ((Matrix.diagonal (branchCoefficient U out input N)) *ᵥ v.ofLp) b
  exact (Matrix.mulVec_diagonal _ _ b).symm

theorem actual_conditional_filter (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    ((1/‖sourceFilter U out input N plusSpin‖:ℝ):ℂ) •
      sourceFilter U out input N plusSpin = conditionalSpin U out input N := by
  rw [source_filter_plus]
  rfl

/-- Exact positive map at every finite ancilla, on the actual source matrix.
The normalization after success is a separate, generally nonlinear operation. -/
theorem filter_amplification_positive {A : Type*} [Fintype A] [DecidableEq A]
    (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (R : CMatrix (Branch × A) (Branch × A)) (hR : R.PosSemidef) :
    (((filterMatrix U out input N ⊗ₖ (1:CMatrix A A)) * R *
      (filterMatrix U out input N ⊗ₖ (1:CMatrix A A))ᴴ)).PosSemidef :=
  hR.mul_mul_conjTranspose_same _

/-- A product matrix representation would force the ORIGINAL source
coefficient determinant to vanish. No local-unitarity premise is needed. -/
theorem product_filter_coefficient_det_zero (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (A B : CMatrix (Fin 2) (Fin 2))
    (h : filterMatrix U out input N = A ⊗ₖ B) :
    coefficientDet (branchCoefficient U out input N) = 0 := by
  have hc (b : Branch) : branchCoefficient U out input N b = A b.1 b.1 * B b.2 b.2 := by
    have hi := congrFun (congrFun h b) b
    simpa only [filterMatrix,Matrix.diagonal_apply_eq,Matrix.kroneckerMap_apply] using hi
  change branchCoefficient U out input N (0,0)*branchCoefficient U out input N (1,1)-
    branchCoefficient U out input N (0,1)*branchCoefficient U out input N (1,0)=0
  rw [hc,hc,hc,hc]
  ring

theorem positive_actual_readout_filter_not_product
    (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N)
    (hr : 0 < conditionalDeterminantReadout U out input N)
    (A B : CMatrix (Fin 2) (Fin 2)) :
    filterMatrix U out input N ≠ A ⊗ₖ B := by
  intro h
  have hd := product_filter_coefficient_det_zero U out input N A B h
  rw [actual_conditional_readout U out input N hp,hd,norm_zero,zero_div] at hr
  exact (lt_irrefl 0) hr

/-- The source's stronger common-free-phase assertion has an exact operator
return. It is tested on the actual Fock preparation, before compression. -/
theorem common_preparation_phase_filter (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hi : ∀ b, Orthonormal ℂ (input b)) (z : ℂ)
    (hphase : ∀ b, secondQuantization U (blockFock (input b) (N,N)) =
      z • blockFock (input b) (N,N)) :
    filterMatrix U input input N = z • (1:CMatrix Branch Branch) := by
  have hc (b : Branch) : branchCoefficient U input input N b = z := by
    change inner ℂ (blockFock (input b) (N,N))
      (secondQuantization U (blockFock (input b) (N,N))) = z
    rw [hphase,inner_smul_right,inner_self_eq_norm_sq_to_K,
      (block_fock_orthonormal _ (hi b)).norm_eq_one]
    simp
  ext b c
  simp only [filterMatrix,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp [hc]

/-- The actual original full Fock evolution and branch-matched source return
produce a contractive spin operation which cannot factor into ANY local
pair of spin operators. Classical correlated mixtures are not excluded by
this tensor-factorization statement alone. -/
theorem actual_nonproduct_source_filter_all_mass (N : ℕ) (hN : 1 ≤ N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1) ≤ K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6), ∃ epsilon > 0, ∃ p > 0,
      ∀ m : ℝ, 0 < m →
        conditionalDeterminantReadout (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N = epsilon ∧
        successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N = p ∧
        (∀ v : Spin, ‖sourceFilter (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N v‖ ≤ ‖v‖) ∧
        (∀ A B : CMatrix (Fin 2) (Fin 2),
          filterMatrix (freeUnitary m (theta/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N ≠ A ⊗ₖ B) ∧
        (∀ z : ℂ, ¬ (∀ b, secondQuantization (freeUnitary m (theta/m))
          (blockFock (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) b) (N,N)) =
          z • blockFock (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) b) (N,N))) ∧
        (∀ i j : Fin 4, ∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y < theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 := by
  obtain ⟨theta,htheta,hdet,hmax,epsilon,hepsilon,p,hp,hall⟩ :=
    ActualFreeReadoutWitness.actual_positive_timelike_readout_all_mass N hN hK
  refine ⟨theta,htheta,epsilon,hepsilon,p,hp,?_⟩
  intro m hm
  obtain ⟨hr,hs,hnorm,horth,hsep,htime,hradius,hratio⟩ := hall m hm
  have hnot (A B : CMatrix (Fin 2) (Fin 2)) :
      filterMatrix (freeUnitary m (theta/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N ≠ A ⊗ₖ B := by
    apply positive_actual_readout_filter_not_product
    · rw [hs]
      exact hp
    · rw [hr]
      exact hepsilon
  refine ⟨hr,hs,?_,hnot,?_,htime,hradius,hratio⟩
  · intro v
    exact source_filter_contractive _ _ _ horth horth N v
  · intro z hz
    apply hnot (z • 1) 1
    rw [common_preparation_phase_filter _ _ N horth z hz]
    simp only [Matrix.smul_kronecker,Matrix.one_kronecker_one]

end SixBirdsQGGR.Literature.ActualSourceOperationReturn.SourceFilter
end


/-!
P6296 SOURCE CANDIDATE ONLY. ROOT owns compiler/axiom qualification.

The state is the actual outer product of the accepted complex conditional
source amplitudes. Negativity is Foundation.Negativity's intrinsic CFC
trace-norm quantity. The generic eight-scalar characteristic-polynomial law
is independent of normalization, conjugation and any target readout.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped BigOperators InnerProductSpace ComplexConjugate ComplexOrder
namespace SixBirdsQGGR.Literature.ActualSourceOperationReturn.PureNegativity
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer

/-- First spin is the most significant register, exactly as in TwoQubit. -/
def flatSpin (v : Spin) (i : Fin 4) : ℂ :=
  v (TwoQubit.first i, TwoQubit.second i)

/-- Ordinary, unnormalized pure outer product. Its trace is norm(v)^2. -/
def pureMatrix (v : Spin) : CMatrix (Fin 4) (Fin 4) :=
  Matrix.vecMulVec (flatSpin v) (star (flatSpin v))

theorem pureMatrix_positive (v : Spin) : (pureMatrix v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (flatSpin v)

theorem pureMatrix_hermitian (v : Spin) : (pureMatrix v).IsHermitian :=
  (pureMatrix_positive v).isHermitian

theorem spin_norm_four (v : Spin) :
    ‖v‖^2=‖v (0,0)‖^2+‖v (0,1)‖^2+‖v (1,0)‖^2+‖v (1,1)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact coefficient_norm_four (fun b =>v b)

theorem mul_conj_norm_sq (z : ℂ) : z*conj z=((‖z‖^2:ℝ):ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Conjugated amplitude mass, without any unit-norm assumption. -/
theorem complex_spin_mass (v : Spin) :
    v (0,0)*conj (v (0,0))+v (0,1)*conj (v (0,1))+
      v (1,0)*conj (v (1,0))+v (1,1)*conj (v (1,1))=((‖v‖^2:ℝ):ℂ) := by
  rw [spin_norm_four]
  simp only [mul_conj_norm_sq,Complex.ofReal_add]

theorem pureMatrix_trace (v : Spin) : Matrix.trace (pureMatrix v)=((‖v‖^2:ℝ):ℂ) := by
  change (∑ i : Fin 4,flatSpin v i*conj (flatSpin v i))=_
  rw [Fin.sum_univ_four]
  change v (0,0)*conj (v (0,0))+v (0,1)*conj (v (0,1))+
    v (1,0)*conj (v (1,0))+v (1,1)*conj (v (1,1))=((‖v‖^2:ℝ):ℂ)
  exact complex_spin_mass v

/-- Genuine positive trace-one state, with no target-valued field. -/
def pureState (v : Spin) (hv : ‖v‖=1) : Density (Fin 4) where
  matrix := pureMatrix v
  positive := pureMatrix_positive v
  trace_one := by rw [pureMatrix_trace,hv]; norm_num

def transposed (v : Spin) : CMatrix (Fin 4) (Fin 4) :=
  TwoQubit.partialTranspose (pureMatrix v)

theorem transposed_hermitian (v : Spin) : (transposed v).IsHermitian :=
  TwoQubit.partialTranspose_hermitian _ (pureMatrix_hermitian v)

theorem transposed_trace (v : Spin) (hv : ‖v‖=1) : Matrix.trace (transposed v)=1 := by
  rw [transposed,TwoQubit.trace_partialTranspose,pureMatrix_trace,hv]
  norm_num

/-- Partial transpose of x*y^T, with eight INDEPENDENT complex entries.
The upper-case entries are not assumed conjugates of lower-case entries. -/
def algebraicPT (a b c d A B C D : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  !![a*A,b*A,a*C,b*C;
     a*B,b*B,a*D,b*D;
     c*A,d*A,c*C,d*C;
     c*B,d*B,c*D,d*D]

/-- Independent exact finite algebraic law, including singular and
repeated-root cases. No invertibility, Schmidt form, phase or positivity
premise occurs in this polynomial identity. -/
private theorem det_four_rows (M : CMatrix (Fin 4) (Fin 4)) :
    M.det =
      M 0 0 * (M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
        M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1) -
      M 0 1 * (M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
        M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0) +
      M 0 2 * (M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
        M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0) -
      M 0 3 * (M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
        M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1:ℂ)^0 * M 0 0 * (M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1) +
    (-1:ℂ)^1 * M 0 1 * (M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0) +
    (-1:ℂ)^2 * M 0 2 * (M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0) +
    (-1:ℂ)^3 * M 0 3 * (M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0) =
    M 0 0 * (M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1) - M 0 1 * (M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0) + M 0 2 * (M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0) - M 0 3 * (M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0)
  ring

private theorem shifted_PT_det (a b c d A B C D z : ℂ) :
    (!![z-a*A,-b*A,-a*C,-b*C;
        -a*B,z-b*B,-a*D,-b*D;
        -c*A,-d*A,z-c*C,-d*C;
        -c*B,-d*B,-c*D,z-d*D] : CMatrix (Fin 4) (Fin 4)).det =
      (z^2-(a*A+b*B+c*C+d*D)*z+(a*d-b*c)*(A*D-B*C))*
      (z^2-(a*d-b*c)*(A*D-B*C)) := by
  rw [det_four_rows]
  change (z-a*A) * ((z-b*B)*(z-c*C)*(z-d*D)-(z-b*B)*(-d*C)*(-c*D)-(-a*D)*(-d*A)*(z-d*D)+(-a*D)*(-d*C)*(-d*B)+(-b*D)*(-d*A)*(-c*D)-(-b*D)*(z-c*C)*(-d*B)) - (-b*A) * ((-a*B)*(z-c*C)*(z-d*D)-(-a*B)*(-d*C)*(-c*D)-(-a*D)*(-c*A)*(z-d*D)+(-a*D)*(-d*C)*(-c*B)+(-b*D)*(-c*A)*(-c*D)-(-b*D)*(z-c*C)*(-c*B)) + (-a*C) * ((-a*B)*(-d*A)*(z-d*D)-(-a*B)*(-d*C)*(-d*B)-(z-b*B)*(-c*A)*(z-d*D)+(z-b*B)*(-d*C)*(-c*B)+(-b*D)*(-c*A)*(-d*B)-(-b*D)*(-d*A)*(-c*B)) - (-b*C) * ((-a*B)*(-d*A)*(-c*D)-(-a*B)*(z-c*C)*(-d*B)-(z-b*B)*(-c*A)*(-c*D)+(z-b*B)*(z-c*C)*(-c*B)+(-a*D)*(-c*A)*(-d*B)-(-a*D)*(-d*A)*(-c*B)) =
    (z^2-(a*A+b*B+c*C+d*D)*z+(a*d-b*c)*(A*D-B*C))*(z^2-(a*d-b*c)*(A*D-B*C))
  ring

theorem algebraicPT_charpoly (a b c d A B C D : ℂ) :
    (algebraicPT a b c d A B C D).charpoly=
      (Polynomial.X^2-Polynomial.C (a*A+b*B+c*C+d*D)*Polynomial.X+
        Polynomial.C ((a*d-b*c)*(A*D-B*C)))*
      (Polynomial.X^2-Polynomial.C ((a*d-b*c)*(A*D-B*C))) := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly]
  let M : CMatrix (Fin 4) (Fin 4) :=
    !![z-a*A,-b*A,-a*C,-b*C;
       -a*B,z-b*B,-a*D,-b*D;
       -c*A,-d*A,z-c*C,-d*C;
       -c*B,-d*B,-c*D,z-d*D]
  have hM : Matrix.scalar (Fin 4) z - algebraicPT a b c d A B C D = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M,algebraicPT,Matrix.scalar_apply,Matrix.diagonal_apply]
  rw [hM,shifted_PT_det]
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

theorem transposed_algebraicPT (v : Spin) :
    transposed v=algebraicPT (v (0,0)) (v (0,1)) (v (1,0)) (v (1,1))
      (conj (v (0,0))) (conj (v (0,1))) (conj (v (1,0))) (conj (v (1,1))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem complex_spin_det_square (v : Spin) :
    (v (0,0)*v (1,1)-v (0,1)*v (1,0))*
      (conj (v (0,0))*conj (v (1,1))-conj (v (0,1))*conj (v (1,0)))=
      ((‖spinDet v‖^2:ℝ):ℂ) := by
  simpa only [spinDet,map_sub,map_mul] using mul_conj_norm_sq (spinDet v)

/-- Full unnormalized native characteristic polynomial. -/
theorem transposed_charpoly_unnormalized (v : Spin) :
    (transposed v).charpoly=
      (Polynomial.X^2-Polynomial.C ((‖v‖^2:ℝ):ℂ)*Polynomial.X+
        Polynomial.C ((‖spinDet v‖^2:ℝ):ℂ))*
      (Polynomial.X^2-Polynomial.C ((‖spinDet v‖^2:ℝ):ℂ)) := by
  rw [transposed_algebraicPT,algebraicPT_charpoly,complex_spin_mass,complex_spin_det_square]

theorem transposed_charpoly_quadratics (v : Spin) (hv : ‖v‖=1) :
    (transposed v).charpoly=
      (Polynomial.X^2-Polynomial.X+Polynomial.C ((‖spinDet v‖^2:ℝ):ℂ))*
      (Polynomial.X^2-Polynomial.C ((‖spinDet v‖^2:ℝ):ℂ)) := by
  simpa only [hv,one_pow,Complex.ofReal_one,Polynomial.C_1,one_mul]
    using transposed_charpoly_unnormalized v

/-- Accepted source's AM-GM determinant bound, directly on the native vector. -/
theorem spin_det_half_bound (v : Spin) (hv : ‖v‖=1) : 2*‖spinDet v‖≤1 := by
  have h := determinant_norm_budget (fun b =>v b)
  have hm : coefficientNorm (fun b =>v b)=1 := by
    change (∑ b,‖v b‖^2)=1
    rw [← EuclideanSpace.norm_sq_eq,hv]
    norm_num
  simpa only [coefficientDet,spinDet,hm] using h

theorem discriminant_nonnegative {d : ℝ} (hd : 0≤d) (hb : 2*d≤1) : 0≤1-4*d^2 := by
  have h := mul_nonneg (show 0≤1-2*d by linarith) (show 0≤1+2*d by linarith)
  nlinarith

def spectrumList (d : ℝ) : Fin 4 → ℝ :=
  ![(1+Real.sqrt (1-4*d^2))/2,(1-Real.sqrt (1-4*d^2))/2,d,-d]

/-- Four real roots with multiplicity. The sqrt is only introduced after
the norm-one determinant budget proves its discriminant nonnegative. -/
theorem quadratic_factorization {d : ℝ} (hd : 0≤d) (hb : 2*d≤1) :
    (Polynomial.X^2-Polynomial.X+Polynomial.C ((d^2:ℝ):ℂ))*
      (Polynomial.X^2-Polynomial.C ((d^2:ℝ):ℂ))=
      ∏ i : Fin 4,(Polynomial.X-Polynomial.C (spectrumList d i:ℂ)) := by
  have hs : (Real.sqrt (1-4*d^2):ℂ)^2=1-4*(d:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (discriminant_nonnegative hd hb)
  apply Polynomial.funext
  intro z
  norm_num [spectrumList,Fin.prod_univ_succ]
  push_cast
  linear_combination ((z:ℂ)^2-(d:ℂ)^2)/4 * hs

theorem transposed_charpoly (v : Spin) (hv : ‖v‖=1) :
    (transposed v).charpoly=
      ∏ i : Fin 4,(Polynomial.X-Polynomial.C (spectrumList ‖spinDet v‖ i:ℂ)) := by
  rw [transposed_charpoly_quadratics v hv]
  exact quadratic_factorization (norm_nonneg _) (spin_det_half_bound v hv)

/-- Complete intrinsic spectral sum, rather than one exhibited negative root. -/
theorem transposed_spectral_sum (v : Spin) (hv : ‖v‖=1) (f : ℝ → ℝ) :
    (∑ i,f ((transposed_hermitian v).eigenvalues i))=
      ∑ i : Fin 4,f (spectrumList ‖spinDet v‖ i) :=
  sum_eigenvalues_of_charpoly _ (transposed_hermitian v) _ (transposed_charpoly v hv) f

theorem spectrum_negative_sum {d : ℝ} (hd : 0≤d) (hb : 2*d≤1) :
    (∑ i : Fin 4,max 0 (-spectrumList d i))=d := by
  have hs0 : 0≤Real.sqrt (1-4*d^2) := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (discriminant_nonnegative hd hb)
  have hs1 : Real.sqrt (1-4*d^2)≤1 := by nlinarith [sq_nonneg d]
  have hp : -((1+Real.sqrt (1-4*d^2))/2)≤0 := by linarith
  have hm : -((1-Real.sqrt (1-4*d^2))/2)≤0 := by linarith
  have hp0 : max 0 (-((1+Real.sqrt (1-4*d^2))/2))=0 := max_eq_left hp
  have hm0 : max 0 (-((1-Real.sqrt (1-4*d^2))/2))=0 := max_eq_left hm
  simp [spectrumList,Fin.sum_univ_succ,hp0,hm0,max_eq_left (neg_nonpos.mpr hd),
    max_eq_right hd]

/-- EXACT native identification for EVERY normalized complex two-spin vector.
D=0, sqrt-discriminant=0, eigenvalue coincidences and all phases are included.
`negativity` here is the accepted Tr(CFC.abs A) definition. -/
theorem pure_negativity (v : Spin) (hv : ‖v‖=1) :
    negativity (TwoQubit.partialTranspose (pureMatrix v))=‖spinDet v‖ := by
  change negativity (transposed v)=_
  rw [negativity_of_charpoly _ (transposed_hermitian v) (transposed_trace v hv)
    (spectrumList ‖spinDet v‖) (transposed_charpoly v hv)]
  exact spectrum_negative_sum (norm_nonneg _) (spin_det_half_bound v hv)

open scoped MatrixOrder in
/-- The same intrinsic CFC law in ordinary Schatten-one normalization. -/
theorem pure_traceNorm (v : Spin) (hv : ‖v‖=1) :
    traceNorm (TwoQubit.partialTranspose (pureMatrix v))=1+2*‖spinDet v‖ := by
  have h := pure_negativity v hv
  change ((Matrix.trace (CFC.abs (TwoQubit.partialTranspose (pureMatrix v)))).re-1)/2=
    ‖spinDet v‖ at h
  change (Matrix.trace (CFC.abs (TwoQubit.partialTranspose (pureMatrix v)))).re=
    1+2*‖spinDet v‖
  linarith

theorem pureState_negativity (v : Spin) (hv : ‖v‖=1) :
    negativity (TwoQubit.partialTranspose (pureState v hv).matrix)=‖spinDet v‖ :=
  pure_negativity v hv

/-- Actual conditional density under the independently established success event. -/
def conditionalState (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) : Density (Fin 4) :=
  pureState (conditionalSpin U out input N) (conditional_spin_normalized U out input N hp)

/-- Actual intrinsic negativity of the native successful spin projection.
This definition has no determinant readout on its right side. -/
def conditionalNegativity (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : ℝ :=
  negativity (TwoQubit.partialTranspose (pureMatrix (conditionalSpin U out input N)))

theorem conditionalState_native_negativity (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) :
    negativity (TwoQubit.partialTranspose (conditionalState U out input N hp).matrix)=
      conditionalNegativity U out input N := rfl

/-- The accepted source normalization supplies the ONLY pure-law hypothesis. -/
theorem actual_conditional_negativity (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) :
    conditionalNegativity U out input N=conditionalDeterminantReadout U out input N :=
  pure_negativity _ (conditional_spin_normalized U out input N hp)

/-- Direct return to the original source amplitudes and ordinary source mass. -/
theorem actual_conditional_negativity_amplitudes (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) :
    conditionalNegativity U out input N=
      ‖coefficientDet (branchCoefficient U out input N)‖/
        coefficientNorm (branchCoefficient U out input N) := by
  rw [actual_conditional_negativity U out input N hp]
  exact actual_conditional_readout U out input N hp

/-- Accepted all-complex-product distance bound consumed with native Neg. -/
theorem actual_negativity_le_product_distance (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) (w : Spin) (hw : ‖w‖=1)
    (hproduct : ActualFreeBaselineObstruction.ProductDistance.IsProduct w) :
    conditionalNegativity U out input N≤dist (conditionalSpin U out input N) w := by
  rw [actual_conditional_negativity U out input N hp]
  exact ActualFreeBaselineObstruction.ProductDistance.actual_conditional_product_distance
    U out input N hp w hw hproduct

/-- Boundary control: ZERO determinant is permitted throughout the spectral law. -/
theorem product_negativity_zero (v : Spin) (hv : ‖v‖=1)
    (hproduct : ActualFreeBaselineObstruction.ProductDistance.IsProduct v) :
    negativity (TwoQubit.partialTranspose (pureMatrix v))=0 := by
  rw [pure_negativity v hv,
    ActualFreeBaselineObstruction.ProductDistance.is_product_det_zero hproduct,norm_zero]

theorem actual_vacuum_negativity_zero (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) : conditionalNegativity U out input 0=0 := by
  obtain ⟨hp,hr⟩ := vacuum_readout U out input
  rw [actual_conditional_negativity U out input 0 (by rw [hp]; norm_num),hr]

/-- Non-real, maximally entangled input with three coincident positive roots. -/
def phaseBell : Spin := WithLp.toLp 2 (fun ij =>if ij.1=ij.2 then (1+I)/2 else 0)

theorem phaseBell_normalized : ‖phaseBell‖=1 := by
  have hs : ‖phaseBell‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [phaseBell,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.sq_norm,Complex.normSq_apply]
  nlinarith [norm_nonneg phaseBell]

theorem phaseBell_det : spinDet phaseBell=I/2 := by
  apply Complex.ext <;> norm_num [spinDet,phaseBell]

theorem phaseBell_det_norm : ‖spinDet phaseBell‖=1/2 := by
  rw [phaseBell_det,norm_div,norm_I]
  norm_num

theorem phaseBell_negativity : negativity (TwoQubit.partialTranspose (pureMatrix phaseBell))=1/2 := by
  rw [pure_negativity phaseBell phaseBell_normalized,phaseBell_det_norm]

/-- Repeated eigenvalues are represented with multiplicity, at an inhabited
complex phase-rich boundary input. -/
theorem phaseBell_charpoly :
    (transposed phaseBell).charpoly=
      (Polynomial.X-Polynomial.C (1/2:ℂ))^3*(Polynomial.X+Polynomial.C (1/2:ℂ)) := by
  rw [transposed_charpoly phaseBell phaseBell_normalized,phaseBell_det_norm]
  norm_num [spectrumList,Fin.prod_univ_succ]
  ring

/-- ORIGINAL P6227 all-N/all-mass return, retaining every original geometry,
time/radius/unit and quantifier clause. Native Neg equals the SAME common
positive epsilon chosen BEFORE EVERY mass. No source theorem is re-proved. -/
theorem actual_positive_timelike_negativity_all_mass (N : ℕ) (hN : 1≤N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1)≤K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6),0 < ‖actualDet (K^4) (K^6) (K^5) N theta‖ ∧
      (∀ t ∈ Icc (3*K^6) (4*K^6),
        ‖actualDet (K^4) (K^6) (K^5) N t‖≤‖actualDet (K^4) (K^6) (K^5) N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
        conditionalNegativity (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        conditionalDeterminantReadout (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=p ∧
        ‖conditionalSpin (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
        (∀ branch,Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
        (∀ i j : Fin 4,i≠j → 2*(K^4/m)<
          dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
            (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
        (∀ i j : Fin 4,∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y < theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 := by
  obtain ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,hall⟩ :=
    ActualFreeReadoutWitness.actual_positive_timelike_readout_all_mass N hN hK
  refine ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,?_⟩
  intro m hm
  obtain ⟨hr,hprob,hnorm,horth,hsep,htime,hradius,hratio⟩ := hall m hm
  have hsuccess : 0 < successProbability (freeUnitary m (theta/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N := by rw [hprob]; exact hp
  refine ⟨?_,hr,hprob,hnorm,horth,hsep,htime,hradius,hratio⟩
  rw [actual_conditional_negativity _ _ _ _ hsuccess,hr]

end SixBirdsQGGR.Literature.ActualSourceOperationReturn.PureNegativity
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped BigOperators InnerProductSpace ComplexOrder Matrix Kronecker
namespace SixBirdsQGGR.Literature.ActualSourceOperationReturn
open ActualFreeOccupationReturn ActualFreePhysicalScaling FiniteTimeScalarAdapter
open SixBirdsQGGR.Mediation

def pairPure (v : Spin) : CMatrix Branch Branch :=
  Matrix.vecMulVec v.ofLp (star v.ofLp)

def flattenPair (R : CMatrix Branch Branch) : CMatrix (Fin 4) (Fin 4) :=
  R.submatrix (fun i => (TwoQubit.first i,TwoQubit.second i))
    (fun i => (TwoQubit.first i,TwoQubit.second i))

/-- The native pair and native Fin4 matrices represent the SAME state. -/
theorem flatten_pair_pure (v : Spin) : flattenPair (pairPure v) = PureNegativity.pureMatrix v := rfl

theorem pair_pure_positive (v : Spin) : (pairPure v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v.ofLp

theorem pair_pure_trace (v : Spin) : Matrix.trace (pairPure v) = ((‖v‖^2:ℝ):ℂ) := by
  change (∑ b : Branch,v b * star (v b)) = _
  simpa [Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.star_def,add_assoc]
    using PureNegativity.complex_spin_mass v

def pairState (v : Spin) (hv : ‖v‖=1) : Density Branch where
  matrix := pairPure v
  positive := pair_pure_positive v
  trace_one := by rw [pair_pure_trace,hv]; norm_num

/-- Both existing partial-transpose conventions match on every full matrix. -/
theorem flatten_partial_transpose (R : CMatrix Branch Branch) :
    flattenPair (Classification.partialTranspose R) = TwoQubit.partialTranspose (flattenPair R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem positive_matrix_negativity_zero (A : CMatrix (Fin 4) (Fin 4))
    (hA : A.PosSemidef) (ht : Matrix.trace A=1) : negativity A=0 := by
  rw [negativity_eq_sum_negative A hA.isHermitian ht]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hA.eigenvalues_nonneg i))

theorem pure_positive_det_not_ppt (v : Spin) (hv : ‖v‖=1)
    (hd : 0 < ‖spinDet v‖) :
    ¬ (TwoQubit.partialTranspose (PureNegativity.pureMatrix v)).PosSemidef := by
  intro hpt
  have hz := positive_matrix_negativity_zero _ hpt (PureNegativity.transposed_trace v hv)
  rw [PureNegativity.pure_negativity v hv] at hz
  linarith

/-- Intrinsic native Neg, full complex matrices and the accepted MIXED
separability class are joined, including every finite product ensemble. -/
theorem pure_positive_det_not_separable (v : Spin) (hv : ‖v‖=1)
    (hd : 0 < ‖spinDet v‖) : ¬ Classification.SeparableMatrix (pairPure v) := by
  intro hsep
  have hpt := Classification.separable_partialTranspose_positive _ hsep
  have hflat : (flattenPair (Classification.partialTranspose (pairPure v))).PosSemidef :=
    hpt.submatrix (fun i => (TwoQubit.first i,TwoQubit.second i))
  rw [flatten_partial_transpose,flatten_pair_pure] at hflat
  exact pure_positive_det_not_ppt v hv hd hflat

/-- Exact source/model distinction on full output states: no normalized
finite correlated-label random local-unitary channel can reproduce the
actual successful source spin from a separable input. The actual source
operation and the Eq3 channel have different mediation premises. -/
theorem actual_conditional_not_eq3 {C : Type*} [Fintype C]
    (U : SourceModeFockIsometry.OneParticle ≃ₗᵢ[ℂ] SourceModeFockIsometry.OneParticle)
    (out input : Branch → Fin 2 → SourceModeFockIsometry.OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N)
    (hr : 0 < conditionalDeterminantReadout U out input N)
    (p : C → ℝ) (UA UB : C → CMatrix (Fin 2) (Fin 2))
    (hp0 : ∀ c,0 ≤ p c) (hpsum : ∑ c,p c=1)
    (hUA : ∀ c, IsEncoding (UA c)) (hUB : ∀ c, IsEncoding (UB c))
    (ρ : Density Branch) (hρ : Classification.SeparableMatrix ρ.matrix) :
    (pairState (conditionalSpin U out input N)
      (conditional_spin_normalized U out input N hp)).matrix ≠
        SienickiChannelReturn.eq3 p UA UB ρ.matrix := by
  intro h
  apply pure_positive_det_not_separable (conditionalSpin U out input N)
    (conditional_spin_normalized U out input N hp) hr
  change Classification.SeparableMatrix
    (pairState (conditionalSpin U out input N)
      (conditional_spin_normalized U out input N hp)).matrix
  rw [h]
  exact SienickiChannelReturn.eq3_separable p UA UB hp0 hpsum hUA hUB ρ hρ

/-- Constructed original all-N/K/every-m model distinction. No branch output
is supplied as an input: the actual source witness and native Neg are earned.
No stronger K or success family is imposed. -/
theorem actual_original_source_not_eq3_all_mass (N : ℕ) (hN : 1 ≤ N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1) ≤ K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6), ∃ epsilon > 0, ∃ p > 0,
      ∀ m : ℝ, 0 < m →
        PureNegativity.conditionalNegativity (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N = epsilon ∧
        successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N = p ∧
        (∀ (C : Type) [Fintype C] (q : C → ℝ)
          (UA UB : C → CMatrix (Fin 2) (Fin 2))
          (hq : ∀ c, 0 ≤ q c) (hqsum : ∑ c,q c=1)
          (hUA : ∀ c, IsEncoding (UA c)) (hUB : ∀ c, IsEncoding (UB c))
          (ρ : Density Branch), Classification.SeparableMatrix ρ.matrix →
          pairPure (conditionalSpin (freeUnitary m (theta/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N) ≠
              SienickiChannelReturn.eq3 q UA UB ρ.matrix) := by
  obtain ⟨theta,htheta,hdet,hmax,epsilon,hepsilon,p,hp,hall⟩ :=
    PureNegativity.actual_positive_timelike_negativity_all_mass N hN hK
  refine ⟨theta,htheta,epsilon,hepsilon,p,hp,?_⟩
  intro m hm
  obtain ⟨hneg,hr,hs,hnorm,horth,hsep,htime,hradius,hratio⟩ := hall m hm
  have hsuccess : 0 < successProbability (freeUnitary m (theta/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N := by rw [hs]; exact hp
  have hread : 0 < conditionalDeterminantReadout (freeUnitary m (theta/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N := by rw [hr]; exact hepsilon
  refine ⟨hneg,hs,?_⟩
  intro C inst q UA UB hq hqsum hUA hUB ρ hρ
  exact actual_conditional_not_eq3 _ _ _ N hsuccess hread q UA UB hq hqsum hUA hUB ρ hρ

end SixBirdsQGGR.Literature.ActualSourceOperationReturn
end
