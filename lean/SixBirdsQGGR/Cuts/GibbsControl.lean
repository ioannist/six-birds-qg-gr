import SixBirdsQGGR.Cuts.PathControl
import SixBirdsQGGR.Tensors.Q5FilterControl
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Foundation.States

/-! Original P13 two-region Gibbs witness. The independently frozen moving
capacity law and the separate constant-capacity control remain distinct. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology
namespace SixBirdsQGGR.CutControl

def gibbsProbability (r t : ℝ) : Fin 2 → ℝ := ![3/4+r*t,1/4-r*t]
def gibbsMatrix (r t : ℝ) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.diagonal (fun i => (gibbsProbability r t i:ℂ))
def gibbsEntropy (r t : ℝ) : ℝ := vonNeumannEntropy (gibbsMatrix r t)
def regionRate : Fin 2 → ℝ := ![1,2]

theorem gibbsMatrix_original_affine (r t : ℝ) :
    gibbsMatrix r t=Q5.Control.referenceState.matrix+
      t • (r • (Matrix.diagonal ![1,-1] : CMatrix (Fin 2) (Fin 2))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gibbsMatrix,gibbsProbability,Q5.Control.referenceState,Density.diagonal,
      Q5.Control.referenceProbability,Complex.real_smul] <;> push_cast <;> ring

theorem gibbsProbability_sum (r t : ℝ) : ∑ i,gibbsProbability r t i=1 := by
  norm_num [gibbsProbability,Fin.sum_univ_succ]

theorem gibbsProbability_positive (a : Fin 2) (t : ℝ) (ht : |t|≤1/64) (i : Fin 2) :
    0<gibbsProbability (regionRate a) t i := by
  have hb := abs_le.mp ht
  fin_cases a <;> fin_cases i <;> norm_num [gibbsProbability,regionRate] <;> linarith [hb.1,hb.2]

def gibbsState (a : Fin 2) (t : ℝ) (ht : |t|≤1/64) : Density (Fin 2) :=
  Density.diagonal (gibbsProbability (regionRate a) t)
    (fun i => (gibbsProbability_positive a t ht i).le) (gibbsProbability_sum _ t)

def gibbsGlobal (t : ℝ) (ht : |t|≤1/64) : Density (Fin 2 × Fin 2) :=
  (gibbsState 0 t ht).tensor (gibbsState 1 t ht)

theorem gibbs_actual_left_marginal (t : ℝ) (ht : |t|≤1/64) :
    partialTraceRight (gibbsGlobal t ht).matrix=gibbsMatrix 1 t := by
  ext i j
  change (∑ b,(gibbsState 0 t ht).matrix i j*(gibbsState 1 t ht).matrix b b)=_
  rw [← Finset.mul_sum]
  change (gibbsState 0 t ht).matrix i j*Matrix.trace (gibbsState 1 t ht).matrix=_
  rw [(gibbsState 1 t ht).trace_one,mul_one]
  rfl

theorem gibbs_actual_right_marginal (t : ℝ) (ht : |t|≤1/64) :
    (fun i j => ∑ a,(gibbsGlobal t ht).matrix (a,i) (a,j))=gibbsMatrix 2 t := by
  ext i j
  change (∑ a,(gibbsState 0 t ht).matrix a a*(gibbsState 1 t ht).matrix i j)=_
  rw [← Finset.sum_mul]
  change Matrix.trace (gibbsState 0 t ht).matrix*(gibbsState 1 t ht).matrix i j=_
  rw [(gibbsState 0 t ht).trace_one,one_mul]
  rfl

theorem gibbsEntropy_hasDerivAt_zero (r : ℝ) : HasDerivAt (gibbsEntropy r) (-r*Real.log 3) 0 := by
  have hd : ∀ i : Fin 2,HasDerivAt (fun t => gibbsProbability r t i) (![r,-r] i) 0 := by
    intro i
    fin_cases i
    · change HasDerivAt (fun t : ℝ => 3/4+r*t) r 0
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul r).const_add (3/4)
    · change HasDerivAt (fun t : ℝ => 1/4-r*t) (-r) 0
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul r).const_sub (1/4)
  have h := diagonal_entropy_hasDerivAt (gibbsProbability r) ![r,-r] 0 hd
    (by intro i; fin_cases i <;> norm_num [gibbsProbability])
    (Filter.Eventually.of_forall (gibbsProbability_sum r))
  have hl : Real.log (3/4:ℝ)-Real.log (1/4:ℝ)=Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have he : (-∑ i,![r,-r] i*Real.log (gibbsProbability r 0 i))= -r*Real.log 3 := by
    simp only [gibbsProbability,mul_zero,add_zero,sub_zero,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    rw [← hl]
    ring
  rw [he] at h
  exact h

def movingCapacity (t : ℝ) : Fin 2 → ℝ := ![1-t*Real.log 3,2]
def movingCutValue (t : ℝ) : ℝ := pathMinimum (movingCapacity t)
def fixedCapacity : Fin 2 → ℝ := ![1,2]
def fixedCutValue (_t : ℝ) : ℝ := pathMinimum fixedCapacity

theorem movingCapacity_chamber (t : ℝ) (ht : |t|≤1/64) :
    0 < movingCapacity t 0 ∧ movingCapacity t 0 < movingCapacity t 1 := by
  have hl0 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : Real.log 3<2 := by
    convert Real.log_lt_sub_one_of_pos (x := (3:ℝ)) (by norm_num) (by norm_num) using 1 <;> norm_num
  have hb := abs_le.mp ht
  norm_num [movingCapacity]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) hl0.le,
    mul_nonneg (sub_nonneg.mpr hb.1) hl0.le]

theorem movingCutValue_eq (t : ℝ) (ht : |t|≤1/64) : movingCutValue t=1-t*Real.log 3 := by
  rw [movingCutValue,pathMinimum_eq,min_eq_left (movingCapacity_chamber t ht).2.le]
  rfl

theorem movingCutValue_hasDerivAt_zero : HasDerivAt movingCutValue (-Real.log 3) 0 := by
  have h : HasDerivAt (fun t : ℝ => 1-t*Real.log 3) (-Real.log 3) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (Real.log 3)).const_sub 1
  apply h.congr_of_eventuallyEq
  have hb : ∀ᶠ t : ℝ in 𝓝 0,t∈Set.Ioo (-(1/64:ℝ)) (1/64) :=
    isOpen_Ioo.mem_nhds (by constructor <;> norm_num)
  filter_upwards [hb] with t ht using movingCutValue_eq t (abs_lt.mpr ht).le

theorem moving_complement_cut_hasDerivAt_zero :
    HasDerivAt (fun t => CutGraph.minCut path terminals rightRegion (movingCapacity t)) (-Real.log 3) 0 := by
  simpa only [path_complementary_region_minimum] using movingCutValue_hasDerivAt_zero

theorem fixedCutValue_hasDerivAt_zero : HasDerivAt fixedCutValue 0 0 := hasDerivAt_const _ _

theorem gibbs_fixed_cut_mismatch : deriv (gibbsEntropy 1) 0-deriv fixedCutValue 0= -Real.log 3 := by
  rw [(gibbsEntropy_hasDerivAt_zero 1).deriv,fixedCutValue_hasDerivAt_zero.deriv]
  ring

theorem gibbs_moving_first_matches : deriv (gibbsEntropy 1) 0=deriv movingCutValue 0 := by
  rw [(gibbsEntropy_hasDerivAt_zero 1).deriv,movingCutValue_hasDerivAt_zero.deriv]
  ring

theorem gibbs_moving_second_fails : deriv (gibbsEntropy 2) 0≠deriv movingCutValue 0 := by
  rw [(gibbsEntropy_hasDerivAt_zero 2).deriv,movingCutValue_hasDerivAt_zero.deriv]
  have hl : 0<Real.log 3 := Real.log_pos (by norm_num)
  intro h
  linarith

theorem gibbs_second_actual_region_fails :
    deriv (gibbsEntropy 2) 0≠
      deriv (fun t => CutGraph.minCut path terminals rightRegion (movingCapacity t)) 0 := by
  simpa only [path_complementary_region_minimum] using gibbs_moving_second_fails

end SixBirdsQGGR.CutControl
