import SixBirdsQGGR.Continuum.GrowingControlAnalytic
import SixBirdsQGGR.Stage2.NativeD3Bridge

/-! Unexecuted SOURCE. A bounded lift from the original source lp1 into the
actual Wire-times-spectator lp1, retaining every complex off-diagonal block.
The stage weights remain 2^-n. The four fixed cross-encodings prove norm
analyticity of the full p,q physical curve; no arbitrary moving B(p,q),
operational-test norm identification or original C1 completion is asserted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise Kronecker Topology ContDiff
namespace SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic
open ActualCorrelatedStages
open Filter Set

abbrev SourceStrong := ActualCorrelatedStages.StrongMatrices
abbrev PhysicalStage (n : ℕ) := Process.Wire × Spectator n
abbrev PhysicalStrong := lp (fun n => CMatrix (PhysicalStage n) (PhysicalStage n)) (1 : ENNReal)
abbrev PhysicalOperators := SourceStrong →L[ℝ] PhysicalStrong
abbrev Parameter := ℝ × ℝ

/-- Different left and right encodings, on EVERY ancillary off-diagonal block. -/
def crossMatrix (V W : CMatrix Process.Wire Process.Qubit) (n : ℕ)
    (A : CMatrix (Source n) (Source n)) : CMatrix (PhysicalStage n) (PhysicalStage n) :=
  (V ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))) * A *
    (W ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n)))ᴴ

theorem crossMatrix_block (V W : CMatrix Process.Wire Process.Qubit) (n : ℕ)
    (A : CMatrix (Source n) (Source n)) (i j : Process.Wire) (r s : Spectator n) :
    crossMatrix V W n A (i,r) (j,s) =
      (V * Matrix.of (fun a b => A (a,r) (b,s)) * Wᴴ) i j := by
  dsimp only [crossMatrix]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
    Matrix.of_apply,Matrix.one_apply,Fintype.sum_prod_type,apply_ite,star_mul,star_one,star_zero,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- Only the ORIGINAL two-dimensional control is summed; no spectator dimension. -/
def crossBound (V W : CMatrix Process.Wire Process.Qubit) : ℝ := 4 * ‖V‖ * ‖W‖

theorem crossBound_nonneg (V W : CMatrix Process.Wire Process.Qubit) :
    0 ≤ crossBound V W := by
  dsimp only [crossBound]
  positivity

theorem crossMatrix_norm_le (V W : CMatrix Process.Wire Process.Qubit) (n : ℕ)
    (A : CMatrix (Source n) (Source n)) :
    ‖crossMatrix V W n A‖ ≤ crossBound V W * ‖A‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (crossBound_nonneg V W) (norm_nonneg A))).mpr
  rintro ⟨i,r⟩ ⟨j,s⟩
  rw [crossMatrix_block]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  calc
    ‖∑ c : Process.Qubit, ∑ d : Process.Qubit,
        (V i d * A (d,r) (c,s)) * star (W j c)‖
      ≤ ∑ c : Process.Qubit, ‖∑ d : Process.Qubit,
        (V i d * A (d,r) (c,s)) * star (W j c)‖ := norm_sum_le _ _
    _ ≤ ∑ c : Process.Qubit, ∑ d : Process.Qubit, ‖V‖ * ‖A‖ * ‖W‖ := by
      apply Finset.sum_le_sum
      intro c _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d _
      simp only [norm_mul,norm_star]
      gcongr
      · exact Matrix.norm_entry_le_entrywise_sup_norm V
      · exact Matrix.norm_entry_le_entrywise_sup_norm A
      · exact Matrix.norm_entry_le_entrywise_sup_norm W
    _ = crossBound V W * ‖A‖ := by
      simp only [Fin.sum_univ_two,crossBound]
      ring

theorem crossMatrix_add (V W : CMatrix Process.Wire Process.Qubit) (n : ℕ)
    (A B : CMatrix (Source n) (Source n)) :
    crossMatrix V W n (A+B) = crossMatrix V W n A + crossMatrix V W n B := by
  dsimp only [crossMatrix]
  rw [Matrix.mul_add,Matrix.add_mul]

theorem crossMatrix_smul (V W : CMatrix Process.Wire Process.Qubit) (n : ℕ)
    (a : ℝ) (A : CMatrix (Source n) (Source n)) :
    crossMatrix V W n (a • A) = a • crossMatrix V W n A := by
  dsimp only [crossMatrix]
  rw [Matrix.mul_smul,Matrix.smul_mul]

def crossed (V W : CMatrix Process.Wire Process.Qubit) (A : SourceStrong) : PhysicalStrong :=
  ⟨fun n => crossMatrix V W n (A n), by
    apply memℓp_gen
    have hs : Summable (fun n : ℕ => ‖A n‖) := by
      simpa only [ENNReal.toReal_one,Real.rpow_one] using
        (lp.memℓp A).summable (by norm_num : 0 < (1 : ENNReal).toReal)
    have ht : Summable (fun n : ℕ => ‖crossMatrix V W n (A n)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _)
        (fun n => crossMatrix_norm_le V W n (A n)) (hs.mul_left (crossBound V W))
    simpa only [ENNReal.toReal_one,Real.rpow_one] using ht⟩

theorem crossed_norm_le (V W : CMatrix Process.Wire Process.Qubit) (A : SourceStrong) :
    ‖crossed V W A‖ ≤ crossBound V W * ‖A‖ := by
  apply lp.norm_le_of_forall_sum_le
    (by norm_num : 0 < (1 : ENNReal).toReal)
    (mul_nonneg (crossBound_nonneg V W) (norm_nonneg A))
  intro t
  have hs : (∑ n ∈ t, ‖crossed V W A n‖) ≤
      crossBound V W * ∑ n ∈ t, ‖A n‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _ => crossMatrix_norm_le V W n (A n))
  have hb : (∑ n ∈ t, ‖A n‖) ≤ ‖A‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using
      lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (1 : ENNReal).toReal) A t
  simpa only [ENNReal.toReal_one,Real.rpow_one] using
    hs.trans (mul_le_mul_of_nonneg_left hb (crossBound_nonneg V W))

def crossLinear (V W : CMatrix Process.Wire Process.Qubit) :
    SourceStrong →ₗ[ℝ] PhysicalStrong where
  toFun := crossed V W
  map_add' A B := by
    apply lp.ext
    funext n
    exact crossMatrix_add V W n (A n) (B n)
  map_smul' a A := by
    apply lp.ext
    funext n
    exact crossMatrix_smul V W n a (A n)

def cross (V W : CMatrix Process.Wire Process.Qubit) : PhysicalOperators :=
  (crossLinear V W).mkContinuous (crossBound V W) (crossed_norm_le V W)

theorem cross_apply (V W : CMatrix Process.Wire Process.Qubit)
    (A : SourceStrong) (n : ℕ) :
    cross V W A n = crossMatrix V W n (A n) := rfl

theorem cross_norm_le (V W : CMatrix Process.Wire Process.Qubit) :
    ‖cross V W‖ ≤ crossBound V W :=
  (crossLinear V W).mkContinuous_norm_le (crossBound_nonneg V W) (crossed_norm_le V W)

/-- The two original target-basis encodings, not new physical gates. -/
def basisEncoding (a : Process.Qubit) : CMatrix Process.Wire Process.Qubit :=
  Process.encoding (Pi.single a 1)

theorem encoding_decomposition (psi : Process.Qubit → ℂ) :
    Process.encoding psi = ∑ a : Process.Qubit, psi a • basisEncoding a := by
  classical
  ext i c
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  change (1/2 : ℂ) * Process.gamma psi i c =
    ∑ a : Process.Qubit, psi a * ((1/2 : ℂ) * Process.gamma (Pi.single a 1) i c)
  dsimp only [Process.gamma]
  split_ifs <;>
    simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Finset.sum_const_zero] <;> ring

/-- The actual full physical matrix is a finite sum of fixed cross-encodings. -/
theorem encoded_expansion (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) :
    encoded n psi A =
      ∑ a : Process.Qubit, ∑ b : Process.Qubit,
        (psi a * star (psi b)) • crossMatrix (basisEncoding a) (basisEncoding b) n A := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change crossMatrix (Process.encoding psi) (Process.encoding psi) n A (i,r) (j,s) = _
  rw [crossMatrix_block]
  simp only [Matrix.sum_apply,Matrix.smul_apply,crossMatrix_block]
  simp only [encoding_decomposition psi,Matrix.sum_mul,Matrix.mul_sum,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Finset.smul_sum,Matrix.sum_apply,Matrix.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm (star (psi b)) (psi a)]

def encodingOperator (psi : Process.Qubit → ℂ) : PhysicalOperators :=
  ∑ a : Process.Qubit, ∑ b : Process.Qubit,
    (psi a * star (psi b)) • cross (basisEncoding a) (basisEncoding b)

theorem encodingOperator_coordinate (psi : Process.Qubit → ℂ)
    (A : SourceStrong) (n : ℕ) :
    encodingOperator psi A n = encoded n psi (A n) := by
  rw [encoded_expansion]
  ext i j
  dsimp only [encodingOperator]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,cross_apply,
    Matrix.sum_apply,Matrix.smul_apply]

def targetAmplitude (p : ℝ) (a : Process.Qubit) : ℝ :=
  if a = 0 then Real.sqrt p else Real.sqrt (1-p)

def rawTarget (p : ℝ) : Process.Qubit → ℂ := fun a => (targetAmplitude p a : ℂ)

/-- Exact canonical NativeD3 orientation: p is target, q is control. -/
theorem nativeTarget_eq_raw (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    Stage2.NativeD3Bridge.target p = rawTarget p := by
  funext a
  change (Real.sqrt (D3CountingMatter.weight p a) : ℂ) = _
  dsimp only [D3CountingMatter.weight]
  rw [D3CountingMatter.safe_eq hp]
  fin_cases a <;> rfl

def targetOperator (p : ℝ) : PhysicalOperators :=
  ∑ a : Process.Qubit, ∑ b : Process.Qubit,
    (targetAmplitude p a * targetAmplitude p b) • cross (basisEncoding a) (basisEncoding b)

theorem targetOperator_coordinate (p : ℝ) (A : SourceStrong) (n : ℕ) :
    targetOperator p A n = encoded n (rawTarget p) (A n) := by
  rw [encoded_expansion]
  ext i j
  dsimp only [targetOperator]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,cross_apply,
    Matrix.sum_apply,Matrix.smul_apply,rawTarget,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,Complex.real_smul,smul_eq_mul]

theorem targetOperator_native_coordinate (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (A : SourceStrong) (n : ℕ) :
    targetOperator p A n = encoded n (Stage2.NativeD3Bridge.target p) (A n) := by
  rw [nativeTarget_eq_raw p hp,targetOperator_coordinate]

theorem targetAmplitude_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) (a : Process.Qubit) :
    AnalyticAt ℝ (fun t : ℝ => targetAmplitude t a) p := by
  by_cases ha : a = 0
  · have h : ContDiffAt ℝ ω (fun t : ℝ => Real.sqrt t) p :=
      contDiffAt_id.sqrt hp.1.ne'
    simpa only [targetAmplitude,if_pos ha] using h.analyticAt
  · have h : ContDiffAt ℝ ω (fun t : ℝ => Real.sqrt (1-t)) p :=
      (contDiffAt_const.sub contDiffAt_id).sqrt (sub_pos.mpr hp.2).ne'
    simpa only [targetAmplitude,if_neg ha] using h.analyticAt

theorem targetOperator_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) :
    AnalyticAt ℝ targetOperator p := by
  change AnalyticAt ℝ (fun t : ℝ =>
    ∑ a : Process.Qubit, ∑ b : Process.Qubit,
      (targetAmplitude t a * targetAmplitude t b) •
        cross (basisEncoding a) (basisEncoding b)) p
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact ((targetAmplitude_analyticAt hp a).mul
    (targetAmplitude_analyticAt hp b)).smul analyticAt_const

def nativeOperator (p : ℝ) : PhysicalOperators :=
  encodingOperator (Stage2.NativeD3Bridge.target p)

theorem nativeOperator_coordinate (p : ℝ) (A : SourceStrong) (n : ℕ) :
    nativeOperator p A n = encoded n (Stage2.NativeD3Bridge.target p) (A n) :=
  encodingOperator_coordinate (Stage2.NativeD3Bridge.target p) A n

theorem targetOperator_eq_native (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    targetOperator p = nativeOperator p := by
  apply ContinuousLinearMap.ext
  intro A
  apply lp.ext
  funext n
  rw [targetOperator_coordinate,nativeOperator_coordinate,nativeTarget_eq_raw p hp]

/-- Analyticity of the actual canonical safe-target operator, as an interior germ. -/
theorem nativeOperator_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) :
    AnalyticAt ℝ nativeOperator p := by
  apply (targetOperator_analyticAt hp).congr
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
  exact targetOperator_eq_native t ⟨ht.1.le,ht.2.le⟩

/-- A genuine operator between the two distinct infinite matrix norm spaces. -/
def physicalOperator (z : Parameter) : PhysicalOperators :=
  (nativeOperator z.1).comp (GrowingControlAnalytic.balanceOperator z.2)

theorem physicalOperator_analyticAt {z : Parameter}
    (hz : (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1)) :
    AnalyticAt ℝ physicalOperator z := by
  have hp : AnalyticAt ℝ (fun x : Parameter => nativeOperator x.1) z :=
    (nativeOperator_analyticAt hz.1).comp analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun x : Parameter => GrowingControlAnalytic.balanceOperator x.2) z :=
    (GrowingControlAnalytic.balanceOperator_analyticAt hz.2).comp analyticAt_snd
  exact (ContinuousLinearMap.analyticAt_bilinear
    (ContinuousLinearMap.compL ℝ SourceStrong SourceStrong PhysicalStrong) _).comp₂ hp hq

def evaluation : SourceStrong →L[ℝ] (PhysicalOperators →L[ℝ] PhysicalStrong) :=
  ContinuousLinearMap.apply ℝ PhysicalStrong

def physicalCurve (z : Parameter) (B : Witness) : PhysicalStrong :=
  physicalOperator z (strong B)

theorem physicalCurve_analyticAt (B : Witness) {z : Parameter}
    (hz : (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1)) :
    AnalyticAt ℝ (fun x : Parameter => physicalCurve x B) z :=
  ((evaluation (strong B)).analyticAt (physicalOperator z)).comp
    (f := physicalOperator) (x := z) (physicalOperator_analyticAt hz)

theorem physicalCurve_coordinate (z : Parameter) (hp : 0 ≤ z.1 ∧ z.1 ≤ 1)
    (B : Witness) (n : ℕ) :
    physicalCurve z B n = ((1/2 : ℝ)^n) •
      encoded n (Stage2.NativeD3Bridge.target z.1) (ControlBalancing.balance z.2 B.val n) := by
  change nativeOperator z.1 (GrowingControlAnalytic.familyCurve z.2 B) n = _
  rw [nativeOperator_coordinate,GrowingControlAnalytic.familyCurve_coordinate]
  exact crossMatrix_smul (Process.encoding (Stage2.NativeD3Bridge.target z.1))
    (Process.encoding (Stage2.NativeD3Bridge.target z.1)) n ((1/2 : ℝ)^n) _

theorem physicalCurve_positive (z : Parameter) (hz : 0 < z.2 ∧ z.2 < 1)
    (B : Witness) (hB : ControlBalancing.Centered B.val) (n : ℕ) :
    (encoded n (Stage2.NativeD3Bridge.target z.1)
      (ControlBalancing.balance z.2 B.val n)).PosSemidef :=
  encoded_positive n _ _ (((ControlBalancing.balance_mem hz B.val hB).1.1 n).1)

theorem physicalCurve_trace (z : Parameter) (hz : 0 < z.2 ∧ z.2 < 1)
    (B : Witness) (hB : ControlBalancing.Centered B.val) (n : ℕ) :
    Matrix.trace (encoded n (Stage2.NativeD3Bridge.target z.1)
      (ControlBalancing.balance z.2 B.val n)) = 1 := by
  rw [encoded_trace n _ (Stage2.NativeD3Bridge.target_normalized z.1)]
  exact ((ControlBalancing.balance_mem hz B.val hB).1.1 n).2

/-- Independent fiber membership is consumed through the original proved inverse. -/
theorem every_fiber_physical_covered (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {q : ℝ} (hq : 0 < q ∧ q < 1) (A : SourceMatrices)
    (hA : ControlBalancing.Fiber q A) :
    ∃ B : Witness, ControlBalancing.Centered B.val ∧
      ControlBalancing.balance q B.val = A ∧
      ∀ n, physicalCurve (p,q) B n = ((1/2 : ℝ)^n) •
        encoded n (Stage2.NativeD3Bridge.target p) (A n) := by
  obtain ⟨B,hB,he,_⟩ := GrowingControlAnalytic.every_fiber_strong_covered hq A hA
  refine ⟨B,hB,he,?_⟩
  intro n
  rw [physicalCurve_coordinate (p,q) hp B n,he]

abbrev OperatorJet (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Parameter) PhysicalOperators
abbrev PhysicalJet (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Parameter) PhysicalStrong

def operatorDerivative (k : ℕ) (z : Parameter) : OperatorJet k :=
  iteratedFDeriv ℝ k physicalOperator z

theorem operatorDerivative_continuousAt (k : ℕ) {z : Parameter}
    (hz : (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1)) :
    ContinuousAt (operatorDerivative k) z := by
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞) physicalOperator z :=
    (physicalOperator_analyticAt hz).contDiffAt
  exact hc.continuousAt_iteratedFDeriv le_rfl

theorem physicalCurve_derivative (B : Witness) (k : ℕ) {z : Parameter}
    (hz : (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1)) :
    iteratedFDeriv ℝ k (fun x : Parameter => physicalCurve x B) z =
      (evaluation (strong B)).compContinuousMultilinearMap (operatorDerivative k z) := by
  have hc : ContDiffAt ℝ (k : WithTop ℕ∞) physicalOperator z :=
    (physicalOperator_analyticAt hz).contDiffAt
  exact (evaluation (strong B)).iteratedFDeriv_comp_left hc le_rfl

abbrev Box (delta : ℝ) :=
  GrowingControlAnalytic.ScalarPoint delta × GrowingControlAnalytic.ScalarPoint delta

def boxValue {delta : ℝ} (z : Box delta) : Parameter := (z.1.val,z.2.val)

theorem boxValue_continuous (delta : ℝ) : Continuous (boxValue (delta := delta)) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem box_interior (delta : ℝ) (hd : 0 < delta) (z : Box delta) :
    (0 < (boxValue z).1 ∧ (boxValue z).1 < 1) ∧
      (0 < (boxValue z).2 ∧ (boxValue z).2 < 1) :=
  ⟨GrowingControlAnalytic.scalarPoint_interior delta hd z.1,
    GrowingControlAnalytic.scalarPoint_interior delta hd z.2⟩

theorem box_nonempty (delta : ℝ) (hu : delta ≤ 1/2) : Nonempty (Box delta) := by
  obtain ⟨p⟩ := GrowingControlAnalytic.scalarPoint_nonempty delta hu
  exact ⟨(p,p)⟩

theorem parameter_witness_nonempty (delta : ℝ) (hu : delta ≤ 1/2) :
    Nonempty (Box delta × Witness) := by
  obtain ⟨z⟩ := box_nonempty delta hu
  obtain ⟨B,_⟩ := GrowingControlAnalytic.centered_nonempty
  exact ⟨(z,B)⟩

def operatorJetMap (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    C(Box delta,OperatorJet k) where
  toFun z := operatorDerivative k (boxValue z)
  continuous_toFun := continuous_iff_continuousAt.mpr fun z =>
    (operatorDerivative_continuousAt k (box_interior delta hd z)).comp
      (boxValue_continuous delta).continuousAt

/-- The independent correlated Witness is retained as an actual parameter. -/
def jointDerivativeMap (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    C(Box delta × Witness,PhysicalJet k) where
  toFun x := (evaluation (strong x.2)).compContinuousMultilinearMap
    (operatorDerivative k (boxValue x.1))
  continuous_toFun := by
    have he : Continuous (fun x : Box delta × Witness => evaluation (strong x.2)) :=
      evaluation.continuous.comp (strong_continuous.comp continuous_snd)
    have hj : Continuous (fun x : Box delta × Witness => operatorDerivative k (boxValue x.1)) :=
      (operatorJetMap delta hd k).continuous.comp continuous_fst
    exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin k => Parameter) PhysicalOperators PhysicalStrong).continuous.comp he).clm_apply hj

theorem jointDerivative_actual (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (z : Box delta) (B : Witness) :
    jointDerivativeMap delta hd k (z,B) =
      iteratedFDeriv ℝ k (fun x : Parameter => physicalCurve x B) (boxValue z) :=
  (physicalCurve_derivative B k (box_interior delta hd z)).symm

theorem physicalDerivative_continuous (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    Continuous (fun x : Box delta × Witness =>
      iteratedFDeriv ℝ k (fun z : Parameter => physicalCurve z x.2) (boxValue x.1)) := by
  have he : (fun x : Box delta × Witness =>
      iteratedFDeriv ℝ k (fun z : Parameter => physicalCurve z x.2) (boxValue x.1)) =
      jointDerivativeMap delta hd k :=
    funext fun x => (jointDerivative_actual delta hd k x.1 x.2).symm
  rw [he]
  exact (jointDerivativeMap delta hd k).continuous

def derivativeBound (delta : ℝ) (hd : 0 < delta) (k : ℕ) : ℝ :=
  ‖jointDerivativeMap delta hd k‖

theorem derivativeBound_nonneg (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    0 ≤ derivativeBound delta hd k := norm_nonneg (jointDerivativeMap delta hd k)

theorem uniform_actual_derivative_bound (delta : ℝ) (hd : 0 < delta) (k : ℕ)
    (z : Box delta) (B : Witness) :
    ‖iteratedFDeriv ℝ k (fun x : Parameter => physicalCurve x B) (boxValue z)‖ ≤
      derivativeBound delta hd k := by
  rw [← jointDerivative_actual delta hd k z B]
  exact (jointDerivativeMap delta hd k).norm_coe_le_norm (z,B)

theorem actual_derivative_graph_compact (delta : ℝ) (hd : 0 < delta) (k : ℕ) :
    IsCompact (Set.range (fun x : Box delta × Witness =>
      (x,iteratedFDeriv ℝ k (fun z : Parameter => physicalCurve z x.2) (boxValue x.1)))) :=
  isCompact_range (continuous_id.prodMk (physicalDerivative_continuous delta hd k))

end SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic

#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.crossMatrix_block
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.cross_norm_le
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.encoding_decomposition
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.encoded_expansion
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.targetOperator_native_coordinate
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.targetOperator_analyticAt
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.nativeOperator_analyticAt
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.physicalOperator_analyticAt
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.physicalCurve_coordinate
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.every_fiber_physical_covered
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.jointDerivative_actual
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.uniform_actual_derivative_bound
#print axioms SixBirdsQGGR.Continuum.GrowingEncodedPhysicalAnalytic.actual_derivative_graph_compact
