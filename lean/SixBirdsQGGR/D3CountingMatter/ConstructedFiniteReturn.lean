import Lean.Util.CollectAxioms
import SixBirdsQGGR.Entropy.DiagonalCurve
import SixBirdsQGGR.Entropy.Tensor
import SixBirdsQGGR.Tensors.FirstLaw
import SixBirdsQGGR.Codes.OAQECEncoding
import SixBirdsQGGR.Entropy.OAQEC
import SixBirdsQGGR.Codes.OAQECRecovery
import SixBirdsQGGR.Entropy.DiagonalCalculus
import SixBirdsQGGR.Foundation.BasisEncoding
import Mathlib.MeasureTheory.Measure.Dirac
import SixBirdsQGGR.Entropy.OAQECVariation
import SixBirdsQGGR.D3CountingMatter.ImportedDefinitionEquations

/-! SOURCE ONLY, not compiled. Actual binary Schmidt kets and intrinsic matrix
entropy. The safe extension exists only to make curves total; all differential
claims are on the open physical chart 0 < x < 1. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology
namespace SixBirdsQGGR.D3CountingMatter

abbrev Q := Fin 2

def safe (x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ 1 then x else 1/2

theorem safe_bounds (x : ℝ) : 0 ≤ safe x ∧ safe x ≤ 1 := by
  unfold safe
  split_ifs with h
  · exact h
  · norm_num

theorem safe_eq {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : safe x=x := if_pos h

def weight (x : ℝ) : Q → ℝ := ![safe x,1-safe x]

theorem weight_nonneg (x : ℝ) (i : Q) : 0 ≤ weight x i := by
  fin_cases i
  · exact (safe_bounds x).1
  · exact sub_nonneg.mpr (safe_bounds x).2

theorem weight_sum (x : ℝ) : ∑ i, weight x i=1 := by
  simp [weight,Fin.sum_univ_succ]

def qubit (x : ℝ) : Density Q := Density.diagonal (weight x) (weight_nonneg x) (weight_sum x)
def bond (x : ℝ) : CMatrix Q Q := Matrix.diagonal (fun i => (Real.sqrt (weight x i) : ℂ))
def schmidt (x : ℝ) (u : Q × Q) : ℂ := bond x u.1 u.2

theorem bond_gram (x : ℝ) : (qubit x).matrix=bond x*(bond x)ᴴ := by
  ext i j
  simp only [qubit,Density.diagonal,bond,Matrix.diagonal_conjTranspose,
    ← Matrix.diagonal_mul_diagonal]
  by_cases h : i=j
  · subst j
    simp [Matrix.diagonal_apply,Complex.star_def,← Complex.ofReal_mul,
      Real.mul_self_sqrt (weight_nonneg x i)]
  · simp [Matrix.diagonal_apply,h]

theorem schmidt_norm (x : ℝ) : ∑ u, schmidt x u*star (schmidt x u)=1 := by
  have ht := (qubit x).trace_one
  rw [bond_gram] at ht
  simpa [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,schmidt] using ht

def pair (x : ℝ) : Density (Q × Q) := Density.pure (schmidt x) (schmidt_norm x)

theorem pair_reduction (x : ℝ) : (pair x).marginalRight.matrix=(qubit x).matrix := by
  change partialTraceRight (IsometricCut.pureMatrix (bond x))=_
  rw [IsometricCut.partialTrace_pureMatrix,← bond_gram]

def h (x : ℝ) : ℝ := Real.negMulLog x+Real.negMulLog (1-x)
def slope (x : ℝ) : ℝ := Real.log (1-x)-Real.log x

theorem qubit_entropy (x : ℝ) : vonNeumannEntropy (qubit x).matrix=h (safe x) := by
  change vonNeumannEntropy (Matrix.diagonal (fun i : Q => (weight x i : ℂ))) = _
  rw [diagonal_entropy_sum]
  simp [weight,h,Fin.sum_univ_succ]

theorem pair_entropy (x : ℝ) : vonNeumannEntropy (pair x).marginalRight.matrix=h (safe x) := by
  rw [pair_reduction,qubit_entropy]

theorem qubit_positive {x : ℝ} (hx : 0<x ∧ x<1) : (qubit x).matrix.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  apply Complex.zero_lt_real.mpr
  fin_cases i <;> simp [weight,safe_eq ⟨hx.1.le,hx.2.le⟩] <;> linarith [hx.1,hx.2]

theorem weight_positive {x : ℝ} (hx : 0<x ∧ x<1) (i : Q) : 0<weight x i := by
  fin_cases i <;> simp [weight,safe_eq ⟨hx.1.le,hx.2.le⟩] <;> linarith [hx.1,hx.2]

theorem safe_eventually {x : ℝ} (hx : 0<x ∧ x<1) : safe =ᶠ[𝓝 x] id := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact safe_eq ⟨hy.1.le,hy.2.le⟩

theorem safe_hasDerivAt {x : ℝ} (hx : 0<x ∧ x<1) : HasDerivAt safe 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq (safe_eventually hx)

theorem weight_differentiableAt {x : ℝ} (hx : 0<x ∧ x<1) (i : Q) :
    DifferentiableAt ℝ (fun y => weight y i) x := by
  fin_cases i
  · simpa only [weight,Matrix.cons_val_zero] using (safe_hasDerivAt hx).differentiableAt
  · simpa only [weight,Matrix.cons_val_one,Matrix.head_cons] using
      (safe_hasDerivAt hx).differentiableAt.const_sub (1 : ℝ)

theorem bond_entry_differentiableAt {x : ℝ} (hx : 0<x ∧ x<1) (i j : Q) :
    DifferentiableAt ℝ (fun y => bond y i j) x := by
  by_cases hij : i=j
  · have hs := (Real.hasDerivAt_sqrt (ne_of_gt (weight_positive hx i))).differentiableAt.comp x
      (weight_differentiableAt hx i)
    have hc := Complex.ofRealCLM.differentiableAt.comp x hs
    simpa [bond,Matrix.diagonal_apply,hij] using hc
  · simpa [bond,Matrix.diagonal_apply,hij] using
      (differentiableAt_const : DifferentiableAt ℝ (fun _ : ℝ => (0:ℂ)) x)

theorem h_hasDerivAt {x : ℝ} (hx : 0<x ∧ x<1) : HasDerivAt h (slope x) x := by
  have ha := Real.hasDerivAt_negMulLog (ne_of_gt hx.1)
  have hb := (Real.hasDerivAt_negMulLog (show 1-x≠0 by linarith)).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  convert ha.add hb using 1 <;> simp [h,slope] <;> ring

theorem qubit_entropy_hasDerivAt {x : ℝ} (hx : 0<x ∧ x<1) :
    HasDerivAt (fun y => vonNeumannEntropy (qubit y).matrix) (slope x) x := by
  apply (h_hasDerivAt hx).congr_of_eventuallyEq
  filter_upwards [safe_eventually hx] with y hy
  simpa only [qubit_entropy,hy,id_eq]

theorem qubit_entropy_affine {x : ℝ} (hx : 0<x ∧ x<1) (a : ℝ) :
    HasDerivAt (fun t => vonNeumannEntropy (qubit (x+t*a)).matrix) (slope x*a) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x+t*a) a 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add x
  have hh : HasDerivAt (fun y => vonNeumannEntropy (qubit y).matrix) (slope x) (x+0*a) := by
    simpa only [zero_mul,add_zero] using qubit_entropy_hasDerivAt hx
  exact HasDerivAt.comp (h₂ := fun y : ℝ => vonNeumannEntropy (qubit y).matrix)
    (h := fun t : ℝ => x+t*a) 0 hh hd

theorem h_quarter_slope : slope (1/4)=Real.log 3 := by
  rw [slope,← Real.log_div (by norm_num : (1:ℝ)-1/4≠0) (by norm_num : (1/4:ℝ)≠0)]
  norm_num

theorem h_tenth_slope : slope (1/10)=2*Real.log 3 := by
  rw [slope,← Real.log_div (by norm_num : (1:ℝ)-1/10≠0) (by norm_num : (1/10:ℝ)≠0)]
  norm_num
  have he : (9:ℝ)=3^2 := by norm_num
  rw [he,Real.log_pow]
  norm_num

theorem h_half_slope : slope (1/2)=0 := by norm_num [slope]

theorem h_half : h (1/2)=Real.log 2 := by
  have hl : Real.log (1/2 : ℝ)= -Real.log 2 := by simp [Real.log_div]
  norm_num [h,Real.negMulLog,hl] <;> ring

/-- Strict Jensen gives the actual original-bond cut margin, analytically. -/
theorem h_lt_log_two {x : ℝ} (hx : 0≤x ∧ x≤1) (hn : x≠1/2) : h x<Real.log 2 := by
  let p : Q → ℝ := ![x,1-x]
  have hj := Real.strictConcaveOn_negMulLog.lt_map_sum
    (t := (Finset.univ : Finset Q)) (w := fun _ => (1/2 : ℝ)) (p := p)
    (by intro i _; norm_num) (by norm_num [Fin.sum_univ_succ])
    (by intro i _; fin_cases i <;> simp [p] <;> linarith [hx.1,hx.2])
    ⟨0,Finset.mem_univ _,1,Finset.mem_univ _,by simpa [p] using
      (show x≠1-x by intro he; apply hn; linarith)⟩
  have hm : ∑ i : Q,(1/2 : ℝ) • p i=1/2 := by simp [p,Fin.sum_univ_succ]; ring
  rw [hm] at hj
  have hl : Real.negMulLog (1/2 : ℝ)=(1/2 : ℝ)*Real.log 2 := by
    simp [Real.negMulLog,Real.log_div]
  rw [hl] at hj
  simp only [smul_eq_mul,← Finset.mul_sum] at hj
  have hp : (∑ i : Q,Real.negMulLog (p i))=h x := by simp [p,h,Fin.sum_univ_succ]
  rw [hp] at hj
  linarith

theorem log_three_pos : 0<Real.log 3 := Real.log_pos (by norm_num)

/-- Energy is fixed at the matrix level before the variational return. -/
def matterHamiltonian : CMatrix Q Q := Matrix.diagonal ![1,0]
def matterEnergy (x : ℝ) : ℝ := (Matrix.trace ((qubit x).matrix*matterHamiltonian)).re

theorem matterEnergy_eq (x : ℝ) : matterEnergy x=safe x := by
  change (Matrix.trace (Matrix.diagonal (fun i : Q => (weight x i : ℂ)) *
    Matrix.diagonal (![1,0] : Q → ℂ))).re = safe x
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [weight,Fin.sum_univ_succ]

/-- One-sector actual OAQEC data. Matter is the logical Schmidt pair; p is
the independently constructed ancillary edge ket. There is no graph edge q. -/
abbrev Logical := OAQEC.Logical (fun _ : Unit => Q) (fun _ : Unit => Q)
abbrev Physical := OAQEC.Left (fun _ : Unit => Q) (fun _ : Unit => Q)
def edgeKet (p : ℝ) (_ : Unit) : Q × Q → ℂ := schmidt p
theorem edgeKet_norm (p : ℝ) (a : Unit) : ∑ u, edgeKet p a u*star (edgeKet p a u)=1 :=
  schmidt_norm p
def logicalState (q : ℝ) : Density Logical := (pair q).reindex
  { toFun := fun u => ⟨(),u⟩
    invFun := fun u => u.2
    left_inv := by intro u; rfl
    right_inv := by rintro ⟨⟨⟩,u⟩; rfl }
def fullState (p q : ℝ) : Density (Physical × Physical) :=
  OAQEC.encode (edgeKet p) (edgeKet_norm p) (logicalState q)
def areaOperator (p : ℝ) : CMatrix Logical Logical :=
  OAQEC.area (edgeKet p) (edgeKet_norm p)

theorem actual_encoding_isometry (p : ℝ) :
    IsEncoding (OAQEC.encoding (edgeKet p)
      (A := fun _ : Unit => Q) (B := fun _ : Unit => Q)) :=
  OAQEC.encoding_isometry (edgeKet p) (edgeKet_norm p)

theorem actual_left_recovery (p : ℝ) (O : Unit → CMatrix Q Q) :
    (NormalForm.leftHom (fun _ : Unit => Q) (fun _ : Unit => Q) O ⊗ₖ
      (1 : CMatrix Physical Physical))*OAQEC.encoding (edgeKet p)=
    OAQEC.encoding (edgeKet p)*
      NormalForm.leftHom (fun _ : Unit => Q) (fun _ : Unit => Q) O :=
  OAQEC.left_strong_recovery (edgeKet p) O

theorem actual_right_recovery (p : ℝ) (O : Unit → CMatrix Q Q) :
    ((1 : CMatrix Physical Physical) ⊗ₖ
      NormalForm.leftHom (fun _ : Unit => Q) (fun _ : Unit => Q) O)*
      OAQEC.encoding (edgeKet p)=
    OAQEC.encoding (edgeKet p)*
      NormalForm.rightHom (fun _ : Unit => Q) (fun _ : Unit => Q) O :=
  OAQEC.right_strong_recovery (edgeKet p) O

theorem actual_edge_reduction (p : ℝ) :
    (OAQEC.edgeDensity (edgeKet p) (edgeKet_norm p) ()).matrix=(qubit p).matrix := by
  exact pair_reduction p

theorem actual_logical_reduction (q : ℝ) :
    OAQEC.logicalMarginal (logicalState q).matrix ()=(qubit q).matrix := by
  change partialTraceRight (pair q).matrix=_
  exact pair_reduction q

theorem logical_entry_differentiableAt {q : ℝ} (hq : 0<q ∧ q<1) (u v : Logical) :
    DifferentiableAt ℝ (fun y => (logicalState y).matrix u v) q := by
  have hu := bond_entry_differentiableAt hq u.2.1 u.2.2
  have hv := bond_entry_differentiableAt hq v.2.1 v.2.2
  simpa [logicalState,Density.reindex,pair,Density.pure,Matrix.vecMulVec,schmidt] using hu.mul hv.star

/-- Actual full states, including the pure logical input coherences, are
differentiable entry by entry on the open physical chart. -/
theorem full_entry_differentiableAt (p q : ℝ → ℝ) (t : ℝ)
    (hpd : DifferentiableAt ℝ p t) (hqd : DifferentiableAt ℝ q t)
    (hp : 0<p t ∧ p t<1) (hq : 0<q t ∧ q t<1)
    (u v : Physical × Physical) :
    DifferentiableAt ℝ (fun s => (fullState (p s) (q s)).matrix u v) t := by
  rcases u with ⟨⟨⟨⟩,i,e⟩,⟨⟨⟩,j,f⟩⟩
  rcases v with ⟨⟨⟨⟩,k,g⟩,⟨⟨⟩,l,h⟩⟩
  have he := (bond_entry_differentiableAt hp e f).comp t hpd
  have hg := (bond_entry_differentiableAt hp g h).comp t hpd
  have hm := (logical_entry_differentiableAt hq ⟨(),(i,j)⟩ ⟨(),(k,l)⟩).comp t hqd
  have hh := (he.mul hm).mul hg.star
  simpa only [fullState,OAQEC.encode,Density.encode,OAQEC.encoded_entry,edgeKet,schmidt] using hh

theorem areaOperator_eq (p : ℝ) : areaOperator p=Matrix.diagonal (fun _ => (h (safe p) : ℂ)) := by
  change Matrix.diagonal (fun a : Logical =>
    (vonNeumannEntropy (OAQEC.edgeDensity (edgeKet p) (edgeKet_norm p) a.1).matrix : ℂ)) = _
  congr 1
  funext a
  rcases a with ⟨⟨⟩,i,j⟩
  rw [actual_edge_reduction,qubit_entropy]

/-- Full q_Q includes matter. Its partial trace is computed from the actual
encoder, before any entropy or stationarity assertion. -/
theorem fullState_reduction (p q : ℝ) (i k e g : Q) :
    (fullState p q).marginalRight.matrix ⟨(),(i,e)⟩ ⟨(),(k,g)⟩=
      (qubit q).matrix i k*(qubit p).matrix e g := by
  change partialTraceRight
    (OAQEC.encoding (A := fun _ : Unit => Q) (B := fun _ : Unit => Q) (edgeKet p)*
      (logicalState q).matrix*
      (OAQEC.encoding (A := fun _ : Unit => Q) (B := fun _ : Unit => Q) (edgeKet p))ᴴ)
      ⟨(),(i,e)⟩ ⟨(),(k,g)⟩=_
  rw [OAQEC.reduction_same (hχ := edgeKet_norm p),actual_logical_reduction,actual_edge_reduction]

/-- Regrouping is a basis permutation: geometry is first, the logical matter
pair second. This makes the geometry readout an actual partial trace of the
same full physical state, rather than a separately fitted density family. -/
def regroup : (Physical × Physical) ≃ ((Q × Q) × (Q × Q)) where
  toFun := fun u => ((u.1.2.2,u.2.2.2),(u.1.2.1,u.2.2.1))
  invFun := fun u => (⟨(),(u.2.1,u.1.1)⟩,⟨(),(u.2.2,u.1.2)⟩)
  left_inv := by rintro ⟨⟨⟨⟩,i,e⟩,⟨⟨⟩,j,f⟩⟩; rfl
  right_inv := by rintro ⟨⟨e,f⟩,⟨i,j⟩⟩; rfl
def geometryMarginal (p q : ℝ) : Density (Q × Q) :=
  ((fullState p q).reindex regroup).marginalRight

theorem actual_geometry_extraction (p q : ℝ) :
    (geometryMarginal p q).matrix=(pair p).matrix := by
  ext u v
  change (∑ ij : Q × Q,
    (fullState p q).matrix
      (⟨(),(ij.1,u.1)⟩,⟨(),(ij.2,u.2)⟩)
      (⟨(),(ij.1,v.1)⟩,⟨(),(ij.2,v.2)⟩))=(pair p).matrix u v
  have ht : (∑ ij : Q × Q,
      (logicalState q).matrix ⟨(),ij⟩ ⟨(),ij⟩)=1 := by
    simpa [Matrix.trace,Fintype.sum_sigma] using (logicalState q).trace_one
  change (∑ ij : Q × Q,
    (OAQEC.encoding (A := fun _ : Unit => Q) (B := fun _ : Unit => Q) (edgeKet p)*
      (logicalState q).matrix*
      (OAQEC.encoding (A := fun _ : Unit => Q) (B := fun _ : Unit => Q) (edgeKet p))ᴴ)
      (⟨(),(ij.1,u.1)⟩,⟨(),(ij.2,u.2)⟩)
      (⟨(),(ij.1,v.1)⟩,⟨(),(ij.2,v.2)⟩))=_
  simp_rw [OAQEC.encoded_entry]
  calc
    _ = edgeKet p () u*(∑ ij : Q × Q,
        (logicalState q).matrix ⟨(),ij⟩ ⟨(),ij⟩)*star (edgeKet p () v) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    _ = (pair p).matrix u v := by rw [ht,mul_one]; rfl

theorem area_expectation (p q : ℝ) :
    (Matrix.trace ((logicalState q).matrix*areaOperator p)).re=h (safe p) := by
  rw [areaOperator,OAQEC.area_expectation]
  simp [actual_logical_reduction,actual_edge_reduction,qubit_entropy,
    (qubit q).trace_one]

theorem bulk_entropy (q : ℝ) : OAQEC.algebraEntropy (logicalState q)=h (safe q) := by
  rw [OAQEC.algebraEntropy_eq_sum]
  simp [actual_logical_reduction,qubit_entropy]

/-- Application of the proved Harlow law, with all code data instantiated. -/
theorem actual_harlow (p q : ℝ) :
    vonNeumannEntropy (fullState p q).marginalRight.matrix=h (safe p)+h (safe q) := by
  change vonNeumannEntropy
    (OAQEC.encode (edgeKet p) (edgeKet_norm p) (logicalState q)).marginalRight.matrix = _
  rw [OAQEC.harlow]
  change (Matrix.trace ((logicalState q).matrix*areaOperator p)).re+
    OAQEC.algebraEntropy (logicalState q) = _
  rw [area_expectation,bulk_entropy]

/-- Harlow area is central; at a nonflat q, the full reference modular
operator has matter-dependent eigenvalues. It is never used as area here. -/
theorem area_scalar (p : ℝ) (i j : Logical) :
    areaOperator p i i=areaOperator p j j := by simp [areaOperator_eq]

theorem area_state_term (p : ℝ) (N : CMatrix Logical Logical)
    (hN : Matrix.trace N=0) : (Matrix.trace (N*areaOperator p)).re=0 := by
  rw [areaOperator_eq]
  have he : Matrix.trace (N*Matrix.diagonal (fun _ : Logical => (h (safe p) : ℂ)))=
      Matrix.trace N*(h (safe p) : ℂ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Finset.sum_mul]
  rw [he,hN,zero_mul]
  rfl

theorem fullState_diagonal (p q : ℝ) :
    (fullState p q).marginalRight.matrix=Matrix.diagonal
      (fun u : Physical => ((weight q u.2.1*weight p u.2.2 : ℝ) : ℂ)) := by
  ext ⟨⟨⟩,i,e⟩ ⟨⟨⟩,k,g⟩
  rw [fullState_reduction]
  by_cases hi : i=k <;> by_cases he : e=g <;>
    simp [qubit,Density.diagonal,Matrix.diagonal_apply,hi,he,
      Sigma.mk.inj_iff,Prod.mk.injEq,Complex.ofReal_mul]

def physicalMatterHamiltonian : CMatrix Physical Physical :=
  Matrix.diagonal (fun u => if u.2.1=0 then 1 else 0)

theorem actual_physical_energy (p q : ℝ) :
    (Matrix.trace ((fullState p q).marginalRight.matrix*physicalMatterHamiltonian)).re=
      matterEnergy q := by
  rw [fullState_diagonal,matterEnergy_eq]
  simp only [physicalMatterHamiltonian,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [Fintype.sum_sigma,Fintype.sum_prod_type,Fin.sum_univ_succ,weight]
  <;> ring

def referenceModular (p q : ℝ) : CMatrix Physical Physical :=
  -supportedLog (fullState p q).marginalRight.matrix
def physicalArea (p : ℝ) : CMatrix Physical Physical :=
  Matrix.diagonal (fun _ => (h (safe p) : ℂ))

theorem referenceModular_diagonal (p q : ℝ) :
    referenceModular p q=Matrix.diagonal
      (fun u : Physical => ((-Real.log (weight q u.2.1*weight p u.2.2) : ℝ) : ℂ)) := by
  rw [referenceModular,fullState_diagonal,supportedLog,cfc_real_diagonal]
  ext i j
  by_cases hh : i=j <;> simp [Matrix.diagonal_apply,hh]

theorem actual_modular_matter_gap :
    (referenceModular (1/4) (1/10) ⟨(),(0,0)⟩ ⟨(),(0,0)⟩).re-
      (referenceModular (1/4) (1/10) ⟨(),(1,0)⟩ ⟨(),(1,0)⟩).re=2*Real.log 3 := by
  simp only [referenceModular_diagonal,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  norm_num [Matrix.diagonal_apply,weight,safe]
  have h1 := Real.log_mul (by norm_num : (1/10 : ℝ)≠0) (by norm_num : (1/4 : ℝ)≠0)
  have h2 := Real.log_mul (by norm_num : (9/10 : ℝ)≠0) (by norm_num : (1/4 : ℝ)≠0)
  have hs := h_tenth_slope
  norm_num [slope] at hs
  norm_num at h1 h2
  linarith

theorem selected_area_not_modular : referenceModular (1/4) (1/10)≠physicalArea (1/4) := by
  intro he
  have hh := actual_modular_matter_gap
  rw [he] at hh
  norm_num [physicalArea] at hh

theorem nonflat_base_margins :
    (∀ i,1/4≤weight (1/4) i) ∧ (∀ i,1/10≤weight (1/10) i) ∧
    weight (1/4) 1-weight (1/4) 0=1/2 ∧
    weight (1/10) 1-weight (1/10) 0=4/5 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [weight,safe]
  · intro i; fin_cases i <;> norm_num [weight,safe]
  · norm_num [weight,safe]
  · norm_num [weight,safe]

theorem full_reduced_positive {p q : ℝ} (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1) :
    (fullState p q).marginalRight.matrix.PosDef := by
  rw [fullState_diagonal]
  apply Matrix.posDef_diagonal_iff.mpr
  intro u
  exact Complex.zero_lt_real.mpr (mul_pos (weight_positive hq u.2.1) (weight_positive hp u.2.2))

theorem full_base_eigenvalue_margin (u : Physical) :
    1/40≤weight (1/10) u.2.1*weight (1/4) u.2.2 := by
  have hq := nonflat_base_margins.2.1 u.2.1
  have hp := nonflat_base_margins.1 u.2.2
  have hh := mul_le_mul hq hp (by norm_num : (0:ℝ)≤1/4)
    (le_trans (by norm_num : (0:ℝ)≤1/10) hq)
  norm_num at hh
  exact hh

end SixBirdsQGGR.D3CountingMatter

/-! SOURCE ONLY. One actual two-edge path. The small p bond is geometrical;
the second original bond is the fixed maximally entangled qubit. An explicit
sqrt(2) identity tensor contracts the second bond to the right wedge identity.
There are two genuine competing cuts, with gap log 2 - h(p). -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.D3CountingMatter
namespace Geometry

def graph : CutGraph.Graph (Fin 3) (Fin 2) :=
  ⟨![0,1],![1,2]⟩
def terminals : Finset (Fin 3) := {0,2}
def region : Finset (Fin 3) := {0}
def pathCut (b : Bool) : CutGraph.Cut terminals region :=
  ⟨![true,b,false],by intro v hv; fin_cases v <;> simp_all [terminals,region]⟩
def active : CutGraph.Cut terminals region := pathCut false
def competitor : CutGraph.Cut terminals region := pathCut true

theorem cut_classify (s : CutGraph.Cut terminals region) : s=pathCut (s.val 1) := by
  apply Subtype.ext
  funext v
  fin_cases v
  · simpa [pathCut,region] using s.property 0 (by simp [terminals])
  · rfl
  · simpa [pathCut,region] using s.property 2 (by simp [terminals])

theorem incidence_active (e : Fin 2) :
    CutGraph.incidence graph terminals region active e=![1,0] e := by
  fin_cases e <;> rfl

theorem incidence_competitor (e : Fin 2) :
    CutGraph.incidence graph terminals region competitor e=![0,1] e := by
  fin_cases e <;> rfl

theorem cost_classify (s : CutGraph.Cut terminals region) (c : Fin 2 → ℝ) :
    FiniteCuts.cost (CutGraph.incidence graph terminals region s) c=
      if s.val 1 then c 1 else c 0 := by
  rw [cut_classify s]
  cases hb : s.val 1 <;>
    simp [pathCut,FiniteCuts.cost_apply,Fin.sum_univ_succ,CutGraph.incidence,graph]

theorem row_chamber {c : Fin 2 → ℝ} (hc : c 0<c 1) :
    c ∈ FiniteCuts.rowChamber (CutGraph.incidence graph terminals region) active := by
  intro s hs
  rw [cost_classify,cost_classify]
  change c 0 < (if s.val 1 then c 1 else c 0)
  cases hb : s.val 1
  · exfalso
    apply hs
    rw [cut_classify s,hb]
    rfl
  · exact hc

theorem actual_minCut {c : Fin 2 → ℝ} (hc : c 0<c 1) :
    CutGraph.minCut graph terminals region c=c 0 := by
  change FiniteCuts.value (CutGraph.incidence graph terminals region) c=_
  rw [FiniteCuts.value_eq_on_rowChamber _ active c (row_chamber hc),cost_classify]
  rfl

theorem actual_gap {c : Fin 2 → ℝ} (hc : c 0<c 1) :
    0<c 1-c 0 ∧ FiniteCuts.cost (CutGraph.incidence graph terminals region active) c+
      (c 1-c 0)=FiniteCuts.cost (CutGraph.incidence graph terminals region competitor) c := by
  refine ⟨sub_pos.mpr hc,?_⟩
  rw [cost_classify,cost_classify]
  change c 0+(c 1-c 0)=c 1
  ring

abbrev Crossing := CutGraph.Edges graph terminals region active
def zeroEdge : Crossing := ⟨0,by norm_num [incidence_active]⟩
theorem crossing_val_zero (b : Crossing) : b.val=0 := by
  have h := b.property
  rw [incidence_active] at h
  rcases b with ⟨e,he⟩
  fin_cases e
  · rfl
  · norm_num at h
instance : Unique Crossing where
  default := zeroEdge
  uniq := by intro b; apply Subtype.ext; exact crossing_val_zero b

abbrev BondSpace := Crossing → Q
def placement (u : BondSpace) : Q := u zeroEdge
theorem placement_injective : Function.Injective placement := by
  intro u v he
  funext b
  have hb : b=zeroEdge := Subsingleton.elim _ _
  simpa [placement,hb] using he
def placementEquiv : BondSpace ≃ Q where
  toFun := placement
  invFun := fun i _ => i
  left_inv := by
    intro u
    funext b
    have hb : b=zeroEdge := Subsingleton.elim _ _
    simp [placement,hb]
  right_inv := by intro i; rfl
def wedge : CMatrix Q BondSpace := basisEncoding placement
theorem wedge_isometry : IsEncoding wedge :=
  basisEncoding_isometry placement placement_injective

def edgeParameter (p : ℝ) (e : Fin 2) : ℝ := if e=0 then p else 1/2
def originalBond (p : ℝ) (e : Fin 2) : CMatrix Q Q := bond (edgeParameter p e)
def originalDensity (p : ℝ) (e : Fin 2) : Density Q := qubit (edgeParameter p e)
def capacity (p : ℝ) (e : Fin 2) : ℝ :=
  vonNeumannEntropy (originalBond p e*(originalBond p e)ᴴ)

theorem original_gram (p : ℝ) (e : Fin 2) :
    (originalDensity p e).matrix=originalBond p e*(originalBond p e)ᴴ :=
  bond_gram (edgeParameter p e)

theorem capacity_eq (p : ℝ) : capacity p=![h (safe p),Real.log 2] := by
  funext e
  rw [capacity,← original_gram,originalDensity,qubit_entropy]
  fin_cases e <;> norm_num [edgeParameter,safe,h_half]

def boundary (p : ℝ) : Density (Q × Q) :=
  IsometricCut.boundaryDensity wedge wedge_isometry wedge wedge_isometry
    (fun b : Crossing => originalBond p b.val)
    (fun b : Crossing => originalDensity p b.val) (fun b => original_gram p b.val)

theorem cut_tensor_eq (p : ℝ) :
    wedge*FiniteTensor.matrix (fun b : Crossing => originalBond p b.val)*wedge.transpose=bond p := by
  ext i j
  have hsum (f : BondSpace → ℂ) : (∑ u,f u)=∑ k : Q,f (fun _ => k) :=
    (Equiv.sum_comp placementEquiv.symm f).symm
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [hsum]
  simp [wedge,basisEncoding,FiniteTensor.matrix,placement,originalBond,
    edgeParameter,crossing_val_zero,placementEquiv]

theorem boundary_eq_pair (p : ℝ) : (boundary p).matrix=(pair p).matrix := by
  change IsometricCut.pureMatrix (wedge*FiniteTensor.matrix
    (fun b : Crossing => originalBond p b.val)*wedge.transpose)=_
  rw [cut_tensor_eq]
  rfl

/-- A concrete T5.B Family: every field is a matrix curve, none is a target
entropy, capacity derivative, stationarity, or reconstruction premise. -/
def family (p : ℝ → ℝ) : CutFirstLaw.Family graph terminals region active
    (fun _ => Q) (fun _ => Q) (fun _ => Q) (fun _ => Q) Q Q where
  τ := fun s e => originalDensity (p s) e
  J := fun _ _ => 1
  K := fun _ _ => 1
  small := fun s e => originalBond (p s) e
  bond := fun s e => originalBond (p s) e
  left := fun _ => wedge
  right := fun _ => wedge
  boundary := fun s => boundary (p s)

theorem family_certified (p : ℝ → ℝ) (s : ℝ) : (family p).Certified s := by
  refine ⟨wedge_isometry,wedge_isometry,?_,?_,?_,?_,rfl⟩
  · intro e; simp [family,IsEncoding]
  · intro e; simp [family,IsEncoding]
  · intro e; simp [family]
  · intro e; exact original_gram (p s) e

theorem family_capacity (p : ℝ → ℝ) (s : ℝ) : (family p).capacity s=capacity (p s) := rfl

/-- The actual internal tensor of the original path, not a cut-table fit. -/
def internalTensor : CMatrix Q Q := (Real.sqrt 2 : ℂ) • (1 : CMatrix Q Q)

theorem flat_contraction : internalTensor*originalBond 0 1=(1 : CMatrix Q Q) := by
  have hs : Real.sqrt 2*Real.sqrt (1/2 : ℝ)=1 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [internalTensor,originalBond,edgeParameter,bond,weight,safe,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,← Complex.ofReal_mul,hs]

theorem original_network_contraction (p : ℝ) :
    originalBond p 0*internalTensor*originalBond p 1=bond p := by
  rw [Matrix.mul_assoc]
  have hf : originalBond p 1=originalBond 0 1 := by simp [originalBond,edgeParameter]
  rw [hf,flat_contraction,Matrix.mul_one]
  simp [originalBond,edgeParameter]

/-- Positive support and strict original-bond gap on a genuine open chart.
This is the active (left terminal) region; the complement has the same cut. -/
theorem physical_chamber {p : ℝ} (hp : 0<p ∧ p<1) (hn : p≠1/2) :
    capacity p ∈ FiniteCuts.rowChamber (CutGraph.incidence graph terminals region) active := by
  apply row_chamber
  rw [capacity_eq]
  simpa [safe_eq ⟨hp.1.le,hp.2.le⟩] using h_lt_log_two ⟨hp.1.le,hp.2.le⟩ hn

theorem boundary_entropy (p : ℝ) :
    vonNeumannEntropy (boundary p).marginalRight.matrix=h (safe p) := by
  change vonNeumannEntropy (partialTraceRight (boundary p).matrix)=_
  rw [boundary_eq_pair]
  exact pair_entropy p

theorem actual_minCut_entropy {p : ℝ} (hp : 0<p ∧ p<1) (hn : p≠1/2) :
    CutGraph.minCut graph terminals region (capacity p)=
      vonNeumannEntropy (boundary p).marginalRight.matrix := by
  have hgap : capacity p 0 < capacity p 1 := by
    rw [capacity_eq]
    change h (safe p) < Real.log 2
    rw [safe_eq ⟨hp.1.le,hp.2.le⟩]
    exact h_lt_log_two ⟨hp.1.le,hp.2.le⟩ hn
  rw [actual_minCut hgap,capacity_eq,boundary_entropy]
  rfl

/-- Pointwise zero-residual compatibility is proved from the constructed
original graph and state. We derive it directly by matrix reduction and actual
min-cut calculus, rather than assuming a compatibility field. -/
theorem actual_firstLaw {p : ℝ} (hp : 0<p ∧ p<1) (hn : p≠1/2) (a : ℝ) :
    HasDerivAt (fun s => vonNeumannEntropy (boundary (p+s*a)).marginalRight.matrix)
      (slope p*a) 0 ∧
    HasDerivAt (fun s => CutGraph.minCut graph terminals region (capacity (p+s*a)))
      (slope p*a) 0 := by
  have he : HasDerivAt (fun s => h (safe (p+s*a))) (slope p*a) 0 := by
    simpa only [qubit_entropy] using qubit_entropy_affine hp a
  have hs : HasDerivAt (fun s => vonNeumannEntropy (boundary (p+s*a)).marginalRight.matrix)
      (slope p*a) 0 := by simpa only [boundary_entropy] using he
  refine ⟨hs,?_⟩
  have hc : HasDerivAt (fun s => capacity (p+s*a)) ![slope p*a,0] 0 := by
    apply hasDerivAt_pi.mpr
    intro e
    fin_cases e
    · simpa only [capacity_eq,Matrix.cons_val_zero] using he
    · simpa only [capacity_eq,Matrix.cons_val_one,Matrix.head_cons] using
        hasDerivAt_const (0:ℝ) (Real.log 2)
  have hm0 : HasFDerivAt (fun c => CutGraph.minCut graph terminals region c)
      (FiniteCuts.cost (CutGraph.incidence graph terminals region active)) (capacity (p+0*a)) := by
    simpa using CutGraph.minCut_hasFDerivAt graph terminals region active (capacity p)
      (physical_chamber hp hn)
  have hm := hm0.comp_hasDerivAt 0 hc
  simpa [incidence_active,FiniteCuts.cost_apply,Fin.sum_univ_succ] using hm

/-- Every original edge and the actual entropy response are returned. -/
theorem base_original_margin : 0<Real.log 2-h (1/4) := by
  exact sub_pos.mpr (h_lt_log_two (by norm_num) (by norm_num))

theorem inactive_edge_constant (p : ℝ) : capacity p 1=Real.log 2 := by simp [capacity_eq]

end Geometry
end SixBirdsQGGR.D3CountingMatter

/-! SOURCE ONLY. A two-point finite causal order with an actual positive
weighted counting measure, actual geometric path network and actual logical
matter code. The energy and measure are fixed before selecting the base.
All capacity returns concern the original two geometric graph bonds. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder ENNReal
open Filter Topology MeasureTheory
namespace SixBirdsQGGR.D3CountingMatter

abbrev Parameter := ℝ × ℝ
def chart (z : Parameter) : Prop := 0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<1

/-- The finite order is discrete. Its two sites form one actual antichain;
the two physical boundary registers of fullState live on these sites. -/
def causalOrder : PartialOrder Q where
  le := Eq
  lt := fun _ _ => False
  lt_iff_le_not_ge := by
    intro a b
    constructor
    · intro h; exact False.elim h
    · rintro ⟨h,hn⟩; exact hn h.symm
  le_refl := Eq.refl
  le_trans := fun _ _ _ hab hbc => hab.trans hbc
  le_antisymm := fun _ _ hab _ => hab

theorem full_slice_antichain (i j : Q) (hne : i≠j) : ¬causalOrder.le i j := hne

def atomMass (z : Parameter) : Q → ℝ := ![z.1,2*z.2]
def countingMeasure (z : Parameter) : Measure Q :=
  ∑ i : Q, ENNReal.ofReal (atomMass z i) • Measure.dirac i
def volume (z : Parameter) : ℝ := ∑ i : Q,atomMass z i
def energy (z : Parameter) : ℝ := matterEnergy z.2
def graphEnergy (z : Parameter) : Fin 2 → ℝ := ![energy z,0]

theorem atomMass_positive {z : Parameter} (hz : chart z) (i : Q) : 0<atomMass z i := by
  fin_cases i <;> simp [atomMass] <;> linarith [hz.1,hz.2.2.1]

theorem volume_eq (z : Parameter) : volume z=z.1+2*z.2 := by
  simp [volume,atomMass,Fin.sum_univ_succ]

theorem measure_total {z : Parameter} (hz : chart z) :
    countingMeasure z Set.univ=ENNReal.ofReal (volume z) := by
  rw [volume_eq]
  simp [countingMeasure,atomMass,Fin.sum_univ_succ,
    ENNReal.ofReal_add hz.1.le (show 0≤2*z.2 by linarith [hz.2.2.1])]

theorem energy_eq {z : Parameter} (hz : chart z) : energy z=z.2 := by
  rw [energy,matterEnergy_eq,safe_eq ⟨hz.2.2.1.le,hz.2.2.2.le⟩]

def base : Parameter := (1/4,1/10)
theorem base_chart : chart base := by norm_num [chart,base]

def curve (z v : Parameter) (t : ℝ) : Parameter := (z.1+t*v.1,z.2+t*v.2)
def dVolume (v : Parameter) : ℝ := v.1+2*v.2
def lawfulTangent (v : Parameter) : Prop := dVolume v=0
def witness : Parameter := (-2,1)

theorem volume_hasDerivAt (z v : Parameter) :
    HasDerivAt (fun t => volume (curve z v t)) (dVolume v) 0 := by
  have h1 := (hasDerivAt_const (0:ℝ) z.1).add ((hasDerivAt_id (0:ℝ)).mul_const v.1)
  have h2 := ((hasDerivAt_const (0:ℝ) z.2).add
    ((hasDerivAt_id (0:ℝ)).mul_const v.2)).const_mul 2
  simpa [volume_eq,curve,dVolume] using h1.add h2

theorem kernel_exact (v : Parameter) : lawfulTangent v ↔ v.1= -2*v.2 := by
  simp only [lawfulTangent,dVolume]
  constructor <;> intro h <;> linarith

theorem witness_lawful_nonzero : lawfulTangent witness ∧ witness≠0 := by
  constructor
  · norm_num [lawfulTangent,dVolume,witness]
  · intro he
    have hh := congrArg Prod.snd he
    norm_num [witness] at hh

theorem lawful_curve_volume (z v : Parameter) (hv : lawfulTangent v) (t : ℝ) :
    volume (curve z v t)=volume z := by
  have he := (kernel_exact v).mp hv
  simp only [volume_eq,curve]
  rw [he]
  ring

theorem curve_chart {z : Parameter} (hz : chart z) (v : Parameter) :
    ∀ᶠ t in 𝓝 (0:ℝ),chart (curve z v t) := by
  have h1 : ContinuousAt (fun t : ℝ => z.1+t*v.1) 0 := by fun_prop
  have h2 : ContinuousAt (fun t : ℝ => z.2+t*v.2) 0 := by fun_prop
  have hp := h1.eventually (isOpen_Ioo.mem_nhds
    (show z.1+0*v.1 ∈ Set.Ioo (0:ℝ) 1 by simpa using ⟨hz.1,hz.2.1⟩))
  have hq := h2.eventually (isOpen_Ioo.mem_nhds
    (show z.2+0*v.2 ∈ Set.Ioo (0:ℝ) 1 by simpa using ⟨hz.2.2.1,hz.2.2.2⟩))
  filter_upwards [hp,hq] with t ht hu
  exact ⟨ht.1,ht.2,hu.1,hu.2⟩

theorem base_certification_neighborhood (v : Parameter) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (Geometry.family (fun s => (curve base v s).1)).Certified t ∧
      (∀ e,(Geometry.originalDensity (curve base v t).1 e).matrix.PosDef) ∧
      Geometry.capacity (curve base v t).1 ∈ FiniteCuts.rowChamber
        (CutGraph.incidence Geometry.graph Geometry.terminals Geometry.region) Geometry.active := by
  have hc : ContinuousAt (fun t : ℝ => (curve base v t).1) 0 := by
    dsimp [curve]; fun_prop
  have hn := hc.eventually (isOpen_Iio.mem_nhds
    (show (curve base v 0).1<(1/2:ℝ) by norm_num [curve,base]))
  filter_upwards [curve_chart base_chart v,hn] with t ht hp
  refine ⟨Geometry.family_certified _ t,?_,Geometry.physical_chamber ⟨ht.1,ht.2.1⟩ (ne_of_lt hp)⟩
  intro e
  fin_cases e
  · simpa [Geometry.originalDensity,Geometry.edgeParameter] using qubit_positive ⟨ht.1,ht.2.1⟩
  · simpa [Geometry.originalDensity,Geometry.edgeParameter] using
      qubit_positive (by norm_num : (0:ℝ)<1/2 ∧ (1/2:ℝ)<1)

/-- The registered q_Q readouts are both named. Neither is silently used in
place of the other: geometric state is pair p; full state carries q as well. -/
def qQGeometric (z : Parameter) : Density (Q × Q) := Geometry.boundary z.1
def qQFull (z : Parameter) : Density (Physical × Physical) := fullState z.1 z.2
def areaEntropy (z : Parameter) : ℝ :=
  (Matrix.trace ((logicalState z.2).matrix*areaOperator z.1)).re
def bulkEntropy (z : Parameter) : ℝ := OAQEC.algebraEntropy (logicalState z.2)
def totalEntropy (z : Parameter) : ℝ := vonNeumannEntropy (qQFull z).marginalRight.matrix

theorem registered_geometric_extraction (z : Parameter) :
    (qQGeometric z).matrix=(geometryMarginal z.1 z.2).matrix := by
  rw [qQGeometric,Geometry.boundary_eq_pair,actual_geometry_extraction]

theorem registered_physical_energy (z : Parameter) :
    energy z=(Matrix.trace ((qQFull z).marginalRight.matrix*physicalMatterHamiltonian)).re := by
  exact (actual_physical_energy z.1 z.2).symm

theorem registered_area_return (z : Parameter) :
    areaEntropy z=vonNeumannEntropy (qQGeometric z).marginalRight.matrix := by
  rw [areaEntropy,area_expectation,qQGeometric,Geometry.boundary_entropy]

theorem registered_harlow_return (z : Parameter) :
    totalEntropy z=areaEntropy z+bulkEntropy z := by
  rw [totalEntropy,qQFull,actual_harlow,areaEntropy,area_expectation,
    bulkEntropy,bulk_entropy]

theorem registered_cut_area_return {z : Parameter} (hz : chart z) (hn : z.1≠1/2) :
    areaEntropy z=CutGraph.minCut Geometry.graph Geometry.terminals Geometry.region
      (Geometry.capacity z.1) := by
  rw [registered_area_return]
  exact (Geometry.actual_minCut_entropy ⟨hz.1,hz.2.1⟩ hn).symm

/-- An adapter returning the actual full q_Q entries, geometry-only q_Q,
and selected ancillary area together from one parameter pair. -/
theorem joint_readouts (z : Parameter) (i k e g : Q) :
    (qQFull z).marginalRight.matrix ⟨(),(i,e)⟩ ⟨(),(k,g)⟩=
      (qubit z.2).matrix i k*(qubit z.1).matrix e g ∧
    (qQGeometric z).marginalRight.matrix=(qubit z.1).matrix ∧
    areaOperator z.1=Matrix.diagonal (fun _ => (h (safe z.1) : ℂ)) := by
  refine ⟨fullState_reduction z.1 z.2 i k e g,?_,areaOperator_eq z.1⟩
  change partialTraceRight (Geometry.boundary z.1).matrix=_
  rw [Geometry.boundary_eq_pair]
  exact pair_reduction z.1

theorem energy_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (fun t => energy (curve z v t)) v.2 0 := by
  have hd : HasDerivAt (fun t : ℝ => z.2+t*v.2) v.2 0 := by
    simpa only [one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add z.2
  apply hd.congr_of_eventuallyEq
  filter_upwards [curve_chart hz v] with t ht
  exact energy_eq ht

theorem area_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (fun t => areaEntropy (curve z v t)) (slope z.1*v.1) 0 := by
  have hs := qubit_entropy_affine ⟨hz.1,hz.2.1⟩ v.1
  simpa [curve,areaEntropy,area_expectation,qubit_entropy] using hs

theorem bulk_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (fun t => bulkEntropy (curve z v t)) (slope z.2*v.2) 0 := by
  have hs := qubit_entropy_affine ⟨hz.2.2.1,hz.2.2.2⟩ v.2
  simpa [curve,bulkEntropy,bulk_entropy,qubit_entropy] using hs

/-- Actual physical entropy, obtained by applying the Harlow identity to the
constructed code and differentiating it; no stationarity is assumed. -/
theorem total_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (fun t => totalEntropy (curve z v t))
      (slope z.1*v.1+slope z.2*v.2) 0 := by
  simpa only [registered_harlow_return] using
    (area_hasDerivAt hz v).add (bulk_hasDerivAt hz v)

def dCapacity (v : Parameter) : Fin 2 → ℝ := ![Real.log 3*v.1,0]
def dEnergyVector (v : Parameter) : Fin 2 → ℝ := ![v.2,0]
def kappa : ℝ := -2*Real.log 3
def incidenceReadout (r : Fin 2 → ℝ) : ℝ :=
  ∑ e,CutGraph.incidence Geometry.graph Geometry.terminals Geometry.region Geometry.active e*r e

theorem incidenceReadout_eq (r : Fin 2 → ℝ) : incidenceReadout r=r 0 := by
  simp [incidenceReadout,Geometry.incidence_active,Fin.sum_univ_succ]

theorem actual_capacity_hasDerivAt (v : Parameter) :
    HasDerivAt (fun t => Geometry.capacity (curve base v t).1) (dCapacity v) 0 := by
  apply hasDerivAt_pi.mpr
  intro e
  fin_cases e
  · have ha := area_hasDerivAt base_chart v
    simpa only [areaEntropy,area_expectation,Geometry.capacity_eq,base,curve,
      Prod.fst,Matrix.cons_val_zero,h_quarter_slope,dCapacity] using ha
  · simpa [Geometry.capacity_eq,dCapacity] using hasDerivAt_const (0:ℝ) (Real.log 2)

theorem actual_graph_energy_hasDerivAt (v : Parameter) :
    HasDerivAt (fun t => graphEnergy (curve base v t)) (dEnergyVector v) 0 := by
  apply hasDerivAt_pi.mpr
  intro e
  fin_cases e
  · simpa [graphEnergy,dEnergyVector] using energy_hasDerivAt base_chart v
  · simpa [graphEnergy,dEnergyVector] using hasDerivAt_const (0:ℝ) (0:ℝ)

def tangentCoordinates (v : Parameter) : Fin 2 → ℝ := ![v.1,v.2]
def entropyResponseMatrix : Matrix Unit (Fin 2) ℝ := fun _ => ![Real.log 3,0]
def capacityResponseMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun e i => if e=0 ∧ i=0 then Real.log 3 else 0
def incidenceMatrix : Matrix Unit (Fin 2) ℝ := fun _ e =>
  CutGraph.incidence Geometry.graph Geometry.terminals Geometry.region Geometry.active e

theorem actual_entropy_response_coordinates (v : Parameter) :
    deriv (fun t => vonNeumannEntropy (qQGeometric (curve base v t)).marginalRight.matrix) 0=
      ∑ i,entropyResponseMatrix () i*tangentCoordinates v i := by
  have hh := (Geometry.actual_firstLaw
    (by norm_num : (0:ℝ)<1/4 ∧ (1/4:ℝ)<1) (by norm_num : (1/4:ℝ)≠1/2) v.1).1.deriv
  change deriv (fun t => vonNeumannEntropy (Geometry.boundary ((1/4:ℝ)+t*v.1)).marginalRight.matrix) 0 = _
  have hs : slope (1/4:ℝ)*v.1 = Real.log 3*v.1 := by rw [h_quarter_slope]
  rw [hs] at hh
  simpa [entropyResponseMatrix,tangentCoordinates,Fin.sum_univ_two] using hh

theorem actual_capacity_response_coordinates (v : Parameter) :
    deriv (fun t => Geometry.capacity (curve base v t).1) 0=
      capacityResponseMatrix *ᵥ tangentCoordinates v := by
  rw [(actual_capacity_hasDerivAt v).deriv]
  funext e
  fin_cases e <;> simp [dCapacity,capacityResponseMatrix,tangentCoordinates,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- The T5 matrices are tied above to the actual physical entropy and
original-bond derivative, then their zero-residual compatibility is derived. -/
theorem actual_M_eq_YB : entropyResponseMatrix=incidenceMatrix*capacityResponseMatrix := by
  ext a i
  cases a
  fin_cases i <;> simp [entropyResponseMatrix,incidenceMatrix,capacityResponseMatrix,
    Geometry.incidence_active,Matrix.mul_apply,Fin.sum_univ_succ]

/-- The actual region equation for the selected Harlow AREA branch. Its
left side is d(area + matter entropy), not d(S-Tr rho K_reference). -/
theorem base_region_equation (v : Parameter) :
    deriv (fun t => totalEntropy (curve base v t)) 0=
      incidenceReadout (dCapacity v)+2*Real.log 3*
        deriv (fun t => energy (curve base v t)) 0 := by
  rw [(total_hasDerivAt base_chart v).deriv,(energy_hasDerivAt base_chart v).deriv,
    incidenceReadout_eq]
  change slope (1/4:ℝ)*v.1+slope (1/10:ℝ)*v.2 = _
  rw [h_quarter_slope,h_tenth_slope]
  simp only [dCapacity,Matrix.cons_val_zero]

theorem base_stationary (v : Parameter) (hv : lawfulTangent v) :
    deriv (fun t => totalEntropy (curve base v t)) 0=0 := by
  rw [(total_hasDerivAt base_chart v).deriv]
  have hk := (kernel_exact v).mp hv
  simp only [base,h_quarter_slope,h_tenth_slope]
  rw [hk]
  ring

/-- Separation on the independently justified slice r_1=0. The unrestricted
incidence map has a kernel and is never declared injective. -/
theorem reconstruct_with_residual (r : Fin 2 → ℝ) (hregion : incidenceReadout r=0)
    (hinactive : r 1=0) : r=0 := by
  rw [incidenceReadout_eq] at hregion
  funext e
  fin_cases e <;> simp [hregion,hinactive]

theorem residual_formula (r : Fin 2 → ℝ) :
    r=![incidenceReadout r,r 1] := by
  funext e
  fin_cases e <;> simp [incidenceReadout_eq]

/-- Conditional finite law: proved region stationarity + independently fixed
inactive-edge residual reconstruct the original geometric capacity vector.
The desired vector equality/equivalence is never a record field or premise. -/
theorem stationarity_return (v : Parameter)
    (hs : deriv (fun t => totalEntropy (curve base v t)) 0=0) :
    dCapacity v=kappa • dEnergyVector v := by
  have he := base_region_equation v
  rw [hs,(energy_hasDerivAt base_chart v).deriv,incidenceReadout_eq] at he
  have hz : (fun e => dCapacity v e-kappa*dEnergyVector v e)=0 := by
    apply reconstruct_with_residual
    · rw [incidenceReadout_eq]
      simp [dCapacity,dEnergyVector,kappa] at he ⊢
      linarith
    · simp [dCapacity,dEnergyVector]
  funext e
  have hh := congrFun hz e
  change dCapacity v e=kappa*dEnergyVector v e
  simpa using sub_eq_zero.mp hh

/-- Immediate original-domain instance: every nonzero fixed-volume tangent
has the independently preregistered energy/area response, on original bonds. -/
theorem fixed_volume_actual_return (v : Parameter) (hv : lawfulTangent v) :
    dCapacity v=kappa • dEnergyVector v :=
  stationarity_return v (base_stationary v hv)

/-- Return on derivatives of the original actual graph bond entropies and
the preregistered energy map, rather than only on declared response arrays. -/
theorem original_domain_return (v : Parameter) (hv : lawfulTangent v) :
    deriv (fun t => Geometry.capacity (curve base v t).1) 0=
      kappa • deriv (fun t => graphEnergy (curve base v t)) 0 := by
  rw [(actual_capacity_hasDerivAt v).deriv,(actual_graph_energy_hasDerivAt v).deriv]
  exact fixed_volume_actual_return v hv

theorem exact_nonzero_instance :
    lawfulTangent witness ∧
    deriv (fun t => energy (curve base witness t)) 0=1 ∧
    deriv (fun t => areaEntropy (curve base witness t)) 0= -2*Real.log 3 ∧
    deriv (fun t => areaEntropy (curve base witness t)) 0≠0 ∧
    dCapacity witness=kappa • dEnergyVector witness := by
  refine ⟨witness_lawful_nonzero.1,?_,?_,?_,fixed_volume_actual_return witness witness_lawful_nonzero.1⟩
  · rw [(energy_hasDerivAt base_chart witness).deriv]; rfl
  · rw [(area_hasDerivAt base_chart witness).deriv]
    change slope (1/4:ℝ)*(-2) = _
    rw [h_quarter_slope]
    ring
  · rw [(area_hasDerivAt base_chart witness).deriv]
    simp only [base,witness,h_quarter_slope]
    exact mul_ne_zero (ne_of_gt log_three_pos) (by norm_num)

/-- Controls preserve the actual restricted scope. -/
theorem inactive_kernel_control :
    incidenceReadout (![0,1] : Fin 2 → ℝ)=0 ∧ (![0,1] : Fin 2 → ℝ)≠0 := by
  constructor
  · simp [incidenceReadout_eq]
  · intro he
    have hh := congrFun he 1
    norm_num at hh

theorem unconstrained_control :
    deriv (fun t => totalEntropy (curve base (1,0) t)) 0≠0 := by
  rw [(total_hasDerivAt base_chart (1,0)).deriv]
  change slope (1/4:ℝ)*1+slope (1/10:ℝ)*0 ≠ 0
  rw [h_quarter_slope,h_tenth_slope]
  simpa only [mul_one,mul_zero,add_zero] using ne_of_gt log_three_pos

theorem wrong_volume_control :
    deriv (fun t => totalEntropy (curve base (1,-1) t)) 0≠0 := by
  rw [(total_hasDerivAt base_chart (1,-1)).deriv]
  simp only [base,h_quarter_slope,h_tenth_slope]
  nlinarith [log_three_pos]

theorem false_base_control :
    deriv (fun t => totalEntropy (curve (1/4,1/4) witness t)) 0≠0 := by
  have hz : chart (1/4,1/4) := by norm_num [chart]
  rw [(total_hasDerivAt hz witness).deriv]
  simp only [witness,h_quarter_slope]
  nlinarith [log_three_pos]

theorem wrong_coefficient_control (k : ℝ) (hk : k≠kappa) :
    dCapacity witness≠k • dEnergyVector witness := by
  intro he
  have hh := congrFun he 0
  apply hk
  simpa [dCapacity,dEnergyVector,witness,kappa,mul_comm] using hh.symm

theorem flat_response_control :
    HasDerivAt (fun t => h (1/2+t)) 0 0 := by
  have hd : HasDerivAt h (slope (1/2)) ((1/2:ℝ)+0) := by
    simpa using h_hasDerivAt (by norm_num : (0:ℝ)<1/2 ∧ (1/2:ℝ)<1)
  have hh := hd.comp 0
    ((hasDerivAt_const (0:ℝ) (1/2:ℝ)).add (hasDerivAt_id (0:ℝ)))
  simpa only [Function.comp_def,Pi.add_apply,zero_add,h_half_slope,mul_one] using hh

theorem cut_tie_control :
    FiniteCuts.cost (CutGraph.incidence Geometry.graph Geometry.terminals Geometry.region Geometry.active)
      (Geometry.capacity (1/2))=
    FiniteCuts.cost (CutGraph.incidence Geometry.graph Geometry.terminals Geometry.region Geometry.competitor)
      (Geometry.capacity (1/2)) := by
  rw [Geometry.cost_classify,Geometry.cost_classify,Geometry.capacity_eq]
  norm_num [Geometry.active,Geometry.competitor,Geometry.pathCut,safe,h_half]

end SixBirdsQGGR.D3CountingMatter

/-! SOURCE ONLY. The ordinary modular identity holds at this very same
faithful full reference on every normalized affine matrix tangent. It imposes
no volume constraint. This is a control, not the selected AREA variational law. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.D3CountingMatter

def fullReference : EntropyVariation.SelfAdjointMatrix Physical :=
  ModularCut.densitySelfAdjoint (fullState (1/4) (1/10)).marginalRight
def affineFull (H : EntropyVariation.SelfAdjointMatrix Physical) (t : ℝ) :
    EntropyVariation.SelfAdjointMatrix Physical := fullReference+t • H
def referenceExpectation (H : EntropyVariation.SelfAdjointMatrix Physical) (t : ℝ) : ℝ :=
  (Matrix.trace ((affineFull H t : CMatrix Physical Physical)*referenceModular (1/4) (1/10))).re

theorem actual_reference_positive : (fullReference : CMatrix Physical Physical).PosDef :=
  full_reduced_positive (by norm_num) (by norm_num)

theorem actual_reference_trace : Matrix.trace (fullReference : CMatrix Physical Physical)=1 :=
  (fullState (1/4) (1/10)).marginalRight.trace_one

/-- All normalized Hermitian tangents at the constructed actual full reference
give lawful local densities and the modular tautology. The theorem quantifies
over H with no volume, geometry-response or stationarity restriction. -/
theorem actual_modular_tautology
    (H : EntropyVariation.SelfAdjointMatrix Physical)
    (hH : Matrix.trace (H : CMatrix Physical Physical)=0) :
    (∀ᶠ t in 𝓝 (0:ℝ),∃ ρ : Density Physical,
      ρ.matrix=(affineFull H t : CMatrix Physical Physical) ∧ ρ.matrix.PosDef) ∧
    HasDerivAt (fun t => vonNeumannEntropy (affineFull H t : CMatrix Physical Physical)-
      referenceExpectation H t) 0 0 := by
  refine ⟨?_,?_⟩
  · exact EntropyVariation.affine_admissible fullReference H actual_reference_positive actual_reference_trace hH
  · have hs := EntropyVariation.affine_entropy_hasDerivAt fullReference H
      actual_reference_positive actual_reference_trace hH
    let d : ℝ := (Matrix.trace ((H : CMatrix Physical Physical)*referenceModular (1/4) (1/10))).re
    have he : HasDerivAt (referenceExpectation H) d 0 := by
      have hh := (hasDerivAt_const (0:ℝ) (referenceExpectation H 0)).add
        ((hasDerivAt_id (0:ℝ)).mul_const d)
      convert hh using 1
      · funext t
        simp [referenceExpectation,affineFull,d,Matrix.add_mul,Matrix.smul_mul,
          Matrix.trace_add,Matrix.trace_smul]
      · simp
    have hh := hs.sub he
    simpa [affineFull,d,fullReference,ModularCut.densitySelfAdjoint,referenceModular] using hh

end SixBirdsQGGR.D3CountingMatter

/-! Revision 2 SOURCE ONLY. Literal actual three-term T5.B derivative and
physical selected-area lift. The original four modules and their 57 roots
are retained byte-for-byte. No derivative, trace-zero tangent or area bridge
is supplied as a premise. This file has not been compiled. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.D3CountingMatter

/-- Finite coordinate assembly into the actual self-adjoint matrix norm.
The real-part map is a projection onto the self-adjoint subspace. This avoids
silently identifying the coordinate sup norm with the operator matrix norm. -/
def logicalAssembly : (Logical × Logical → ℂ) →L[ℝ]
    EntropyVariation.SelfAdjointMatrix Logical := LinearMap.toContinuousLinearMap {
  toFun := fun f => realPart (fun i j => f (i,j) : CMatrix Logical Logical)
  map_add' := by
    intro f g
    exact (realPart : CMatrix Logical Logical →ₗ[ℝ]
      EntropyVariation.SelfAdjointMatrix Logical).map_add _ _
  map_smul' := by
    intro r f
    exact (realPart : CMatrix Logical Logical →ₗ[ℝ]
      EntropyVariation.SelfAdjointMatrix Logical).map_smul r _ }

theorem logicalAssembly_actual (q : ℝ) :
    logicalAssembly (fun ij => (logicalState q).matrix ij.1 ij.2)=
      ModularCut.densitySelfAdjoint (logicalState q) := by
  change realPart ((logicalState q).matrix)=ModularCut.densitySelfAdjoint (logicalState q)
  exact selfAdjoint.realPart_coe (x := ModularCut.densitySelfAdjoint (logicalState q))

def logicalCurve (z v : Parameter) (t : ℝ) : EntropyVariation.SelfAdjointMatrix Logical :=
  ModularCut.densitySelfAdjoint (logicalState (curve z v t).2)

theorem logicalCurve_differentiableAt {z : Parameter} (hz : chart z) (v : Parameter) :
    DifferentiableAt ℝ (logicalCurve z v) 0 := by
  let coordinates : ℝ → Logical × Logical → ℂ :=
    fun t ij => (logicalState (curve z v t).2).matrix ij.1 ij.2
  have hq : DifferentiableAt ℝ (fun t => (curve z v t).2) 0 := by
    dsimp [curve]
    fun_prop
  have hc : DifferentiableAt ℝ coordinates 0 := by
    apply differentiableAt_pi.mpr
    intro ij
    have he : DifferentiableAt ℝ (fun q => (logicalState q).matrix ij.1 ij.2)
        (curve z v 0).2 := by
      simpa [curve] using logical_entry_differentiableAt ⟨hz.2.2.1,hz.2.2.2⟩ ij.1 ij.2
    exact he.comp 0 hq
  have hh := logicalAssembly.differentiableAt.comp 0 hc
  simpa only [Function.comp_def,coordinates,logicalAssembly_actual,logicalCurve] using hh

/-- Actual derivative of the actual logical curve; differentiation is proved
above before this value is consumed as a tangent. -/
def logicalTangent (z v : Parameter) : EntropyVariation.SelfAdjointMatrix Logical :=
  deriv (logicalCurve z v) 0

theorem logicalCurve_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (logicalCurve z v) (logicalTangent z v) 0 :=
  (logicalCurve_differentiableAt hz v).hasDerivAt

theorem logicalTangent_trace_zero {z : Parameter} (hz : chart z) (v : Parameter) :
    Matrix.trace (logicalTangent z v : CMatrix Logical Logical)=0 := by
  let traceMap : CMatrix Logical Logical →L[ℝ] ℂ :=
    (Matrix.traceLinearMap Logical ℝ ℂ).toContinuousLinearMap
  have hm := (EntropyVariation.selfAdjointCoe (ι := Logical)).hasFDerivAt.comp_hasDerivAt 0
    (logicalCurve_hasDerivAt hz v)
  have ht := traceMap.hasFDerivAt.comp_hasDerivAt 0 hm
  have hn : HasDerivAt (fun t => Matrix.trace
      (logicalCurve z v t : CMatrix Logical Logical)) (0:ℂ) 0 := by
    apply (hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => (logicalState (curve z v t).2).trace_one)
  have he := ht.unique hn
  simpa [traceMap,EntropyVariation.selfAdjointCoe] using he

def areaTangent (z v : Parameter) : CMatrix Logical Logical :=
  Matrix.diagonal (fun _ => (slope z.1*v.1 : ℂ))

theorem areaTangent_eq_central (z v : Parameter) :
    areaTangent z v=OAQEC.centralDiagonal
      (A := fun _ : Unit => Q) (B := fun _ : Unit => Q) (fun _ => slope z.1*v.1) := by
  ext i j
  by_cases he : i=j <;>
    simp [areaTangent,OAQEC.centralDiagonal,Matrix.diagonal_apply,he,Complex.ofReal_mul]

theorem ancillaryEntropy_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) (a : Unit) :
    HasDerivAt (fun t => vonNeumannEntropy
      (OAQEC.edgeDensity (edgeKet (curve z v t).1) (edgeKet_norm (curve z v t).1) a).matrix)
      (slope z.1*v.1) 0 := by
  cases a
  simpa only [actual_edge_reduction,curve,qubit_entropy] using
    qubit_entropy_affine ⟨hz.1,hz.2.1⟩ v.1

theorem actual_areaOperator_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (fun t => areaOperator (curve z v t).1) (areaTangent z v) 0 := by
  have hh := OAQEC.area_hasDerivAt
    (A := fun _ : Unit => Q) (B := fun _ : Unit => Q)
    (fun t => edgeKet (curve z v t).1) (fun t => edgeKet_norm (curve z v t).1)
    (fun _ => slope z.1*v.1) 0 (ancillaryEntropy_hasDerivAt hz v)
  simpa only [areaOperator,areaTangent_eq_central] using hh

theorem actual_logicalMarginal_positive {z : Parameter} (hz : chart z) (v : Parameter) :
    ∀ a : Unit, (OAQEC.logicalMarginal (logicalState (curve z v 0).2).matrix a).PosDef := by
  intro a
  cases a
  rw [actual_logical_reduction]
  simpa [curve] using qubit_positive ⟨hz.2.2.1,hz.2.2.2⟩

/-- Identify the source's actual matrix bulk slope by uniqueness, using the
already-derived derivative of this same logical algebra entropy. -/
theorem actual_matrix_bulkSlope_eq {z : Parameter} (hz : chart z) (v : Parameter) :
    OAQEC.bulkSlope (logicalState z.2) (logicalTangent z v)=slope z.2*v.2 := by
  have hh := OAQEC.algebraEntropy_hasDerivAt
    (fun t => logicalState (curve z v t).2) (logicalTangent z v) 0
    (logicalCurve_hasDerivAt hz v) (actual_logicalMarginal_positive hz v)
  have hs := bulk_hasDerivAt hz v
  have he := hh.unique hs
  simpa [curve,bulkEntropy] using he

/-- Literal full T5.B variation, instantiated through the actual general
Harlow derivative theorem. All three terms are retained as trace/bulk terms. -/
theorem actual_harlow_threeTerm_hasDerivAt {z : Parameter} (hz : chart z) (v : Parameter) :
    HasDerivAt (fun t => totalEntropy (curve z v t))
      ((Matrix.trace ((logicalTangent z v : CMatrix Logical Logical)*areaOperator z.1)).re+
        (Matrix.trace ((logicalState z.2).matrix*areaTangent z v)).re+slope z.2*v.2) 0 := by
  have hh := OAQEC.harlow_hasDerivAt
    (fun t => edgeKet (curve z v t).1) (fun t => edgeKet_norm (curve z v t).1)
    (fun t => logicalState (curve z v t).2) (logicalTangent z v)
    (fun _ : Unit => slope z.1*v.1) 0 (logicalCurve_hasDerivAt hz v)
    (actual_logicalMarginal_positive hz v) (ancillaryEntropy_hasDerivAt hz v)
  have hb : OAQEC.bulkSlope (logicalState (curve z v 0).2) (logicalTangent z v) = slope z.2*v.2 := by
    simpa only [curve,zero_mul,add_zero] using actual_matrix_bulkSlope_eq hz v
  rw [hb,← areaTangent_eq_central] at hh
  change HasDerivAt (fun t => totalEntropy (curve z v t))
    ((Matrix.trace ((logicalTangent z v : CMatrix Logical Logical)*areaOperator (curve z v 0).1)).re+
      (Matrix.trace ((logicalState (curve z v 0).2).matrix*areaTangent z v)).re+slope z.2*v.2) 0 at hh
  simpa only [curve,zero_mul,add_zero] using hh

theorem actual_harlow_stateTerm_zero {z : Parameter} (hz : chart z) (v : Parameter) :
    (Matrix.trace ((logicalTangent z v : CMatrix Logical Logical)*areaOperator z.1)).re=0 :=
  area_state_term z.1 _ (logicalTangent_trace_zero hz v)

theorem actual_harlow_areaTerm_eq (z v : Parameter) :
    (Matrix.trace ((logicalState z.2).matrix*areaTangent z v)).re=slope z.1*v.1 := by
  have he : Matrix.trace ((logicalState z.2).matrix*areaTangent z v)=
      Matrix.trace (logicalState z.2).matrix*(slope z.1*v.1 : ℂ) := by
    simp only [areaTangent,Matrix.trace,Matrix.mul_diagonal,Matrix.diag_apply,
      Finset.sum_mul]
  rw [he,(logicalState z.2).trace_one,one_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- A single exported literal three-term bridge together with the actual
values of the first two terms. It quantifies over every chart point and every
parameter tangent, retaining the scope of the earlier full entropy derivative. -/
theorem actual_full_threeTerm_return {z : Parameter} (hz : chart z) (v : Parameter) :
    deriv (fun t => totalEntropy (curve z v t)) 0=
      (Matrix.trace ((logicalTangent z v : CMatrix Logical Logical)*areaOperator z.1)).re+
      (Matrix.trace ((logicalState z.2).matrix*areaTangent z v)).re+slope z.2*v.2 ∧
    (Matrix.trace ((logicalTangent z v : CMatrix Logical Logical)*areaOperator z.1)).re=0 ∧
    (Matrix.trace ((logicalState z.2).matrix*areaTangent z v)).re=slope z.1*v.1 :=
  ⟨(actual_harlow_threeTerm_hasDerivAt hz v).deriv,
    actual_harlow_stateTerm_zero hz v,actual_harlow_areaTerm_eq z v⟩

/-- Explicit source adapter requested for the selected physical area control.
This is a proposed proof, not a fresh kernel result. -/
theorem actual_physical_area_lift (p : ℝ) :
    (physicalArea p ⊗ₖ (1 : CMatrix Physical Physical))*
      OAQEC.encoding (edgeKet p) (A := fun _ : Unit => Q) (B := fun _ : Unit => Q)=
    OAQEC.encoding (edgeKet p)*areaOperator p := by
  have hp : physicalArea p=(h (safe p) : ℂ) • (1 : CMatrix Physical Physical) := by
    ext i j
    by_cases he : i=j <;> simp [physicalArea,Matrix.diagonal_apply,Matrix.one_apply,he]
  have hl : areaOperator p=(h (safe p) : ℂ) • (1 : CMatrix Logical Logical) := by
    rw [areaOperator_eq]
    ext i j
    by_cases he : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,he]
  rw [hp,hl,Matrix.smul_kronecker,Matrix.one_kronecker_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

end SixBirdsQGGR.D3CountingMatter
#check SixBirdsQGGR.D3CountingMatter.bond_gram
#print axioms SixBirdsQGGR.D3CountingMatter.bond_gram
#check SixBirdsQGGR.D3CountingMatter.pair_reduction
#print axioms SixBirdsQGGR.D3CountingMatter.pair_reduction
#check SixBirdsQGGR.D3CountingMatter.qubit_entropy_affine
#print axioms SixBirdsQGGR.D3CountingMatter.qubit_entropy_affine
#check SixBirdsQGGR.D3CountingMatter.full_entry_differentiableAt
#print axioms SixBirdsQGGR.D3CountingMatter.full_entry_differentiableAt
#check SixBirdsQGGR.D3CountingMatter.actual_encoding_isometry
#print axioms SixBirdsQGGR.D3CountingMatter.actual_encoding_isometry
#check SixBirdsQGGR.D3CountingMatter.actual_left_recovery
#print axioms SixBirdsQGGR.D3CountingMatter.actual_left_recovery
#check SixBirdsQGGR.D3CountingMatter.actual_right_recovery
#print axioms SixBirdsQGGR.D3CountingMatter.actual_right_recovery
#check SixBirdsQGGR.D3CountingMatter.actual_geometry_extraction
#print axioms SixBirdsQGGR.D3CountingMatter.actual_geometry_extraction
#check SixBirdsQGGR.D3CountingMatter.fullState_reduction
#print axioms SixBirdsQGGR.D3CountingMatter.fullState_reduction
#check SixBirdsQGGR.D3CountingMatter.actual_harlow
#print axioms SixBirdsQGGR.D3CountingMatter.actual_harlow
#check SixBirdsQGGR.D3CountingMatter.areaOperator_eq
#print axioms SixBirdsQGGR.D3CountingMatter.areaOperator_eq
#check SixBirdsQGGR.D3CountingMatter.area_state_term
#print axioms SixBirdsQGGR.D3CountingMatter.area_state_term
#check SixBirdsQGGR.D3CountingMatter.actual_physical_energy
#print axioms SixBirdsQGGR.D3CountingMatter.actual_physical_energy
#check SixBirdsQGGR.D3CountingMatter.Geometry.original_gram
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.original_gram
#check SixBirdsQGGR.D3CountingMatter.Geometry.original_network_contraction
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.original_network_contraction
#check SixBirdsQGGR.D3CountingMatter.Geometry.cut_tensor_eq
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.cut_tensor_eq
#check SixBirdsQGGR.D3CountingMatter.Geometry.wedge_isometry
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.wedge_isometry
#check SixBirdsQGGR.D3CountingMatter.Geometry.family_certified
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.family_certified
#check SixBirdsQGGR.D3CountingMatter.Geometry.capacity_eq
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.capacity_eq
#check SixBirdsQGGR.D3CountingMatter.Geometry.actual_gap
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.actual_gap
#check SixBirdsQGGR.D3CountingMatter.Geometry.actual_minCut_entropy
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.actual_minCut_entropy
#check SixBirdsQGGR.D3CountingMatter.Geometry.actual_firstLaw
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.actual_firstLaw
#check SixBirdsQGGR.D3CountingMatter.Geometry.base_original_margin
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.base_original_margin
#check SixBirdsQGGR.D3CountingMatter.atomMass_positive
#print axioms SixBirdsQGGR.D3CountingMatter.atomMass_positive
#check SixBirdsQGGR.D3CountingMatter.measure_total
#print axioms SixBirdsQGGR.D3CountingMatter.measure_total
#check SixBirdsQGGR.D3CountingMatter.kernel_exact
#print axioms SixBirdsQGGR.D3CountingMatter.kernel_exact
#check SixBirdsQGGR.D3CountingMatter.witness_lawful_nonzero
#print axioms SixBirdsQGGR.D3CountingMatter.witness_lawful_nonzero
#check SixBirdsQGGR.D3CountingMatter.lawful_curve_volume
#print axioms SixBirdsQGGR.D3CountingMatter.lawful_curve_volume
#check SixBirdsQGGR.D3CountingMatter.base_certification_neighborhood
#print axioms SixBirdsQGGR.D3CountingMatter.base_certification_neighborhood
#check SixBirdsQGGR.D3CountingMatter.registered_geometric_extraction
#print axioms SixBirdsQGGR.D3CountingMatter.registered_geometric_extraction
#check SixBirdsQGGR.D3CountingMatter.registered_physical_energy
#print axioms SixBirdsQGGR.D3CountingMatter.registered_physical_energy
#check SixBirdsQGGR.D3CountingMatter.registered_cut_area_return
#print axioms SixBirdsQGGR.D3CountingMatter.registered_cut_area_return
#check SixBirdsQGGR.D3CountingMatter.joint_readouts
#print axioms SixBirdsQGGR.D3CountingMatter.joint_readouts
#check SixBirdsQGGR.D3CountingMatter.actual_capacity_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.actual_capacity_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.actual_graph_energy_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.actual_graph_energy_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.actual_entropy_response_coordinates
#print axioms SixBirdsQGGR.D3CountingMatter.actual_entropy_response_coordinates
#check SixBirdsQGGR.D3CountingMatter.actual_capacity_response_coordinates
#print axioms SixBirdsQGGR.D3CountingMatter.actual_capacity_response_coordinates
#check SixBirdsQGGR.D3CountingMatter.actual_M_eq_YB
#print axioms SixBirdsQGGR.D3CountingMatter.actual_M_eq_YB
#check SixBirdsQGGR.D3CountingMatter.base_region_equation
#print axioms SixBirdsQGGR.D3CountingMatter.base_region_equation
#check SixBirdsQGGR.D3CountingMatter.base_stationary
#print axioms SixBirdsQGGR.D3CountingMatter.base_stationary
#check SixBirdsQGGR.D3CountingMatter.residual_formula
#print axioms SixBirdsQGGR.D3CountingMatter.residual_formula
#check SixBirdsQGGR.D3CountingMatter.reconstruct_with_residual
#print axioms SixBirdsQGGR.D3CountingMatter.reconstruct_with_residual
#check SixBirdsQGGR.D3CountingMatter.stationarity_return
#print axioms SixBirdsQGGR.D3CountingMatter.stationarity_return
#check SixBirdsQGGR.D3CountingMatter.original_domain_return
#print axioms SixBirdsQGGR.D3CountingMatter.original_domain_return
#check SixBirdsQGGR.D3CountingMatter.exact_nonzero_instance
#print axioms SixBirdsQGGR.D3CountingMatter.exact_nonzero_instance
#check SixBirdsQGGR.D3CountingMatter.nonflat_base_margins
#print axioms SixBirdsQGGR.D3CountingMatter.nonflat_base_margins
#check SixBirdsQGGR.D3CountingMatter.full_base_eigenvalue_margin
#print axioms SixBirdsQGGR.D3CountingMatter.full_base_eigenvalue_margin
#check SixBirdsQGGR.D3CountingMatter.inactive_kernel_control
#print axioms SixBirdsQGGR.D3CountingMatter.inactive_kernel_control
#check SixBirdsQGGR.D3CountingMatter.unconstrained_control
#print axioms SixBirdsQGGR.D3CountingMatter.unconstrained_control
#check SixBirdsQGGR.D3CountingMatter.wrong_volume_control
#print axioms SixBirdsQGGR.D3CountingMatter.wrong_volume_control
#check SixBirdsQGGR.D3CountingMatter.false_base_control
#print axioms SixBirdsQGGR.D3CountingMatter.false_base_control
#check SixBirdsQGGR.D3CountingMatter.wrong_coefficient_control
#print axioms SixBirdsQGGR.D3CountingMatter.wrong_coefficient_control
#check SixBirdsQGGR.D3CountingMatter.flat_response_control
#print axioms SixBirdsQGGR.D3CountingMatter.flat_response_control
#check SixBirdsQGGR.D3CountingMatter.cut_tie_control
#print axioms SixBirdsQGGR.D3CountingMatter.cut_tie_control
#check SixBirdsQGGR.D3CountingMatter.actual_modular_matter_gap
#print axioms SixBirdsQGGR.D3CountingMatter.actual_modular_matter_gap
#check SixBirdsQGGR.D3CountingMatter.selected_area_not_modular
#print axioms SixBirdsQGGR.D3CountingMatter.selected_area_not_modular
#check SixBirdsQGGR.D3CountingMatter.actual_modular_tautology
#print axioms SixBirdsQGGR.D3CountingMatter.actual_modular_tautology

/-! Unexecuted revision2 type/axiom requests. These append to the original
57 ordered roots, all of which remain required; no receipt is claimed. -/
#check SixBirdsQGGR.D3CountingMatter.logicalAssembly_actual
#print axioms SixBirdsQGGR.D3CountingMatter.logicalAssembly_actual
#check SixBirdsQGGR.D3CountingMatter.logicalCurve_differentiableAt
#print axioms SixBirdsQGGR.D3CountingMatter.logicalCurve_differentiableAt
#check SixBirdsQGGR.D3CountingMatter.logicalCurve_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.logicalCurve_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.logicalTangent_trace_zero
#print axioms SixBirdsQGGR.D3CountingMatter.logicalTangent_trace_zero
#check SixBirdsQGGR.D3CountingMatter.areaTangent_eq_central
#print axioms SixBirdsQGGR.D3CountingMatter.areaTangent_eq_central
#check SixBirdsQGGR.D3CountingMatter.ancillaryEntropy_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.ancillaryEntropy_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.actual_areaOperator_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.actual_areaOperator_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.actual_logicalMarginal_positive
#print axioms SixBirdsQGGR.D3CountingMatter.actual_logicalMarginal_positive
#check SixBirdsQGGR.D3CountingMatter.actual_matrix_bulkSlope_eq
#print axioms SixBirdsQGGR.D3CountingMatter.actual_matrix_bulkSlope_eq
#check SixBirdsQGGR.D3CountingMatter.actual_harlow_threeTerm_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.actual_harlow_threeTerm_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.actual_harlow_stateTerm_zero
#print axioms SixBirdsQGGR.D3CountingMatter.actual_harlow_stateTerm_zero
#check SixBirdsQGGR.D3CountingMatter.actual_harlow_areaTerm_eq
#print axioms SixBirdsQGGR.D3CountingMatter.actual_harlow_areaTerm_eq
#check SixBirdsQGGR.D3CountingMatter.actual_full_threeTerm_return
#print axioms SixBirdsQGGR.D3CountingMatter.actual_full_threeTerm_return
#check SixBirdsQGGR.D3CountingMatter.actual_physical_area_lift
#print axioms SixBirdsQGGR.D3CountingMatter.actual_physical_area_lift
#check SixBirdsQGGR.D3CountingMatter.Q
#print axioms SixBirdsQGGR.D3CountingMatter.Q
#check SixBirdsQGGR.D3CountingMatter.safe
#print axioms SixBirdsQGGR.D3CountingMatter.safe
#check SixBirdsQGGR.D3CountingMatter.safe_bounds
#print axioms SixBirdsQGGR.D3CountingMatter.safe_bounds
#check SixBirdsQGGR.D3CountingMatter.safe_eq
#print axioms SixBirdsQGGR.D3CountingMatter.safe_eq
#check SixBirdsQGGR.D3CountingMatter.weight
#print axioms SixBirdsQGGR.D3CountingMatter.weight
#check SixBirdsQGGR.D3CountingMatter.weight_nonneg
#print axioms SixBirdsQGGR.D3CountingMatter.weight_nonneg
#check SixBirdsQGGR.D3CountingMatter.weight_sum
#print axioms SixBirdsQGGR.D3CountingMatter.weight_sum
#check SixBirdsQGGR.D3CountingMatter.qubit
#print axioms SixBirdsQGGR.D3CountingMatter.qubit
#check SixBirdsQGGR.D3CountingMatter.bond
#print axioms SixBirdsQGGR.D3CountingMatter.bond
#check SixBirdsQGGR.D3CountingMatter.schmidt
#print axioms SixBirdsQGGR.D3CountingMatter.schmidt
#check SixBirdsQGGR.D3CountingMatter.schmidt_norm
#print axioms SixBirdsQGGR.D3CountingMatter.schmidt_norm
#check SixBirdsQGGR.D3CountingMatter.pair
#print axioms SixBirdsQGGR.D3CountingMatter.pair
#check SixBirdsQGGR.D3CountingMatter.h
#print axioms SixBirdsQGGR.D3CountingMatter.h
#check SixBirdsQGGR.D3CountingMatter.slope
#print axioms SixBirdsQGGR.D3CountingMatter.slope
#check SixBirdsQGGR.D3CountingMatter.qubit_entropy
#print axioms SixBirdsQGGR.D3CountingMatter.qubit_entropy
#check SixBirdsQGGR.D3CountingMatter.pair_entropy
#print axioms SixBirdsQGGR.D3CountingMatter.pair_entropy
#check SixBirdsQGGR.D3CountingMatter.qubit_positive
#print axioms SixBirdsQGGR.D3CountingMatter.qubit_positive
#check SixBirdsQGGR.D3CountingMatter.weight_positive
#print axioms SixBirdsQGGR.D3CountingMatter.weight_positive
#check SixBirdsQGGR.D3CountingMatter.safe_eventually
#print axioms SixBirdsQGGR.D3CountingMatter.safe_eventually
#check SixBirdsQGGR.D3CountingMatter.safe_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.safe_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.weight_differentiableAt
#print axioms SixBirdsQGGR.D3CountingMatter.weight_differentiableAt
#check SixBirdsQGGR.D3CountingMatter.bond_entry_differentiableAt
#print axioms SixBirdsQGGR.D3CountingMatter.bond_entry_differentiableAt
#check SixBirdsQGGR.D3CountingMatter.h_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.h_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.qubit_entropy_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.qubit_entropy_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.h_quarter_slope
#print axioms SixBirdsQGGR.D3CountingMatter.h_quarter_slope
#check SixBirdsQGGR.D3CountingMatter.h_tenth_slope
#print axioms SixBirdsQGGR.D3CountingMatter.h_tenth_slope
#check SixBirdsQGGR.D3CountingMatter.h_half_slope
#print axioms SixBirdsQGGR.D3CountingMatter.h_half_slope
#check SixBirdsQGGR.D3CountingMatter.h_half
#print axioms SixBirdsQGGR.D3CountingMatter.h_half
#check SixBirdsQGGR.D3CountingMatter.h_lt_log_two
#print axioms SixBirdsQGGR.D3CountingMatter.h_lt_log_two
#check SixBirdsQGGR.D3CountingMatter.log_three_pos
#print axioms SixBirdsQGGR.D3CountingMatter.log_three_pos
#check SixBirdsQGGR.D3CountingMatter.matterHamiltonian
#print axioms SixBirdsQGGR.D3CountingMatter.matterHamiltonian
#check SixBirdsQGGR.D3CountingMatter.matterEnergy
#print axioms SixBirdsQGGR.D3CountingMatter.matterEnergy
#check SixBirdsQGGR.D3CountingMatter.matterEnergy_eq
#print axioms SixBirdsQGGR.D3CountingMatter.matterEnergy_eq
#check SixBirdsQGGR.D3CountingMatter.Logical
#print axioms SixBirdsQGGR.D3CountingMatter.Logical
#check SixBirdsQGGR.D3CountingMatter.Physical
#print axioms SixBirdsQGGR.D3CountingMatter.Physical
#check SixBirdsQGGR.D3CountingMatter.edgeKet
#print axioms SixBirdsQGGR.D3CountingMatter.edgeKet
#check SixBirdsQGGR.D3CountingMatter.edgeKet_norm
#print axioms SixBirdsQGGR.D3CountingMatter.edgeKet_norm
#check SixBirdsQGGR.D3CountingMatter.logicalState
#print axioms SixBirdsQGGR.D3CountingMatter.logicalState
#check SixBirdsQGGR.D3CountingMatter.fullState
#print axioms SixBirdsQGGR.D3CountingMatter.fullState
#check SixBirdsQGGR.D3CountingMatter.areaOperator
#print axioms SixBirdsQGGR.D3CountingMatter.areaOperator
#check SixBirdsQGGR.D3CountingMatter.actual_edge_reduction
#print axioms SixBirdsQGGR.D3CountingMatter.actual_edge_reduction
#check SixBirdsQGGR.D3CountingMatter.actual_logical_reduction
#print axioms SixBirdsQGGR.D3CountingMatter.actual_logical_reduction
#check SixBirdsQGGR.D3CountingMatter.logical_entry_differentiableAt
#print axioms SixBirdsQGGR.D3CountingMatter.logical_entry_differentiableAt
#check SixBirdsQGGR.D3CountingMatter.regroup
#print axioms SixBirdsQGGR.D3CountingMatter.regroup
#check SixBirdsQGGR.D3CountingMatter.geometryMarginal
#print axioms SixBirdsQGGR.D3CountingMatter.geometryMarginal
#check SixBirdsQGGR.D3CountingMatter.area_expectation
#print axioms SixBirdsQGGR.D3CountingMatter.area_expectation
#check SixBirdsQGGR.D3CountingMatter.bulk_entropy
#print axioms SixBirdsQGGR.D3CountingMatter.bulk_entropy
#check SixBirdsQGGR.D3CountingMatter.area_scalar
#print axioms SixBirdsQGGR.D3CountingMatter.area_scalar
#check SixBirdsQGGR.D3CountingMatter.fullState_diagonal
#print axioms SixBirdsQGGR.D3CountingMatter.fullState_diagonal
#check SixBirdsQGGR.D3CountingMatter.physicalMatterHamiltonian
#print axioms SixBirdsQGGR.D3CountingMatter.physicalMatterHamiltonian
#check SixBirdsQGGR.D3CountingMatter.referenceModular
#print axioms SixBirdsQGGR.D3CountingMatter.referenceModular
#check SixBirdsQGGR.D3CountingMatter.physicalArea
#print axioms SixBirdsQGGR.D3CountingMatter.physicalArea
#check SixBirdsQGGR.D3CountingMatter.referenceModular_diagonal
#print axioms SixBirdsQGGR.D3CountingMatter.referenceModular_diagonal
#check SixBirdsQGGR.D3CountingMatter.full_reduced_positive
#print axioms SixBirdsQGGR.D3CountingMatter.full_reduced_positive
#check SixBirdsQGGR.D3CountingMatter.Geometry.graph
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.graph
#check SixBirdsQGGR.D3CountingMatter.Geometry.terminals
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.terminals
#check SixBirdsQGGR.D3CountingMatter.Geometry.region
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.region
#check SixBirdsQGGR.D3CountingMatter.Geometry.pathCut
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.pathCut
#check SixBirdsQGGR.D3CountingMatter.Geometry.active
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.active
#check SixBirdsQGGR.D3CountingMatter.Geometry.competitor
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.competitor
#check SixBirdsQGGR.D3CountingMatter.Geometry.cut_classify
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.cut_classify
#check SixBirdsQGGR.D3CountingMatter.Geometry.incidence_active
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.incidence_active
#check SixBirdsQGGR.D3CountingMatter.Geometry.incidence_competitor
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.incidence_competitor
#check SixBirdsQGGR.D3CountingMatter.Geometry.cost_classify
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.cost_classify
#check SixBirdsQGGR.D3CountingMatter.Geometry.row_chamber
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.row_chamber
#check SixBirdsQGGR.D3CountingMatter.Geometry.actual_minCut
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.actual_minCut
#check SixBirdsQGGR.D3CountingMatter.Geometry.Crossing
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.Crossing
#check SixBirdsQGGR.D3CountingMatter.Geometry.zeroEdge
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.zeroEdge
#check SixBirdsQGGR.D3CountingMatter.Geometry.crossing_val_zero
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.crossing_val_zero
#check SixBirdsQGGR.D3CountingMatter.Geometry.instUniqueCrossing
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.instUniqueCrossing
#check SixBirdsQGGR.D3CountingMatter.Geometry.BondSpace
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.BondSpace
#check SixBirdsQGGR.D3CountingMatter.Geometry.placement
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.placement
#check SixBirdsQGGR.D3CountingMatter.Geometry.placement_injective
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.placement_injective
#check SixBirdsQGGR.D3CountingMatter.Geometry.placementEquiv
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.placementEquiv
#check SixBirdsQGGR.D3CountingMatter.Geometry.wedge
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.wedge
#check SixBirdsQGGR.D3CountingMatter.Geometry.edgeParameter
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.edgeParameter
#check SixBirdsQGGR.D3CountingMatter.Geometry.originalBond
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.originalBond
#check SixBirdsQGGR.D3CountingMatter.Geometry.originalDensity
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.originalDensity
#check SixBirdsQGGR.D3CountingMatter.Geometry.capacity
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.capacity
#check SixBirdsQGGR.D3CountingMatter.Geometry.boundary
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.boundary
#check SixBirdsQGGR.D3CountingMatter.Geometry.boundary_eq_pair
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.boundary_eq_pair
#check SixBirdsQGGR.D3CountingMatter.Geometry.family
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.family
#check SixBirdsQGGR.D3CountingMatter.Geometry.family_capacity
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.family_capacity
#check SixBirdsQGGR.D3CountingMatter.Geometry.internalTensor
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.internalTensor
#check SixBirdsQGGR.D3CountingMatter.Geometry.flat_contraction
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.flat_contraction
#check SixBirdsQGGR.D3CountingMatter.Geometry.physical_chamber
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.physical_chamber
#check SixBirdsQGGR.D3CountingMatter.Geometry.boundary_entropy
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.boundary_entropy
#check SixBirdsQGGR.D3CountingMatter.Geometry.inactive_edge_constant
#print axioms SixBirdsQGGR.D3CountingMatter.Geometry.inactive_edge_constant
#check SixBirdsQGGR.D3CountingMatter.Parameter
#print axioms SixBirdsQGGR.D3CountingMatter.Parameter
#check SixBirdsQGGR.D3CountingMatter.chart
#print axioms SixBirdsQGGR.D3CountingMatter.chart
#check SixBirdsQGGR.D3CountingMatter.causalOrder
#print axioms SixBirdsQGGR.D3CountingMatter.causalOrder
#check SixBirdsQGGR.D3CountingMatter.full_slice_antichain
#print axioms SixBirdsQGGR.D3CountingMatter.full_slice_antichain
#check SixBirdsQGGR.D3CountingMatter.atomMass
#print axioms SixBirdsQGGR.D3CountingMatter.atomMass
#check SixBirdsQGGR.D3CountingMatter.countingMeasure
#print axioms SixBirdsQGGR.D3CountingMatter.countingMeasure
#check SixBirdsQGGR.D3CountingMatter.volume
#print axioms SixBirdsQGGR.D3CountingMatter.volume
#check SixBirdsQGGR.D3CountingMatter.energy
#print axioms SixBirdsQGGR.D3CountingMatter.energy
#check SixBirdsQGGR.D3CountingMatter.graphEnergy
#print axioms SixBirdsQGGR.D3CountingMatter.graphEnergy
#check SixBirdsQGGR.D3CountingMatter.volume_eq
#print axioms SixBirdsQGGR.D3CountingMatter.volume_eq
#check SixBirdsQGGR.D3CountingMatter.energy_eq
#print axioms SixBirdsQGGR.D3CountingMatter.energy_eq
#check SixBirdsQGGR.D3CountingMatter.base
#print axioms SixBirdsQGGR.D3CountingMatter.base
#check SixBirdsQGGR.D3CountingMatter.base_chart
#print axioms SixBirdsQGGR.D3CountingMatter.base_chart
#check SixBirdsQGGR.D3CountingMatter.curve
#print axioms SixBirdsQGGR.D3CountingMatter.curve
#check SixBirdsQGGR.D3CountingMatter.dVolume
#print axioms SixBirdsQGGR.D3CountingMatter.dVolume
#check SixBirdsQGGR.D3CountingMatter.lawfulTangent
#print axioms SixBirdsQGGR.D3CountingMatter.lawfulTangent
#check SixBirdsQGGR.D3CountingMatter.witness
#print axioms SixBirdsQGGR.D3CountingMatter.witness
#check SixBirdsQGGR.D3CountingMatter.volume_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.volume_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.curve_chart
#print axioms SixBirdsQGGR.D3CountingMatter.curve_chart
#check SixBirdsQGGR.D3CountingMatter.qQGeometric
#print axioms SixBirdsQGGR.D3CountingMatter.qQGeometric
#check SixBirdsQGGR.D3CountingMatter.qQFull
#print axioms SixBirdsQGGR.D3CountingMatter.qQFull
#check SixBirdsQGGR.D3CountingMatter.areaEntropy
#print axioms SixBirdsQGGR.D3CountingMatter.areaEntropy
#check SixBirdsQGGR.D3CountingMatter.bulkEntropy
#print axioms SixBirdsQGGR.D3CountingMatter.bulkEntropy
#check SixBirdsQGGR.D3CountingMatter.totalEntropy
#print axioms SixBirdsQGGR.D3CountingMatter.totalEntropy
#check SixBirdsQGGR.D3CountingMatter.registered_area_return
#print axioms SixBirdsQGGR.D3CountingMatter.registered_area_return
#check SixBirdsQGGR.D3CountingMatter.registered_harlow_return
#print axioms SixBirdsQGGR.D3CountingMatter.registered_harlow_return
#check SixBirdsQGGR.D3CountingMatter.energy_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.energy_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.area_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.area_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.bulk_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.bulk_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.total_hasDerivAt
#print axioms SixBirdsQGGR.D3CountingMatter.total_hasDerivAt
#check SixBirdsQGGR.D3CountingMatter.dCapacity
#print axioms SixBirdsQGGR.D3CountingMatter.dCapacity
#check SixBirdsQGGR.D3CountingMatter.dEnergyVector
#print axioms SixBirdsQGGR.D3CountingMatter.dEnergyVector
#check SixBirdsQGGR.D3CountingMatter.kappa
#print axioms SixBirdsQGGR.D3CountingMatter.kappa
#check SixBirdsQGGR.D3CountingMatter.incidenceReadout
#print axioms SixBirdsQGGR.D3CountingMatter.incidenceReadout
#check SixBirdsQGGR.D3CountingMatter.incidenceReadout_eq
#print axioms SixBirdsQGGR.D3CountingMatter.incidenceReadout_eq
#check SixBirdsQGGR.D3CountingMatter.tangentCoordinates
#print axioms SixBirdsQGGR.D3CountingMatter.tangentCoordinates
#check SixBirdsQGGR.D3CountingMatter.entropyResponseMatrix
#print axioms SixBirdsQGGR.D3CountingMatter.entropyResponseMatrix
#check SixBirdsQGGR.D3CountingMatter.capacityResponseMatrix
#print axioms SixBirdsQGGR.D3CountingMatter.capacityResponseMatrix
#check SixBirdsQGGR.D3CountingMatter.incidenceMatrix
#print axioms SixBirdsQGGR.D3CountingMatter.incidenceMatrix
#check SixBirdsQGGR.D3CountingMatter.fixed_volume_actual_return
#print axioms SixBirdsQGGR.D3CountingMatter.fixed_volume_actual_return
#check SixBirdsQGGR.D3CountingMatter.fullReference
#print axioms SixBirdsQGGR.D3CountingMatter.fullReference
#check SixBirdsQGGR.D3CountingMatter.affineFull
#print axioms SixBirdsQGGR.D3CountingMatter.affineFull
#check SixBirdsQGGR.D3CountingMatter.referenceExpectation
#print axioms SixBirdsQGGR.D3CountingMatter.referenceExpectation
#check SixBirdsQGGR.D3CountingMatter.actual_reference_positive
#print axioms SixBirdsQGGR.D3CountingMatter.actual_reference_positive
#check SixBirdsQGGR.D3CountingMatter.actual_reference_trace
#print axioms SixBirdsQGGR.D3CountingMatter.actual_reference_trace
#check SixBirdsQGGR.D3CountingMatter.logicalAssembly
#print axioms SixBirdsQGGR.D3CountingMatter.logicalAssembly
#check SixBirdsQGGR.D3CountingMatter.logicalCurve
#print axioms SixBirdsQGGR.D3CountingMatter.logicalCurve
#check SixBirdsQGGR.D3CountingMatter.logicalTangent
#print axioms SixBirdsQGGR.D3CountingMatter.logicalTangent
#check SixBirdsQGGR.D3CountingMatter.areaTangent
#print axioms SixBirdsQGGR.D3CountingMatter.areaTangent
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.ConstructedFiniteReturnTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.ConstructedFiniteReturnTypeEncoding

-- P1594 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.ConstructedFiniteReturnTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn do
    throwError "P1594 unexpected main module {env.mainModule}"
  let schema := "P1594_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #["SixBirdsQGGR.D3CountingMatter."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.ConstructedFiniteReturnTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.D3CountingMatter.Q, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.safe, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.safe_bounds, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.safe_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.weight, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.weight_nonneg, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.weight_sum, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.qubit, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.bond, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.schmidt, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.bond_gram, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.schmidt_norm, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.pair, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.pair_reduction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.slope, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.qubit_entropy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.pair_entropy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.qubit_positive, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.weight_positive, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.safe_eventually, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.safe_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.weight_differentiableAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.bond_entry_differentiableAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.qubit_entropy_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.qubit_entropy_affine, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h_quarter_slope, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h_tenth_slope, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h_half_slope, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h_half, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.h_lt_log_two, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.log_three_pos, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.matterHamiltonian, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.matterEnergy, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.matterEnergy_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Logical, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Physical, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.edgeKet, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.edgeKet_norm, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.logicalState, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.fullState, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.areaOperator, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.actual_encoding_isometry, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_left_recovery, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_right_recovery, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_edge_reduction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_logical_reduction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.logical_entry_differentiableAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.full_entry_differentiableAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.areaOperator_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.fullState_reduction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.regroup, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.geometryMarginal, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.actual_geometry_extraction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.area_expectation, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.bulk_entropy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_harlow, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.area_scalar, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.area_state_term, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.fullState_diagonal, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.physicalMatterHamiltonian, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.actual_physical_energy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.referenceModular, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.physicalArea, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.referenceModular_diagonal, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_modular_matter_gap, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.selected_area_not_modular, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.nonflat_base_margins, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.full_reduced_positive, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.full_base_eigenvalue_margin, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.graph, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.terminals, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.region, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.pathCut, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.active, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.competitor, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.cut_classify, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.incidence_active, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.incidence_competitor, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.cost_classify, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.row_chamber, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.actual_minCut, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.actual_gap, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.Crossing, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.zeroEdge, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.crossing_val_zero, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.instUniqueCrossing, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.BondSpace, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.placement, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.placement_injective, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.placementEquiv, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.wedge, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.wedge_isometry, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.edgeParameter, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.originalBond, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.originalDensity, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.capacity, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.original_gram, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.capacity_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.boundary, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.cut_tensor_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.boundary_eq_pair, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.family, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.family_certified, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.family_capacity, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.internalTensor, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.flat_contraction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.original_network_contraction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.physical_chamber, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.boundary_entropy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.actual_minCut_entropy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.actual_firstLaw, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.base_original_margin, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Geometry.inactive_edge_constant, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.Parameter, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.chart, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.causalOrder, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.full_slice_antichain, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.atomMass, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.countingMeasure, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.volume, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.energy, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.graphEnergy, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.atomMass_positive, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.volume_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.measure_total, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.energy_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.base, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.base_chart, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.curve, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.dVolume, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.lawfulTangent, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.witness, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.volume_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.kernel_exact, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.witness_lawful_nonzero, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.lawful_curve_volume, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.curve_chart, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.base_certification_neighborhood, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.qQGeometric, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.qQFull, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.areaEntropy, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.bulkEntropy, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.totalEntropy, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.registered_geometric_extraction, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.registered_physical_energy, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.registered_area_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.registered_harlow_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.registered_cut_area_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.joint_readouts, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.energy_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.area_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.bulk_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.total_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.dCapacity, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.dEnergyVector, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.kappa, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.incidenceReadout, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.incidenceReadout_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_capacity_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_graph_energy_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.tangentCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.entropyResponseMatrix, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.capacityResponseMatrix, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.incidenceMatrix, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.actual_entropy_response_coordinates, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_capacity_response_coordinates, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_M_eq_YB, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.base_region_equation, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.base_stationary, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.reconstruct_with_residual, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.residual_formula, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.stationarity_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.fixed_volume_actual_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.original_domain_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.exact_nonzero_instance, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.inactive_kernel_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.unconstrained_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.wrong_volume_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.false_base_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.wrong_coefficient_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.flat_response_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.cut_tie_control, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.fullReference, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.affineFull, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.referenceExpectation, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.actual_reference_positive, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_reference_trace, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_modular_tautology, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.logicalAssembly, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.logicalAssembly_actual, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.logicalCurve, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.logicalCurve_differentiableAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.logicalTangent, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.logicalCurve_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.logicalTangent_trace_zero, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.areaTangent, "DEFINITION"),
    (`SixBirdsQGGR.D3CountingMatter.areaTangent_eq_central, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.ancillaryEntropy_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_areaOperator_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_logicalMarginal_positive, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_matrix_bulkSlope_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_harlow_threeTerm_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_harlow_stateTerm_zero, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_harlow_areaTerm_eq, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_full_threeTerm_return, "THEOREM"),
    (`SixBirdsQGGR.D3CountingMatter.actual_physical_area_lift, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1594_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1594_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1594_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1594_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1594_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1594 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1594_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1594_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1594 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type &&
        ((info.value? (allowOpaque := true)).map closed).getD true do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info true true
    logInfo m!"P1594_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type &&
        ((info.value? (allowOpaque := true)).map closed).getD true do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info true true
    logInfo m!"P1594_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1594_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1594_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1594_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1594_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1594_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1594_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1594_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1594_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1594_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1594_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

