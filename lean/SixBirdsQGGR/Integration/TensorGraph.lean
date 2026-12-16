import SixBirdsQGGR.Replica.FiniteDesign.Moments
import SixBirdsQGGR.Replica.Normalization.Basic
import SixBirdsQGGR.Replica.CapacityBridge.Spectra
import SixBirdsQGGR.Replica.CapacityBridge.Cuts
import SixBirdsQGGR.Tensors.CutReduction
import SixBirdsQGGR.Tensors.SupportTransport
import SixBirdsQGGR.Entropy.DiagonalCurve
import SixBirdsQGGR.Codes.Code8

/-! ORIGINAL INT.TENSOR constructive two-vertex, one-internal-qubit-bond carrier.
The physical legs have dimensions 2 and 4. The bond spectrum is (1-r,r).
All entropies/capacities use nats; ensemble means concern RAW contractions.
The chosen isometric sample is normalized separately. No equation for a target
entropy, purity, moment or partition is a structure field or an axiom.
SOURCE ONLY: qualification belongs to the owning root Lean lane. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology
namespace SixBirdsQGGR.Integration.TensorGraph
open Replica

theorem density_ext {I : Type*} [Fintype I] {ρ σ : Density I}
    (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

abbrev A := Fin 2
abbrev B := Fin 4
abbrev Bond := Fin 2
abbrev LocalA := A × Bond
abbrev LocalB := B × Bond
abbrev Sample := FiniteDesign.Label LocalA × FiniteDesign.Label LocalB

def probability (s : Sample) : ℝ := FiniteDesign.weight s.1 * FiniteDesign.weight s.2

theorem probability_pos (s : Sample) : 0 < probability s :=
  mul_pos (FiniteDesign.weight_pos _) (FiniteDesign.weight_pos _)

theorem probability_sum : ∑ s : Sample, probability s = 1 := by
  simp only [probability,Fintype.sum_prod_type,← Finset.mul_sum,FiniteDesign.weight_sum,mul_one]

/-- Actual independent-design expectation, not the postulated spin model. -/
def mean (f : Sample → ℂ) : ℂ := ∑ s, (probability s : ℂ) * f s

theorem mean_sum {J : Type*} [Fintype J] (f : Sample → J → ℂ) :
    mean (fun s => ∑ j, f s j) = ∑ j, mean (fun s => f s j) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_const_mul (z : ℂ) (f : Sample → ℂ) :
    mean (fun s => z * f s) = z * mean f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem mean_separate (f : FiniteDesign.Label LocalA → ℂ)
    (g : FiniteDesign.Label LocalB → ℂ) :
    mean (fun s => f s.1 * g s.2) =
      (∑ s, (FiniteDesign.weight s : ℂ) * f s) *
      (∑ t, (FiniteDesign.weight t : ℂ) * g t) := by
  simp only [mean,probability,Fintype.sum_prod_type,Complex.ofReal_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x y =>
    (FiniteDesign.weight y : ℂ) * f y * ((FiniteDesign.weight x : ℂ) * g x))]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Parameter r is the SECOND Schmidt probability; relative to psi_r in the
construction brief this is a fixed simultaneous swap of the two bond bases. -/
def probabilities (r : ℝ) : Bond → ℝ := ![1-r,r]

theorem probabilities_sum (r : ℝ) : ∑ i, probabilities r i = 1 := by
  simp [probabilities,Fin.sum_univ_two]

theorem probabilities_nonnegative (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∀ i, 0 ≤ probabilities r i := by
  intro i
  fin_cases i <;> simp [probabilities] <;> linarith [hr.1,hr.2]

def tau (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : Density Bond :=
  Capacity.diagonalDensity (probabilities r) (probabilities_nonnegative r hr) (probabilities_sum r)

def bond (r : ℝ) : CMatrix Bond Bond :=
  Matrix.diagonal (fun i => (Real.sqrt (probabilities r i) : ℂ))

theorem bond_gram (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    bond r * (bond r)ᴴ = (tau r hr).matrix := by
  rw [bond,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (Real.sqrt (probabilities r i) : ℂ) * star (Real.sqrt (probabilities r i) : ℂ) =
    (probabilities r i : ℂ)
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
  exact congrArg (fun x : ℝ => (x : ℂ))
    (Real.mul_self_sqrt (probabilities_nonnegative r hr i))

def labelA : FiniteDesign.Label LocalA := .inr fun p =>
  if p.1 = 1 ∧ p.2 = 1 then 2 else 0

def labelB : FiniteDesign.Label LocalB := .inr fun p =>
  if p.1.val % 2 = 1 ∧ p.2 = 1 then 2 else 0

def chosenSample : Sample := (labelA,labelB)

def u : CMatrix A Bond := fun a i =>
  (Real.sqrt 2 : ℂ) * FiniteDesign.vector labelA (a,i)

def w : CMatrix B Bond := fun b i =>
  (Real.sqrt 2 : ℂ) * FiniteDesign.vector labelB (b,i)

theorem sqrt_two_square : (Real.sqrt 2 : ℂ)^2 = (2:ℂ) := by
  exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)

theorem coefficient_real {I : Type*} [Fintype I] :
    star (FiniteDesign.coefficient I) = FiniteDesign.coefficient I := by
  exact Complex.conj_ofReal _

theorem scalarA_square :
    (Real.sqrt 2 : ℂ)^2 * (FiniteDesign.coefficient LocalA)^2 = (1/2:ℂ) := by
  have hc := FiniteDesign.coefficient_square (ι := LocalA)
  rw [coefficient_real] at hc
  rw [sqrt_two_square]
  norm_num [FiniteDesign.dim] at hc
  linear_combination 2 * hc

theorem scalarB_square :
    (Real.sqrt 2 : ℂ)^2 * (FiniteDesign.coefficient LocalB)^2 = (1/4:ℂ) := by
  have hc := FiniteDesign.coefficient_square (ι := LocalB)
  rw [coefficient_real] at hc
  rw [sqrt_two_square]
  norm_num [FiniteDesign.dim] at hc
  linear_combination 2 * hc

theorem phase_zero : FiniteDesign.phase (0 : Fin 4) = 1 := rfl
theorem phase_two : FiniteDesign.phase (2 : Fin 4) = -1 := rfl

/-- The selected actual design points are proportional to genuine isometries. -/
theorem u_isometry : IsEncoding u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,labelA,FiniteDesign.vector,phase_zero,phase_two,Fin.ext_iff,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
      star_mul,Complex.star_def,Complex.conj_ofReal,coefficient_real]
  all_goals try ring
  all_goals linear_combination 2 * scalarA_square

theorem w_isometry : IsEncoding w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [w,labelB,FiniteDesign.vector,phase_zero,phase_two,Fin.ext_iff,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      star_mul,Complex.star_def,Complex.conj_ofReal,coefficient_real]
  all_goals try ring
  all_goals linear_combination 4 * scalarB_square

/-- The actual normalized bond is contracted against independently sampled
local tensors. Unlike NativeMoments.amplitude the internal bond is NONFLAT. -/
def rawKet (r : ℝ) (s : Sample) : CMatrix A B := fun a b =>
  ∑ i : Bond, (Real.sqrt (probabilities r i) : ℂ) *
    FiniteDesign.vector s.1 (a,i) * FiniteDesign.vector s.2 (b,i)

def ket (r : ℝ) : CMatrix A B := u * bond r * w.transpose

theorem selected_contraction (r : ℝ) : ket r = 2 • rawKet r chosenSample := by
  ext a b
  simp only [ket,Matrix.mul_apply,bond,Matrix.diagonal_apply,Matrix.transpose_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul,u,w,rawKet,chosenSample]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (FiniteDesign.vector labelA (a,i) *
    (Real.sqrt (probabilities r i) : ℂ) * FiniteDesign.vector labelB (b,i)) * sqrt_two_square

def boundary (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : Density (A × B) where
  matrix := IsometricCut.pureMatrix (ket r)
  positive := Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    rw [← trace_partialTraceRight]
    change Matrix.trace (partialTraceRight (IsometricCut.pureMatrix (u*bond r*w.transpose))) = 1
    rw [IsometricCut.two_wedge_reduction u w w_isometry,bond_gram r hr,
      encoding_trace u u_isometry]
    exact (tau r hr).trace_one

/-- Entire reduced matrix, including its ambient zero eigenspaces. -/
theorem boundary_reduced (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (boundary r hr).marginalRight.matrix = ((tau r hr).encode u u_isometry).matrix := by
  change partialTraceRight (IsometricCut.pureMatrix (u*bond r*w.transpose)) = _
  rw [IsometricCut.two_wedge_reduction u w w_isometry,bond_gram r hr]
  rfl

def c1 (r : ℝ) : ℝ := -(1-r)*Real.log (1-r)-r*Real.log r
def bondPurity (r : ℝ) : ℝ := (1-r)^2+r^2
def c2 (r : ℝ) : ℝ := -Real.log (bondPurity r)

theorem tau_capacities (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Capacity.c1 (tau r hr) = c1 r ∧ Capacity.c2 (tau r hr) = c2 r := by
  have h := Capacity.diagonal_capacities (probabilities r)
    (probabilities_nonnegative r hr) (probabilities_sum r)
  constructor
  · calc
      Capacity.c1 (tau r hr) = -∑ i, probabilities r i * Real.log (probabilities r i) := h.1
      _ = c1 r := by simp [probabilities,c1,Fin.sum_univ_two]; ring
  · change Capacity.c2 (Capacity.diagonalDensity (probabilities r)
      (probabilities_nonnegative r hr) (probabilities_sum r)) = _
    rw [h.2]
    change -Real.log (∑ i : Bond, (probabilities r i)^2) = -Real.log (bondPurity r)
    congr 1
    simp only [probabilities,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,bondPurity]


theorem boundary_capacities (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Capacity.c1 (boundary r hr).marginalRight = c1 r ∧
    Capacity.c2 (boundary r hr).marginalRight = c2 r := by
  have he : (boundary r hr).marginalRight = (tau r hr).encode u u_isometry := by
    apply density_ext
    exact boundary_reduced r hr
  rw [he,(Capacity.capacities_encode (tau r hr) u u_isometry).1,
    (Capacity.capacities_encode (tau r hr) u u_isometry).2]
  exact tau_capacities r hr

theorem quarter_capacities :
    c1 (1/4) = Capacity.c1 Capacity.nonflat ∧
    c2 (1/4) = Capacity.c2 Capacity.nonflat := by
  have h := tau_capacities (1/4) (by norm_num)
  have he : tau (1/4) (by norm_num) = Capacity.nonflat := by
    apply density_ext
    change Matrix.diagonal (fun i : Bond => (probabilities (1/4) i : ℂ)) =
      Matrix.diagonal (fun i : Fin 2 => ((![(3/4:ℝ),1/4] : Fin 2 → ℝ) i : ℂ))
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [probabilities]
  rw [he] at h
  exact ⟨h.1.symm,h.2.symm⟩

theorem quarter_capacity_strict : c2 (1/4) < c1 (1/4) := by
  rw [quarter_capacities.1,quarter_capacities.2]
  exact Capacity.nonflat_strict

theorem c1_hasDerivAt (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt c1 (Real.log (1-r)-Real.log r) r := by
  have hd : ∀ i : Bond, HasDerivAt (fun t => probabilities t i) (![-1,1] i) r := by
    intro i
    fin_cases i
    · simpa [probabilities] using
        ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r))
    · simpa [probabilities] using (hasDerivAt_id r)
  have h := diagonal_entropy_hasDerivAt probabilities ![-1,1] r hd
    (by intro i; fin_cases i <;> simp [probabilities] <;> linarith [hr.1,hr.2])
    (Filter.Eventually.of_forall probabilities_sum)
  have hf : (fun s => vonNeumannEntropy (Matrix.diagonal (fun i => (probabilities s i : ℂ)))) = c1 := by
    funext s
    rw [vonNeumannEntropy_diagonal]
    simp [probabilities,c1,Fin.sum_univ_two]
    ring
  rw [hf] at h
  simpa [probabilities,Fin.sum_univ_two,sub_eq_add_neg,add_comm] using h

theorem quarter_c1_derivative : HasDerivAt c1 (Real.log 3) (1/4) := by
  have h := c1_hasDerivAt (1/4) (by norm_num)
  convert h using 1
  norm_num
  rw [← Real.log_div (by norm_num : (3/4:ℝ) ≠ 0) (by norm_num : (1/4:ℝ) ≠ 0)]
  norm_num

theorem quarter_c1_nonstationary : deriv c1 (1/4) ≠ 0 := by
  rw [quarter_c1_derivative.deriv]
  exact ne_of_gt (Real.log_pos (by norm_num))

theorem flat_c1_stationary : deriv c1 (1/2) = 0 := by
  have h := c1_hasDerivAt (1/2) (by norm_num)
  norm_num at h
  exact h.deriv

/-- Independently freezing the capacity at its correct base VALUE still fails
on the declared nonstationary tangent. This is a can-fail parameter control. -/
theorem incompatible_frozen_capacity :
    c1 (1/4) = (fun _ : ℝ => c1 (1/4)) (1/4) ∧
    deriv c1 (1/4) ≠ deriv (fun _ : ℝ => c1 (1/4)) (1/4) := by
  exact ⟨rfl,by simpa using quarter_c1_nonstationary⟩

/-- Actual matrix-valued boundary family is defined on all real parameters;
normalization and positivity on the declared interval were proved above. -/
def physicalEntropy (r : ℝ) : ℝ :=
  vonNeumannEntropy (partialTraceRight (IsometricCut.pureMatrix (ket r)))

theorem physicalEntropy_eq (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    physicalEntropy r = c1 r := (boundary_capacities r hr).1

theorem physical_firstLaw (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt physicalEntropy (Real.log (1-r)-Real.log r) r := by
  apply (c1_hasDerivAt r hr).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact physicalEntropy_eq s ⟨hs.1.le,hs.2.le⟩

theorem actual_quarter_nonstationary : deriv physicalEntropy (1/4) = Real.log 3 ∧
    deriv physicalEntropy (1/4) ≠ 0 := by
  have h := physical_firstLaw (1/4) (by norm_num)
  have hs : Real.log (1-(1/4:ℝ))-Real.log (1/4) = Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [hs] at h
  exact ⟨h.deriv,by rw [h.deriv]; exact ne_of_gt (Real.log_pos (by norm_num))⟩

/-! The weighted one-edge second moment. The next proofs use the local
projective-2-design law, NOT a flat-EPR moment theorem. The only enumerations
are the 2 internal bond indices and the 2/4 physical indices. -/

def delta {I : Type*} [DecidableEq I] (a b : I) : ℂ := if a=b then 1 else 0

theorem delta_prod {I J : Type*} [DecidableEq I] [DecidableEq J]
    (a c : I) (i j : J) : delta (a,i) (c,j) = delta a c * delta i j := by
  by_cases ha : a=c <;> by_cases hi : i=j <;> simp [delta,ha,hi]

def pairings {I : Type*} [DecidableEq I] (a b c d : I) : ℂ :=
  delta a b * delta c d + delta a d * delta c b

theorem local_fourth {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (a b c d : I) :
    (∑ s : FiniteDesign.Label I, (FiniteDesign.weight s : ℂ) *
      (FiniteDesign.vector s a * star (FiniteDesign.vector s b) *
        FiniteDesign.vector s c * star (FiniteDesign.vector s d))) =
      pairings a b c d / ((FiniteDesign.dim I : ℂ) * ((FiniteDesign.dim I : ℂ)+1)) := by
  have h := FiniteDesign.second_entry a b c d
  have he : FiniteDesign.secondEntry a b c d =
      ∑ s : FiniteDesign.Label I, (FiniteDesign.weight s : ℂ) *
        (FiniteDesign.vector s a * star (FiniteDesign.vector s b) *
          FiniteDesign.vector s c * star (FiniteDesign.vector s d)) := by
    simp only [FiniteDesign.secondEntry,FiniteDesign.state_entry,mul_assoc]
  rw [he] at h
  rw [h]
  congr 1
  unfold pairings delta
  have hprod (p q : Prop) [Decidable p] [Decidable q] :
      ((if p then (1:ℂ) else 0) * (if q then 1 else 0)) =
        if p ∧ q then 1 else 0 := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  rw [hprod,hprod]


/-- Independence is proved from the actual product weights. -/
theorem averaged_local_fourth (a b c d : LocalA) (e f g h : LocalB) :
    mean (fun s =>
      (FiniteDesign.vector s.1 a * star (FiniteDesign.vector s.1 b) *
        FiniteDesign.vector s.1 c * star (FiniteDesign.vector s.1 d)) *
      (FiniteDesign.vector s.2 e * star (FiniteDesign.vector s.2 f) *
        FiniteDesign.vector s.2 g * star (FiniteDesign.vector s.2 h))) =
      pairings a b c d * pairings e f g h / 1440 := by
  rw [mean_separate (fun s => FiniteDesign.vector s a * star (FiniteDesign.vector s b) *
      FiniteDesign.vector s c * star (FiniteDesign.vector s d))
    (fun s => FiniteDesign.vector s e * star (FiniteDesign.vector s f) *
      FiniteDesign.vector s g * star (FiniteDesign.vector s h)),local_fourth,local_fourth]
  norm_num [FiniteDesign.dim]
  ring

/-- A general actual diagonal bond ket; r-specialization follows below. -/
def amplitude (z : Bond → ℂ) (s : Sample) : CMatrix A B := fun a b =>
  ∑ i, z i * FiniteDesign.vector s.1 (a,i) * FiniteDesign.vector s.2 (b,i)

def bondNorm (z : Bond → ℂ) : ℂ := ∑ i, z i * star (z i)
def bondFourth (z : Bond → ℂ) : ℂ := ∑ i, (z i * star (z i))^2

/-- Four replicas of the ACTUAL contraction; sample labels are not enumerated. -/
theorem amplitude_fourth_expansion (z : Bond → ℂ) (s : Sample)
    (a c e g : A) (b d f h : B) :
    amplitude z s a b * star (amplitude z s c d) *
      amplitude z s e f * star (amplitude z s g h) =
      ∑ l : Bond, ∑ k : Bond, ∑ j : Bond, ∑ i : Bond,
        (z i * star (z j) * z k * star (z l)) *
        ((FiniteDesign.vector s.1 (a,i) * star (FiniteDesign.vector s.1 (c,j)) *
          FiniteDesign.vector s.1 (e,k) * star (FiniteDesign.vector s.1 (g,l))) *
         (FiniteDesign.vector s.2 (b,i) * star (FiniteDesign.vector s.2 (d,j)) *
          FiniteDesign.vector s.2 (f,k) * star (FiniteDesign.vector s.2 (h,l)))) := by
  simp only [amplitude,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Full four-index averaged boundary kernel. Direct/direct and swap/swap
carry bondNorm²; mixed vertex spins carry the actual bondFourth. -/
theorem averaged_fourth (z : Bond → ℂ) (a c e g : A) (b d f h : B) :
    mean (fun s => amplitude z s a b * star (amplitude z s c d) *
      amplitude z s e f * star (amplitude z s g h)) =
      (bondNorm z ^ 2 *
        (delta a c * delta e g * delta b d * delta f h +
         delta a g * delta e c * delta b h * delta f d) +
       bondFourth z *
        (delta a c * delta e g * delta b h * delta f d +
         delta a g * delta e c * delta b d * delta f h)) / 1440 := by
  simp_rw [amplitude_fourth_expansion,mean_sum,mean_const_mul,averaged_local_fourth]
  simp only [pairings,delta_prod,Fin.sum_univ_two,bondNorm,bondFourth]
  have h00 : delta (0 : Bond) 0 = 1 := rfl
  have h01 : delta (0 : Bond) 1 = 0 := rfl
  have h10 : delta (1 : Bond) 0 = 0 := rfl
  have h11 : delta (1 : Bond) 1 = 1 := rfl
  simp only [h00,h01,h10,h11,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
  ring

def rawOperator (z : Bond → ℂ) (s : Sample) : CMatrix (A × B) (A × B) :=
  IsometricCut.pureMatrix (amplitude z s)

def rawNumerator (z : Bond → ℂ) : ℂ := mean fun s =>
  Matrix.trace ((partialTraceRight (rawOperator z s)) * (partialTraceRight (rawOperator z s)))

def rawDenominator (z : Bond → ℂ) : ℂ := mean fun s =>
  (Matrix.trace (rawOperator z s))^2

/-- Contract the physical equalities before summing finite coordinates. -/
theorem denominator_kernel (z : Bond → ℂ) (a c : A) (b d : B) :
    mean (fun s => amplitude z s a b * star (amplitude z s a b) *
      amplitude z s c d * star (amplitude z s c d)) =
      (bondNorm z^2*(1+delta a c*delta b d)+
        bondFourth z*(delta a c+delta b d))/1440 := by
  rw [averaged_fourth]
  by_cases ha : a=c <;> by_cases hb : b=d <;>
    simp [delta,ha,hb,Ne.symm] <;> ring

theorem numerator_kernel (z : Bond → ℂ) (a c : A) (b d : B) :
    mean (fun s => amplitude z s a b * star (amplitude z s c b) *
      amplitude z s c d * star (amplitude z s a d)) =
      (bondNorm z^2*(delta a c+delta b d)+
        bondFourth z*(1+delta a c*delta b d))/1440 := by
  rw [averaged_fourth]
  by_cases ha : a=c <;> by_cases hb : b=d <;>
    simp [delta,ha,hb,Ne.symm] <;> ring

/-- Actual ordinary-trace denominator, with its local-design prefactor retained. -/
theorem raw_denominator_formula (z : Bond → ℂ) :
    rawDenominator z = (72 * bondNorm z ^ 2 + 48 * bondFourth z) / 1440 := by
  have he (s : Sample) : (Matrix.trace (rawOperator z s))^2 =
      ∑ c : A, ∑ d : B, ∑ a : A, ∑ b : B,
        amplitude z s a b * star (amplitude z s a b) *
          amplitude z s c d * star (amplitude z s c d) := by
    simp only [rawOperator,IsometricCut.pureMatrix,Matrix.trace,Matrix.diag_apply,
      Matrix.vecMulVec_apply,Pi.star_apply,Fintype.sum_prod_type,pow_two,
      Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold rawDenominator
  simp_rw [he,mean_sum,denominator_kernel]
  norm_num [delta,mul_add,add_mul,add_div,ite_div,ite_mul,mul_ite,
    Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_ite_eq,Finset.sum_ite_eq',A,B] <;> ring

/-- Actual partial-trace-square numerator. It differs from the denominator. -/
theorem raw_numerator_formula (z : Bond → ℂ) :
    rawNumerator z = (48 * bondNorm z ^ 2 + 72 * bondFourth z) / 1440 := by
  have he (s : Sample) :
      Matrix.trace ((partialTraceRight (rawOperator z s)) * (partialTraceRight (rawOperator z s))) =
      ∑ a : A, ∑ c : A, ∑ d : B, ∑ b : B,
        amplitude z s a b * star (amplitude z s c b) *
          amplitude z s c d * star (amplitude z s a d) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,partialTraceRight,
      rawOperator,IsometricCut.pureMatrix,Matrix.vecMulVec_apply,Pi.star_apply,
      Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold rawNumerator
  simp_rw [he,mean_sum,numerator_kernel]
  norm_num [delta,mul_add,add_mul,add_div,ite_div,ite_mul,mul_ite,
    Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_ite_eq,Finset.sum_ite_eq',A,B] <;> ring

def bondKet (r : ℝ) (i : Bond) : ℂ := (Real.sqrt (probabilities r i) : ℂ)

theorem bondKet_norm (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    bondNorm (bondKet r) = 1 ∧ bondFourth (bondKet r) = (bondPurity r : ℂ) := by
  have hs (i : Bond) : bondKet r i * star (bondKet r i) = (probabilities r i : ℂ) := by
    simp only [bondKet,Complex.star_def,Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt (probabilities_nonnegative r hr i)
  constructor
  · simp only [bondNorm,hs,← Complex.ofReal_sum,probabilities_sum,Complex.ofReal_one]
  · simp only [bondFourth,hs,Fin.sum_univ_two,probabilities,bondPurity]
    push_cast
    rfl

def numerator (r : ℝ) : ℝ := (rawNumerator (bondKet r)).re
def denominator (r : ℝ) : ℝ := (rawDenominator (bondKet r)).re

theorem actual_moments (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    numerator r = (2+3*bondPurity r)/60 ∧
    denominator r = (3+2*bondPurity r)/60 := by
  obtain ⟨hn,hp⟩ := bondKet_norm r hr
  unfold numerator denominator
  rw [raw_numerator_formula,raw_denominator_formula,hn,hp]
  constructor <;> norm_num <;> ring

/-- At the nonflat branch the annealed ratio is 31/34, while individual
normalized chosen-sample purity is 5/8. They are deliberately distinct. -/
theorem quarter_moment_control :
    numerator (1/4) = 31/480 ∧ denominator (1/4) = 17/240 ∧
    numerator (1/4)/denominator (1/4) = 31/34 ∧
    numerator (1/4)/denominator (1/4) ≠ bondPurity (1/4) := by
  obtain ⟨hn,hd⟩ := actual_moments (1/4) (by norm_num)
  norm_num [bondPurity] at hn hd
  rw [hn,hd]
  norm_num [bondPurity]

/-! Actual augmented graph. Vertices0,3 are physical terminals, vertices1,2
are the independently sampled tensors. Edges are the two physical legs and
the unique internal bond. Only region {terminal0} is advertised as the isometric region family.
The opposite wedge is independently checked, as required for that region. -/

def graph : CutGraph.Graph (Fin 4) (Fin 3) where
  source := ![0,1,2]
  target := ![1,2,3]

def terminals : Finset (Fin 4) := {0,3}
def region (l t : Bool) : Finset (Fin 4) :=
  (if l then {0} else ∅) ∪ (if t then {3} else ∅)

def spinCut (l t u v : Bool) : CutGraph.Cut terminals (region l t) :=
  ⟨![l,u,v,t],by
    intro x hx
    fin_cases x <;> cases l <;> cases t <;> simp_all [terminals,region,Fin.ext_iff]⟩

theorem terminal_left (l t : Bool) (s : CutGraph.Cut terminals (region l t)) : s.val 0=l := by
  have h := s.property 0 (by simp [terminals])
  cases l <;> cases t <;> simpa [region] using h

theorem terminal_right (l t : Bool) (s : CutGraph.Cut terminals (region l t)) : s.val 3=t := by
  have h := s.property 3 (by simp [terminals])
  cases l <;> cases t <;> simpa [region] using h

def cutEquiv (l t : Bool) : (Bool × Bool) ≃ CutGraph.Cut terminals (region l t) where
  toFun p := spinCut l t p.1 p.2
  invFun s := (s.val 1,s.val 2)
  left_inv p := by cases p; rfl
  right_inv s := by
    apply Subtype.ext
    funext x
    fin_cases x
    · exact (terminal_left l t s).symm
    · rfl
    · rfl
    · exact (terminal_right l t s).symm

def capacities (c : ℝ) : Fin 3 → ℝ := ![Real.log 2,c,Real.log 4]

def spinCost (l t u v : Bool) (c : ℝ) : ℝ :=
  (if l≠u then Real.log 2 else 0) + (if u≠v then c else 0) +
  (if v≠t then Real.log 4 else 0)

theorem graph_spin_cost (l t u v : Bool) (c : ℝ) :
    FiniteCuts.cost (CutGraph.incidence graph terminals (region l t) (spinCut l t u v))
      (capacities c) = spinCost l t u v c := by
  simp [FiniteCuts.cost_apply,CutGraph.incidence,graph,spinCut,capacities,
    spinCost,Fin.sum_univ_succ]
  ring

theorem partition_spin_sum (l t : Bool) (c : ℝ) :
    PositiveGluing.partitionQ graph terminals (region l t) (capacities c) (Real.exp 1) =
      ∑ u : Bool, ∑ v : Bool, Real.exp (-spinCost l t u v c) := by
  rw [PositiveGluing.partitionQ_native,GraphSoftMin.partition]
  rw [← Equiv.sum_comp (cutEquiv l t)]
  simp only [Fintype.sum_prod_type,Real.log_exp,inv_one,div_one]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [GraphSoftMin.cost_incidence_return]
  change -(FiniteCuts.cost (CutGraph.incidence graph terminals (region l t)
    (spinCut l t u v))) (capacities c) = -spinCost l t u v c
  rw [graph_spin_cost]

/-- Exact four spin terms with physical weights1/2,1/4 and internal weightp. -/
theorem path_partitions (c : ℝ) :
    PositiveGluing.partitionQ graph terminals (region true false) (capacities c) (Real.exp 1) =
      (6+9*Real.exp (-c))/8 ∧
    PositiveGluing.partitionQ graph terminals ∅ (capacities c) (Real.exp 1) =
      (9+6*Real.exp (-c))/8 := by
  have h2 : Real.exp (-Real.log 2) = (1/2:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have h4 : Real.exp (-Real.log 4) = (1/4:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have hf : region false false = ∅ := by simp [region]
  rw [← hf,partition_spin_sum,partition_spin_sum]
  constructor <;>
    simp [Fintype.sum_bool,spinCost,neg_add_rev,Real.exp_add,h2,h4] <;> ring

theorem bondPurity_pos (r : ℝ) : 0 < bondPurity r := by
  unfold bondPurity
  nlinarith [sq_nonneg (r-1/2)]

theorem replica_internal_weight (r : ℝ) : Real.exp (-c2 r) = bondPurity r := by
  rw [c2,neg_neg,Real.exp_log (bondPurity_pos r)]

/-- The complete normalization adapter has BOTH actual moment identities and
one common POSITIVE prefactor. No rational/irrational Hilbert dimension is
assigned to inverse purity; the actual internal dimension remains exactly2. -/
theorem actual_graph_moments (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    0 < (2/45:ℝ) ∧
    numerator r = (2/45) * PositiveGluing.partitionQ graph terminals
      (region true false) (capacities (c2 r)) (Real.exp 1) ∧
    denominator r = (2/45) * PositiveGluing.partitionQ graph terminals
      ∅ (capacities (c2 r)) (Real.exp 1) := by
  obtain ⟨hn,hd⟩ := actual_moments r hr
  obtain ⟨hp,h0⟩ := path_partitions (c2 r)
  rw [replica_internal_weight] at hp h0
  rw [hn,hd,hp,h0]
  exact ⟨by norm_num,by ring,by ring⟩

/-- Actual native finite annealed ratio returned to the formal partition model
in the SAME nats convention (log(exp1)=1). This is a finite-scale equality. -/
theorem actual_annealed_return (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Normalization.annealed (Real.exp 1) (numerator r) (denominator r) =
      Normalization.normalizedPartition graph terminals (region true false)
        (capacities (c2 r)) (Real.exp 1) := by
  obtain ⟨hC,hn,hd⟩ := actual_graph_moments r hr
  exact Normalization.conditional_graph_return graph terminals (region true false)
    (capacities (c2 r)) (Real.exp 1) (2/45) (numerator r) (denominator r)
    (by simpa using (Real.one_lt_exp_iff.mpr (show (0:ℝ)<1 by norm_num))) hC hn hd

/-- The graph-only q-family and its already-proved tropical limit may be used
for these capacities. Quantum realizability for all real q is NOT asserted. -/
theorem formal_replica_limit (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (Normalization.normalizedPartition graph terminals (region true false)
      (capacities (c2 r))) atTop
      (𝓝 (CutGraph.minCut graph terminals (region true false) (capacities (c2 r)))) := by
  apply (Normalization.nonnegative_capacity_return graph terminals (region true false)
    (capacities (c2 r)) ?_).2
  intro e
  fin_cases e
  · exact (Real.log_pos (by norm_num)).le
  · unfold c2
    refine neg_nonneg.mpr (Real.log_nonpos (bondPurity_pos r).le ?_)
    unfold bondPurity
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  · exact (Real.log_pos (by norm_num)).le


theorem c2_hasDerivAt (r : ℝ) :
    HasDerivAt c2 (-(4*r-2)/bondPurity r) r := by
  have hp : HasDerivAt bondPurity (4*r-2) r := by
    have h := (((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).pow 2).add
      ((hasDerivAt_id r).pow 2)
    convert h using 1 <;> simp [bondPurity] <;> ring
  convert (hp.log (ne_of_gt (bondPurity_pos r))).neg using 1 <;>
    simp [c2] <;> ring

theorem quarter_c2_derivative : HasDerivAt c2 (8/5) (1/4) := by
  convert c2_hasDerivAt (1/4) using 1 <;> norm_num [bondPurity]

theorem quarter_capacity_bounds :
    0 ≤ c1 (1/4) ∧ c1 (1/4) < Real.log 2 ∧ Real.log 2 < Real.log 4 ∧
    0 ≤ c2 (1/4) ∧ c2 (1/4) < Real.log 2 := by
  have hnonneg := Capacity.capacities_nonnegative Capacity.nonflat
  have h16 : Real.log (16:ℝ) < Real.log 27 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h16' : Real.log (16:ℝ)=4*Real.log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
  have h27 : Real.log (27:ℝ)=3*Real.log 3 := by
    rw [show (27:ℝ)=3^3 by norm_num,Real.log_pow]
    norm_num
  have h4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [h16',h27] at h16
  rw [quarter_capacities.1,quarter_capacities.2]
  refine ⟨hnonneg.1,?_,Real.log_lt_log (by norm_num) (by norm_num),hnonneg.2,?_⟩
  · rw [Capacity.nonflat_returns.1,h4]
    linarith
  · rw [Capacity.nonflat_returns.2]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Unique INTERNAL edge minimizer, on an actual open capacity chamber. -/
theorem path_chamber (c : ℝ) (hc0 : 0≤c) (hc2 : c<Real.log 2) (hc4 : c<Real.log 4) :
    capacities c ∈ FiniteCuts.chamber
      (CutGraph.incidence graph terminals (region true false)) (spinCut true false true false) := by
  intro s hs
  obtain ⟨⟨u,v⟩,rfl⟩ := (cutEquiv true false).surjective s
  change spinCut true false u v ≠ spinCut true false true false at hs
  change (FiniteCuts.cost (CutGraph.incidence graph terminals (region true false)
      (spinCut true false true false))) (capacities c) <
    (FiniteCuts.cost (CutGraph.incidence graph terminals (region true false)
      (spinCut true false u v))) (capacities c)
  rw [graph_spin_cost,graph_spin_cost]
  cases u <;> cases v <;> simp_all [spinCost,spinCut]
  have hp2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hp4 := Real.log_pos (show (1:ℝ)<4 by norm_num)
  linarith

theorem path_minimum (c : ℝ) (hc0 : 0≤c) (hc2 : c<Real.log 2) (hc4 : c<Real.log 4) :
    CutGraph.minCut graph terminals (region true false) (capacities c) = c := by
  change FiniteCuts.value (CutGraph.incidence graph terminals (region true false)) (capacities c) = c
  rw [FiniteCuts.value_eq_on_chamber _ _ _ (path_chamber c hc0 hc2 hc4),graph_spin_cost]
  simp [spinCost]

theorem quarter_unique_cuts :
    capacities (c1 (1/4)) ∈ FiniteCuts.chamber
      (CutGraph.incidence graph terminals (region true false)) (spinCut true false true false) ∧
    capacities (c2 (1/4)) ∈ FiniteCuts.chamber
      (CutGraph.incidence graph terminals (region true false)) (spinCut true false true false) := by
  obtain ⟨h0,h2,h24,h20,h22⟩ := quarter_capacity_bounds
  exact ⟨path_chamber _ h0 h2 (h2.trans h24),path_chamber _ h20 h22 (h22.trans h24)⟩

/-- Full actual state-to-capacity derivative, with the two physical capacities
fixed and only the internal spectrum moving. Tangent space is the real line. -/
def capacitySlope (r : ℝ) : Fin 3 → ℝ := ![0,Real.log (1-r)-Real.log r,0]

theorem capacities_hasDerivAt (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => capacities (c1 t)) (capacitySlope r) r := by
  apply hasDerivAt_pi.mpr
  intro e
  fin_cases e
  · simpa [capacities,capacitySlope] using hasDerivAt_const r (Real.log 2)
  · simpa [capacities,capacitySlope] using c1_hasDerivAt r hr
  · simpa [capacities,capacitySlope] using hasDerivAt_const r (Real.log 4)

/-- Actual entropy and graph-minimum derivatives at the nonflat branch agree.
This is the certified region {terminal0}, with both wedge maps fixed. -/
theorem quarter_graph_firstLaw :
    deriv physicalEntropy (1/4) = Real.log 3 ∧
    deriv (fun t => CutGraph.minCut graph terminals (region true false)
      (capacities (c1 t))) (1/4) = Real.log 3 := by
  have hcap := capacities_hasDerivAt (1/4) (by norm_num)
  have hc := quarter_unique_cuts.1
  have he := FiniteCuts.value_eventually_eq _ _ _ hc
  have he' : (fun t => CutGraph.minCut graph terminals (region true false) (capacities (c1 t)))
      =ᶠ[𝓝 (1/4:ℝ)] c1 := by
    filter_upwards [hcap.continuousAt.eventually he] with t ht
    change FiniteCuts.value (CutGraph.incidence graph terminals (region true false))
      (capacities (c1 t)) = c1 t
    rw [ht,graph_spin_cost]
    simp [spinCost]
  have hd := quarter_c1_derivative.congr_of_eventuallyEq he'
  exact ⟨actual_quarter_nonstationary.1,hd.deriv⟩

/-- Can-fail common-model test using the ACTUAL graph minimum: fixing the
internal capacity while varying the actual state retains base-point values
but destroys the tangent match. -/
theorem incompatible_graph_parameter :
    CutGraph.minCut graph terminals (region true false) (capacities (c1 (1/4))) = physicalEntropy (1/4) ∧
    deriv physicalEntropy (1/4) ≠
      deriv (fun _ : ℝ => CutGraph.minCut graph terminals (region true false)
        (capacities (c1 (1/4)))) (1/4) := by
  obtain ⟨h0,h2,h24,_⟩ := quarter_capacity_bounds
  refine ⟨?_,?_⟩
  · rw [path_minimum _ h0 h2 (h2.trans h24),physicalEntropy_eq _ (by norm_num)]
  · simpa using actual_quarter_nonstationary.2


/-- Chosen raw sample normalization is DERIVED, including its exact nonzero
branch probability. It is not confused with an ensemble normalization. -/
theorem selected_raw_matrix (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (boundary r hr).matrix = 4 • rawOperator (bondKet r) chosenSample := by
  change IsometricCut.pureMatrix (ket r) = _
  rw [selected_contraction]
  ext p q
  simp only [IsometricCut.pureMatrix,rawOperator,Matrix.vecMulVec_apply,
    Pi.star_apply,Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul,star_mul,star_ofNat,
    rawKet,amplitude,bondKet]
  norm_num <;> ring

theorem selected_raw_normalization (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    0 < probability chosenSample ∧
    Matrix.trace (rawOperator (bondKet r) chosenSample) = (1/4:ℂ) := by
  refine ⟨probability_pos _,?_⟩
  have ht := congrArg Matrix.trace (selected_raw_matrix r hr)
  rw [(boundary r hr).trace_one,Matrix.trace_smul,nsmul_eq_mul] at ht
  linear_combination (-1/4:ℂ) * ht

/-! Allowed presentation gauge: independent real signs on the internal basis.
The same diagonal sign acts on both wedges. This is a fixed local bond-basis
gauge, preserving ket, normalization, support and both capacity ledgers.
No series subdivision, tensor-copy product gauge or P1 orbit equivalence is
included in this allowed gauge. -/

abbrev Gauge := Bond → Bool

def gaugeSign (g : Gauge) (i : Bond) : ℂ := if g i then -1 else 1
def gaugeMatrix (g : Gauge) : CMatrix Bond Bond := Matrix.diagonal (gaugeSign g)

theorem gauge_isometry (g : Gauge) : IsEncoding (gaugeMatrix g) := by
  change (gaugeMatrix g)ᴴ * gaugeMatrix g = 1
  rw [gaugeMatrix,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    cases h : g i <;> simp [gaugeSign,h]
  · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]

theorem gauge_bond (g : Gauge) (r : ℝ) :
    gaugeMatrix g * bond r * (gaugeMatrix g).transpose = bond r := by
  rw [gaugeMatrix,bond,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases h : g i <;> simp [gaugeSign,h]

theorem gauged_wedges (g : Gauge) : IsEncoding (u*gaugeMatrix g) ∧
    IsEncoding (w*gaugeMatrix g) :=
  ⟨IsometricCut.isometry_mul _ _ u_isometry (gauge_isometry g),
   IsometricCut.isometry_mul _ _ w_isometry (gauge_isometry g)⟩

theorem gauge_ket (g : Gauge) (r : ℝ) :
    (u*gaugeMatrix g)*bond r*(w*gaugeMatrix g).transpose = ket r := by
  rw [Matrix.transpose_mul]
  calc
    _ = u*(gaugeMatrix g*bond r*(gaugeMatrix g).transpose)*w.transpose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [gauge_bond]; rfl

/-! Explicit Code8 alpha0 matter-sector adapter. Its support is the FOUR-
dimensional two-qubit sector, not the whole36-dimensional physical space.
Both support frames are genuine FIXED isometries. Their partial-isometry
transport is certified only on that declared sector. -/

def logicalIndex (p : Bond × Bond) : Fin 8 := ⟨2*p.1.val+p.2.val,by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  omega⟩

def logicalMatter : CMatrix (Fin 8) (Bond × Bond) := fun j p =>
  if j=logicalIndex p then 1 else 0

theorem logicalMatter_isometry : IsEncoding logicalMatter := by
  ext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [logicalMatter,logicalIndex,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,Matrix.one_apply]

def codeMatter : CMatrix (Fin 36) (Bond × Bond) :=
  Code8.encoding Code8.edgeCoefficient * logicalMatter

theorem codeMatter_isometry : IsEncoding codeMatter :=
  IsometricCut.isometry_mul _ _ Code8.actual_encoding_isometry logicalMatter_isometry

/-- Native Code8 alpha0 positions are exactly (0,0),(0,1),(1,0),(1,1),
in the original6x6 physical indexing. This checks the actual code source. -/
theorem codeMatter_entry (p : Fin 36) (a b : Bond) :
    codeMatter p (a,b) =
      if p.val=6*a.val+b.val then 1 else 0 := by
  simp only [codeMatter,Matrix.mul_apply,logicalMatter,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  fin_cases a <;> fin_cases b
  · change (if p = (0 : Fin 36) then (1:ℂ) else 0) +
        (if p = (0 : Fin 36) then (0:ℂ) else 0) =
      if p.val = 0 then 1 else 0
    simp only [Fin.ext_iff,ite_self,add_zero]
    rfl
  · change (if p = (1 : Fin 36) then (1:ℂ) else 0) +
        (if p = (1 : Fin 36) then (0:ℂ) else 0) =
      if p.val = 1 then 1 else 0
    simp only [Fin.ext_iff,ite_self,add_zero]
    rfl
  · change (if p = (6 : Fin 36) then (1:ℂ) else 0) +
        (if p = (6 : Fin 36) then (0:ℂ) else 0) =
      if p.val = 6 then 1 else 0
    simp only [Fin.ext_iff,ite_self,add_zero]
    rfl
  · change (if p = (7 : Fin 36) then (1:ℂ) else 0) +
        (if p = (7 : Fin 36) then (0:ℂ) else 0) =
      if p.val = 7 then 1 else 0
    simp only [Fin.ext_iff,ite_self,add_zero]
    rfl

def graphMatter : CMatrix (A × B) (Bond × Bond) := u ⊗ₖ w

theorem graphMatter_isometry : IsEncoding graphMatter := by
  change (u ⊗ₖ w)ᴴ * (u ⊗ₖ w) = 1
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,u_isometry,w_isometry,
    Matrix.one_kronecker_one]

/-- Fixed support transport; the domain is advertised explicitly. -/
def codeToGraph : CMatrix (A × B) (Fin 36) := graphMatter * codeMatterᴴ

theorem support_transport : codeToGraph * codeMatter = graphMatter := by
  rw [codeToGraph,Matrix.mul_assoc,codeMatter_isometry,Matrix.mul_one]

/-- Every full complex matter density, hence every observable on its image,
commutes with the explicit Code8-to-tensor support adapter. -/
theorem code_density_transport (ρ : Density (Bond × Bond)) :
    codeToGraph * (Code8.encodeDensity (ρ.encode logicalMatter logicalMatter_isometry)).matrix *
      codeToGraphᴴ = (ρ.encode graphMatter graphMatter_isometry).matrix := by
  change (graphMatter*codeMatterᴴ) *
      (Code8.encoding Code8.edgeCoefficient * (logicalMatter*ρ.matrix*logicalMatterᴴ) *
        (Code8.encoding Code8.edgeCoefficient)ᴴ) * (graphMatter*codeMatterᴴ)ᴴ = _
  have he : Code8.encoding Code8.edgeCoefficient * (logicalMatter*ρ.matrix*logicalMatterᴴ) *
      (Code8.encoding Code8.edgeCoefficient)ᴴ = codeMatter*ρ.matrix*codeMatterᴴ := by
    simp only [codeMatter,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  change (graphMatter*codeMatterᴴ)*(codeMatter*ρ.matrix*codeMatterᴴ)*(codeMatter*graphMatterᴴ) =
    graphMatter*ρ.matrix*graphMatterᴴ
  calc
    _ = graphMatter*(codeMatterᴴ*codeMatter)*ρ.matrix*(codeMatterᴴ*codeMatter)*graphMatterᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [codeMatter_isometry]; simp

def schmidtVector (r : ℝ) : Bond × Bond → ℂ := fun p =>
  if p.1=p.2 then bondKet r p.1 else 0

theorem schmidt_unit (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∑ p, schmidtVector r p * star (schmidtVector r p) = 1 := by
  simpa [schmidtVector,bondNorm,Fintype.sum_prod_type,mul_ite,ite_mul] using
    (bondKet_norm r hr).1

def matterBond (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : Density (Bond × Bond) :=
  Density.pure (schmidtVector r) (schmidt_unit r hr)

/-- Ket-level state adapter from the same Schmidt state used in the actual
Code8 matter sector, using exactly the fixed local isometries u,w. -/
theorem graphMatter_schmidt (r : ℝ) :
    graphMatter *ᵥ schmidtVector r = fun p => ket r p.1 p.2 := by
  ext p
  rcases p with ⟨a,b⟩
  simp only [graphMatter,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,
    Fintype.sum_prod_type,schmidtVector,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,ket,bond,
    Matrix.mul_apply,Matrix.diagonal_apply,Matrix.transpose_apply,ite_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [bondKet,Matrix.kroneckerMap_apply,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

/-- Full all-complex encoded pure-state identity, derived entrywise before
using any entropy or purity readout. -/
theorem encode_pure_matrix {I J : Type*} [Fintype I] [Fintype J]
    (V : CMatrix J I) (v : I → ℂ) :
    V * Matrix.vecMulVec v (star v) * Vᴴ =
      Matrix.vecMulVec (V*ᵥv) (star (V*ᵥv)) := by
  ext p q
  simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,
    Matrix.conjTranspose_apply,Pi.star_apply,star_sum,star_mul,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matterBond_graph_state (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ((matterBond r hr).encode graphMatter graphMatter_isometry).matrix = (boundary r hr).matrix := by
  change graphMatter * Matrix.vecMulVec (schmidtVector r) (star (schmidtVector r)) * graphMatterᴴ = _
  rw [encode_pure_matrix,graphMatter_schmidt]
  rfl

theorem code_bond_boundary (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    codeToGraph *
      (Code8.encodeDensity ((matterBond r hr).encode logicalMatter logicalMatter_isometry)).matrix *
      codeToGraphᴴ = (boundary r hr).matrix := by
  rw [code_density_transport,matterBond_graph_state]

/-- Observable comparison alphabet is ALL complex matrices on the8-dimensional
(2x4) boundary. It includes every Hermitian/Born readout there. -/
theorem code_bond_readout (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (O : CMatrix (A × B) (A × B)) :
    Matrix.trace (O * (codeToGraph *
      (Code8.encodeDensity ((matterBond r hr).encode logicalMatter logicalMatter_isometry)).matrix *
      codeToGraphᴴ)) = Matrix.trace (O * (boundary r hr).matrix) := by
  rw [code_bond_boundary]


/-- Every edge capacity is also returned from an ACTUAL finite density.
Physical terminal legs use dimensions2,4; the internal leg uses the same tau. -/
def edgeSpace (e : Fin 3) : Type := Fin (![2,2,4] e)

instance edgeSpace_fintype (e : Fin 3) : Fintype (edgeSpace e) := by
  unfold edgeSpace
  infer_instance
instance edgeSpace_decidableEq (e : Fin 3) : DecidableEq (edgeSpace e) := by
  unfold edgeSpace
  infer_instance

def edgeDensity (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (e : Fin 3) : Density (edgeSpace e) := by
  refine Fin.cases (motive := fun e : Fin 3 => Density (edgeSpace e)) ?_ ?_ e
  · exact Capacity.uniformDensity 2 (by norm_num)
  · intro i
    refine Fin.cases (motive := fun i : Fin 2 => Density (edgeSpace i.succ)) ?_ ?_ i
    · exact tau r hr
    · intro j
      refine Fin.cases (motive := fun j : Fin 1 => Density (edgeSpace j.succ.succ)) ?_ ?_ j
      · exact Capacity.uniformDensity 4 (by norm_num)
      · intro empty
        exact Fin.elim0 empty


theorem full_capacity_ledgers (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (fun e => Capacity.c1 (edgeDensity r hr e)) = capacities (c1 r) ∧
    (fun e => Capacity.c2 (edgeDensity r hr e)) = capacities (c2 r) := by
  constructor <;> funext e <;> fin_cases e
  · exact (Capacity.uniform_capacities 2 (by norm_num)).1
  · exact (tau_capacities r hr).1
  · exact (Capacity.uniform_capacities 4 (by norm_num)).1
  · exact (Capacity.uniform_capacities 2 (by norm_num)).2
  · exact (tau_capacities r hr).2
  · exact (Capacity.uniform_capacities 4 (by norm_num)).2

theorem actual_capacity_bridge (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    |CutGraph.minCut graph terminals (region true false) (capacities (c1 r)) -
      CutGraph.minCut graph terminals (region true false) (capacities (c2 r))| ≤
      ∑ e : Fin 3, |Capacity.c1 (edgeDensity r hr e)-Capacity.c2 (edgeDensity r hr e)| := by
  have h := Capacity.density_graph_bridge graph terminals (region true false) (edgeDensity r hr)
  rw [(full_capacity_ledgers r hr).1,(full_capacity_ledgers r hr).2] at h
  exact h

theorem flat_capacities : c1 (1/2) = Real.log 2 ∧ c2 (1/2) = Real.log 2 := by
  have hl : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv]
  constructor <;> norm_num [c1,c2,bondPurity,hl] <;> linarith

/-- At the flat stationary point the internal edge TIES the smaller physical
leg. The nonflat unique-cut hypothesis is therefore meaningfully can-fail. -/
theorem flat_cut_tie :
    spinCut true false false false ≠ spinCut true false true false ∧
    FiniteCuts.cost (CutGraph.incidence graph terminals (region true false)
      (spinCut true false false false)) (capacities (c1 (1/2))) =
    FiniteCuts.cost (CutGraph.incidence graph terminals (region true false)
      (spinCut true false true false)) (capacities (c1 (1/2))) := by
  constructor
  · intro h
    have hh := congrArg (fun s : CutGraph.Cut terminals (region true false) => s.val 1) h
    norm_num [spinCut] at hh
  · rw [graph_spin_cost,graph_spin_cost,flat_capacities.1]
    simp [spinCost]

theorem flat_not_unique :
    capacities (c1 (1/2)) ∉ FiniteCuts.chamber
      (CutGraph.incidence graph terminals (region true false)) (spinCut true false true false) := by
  intro h
  have hlt := h _ flat_cut_tie.1
  rw [flat_cut_tie.2] at hlt
  exact (lt_irrefl _ hlt)

/-- Explicit nonempty construction endpoint. This is constructed data with
proofs, rather than a record whose fields assume the desired adapter laws. -/
theorem concrete_nonempty : ∃ (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1),
    r ∈ Set.Ioo (0:ℝ) (1/2) ∧
    0 < probability chosenSample ∧
    Matrix.trace (rawOperator (bondKet r) chosenSample) = (1/4:ℂ) ∧
    (boundary r hr).matrix = 4 • rawOperator (bondKet r) chosenSample ∧
    c2 r < c1 r ∧ deriv physicalEntropy r ≠ 0 ∧
    numerator r = (2+3*bondPurity r)/60 ∧
    denominator r = (3+2*bondPurity r)/60 := by
  refine ⟨(1/4:ℝ),by norm_num,by norm_num,?_,?_,?_,
    quarter_capacity_strict,actual_quarter_nonstationary.2,?_,?_⟩
  · exact (selected_raw_normalization (1/4) (by norm_num)).1
  · exact (selected_raw_normalization (1/4) (by norm_num)).2
  · exact selected_raw_matrix (1/4) (by norm_num)
  · exact (actual_moments (1/4) (by norm_num)).1
  · exact (actual_moments (1/4) (by norm_num)).2


/-- The certified region family is deliberately explicit and narrow. -/
def allowedRegions : Finset (Finset (Fin 4)) := {region true false}

/-- Actual normalized reduced state curve, in ambient physical basisA. Its
support is the fixed image of u; no square-root derivative is needed. -/
def reducedStateMatrix (r : ℝ) : CMatrix A A :=
  u * Matrix.diagonal (fun i => (probabilities r i : ℂ)) * uᴴ

def stateTangent : CMatrix A A :=
  u * Matrix.diagonal (fun i : Bond => ((![-1,1] : Bond → ℝ) i : ℂ)) * uᴴ

theorem actual_reduced_state (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (boundary r hr).marginalRight.matrix = reducedStateMatrix r := by
  rw [boundary_reduced]
  rfl

theorem probabilities_hasDerivAt (r : ℝ) (i : Bond) :
    HasDerivAt (fun t => probabilities t i) ((![-1,1] : Bond → ℝ) i) r := by
  fin_cases i
  · simpa [probabilities] using ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r))
  · simpa [probabilities] using hasDerivAt_id r

/-- Genuine matrix state derivative in the original boundary basis. -/
theorem reducedState_hasDerivAt (r : ℝ) : HasDerivAt reducedStateMatrix stateTangent r := by
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  have hd := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Bond)) =>
    (((probabilities_hasDerivAt r i).ofReal_comp).const_mul (u a i)).mul_const (star (u b i)))
  convert hd using 1 <;>
    simp [reducedStateMatrix,stateTangent,Matrix.mul_apply,Matrix.diagonal_apply,
      Matrix.conjTranspose_apply,mul_ite,ite_mul]

end SixBirdsQGGR.Integration.TensorGraph
