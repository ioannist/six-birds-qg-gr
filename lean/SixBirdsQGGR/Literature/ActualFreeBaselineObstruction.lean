import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualFreeReadoutWitness


/-!
P6292 SOURCE ONLY. ROOT owns all compiler and axiom qualification.

The native four-amplitude determinant is 1-Lipschitz on the unit sphere.
Its distance from every normalized product vector is therefore at least
the SAME actual positive readout epsilon constructed by P6291.
No partial-transpose spectrum or negativity identification is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped Topology InnerProductSpace BigOperators ComplexConjugate
namespace SixBirdsQGGR.Literature.ActualFreeBaselineObstruction.ProductDistance
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer

/-- Antilinear spin flip with signs selected so its inner product is the
polarization of the ORIGINAL native determinant `spinDet`. -/
def spinFlip (v : Spin) : Spin :=
  WithLp.toLp 2 (fun ij =>
    if ij.1=0 then
      if ij.2=0 then conj (v (1,1)) else -conj (v (1,0))
    else
      if ij.2=0 then -conj (v (0,1)) else conj (v (0,0)))

theorem spin_flip_norm (v : Spin) : ‖spinFlip v‖=‖v‖ := by
  have hs : ‖spinFlip v‖^2=‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [spinFlip,Fintype.sum_prod_type,Fin.sum_univ_succ] <;> ring
  nlinarith [norm_nonneg (spinFlip v),norm_nonneg v]

/-- Direct coordinate expansion; the two conjugations cancel. -/
theorem spin_flip_inner (v w : Spin) :
    inner ℂ (spinFlip v) w=
      v (1,1)*w (0,0)-v (1,0)*w (0,1)-v (0,1)*w (1,0)+v (0,0)*w (1,1) := by
  simp [PiLp.inner_apply,spinFlip,Fintype.sum_prod_type,Fin.sum_univ_succ,
    RCLike.inner_apply'] <;> ring

/-- Independent quadratic polarization law, valid for EVERY two vectors,
without normalization or a source/readout hypothesis. -/
theorem spin_det_difference_identity (v w : Spin) :
    (2:ℂ)*(spinDet v-spinDet w)=
      inner ℂ (spinFlip (v-w)) v+inner ℂ (spinFlip w) (v-w) := by
  rw [spin_flip_inner,spin_flip_inner]
  simp only [spinDet,PiLp.sub_apply]
  ring

/-- The exact general norm budget, prior to restriction to the unit sphere. -/
theorem twice_spin_det_difference_norm_le (v w : Spin) :
    2*‖spinDet v-spinDet w‖≤(‖v‖+‖w‖)*‖v-w‖ := by
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (spinFlip (v-w)) v
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) (spinFlip w) (v-w)
  rw [spin_flip_norm] at h₁ h₂
  calc
    2*‖spinDet v-spinDet w‖=‖(2:ℂ)*(spinDet v-spinDet w)‖ := by
      simp only [norm_mul,Complex.norm_ofNat]
    _ = ‖inner ℂ (spinFlip (v-w)) v+inner ℂ (spinFlip w) (v-w)‖ := by
      rw [spin_det_difference_identity]
    _ ≤ ‖inner ℂ (spinFlip (v-w)) v‖+‖inner ℂ (spinFlip w) (v-w)‖ :=
      norm_add_le _ _
    _ ≤ ‖v-w‖*‖v‖+‖w‖*‖v-w‖ := add_le_add h₁ h₂
    _ = (‖v‖+‖w‖)*‖v-w‖ := by ring

theorem spin_det_difference_norm_le {v w : Spin} (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ‖spinDet v-spinDet w‖≤‖v-w‖ := by
  have h := twice_spin_det_difference_norm_le v w
  rw [hv,hw] at h
  linarith

/-- Also records the literal readout Lipschitz law, with constant ONE. -/
theorem spin_det_readout_lipschitz {v w : Spin} (hv : ‖v‖=1) (hw : ‖w‖=1) :
    |‖spinDet v‖-‖spinDet w‖|≤dist v w := by
  rw [dist_eq_norm]
  exact (abs_norm_sub_norm_le (spinDet v) (spinDet w)).trans
    (spin_det_difference_norm_le hv hw)

/-- Arbitrary complex local amplitudes, with no reality/positivity or
individual normalization restriction. -/
def productSpin (a b : Fin 2 → ℂ) : Spin :=
  WithLp.toLp 2 (fun ij =>a ij.1*b ij.2)

def IsProduct (w : Spin) : Prop :=
  ∃ a b : Fin 2 → ℂ,w=productSpin a b

theorem product_spin_det (a b : Fin 2 → ℂ) : spinDet (productSpin a b)=0 := by
  simp only [spinDet,productSpin,PiLp.toLp_apply]
  ring

theorem is_product_det_zero {w : Spin} (hw : IsProduct w) : spinDet w=0 := by
  rcases hw with ⟨a,b,rfl⟩
  exact product_spin_det a b

/-- An arbitrary global scalar and arbitrary local diagonal scalars are
absorbed into the factors. In particular ALL unit-modulus global/local
phase choices are included, with no special phase convention. -/
theorem phased_product_is_product (z : ℂ) (phaseA phaseB a b : Fin 2 → ℂ) :
    IsProduct (z • productSpin (fun i =>phaseA i*a i) (fun j =>phaseB j*b j)) := by
  refine ⟨(fun i =>z*(phaseA i*a i)),(fun j =>phaseB j*b j),?_⟩
  apply PiLp.ext
  intro ij
  simp [productSpin,PiLp.smul_apply,smul_eq_mul,mul_assoc]

/-- Native readout returns to distance from EVERY normalized product
amplitude vector, including all complex factor and phase choices. -/
theorem spin_det_le_product_distance {v w : Spin} (hv : ‖v‖=1)
    (hw : ‖w‖=1) (hproduct : IsProduct w) : ‖spinDet v‖≤dist v w := by
  have h := spin_det_difference_norm_le hv hw
  rw [is_product_det_zero hproduct,sub_zero] at h
  simpa only [dist_eq_norm] using h

/-- Actual successful source-Fock projection and its conditional
normalization, rather than an arbitrary replacement four-vector. -/
theorem actual_conditional_product_distance
    (U : SourceModeFockIsometry.OneParticle ≃ₗᵢ[ℂ] SourceModeFockIsometry.OneParticle)
    (out input : Branch → Fin 2 → SourceModeFockIsometry.OneParticle) (N : ℕ)
    (hp : 0<successProbability U out input N) (w : Spin)
    (hw : ‖w‖=1) (hproduct : IsProduct w) :
    conditionalDeterminantReadout U out input N≤dist (conditionalSpin U out input N) w := by
  exact spin_det_le_product_distance (conditional_spin_normalized U out input N hp) hw hproduct

/-- Direct ORIGINAL P6227 return. Every original N/K, attained real
maximum, common epsilon/p before every mass, orthonormal sharp packet,
closed-support timelike and radius/time clause is retained. The ONLY new
conclusion is distance at least the SAME epsilon from EVERY norm-one
product, on that actual normalized source-Fock conditional branch. -/
theorem actual_positive_timelike_product_distance_all_mass (N : ℕ) (hN : 1≤N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1)≤K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6),0<‖actualDet (K^4) (K^6) (K^5) N theta‖ ∧
      (∀ t ∈ Icc (3*K^6) (4*K^6),
        ‖actualDet (K^4) (K^6) (K^5) N t‖≤‖actualDet (K^4) (K^6) (K^5) N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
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
          dist x y<theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 ∧
        ∀ w : Spin,‖w‖=1 → IsProduct w →
          epsilon≤dist (conditionalSpin (freeUnitary m (theta/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N) w := by
  obtain ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,hall⟩ :=
    SixBirdsQGGR.Literature.ActualFreeReadoutWitness.actual_positive_timelike_readout_all_mass
      N hN hK
  refine ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,?_⟩
  intro m hm
  obtain ⟨hr,hprob,hnorm,horth,hsep,htime,hradius,hratio⟩ := hall m hm
  refine ⟨hr,hprob,hnorm,horth,hsep,htime,hradius,hratio,?_⟩
  intro w hw hproduct
  rw [← hr]
  exact spin_det_le_product_distance hnorm hw hproduct

end SixBirdsQGGR.Literature.ActualFreeBaselineObstruction.ProductDistance
end



noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualFreeBaselineObstruction.Eq79
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness

/-- The positive real amplitude printed in Eq80, whose square is the
displayed Eq79 scale. Fixed units G=hbar=c=1; M is total object mass. -/
def printedAmplitude (m M R T d : ℝ) : ℝ :=
  (6/25:ℝ)*m^2*M^3*R*T/d

def printedScale (m M R T d : ℝ) : ℝ :=
  (printedAmplitude m M R T d)^2

/-- Exact substitution of the original physical source scales. -/
theorem original_printed_amplitude (N : ℕ) {K m : ℝ}
    (hK : 0 < K) (hm : 0 < m) (theta : ℝ) :
    printedAmplitude m ((N:ℝ)*m) (K^4/m) (theta/m) (K^5/m) =
      (6/25:ℝ)*(N:ℝ)^3*m^4*theta/K := by
  unfold printedAmplitude
  field_simp [hm.ne',hK.ne']
  <;> ring

/-- The bound is on the literal displayed scale, not on a full interacting
output or a perturbative remainder. -/
theorem original_printed_scale_bound (N : ℕ) {K m theta : ℝ}
    (hK : 0 < K) (hm : 0 < m) (htheta0 : 0 ≤ theta)
    (htheta : theta ≤ 4*K^6) :
    printedScale m ((N:ℝ)*m) (K^4/m) (theta/m) (K^5/m) ≤
      (576/625:ℝ)*(N:ℝ)^6*m^8*K^10 := by
  have hcoeff : 0 ≤ (6/25:ℝ)*(N:ℝ)^3*m^4/K := by positivity
  have ha := mul_le_mul_of_nonneg_left htheta hcoeff
  have ha0 : 0 ≤ (6/25:ℝ)*(N:ℝ)^3*m^4*theta/K := by positivity
  have hbound : (6/25:ℝ)*(N:ℝ)^3*m^4*theta/K ≤
      (24/25:ℝ)*(N:ℝ)^3*m^4*K^5 := by
    convert ha using 1 <;> field_simp [hK.ne'] <;> ring
  have hsquare := mul_self_le_mul_self ha0 hbound
  unfold printedScale
  rw [original_printed_amplitude N hK hm]
  convert hsquare using 1 <;> ring

/-- A constructive small mass choice after an independent positive readout
budget has been obtained. No explicit eighth root or stronger heat bound is
needed for this original existential comparison. -/
theorem positive_mass_makes_scale_small {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ C*m^8 ≤ B/100 := by
  let m : ℝ := min 1 (B/(100*(C+1)))
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmb : m ≤ B/(100*(C+1)) := min_le_right _ _
  have hlinear : m*(100*(C+1)) ≤ B :=
    (le_div_iff₀ (by positivity : 0 < 100*(C+1))).mp hmb
  have hp7 : m^7 ≤ 1 := pow_le_one₀ hm.le hm1
  have hp8 : m^8 ≤ m := by
    calc
      m^8 = m*m^7 := by ring
      _ ≤ m*1 := mul_le_mul_of_nonneg_left hp7 hm.le
      _ = m := mul_one m
  refine ⟨m,hm,hm1,?_⟩
  have hproduct := mul_le_mul_of_nonneg_left hp8 hC
  nlinarith

theorem original_weak_coupling (N : ℕ) {K m : ℝ}
    (hK : 1000*((N:ℝ)+1) ≤ K) (hm : 0 < m) (hm1 : m ≤ 1) :
    ((N:ℝ)*m)/(K^4/m) = (N:ℝ)*m^2/K^4 ∧
      (N:ℝ)*m^2/K^4 < 1/(1000*K^3) := by
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hK0 : 0 < K := by linarith
  have hm2 : m^2 ≤ 1 := pow_le_one₀ hm.le hm1
  constructor
  · field_simp [hm.ne',hK0.ne']
    <;> ring
  · calc
      (N:ℝ)*m^2/K^4 ≤ (N:ℝ)/K^4 := by
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ < 1/(1000*K^3) := by
        apply (div_lt_div_iff₀ (by positivity : 0 < K^4)
          (by positivity : 0 < 1000*K^3)).mpr
        have h := mul_lt_mul_of_pos_right (show 1000*(N:ℝ) < K by linarith)
          (pow_pos hK0 3)
        nlinarith

/-- Original actual-source comparison. A common positive readout/success
budget is chosen BEFORE the physical mass. The literal printed Eq79 scale
can then be made smaller by a factor100 while original geometry, occupations,
timelike supports and actual normalized source return remain unchanged. -/
theorem actual_readout_dominates_printed_scale (N : ℕ) (hN : 1 ≤ N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1) ≤ K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6), ∃ B > 0,
      (∀ m : ℝ, 0 < m →
        B ≤ conditionalDeterminantReadout (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N ∧
        2*B ≤ successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N ∧
        ‖conditionalSpin (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
        (∀ branch, Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
        (∀ i j : Fin 4, i≠j → 2*(K^4/m)<
          dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
            (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
        (∀ i j : Fin 4, ∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y<theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2) ∧
      ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
        printedScale m ((N:ℝ)*m) (K^4/m) (theta/m) (K^5/m) ≤ B/100 ∧
        (N:ℝ)*m^2/K^4 < 1/(1000*K^3) := by
  obtain ⟨theta,htheta,hdet,hmax,epsilon,hepsilon,p,hp,hall⟩ :=
    actual_positive_timelike_readout_all_mass N hN hK
  have hK0 : 0 < K := by
    have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    linarith
  let B : ℝ := min epsilon (p/2)
  have hB : 0 < B := lt_min hepsilon (by positivity)
  have hBe : B ≤ epsilon := min_le_left _ _
  have hBp : 2*B ≤ p := by
    have h := min_le_right epsilon (p/2)
    change B ≤ p/2 at h
    linarith
  refine ⟨theta,htheta,B,hB,?_,?_⟩
  · intro m hm
    obtain ⟨hr,hs,hnorm,horth,hsep,htime,hradius,hspeed⟩ := hall m hm
    exact ⟨hr.symm ▸ hBe,hs.symm ▸ hBp,hnorm,horth,hsep,htime,hradius,hspeed⟩
  · obtain ⟨m,hm,hm1,hsmall⟩ :=
      positive_mass_makes_scale_small
        (show 0 ≤ (576/625:ℝ)*(N:ℝ)^6*K^10 by positivity) hB
    refine ⟨m,hm,hm1,?_,(original_weak_coupling N hK hm hm1).2⟩
    have htheta0 : 0 ≤ theta := le_trans (by positivity) htheta.1
    have hb := original_printed_scale_bound N hK0 hm htheta0 htheta.2
    have hs : (576/625:ℝ)*(N:ℝ)^6*m^8*K^10 =
        ((576/625:ℝ)*(N:ℝ)^6*K^10)*m^8 := by ring
    exact hb.trans (hs.symm ▸ hsmall)

end SixBirdsQGGR.Literature.ActualFreeBaselineObstruction.Eq79
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.ActualFreeBaselineObstruction
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open ProductDistance Eq79

/-- Direct original-source product-baseline error relative to the literal
printed signal scale, at the SAME theta,m,B and actual normalized spin.
Every normalized complex product comparator is covered. -/
theorem actual_product_error_dominates_printed_scale (N : ℕ) (hN : 1 ≤ N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1) ≤ K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6), ∃ B > 0, ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
      B ≤ conditionalDeterminantReadout (freeUnitary m (theta/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N ∧
      2*B ≤ successProbability (freeUnitary m (theta/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N ∧
      ‖conditionalSpin (freeUnitary m (theta/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
        (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
      (∀ branch, Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
      (∀ i j : Fin 4, i≠j → 2*(K^4/m)<
        dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
          (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
      (∀ i j : Fin 4, ∀ x y : Source.Space,
        x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
        y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
        dist x y<theta/m) ∧
      m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 ∧
      (N:ℝ)*m^2/K^4 < 1/(1000*K^3) ∧
      printedScale m ((N:ℝ)*m) (K^4/m) (theta/m) (K^5/m) ≤ B/100 ∧
      ∀ w : Spin, ‖w‖=1 → IsProduct w →
        B ≤ dist (conditionalSpin (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N) w ∧
        100*printedScale m ((N:ℝ)*m) (K^4/m) (theta/m) (K^5/m) ≤
          dist (conditionalSpin (freeUnitary m (theta/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
            (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N) w := by
  obtain ⟨theta,htheta,B,hB,hall,m,hm,hm1,hsmall,hweak⟩ :=
    actual_readout_dominates_printed_scale N hN hK
  obtain ⟨hr,hs,hnorm,horth,hsep,htime,hradius,hratio⟩ := hall m hm
  refine ⟨theta,htheta,B,hB,m,hm,hm1,hr,hs,hnorm,horth,hsep,htime,
    hradius,hratio,hweak,hsmall,?_⟩
  intro w hw hproduct
  have hd : B ≤ dist (conditionalSpin (freeUnitary m (theta/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N) w :=
    hr.trans (spin_det_le_product_distance hnorm hw hproduct)
  exact ⟨hd,by linarith⟩

end SixBirdsQGGR.Literature.ActualFreeBaselineObstruction
end
