import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.StationaryWickOrbitReturn

/-!
ROOT integration of the frozen P6274 construction. Qualification is recorded in the owning proof receipt.

The coefficient below is identified by an existing proved boundary of the
independent raw four-spatial-vertex selected graph orbit. It is not an assumed
Wick/coefficient equality. The comparator uses the SAME actual sphere vertices
and their proved positive Coulomb threshold, with every sourceQ factor retained.

Scope: the selected stationary-external MASS topology and its Eq57 -> Eq60
replacement, including the squared coefficient used in Eq54. No assertion about
the sign/value of the full interacting W or its normalized entanglement.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open Set Filter MeasureTheory
open scoped Topology

namespace SixBirdsQGGR.Literature.PublishedMassRefutation

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

/- The independent leverage law is complex norm algebra. Its applicability
input is supplied below by the accepted actual-source suppression theorem. -/

/-- An arbitrary unit phase on the squared Coulomb comparator. This includes
the paper's i-squared comparator and all squares of unit line phases. -/
def phaseSquare (Q : ℂ) (A : ℝ) (zeta : ℂ) : ℂ := Q * zeta * (A : ℂ)^2

theorem phaseSquare_norm (Q : ℂ) {A : ℝ} (hA : 0 ≤ A)
    (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    ‖phaseSquare Q A zeta‖ = ‖Q‖ * A^2 := by
  simp only [phaseSquare, norm_mul, norm_pow, hzeta, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]

theorem phaseSquare_norm_positive {Q : ℂ} (hQ : 0 < ‖Q‖)
    {A : ℝ} (hA : 0 < A) (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    0 < ‖phaseSquare Q A zeta‖ := by
  rw [phaseSquare_norm Q hA.le zeta hzeta]
  positivity

theorem squared_coefficient_norm_le (Q «I» : ℂ) {A eta : ℝ}
    (hA : 0 ≤ A) (heta : 0 ≤ eta) (hI : ‖«I»‖ ≤ eta * A)
    (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    ‖Q * «I»^2‖ ≤ eta^2 * ‖phaseSquare Q A zeta‖ := by
  have hs : ‖«I»‖^2 ≤ (eta*A)^2 := pow_le_pow_left₀ (norm_nonneg «I») hI 2
  calc
    ‖Q * «I»^2‖ = ‖Q‖ * ‖«I»‖^2 := by rw [norm_mul, norm_pow]
    _ ≤ ‖Q‖ * (eta*A)^2 := mul_le_mul_of_nonneg_left hs (norm_nonneg Q)
    _ = eta^2 * ‖phaseSquare Q A zeta‖ := by
      rw [phaseSquare_norm Q hA zeta hzeta]
      ring

theorem squared_coefficient_relative_error (Q «I» : ℂ) (hQ : 0 < ‖Q‖)
    {A eta : ℝ} (hA : 0 < A) (heta : 0 ≤ eta) (hI : ‖«I»‖ ≤ eta*A)
    (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    1-eta^2 ≤ ‖Q*«I»^2-phaseSquare Q A zeta‖ / ‖phaseSquare Q A zeta‖ := by
  have hT := phaseSquare_norm_positive hQ hA zeta hzeta
  have hsmall := squared_coefficient_norm_le Q «I» hA.le heta hI zeta hzeta
  have hr := norm_sub_norm_le (phaseSquare Q A zeta) (Q*«I»^2)
  rw [norm_sub_rev] at hr
  apply (le_div_iff₀ hT).mpr
  nlinarith

theorem squared_line_phase (Q : ℂ) (A : ℝ) (zeta : ℂ) :
    phaseSquare Q A (zeta^2) = Q*(zeta*(A:ℂ))^2 := by
  unfold phaseSquare
  ring

theorem printed_i_squared_phase (Q : ℂ) (A : ℝ) :
    phaseSquare Q A (-1) = Q*(Complex.I*(A:ℂ))^2 := by
  simp only [phaseSquare, mul_pow, Complex.I_sq]
  ring

/- Source normalization and the transposed actual edge. No normalization or
physical parameter relation is inserted as an assumption about the answer. -/

def sourceQReal (m hbar c : ℝ) (N : ℕ) : ℝ :=
  4*m^6*(N:ℝ)^2/(hbar^6*c^2)

theorem sourceQReal_cast (m hbar c : ℝ) (N : ℕ) :
    (sourceQReal m hbar c N : ℂ) = StationaryWickOrbitReturn.sourceQ m hbar c N := by
  change ((4*m^6*(N:ℝ)^2/(hbar^6*c^2):ℝ):ℂ)=
    4*(m:ℂ)^6*(N:ℂ)^2/((hbar:ℂ)^6*(c:ℂ)^2)
  push_cast <;> rfl

theorem sourceQReal_positive {m hbar c : ℝ} (hm : 0 < m)
    (hh : 0 < hbar) (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    0 < sourceQReal m hbar c N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold sourceQReal
  positivity

theorem sourceQ_norm {m hbar c : ℝ} (hm : 0 < m)
    (hh : 0 < hbar) (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    ‖StationaryWickOrbitReturn.sourceQ m hbar c N‖ = sourceQReal m hbar c N := by
  rw [← sourceQReal_cast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sourceQReal_positive hm hh hc hN)]

theorem sourceQ_norm_positive {m hbar c : ℝ} (hm : 0 < m)
    (hh : 0 < hbar) (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    0 < ‖StationaryWickOrbitReturn.sourceQ m hbar c N‖ := by
  rw [sourceQ_norm hm hh hc hN]
  exact sourceQReal_positive hm hh hc hN

/-- Earned symmetry of the SAME actual normalized Coulomb pair measure. -/
theorem coulomb_J_swap (G M R : ℝ) (centers : Fin 4 → Source.Space) (i j : Fin 4) :
    Coulomb.J G M R centers i j = Coulomb.J G M R centers j i := by
  unfold Coulomb.J Coulomb.pairMeasure
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact ae_of_all _ (fun p => by
    simp (config := {congrConsts := false}) [Coulomb.coulombKernel, dist_comm,
      mul_comm, mul_left_comm, mul_assoc])

/-- The uniquely identified raw-orbit boundary expression. The j/i order is
the actual raw source theorem's order; it is not silently reversed. -/
def boundaryCoefficient {m hbar c G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hL : 0 < L) (i j : Fin 4) (N : ℕ) : ℂ :=
  StationaryWickOrbitReturn.sourceQ m hbar c N *
    (Counterexample.sourceLine centers hG hM hR (div_pos (mul_pos hm hc) hh)
      hL.le j i)^2

theorem raw_orbit_tendsto_boundary {m hbar c G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hL : 0 < L) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (N : ℕ) :
    Tendsto (fun eps : ℝ => StationaryWickOrbitReturn.rawMassOrbit m hbar c G M R L eps centers i j N)
      (𝓝[>] 0) (𝓝 (boundaryCoefficient hm hh hc centers hG hM hR hL i j N)) := by
  exact StationaryWickOrbitReturn.actual_raw_mass_orbit_boundary hm hh hc hL.le centers hG hM hR i j hsep N

/-- The actual transposed response threshold is the exact J used by the
coefficient comparator. This explicitly pays the orientation/normalization join. -/
theorem raw_edge_threshold_tendsto {m hbar c G M R : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) :
    Tendsto (fun eps : ℝ => Uniform.response (StationaryWickOrbitReturn.physicalGamma m hbar c) eps
      (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)
      (StationaryWickOrbitReturn.physicalGamma m hbar c)) (𝓝[>] 0)
      (𝓝 (Coulomb.J G M R centers i j : ℂ)) := by
  have h := actual_threshold_coulomb centers hG hM hR j i
    (by simpa only [dist_comm] using hsep) (StationaryWickOrbitReturn.physicalGamma m hbar c)
  simpa only [coulomb_J_swap G M R centers j i] using h

/-- Actual source comparison: the suppression estimate is DERIVED from the
accepted actual vertices/Plancherel/Coulomb theorem, not supplied by a record. -/
theorem source_mass_boundary_comparison {m hbar c G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hL : 0 < L) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) {N : ℕ} (hN : 0 < N)
    (zeta : ℂ) (hzeta : ‖zeta‖ = 1) :
    let J := Coulomb.J G M R centers i j
    let eta := Counterexample.eta (StationaryWickOrbitReturn.physicalGamma m hbar c) L R
      (dist (centers i) (centers j))
    let beta := boundaryCoefficient hm hh hc centers hG hM hR hL i j N
    let target := phaseSquare (StationaryWickOrbitReturn.sourceQ m hbar c N) (L*J) zeta
    0 < J ∧ 0 < ‖target‖ ∧ ‖beta‖ ≤ eta^2*‖target‖ ∧
      1-eta^2 ≤ ‖beta-target‖/‖target‖ := by
  dsimp only
  have hg : 0 < StationaryWickOrbitReturn.physicalGamma m hbar c := div_pos (mul_pos hm hc) hh
  have hJ := Coulomb.J_positive centers hG hM hR i j hsep
  have hA := mul_pos hL hJ
  have hQ := sourceQ_norm_positive hm hh hc hN
  have heta : 0 ≤ Counterexample.eta (StationaryWickOrbitReturn.physicalGamma m hbar c) L R
      (dist (centers i) (centers j)) := by
    unfold Counterexample.eta
    positivity
  have hs := Counterexample.source_suppression centers hG hM hR hg hL j i
    (by simpa only [dist_comm] using hsep)
  rw [coulomb_J_swap G M R centers j i, dist_comm] at hs
  have hI := (div_le_iff₀ hA).mp hs
  refine ⟨hJ, phaseSquare_norm_positive hQ hA zeta hzeta, ?_, ?_⟩
  · exact squared_coefficient_norm_le (StationaryWickOrbitReturn.sourceQ m hbar c N) _ hA.le heta hI zeta hzeta
  · exact squared_coefficient_relative_error (StationaryWickOrbitReturn.sourceQ m hbar c N) _
      hQ hA heta hI zeta hzeta

/- The actual positive-occupation source family. The natural index n is NOT
the occupation N: the physical occupation is n+1. G=hbar=c=1 is fixed throughout;
no general-unit rescaling theorem is asserted by this formal family. -/

theorem family_parameter_dictionary (n : ℕ) (K : ℝ) :
    StationaryWickOrbitReturn.physicalGamma (Counterexample.familyGamma n K) 1 1 =
        Counterexample.familyGamma n K ∧
    Counterexample.familyMass n K = ((n+1:ℕ):ℝ)*Counterexample.familyGamma n K ∧
    Counterexample.familyDuration n K = K^3*Counterexample.familyRadius n K := by
  constructor
  · change Counterexample.familyGamma n K*1/1=Counterexample.familyGamma n K
    rw [mul_one,div_one]
  · constructor <;> rfl

/-- Exact quantitative source restrictions, reusing the accepted family.
These conditions grant the stationary external premise; they do not grant the
additional response-flatness premise being tested. -/
theorem family_source_restrictions (n : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) :
    Counterexample.familyGamma n K * Counterexample.familyRadius n K = K^8 ∧
    Counterexample.familyGamma n K * Counterexample.familyDuration n K = K^11 ∧
    Counterexample.familyDuration n K /
      (Counterexample.familyGamma n K * Counterexample.familyRadius n K^2) = 1/K^5 ∧
    dist (Counterexample.familyCenters n K i) (Counterexample.familyCenters n K j) +
      2*Counterexample.familyRadius n K < Counterexample.familyDuration n K ∧
    0 < Counterexample.familyMass n K / Counterexample.familyRadius n K ∧
    Counterexample.familyMass n K / Counterexample.familyRadius n K < 1 ∧
    0 < Counterexample.claimedAmplitude n K ∧ Counterexample.claimedAmplitude n K < 1 := by
  have hs := Counterexample.family_scales n hK
  have hw := Counterexample.family_weak_coupling n hK
  have ha := Counterexample.family_claimed_amplitude n hK
  exact ⟨hs.1, hs.2.1, hs.2.2, Counterexample.family_timelike n hK i j,
    hw.2.1, hw.2.2, ha.2.1, ha.2.2⟩

def familyRawMassOrbit (n : ℕ) (K eps : ℝ) (i j : Fin 4) : ℂ :=
  StationaryWickOrbitReturn.rawMassOrbit (Counterexample.familyGamma n K) 1 1 1
    (Counterexample.familyMass n K) (Counterexample.familyRadius n K)
    (Counterexample.familyDuration n K) eps (Counterexample.familyCenters n K) i j (n+1)

def familyBoundary (n : ℕ) {K : ℝ} (hK : 1000 ≤ K) (i j : Fin 4) : ℂ :=
  let hp := Counterexample.family_positive n hK
  boundaryCoefficient hp.1 (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    (Counterexample.familyCenters n K) (by norm_num : (0:ℝ)<1)
    hp.2.1 hp.2.2.1 hp.2.2.2 i j (n+1)

def familyTarget (n : ℕ) (K : ℝ) (i j : Fin 4) (zeta : ℂ) : ℂ :=
  phaseSquare (StationaryWickOrbitReturn.sourceQ (Counterexample.familyGamma n K) 1 1 (n+1))
    (Counterexample.familyDuration n K * Coulomb.J 1 (Counterexample.familyMass n K)
      (Counterexample.familyRadius n K) (Counterexample.familyCenters n K) i j) zeta

theorem family_raw_orbit_tendsto (n : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) :
    Tendsto (fun eps : ℝ => familyRawMassOrbit n K eps i j) (𝓝[>] 0)
      (𝓝 (familyBoundary n hK i j)) := by
  have hp := Counterexample.family_positive n hK
  exact raw_orbit_tendsto_boundary hp.1 (by norm_num) (by norm_num)
    (Counterexample.familyCenters n K) (by norm_num) hp.2.1 hp.2.2.1 hp.2.2.2
    i j (Counterexample.family_separated n hK i j hij) (n+1)

theorem family_mass_coefficient_comparison (n : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖=1) :
    0 < Coulomb.J 1 (Counterexample.familyMass n K) (Counterexample.familyRadius n K)
      (Counterexample.familyCenters n K) i j ∧
    0 < ‖familyTarget n K i j zeta‖ ∧
    ‖familyBoundary n hK i j‖ ≤ (162/K^3)^2*‖familyTarget n K i j zeta‖ ∧
    1-(162/K^3)^2 ≤
      ‖familyBoundary n hK i j-familyTarget n K i j zeta‖/‖familyTarget n K i j zeta‖ := by
  have hp := Counterexample.family_positive n hK
  have hg := (family_parameter_dictionary n K).1
  have hs := source_mass_boundary_comparison (hbar:=1) (c:=1) (G:=1)
    hp.1 (by norm_num) (by norm_num)
    (Counterexample.familyCenters n K) (by norm_num) hp.2.1 hp.2.2.1 hp.2.2.2
    i j (Counterexample.family_separated n hK i j hij) (Nat.succ_pos n) zeta hzeta
  dsimp only at hs
  rw [hg] at hs
  have he := Counterexample.family_eta_bound n hK i j
  have hgamma := hp.1
  have hR := hp.2.2.1
  have hL := hp.2.2.2
  have he0 : 0 ≤ Counterexample.eta (Counterexample.familyGamma n K)
      (Counterexample.familyDuration n K) (Counterexample.familyRadius n K)
      (dist (Counterexample.familyCenters n K i) (Counterexample.familyCenters n K j)) := by
    unfold Counterexample.eta
    positivity
  have he2 := pow_le_pow_left₀ he0 he 2
  refine ⟨hs.1, hs.2.1, ?_, ?_⟩
  · exact hs.2.2.1.trans (mul_le_mul_of_nonneg_right he2 (norm_nonneg _))
  · have hlower : 1-(162/K^3)^2 ≤
        1-(Counterexample.eta (Counterexample.familyGamma n K)
          (Counterexample.familyDuration n K) (Counterexample.familyRadius n K)
          (dist (Counterexample.familyCenters n K i) (Counterexample.familyCenters n K j)))^2 := by
      linarith
    exact hlower.trans hs.2.2.2

theorem family_error_lower_gt_half {K : ℝ} (hK : 1000 ≤ K) :
    (1:ℝ)/2 < 1-(162/K^3)^2 := by
  have hk : 0 < K := by linarith
  have hp : K ≤ K^3 := le_self_pow₀ (by linarith : 1 ≤ K) (by decide)
  have he0 : 0 ≤ 162/K^3 := by positivity
  have he : 162/K^3 < (1:ℝ)/2 := by
    apply (div_lt_iff₀ (by positivity : 0 < K^3)).mpr
    nlinarith
  have hm := mul_pos (show 0 < (1:ℝ)/2-162/K^3 by linarith)
    (show 0 < (1:ℝ)/2+162/K^3 by positivity)
  nlinarith

/-- Main return: SAME raw source, SAME literal regulator, SAME actual threshold,
and an order-one error in its selected squared MASS coefficient. The conclusion
holds for every unit comparator phase at every source-family n,K,i,j specified.
No flatness, Wick equality, coefficient estimate, or desired conclusion is a
hypothesis. Only the source's explicitly granted stationary prescription is used
in the underlying raw graph definition. -/
theorem actual_published_mass_refutation (n : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖=1) :
    let hp := Counterexample.family_positive n hK
    let centers := Counterexample.familyCenters n K
    let gamma := Counterexample.familyGamma n K
    let J := Coulomb.J 1 (Counterexample.familyMass n K)
      (Counterexample.familyRadius n K) centers i j
    Tendsto (fun eps : ℝ => familyRawMassOrbit n K eps i j) (𝓝[>] 0)
      (𝓝 (familyBoundary n hK i j)) ∧
    Tendsto (fun eps : ℝ => Uniform.response gamma eps
      (Source.vertex centers (by norm_num : (0:ℝ)<1) hp.2.1 hp.2.2.1 j)
      (Source.vertex centers (by norm_num : (0:ℝ)<1) hp.2.1 hp.2.2.1 i) gamma)
      (𝓝[>] 0) (𝓝 (J:ℂ)) ∧
    0 < J ∧ 0 < ‖familyTarget n K i j zeta‖ ∧
    ‖familyBoundary n hK i j‖ ≤ (162/K^3)^2*‖familyTarget n K i j zeta‖ ∧
    1-(162/K^3)^2 ≤
      ‖familyBoundary n hK i j-familyTarget n K i j zeta‖/‖familyTarget n K i j zeta‖ ∧
    (1:ℝ)/2 <
      ‖familyBoundary n hK i j-familyTarget n K i j zeta‖/‖familyTarget n K i j zeta‖ := by
  dsimp only
  have hp := Counterexample.family_positive n hK
  have hc := family_mass_coefficient_comparison n hK i j hij zeta hzeta
  refine ⟨family_raw_orbit_tendsto n hK i j hij, ?_, hc.1, hc.2.1, hc.2.2.1,
    hc.2.2.2, lt_of_lt_of_le (family_error_lower_gt_half hK) hc.2.2.2⟩
  have ht := raw_edge_threshold_tendsto (m := Counterexample.familyGamma n K)
    (hbar := 1) (c := 1) (G:=1) (Counterexample.familyCenters n K) (by norm_num)
    hp.2.1 hp.2.2.1 i j (Counterexample.family_separated n hK i j hij)
  simpa only [(family_parameter_dictionary n K).1] using ht

/-- At sufficiently small POSITIVE epsilon the actual regulated raw source
already has relative error >1/2. No exchange of K -> infinity and epsilon -> 0
is claimed: n,K and the branch pair are fixed before the regulator limit. -/
theorem eventually_regulated_mass_error_gt_half (n : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖=1) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0,
      (1:ℝ)/2 < ‖familyRawMassOrbit n K eps i j-familyTarget n K i j zeta‖ /
        ‖familyTarget n K i j zeta‖ := by
  have ht := family_raw_orbit_tendsto n hK i j hij
  have he := family_mass_coefficient_comparison n hK i j hij zeta hzeta
  have hlim := lt_of_lt_of_le (family_error_lower_gt_half hK) he.2.2.2
  have hd : Tendsto
      (fun eps : ℝ => ‖familyRawMassOrbit n K eps i j-familyTarget n K i j zeta‖ /
        ‖familyTarget n K i j zeta‖) (𝓝[>] 0)
      (𝓝 (‖familyBoundary n hK i j-familyTarget n K i j zeta‖ /
        ‖familyTarget n K i j zeta‖)) :=
    (((ht.sub tendsto_const_nhds).norm).div_const ‖familyTarget n K i j zeta‖)
  exact hd.eventually (Ioi_mem_nhds hlim)

/- Honest zero-occupation control: both coefficients vanish and there is no
positive comparison norm to divide by. It is excluded only from relative-error
theorems, not from the underlying source boundary identity. -/

theorem zero_occupation_sourceQ (m hbar c : ℝ) : StationaryWickOrbitReturn.sourceQ m hbar c 0 = 0 := by
  change 4*(m:ℂ)^6*((0:ℕ):ℂ)^2/((hbar:ℂ)^6*(c:ℂ)^2)=0
  simp

theorem zero_occupation_comparator (m hbar c A : ℝ) (zeta : ℂ) :
    phaseSquare (StationaryWickOrbitReturn.sourceQ m hbar c 0) A zeta = 0 := by
  simp [phaseSquare, zero_occupation_sourceQ]

theorem zero_occupation_boundary {m hbar c G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hL : 0 < L) (i j : Fin 4) :
    boundaryCoefficient hm hh hc centers hG hM hR hL i j 0 = 0 := by
  simp [boundaryCoefficient, zero_occupation_sourceQ]

end SixBirdsQGGR.Literature.PublishedMassRefutation

end
