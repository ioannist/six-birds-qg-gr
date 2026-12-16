import SixBirdsQGGR.Continuum.ConeVolumeMetricRigidity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

/-!
P5785 / original V2.C2.JOINT/FAMILY. SOURCE ONLY: no compilation in this lane.

Construct a normalized REAL symmetric matrix from a finite prefix of Bool probes.
The selector does not read the reference G, its frame, any candidate limit, or
any infinite observation tail. Strict-sign consistency is a separate, conditional
applicability premise. Fixed dense probes are arbitrary and independent of G.

The main proof earns all cluster limits from compactness and finite constraints,
then earns convergence of the WHOLE matrix sequence. Null values are proved from
both strict regions, and nine null probes determine all symmetric coefficients.
A total determinant-density rescaling then earns unnormalized convergence.
No native sampler classification or original C2 completion is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped Classical Topology BigOperators Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2FiniteMetricReconstruction

abbrev Coord := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Form := LinearMap.BilinForm ℝ Coord

open C2ConeVolumeMetricRigidity (lorentzMatrix lorentzForm lorentzForm_apply)

/-- One fixed dense REAL probe list, selected from the coordinate space alone.
It has no G, frame, sampler, candidate or observations as an argument. The main
laws also work for every other fixed dense list. -/
def fixedProbes : ℕ → Coord := TopologicalSpace.denseSeq Coord

theorem fixedProbes_dense : DenseRange fixedProbes :=
  TopologicalSpace.denseRange_denseSeq Coord

def quad (A : Mat) (v : Coord) : ℝ := Matrix.toBilin' A v v

def Symmetric (A : Mat) : Prop := ∀ i j, A i j = A j i

def normalized (G : Mat) : Mat := (‖G‖⁻¹ : ℝ) • G

def epsilon (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem epsilon_pos (k : ℕ) : 0 < epsilon k := by unfold epsilon; positivity

theorem epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem quad_continuous (A : Mat) : Continuous (quad A) := by
  unfold quad
  simp_rw (config := {congrConsts := false}) [Matrix.toBilin'_apply]
  fun_prop

theorem quad_matrix_continuous (v : Coord) : Continuous (fun A : Mat => quad A v) := by
  unfold quad
  simp_rw (config := {congrConsts := false}) [Matrix.toBilin'_apply]
  fun_prop

theorem quad_smul (r : ℝ) (A : Mat) (v : Coord) : quad (r • A) v = r * quad A v := by
  simp (config := {congrConsts := false}) only [quad, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem normalized_norm (G : Mat) (hG : G ≠ 0) : ‖normalized G‖ = 1 := by
  exact norm_smul_inv_norm hG

theorem normalized_symmetric (G : Mat) (hG : Symmetric G) : Symmetric (normalized G) := by
  intro i j
  change ‖G‖⁻¹ * G i j = ‖G‖⁻¹ * G j i
  rw [hG i j]

/-- The entire finite feasible class: k+1 probes, one finite stage, no G. -/
def feasible (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ) : Set Mat :=
  {A | Symmetric A ∧ ‖A‖ = 1 ∧ ∀ m ≤ k,
    if b n m = true then quad A (V m) ≤ epsilon k
    else -epsilon k ≤ quad A (V m)}

theorem feasible_closed (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ) :
    IsClosed (feasible V b k n) := by
  unfold feasible Symmetric
  simp only [setOf_and,setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · apply IsClosed.inter
    · exact isClosed_eq continuous_norm continuous_const
    · apply isClosed_iInter
      intro m
      apply isClosed_iInter
      intro _
      split_ifs
      · exact isClosed_le (quad_matrix_continuous (V m)) continuous_const
      · exact isClosed_le continuous_const (quad_matrix_continuous (V m))

/-- Finite dimensionality earns compactness; it is not a premise on candidates. -/
theorem feasible_compact (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ) :
    IsCompact (feasible V b k n) := by
  apply (isCompact_sphere (0 : Mat) 1).of_isClosed_subset (feasible_closed V b k n)
  intro A hA
  simpa (config := {congrConsts := false}) only [Metric.mem_sphere, dist_zero_right] using hA.2.1

/-- Fixed, reference-independent, symmetric normalized fallback. -/
def fallback : Mat := normalized lorentzMatrix

theorem lorentzMatrix_ne_zero : lorentzMatrix ≠ 0 := by
  intro h
  have hh := congrArg (fun A : Mat => A 0 0) h
  norm_num [lorentzMatrix, Matrix.diagonal_apply] at hh

theorem fallback_norm : ‖fallback‖ = 1 := normalized_norm _ lorentzMatrix_ne_zero

theorem fallback_symmetric : Symmetric fallback := by
  apply normalized_symmetric
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · simp (config := {congrConsts := false}) [lorentzMatrix,Matrix.diagonal_apply,h,Ne.symm h]

/-- Classical real-feasibility selector. Its only input is finite data.
Empty classes have the fixed normalized fallback; nonempty classes choose an
actual member. This is not claimed computable or computationally efficient. -/
def candidate (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ) : Mat :=
  if h : (feasible V b k n).Nonempty then h.choose else fallback

theorem candidate_mem (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ)
    (h : (feasible V b k n).Nonempty) : candidate V b k n ∈ feasible V b k n := by
  simp (config := {congrConsts := false}) only [candidate, dif_pos h]
  exact h.choose_spec

theorem candidate_norm (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ) :
    ‖candidate V b k n‖ = 1 := by
  by_cases h : (feasible V b k n).Nonempty
  · exact (candidate_mem V b k n h).2.1
  · simp (config := {congrConsts := false}) only [candidate, dif_neg h, fallback_norm]

theorem candidate_symmetric (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ) :
    Symmetric (candidate V b k n) := by
  by_cases h : (feasible V b k n).Nonempty
  · exact (candidate_mem V b k n h).1
  · simpa (config := {congrConsts := false}) only [candidate, dif_neg h] using fallback_symmetric

/-- No tail access: equal first k+1 probes and observed bits give equal outputs,
even when all later observations differ. -/
theorem candidate_finite_data (V W : ℕ → Coord) (b d : ℕ → ℕ → Bool) (k n t : ℕ)
    (hV : ∀ m ≤ k, V m = W m) (hb : ∀ m ≤ k, b n m = d t m) :
    candidate V b k n = candidate W d k t := by
  have hset : feasible V b k n = feasible W d k t := by
    ext A
    simp (config := {congrConsts := false}) only [feasible, mem_setOf_eq]
    constructor <;> rintro ⟨hs,hn,hc⟩ <;> refine ⟨hs,hn,?_⟩
    · intro m hm
      simpa (config := {congrConsts := false}) only [← hV m hm, ← hb m hm] using hc m hm
    · intro m hm
      simpa (config := {congrConsts := false}) only [hV m hm, hb m hm] using hc m hm
  unfold candidate
  rw [hset]

/-- Conditional data applicability: only eventual correctness at FIXED strict
probes; null probe bits may oscillate arbitrarily. -/
def StrictSignData (G : Mat) (V : ℕ → Coord) (b : ℕ → ℕ → Bool) : Prop :=
  ∀ m, (quad G (V m) < 0 → ∀ᶠ n in atTop, b n m = true) ∧
    (0 < quad G (V m) → ∀ᶠ n in atTop, b n m = false)

def PrefixCorrect (G : Mat) (V : ℕ → Coord) (b : ℕ → ℕ → Bool)
    (k n : ℕ) : Prop := ∀ m ≤ k,
  (quad G (V m) < 0 → b n m = true) ∧
  (0 < quad G (V m) → b n m = false)

theorem prefix_eventually_correct (G : Mat) (V : ℕ → Coord) (b : ℕ → ℕ → Bool)
    (hdata : StrictSignData G V b) (k : ℕ) :
    ∀ᶠ n in atTop, PrefixCorrect G V b k n := by
  have hm (m : ℕ) : ∀ᶠ n in atTop,
      (quad G (V m) < 0 → b n m = true) ∧
      (0 < quad G (V m) → b n m = false) := by
    by_cases hn : quad G (V m) < 0
    · filter_upwards [(hdata m).1 hn] with n hn'
      exact ⟨fun _ => hn', fun hp => False.elim (not_lt_of_ge hn.le hp)⟩
    · by_cases hp : 0 < quad G (V m)
      · filter_upwards [(hdata m).2 hp] with n hp'
        exact ⟨fun hn' => False.elim (hn hn'), fun _ => hp'⟩
      · exact Eventually.of_forall fun _ => ⟨fun h => False.elim (hn h),
          fun h => False.elim (hp h)⟩
  have hall := (eventually_all_finset (Finset.range (k+1))).mpr
    (fun m _ => hm m)
  filter_upwards [hall] with n hn
  intro m hm'
  exact hn m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm'))

theorem normalized_mem_of_prefix_correct
    (G : Mat) (hG : G ≠ 0) (hs : Symmetric G)
    (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (k n : ℕ)
    (hc : PrefixCorrect G V b k n) : normalized G ∈ feasible V b k n := by
  refine ⟨normalized_symmetric G hs, normalized_norm G hG, ?_⟩
  intro m hm
  have hr : 0 < ‖G‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hG)
  simp (config := {congrConsts := false}) only [normalized,quad_smul]
  by_cases ht : b n m = true
  · simp (config := {congrConsts := false}) only [ht, if_true]
    have hnonpos : quad G (V m) ≤ 0 := by
      by_contra h
      have hf := (hc m hm).2 (lt_of_not_ge h)
      rw [ht] at hf
      cases hf
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le hnonpos).trans (epsilon_pos k).le
  · simp (config := {congrConsts := false}) only [ht, if_false]
    have hnonneg : 0 ≤ quad G (V m) := by
      by_contra h
      exact ht ((hc m hm).1 (lt_of_not_ge h))
    exact (neg_nonpos.mpr (epsilon_pos k).le).trans
      (mul_nonneg hr.le hnonneg)

/-- Earn finite cutoffs BEFORE supplying stage; every dominating stage works.
No feasibility or limit of the unknown candidate is assumed. -/
theorem exists_feasibility_cutoffs
    (G : Mat) (hG : G ≠ 0) (hs : Symmetric G)
    (V : ℕ → Coord) (b : ℕ → ℕ → Bool) (hdata : StrictSignData G V b) :
    ∃ N : ℕ → ℕ, ∀ k n, N k ≤ n → normalized G ∈ feasible V b k n := by
  have hh (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, normalized G ∈ feasible V b k n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (prefix_eventually_correct G V b hdata k)
    exact ⟨N,fun n hn => normalized_mem_of_prefix_correct G hG hs V b k n (hN n hn)⟩
  choose N hN using hh
  exact ⟨N,hN⟩

/-- Dense probes extend strict-region weak signs to EVERY real vector.
The dense list itself has no reference-dependent encoding. -/
theorem weak_signs_of_dense_probes (G B : Mat) (V : ℕ → Coord) (hV : DenseRange V)
    (hn : ∀ m, quad G (V m) < 0 → quad B (V m) ≤ 0)
    (hp : ∀ m, 0 < quad G (V m) → 0 ≤ quad B (V m)) :
    (∀ v, quad G v < 0 → quad B v ≤ 0) ∧
    (∀ v, 0 < quad G v → 0 ≤ quad B v) := by
  constructor
  · intro v hv
    by_contra h
    have ho : IsOpen {x : Coord | quad G x < 0 ∧ 0 < quad B x} :=
      (isOpen_lt (quad_continuous G) continuous_const).inter
        (isOpen_lt continuous_const (quad_continuous B))
    obtain ⟨m,hm⟩ := hV.exists_mem_open ho ⟨v,hv,lt_of_not_ge h⟩
    exact not_lt_of_ge (hn m hm.1) hm.2
  · intro v hv
    by_contra h
    have ho : IsOpen {x : Coord | 0 < quad G x ∧ quad B x < 0} :=
      (isOpen_lt continuous_const (quad_continuous G)).inter
        (isOpen_lt (quad_continuous B) continuous_const)
    obtain ⟨m,hm⟩ := hV.exists_mem_open ho ⟨v,hv,lt_of_not_ge h⟩
    exact not_lt_of_ge (hp m hm.1) hm.2

/-- Both-sided strict perturbations earn the null value. A closed-cone
classification for B is NOT an input: B may initially be degenerate. -/
theorem null_value_of_weak_strict_signs (B : Form)
    (hn : ∀ x : Coord, lorentzForm x x < 0 → B x x ≤ 0)
    (hp : ∀ x : Coord, 0 < lorentzForm x x → 0 ≤ B x x)
    (x : Coord) (hx : lorentzForm x x = 0) (hx0 : x 0 ≠ 0) : B x x = 0 := by
  have hsum : (x 1)^2+(x 2)^2+(x 3)^2 = (x 0)^2 := by
    rw [lorentzForm_apply] at hx
    nlinarith
  let tm : ℝ → Coord := fun t => ![(1+t)*x 0,x 1,x 2,x 3]
  let sp : ℝ → Coord := fun t => ![x 0,(1+t)*x 1,(1+t)*x 2,(1+t)*x 3]
  have htm0 : tm 0 = x := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) [tm]
  have hsp0 : sp 0 = x := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) [sp]
  have htm (t : ℝ) : lorentzForm (tm t) (tm t) = -(2*t+t^2)*(x 0)^2 := by
    rw [lorentzForm_apply]
    dsimp [tm]
    nlinarith [hsum]
  have hsp (t : ℝ) : lorentzForm (sp t) (sp t) = (2*t+t^2)*(x 0)^2 := by
    calc
      lorentzForm (sp t) (sp t) = -(x 0)^2+
          (1+t)^2*((x 1)^2+(x 2)^2+(x 3)^2) := by
        rw [lorentzForm_apply]; dsimp [sp]; ring
      _ = (2*t+t^2)*(x 0)^2 := by rw [hsum]; ring
  have htc : Continuous tm := by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [tm] <;> fun_prop
  have hsc : Continuous sp := by
    apply continuous_pi; intro i; fin_cases i <;> dsimp [sp] <;> fun_prop
  have hBt : Continuous (fun t : ℝ => B (tm t) (tm t)) :=
    (C2ConeVolumeMetricRigidity.form_continuous B).comp (htc.prodMk htc)
  have hBs : Continuous (fun t : ℝ => B (sp t) (sp t)) :=
    (C2ConeVolumeMetricRigidity.form_continuous B).comp (hsc.prodMk hsc)
  have hlt : Tendsto (fun t : ℝ => B (tm t) (tm t)) (𝓝[>] (0 : ℝ)) (𝓝 (B x x)) := by
    simpa (config := {congrConsts := false}) only [htm0] using (hBt.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hls : Tendsto (fun t : ℝ => B (sp t) (sp t)) (𝓝[>] (0 : ℝ)) (𝓝 (B x x)) := by
    simpa (config := {congrConsts := false}) only [hsp0] using (hBs.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hle : B x x ≤ 0 := by
    apply le_of_tendsto hlt
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with t ht
    change 0 < t at ht
    apply hn
    rw [htm]
    have := mul_pos (show 0 < 2*t+t^2 by nlinarith [sq_nonneg t])
      (sq_pos_of_ne_zero hx0)
    linarith
  have hge : 0 ≤ B x x := by
    apply ge_of_tendsto hls
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with t ht
    change 0 < t at ht
    apply hp
    rw [hsp]
    exact mul_pos (by nlinarith [sq_nonneg t]) (sq_pos_of_ne_zero hx0)
  exact le_antisymm hle hge

/-- The finite coefficient calculation from the accepted rigidity owner,
adapted to WEAK strict-region signs. Positivity now comes from nonzero after
all coefficients have been determined, not from an assumed exact cone. -/
theorem weak_strict_signs_positive_scalar (A : Mat) (hA0 : A ≠ 0)
    (hsym : Symmetric A)
    (hn : ∀ x : Coord, lorentzForm x x < 0 → quad A x ≤ 0)
    (hp : ∀ x : Coord, 0 < lorentzForm x x → 0 ≤ quad A x) :
    ∃ c : ℝ, 0 < c ∧ A = c • lorentzMatrix := by
  have hnull := null_value_of_weak_strict_signs (Matrix.toBilin' A) hn hp
  have hp01 := hnull ![1,1,0,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(1)*(1)+(0)*(0)+(0)*(0) = 0; norm_num) (by norm_num)
  have hm01 := hnull ![1,-1,0,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(-1)*(-1)+(0)*(0)+(0)*(0) = 0; norm_num) (by norm_num)
  have hp02 := hnull ![1,0,1,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(1)*(1)+(0)*(0) = 0; norm_num) (by norm_num)
  have hm02 := hnull ![1,0,-1,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(-1)*(-1)+(0)*(0) = 0; norm_num) (by norm_num)
  have hp03 := hnull ![1,0,0,1]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(0)*(0)+(1)*(1) = 0; norm_num) (by norm_num)
  have hm03 := hnull ![1,0,0,-1]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(0)*(0)+(-1)*(-1) = 0; norm_num) (by norm_num)
  have h12 := hnull ![5,3,4,0]
    (by rw [lorentzForm_apply]; change -(5 : ℝ)*5+(3)*(3)+(4)*(4)+(0)*(0) = 0; norm_num) (by norm_num)
  have h13 := hnull ![5,3,0,4]
    (by rw [lorentzForm_apply]; change -(5 : ℝ)*5+(3)*(3)+(0)*(0)+(4)*(4) = 0; norm_num) (by norm_num)
  have h23 := hnull ![5,0,3,4]
    (by rw [lorentzForm_apply]; change -(5 : ℝ)*5+(0)*(0)+(3)*(3)+(4)*(4) = 0; norm_num) (by norm_num)
  have hs10 := hsym 1 0
  have hs20 := hsym 2 0
  have hs30 := hsym 3 0
  have hs21 := hsym 2 1
  have hs31 := hsym 3 1
  have hs32 := hsym 3 2
  have hlast : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  norm_num [Matrix.toBilin'_apply,Fin.sum_univ_succ,hlast,hs10,hs20,hs30,hs21,hs31,hs32]
    at hp01 hm01 hp02 hm02 hp03 hm03 h12 h13 h23
  have ha01 : A 0 1 = 0 := by linarith only [hp01,hm01]
  have ha02 : A 0 2 = 0 := by linarith only [hp02,hm02]
  have ha03 : A 0 3 = 0 := by linarith only [hp03,hm03]
  have hd00 : A 0 0 = -A 1 1 := by linarith only [hp01,hm01]
  have hd22 : A 2 2 = A 1 1 := by linarith only [hp01,hm01,hp02,hm02]
  have hd33 : A 3 3 = A 1 1 := by linarith only [hp01,hm01,hp03,hm03]
  have ha12 : A 1 2 = 0 := by linarith only [h12,ha01,ha02,hd00,hd22]
  have ha13 : A 1 3 = 0 := by linarith only [h13,ha01,ha03,hd00,hd33]
  have ha23 : A 2 3 = 0 := by linarith only [h23,ha02,ha03,hd00,hd22,hd33]
  have hA : A = (A 1 1) • lorentzMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (config := {congrConsts := false}) [lorentzMatrix,Matrix.diagonal_apply,Pi.smul_apply,smul_eq_mul,
        hs10,hs20,hs30,hs21,hs31,hs32,ha01,ha02,ha03,ha12,ha13,ha23,hd00,hd22,hd33]
  have hc0 : 0 ≤ A 1 1 := by
    have hh := hp ![0,1,0,0] (by rw [lorentzForm_apply]; change 0 < -(0 : ℝ)*0+1*1+0*0+0*0; norm_num)
    simpa (config := {congrConsts := false}) [quad,Matrix.toBilin'_apply,Fin.sum_univ_succ] using hh
  have hcne : A 1 1 ≠ 0 := by
    intro h
    apply hA0
    simpa (config := {congrConsts := false}) only [h,zero_smul] using hA
  exact ⟨A 1 1,lt_of_le_of_ne hc0 (Ne.symm hcne),hA⟩

/-- A supplied TRUE linear congruence of the REFERENCE only. This premise is
structural Lorentz signature, not a candidate identification or limit. -/
def ReferenceFrame (G : Mat) (e : Coord ≃ₗ[ℝ] Coord) : Prop :=
  ∀ x y, Matrix.toBilin' G (e x) (e y) = lorentzForm x y

/-- Transport the new weak-sign law through the true reference congruence. -/
theorem weak_signs_reference_positive_scalar
    (G B : Mat) (e : Coord ≃ₗ[ℝ] Coord) (he : ReferenceFrame G e)
    (hB0 : B ≠ 0) (hs : Symmetric B)
    (hn : ∀ x, quad G x < 0 → quad B x ≤ 0)
    (hp : ∀ x, 0 < quad G x → 0 ≤ quad B x) :
    ∃ c : ℝ, 0 < c ∧ B = c • G := by
  let F : Form := (Matrix.toBilin' B).comp e.toLinearMap e.toLinearMap
  let C : Mat := LinearMap.BilinForm.toMatrix' F
  have hCs : Symmetric C := by
    intro i j
    change Matrix.toBilin' B (e (Pi.single i 1)) (e (Pi.single j 1)) =
      Matrix.toBilin' B (e (Pi.single j 1)) (e (Pi.single i 1))
    simp_rw (config := {congrConsts := false}) [Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hs a b]
    ring
  have hC0 : C ≠ 0 := by
    intro hz
    have hF : F = 0 := by
      apply LinearMap.BilinForm.toMatrix'.injective
      simpa (config := {congrConsts := false}) only [map_zero] using hz
    apply hB0
    apply Matrix.toBilin'.injective
    apply LinearMap.BilinForm.ext
    intro x y
    have hh := congrArg (fun T : Form => T (e.symm x) (e.symm y)) hF
    simpa (config := {congrConsts := false}) [F] using hh
  have hCn : ∀ x : Coord, lorentzForm x x < 0 → quad C x ≤ 0 := by
    intro x hx
    have hh := hn (e x) (by simpa (config := {congrConsts := false}) only [quad, he x x] using hx)
    simpa (config := {congrConsts := false}) only [quad,C,Matrix.toBilin'_toMatrix',F] using hh
  have hCp : ∀ x : Coord, 0 < lorentzForm x x → 0 ≤ quad C x := by
    intro x hx
    have hh := hp (e x) (by simpa (config := {congrConsts := false}) only [quad, he x x] using hx)
    simpa (config := {congrConsts := false}) only [quad,C,Matrix.toBilin'_toMatrix',F] using hh
  obtain ⟨c,hc,hC⟩ := weak_strict_signs_positive_scalar C hC0 hCs hCn hCp
  have hF : F = c • lorentzForm := by
    apply LinearMap.BilinForm.toMatrix'.injective
    simpa (config := {congrConsts := false}) only [C,map_smul,lorentzForm,LinearMap.BilinForm.toMatrix'_toBilin'] using hC
  refine ⟨c,hc,?_⟩
  apply Matrix.toBilin'.injective
  apply LinearMap.BilinForm.ext
  intro x y
  have hh := congrArg (fun T : Form => T (e.symm x) (e.symm y)) hF
  change Matrix.toBilin' B (e (e.symm x)) (e (e.symm y)) =
    c * lorentzForm (e.symm x) (e.symm y) at hh
  have hg := he (e.symm x) (e.symm y)
  simpa (config := {congrConsts := false}) only [e.apply_symm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using
    hh.trans (congrArg (fun z : ℝ => c*z) hg.symm)

/-- Every convergent cofinal subsequence of feasible finite-data candidates has
exactly the normalized true limit. Its existence is not assumed here; the main
compactness theorem earns the required subsequences from cluster points. -/
theorem feasible_subsequence_limit_unique
    (G : Mat) (hG : G ≠ 0) (e : Coord ≃ₗ[ℝ] Coord) (he : ReferenceFrame G e)
    (V : ℕ → Coord) (hV : DenseRange V) (b : ℕ → ℕ → Bool)
    (hdata : StrictSignData G V b) (stage : ℕ → ℕ)
    (hstage : Tendsto stage atTop atTop)
    (A : ℕ → Mat) (hA : ∀ k, A k ∈ feasible V b k (stage k))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (B : Mat)
    (hlim : Tendsto (A ∘ φ) atTop (𝓝 B)) : B = normalized G := by
  have hnorm : ‖B‖ = 1 := by
    have hh := continuous_norm.tendsto B |>.comp hlim
    have hfun : (fun k => ‖A (φ k)‖) = (fun _ : ℕ => (1 : ℝ)) :=
      funext fun k => (hA (φ k)).2.1
    have hh' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖B‖) := by
      simpa (config := {congrConsts := false}) only [Function.comp_def,hfun] using hh
    exact tendsto_nhds_unique hh' tendsto_const_nhds
  have hsym : Symmetric B := by
    intro i j
    have hc : IsClosed {C : Mat | C i j = C j i} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact hc.mem_of_tendsto hlim (Eventually.of_forall (fun k => (hA (φ k)).1 i j))
  have hB0 : B ≠ 0 := by
    intro hz
    have hh : (0 : ℝ) = 1 := by simpa (config := {congrConsts := false}) only [hz,norm_zero] using hnorm
    norm_num at hh
  have hprobe :
      (∀ m, quad G (V m) < 0 → quad B (V m) ≤ 0) ∧
      (∀ m, 0 < quad G (V m) → 0 ≤ quad B (V m)) := by
    constructor
    · intro m hm
      have hb := (hstage.comp hφ.tendsto_atTop).eventually ((hdata m).1 hm)
      have hindex : ∀ᶠ k in atTop, m ≤ φ k :=
        hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
      have hbound : ∀ᶠ k in atTop, quad (A (φ k)) (V m) ≤ epsilon (φ k) := by
        filter_upwards [hb,hindex] with k hbk hmk
        change b (stage (φ k)) m = true at hbk
        have hc := (hA (φ k)).2.2 m hmk
        rw [if_pos hbk] at hc
        exact hc
      have hq := (quad_matrix_continuous (V m)).tendsto B |>.comp hlim
      exact le_of_tendsto_of_tendsto hq (epsilon_tendsto.comp hφ.tendsto_atTop) hbound
    · intro m hm
      have hb := (hstage.comp hφ.tendsto_atTop).eventually ((hdata m).2 hm)
      have hindex : ∀ᶠ k in atTop, m ≤ φ k :=
        hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
      have hbound : ∀ᶠ k in atTop, -epsilon (φ k) ≤ quad (A (φ k)) (V m) := by
        filter_upwards [hb,hindex] with k hbk hmk
        change b (stage (φ k)) m = false at hbk
        have hc := (hA (φ k)).2.2 m hmk
        have heq : ¬ b (stage (φ k)) m = true := by rw [hbk]; decide
        rw [if_neg heq] at hc
        exact hc
      have hq := (quad_matrix_continuous (V m)).tendsto B |>.comp hlim
      have hh := le_of_tendsto_of_tendsto
        ((epsilon_tendsto.neg).comp hφ.tendsto_atTop) hq hbound
      simpa (config := {congrConsts := false}) only [neg_zero] using hh
  obtain ⟨hn,hp⟩ := weak_signs_of_dense_probes G B V hV hprobe.1 hprobe.2
  obtain ⟨c,hc,hB⟩ := weak_signs_reference_positive_scalar G B e he hB0 hsym hn hp
  have hcn : c * ‖G‖ = 1 := by
    simpa (config := {congrConsts := false}) only [hB,norm_smul,Real.norm_eq_abs,abs_of_pos hc] using hnorm
  have hcEq : c = ‖G‖⁻¹ := by
    exact (mul_eq_one_iff_eq_inv₀ (norm_ne_zero_iff.mpr hG)).mp hcn
  simpa (config := {congrConsts := false}) only [normalized,hcEq] using hB

/-- MAIN compactness law. The whole finite-data matrix sequence converges.
No convergent subsequence, null values, cone equality, or target limit is an
input. The compact unit sphere earns subsequences at every cluster point. -/
theorem feasible_sequence_tendsto
    (G : Mat) (hG : G ≠ 0) (e : Coord ≃ₗ[ℝ] Coord) (he : ReferenceFrame G e)
    (V : ℕ → Coord) (hV : DenseRange V) (b : ℕ → ℕ → Bool)
    (hdata : StrictSignData G V b) (stage : ℕ → ℕ)
    (hstage : Tendsto stage atTop atTop)
    (A : ℕ → Mat) (hA : ∀ k, A k ∈ feasible V b k (stage k)) :
    Tendsto A atTop (𝓝 (normalized G)) := by
  apply (isCompact_sphere (0 : Mat) 1).tendsto_nhds_of_unique_mapClusterPt
  · exact Eventually.of_forall fun k => by
      simpa (config := {congrConsts := false}) only [Metric.mem_sphere,dist_zero_right] using (hA k).2.1
  · intro B _ hB
    obtain ⟨φ,hφ,hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hB
    exact feasible_subsequence_limit_unique G hG e he V hV b hdata stage hstage A hA φ hφ B hlim

/-- CONSTRUCTED return with flexible stages: earn N first, then EVERY stage
above max(k,N k) gives feasible candidates and whole normalized convergence. -/
theorem candidate_reconstruction
    (G : Mat) (hG : G ≠ 0) (hs : Symmetric G)
    (e : Coord ≃ₗ[ℝ] Coord) (he : ReferenceFrame G e)
    (V : ℕ → Coord) (hV : DenseRange V) (b : ℕ → ℕ → Bool)
    (hdata : StrictSignData G V b) :
    ∃ N : ℕ → ℕ, ∀ stage : ℕ → ℕ, (∀ k, max k (N k) ≤ stage k) →
      (∀ k, candidate V b k (stage k) ∈ feasible V b k (stage k)) ∧
      Tendsto (fun k => candidate V b k (stage k)) atTop (𝓝 (normalized G)) := by
  obtain ⟨N,hN⟩ := exists_feasibility_cutoffs G hG hs V b hdata
  refine ⟨N,?_⟩
  intro stage hstage
  have hf (k : ℕ) : candidate V b k (stage k) ∈ feasible V b k (stage k) :=
    candidate_mem V b k (stage k) ⟨normalized G,hN k (stage k)
      ((le_max_right k (N k)).trans (hstage k))⟩
  refine ⟨hf,?_⟩
  apply feasible_sequence_tendsto G hG e he V hV b hdata stage _ _ hf
  exact tendsto_atTop_mono (fun k => (le_max_left k (N k)).trans (hstage k)) tendsto_id

/-- Four-dimensional determinant-volume density. -/
def density (A : Mat) : ℝ := Real.sqrt |A.det|

theorem density_nonneg (A : Mat) : 0 ≤ density A := Real.sqrt_nonneg _

theorem density_continuous : Continuous density := by
  unfold density
  fun_prop

theorem density_pos (G : Mat) (hG : G.det ≠ 0) : 0 < density G := by
  exact Real.sqrt_pos.mpr (abs_pos.mpr hG)

theorem density_smul_nonneg (G : Mat) (r : ℝ) (hr : 0 ≤ r) :
    density (r • G) = r^2 * density G := by
  unfold density
  rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_of_nonneg (pow_nonneg hr 4),
    Real.sqrt_mul (pow_nonneg hr 4)]
  have hh : Real.sqrt (r^4) = r^2 := by
    calc
      Real.sqrt (r^4) = Real.sqrt ((r^2)^2) := by congr 1 <;> ring
      _ = |r^2| := Real.sqrt_sq_eq_abs (r^2)
      _ = r^2 := abs_of_nonneg (sq_nonneg r)
  rw [hh]

/-- TOTAL finite-data rescaling. Negative densities are clamped to zero.
At a singular candidate density=0, Lean's total division gives output zero.
The convergence theorem earns eventual positive denominator independently. -/
def rescale (D : ℝ) (A : Mat) : Mat :=
  Real.sqrt (max D 0 / density A) • A

theorem rescale_zero_density (D : ℝ) (A : Mat) (hA : density A = 0) :
    rescale D A = 0 := by simp (config := {congrConsts := false}) [rescale,hA]

theorem rescale_nonpositive_density (D : ℝ) (A : Mat) (hD : D ≤ 0) :
    rescale D A = 0 := by simp (config := {congrConsts := false}) [rescale,max_eq_right hD]

theorem rescale_reference_smul (G : Mat) (hG : G.det ≠ 0) (r : ℝ) (hr : 0 < r) :
    rescale (density G) (r • G) = G := by
  have hD : density G ≠ 0 := ne_of_gt (density_pos G hG)
  have hr0 := ne_of_gt hr
  have hratio : density G / (r^2 * density G) = (r⁻¹)^2 := by
    field_simp [hr0,hD]
    <;> ring
  rw [rescale,max_eq_left (density_nonneg G),density_smul_nonneg G r hr.le,
    hratio,Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hr),smul_smul,
    inv_mul_cancel₀ hr0,one_smul]

/-- Independent full coefficient limit from normalized reconstruction and an
actual scalar density limit. No determinant lower bound is assumed on finite
candidates: continuity earns positivity eventually. -/
theorem density_rescaled_tendsto
    (G : Mat) (hG : G ≠ 0) (hdet : G.det ≠ 0)
    (A : ℕ → Mat) (hA : Tendsto A atTop (𝓝 (normalized G)))
    (D : ℕ → ℝ) (hD : Tendsto D atTop (𝓝 (density G))) :
    (∀ᶠ k in atTop, 0 < density (A k)) ∧
    Tendsto (fun k => rescale (D k) (A k)) atTop (𝓝 G) := by
  have hr : 0 < ‖G‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hG)
  have hden : 0 < density (normalized G) := by
    rw [normalized,density_smul_nonneg G _ hr.le]
    exact mul_pos (sq_pos_of_ne_zero (ne_of_gt hr)) (density_pos G hdet)
  have hdenlim := density_continuous.tendsto (normalized G) |>.comp hA
  refine ⟨hdenlim.eventually (eventually_gt_nhds hden),?_⟩
  have hmax : Tendsto (fun k => max (D k) 0) atTop (𝓝 (density G)) := by
    simpa (config := {congrConsts := false}) only [max_eq_left (density_nonneg G)] using hD.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hratio := hmax.div hdenlim (ne_of_gt hden)
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have hh := hsqrt.smul hA
  have hid : Real.sqrt (density G / density (normalized G)) • normalized G = G := by
    simpa (config := {congrConsts := false}) only [rescale,max_eq_left (density_nonneg G)] using
      rescale_reference_smul G hdet ‖G‖⁻¹ hr
  simpa (config := {congrConsts := false}) only [rescale,hid] using hh

/-- All sixteen real chart coefficients converge, including off-diagonals. -/
theorem density_rescaled_coefficient_tendsto
    (G : Mat) (hG : G ≠ 0) (hdet : G.det ≠ 0)
    (A : ℕ → Mat) (hA : Tendsto A atTop (𝓝 (normalized G)))
    (D : ℕ → ℝ) (hD : Tendsto D atTop (𝓝 (density G))) (i j : Fin 4) :
    Tendsto (fun k => rescale (D k) (A k) i j) atTop (𝓝 (G i j)) := by
  exact ((continuous_apply j).comp (continuous_apply i)).tendsto G |>.comp
    (density_rescaled_tendsto G hG hdet A hA D hD).2

/-- Final independent law: earn one finite-probe cutoff schedule first; then
EVERY dominating stage reconstructs the FULL matrix when supplied the same
stage's actual density readout with its separately established scalar limit. -/
theorem finite_metric_reconstruction
    (G : Mat) (hG : G ≠ 0) (hs : Symmetric G) (hdet : G.det ≠ 0)
    (e : Coord ≃ₗ[ℝ] Coord) (he : ReferenceFrame G e)
    (V : ℕ → Coord) (hV : DenseRange V) (b : ℕ → ℕ → Bool)
    (hdata : StrictSignData G V b) :
    ∃ N : ℕ → ℕ, ∀ stage : ℕ → ℕ, (∀ k, max k (N k) ≤ stage k) →
      ∀ D : ℕ → ℝ, Tendsto D atTop (𝓝 (density G)) →
        (∀ᶠ k in atTop, 0 < density (candidate V b k (stage k))) ∧
        Tendsto (fun k => rescale (D k) (candidate V b k (stage k))) atTop (𝓝 G) := by
  obtain ⟨N,hN⟩ := candidate_reconstruction G hG hs e he V hV b hdata
  refine ⟨N,?_⟩
  intro stage hstage D hD
  exact density_rescaled_tendsto G hG hdet _ (hN stage hstage).2 D hD

end SixBirdsQGGR.Continuum.C2FiniteMetricReconstruction
end
