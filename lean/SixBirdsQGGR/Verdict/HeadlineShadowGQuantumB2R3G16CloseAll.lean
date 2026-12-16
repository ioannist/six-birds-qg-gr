import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

/-! Clock restrictions and strict-terminal contradictions for the rank-three G16 branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3PureChoi
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Close HeadlineShadowGQuantumB2R3G16Uncond
open HeadlineShadowGQuantumB2R3G16Master

open private weightedBusEffect monomial_columns_of_empty_split liftA_mem_swap_iff
  swap_kernel r3_ge3_tilted_split_or_local_empty from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private g16_pauli_edge_blocks kronecker_support_diagonal
  exists_two_neighbors_in_large_component component_inside_closed_set compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private g16_image_rows_half_gram hermitian_square_support from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Uncond
open private whole_siteA_transport whole_siteB_transport
  monomial_support_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "PMat" => CMatrix Path Path
local notation "Qproj" => fun (S : Finset M) => (1 : QMat) ⊗ₖ mediatorSupportProj S
local notation "Wproj" => fun (S : Finset M) => (1 : PMat) ⊗ₖ mediatorSupportProj S

private def matterBlock (Y : WMat) (i j : M) : PMat := fun p q => Y (p, i) (q, j)

private def branch (ctx : QuantumContext B) (s : Qubit) : PMat := ctx.LA s ⊗ₖ ctx.LB s

private theorem branch_unit (ctx : QuantumContext B) (s : Qubit) :
    (branch ctx s)ᴴ * branch ctx s = 1 ∧ branch ctx s * (branch ctx s)ᴴ = 1 := by
  constructor <;>
    simp [branch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit s).1, (ctx.hLA_unit s).2, (ctx.hLB_unit s).1, (ctx.hLB_unit s).2]

private theorem clock_entry (ctx : QuantumContext B) (p q : Path) (i j : M) :
    sharedTemporalOp (B := B) ctx.LA ctx.LB (p, i) (q, j) =
      if i = j then branch ctx i.1 p q else 0 := by
  by_cases hij : i = j
  · subst j
    rcases i with ⟨s,b⟩
    fin_cases s <;> simp [sharedTemporalOp, orderProj, branch, Matrix.kroneckerMap_apply]
  · simp [sharedTemporalOp, orderProj, hij, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply_ne]

private theorem clock_pull_block (ctx : QuantumContext B) (Y : WMat) (i j : M) :
    matterBlock ((sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ * Y *
        sharedTemporalOp (B := B) ctx.LA ctx.LB) i j =
      (branch ctx i.1)ᴴ * matterBlock Y i j * branch ctx j.1 := by
  ext p q
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hRight (r : Path) (k : M) :
      (Dᴴ * Y) (p,i) (r,k) = ∑ t : Path, star (branch ctx i.1 t p) * Y (t,i) (r,k) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [D, Matrix.conjTranspose_apply, clock_entry]
    · intro l _ hl
      simp [D, Matrix.conjTranspose_apply, clock_entry, hl]
    · simp
  change (Dᴴ * Y * D) (p,i) (q,j) =
    ((branch ctx i.1)ᴴ * matterBlock Y i j * branch ctx j.1) p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [D, clock_entry, hRight, Matrix.mul_apply, matterBlock, Matrix.conjTranspose_apply]
  · intro l _ hl
    simp [D, clock_entry, hl]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem weighted_block_trace (ω : PMat) (Y : WMat) (i j : M) :
    weightedBusEffect ω Y i j = (ω * matterBlock Y i j).trace := by
  rfl

private theorem trace_local_probe (ω : PMat) (A E : QMat) :
    (ω * (A ⊗ₖ E)).trace = (sliceA_r3 ω E * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, sliceA_r3, Fin.sum_univ_two]
  ring

private theorem trace_annihilator_equatorial (ω : PMat)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) (A : QMat)
    (h : ∀ E : QMat, (ω * (A ⊗ₖ E)).trace = 0) :
    A = A 0 0 • pauliZ := by
  have ht (Y : QMat) (hY : Y 0 0 = Y 1 1) : (Y * A).trace = 0 := by
    have hMem := (hSlice Y).mpr (by simp [hY])
    obtain ⟨E, hE⟩ := hMem
    have he := h E
    rw [trace_local_probe, show sliceA_r3 ω E = Y from hE] at he
    exact he
  have h01 := ht (Matrix.single 1 0 1) (by simp)
  have h10 := ht (Matrix.single 0 1 1) (by simp)
  have hd := ht 1 (by simp)
  rw [Matrix.trace_single_mul, one_smul] at h01 h10
  simp only [Matrix.one_mul, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hd
  have h11 : A 1 1 = -(A 0 0) := by linear_combination hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, h01, h10, h11]

private theorem trace_equatorial_Z (ω : PMat)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) (E : QMat) :
    (ω * (pauliZ ⊗ₖ E)).trace = 0 := by
  rw [trace_local_probe]
  have he := (hSlice _).mp (show sliceA_r3 ω E ∈ sliceSubspaceA_r3 ω from ⟨E, rfl⟩)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ] at ⊢
  simpa [Matrix.of_apply] using he

private theorem trace_unitary_fix (ω : Density Path) (U : PMat)
    (hU : Uᴴ * U = 1) (h : (ω.matrix * U).trace = 1) :
    U * ω.matrix = ω.matrix := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ω.positive.nonneg
  have hR' : ω.matrix = Rᴴ * R := hR
  let S := Rᴴ
  have hω : ω.matrix = S * Sᴴ := by simpa [S] using hR'
  have hUstar : (ω.matrix * Uᴴ).trace = 1 := by
    have he := congrArg star h
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      ω.positive.isHermitian.eq, Matrix.trace_mul_comm] at he
    simpa using he
  have hz : ((U * S - S) * (U * S - S)ᴴ).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S Sᴴ Uᴴ, ← hω, ← Matrix.mul_assoc U ω.matrix Uᴴ,
      Matrix.trace_mul_comm (U * ω.matrix) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      hUstar, Matrix.trace_mul_comm U ω.matrix, h, ω.trace_one]
    norm_num
  have hFix := sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz)
  rw [hω, ← Matrix.mul_assoc, hFix]

private theorem clock_overlap_ne_one (ctx : QuantumContext B)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (a b : Qubit) (hab : a ≠ b) :
    (ctx.ω.matrix * ((branch ctx a)ᴴ * branch ctx b)).trace ≠ 1 := by
  intro h
  let U := (ctx.LA a)ᴴ * ctx.LA b
  let V := (ctx.LB a)ᴴ * ctx.LB b
  have hUV : (branch ctx a)ᴴ * branch ctx b = U ⊗ₖ V := by
    rw [branch, branch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ctx.LA a) (ctx.LA a)ᴴ, (ctx.hLA_unit a).2,
      Matrix.one_mul, (ctx.hLA_unit b).1]
  have hV : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ctx.LB a) (ctx.LB a)ᴴ, (ctx.hLB_unit a).2,
      Matrix.one_mul, (ctx.hLB_unit b).1]
  have hFix : (U ⊗ₖ V) * ctx.ω.matrix = ctx.ω.matrix := by
    apply trace_unitary_fix ctx.ω _ _ (by rwa [← hUV])
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
      Matrix.one_kronecker_one]
  have hAn (E : QMat) : (ctx.ω.matrix * ((pauliZ * U) ⊗ₖ E)).trace = 0 := by
    have he := trace_equatorial_Z ctx.ω.matrix hSlice (E * Vᴴ)
    calc
      _ = ((pauliZ ⊗ₖ (E * Vᴴ)) * ((U ⊗ₖ V) * ctx.ω.matrix)).trace := by
        rw [← Matrix.mul_assoc _ (U ⊗ₖ V) ctx.ω.matrix, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc E, hV,
          Matrix.mul_one, Matrix.trace_mul_comm]
      _ = 0 := by rw [hFix, Matrix.trace_mul_comm]; exact he
  have hAn' := trace_annihilator_equatorial ctx.ω.matrix hSlice _ hAn
  have hZZ : pauliZ * pauliZ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hSc : U = (pauliZ * U) 0 0 • (1 : QMat) := by
    have he := congrArg (pauliZ * ·) hAn'
    simpa only [← Matrix.mul_assoc, hZZ, Matrix.one_mul, Matrix.mul_smul] using he
  have hProp : ctx.LA b = (pauliZ * U) 0 0 • ctx.LA a := by
    have he := congrArg (ctx.LA a * ·) hSc
    simpa only [U, ← Matrix.mul_assoc, (ctx.hLA_unit a).2, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] using he
  have hNot := ctx.hTO_not_prop.1
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · have hne : (pauliZ * U) 0 0 ≠ 0 := by
      intro hzero
      rw [hSc, hzero, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul] at hU
      exact zero_ne_one hU
    apply hNot ((pauliZ * U) 0 0)⁻¹
    have he : ctx.LA 1 = (pauliZ * U) 0 0 • ctx.LA 0 := hProp
    rw [he, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · exact hNot _ hProp
  · exact hab rfl

omit [Nonempty B] in
private theorem localA_probe_block (q : Gate) (P E A : QMat) (i j : M)
    (hBlock : ∀ a b, (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) (a,i) (b,j) = A a b) :
    matterBlock (localLiftA q * ((P ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) *
        (localLiftA q)ᴴ) i j = A ⊗ₖ E := by
  let L := ((1 : QMat) ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)
  have hProbe : (P ⊗ₖ E) ⊗ₖ (1 : CMatrix M M) =
      L * localLiftA (P ⊗ₖ (1 : CMatrix M M)) := by
    rw [localLiftA_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have he : localLiftA q * ((P ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * (localLiftA q)ᴴ =
      L * localLiftA (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) := by
    rw [hProbe, ← Matrix.mul_assoc (localLiftA q), localLiftA_comm_siteB]
    simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.mul_assoc, L]
  rw [he]
  ext ⟨a,c⟩ ⟨b,d⟩
  change (L * localLiftA (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ)) ((a,c),i) ((b,d),j) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hInner (r : Path) : (∑ m : M, L ((a,c),i) (r,m) *
      localLiftA (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) (r,m) ((b,d),j)) =
      ((1 : QMat) a r.1 * E c r.2) * ((if r.2 = d then 1 else 0) * A r.1 b) := by
    rw [Finset.sum_eq_single i]
    · rcases r with ⟨u,v⟩
      simp [L, Matrix.kroneckerMap_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, hBlock]
    · intro m _ hm
      simp [L, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hm)]
    · simp
  simp_rw [hInner]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · simp [Matrix.kroneckerMap_apply, mul_comm]
    · intro e _ hn
      simp [hn]
    · simp
  · intro e _ hn
    simp [Matrix.one_apply_ne (Ne.symm hn)]
  · simp

private theorem clock_probe_of_blocks (ctx : QuantumContext B) (g : Gate)
    (P E A : QMat) (i j : M)
    (hBlock : ∀ a b, (g * (P ⊗ₖ (1 : CMatrix M M)) * gᴴ) (a,i) (b,j) = A a b) :
    let W := (localLiftA g)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB
    weightedBusEffect ctx.ω.matrix
        (Wᴴ * ((P ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * W) i j =
      (ctx.ω.matrix * ((((ctx.LA i.1)ᴴ * A) * ctx.LA j.1) ⊗ₖ
        (((ctx.LB i.1)ᴴ * E) * ctx.LB j.1))).trace := by
  dsimp only
  rw [weighted_block_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let L := localLiftA g
  let O := (P ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)
  have hAssoc : (Dᴴ * L) * O * (Lᴴ * D) = Dᴴ * (L * O * Lᴴ) * D := by
    simp only [Matrix.mul_assoc]
  rw [hAssoc, clock_pull_block, localA_probe_block g P E A i j hBlock,
    branch, branch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

section Clock

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B), InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
variable (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hH hDiag hNe hKern hSlice g hg hG in
private theorem clock_edges_have_uniform_order_type
    (hs : ∃ x y : M, H x y ≠ 0 ∧ x.1 = y.1) :
    ∀ i j, H i j ≠ 0 → i.1 = j.1 := by
  obtain ⟨x,y,hxy,hord⟩ := hs
  obtain ⟨P,k,hk,hAt⟩ := g16_pauli_edge_blocks ctx H hH hDiag hNe hKern hSlice g hg hG
  let W : WMat := localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hW : W ∈ ctx.G := ctx.hG_mul _ hg _ ctx.hD_mem
  obtain ⟨d,z,hz⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (P ⊗ₖ (1 : QMat))
  have hEntry (i j : M) (he : H i j ≠ 0) :
      (ctx.ω.matrix * ((branch ctx i.1)ᴴ * branch ctx j.1)).trace * k = z := by
    have hn : i ≠ j := fun e => he (e ▸ hDiag i)
    have h := clock_probe_of_blocks ctx gᴴ P 1 ((k * H i j) • (1 : QMat)) i j (by
      intro a b
      rw [Matrix.conjTranspose_conjTranspose, hAt i j he]
      simp [mul_comm])
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    change weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * W) i j = _ at h
    have hh := congrFun (congrFun hz i) j
    change weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * W) i j =
      (Matrix.diagonal d + z • H) i j at hh
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_one, Matrix.smul_kronecker,
      Matrix.mul_smul, Matrix.trace_smul] at hh
    have hh' : (k * H i j) * (ctx.ω.matrix * ((branch ctx i.1)ᴴ * branch ctx j.1)).trace =
        z * H i j := by
      simpa [branch, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
        Matrix.mul_assoc, Matrix.diagonal_apply_ne _ hn, smul_eq_mul] using hh
    apply mul_right_cancel₀ he
    linear_combination hh'
  have hz' := hEntry x y hxy
  rw [hord, (branch_unit ctx y.1).1, Matrix.mul_one, ctx.ω.trace_one, one_mul] at hz'
  intro i j he
  by_contra hij
  exact clock_overlap_ne_one ctx hSlice _ _ hij
    (mul_right_cancel₀ hk ((hEntry i j he).trans (hz'.symm.trans (one_mul k).symm)))

omit [Nonempty B] in
private theorem supported_probe_entries (q : Gate) (hU : qᴴ * q = 1)
    (S T : Finset M) (hMove : q * (Qproj S) * qᴴ = Qproj T)
    (P A : QMat) (J : CMatrix M M)
    (hP : q * (P ⊗ₖ mediatorSupportProj S) * qᴴ = A ⊗ₖ J)
    (i j : M) (hj : j ∈ T) (a b : Qubit) :
    (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) (a,i) (b,j) = (J i j • A) a b := by
  have he : (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) * (Qproj T) = A ⊗ₖ J := by
    calc
      _ = q * ((P ⊗ₖ (1 : CMatrix M M)) * (qᴴ * q) * (Qproj S)) * qᴴ := by
        rw [← hMove]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hU, Matrix.mul_one]
        change q * ((P ⊗ₖ (1 : CMatrix M M)) * ((1 : QMat) ⊗ₖ mediatorSupportProj S)) * qᴴ = _
        rwa [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hh := congrFun (congrFun he (a,i)) (b,j)
  change ((q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) *
      ((1 : QMat) ⊗ₖ mediatorSupportProj T)) (a,i) (b,j) = _ at hh
  rw [kronecker_support_diagonal, Matrix.mul_diagonal, if_pos hj, mul_one] at hh
  simpa [Matrix.kroneckerMap_apply, mul_comm] using hh

omit [Nonempty B] in
private theorem tracezero_probe_on_half_gram (q : Gate) (P : QMat) (hP : P.trace = 0)
    (i : M) (hGram : let R : CMatrix Qubit M := fun b k => q (0,i) (b,k)
      R * Rᴴ = (1 / 2 : ℂ) • (1 : QMat)) :
    (q * (P ⊗ₖ (1 : CMatrix M M)) * qᴴ) (0,i) (0,i) = 0 := by
  let R : CMatrix Qubit M := fun b k => q (0,i) (b,k)
  have hR (b d : Qubit) : (∑ k : M, R b k * star (R d k)) =
      (1 / 2 : ℂ) * (1 : QMat) b d := by
    simpa [R, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hGram b) d
  have hInner (b : Qubit) (k : M) : ((P ⊗ₖ (1 : CMatrix M M)) * qᴴ) (b,k) (0,i) =
      ∑ d : Qubit, P b d * star (R d k) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [R, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
    · intro l _ hl
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hl)]
    · simp
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hInner, ← show ∀ b k, R b k = q (0,i) (b,k) from fun _ _ => rfl, Finset.mul_sum]
  have hTerm (b d : Qubit) (k : M) : R b k * (P b d * star (R d k)) =
      P b d * (R b k * star (R d k)) := by ring
  simp_rw [hTerm]
  calc
    (∑ b : Qubit, ∑ k : M, ∑ d : Qubit, P b d * (R b k * star (R d k))) =
        ∑ b : Qubit, ∑ d : Qubit, P b d * ((1 / 2 : ℂ) * (1 : QMat) b d) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hR]
    _ = 0 := by
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have he : (∑ b : Qubit, P b b * (1 / 2 : ℂ)) = P.trace * (1 / 2 : ℂ) := by
        rw [Matrix.trace, ← Finset.sum_mul]
        rfl
      rw [he, hP, zero_mul]

omit [Nonempty B] in
private theorem transverse_order_test (T : Finset M) (K J H : CMatrix M M)
    (w : ℂ) (hw : w ≠ 0)
    (hK : ∀ i j, K i j = if i ∈ T ∧ j ∈ T then w * H i j else 0)
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0)
    (hKsq : K * K = mediatorSupportProj T)
    (hJsq : J * J = mediatorSupportProj T)
    (hJS : ∀ i j, i ∉ T ∨ j ∉ T → J i j = 0)
    (hJD : ∀ i, J i i = 0) (hCD : ∀ i, (J * K) i i = 0)
    (x : M) (hx : x ∈ T) (hx0 : x.1 = 0)
    (F : Qubit → Qubit → ℂ)
    (hX : ∃ t : ℂ, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → F i.1 j.1 * J i j = t * H i j)
    (hY : ∃ t : ℂ, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → F i.1 j.1 * (J * K) i j = t * H i j) :
    F 0 0 = 0 ∧ F 0 1 = 0 := by
  let C := J * K
  have hCS (i j : M) (h : i ∉ T ∨ j ∉ T) : C i j = 0 := by
    rw [show C = J * K from rfl, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases h with hi | hj
    · rw [hJS _ _ (.inl hi), zero_mul]
    · simp [hK, hj]
  have hBack : C * K = J := by
    rw [show C = J * K from rfl, Matrix.mul_assoc, hKsq]
    ext i j
    by_cases hj : j ∈ T
    · simp [mediatorSupportProj, Matrix.mul_diagonal, hj]
    · simp [mediatorSupportProj, Matrix.mul_diagonal, hj, hJS _ _ (.inr hj)]
  have hSupport (j : M) (hj : j ∉ T) : K j x = 0 := by simp [hK, hj]
  have hKill (J₀ J₁ : CMatrix M M) (hMul : J₀ * K = J₁)
      (hRow : ∀ j, j.1 = x.1 → J₀ x j = 0) (j : M) (hj : j.1 ≠ x.1) :
      J₁ x j = 0 := by
    rw [← hMul, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.1 = x.1
    · rw [hRow _ hk, zero_mul]
    · have he : k.1 = j.1 := by
        revert hk hj
        generalize x.1 = a
        generalize k.1 = b
        generalize j.1 = c
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      simp [hK, hCross _ _ he]
  have hKill' (J₀ J₁ : CMatrix M M) (hMul : J₀ * K = J₁)
      (hRow : ∀ j, j.1 ≠ x.1 → J₀ x j = 0) (j : M) (hj : j.1 = x.1) :
      J₁ x j = 0 := by
    rw [← hMul, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.1 = x.1
    · simp [hK, hCross _ _ (hk.trans hj.symm)]
    · rw [hRow _ hk, zero_mul]
  have hRowNe : ¬ ∀ j, J x j = 0 := by
    intro h
    have he := congrFun (congrFun hJsq x) x
    simp [Matrix.mul_apply, h, mediatorSupportProj, hx] at he
  obtain ⟨t, ht⟩ := hX
  obtain ⟨u, hu⟩ := hY
  constructor
  · by_contra hf
    have sameRow (A : CMatrix M M) (hAS : ∀ j, j ∉ T → A x j = 0)
        (hAD : A x x = 0) (z : ℂ)
        (hA : ∀ j ∈ T, x ≠ j → F x.1 j.1 * A x j = z * H x j) :
        ∀ j, j.1 = x.1 → A x j = 0 := by
      intro j hj
      by_cases hmem : j ∈ T
      · by_cases hne : x = j
        · simpa [← hne] using hAD
        · have h := hA j hmem hne
          rw [hj, hx0, hCross _ _ hj.symm, mul_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hf
      · exact hAS j hmem
    have hJr := sameRow J (fun j hj => hJS _ _ (.inr hj)) (hJD x) t (ht x hx)
    have hCr := sameRow C (fun j hj => hCS _ _ (.inr hj)) (hCD x) u (hu x hx)
    exact hRowNe (fun j => if he : j.1 = x.1 then hJr j he else hKill C J hBack hCr j he)
  · by_contra hf
    have crossRow (A : CMatrix M M) (hAS : ∀ j, j ∉ T → A x j = 0)
        (hAD : (A * K) x x = 0) (z : ℂ)
        (hA : ∀ j ∈ T, x ≠ j → F x.1 j.1 * A x j = z * H x j) :
        ∀ j, j.1 ≠ x.1 → A x j = 0 := by
      have h1 (j : M) (hj : j.1 ≠ x.1) : j.1 = 1 := by
        rw [hx0] at hj
        revert hj
        generalize j.1 = a
        fin_cases a <;> decide
      have hm (j : M) : F 0 1 * (A x j * K j x) =
          (z / w) * (K x j * K j x) := by
        by_cases hmem : j ∈ T
        · by_cases hj : j.1 = x.1
          · simp [hK, hCross _ _ hj]
          · have e := hA j hmem (fun h => hj (congrArg Prod.fst h.symm))
            rw [hx0, h1 j hj] at e
            have hEntry : K x j = w * H x j := by simp [hK, hx, hmem]
            rw [← mul_assoc, e, hEntry]
            field_simp
        · rw [hSupport _ hmem, mul_zero, mul_zero, mul_zero, mul_zero]
      have hs := Finset.sum_congr (rfl : (Finset.univ : Finset M) = Finset.univ) (fun j _ => hm j)
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.mul_apply, ← Matrix.mul_apply,
        hAD, mul_zero, hKsq] at hs
      have hz : z = 0 := by
        simpa [mediatorSupportProj, hx, hw] using hs.symm
      intro j hj
      by_cases hmem : j ∈ T
      · have e := hA j hmem (fun h => hj (congrArg Prod.fst h.symm))
        rw [hx0, h1 j hj, hz, zero_mul] at e
        exact (mul_eq_zero.mp e).resolve_left hf
      · exact hAS j hmem
    have hJr := crossRow J (fun j hj => hJS _ _ (.inr hj)) (hCD x) t (ht x hx)
    have hCr := crossRow C (fun j hj => hCS _ _ (.inr hj))
      (by rw [hBack, hJD]) u (hu x hx)
    exact hRowNe (fun j => if he : j.1 = x.1 then hKill' C J hBack hCr j he else hJr j he)

include hH hDiag hNe hKern hSlice hr c hc g hg hG in
private theorem clock_excludes_all_cross_order_edges
    (hCross : ∀ i j, i.1 = j.1 → H i j = 0) : False := by
  obtain ⟨_, _, _, w, _, e, T, J, _, hw, _, _, he, hTCard, hNoniso, _, _, hKsq,
    hMove, _, _, _, hZ, hJherm, hJsq, hJD, _, hX, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  let S := compSet H hH c
  let K : CMatrix M M := Matrix.of fun i j => if i ∈ T ∧ j ∈ T then
    ((e * (w / 2) : ℝ) : ℂ) * H i j else 0
  let K₀ : CMatrix M M := Matrix.of fun i j => if i ∈ T ∧ j ∈ T then
    ((w / 2 : ℝ) : ℂ) * H i j else 0
  have hK : K = (e : ℂ) • K₀ := by
    ext i j
    by_cases hi : i ∈ T ∧ j ∈ T <;> simp [K, K₀, hi, mul_assoc]
  have heSq : (e : ℂ) * (e : ℂ) = 1 := by rcases he with rfl | rfl <;> norm_num
  have heNe : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hKsq' : K * K = mediatorSupportProj T := by
    simpa only [hK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, heSq, one_smul] using hKsq
  have hMove' : g * (Qproj S) * gᴴ = Qproj T := by
    rw [component_projection_eq H hH c] at hMove
    exact hMove
  have hLeft := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hZ' : g * (pauliZ ⊗ₖ mediatorSupportProj S) * gᴴ = (1 : QMat) ⊗ₖ K := by
    have hP : (pauliZ ⊗ₖ (1 : CMatrix M M)) * (Qproj S) = pauliZ ⊗ₖ mediatorSupportProj S := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hP]
    calc
      _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (g * (Qproj S) * gᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc gᴴ g, hLeft, Matrix.one_mul]
      _ = _ := by
        rw [hMove', hK, Matrix.kronecker_smul]
        exact hZ
  have hX' : g * (pauliX ⊗ₖ mediatorSupportProj S) * gᴴ = pauliZ ⊗ₖ J := by
    rw [component_projection_eq H hH c] at hX
    exact hX
  have hY' : g * ((pauliX * pauliZ) ⊗ₖ mediatorSupportProj S) * gᴴ =
      pauliZ ⊗ₖ (J * K) := by
    have hp : mediatorSupportProj S * mediatorSupportProj S = mediatorSupportProj S := by
      rw [mediatorSupportProj, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    calc
      _ = (g * (pauliX ⊗ₖ mediatorSupportProj S) * gᴴ) *
          (g * (pauliZ ⊗ₖ mediatorSupportProj S) * gᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc gᴴ g, hLeft, Matrix.one_mul,
          ← Matrix.mul_assoc (pauliX ⊗ₖ _), ← Matrix.mul_kronecker_mul, hp]
      _ = _ := by rw [hX', hZ', ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hJSC : ∀ i j, i ∉ T ∨ j ∉ T → J i j = 0 :=
    hermitian_square_support J T hJherm hJsq
  have hCD (i : M) : (J * K) i i = 0 := by
    by_cases hi : i ∈ T
    · have hGram := g16_image_rows_half_gram ctx H hH hDiag hNe hKern hSlice hr c hc
        g hg hG T hMove' 0 i hi
      have hTrace : (pauliX * pauliZ).trace = 0 := by
        norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliZ]
      have h := supported_probe_entries g hLeft S T hMove' (pauliX * pauliZ) pauliZ
        (J * K) hY' i i hi 0 0
      rw [tracezero_probe_on_half_gram g _ hTrace i hGram] at h
      simpa [pauliZ] using h.symm
    · rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ => by
        change J i j * K j i = 0
        rw [hJSC _ _ (.inl hi), zero_mul]
  have hTpos : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hTpos
  obtain ⟨y,hy,hxy⟩ := hNoniso x hx
  have hx₀ : ∃ a ∈ T, (a : M).1 = 0 := by
    by_cases h : x.1 = 0
    · exact ⟨x,hx,h⟩
    · have hh : y.1 = 0 := by
        have hne : x.1 ≠ y.1 := fun e => hxy (hCross _ _ e)
        revert h hne
        generalize x.1 = a
        generalize y.1 = b
        fin_cases a <;> fin_cases b <;> decide
      exact ⟨y,hy,hh⟩
  obtain ⟨i₀,hi₀,hiOrd⟩ := hx₀
  let F (E : QMat) (a b : Qubit) := (ctx.ω.matrix *
    ((((ctx.LA a)ᴴ * pauliZ) * ctx.LA b) ⊗ₖ (((ctx.LB a)ᴴ * E) * ctx.LB b))).trace
  have hObs (E P : QMat) (L : CMatrix M M)
      (hP : g * (P ⊗ₖ mediatorSupportProj S) * gᴴ = pauliZ ⊗ₖ L) :
      ∃ t : ℂ, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → F E i.1 j.1 * L i j = t * H i j := by
    let W := (localLiftA g)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB
    have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_adj _ hg) _ ctx.hD_mem
    obtain ⟨d,t,ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (P ⊗ₖ E)
    refine ⟨t, fun i _ j hj hij => ?_⟩
    have he' := congrFun (congrFun ht i) j
    change weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ E) ⊗ₖ (1 : CMatrix M M)) * W) i j =
      (Matrix.diagonal d + t • H) i j at he'
    rw [clock_probe_of_blocks ctx g P E (L i j • pauliZ) i j
      (supported_probe_entries g hLeft S T hMove' P pauliZ L hP i j hj)] at he'
    simpa [F, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker,
      Matrix.trace_smul, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_comm (L i j)] using he'
  have hTest (E : QMat) : F E 0 0 = 0 ∧ F E 0 1 = 0 :=
    transverse_order_test T K J H _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero heNe (div_ne_zero hw two_ne_zero)))
      (fun _ _ => rfl) hCross hKsq' hJsq hJSC hJD hCD i₀ hi₀ hiOrd (F E)
      (hObs E pauliX J hX') (hObs E (pauliX * pauliZ) (J * K) hY')
  have hAn (b : Qubit) (hb : ∀ E : QMat, F E 0 b = 0) :
      (ctx.LA 0)ᴴ * pauliZ * ctx.LA b =
        ((ctx.LA 0)ᴴ * pauliZ * ctx.LA b) 0 0 • pauliZ := by
    apply trace_annihilator_equatorial ctx.ω.matrix hSlice
    intro E
    have hh := hb (ctx.LB 0 * E * (ctx.LB b)ᴴ)
    simpa only [F, Matrix.mul_assoc, ← Matrix.mul_assoc (ctx.LB 0)ᴴ (ctx.LB 0),
      ← Matrix.mul_assoc (ctx.LB b)ᴴ (ctx.LB b), (ctx.hLB_unit 0).1,
      (ctx.hLB_unit b).1, Matrix.one_mul, Matrix.mul_one] using hh
  have h00 := hAn 0 fun E => (hTest E).1
  have h01 := hAn 1 fun E => (hTest E).2
  let A := (ctx.LA 0)ᴴ * pauliZ
  let z := (A * ctx.LA 0) 0 0
  let u := (A * ctx.LA 1) 0 0
  have hZZ : pauliZ * pauliZ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hInv : (pauliZ * ctx.LA 0) * A = 1 := by
    simp only [A, Matrix.mul_assoc, ← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ,
      (ctx.hLA_unit 0).2, Matrix.one_mul, hZZ]
  have hu : u ≠ 0 := by
    intro hu
    have hh : A * ctx.LA 1 = u • pauliZ := h01
    rw [hu, zero_smul] at hh
    have hZero := congrArg (fun X : QMat => (pauliZ * ctx.LA 0) * X * (ctx.LA 1)ᴴ) hh
    apply one_ne_zero (α := QMat)
    simpa only [← Matrix.mul_assoc, hInv, Matrix.one_mul, (ctx.hLA_unit 1).2,
      Matrix.mul_zero, Matrix.zero_mul] using hZero
  apply ctx.hTO_not_prop.1 (z / u)
  have hh : A * ctx.LA 0 = A * ((z / u) • ctx.LA 1) := by
    change A * ctx.LA 0 = _
    rw [show A * ctx.LA 0 = z • pauliZ from h00, Matrix.mul_smul,
      show A * ctx.LA 1 = u • pauliZ from h01, smul_smul, div_mul_cancel₀ _ hu]
  have hr' := congrArg ((pauliZ * ctx.LA 0) * ·) hh
  simpa only [← Matrix.mul_assoc, hInv, Matrix.one_mul] using hr'

include hH hDiag hNe hKern hSlice hr c hc g hg hG in
/-- The admitted clock confines every nonzero phase edge to one physical order. -/
theorem r3_ge3_g16_all_edges_same_order :
    ∀ i j, H i j ≠ 0 → i.1 = j.1 := by
  by_cases hs : ∃ x y : M, H x y ≠ 0 ∧ x.1 = y.1
  · exact clock_edges_have_uniform_order_type ctx H hH hDiag hNe hKern hSlice g hg hG hs
  · exact (clock_excludes_all_cross_order_edges ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
      (fun i j he => Classical.byContradiction fun hn => hs ⟨i,j,hn,he⟩)).elim

end Clock

-- The finite linear-independence proof from NativeR12ActiveClose is reproduced
-- here so the rank-three overlay depends only on the frozen Master stack.
private theorem terminal_component_destination_card
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a : Qubit) (c : GraphComp H hH)
    (hOrder : ∀ j, compOf H hH j = c → j.1 = a)
    (x y : {j // compOf H hH j = c}) (hEdge : H y.val x.val ≠ 0)
    {O : Type*} [Fintype O] (eOut : O ↪ Qubit × B)
    (hSupp : ∀ (p q : Path) (k j : Qubit × B), compOf H hH j = c →
      k ∉ Set.range eOut → ctx.T (p,k) (q,j) = 0) :
    Fintype.card {j // compOf H hH j = c} + 1 ≤ Fintype.card O := by
  let C := {j : M // compOf H hH j = c}
  let E := compressedEffect ctx.ω.matrix ctx.T
  have hxy : x.val ≠ y.val := by
    intro h
    exact hEdge (by rw [h, hDiag])
  have hUnitDiag (i : M) : matUnit x.val y.val i i = 0 := by
    by_cases hi : i = x.val
    · subst i
      simp [matUnit,hxy]
    · simp [matUnit,hi]
  let gen : Option C → CMatrix M M :=
    Option.elim' (matUnit x.val y.val) (fun i => matUnit i.val i.val)
  let X := Fintype.linearCombination ℂ gen
  let F : (Option C → ℂ) →ₗ[ℂ] (O → ℂ) :=
    { toFun := fun v k => (E (eOut k) * X v).trace
      map_add' := by intro v w; funext k; simp [map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro z v; funext k; simp [map_smul, Matrix.trace_smul] }
  have hX (v : Option C → ℂ) :
      X v = v none • matUnit x.val y.val + ∑ i : C, v (some i) • matUnit i.val i.val := by
    rw [Fintype.linearCombination_apply, Fintype.sum_option]
    rfl
  have hz (v : Option C → ℂ) (i j : M) (h : compOf H hH i ≠ c ∨ compOf H hH j ≠ c) :
      X v i j = 0 := by
    rw [hX]
    have hEntry (u w : C) : matUnit u.val w.val i j = 0 := by
      rcases h with hi | hj
      · exact by simp [matUnit, show i ≠ u.val from fun h => hi (h ▸ u.property)]
      · exact by simp [matUnit, show j ≠ w.val from fun h => hj (h ▸ w.property)]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, hEntry]
  have hPop (v : Option C → ℂ) (hF : F v = 0) (k : M) : (E k * X v).trace = 0 := by
    by_cases hk : k ∈ Set.range eOut
    · obtain ⟨l,rfl⟩ := hk
      exact congrFun hF l
    · change (compressedEffect ctx.ω.matrix ctx.T k * X v).trace = 0
      rw [compressedEffect_trace_eq_diag_sum]
      apply Finset.sum_eq_zero
      intro p _
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      rintro ⟨q,j⟩ _
      by_cases hj : compOf H hH j = c
      · rw [Matrix.conjTranspose_apply, hSupp p q k j hj hk, star_zero, mul_zero]
      · have hzero : (ctx.T * (ctx.ω.matrix ⊗ₖ X v)) (p,k) (q,j) = 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro l _
          rw [Matrix.kroneckerMap_apply, hz v l.2 j (Or.inr hj), mul_zero, mul_zero]
        rw [hzero, zero_mul]
  have hF : Function.Injective F := by
    have hzero (v : Option C → ℂ) (hv : F v = 0) : v = 0 := by
      have ht : (X v).trace = 0 := by
        conv_lhs => rw [← Matrix.one_mul (X v),
          ← sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T
            (ctx.hG_unit _ ctx.hT_mem).1, Matrix.sum_mul, Matrix.trace_sum]
        exact Finset.sum_eq_zero fun k _ => hPop v hv k
      have hb (b : Qubit) (hb : b ≠ a) (j : B) : X v (b,j) (b,j) = 0 :=
        hz v _ _ (Or.inl (fun hc => hb (hOrder _ hc)))
      have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T (X v) := by
        refine ⟨hPop v hv, fun b => ?_⟩
        rw [trace_orderProj_mul]
        by_cases hba : b = a
        · subst b
          rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_eq_single a] at ht
          · exact ht
          · intro b _ hb'
            exact Finset.sum_eq_zero fun j _ => hb b hb' j
          · simp
        · exact Finset.sum_eq_zero fun j _ => hb b hba j
      obtain ⟨hd, hTr⟩ := (hKer _).mp hK
      have hs (i : C) : v (some i) = 0 := by
        have hi := hd i.val
        rw [hX] at hi
        simp only [Matrix.add_apply, Matrix.smul_apply, hUnitDiag, smul_zero, zero_add,
          Matrix.sum_apply] at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa [matUnit] using hi
        · intro j _ hji
          have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
          simp [matUnit,hne]
        · simp
      have hn : v none = 0 := by
        have he : X v = v none • matUnit x.val y.val := by simp [hX,hs]
        rw [he, Matrix.mul_smul, Matrix.trace_smul, trace_mul_matUnit, smul_eq_mul] at hTr
        exact (mul_eq_zero.mp hTr).resolve_right hEdge
      funext i
      cases i with
      | none => exact hn
      | some j => exact hs j
    intro v w h
    exact sub_eq_zero.mp (hzero (v - w) (by rw [map_sub,h,sub_self]))
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_option] using
    LinearMap.finrank_le_finrank_of_injective hF
 

section Terminal

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B), InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
variable (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem component_physical_order (E : CMatrix M M) (hE : E.IsHermitian)
    (hSame : ∀ i j, E i j ≠ 0 → i.1 = j.1) (i j : M)
    (hComp : compOf E hE i = compOf E hE j) : i.1 = j.1 := by
  have hp := (compOf_eq_iff E hE i j).mp hComp
  clear hComp
  induction hp with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hSame _ _ he.2)

omit [Fintype B] [Nonempty B] in
private theorem whole_projector_diagonal (S : Finset M) :
    (Wproj S) = (Matrix.diagonal fun p : Whole M => if p.2 ∈ S then 1 else 0) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hi : i = j <;> by_cases hp : p = q <;>
    simp [mediatorSupportProj, Matrix.kroneckerMap_apply, hi, hp]

include hH hDiag hNe hKern hSlice hr c hc g hg hG in
/-- A strict G16 terminal cannot transport a large component to a support of at
most four native labels. -/
theorem r3_ge3_g16A_terminal_no_four_label_transport
    (S : Finset M) (hCard : S.card ≤ 4)
    (hMove : ctx.T * (Wproj (compSet H hH c)) * ctx.Tᴴ = Wproj S) : False := by
  have hc4 := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).1
  have hSame := r3_ge3_g16_all_edges_same_order ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
  obtain ⟨i, hi, j, _, hij, _, _, he, _⟩ := exists_two_neighbors_in_large_component H hH c hc
  have hic := (Finset.mem_filter.mp hi).2
  have hjc := ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, he⟩)).symm.trans hic
  let emb : S ↪ M := ⟨Subtype.val, Subtype.val_injective⟩
  have hInter : (Wproj S) * ctx.T = ctx.T * (Wproj (compSet H hH c)) := by
    rw [← hMove, Matrix.mul_assoc (ctx.T * _), (ctx.hG_unit _ ctx.hT_mem).1, Matrix.mul_one]
  have hDest := terminal_component_destination_card ctx H hH hDiag hKern i.1 c
    (fun j hj => component_physical_order H hH hSame _ _ (hj.trans hic.symm))
    ⟨j,hjc⟩ ⟨i,hic⟩ he emb (by
      intro p q k j hj hk
      have hk' : k ∉ S := fun h => hk ⟨⟨k,h⟩, rfl⟩
      have hj' : j ∈ compSet H hH c := by simp [compSet, hj]
      have h := congrFun (congrFun hInter (p,k)) (q,j)
      change ((Wproj S) * ctx.T) (p,k) (q,j) =
        (ctx.T * (Wproj (compSet H hH c))) (p,k) (q,j) at h
      rw [whole_projector_diagonal, whole_projector_diagonal, Matrix.diagonal_mul,
        Matrix.mul_diagonal, if_neg hk', if_pos hj', zero_mul, mul_one] at h
      exact h.symm)
  have hSrcCard : Fintype.card {j // compOf H hH j = c} = 4 := by
    rw [← hc4, compSet, Finset.card_filter]
    simp [Fintype.card_subtype]
  rw [hSrcCard, Fintype.card_coe] at hDest
  omega


include hH hDiag hNe hKern hSlice hr c hc g hg hG in
/-- With at most two two-vertex components there is a unique possible matching
image. A monomial B letter preserves that union, and the A orbit closes on
four-label coordinate projectors even when the matching image is reached. -/
theorem r3_ge3_g16A_exclusion_of_monomialB_and_at_most_two_edge_components
    (hEdges : ∀ d e f : GraphComp H hH, (compSet H hH d).card = 2 →
      (compSet H hH e).card = 2 → (compSet H hH f).card = 2 → d = e ∨ d = f ∨ e = f)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit word = ctx.T)
    (hMonoB : ∀ b, LocalLetter.siteB b ∈ word → IsR3SplitOrLocal b ∅) : False := by
  let Large := {d : GraphComp H hH // 3 ≤ (compSet H hH d).card}
  let P (d : Large) := Qproj (compSet H hH d.val)
  let U (d e : GraphComp H hH) := compSet H hH d ∪ compSet H hH e
  let G16 (a : Gate) (ha : localLiftA a ∈ ctx.G) :=
    IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1
  let Match (S : Finset M) := ∃ d e : GraphComp H hH, d ≠ e ∧
    (compSet H hH d).card = 2 ∧ (compSet H hH e).card = 2 ∧ S = U d e
  let Image (S : Finset M) := ∃ (d : Large) (a : Gate) (ha : localLiftA a ∈ ctx.G),
    G16 a ha ∧ a * P d * aᴴ = Qproj S
  let Good (S : Finset M) := (∃ d : Large, S = compSet H hH d.val) ∨ (Match S ∧ Image S)
  have hCard (d : Large) : (compSet H hH d.val).card = 4 :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d.val d.property g hg hG).1
  have hUnique (S T : Finset M) (hS : Match S) (hT : Match T) : S = T := by
    obtain ⟨d,e,hde,hd,he,rfl⟩ := hS
    obtain ⟨f,k,hfk,hf,hk,rfl⟩ := hT
    have hPair (x : GraphComp H hH) (hx : (compSet H hH x).card = 2) : x = d ∨ x = e := by
      rcases hEdges x d e hx hd he with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hde h).elim
    rcases hPair f hf with rfl | rfl <;> rcases hPair k hk with rfl | rfl
    · exact (hfk rfl).elim
    · rfl
    · exact Finset.union_comm _ _
    · exact (hfk rfl).elim
  have hShape (S : Finset M) (hS : S.card = 4)
      (hN : ∀ i ∈ S, ∃ j ∈ S, H i j ≠ 0)
      (hClosed : ∀ i ∈ S, ∀ j ∉ S, H i j = 0) :
      (∃ d : Large, S = compSet H hH d.val) ∨ Match S := by
    have hSub (i : M) (hi : i ∈ S) := component_inside_closed_set H hH S hClosed i hi
    by_cases h : ∃ i ∈ S, 3 ≤ (compSet H hH (compOf H hH i)).card
    · obtain ⟨i,hi,hiL⟩ := h
      let d : Large := ⟨compOf H hH i, hiL⟩
      exact Or.inl ⟨d, (Finset.eq_of_subset_of_card_le (hSub i hi) (by rw [hCard d, hS])).symm⟩
    have hTwo (i : M) (hi : i ∈ S) : (compSet H hH (compOf H hH i)).card = 2 := by
      obtain ⟨j,_,hij⟩ := hN i hi
      have hij' : i ≠ j := fun e => hij (e ▸ hDiag i)
      have hEq := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij',hij⟩)
      have hn : 1 < (compSet H hH (compOf H hH i)).card :=
        Finset.one_lt_card.mpr ⟨i, by simp [compSet], j,
        by simp [compSet,hEq.symm], hij'⟩
      have hNL : ¬ 3 ≤ (compSet H hH (compOf H hH i)).card := fun he => h ⟨i,hi,he⟩
      omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let d := compOf H hH i
    have hd : (compSet H hH d).card = 2 := hTwo i hi
    have hOutside : ¬ S ⊆ compSet H hH d := by
      intro hs
      have hle := Finset.card_le_card hs
      omega
    obtain ⟨j,hj,hjd⟩ := Finset.not_subset.mp hOutside
    let e := compOf H hH j
    have he : (compSet H hH e).card = 2 := hTwo j hj
    have hde : d ≠ e := fun hde => hjd (by simp [compSet, e, hde])
    have hD : Disjoint (compSet H hH d) (compSet H hH e) := by
      rw [Finset.disjoint_left]
      intro k hk hl
      exact hde ((Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hl).2)
    have hUnion : (U d e).card = 4 := by
      change (compSet H hH d ∪ compSet H hH e).card = 4
      rw [Finset.card_union_of_disjoint hD, hd, he]
    exact Or.inr ⟨d,e,hde,hd,he,(Finset.eq_of_subset_of_card_le
      (Finset.union_subset (hSub i hi) (hSub j hj)) (by rw [hS,hUnion])).symm⟩
  have hGMove (a : Gate) (ha : localLiftA a ∈ ctx.G) (hA : G16 a ha) (d : Large) :
      ∃ S : Finset M, Good S ∧ a * P d * aᴴ = Qproj S := by
    obtain ⟨_,_,_,_,_,_,S,_,_,_,_,_,_,hS,hN,hC,_,_,hMove,_⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d.val d.property a ha hA
    rw [component_projection_eq H hH d.val] at hMove
    refine ⟨S,?_,hMove⟩
    exact (hShape S hS hN hC).imp id (fun hh => ⟨hh,d,a,ha,hA,hMove⟩)
  have hAdj (a : Gate) (ha : localLiftA a ∈ ctx.G) :
      localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ ha
  -- Pick the inverse of a G16 letter reaching the matching image when
  -- that image exists. This inverse closes the return from a G16 product.
  have hBack :
      ∃ (r : Gate) (hr' : localLiftA r ∈ ctx.G), G16 r hr' ∧
        ∀ S, Good S → ∃ T, Good T ∧ rᴴ * (Qproj S) * r = Qproj T := by
    by_cases hHas : ∃ S, Match S ∧ Image S
    · obtain ⟨S,hS,d,r,hr',hR,hMove⟩ := hHas
      have hUnit := localLiftA_unitary_left r (ctx.hG_unit _ hr').1
      refine ⟨r,hr',hR,?_⟩
      intro V hV
      rcases hV with ⟨e,rfl⟩ | ⟨hMatch,_⟩
      · simpa only [Matrix.conjTranspose_conjTranspose] using
          hGMove rᴴ (hAdj r hr') (r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc r hr' hR) e
      · refine ⟨compSet H hH d.val, Or.inl ⟨d,rfl⟩, ?_⟩
        rw [hUnique V S hMatch hS, ← hMove]
        change rᴴ * (r * P d * rᴴ) * r = P d
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc rᴴ r, hUnit, Matrix.one_mul, Matrix.mul_one]
    · refine ⟨g,hg,hG,?_⟩
      intro S hS
      rcases hS with ⟨d,rfl⟩ | hs
      · simpa only [Matrix.conjTranspose_conjTranspose] using
          hGMove gᴴ (hAdj g hg) (r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG) d
      · exact (hHas ⟨S,hs⟩).elim
  obtain ⟨r,hr',hR,hBack⟩ := hBack
  have hLargeA (a : Gate) (ha : localLiftA a ∈ ctx.G) (d : Large) :
      ∃ S : Finset M, Good S ∧ a * P d * aᴴ = Qproj S := by
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc a ha with hD | hA
    · obtain ⟨hS,_⟩ := r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc a ha
        (fun v => (hD v).1) (fun v => (hD v).2)
      have ha' := isR3SplitOrLocal_conjTranspose a _ hS
        (localLiftA_unitary_right a (ctx.hG_unit _ ha).2)
      have hRa : localLiftA (r * a) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ hr' _ ha
      have hRaG : G16 (r * a) hRa := by
        rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc (r * a) hRa with hD' | hG'
        · have hCancel : (r * a) * aᴴ = r := by
            rw [Matrix.mul_assoc, localLiftA_unitary_right a (ctx.hG_unit _ ha).2, Matrix.mul_one]
          have hm : localLiftA ((r * a) * aᴴ) ∈ ctx.G := by rw [hCancel]; exact hr'
          have hTransfer (k : Gate) (hk : localLiftA k ∈ ctx.G) (he : k = r) : G16 k hk := by
            subst k
            exact hR
          exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern
            hSlice hr c hc (r * a) aᴴ hRa (hAdj a ha)
            ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc (r * a) hRa
              (fun v => (hD' v).1) (fun v => (hD' v).2)).1⟩ ha' hm (hTransfer _ hm hCancel)).elim
        · exact hG'
      obtain ⟨T,hT,hMove⟩ := hGMove (r * a) hRa hRaG d
      obtain ⟨S,hS',hM⟩ := hBack T hT
      refine ⟨S,hS',?_⟩
      have hUnit := localLiftA_unitary_left r (ctx.hG_unit _ hr').1
      rw [← hMove, Matrix.conjTranspose_mul] at hM
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc rᴴ r, hUnit, Matrix.one_mul, Matrix.mul_one] using hM
    · exact hGMove a ha hA d
  have hA (a : Gate) (ha : localLiftA a ∈ ctx.G) (S : Finset M) (hS : Good S) :
      ∃ T : Finset M, Good T ∧ a * (Qproj S) * aᴴ = Qproj T := by
    rcases hS with ⟨d,rfl⟩ | ⟨_,d,q,hq,_,hQ⟩
    · exact hLargeA a ha d
    · have haq : localLiftA (a * q) ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
        exact ctx.hG_mul _ ha _ hq
      obtain ⟨T,hT,ht⟩ := hLargeA (a * q) haq d
      exact ⟨T,hT,by rw [← hQ, ← ht, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩
  have hB (b : Gate) (hb : localLiftB b ∈ ctx.G) (hm : IsR3SplitOrLocal b ∅)
      (S : Finset M) (hS : Good S) :
      ∃ T : Finset M, Good T ∧ b * (Qproj S) * bᴴ = Qproj T := by
    have hUnit := ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)
    obtain ⟨π,V,hV,hCols⟩ := monomial_columns_of_empty_split b
      (localLiftA_unitary_left b hUnit.1) hm
    have hGraph := (r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern hSlice
      g b hg hb hG π V hV hCols).1
    have hMap (d : GraphComp H hH) : ∃ e : GraphComp H hH,
        (compSet H hH d).map π.toEmbedding = compSet H hH e := by
      obtain ⟨i,hi⟩ := compSet_nonempty H hH d
      exact ⟨compOf H hH (π i), by
        simpa only [(Finset.mem_filter.mp hi).2] using compSet_map_edge_permutation H hH π hGraph i⟩
    refine ⟨S.map π.toEmbedding, ?_, monomial_support_transport b (localLiftA_unitary_right b hUnit.2)
      π V hCols S⟩
    rcases hS with ⟨d,rfl⟩ | ⟨hMatch,hImage⟩
    · obtain ⟨e,he⟩ := hMap d.val
      exact Or.inl ⟨⟨e,by rw [← he, Finset.card_map]; exact d.property⟩,he⟩
    · obtain ⟨d,e,hde,hd,he,hS⟩ := hMatch
      obtain ⟨f,hf⟩ := hMap d
      obtain ⟨k,hk⟩ := hMap e
      have hfk : f ≠ k := by
        intro h
        have heq : compSet H hH d = compSet H hH e := by
          apply Finset.map_injective π.toEmbedding
          rw [hf,hk,h]
        obtain ⟨i,hi⟩ := compSet_nonempty H hH d
        have hi' : i ∈ compSet H hH e := heq ▸ hi
        exact hde ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hi').2)
      have hNew : Match (S.map π.toEmbedding) := by
        refine ⟨f,k,hfk,by rw [← hf, Finset.card_map,hd],by rw [← hk, Finset.card_map,he],?_⟩
        rw [hS]
        change (compSet H hH d ∪ compSet H hH e).map π.toEmbedding = _
        rw [Finset.map_union,hf,hk]
      have hEq := hUnique (S.map π.toEmbedding) S hNew ⟨d,e,hde,hd,he,hS⟩
      exact Or.inr ⟨hNew,hEq.symm ▸ hImage⟩
  have hMove (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
      (hm : ∀ b, LocalLetter.siteB b ∈ w → IsR3SplitOrLocal b ∅)
      (S : Finset M) (hS : Good S) :
      ∃ T : Finset M, Good T ∧ localCircuit w * (Wproj S) * (localCircuit w)ᴴ = Wproj T := by
    induction w generalizing S with
    | nil => exact ⟨S,hS,by simp [localCircuit]⟩
    | cons l w ih =>
      have hl := hw l (List.mem_cons_self ..)
      have hStep : ∃ V : Finset M, Good V ∧ l.toMatrix * (Wproj S) * l.toMatrixᴴ = Wproj V := by
        cases l with
        | siteA a =>
          obtain ⟨V,hV,he⟩ := hA a hl S hS
          exact ⟨V,hV,whole_siteA_transport a _ _ he⟩
        | siteB b =>
          obtain ⟨V,hV,he⟩ := hB b hl (hm b (List.mem_cons_self ..)) S hS
          exact ⟨V,hV,whole_siteB_transport b _ _ he⟩
      obtain ⟨V,hV,hStep⟩ := hStep
      obtain ⟨T,hT,hTail⟩ := ih (fun k hk => hw _ (List.mem_cons_of_mem _ hk))
        (fun b hb => hm b (List.mem_cons_of_mem _ hb)) V hV
      refine ⟨T,hT,?_⟩
      change (localCircuit w * l.toMatrix) * _ * (localCircuit w * l.toMatrix)ᴴ = _
      rw [Matrix.conjTranspose_mul]
      calc
        _ = localCircuit w * (l.toMatrix * (Wproj S) * l.toMatrixᴴ) *
            (localCircuit w)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hStep,hTail]
  obtain ⟨T,hT,hMove⟩ := hMove word hWord hMonoB (compSet H hH c) (Or.inl ⟨⟨c,hc⟩,rfl⟩)
  have hTCard : T.card ≤ 4 := by
    rcases hT with ⟨d,rfl⟩ | ⟨⟨d,e,_,hd,he,rfl⟩,_⟩
    · exact (hCard d).le
    · change (compSet H hH d ∪ compSet H hH e).card ≤ 4
      exact (Finset.card_union_le _ _).trans (by rw [hd,he])
  rw [hTerminal] at hMove
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG T hTCard hMove

include hH hDiag hNe hKern hSlice hr c hc g hg hG in
/-- For tilted B, admission supplies monomiality. This excludes G16 on
all-large graphs and on graphs with isolated labels and at most two two-vertex components. -/
theorem r3_ge3_g16A_exclusion_of_tiltedB_and_at_most_two_edge_components
    (hEdges : ∀ d e f : GraphComp H hH, (compSet H hH d).card = 2 →
      (compSet H hH e).card = 2 → (compSet H hH f).card = 2 → d = e ∨ d = f ∨ e = f)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit word = ctx.T) : False := by
  apply r3_ge3_g16A_exclusion_of_monomialB_and_at_most_two_edge_components
    ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG hEdges word hWord hTerminal
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  intro b hb
  exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X))
    c hc hrB lam hlo.le hhi hlo.ne' hSliceB b ((liftA_mem_swap_iff ctx b).mpr (hWord _ hb))

include hH hDiag hNe hKern hSlice hr c hc g hg hG in
/-- An all-large equatorial-B graph excludes G16 when the signed probe rules out
B splits, through a triangle or a B marginal with four nonzero entries. -/
theorem r3_ge3_g16A_exclusion_of_equatorialB_and_all_large_of_probe_detection
    (hLarge : ∀ d : GraphComp H hH, 3 ≤ (compSet H hH d).card)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hDetect : (∃ x y z : M, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0) ∨
      (∀ a b : Qubit, reducedA_r3 ctx.swap.ω.matrix a b ≠ 0))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit word = ctx.T) : False := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hNoniso (x : M) : ∃ y : M, H x y ≠ 0 := by
    let d := compOf H hH x
    have hNot : ¬ compSet H hH d ⊆ {x} := by
      intro hz
      have he := Finset.card_le_card hz
      rw [Finset.card_singleton] at he
      have h := hLarge d
      omega
    obtain ⟨y, hy, hyx⟩ := Finset.not_subset.mp hNot
    have hPath := (compOf_eq_iff H hH x y).mp ((Finset.mem_filter.mp hy).2).symm
    cases hPath using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hyx (Finset.mem_singleton_self _)).elim
    | @head u v hv _ _ => exact ⟨v, hv.2⟩
  have hMono (b : Gate) (hb : LocalLetter.siteB b ∈ word) : IsR3SplitOrLocal b ∅ := by
    have hbG : localLiftB b ∈ ctx.G := hWord _ hb
    obtain ⟨S,hS⟩ := r3_ge3_g16A_siteB_split_or_local ctx H hH hDiag hNe hKern
      hSlice hSliceB c hc hr ⟨g,hg,hG⟩ b hbG
    have he := r3_ge3_g16_siteB_no_split_of_nonisolated_and_probe_detection
      ctx H hH hDiag hNe hKern hSlice hrB g b hg hbG hG S hS hNoniso
      (hDetect.imp id (fun h => ⟨h,c,hc⟩))
    rwa [he] at hS
  obtain ⟨d,hd⟩ := r3_ge3_g16A_word_transports_saturated_support_of_all_large
    ctx H hH hDiag hNe hKern hSlice hr g hg hG hLarge word hWord hMono c
  rw [hTerminal] at hd
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG _ ((r3_g16_comp_structure ctx hr H hH hDiag hNe hKern
      hSlice d (hLarge d) g hg hG).1.le) hd

include hH hDiag hNe hKern hSlice hr c hc in
/-- For a tilted B slice and at most two two-vertex components, every admitted
word is PPT once the defining terminal has a legal local realization. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_at_most_two_edge_components
    (hEdges : ∀ d e f : GraphComp H hH, (compSet H hH d).card = 2 →
      (compSet H hH e).card = 2 → (compSet H hH f).card = 2 → d = e ∨ d = f ∨ e = f)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern c hc hr
    hSlice lam hlo hhi hSliceB word hWord ρ hρ
  rintro ⟨q,hq,hQ⟩
  exact (r3_ge3_g16A_exclusion_of_tiltedB_and_at_most_two_edge_components
    ctx H hH hDiag hNe hKern hSlice hr c hc q hq hQ hEdges lam hlo hhi hSliceB
    terminal hLetters hTerminal).elim

end Terminal

/-- In the literal model, the native terminal realizes the local word used in
the G16 obstruction. The conclusion covers every tilted B phase graph with at
most one two-vertex component, including graphs that are entirely large. -/
theorem quantum_model_r3_ge3_g16A_exclusion_of_tiltedB_and_at_most_two_edge_components
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ ctx : QuantumContext (Fin rest),
        ctx.ω = m.point.matter ∧ ctx.T = reindexedCircuit m e m.core.word ∧
        ∀ (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hH : H.IsHermitian)
          (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
          (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0)
          (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
            Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0),
          2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) →
          (∃ c : GraphComp H hH, 3 ≤ (compSet H hH c).card) →
          (∀ d e f : GraphComp H hH, (compSet H hH d).card = 2 →
            (compSet H hH e).card = 2 → (compSet H hH f).card = 2 → d = e ∨ d = f ∨ e = f) →
          ∀ lam : ℝ, -1 < lam → lam < 0 →
          (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
            Y 0 0 + (lam : ℂ) * Y 1 1 = 0) →
          ¬ ∃ (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
            (hg : localLiftA g ∈ ctx.G),
            IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1 := by
  obtain ⟨rest,hrest,e,ctx,terminal,hw,hWord,hT,hCirc,_⟩ :=
    quantum_model_to_context kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  refine ⟨rest,hrest,e,ctx,hw,hCirc,?_⟩
  rintro H hH hDiag hNe hKern hSlice hr ⟨c,hc⟩ hEdges lam hlo hhi hSliceB ⟨g,hg,hG⟩
  exact r3_ge3_g16A_exclusion_of_tiltedB_and_at_most_two_edge_components
    ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG hEdges lam hlo hhi hSliceB
    terminal hWord hT

/-- Pass the tilted B return for the native terminal to the literal positive
entanglement-threshold exclusion. -/
theorem quantum_model_r3_ge3_tiltedB_not_gie_of_at_most_two_edge_components
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (hEdges : ∀ d e f : GraphComp H hH, (compSet H hH d).card = 2 →
      (compSet H hH e).card = 2 → (compSet H hH f).card = 2 → d = e ∨ d = f ∨ e = f)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T) (ρ : Density M)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hTerminal]
  exact r3_ge3_equatorialA_tiltedB_ppt_of_at_most_two_edge_components
    ctx H hH hDiag hNe hKern hSlice hr c hc hEdges lam hlo hhi hSliceB
    terminal hLetters hTerminal terminal hLetters ρ.matrix ρ.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll
