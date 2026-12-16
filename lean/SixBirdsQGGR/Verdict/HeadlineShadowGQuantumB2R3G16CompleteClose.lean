import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose

/-! Native population cancellation for the mixed-size strict G16 branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CompleteClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R12ClockedGraphs
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16AllLargeClose

open private compressedEffect_zero_of_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private offdiag_of_phase_line from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete
open private component_projection_eq restricted_graph_weight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private g16_forward_sign exists_two_neighbors_in_large_component from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "PMat" => CMatrix Path Path
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)

omit [Nonempty B] in
private theorem native_population_trace_half
    (ω : PMat) (hω : matterMarginalA ω = (1 / 2 : ℂ) • (1 : QMat))
    (a : Gate) (X : CMatrix M M) (k : M) :
    (compressedEffect ω (localLiftA a) k * X).trace =
      (1 / 2 : ℂ) * ∑ r : Qubit,
        (a * ((1 : QMat) ⊗ₖ X) * aᴴ) (r,k) (r,k) := by
  have hE (i j : M) : compressedEffect ω (localLiftA a) k i j =
      (1 / 2 : ℂ) * ∑ u : Qubit, ∑ r : Qubit,
        star (a (r,k) (u,i)) * a (r,k) (u,j) := by
    rw [compressedEffect_localLiftA_eq, hω]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, star_star, gBlk, mul_assoc, ← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      simp [Matrix.one_apply_ne hv.symm]
    · simp
  have hAt (r : Qubit) :
      (a * ((1 : QMat) ⊗ₖ X) * aᴴ) (r,k) (r,k) =
        ∑ u : Qubit, ∑ i : M, ∑ j : M,
          star (a (r,k) (u,i)) * a (r,k) (u,j) * X j i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
        Matrix.conjTranspose_apply]
      ring
    · intro v _ hv
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hv]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    hE, hAt, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ i : M, ∑ j : M, ∑ r : Qubit, ∑ u : Qubit,
        star (a (r,k) (u,i)) * a (r,k) (u,j) * X j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : M, ∑ r : Qubit, ∑ j : M, ∑ u : Qubit,
        star (a (r,k) (u,i)) * a (r,k) (u,j) * X j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Qubit, ∑ i : M, ∑ j : M, ∑ u : Qubit,
        star (a (r,k) (u,i)) * a (r,k) (u,j) * X j i := Finset.sum_comm
    _ = ∑ r : Qubit, ∑ i : M, ∑ u : Qubit, ∑ j : M,
        star (a (r,k) (u,i)) * a (r,k) (u,j) * X j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Qubit, ∑ u : Qubit, ∑ i : M, ∑ j : M,
        star (a (r,k) (u,i)) * a (r,k) (u,j) * X j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

section Population

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate
  (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

include hDiag hNe hKern hSlice hr hc hg hG in
/-- On a large component a G16 gate exchanges the normalized phase with
the Alice sign. The two Alice output bits have canceling phase traces at
each native label, including when there are only singleton spectators. -/
theorem r3_g16_native_A_population_diagonal_of_g16
    (k i j : M) (hij : i ≠ j) :
    compressedEffect ctx.ω.matrix (localLiftA g) k i j = 0 := by
  let C := compSet H hH c
  let P := mediatorSupportProj C
  let R := P * H * P
  let E := compressedEffect ctx.ω.matrix (localLiftA g) k
  obtain ⟨_, hMarg, t, _, _, _, S, _, ht, _, _, _, _, _, _, _, hSq, _, hMove, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  change matterMarginalA ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat) at hMarg
  rw [component_projection_eq H hH c] at hMove hSq
  change g * (Qproj C) * gᴴ = Qproj S at hMove
  have hSq' : (((t / 2 : ℝ) : ℂ) • R) * (((t / 2 : ℝ) : ℂ) • R) = P := by
    rw [← restricted_graph_weight H C]
    simpa only [C, compSet, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.of_apply]
      using hSq
  obtain ⟨κ, hκ, hSign⟩ := g16_forward_sign ctx H hH hDiag hNe hKern hSlice
    hr c hc g hg hG
  change (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * (Qproj C) =
    κ • (g * ((1 : QMat) ⊗ₖ R)) at hSign
  have hPush : κ • (g * ((1 : QMat) ⊗ₖ R) * gᴴ) =
      pauliZ ⊗ₖ mediatorSupportProj S := by
    rw [← Matrix.smul_mul, ← hSign, Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)),
      Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), hMove,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hDiagSum : ∑ r : Qubit, (g * ((1 : QMat) ⊗ₖ R) * gᴴ) (r,k) (r,k) = 0 := by
    have hh := congrArg (fun A : Gate => ∑ r : Qubit, A (r,k) (r,k)) hPush
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Matrix.kroneckerMap_apply] at hh
    exact (mul_eq_zero.mp (hh.trans (by simp [Fin.sum_univ_two, pauliZ]))).resolve_left hκ
  have hTr : (E * R).trace = 0 := by
    rw [native_population_trace_half ctx.ω.matrix hMarg, hDiagSum, mul_zero]
  have hR (x y : M) : R x y = if x ∈ C ∧ y ∈ C then H x y else 0 := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;>
      simp [R, P, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hx, hy]
  have hHR : (H * R).trace = (R * R).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x ∈ C ∧ y ∈ C <;> simp [hR, h, and_comm]
  have hNot : (H * R).trace ≠ 0 := by
    intro hZ
    rw [hHR] at hZ
    have hh := congrArg Matrix.trace hSq'
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hZ, smul_zero] at hh
    have hP : P.trace = (C.card : ℂ) := by
      simp [P, mediatorSupportProj, Matrix.trace_diagonal]
    rw [hP] at hh
    have hC : 3 ≤ C.card := hc
    exact (by omega : C.card ≠ 0) (by exact_mod_cast hh.symm)
  obtain ⟨d, z, hE⟩ := mem_L_complex_of_ann_kern H hDiag hNe E
    (fun X hXd hTrH => (ctx.hAnn _ hg X ((hKern X).mpr ⟨hXd,hTrH⟩)).2 k)
  change E = Matrix.diagonal d + z • H at hE
  have hDiagTr : (Matrix.diagonal d * R).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hR, hDiag]
  rw [hE, Matrix.add_mul, Matrix.trace_add, hDiagTr, zero_add, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul] at hTr
  have hz : z = 0 := (mul_eq_zero.mp hTr).resolve_right hNot
  change E i j = 0
  rw [hE, hz, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij]


include hDiag hNe hKern hSlice hr hc hg hG in
/-- Every admitted Alice letter has diagonal native population effects in
the presence of a large G16 component, with no hypothesis on other components. -/
theorem r3_g16_native_A_population_diagonal
    (a : Gate) (ha : localLiftA a ∈ ctx.G) (k i j : M) (hij : i ≠ j) :
    compressedEffect ctx.ω.matrix (localLiftA a) k i j = 0 := by
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc a ha with hD | hGA
  · have hS := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice
      c hc a ha (fun v => (hD v).1) (fun v => (hD v).2)).1
    obtain ⟨x, hx, y, _, hxy, _, _, hEdge, _⟩ :=
      exists_two_neighbors_in_large_component H hH c hc
    have hxS := r3_ge3_g16A_classD_local_on_large_input ctx H hH hDiag hNe hKern hSlice
      hr c hc g a hg ha hG _ hS x hx
    obtain ⟨r, U, _, hU, hCols⟩ := hS.1 x hxS
    let W := localLiftA a
    have hL := mem_L_complex_of_ann_kern H hDiag hNe (compressedEffect ctx.ω.matrix W k)
      (fun X hXd hTrH => (ctx.hAnn W ha X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 k)
    apply offdiag_of_phase_line H _ hL x y hxy hEdge _ i j hij
    by_cases hkr : k = r
    · have hZero (p q : Path) : W (p,k) (q,y) = 0 := by
        have h := (r3_3B2_g_row_sat a
          (localLiftA_unitary_right a (ctx.hG_unit _ ha).2) _ hS).1
          x hxS r U hU hCols p.1 q.1 y hxy.symm
        rcases p with ⟨pA,pB⟩
        rcases q with ⟨qA,qB⟩
        simp [W, hkr, HeadlineShadowGQFTExclusion.localLiftA_apply, h]
      have hForward := compressedEffect_zero_of_column ctx.ω.matrix W k y x hZero
      have hh := compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian W k
      have hz := congrFun (congrFun hh.eq x) y
      simpa only [Matrix.conjTranspose_apply, hForward, star_zero] using hz.symm
    · apply compressedEffect_zero_of_column _ W k x y
      rintro ⟨pA,pB⟩ ⟨qA,qB⟩
      simp [W, HeadlineShadowGQFTExclusion.localLiftA_apply, hCols, hkr]
  · exact r3_g16_native_A_population_diagonal_of_g16 ctx H hH hDiag hNe hKern hSlice
      hr c hc a ha hGA k i j hij

end Population

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CompleteClose
