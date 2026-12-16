import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Complete3B3

/-! Equal-determinant on-site blocks give a Cayley–Hamilton visitor as soon
as they differ, provided the two words agree on the blocks of the pivot
and on the other end of the incident edge. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Final3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3Complete3B3

open private clock_block_adj clockBranch clockSplit_right_block from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
open private labelBlock_one labelBlock_mul labelDiagonal_mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Complete3B3
open private unitary_det_one_of_fixed_range from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

private theorem su2_fixed_vector_implies_one (U : QMat)
    (hU : Uᴴ * U = 1) (hDet : U.det = 1)
    (hFix : ((1 : QMat) - U).det = 0) : U = 1 := by
  obtain ⟨v, hv, hV⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hFix
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hV
  let M : QMat := Matrix.of fun a _ => v a
  refine unitary_det_one_of_fixed_range U M hU hDet (fun h => hv (funext fun a => ?_)) ?_
  · exact congrArg (fun N : QMat => N a 0) h
  · ext a b
    change (U *ᵥ v) a = v a
    exact congrFun (sub_eq_zero.mp hV).symm a

private theorem on_site_ratio_det_ne {A C : QMat}
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) (hDet : A.det = C.det) (hNe : A ≠ C) :
    ((1 : QMat) - A * Cᴴ).det ≠ 0 := by
  have hCr : C * Cᴴ = 1 := mul_eq_one_comm.mp hC
  have hU : (A * Cᴴ)ᴴ * (A * Cᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul, hCr]
  have hD : (A * Cᴴ).det = 1 := by
    rw [Matrix.det_mul, hDet, ← Matrix.det_mul, hCr, Matrix.det_one]
  intro hz
  have hEq := su2_fixed_vector_implies_one (A * Cᴴ) hU hD hz
  apply hNe
  calc
    A = (A * Cᴴ) * C := by rw [Matrix.mul_assoc, hC, Matrix.mul_one]
    _ = C := by rw [hEq, Matrix.one_mul]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- On either site, the marked blocks of two admitted label-diagonal words
agree if their determinants agree and the words coincide on a phase pivot
and the other end of the incident edge. The ratio word supplies the visitor
without any anticommutation premise. -/
theorem r3_3B3_equal_det_visitor_rigidity (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ x, H x x = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ x, X x x = 0) ∧ (H * X).trace = 0)
    (r s i j : Bus B) (hPivot : H r s ≠ 0) (hEdge : H i j ≠ 0)
    (P Q : Gate B) (hPG : P ∈ ctx.G) (hQG : Q ∈ ctx.G)
    (hP : ∀ x y, x ≠ y → columnBlock P x y = 0)
    (hQ : ∀ x y, x ≠ y → columnBlock Q x y = 0)
    (hr : columnBlock P r r = columnBlock Q r r)
    (hs : columnBlock P s s = columnBlock Q s s)
    (hi : columnBlock P i i = columnBlock Q i i)
    (bob : Bool) (A C : QMat) (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (hMarkP : columnBlock P j j = if bob then (1 : QMat) ⊗ₖ A else A ⊗ₖ (1 : QMat))
    (hMarkQ : columnBlock Q j j = if bob then (1 : QMat) ⊗ₖ C else C ⊗ₖ (1 : QMat))
    (hDet : A.det = C.det) : A = C := by
  by_contra hNe
  let L := P * Qᴴ
  have hQAdj (x y : Bus B) (hxy : x ≠ y) : columnBlock Qᴴ x y = 0 := by
    rw [clock_block_adj, hQ y x hxy.symm, Matrix.conjTranspose_zero]
  have hFixed (x : Bus B) (hx : columnBlock P x x = columnBlock Q x x) :
      columnBlock L x x = 1 := by
    have hu := congrArg (fun W => columnBlock W x x) (ctx.hG_unit _ hQG).2
    simpa only [L, labelBlock_mul P Qᴴ hP, hx, labelBlock_mul Q Qᴴ hQ,
      labelBlock_one, if_pos rfl] using hu
  have hSite := on_site_ratio_det_ne hA hC hDet hNe
  have hMark : ((1 : PMat) - columnBlock L j j).det ≠ 0 := by
    change ((1 : PMat) - columnBlock (P * Qᴴ) j j).det ≠ 0
    rw [labelBlock_mul P Qᴴ hP, clock_block_adj, hMarkP, hMarkQ]
    cases bob
    · simp only [Bool.false_eq_true, if_false, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hTensor : (1 : PMat) - (A * Cᴴ) ⊗ₖ (1 : QMat) =
          ((1 : QMat) - A * Cᴴ) ⊗ₖ (1 : QMat) := by
        rw [← Matrix.one_kronecker_one]
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul]
      rw [hTensor, Matrix.det_kronecker]
      simp [hSite]
    · simp only [if_true, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hTensor : (1 : PMat) - (1 : QMat) ⊗ₖ (A * Cᴴ) =
          (1 : QMat) ⊗ₖ ((1 : QMat) - A * Cᴴ) := by
        rw [← Matrix.one_kronecker_one]
        ext ⟨a, b⟩ ⟨c, d⟩
        simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, mul_sub]
      rw [hTensor, Matrix.det_kronecker]
      simp [hSite]
  exact r3_3B3_no_terminal_of_fixed_edge_and_moving_block ctx H hDiag hKern r s i j
    hPivot hEdge L (ctx.hG_mul _ hPG _ (ctx.hG_adj _ hQG))
    (labelDiagonal_mul P Qᴴ hP hQAdj) (hFixed r hr) (hFixed s hs) (hFixed i hi) hMark

/-- The marked block of an admitted one-site control must commute with
the corresponding clock branch when it fixes a phase pivot and the other
end of the incident edge. This applies to both sites and to singular
preparations. -/
theorem r3_3B3_marked_control_commutes_clock (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ x, H x x = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ x, X x x = 0) ∧ (H * X).trace = 0)
    (r s i j : Bus B) (hPivot : H r s ≠ 0) (hEdge : H i j ≠ 0)
    (P : Gate B) (hPG : P ∈ ctx.G)
    (hP : ∀ x y, x ≠ y → columnBlock P x y = 0)
    (hr : columnBlock P r r = 1) (hs : columnBlock P s s = 1)
    (hi : columnBlock P i i = 1)
    (bob : Bool) (A : QMat) (hA : Aᴴ * A = 1)
    (hMark : columnBlock P j j = if bob then (1 : QMat) ⊗ₖ A else A ⊗ₖ (1 : QMat)) :
    Commute (if bob then ctx.LB j.1 else ctx.LA j.1) A := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hD (x y : Bus B) : columnBlock D x y =
      if x = y then ctx.LA x.1 ⊗ₖ ctx.LB x.1 else 0 := by
    have h := clockSplit_right_block ctx (1 : Gate B) x y
    rw [Matrix.one_mul, labelBlock_one] at h
    by_cases hxy : x = y
    · subst y
      simpa [D, clockBranch] using h
    · simpa [D, hxy] using h
  have hDiagD (x y : Bus B) (hxy : x ≠ y) : columnBlock D x y = 0 := by
    rw [hD, if_neg hxy]
  have hDiagDAdj (x y : Bus B) (hxy : x ≠ y) : columnBlock Dᴴ x y = 0 := by
    rw [clock_block_adj, hDiagD y x hxy.symm, Matrix.conjTranspose_zero]
  let Q := D * P * Dᴴ
  have hDQ := labelDiagonal_mul D P hDiagD hP
  have hQG : Q ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ ctx.hD_mem _ hPG) _ (ctx.hG_adj _ ctx.hD_mem)
  have hBlock (x : Bus B) : columnBlock Q x x =
      columnBlock D x x * columnBlock P x x * (columnBlock D x x)ᴴ := by
    change columnBlock (D * P * Dᴴ) x x = _
    rw [labelBlock_mul _ _ hDQ, labelBlock_mul D P hDiagD, clock_block_adj]
  have hAgree (x : Bus B) (hx : columnBlock P x x = 1) :
      columnBlock P x x = columnBlock Q x x := by
    rw [hBlock, hx, Matrix.mul_one, hD, if_pos rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, (ctx.hLA_unit x.1).2, (ctx.hLB_unit x.1).2,
      Matrix.one_kronecker_one]
  let R := if bob then ctx.LB j.1 else ctx.LA j.1
  have hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1 := by
    cases bob
    · exact ctx.hLA_unit j.1
    · exact ctx.hLB_unit j.1
  let C := R * A * Rᴴ
  have hC : Cᴴ * C = 1 := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ R, hR.1, Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul, hR.2]
  have hDet : A.det = C.det := by
    have h := congrArg Matrix.det hR.1
    rw [Matrix.det_mul, Matrix.det_one] at h
    simp only [C, Matrix.det_mul]
    linear_combination -(A.det) * h
  have hMarkQ : columnBlock Q j j = if bob then (1 : QMat) ⊗ₖ C else C ⊗ₖ (1 : QMat) := by
    rw [hBlock, hD, if_pos rfl, hMark, Matrix.conjTranspose_kronecker]
    cases bob
    · simp only [Bool.false_eq_true, if_false, R, C, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, (ctx.hLB_unit j.1).2]
    · simp only [if_true, R, C, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, (ctx.hLA_unit j.1).2]
  have hLock := r3_3B3_equal_det_visitor_rigidity ctx H hDiag hKern r s i j
    hPivot hEdge P Q hPG hQG hP (labelDiagonal_mul (D * P) Dᴴ hDQ hDiagDAdj)
    (hAgree r hr) (hAgree s hs) (hAgree i hi) bob A C hA hC hMark hMarkQ hDet
  show R * A = A * R
  calc
    R * A = C * R := by rw [show C = R * A * Rᴴ from rfl, Matrix.mul_assoc _ Rᴴ R,
      hR.1, Matrix.mul_one]
    _ = A * R := by rw [hLock]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Final3B3
