import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3

/-! A fixed phase edge locks the native population response along powers of a
label-diagonal word. A moving block with no fixed vector contradicts this lock. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Complete3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3Finish3B3

open private clock_block_mul clock_block_adj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev PMat := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype B] in
private theorem labelBlock_one (x y : Bus B) :
    columnBlock (1 : Gate B) x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    ext p q
    simp [columnBlock, Matrix.one_apply]
  · ext p q
    simp [columnBlock, h]

omit [DecidableEq B] in
private theorem labelBlock_mul (L R : Gate B)
    (hL : ∀ x y, x ≠ y → columnBlock L x y = 0) (x y : Bus B) :
    columnBlock (L * R) x y = columnBlock L x x * columnBlock R x y := by
  rw [clock_block_mul, Finset.sum_eq_single x]
  · intro z _ hzx
    rw [hL x z hzx.symm, Matrix.zero_mul]
  · simp

omit [DecidableEq B] in
private theorem labelDiagonal_mul (L R : Gate B)
    (hL : ∀ x y, x ≠ y → columnBlock L x y = 0)
    (hR : ∀ x y, x ≠ y → columnBlock R x y = 0)
    (x y : Bus B) (hxy : x ≠ y) : columnBlock (L * R) x y = 0 := by
  rw [labelBlock_mul L R hL, hR x y hxy, Matrix.mul_zero]

private theorem labelBlock_pow (L : Gate B)
    (hL : ∀ x y, x ≠ y → columnBlock L x y = 0) (x y : Bus B) (n : ℕ) :
    columnBlock (L ^ n) x y = if x = y then columnBlock L x x ^ n else 0 := by
  induction n with
  | zero => simpa only [pow_zero] using labelBlock_one x y
  | succ n ih =>
    rw [pow_succ', labelBlock_mul L _ hL, ih]
    by_cases hxy : x = y <;> simp [hxy, pow_succ']

private theorem population_after_visitor_power (ω : PMat) (T L : Gate B)
    (hL : ∀ x y, x ≠ y → columnBlock L x y = 0)
    (k x y : Bus B) (hx : columnBlock L x x = 1) (n : ℕ) :
    compressedEffect ω (T * L ^ n) k x y =
      (ω * (columnBlock (Tᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * T) x y *
        columnBlock L y y ^ n)).trace := by
  rw [← wordObservable_population]
  unfold wordObservable compressedObservable
  rw [word_pullback_diagonal_insert T (L ^ n) _
    (fun a b hab => by simp [labelBlock_pow L hL a b n, hab])]
  simp [labelBlock_pow L hL, hx]

variable [Nonempty B]

/-- A visitor that fixes one phase edge and the left endpoint of another
must have a fixed vector on the right endpoint's block. The proof uses
all signed powers of the visitor and also applies to singular preparations. -/
theorem r3_3B3_no_terminal_of_fixed_edge_and_moving_block (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ x, H x x = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ x, X x x = 0) ∧ (H * X).trace = 0)
    (r s i j : Bus B) (hPivot : H r s ≠ 0) (hEdge : H i j ≠ 0)
    (L : Gate B) (hLG : L ∈ ctx.G)
    (hL : ∀ x y, x ≠ y → columnBlock L x y = 0)
    (hr : columnBlock L r r = 1) (hs : columnBlock L s s = 1)
    (hi : columnBlock L i i = 1)
    (hMove : ((1 : PMat) - columnBlock L j j).det ≠ 0) : False := by
  have hNe : H ≠ 0 := fun h => hPivot (by simp [h])
  have hrs : r ≠ s := fun he => hPivot (he ▸ hDiag r)
  have hij : i ≠ j := fun he => hEdge (he ▸ hDiag i)
  obtain ⟨k, u, v, huv, hTerminal⟩ :=
    r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
  let E (W : Gate B) := compressedEffect ctx.ω.matrix W k
  have hDefect (W : Gate B) (hW : W ∈ ctx.G) (a b : Bus B) (hab : a ≠ b)
      (hPhase : H a b ≠ 0) (x y : Bus B) (hxy : x ≠ y) :
      H a b * E W x y - H x y * E W a b = 0 :=
    (strict_defects_iff_ann (E W) H a b hab hPhase).mpr
      (fun X hXd hXt => (ctx.hAnn W hW X ((hKern X).mpr ⟨hXd, hXt⟩)).2 k) x y hxy
  have hBase : E ctx.T i j ≠ 0 := by
    intro hz
    have he := hDefect ctx.T ctx.hT_mem i j hij hEdge u v huv
    rw [hz, mul_zero, sub_zero] at he
    exact hTerminal ((mul_eq_zero.mp he).resolve_left hEdge)
  have hPower (n : ℕ) : L ^ n ∈ ctx.G := by
    induction n with
    | zero => simpa using ctx.hG_one
    | succ n ih =>
      rw [pow_succ]
      exact ctx.hG_mul _ ih _ hLG
  have hFixed (n : ℕ) : E (ctx.T * L ^ n) r s = E ctx.T r s := by
    have h₀ := population_after_visitor_power ctx.ω.matrix ctx.T L hL k r s hr 0
    have hn := population_after_visitor_power ctx.ω.matrix ctx.T L hL k r s hr n
    rw [hs, one_pow, Matrix.mul_one] at hn
    rw [pow_zero, Matrix.mul_one, pow_zero, Matrix.mul_one] at h₀
    exact hn.trans h₀.symm
  have hConst (n : ℕ) : E (ctx.T * L ^ n) i j = E ctx.T i j := by
    have hn := hDefect (ctx.T * L ^ n) (ctx.hG_mul _ ctx.hT_mem _ (hPower n))
      r s hrs hPivot i j hij
    have h₀ := hDefect ctx.T ctx.hT_mem r s hrs hPivot i j hij
    rw [hFixed n] at hn
    exact mul_left_cancel₀ hPivot ((sub_eq_zero.mp hn).trans (sub_eq_zero.mp h₀).symm)
  let M := columnBlock L j j
  let V := columnBlock
    (ctx.Tᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) i j
  let F : PMat →ₗ[ℂ] ℂ :=
    { toFun := fun R => (ctx.ω.matrix * (V * R)).trace
      map_add' := by intro X Y; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro c X; simp [Matrix.trace_smul] }
  have hValue (n : ℕ) : F (M ^ n) = E ctx.T i j := by
    exact (population_after_visitor_power ctx.ω.matrix ctx.T L hL k i j hi n).symm.trans
      (hConst n)
  have hCH := congrArg F (Matrix.aeval_self_charpoly M)
  rw [Polynomial.aeval_eq_sum_range, map_zero, map_sum] at hCH
  simp only [map_smul, hValue, smul_eq_mul] at hCH
  have hEval : M.charpoly.eval 1 * E ctx.T i j = 0 := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    simpa only [one_pow, mul_one] using hCH
  have hDet : M.charpoly.eval 1 ≠ 0 := by
    simpa [Matrix.eval_charpoly, M] using hMove
  exact hBase ((mul_eq_zero.mp hEval).resolve_left hDet)

/-- An admitted reflection localized to one label can be combined with a
label-preserving turn. Anticommuting axes on that label construct the moving
block, even when every individual literal step has a full population pivot. -/
theorem r3_3B3_no_terminal_of_turned_label_reflection (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ x, H x x = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ x, X x x = 0) ∧ (H * X).trace = 0)
    (r s i j : Bus B) (hPivot : H r s ≠ 0) (hEdge : H i j ≠ 0)
    (hr : r ≠ j) (hs : s ≠ j)
    (P R : Gate B) (hPG : P ∈ ctx.G) (hRG : R ∈ ctx.G)
    (hP : ∀ x y, x ≠ y → columnBlock P x y = 0)
    (hR : ∀ x y, x ≠ y → columnBlock R x y = 0)
    (hMark : ∀ x, x ≠ j → columnBlock P x x = 1)
    (hInv : columnBlock P j j * columnBlock P j j = 1)
    (hAnti : let A := columnBlock P j j
             let C := columnBlock R j j * A * (columnBlock R j j)ᴴ
             A * C = -(C * A)) : False := by
  have hij : i ≠ j := fun he => hEdge (he ▸ hDiag i)
  have hRAdj (x y : Bus B) (hxy : x ≠ y) : columnBlock Rᴴ x y = 0 := by
    rw [clock_block_adj, hR y x hxy.symm, Matrix.conjTranspose_zero]
  let Q := R * P * Rᴴ
  have hQG : Q ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hRG _ hPG) _ (ctx.hG_adj _ hRG)
  have hRP := labelDiagonal_mul R P hR hP
  have hQ := labelDiagonal_mul (R * P) Rᴴ hRP hRAdj
  have hBlock (x : Bus B) :
      columnBlock Q x x = columnBlock R x x * columnBlock P x x * (columnBlock R x x)ᴴ := by
    change columnBlock (R * P * Rᴴ) x x = _
    rw [labelBlock_mul _ _ hRP, labelBlock_mul R P hR, clock_block_adj]
  have hRight (x : Bus B) : columnBlock R x x * (columnBlock R x x)ᴴ = 1 := by
    have h := congrArg (fun W => columnBlock W x x) (ctx.hG_unit _ hRG).2
    simpa only [labelBlock_mul R Rᴴ hR, clock_block_adj, labelBlock_one, if_pos rfl] using h
  have hLeft (x : Bus B) : (columnBlock R x x)ᴴ * columnBlock R x x = 1 :=
    mul_eq_one_comm.mp (hRight x)
  let L := P * Q
  have hL := labelDiagonal_mul P Q hP hQ
  have hFixed (x : Bus B) (hx : x ≠ j) : columnBlock L x x = 1 := by
    rw [show L = P * Q from rfl, labelBlock_mul P Q hP, hBlock, hMark x hx,
      Matrix.mul_one, Matrix.one_mul, hRight]
  have hMove : ((1 : PMat) - columnBlock L j j).det ≠ 0 := by
    let A := columnBlock P j j
    let C := columnBlock R j j * A * (columnBlock R j j)ᴴ
    have hC : C * C = 1 := by
      dsimp only [C, A]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (columnBlock R j j)ᴴ (columnBlock R j j), hLeft,
        Matrix.one_mul, ← Matrix.mul_assoc (columnBlock P j j), hInv,
        Matrix.one_mul, hRight]
    change A * C = -(C * A) at hAnti
    have hAnti' : C * A = -(A * C) := by rw [hAnti, neg_neg]
    have hM : columnBlock L j j = A * C := by
      rw [show L = P * Q from rfl, labelBlock_mul P Q hP, hBlock]
    have hSq : (A * C) * (A * C) = -1 := by
      calc
        _ = A * (C * A) * C := by noncomm_ring
        _ = -(A * A * (C * C)) := by rw [hAnti']; noncomm_ring
        _ = -1 := by rw [show A * A = 1 from hInv, hC, Matrix.one_mul]
    have hProd : (1 - A * C) * ((1 / 2 : ℂ) • (1 + A * C)) = 1 := by
      rw [Matrix.mul_smul, show (1 - A * C) * (1 + A * C) = 1 - (A * C) * (A * C) by
        noncomm_ring, hSq, sub_neg_eq_add, ← two_smul ℂ (1 : PMat), smul_smul]
      norm_num
    have hd := congrArg Matrix.det hProd
    rw [Matrix.det_mul, Matrix.det_one] at hd
    rw [hM]
    intro hz
    rw [hz, zero_mul] at hd
    exact zero_ne_one hd
  exact r3_3B3_no_terminal_of_fixed_edge_and_moving_block ctx H hDiag hKern r s i j hPivot hEdge
    L (ctx.hG_mul _ hPG _ hQG) hL (hFixed r hr) (hFixed s hs) (hFixed i hij) hMove

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Complete3B3
