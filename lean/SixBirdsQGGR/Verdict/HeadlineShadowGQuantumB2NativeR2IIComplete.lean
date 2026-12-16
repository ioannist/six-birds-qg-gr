import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinish

/-! Signed population obstructions for rank-two involution-clock terminals. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIComplete

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IIFinish HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeR12SingleOrderClose HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2NativeR12ActiveClose HeadlineShadowGQuantumB2R12GraphsExt
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Full

private abbrev Label (B : Type) := Qubit × B
private abbrev Mediator (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open private orderSign_injective reachedMatterPiece_add from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinish
open private matterBlock matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_mul_input_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

omit [Nonempty B] in
private theorem single_conjugate_diag (U V : Mediator B) (a b k : Label B) :
    (U * Matrix.single a b (1 : ℂ) * V) k k = U k a * V b k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
  · simp

private theorem kernel_of_sign_ne (ctx : QuantumContext B) (H : Mediator B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    {i j : Label B} (hne : f i ≠ f j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i 1) := by
  have hij : i ≠ j := fun h => hne (congrArg f h)
  have hz : H i j = 0 := by
    by_contra hn
    exact hne (hEdge i j hn)
  apply (hKer _).2
  refine ⟨fun k => ?_, by simp [Matrix.trace_mul_single, hz]⟩
  simp [show ¬(j = k ∧ i = k) from fun h => hij (h.2.trans h.1.symm)]

omit [Nonempty B] in
private theorem diagonal_intertwiner_of_row_products
    (W : Mediator B) (hW : W * Wᴴ = 1) (f : Label B → ℂ)
    (hProd : ∀ k i j, f i ≠ f j → W k j * star (W k i) = 0) :
    ∃ g : Label B → ℂ, Matrix.diagonal g * W = W * Matrix.diagonal f := by
  have hRow (k : Label B) : ∃ j, W k j ≠ 0 := by
    by_contra! hz
    have he := congrFun (congrFun hW k) k
    simp [Matrix.mul_apply, hz] at he
  choose j hj using hRow
  refine ⟨fun k => f (j k), Matrix.ext fun k i => ?_⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : f (j k) = f i
  · rw [he, mul_comm]
  · have hz := hProd k (j k) i he
    rw [(mul_eq_zero.mp hz).resolve_right (star_ne_zero.mpr (hj k)), zero_mul, mul_zero]

omit [Nonempty B] in
private theorem orderProjector_of_intertwiner (U : Mediator B) (g : Label B → ℂ)
    (h : Matrix.diagonal g * U = U * Matrix.diagonal (fun i : Label B => orderSign i.1))
    (c : Qubit) :
    Matrix.diagonal (fun i => if g i = orderSign c then (1 : ℂ) else 0) * U =
      U * orderProj c := by
  ext k i
  rw [Matrix.diagonal_mul, orderProj, Matrix.mul_diagonal]
  by_cases hz : U k i = 0
  · simp [hz]
  · have he := congrFun (congrFun h k) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (U k i)] at he
    have he := mul_right_cancel₀ hz he
    have hSign : orderSign i.1 = orderSign c ↔ i.1 = c :=
      ⟨fun h => orderSign_injective h, congrArg orderSign⟩
    simp [he,hSign]

/-- If both the terminal and its square have scalar mediator populations,
scalar reached routing makes the defining input order projector redundant. -/
theorem strict_b2_false_of_scalar_population_transport (ctx : QuantumContext B)
    (H : Mediator B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Mediator B) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (f : Label B → ℂ) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (hRoute : Matrix.diagonal (fun i : Label B => orderSign i.1) * U =
      U * Matrix.diagonal f)
    (hPop : ∀ (X : Mediator B) k,
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace = (U * X * Uᴴ) k k)
    (hSquare : ∀ (X : Mediator B) k,
      (compressedEffect ctx.ω.matrix (ctx.T * ctx.T) k * X).trace =
        ((U * U) * X * (U * U)ᴴ) k k) :
    False := by
  have hUU : (U * U) * (U * U)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U U, ← Matrix.mul_assoc U Uᴴ Uᴴ,
      hU.2, Matrix.one_mul, hU.2]
  have hProd (k i j : Label B) (hne : f i ≠ f j) :
      (U * U) k j * star ((U * U) k i) = 0 := by
    have hr := (ctx.hAnn _ (ctx.hG_mul _ ctx.hT_mem _ ctx.hT_mem) _
      (kernel_of_sign_ne ctx H hKer f hEdge hne)).2 k
    rwa [hSquare, single_conjugate_diag, Matrix.conjTranspose_apply] at hr
  obtain ⟨g,hg⟩ := diagonal_intertwiner_of_row_products _ hUU f hProd
  have hMove : Matrix.diagonal g * U =
      U * Matrix.diagonal (fun i : Label B => orderSign i.1) := by
    have he : (Matrix.diagonal g * U) * U =
        (U * Matrix.diagonal (fun i : Label B => orderSign i.1)) * U := by
      simp only [Matrix.mul_assoc, hg, hRoute]
    have he' := congrArg (· * Uᴴ) he
    simpa only [Matrix.mul_assoc _ U Uᴴ, hU.2, Matrix.mul_one] using he'
  have hCol (k i j : Label B) (hne : i ≠ j) : U i k = 0 ∨ U j k = 0 := by
    let Y : Mediator B := Matrix.single i j 1
    let X := Uᴴ * Y * U
    have hOut : U * X * Uᴴ = Y := by
      change U * (Uᴴ * Y * U) * Uᴴ = Y
      simp only [← Matrix.mul_assoc, hU.2, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU.2, Matrix.mul_one]
    have hOrd (c : Qubit) :
        U * orderProj c * Uᴴ =
          Matrix.diagonal (fun i => if g i = orderSign c then (1 : ℂ) else 0) := by
      rw [← orderProjector_of_intertwiner U g hMove c, Matrix.mul_assoc, hU.2, Matrix.mul_one]
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      constructor
      · intro a
        rw [hPop, hOut]
        simp [Y, show ¬(i = a ∧ j = a) from fun e => hne (e.1.trans e.2.symm)]
      · intro c
        have hTrace : (orderProj c * X).trace = ((U * orderProj c * Uᴴ) * Y).trace := by
          calc
            _ = ((orderProj c * Uᴴ * Y) * U).trace := by simp only [X, Matrix.mul_assoc]
            _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        rw [hTrace, hOrd, Matrix.trace_mul_single, Matrix.diagonal_apply_ne _ hne.symm, smul_zero]
    have hD := ((hKer X).1 hX).1 k
    change (Uᴴ * Matrix.single i j (1 : ℂ) * U) k k = 0 at hD
    rw [single_conjugate_diag, Matrix.conjTranspose_apply] at hD
    simpa only [star_eq_zero] using mul_eq_zero.mp hD
  obtain ⟨k,i,j,hij,hn⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  apply hn
  have hEntry := hPop (Matrix.single j i 1) k
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, single_conjugate_diag,
    Matrix.conjTranspose_apply] at hEntry
  rw [hEntry]
  by_contra hh
  -- Column sparsity and unitarity forbid a row from meeting two columns.
  have he := congrFun (congrFun hU.1 i) j
  rw [Matrix.one_apply_ne hij, Matrix.mul_apply, Finset.sum_eq_single k] at he
  · exact hh (by simpa [mul_comm] using he)
  · intro a _ ha'
    have hz : U k i ≠ 0 := fun h => hh (by simp [h])
    rw [Matrix.conjTranspose_apply, (hCol i a k ha').resolve_right hz, star_zero, zero_mul]
  · simp

omit [Nonempty B] in
private theorem conjugate_of_support_factor
    (T : Gate B) (P V A : Matter) (hP : P.IsHermitian)
    (hLeft : P * A = A) (hRight : A * P = A) (U X : Mediator B)
    (hAct : T * (P ⊗ₖ (1 : Mediator B)) = (V * P) ⊗ₖ U) :
    T * (A ⊗ₖ X) * Tᴴ = (V * A * Vᴴ) ⊗ₖ (U * X * Uᴴ) := by
  have hCompress : (P ⊗ₖ (1 : Mediator B)) * (A ⊗ₖ X) * (P ⊗ₖ (1 : Mediator B)) =
      A ⊗ₖ X := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hLeft, hRight,
      Matrix.one_mul, Matrix.mul_one]
  calc
    _ = (T * (P ⊗ₖ (1 : Mediator B))) * (A ⊗ₖ X) *
        (T * (P ⊗ₖ (1 : Mediator B)))ᴴ := by
      conv_lhs => rw [← hCompress]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hP.eq,
        Matrix.conjTranspose_one, Matrix.mul_assoc]
    _ = _ := by
      rw [hAct, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, hP.eq,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc V P A,
        hLeft, ← Matrix.mul_assoc (V * A) P Vᴴ, Matrix.mul_assoc V A P, hRight]

omit [Nonempty B] in
private theorem population_of_tensor_conjugate (ω A : Matter) (hA : A.trace = 1)
    (W : Gate B) (X Y : Mediator B) (h : W * (ω ⊗ₖ X) * Wᴴ = A ⊗ₖ Y)
    (k : Label B) :
    (compressedEffect ω W k * X).trace = Y k k := by
  rw [compressedEffect_trace_eq_diag_sum, h]
  simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]
  change A.trace * _ = _
  rw [hA, one_mul]

/-- A single reached matter sign cannot sustain strict B2 when the terminal
uses one mediator unitary across the invariant prepared matter support. -/
theorem strict_b2_false_of_single_sign_support_factor (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hSign : K * ctx.ω.matrix = ε • ctx.ω.matrix)
    (P V : Matter) (hP : P.IsHermitian) (hPω : P * ctx.ω.matrix = ctx.ω.matrix)
    (hV : Vᴴ * V = 1) (hVP : Commute V P)
    (U : Mediator B) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hAct : ctx.T * (P ⊗ₖ (1 : Mediator B)) = (V * P) ⊗ₖ U) : False := by
  have hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix := by
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa using hSign)
    · exact Or.inr (by simpa using hSign)
  obtain ⟨_,_,hEdge,_,_⟩ := ctx_uniform_comparison_single_sign_edges ctx H hH hDiag hNe hKer
    K f hf hOpp hCompare hUniform
  let Ω := V * ctx.ω.matrix * Vᴴ
  have hωP : ctx.ω.matrix * P = ctx.ω.matrix := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, ctx.ω.positive.isHermitian.eq] using
      congrArg Matrix.conjTranspose hPω
  have hΩP : P * Ω = Ω := by
    dsimp only [Ω]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hVP.eq, Matrix.mul_assoc V, hPω]
  have hΩh : Ω.IsHermitian := by
    simp [Matrix.IsHermitian, Ω, Matrix.conjTranspose_mul, ctx.ω.positive.isHermitian.eq,
      Matrix.mul_assoc]
  have hPΩ : Ω * P = Ω := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, hΩh.eq] using
      congrArg Matrix.conjTranspose hΩP
  have hTrace (A : Matter) : (V * A * Vᴴ).trace = A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hForward (X : Mediator B) := conjugate_of_support_factor ctx.T P V ctx.ω.matrix hP
    hPω hωP U X hAct
  have hConj (X : Mediator B) :
      (ctx.T * ctx.T) * (ctx.ω.matrix ⊗ₖ X) * (ctx.T * ctx.T)ᴴ =
        (V * Ω * Vᴴ) ⊗ₖ ((U * U) * X * (U * U)ᴴ) := by
    have hIter := conjugate_of_support_factor ctx.T P V Ω hP hΩP hPΩ U
      (U * X * Uᴴ) hAct
    rw [← hForward X] at hIter
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hIter
  have hSingle : ctx.T * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (V * ctx.ω.matrix) ⊗ₖ U := by
    calc
      _ = (ctx.T * (P ⊗ₖ (1 : Mediator B))) *
          (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPω, Matrix.one_mul]
      _ = _ := by rw [hAct, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hPω, Matrix.mul_one]
  have hVω : V * ctx.ω.matrix ≠ 0 := by
    intro hz
    have he := congrArg (fun (A : Matter) => (Vᴴ * A).trace) hz
    simp [← Matrix.mul_assoc, hV, ctx.ω.trace_one] at he
  apply strict_b2_false_of_scalar_population_transport ctx H hDiag hNe hKer U hU (fun i => ε * f i)
  · intro i j he
    rw [(hEdge i j he).1, (hEdge i j he).2]
  · ext k i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : U k i = 0
    · simp [hz]
    have hBlock : matterBlock ctx.T k i * ctx.ω.matrix = U k i • (V * ctx.ω.matrix) := by
      have he := congrArg (fun W => matterBlock W k i) hSingle
      change matterBlock (ctx.T * (ctx.ω.matrix ⊗ₖ (1 : Mediator B))) k i =
        matterBlock ((V * ctx.ω.matrix) ⊗ₖ U) k i at he
      rw [← Matrix.diagonal_one, matterBlock_mul_input_diagonal, one_smul,
        matterBlock_kronecker] at he
      exact he
    have heq := ctx_reached_comparison_terminal_block ctx K f hCompare k i
    change orderSign k.1 • (matterBlock ctx.T k i * ctx.ω.matrix) = _ at heq
    rw [hSign, Matrix.mul_smul, hBlock, smul_smul, smul_smul, smul_smul] at heq
    have hZero : (orderSign k.1 * U k i - f i * (ε * U k i)) • (V * ctx.ω.matrix) = 0 := by
      rw [sub_smul, heq, mul_assoc, sub_self]
    have he := sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_right hVω)
    linear_combination he
  · intro X k
    exact population_of_tensor_conjugate _ Ω (by rw [hTrace,ctx.ω.trace_one]) _ X _
      (hForward X) k
  · intro X k
    exact population_of_tensor_conjugate _ (V * Ω * Vᴴ)
      (by rw [hTrace, hTrace, ctx.ω.trace_one]) _ X _ (hConj X) k

omit [Nonempty B] in
private theorem inverse_population_of_split_frame
    (T : Gate B) (ω V : Matter) (P : Qubit → Matter)
    (hV : V * Vᴴ = 1) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a b, P a * P b = if a = b then P a else 0)
    (hSupport : (∑ a, P a) * ω = ω) (hω : ω.IsHermitian)
    (hVP : Commute V (∑ a, P a)) (hT : Tᴴ * T = 1)
    (U : Qubit → Mediator B) (hU : ∀ a, U a * (U a)ᴴ = 1)
    (hAct : ∀ a, T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a)
    (k i j : Label B) :
    compressedEffect ω Tᴴ k i j =
      ∑ a, (P a * (Vᴴ * ω * V)).trace * (star (U a j k) * U a i k) := by
  let S := ∑ a, P a
  let A := Vᴴ * ω * V
  let X : Mediator B := Matrix.single j i 1
  have hSh : S.IsHermitian := by
    simp only [S, Matrix.IsHermitian, Matrix.conjTranspose_sum, (hP _).eq]
  have hVA : V * A * Vᴴ = ω := by
    dsimp only [A]
    simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hSA : S * A = A := by
    have hComm : S * Vᴴ = Vᴴ * S := by
      have he := congrArg Matrix.conjTranspose hVP.eq
      change (V * S)ᴴ = (S * V)ᴴ at he
      simpa only [Matrix.conjTranspose_mul,hSh.eq] using he
    dsimp only [A]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hComm, Matrix.mul_assoc Vᴴ S ω, hSupport]
  have hAS : A * S = A := by
    have hA : A.IsHermitian := by
      simp [A, Matrix.IsHermitian, Matrix.conjTranspose_mul,hω.eq,Matrix.mul_assoc]
    simpa only [Matrix.conjTranspose_mul,hA.eq,hSh.eq] using congrArg Matrix.conjTranspose hSA
  have hRev (a : Qubit) : Tᴴ * ((V * P a) ⊗ₖ (1 : Mediator B)) =
      P a ⊗ₖ (U a)ᴴ := by
    calc
      _ = Tᴴ * (((V * P a) ⊗ₖ U a) * ((1 : Matter) ⊗ₖ (U a)ᴴ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hU]
      _ = _ := by
        rw [← hAct, ← Matrix.mul_assoc Tᴴ, ← Matrix.mul_assoc Tᴴ, hT,
          Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hRevSum : Tᴴ * ((V * S) ⊗ₖ (1 : Mediator B)) = ∑ a, P a ⊗ₖ (U a)ᴴ := by
    simp only [S, Fin.sum_univ_two, Matrix.mul_add, Matrix.add_kronecker, hRev]
  have hCompress :
      ((V * S) ⊗ₖ (1 : Mediator B)) * (A ⊗ₖ X) * ((V * S) ⊗ₖ (1 : Mediator B))ᴴ =
        ω ⊗ₖ X := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      hSh.eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc V S A, hSA,
      ← Matrix.mul_assoc (V * A) S Vᴴ, Matrix.mul_assoc V A S, hAS, hVA]
  have hConj :
      Tᴴ * (ω ⊗ₖ X) * Tᴴᴴ =
        ∑ a, ∑ b, (P a * A * P b) ⊗ₖ ((U a)ᴴ * X * U b) := by
    calc
      _ = (Tᴴ * ((V * S) ⊗ₖ (1 : Mediator B))) * (A ⊗ₖ X) *
          (Tᴴ * ((V * S) ⊗ₖ (1 : Mediator B)))ᴴ := by
        conv_lhs => rw [← hCompress]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hRevSum]
        simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, (hP _).eq,
          Matrix.conjTranspose_conjTranspose, Matrix.sum_mul, Matrix.mul_sum,
          ← Matrix.mul_kronecker_mul]
        exact Finset.sum_comm
  have hr := compressedEffect_trace_eq_diag_sum ω Tᴴ k X
  rw [hConj] at hr
  simp only [X, Matrix.trace_mul_single, MulOpposite.op_one, one_smul, Matrix.sum_apply,
    Matrix.kroneckerMap_apply] at hr
  rw [hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    intro b
    rw [← Finset.sum_mul]
  change (∑ b, (P a * A * P b).trace * ((U a)ᴴ * X * U b) k k) = _
  have hTrace (b : Qubit) : (P a * A * P b).trace =
      if a = b then (P a * A).trace else 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
    by_cases he : a = b
    · simp [he]
    · simp [he,Ne.symm he]
  simp_rw [hTrace]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, show X = Matrix.single j i 1 from rfl, single_conjugate_diag,
      Matrix.conjTranspose_apply]
  · intro b _ hb
    rw [if_neg hb.symm, zero_mul]
  · simp

omit [Nonempty B] in
private theorem conjugate_of_split_frame
    (T : Gate B) (ω V : Matter) (P : Qubit → Matter)
    (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (w : Qubit → ℂ) (hω : ω = ∑ a, w a • P a)
    (U : Qubit → Mediator B)
    (hAct : ∀ a, T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a)
    (X : Mediator B) :
    T * (ω ⊗ₖ X) * Tᴴ = ∑ a, w a • ((V * P a * Vᴴ) ⊗ₖ (U a * X * (U a)ᴴ)) := by
  have hConj := fun a =>
    conjugate_of_support_factor T (P a) V (P a) (hP a) (hPP a) (hPP a) (U a) X (hAct a)
  rw [hω, Fin.sum_univ_two, Matrix.add_kronecker, Fin.sum_univ_two]
  simp only [Matrix.smul_kronecker, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hConj]

omit [Nonempty B] in
private theorem forward_population_of_split_frame
    (T : Gate B) (ω V : Matter) (P : Qubit → Matter)
    (hV : Vᴴ * V = 1) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a, P a * P a = P a) (hTr : ∀ a, (P a).trace = 1)
    (w : Qubit → ℂ) (hω : ω = ∑ a, w a • P a)
    (U : Qubit → Mediator B)
    (hAct : ∀ a, T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a)
    (k i j : Label B) :
    compressedEffect ω T k i j = ∑ a, w a * (U a k j * star (U a k i)) := by
  have hTrace (a : Qubit) : (V * P a * Vᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, hTr]
  have he := compressedEffect_trace_eq_diag_sum ω T k (Matrix.single j i 1)
  rw [conjugate_of_split_frame T ω V P hP hPP w hω U hAct,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at he
  rw [he]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [single_conjugate_diag, Matrix.conjTranspose_apply, ← mul_assoc,
    ← Finset.sum_mul, ← Finset.mul_sum]
  change (w a * (V * P a * Vᴴ).trace) * U a k j * star (U a k i) = _
  rw [hTrace, mul_one, mul_assoc]

private theorem split_frame_weights_ne_zero
    (ω K V : Matter) (hω : ω.PosSemidef) (hK : K.IsHermitian)
    (hComm : Commute K ω) (hSq : K * K * ω = ω) (hV : Vᴴ * V = 1)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a b, P a * P b = if a = b then P a else 0)
    (hTr : ∀ a, (P a).trace = 1) (w : Qubit → ℂ) (hw : ∀ a, w a ≠ 0)
    (hPiece : ∀ a, reachedMatterPiece ω K (orderSign a) = w a • P a)
    (hPrep : ω = ∑ a, w a • P a) (hVP : Commute V (∑ a, P a)) (a : Qubit) :
    (P a * (Vᴴ * ω * V)).trace ≠ 0 := by
  have hwPos (b : Qubit) : 0 < w b := by
    have hp := reachedMatterPiece_posSemidef ω K hω hK hComm hSq (orderSign b) (by
      by_cases he : b = 0 <;> simp [orderSign,he])
    have hz := hp.trace_nonneg
    rw [hPiece, Matrix.trace_smul, hTr, smul_eq_mul, mul_one] at hz
    exact lt_of_le_of_ne hz (hw b).symm
  let d (b : Qubit) := (P a * (Vᴴ * P b * V)).trace
  have hd (b : Qubit) : 0 ≤ d b := by
    have hp : (P b).PosSemidef := by
      simpa only [(hP b).eq,hPP b b,if_pos rfl] using Matrix.posSemidef_conjTranspose_mul_self (P b)
    have hn := ((hp.conjTranspose_mul_mul_same V).conjTranspose_mul_mul_same (P a)).trace_nonneg
    rw [(hP a).eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP a a, if_pos rfl] at hn
    exact hn
  have hTotal : d 0 + d 1 = 1 := by
    let S := ∑ b, P b
    have hPS : P a * S = P a := by
      fin_cases a <;> simp [S, Fin.sum_univ_two, Matrix.mul_add, hPP]
    have he : P a * (Vᴴ * S * V) = P a := by
      have hs : S * V = V * S := hVP.eq.symm
      rw [Matrix.mul_assoc Vᴴ, hs, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hPS]
    have h := congrArg Matrix.trace he
    simpa only [S, Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hTr, d]
      using h
  have hWeighted : (P a * (Vᴴ * ω * V)).trace = w 0 * d 0 + w 1 * d 1 := by
    conv_lhs => rw [hPrep, Fin.sum_univ_two]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, d]
  have hp0 := Complex.pos_iff.mp (hwPos 0)
  have hp1 := Complex.pos_iff.mp (hwPos 1)
  have hd0 := Complex.nonneg_iff.mp (hd 0)
  have hd1 := Complex.nonneg_iff.mp (hd 1)
  have hTot := congrArg Complex.re hTotal
  intro hz
  have hZ := congrArg Complex.re (hz.symm.trans hWeighted)
  simp only [Complex.add_re, Complex.mul_re, Complex.zero_re, Complex.one_re,
    ← hd0.2, ← hd1.2, mul_zero, sub_zero] at hTot hZ
  have hc0 := mul_nonneg hp0.1.le hd0.1
  have hc1 := mul_nonneg hp1.1.le hd1.1
  have hdZ₀ : (d 0).re = 0 :=
    (mul_eq_zero.mp (show (w 0).re * (d 0).re = 0 by linarith)).resolve_left hp0.1.ne'
  have hdZ₁ : (d 1).re = 0 :=
    (mul_eq_zero.mp (show (w 1).re * (d 1).re = 0 by linarith)).resolve_left hp1.1.ne'
  linarith

/-- Mixing the occupied eigenrays by a common matter frame does not evade
the split-sign inverse obstruction when reached signs separate each order. -/
theorem strict_b2_false_of_split_support_frame
    (ctx : QuantumContext B)
    (H : Mediator B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCard : Fintype.card B = 2)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a b, P a * P b = if a = b then P a else 0)
    (hTr : ∀ a, (P a).trace = 1) (w : Qubit → ℂ) (hw : ∀ a, w a ≠ 0)
    (hPiece : ∀ a, reachedMatterPiece ctx.ω.matrix K (orderSign a) = w a • P a)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hVP : Commute V (∑ a, P a))
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a) :
    False := by
  have hω : ctx.ω.matrix = ∑ a, w a • P a := by
    rw [Fin.sum_univ_two, ← hPiece, ← hPiece]
    simpa [orderSign] using (reachedMatterPiece_add ctx.ω.matrix K).symm
  have hWeights := split_frame_weights_ne_zero ctx.ω.matrix K V ctx.ω.positive hK hComm hSq
    hV.1 P hP hPP hTr w hw hPiece hω hVP
  have hStrict : ¬ IsDiagonalB1 ctx := by
    intro ht
    obtain ⟨k,i,j,hij,he⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
    exact he ((isDiagonalB1_iff_effects_diag ctx).mp ht k i j hij)
  have hHerm : (K * ctx.ω.matrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq,
      hComm.eq]
  have hInj (c : Qubit) : Function.Injective (fun b : B => f (c,b)) := by
    intro b₀ b₁ he
    by_contra hn
    have hAll : ({b₀,b₁} : Finset B) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_pair hn, Finset.card_univ, hCard]
    have hConst (b : B) : f (c,b) = f (c,b₀) := by
      have hm : b ∈ ({b₀,b₁} : Finset B) := hAll ▸ Finset.mem_univ _
      rcases Finset.mem_insert.mp hm with h | h
      · rw [h]
      · rw [Finset.mem_singleton.mp h]
        exact he.symm
    obtain ⟨u,v,huv⟩ := ctx_strict_terminal_comparison_sign_nonconstant ctx hStrict
      (K * ctx.ω.matrix) hHerm f hf hOpp hCompare c
    exact huv ((hConst u).trans (hConst v).symm)
  have hSupport : (∑ a, P a) * ctx.ω.matrix = ctx.ω.matrix := by
    rw [hω, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp [hPP]
  have hEdge := strict_phase_reached_sign_constant_on_edges ctx H hKer f hf
    (reachedOrderReflection_conjugates_preparation ctx K f hf hK hComm hSq hCompare)
  have hRoute (a : Qubit) (k i : Label B) (hne : U a k i ≠ 0) :
      orderSign k.1 = orderSign a * f i := by
    by_contra hh
    have he := reached_comparison_split_blocks ctx K f hComm hSq hCompare (orderSign a)
      (by by_cases h : a = 0 <;> simp [orderSign, h]) k i hh
    have hEntry := congrArg (fun W => matterBlock W k i) (hAct a)
    change matterBlock (ctx.T * (P a ⊗ₖ (1 : Mediator B))) k i =
      matterBlock ((V * P a) ⊗ₖ U a) k i at hEntry
    conv at hEntry => lhs; rw [← Matrix.diagonal_one, matterBlock_mul_input_diagonal, one_smul]
    rw [matterBlock_kronecker] at hEntry
    rw [hPiece, Matrix.mul_smul, hEntry, smul_smul] at he
    have hP0 : V * P a ≠ 0 := by
      intro hz
      have hh := congrArg (fun A : Matter => Vᴴ * A) hz
      have hz' : P a = 0 := by simpa [← Matrix.mul_assoc, hV.1] using hh
      simpa [hz'] using hTr a
    exact (mul_ne_zero (hw a) hne) ((smul_eq_zero.mp he).resolve_right hP0)
  have hUnique (k i : Label B) : U 0 k i = 0 ∨ U 1 k i = 0 := by
    by_contra! h
    have h0 := hRoute 0 k i h.1
    have h1 := hRoute 1 k i h.2
    have hf0 : f i = -(f i) := by simpa [orderSign] using h0.symm.trans h1
    rcases hf i with hf | hf <;> norm_num [hf] at hf0
  have hCross (i j : Label B) (hne : f i ≠ f j) (k : Label B) :
      compressedEffect ctx.ω.matrix ctx.Tᴴ k i j = 0 := by
    have he := (ctx.hAnn _ (ctx.hG_adj _ ctx.hT_mem) _
      (kernel_of_sign_ne ctx H hKer f hEdge hne)).2 k
    simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using he
  have hCol (a : Qubit) (k i j : Label B) (hne : i ≠ j) :
      U a i k = 0 ∨ U a j k = 0 := by
    by_contra! h
    have ho : i.1 = j.1 :=
      orderSign_injective ((hRoute a i k h.1).trans (hRoute a j k h.2).symm)
    have hne' : f i ≠ f j := by
      rintro he
      rcases i with ⟨c,i⟩
      rcases j with ⟨d,j⟩
      change c = d at ho
      subst d
      exact hne (congrArg (fun b => (c,b)) (hInj c he))
    have hInv := hCross i j hne' k
    rw [inverse_population_of_split_frame _ _ V P hV.2 hP hPP hSupport
      ctx.ω.positive.isHermitian hVP (ctx.hG_unit _ ctx.hT_mem).1 U (fun a => (hU a).2)
      hAct, Fin.sum_univ_two] at hInv
    fin_cases a
    · have hz := (hUnique i k).resolve_left h.1
      have hp : (P 0 * (Vᴴ * ctx.ω.matrix * V)).trace *
          (star (U 0 j k) * U 0 i k) = 0 := by simpa [hz] using hInv
      exact (mul_ne_zero (hWeights 0) (mul_ne_zero (star_ne_zero.mpr h.2) h.1)) hp
    · have hz := (hUnique i k).resolve_right h.1
      have hp : (P 1 * (Vᴴ * ctx.ω.matrix * V)).trace *
          (star (U 1 j k) * U 1 i k) = 0 := by simpa [hz] using hInv
      exact (mul_ne_zero (hWeights 1) (mul_ne_zero (star_ne_zero.mpr h.2) h.1)) hp
  have hRow (a : Qubit) (k i j : Label B) (hne : i ≠ j) :
      U a k i = 0 ∨ U a k j = 0 := by
    by_contra! h
    have hEntry := congrFun (congrFun (hU a).1 i) j
    rw [Matrix.one_apply_ne hne, Matrix.mul_apply, Finset.sum_eq_single k] at hEntry
    · exact (mul_ne_zero (star_ne_zero.mpr h.1) h.2) hEntry
    · intro b _ hb
      rw [Matrix.conjTranspose_apply, (hCol a i b k hb).resolve_right h.1, star_zero, zero_mul]
    · simp
  obtain ⟨k,i,j,hij,hRead⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
  apply hRead
  rw [forward_population_of_split_frame _ _ _ P hV.1 hP
    (fun a => by simpa only [if_pos rfl] using hPP a a) hTr w hω U hAct]
  apply Finset.sum_eq_zero
  intro a _
  rcases hRow a k i j hij with hz | hz <;> simp [hz]

/-- With a common output frame, the terminal matter is the rotated
preparation for every mediator density. The frame may mix the two rays. -/
theorem terminalMatter_eq_of_split_output_frame (ctx : QuantumContext B)
    (V : Matter) (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a, P a * P a = P a) (w : Qubit → ℂ) (hω : ctx.ω.matrix = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a)
    (ρ : Density (Label B)) :
    terminalMatter ctx ρ.matrix = V * ctx.ω.matrix * Vᴴ := by
  have hTrace (a : Qubit) : (U a * ρ.matrix * (U a)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, ρ.trace_one]
  unfold terminalMatter
  rw [conjugate_of_split_frame ctx.T ctx.ω.matrix V P hP hPP w hω U hAct, hω]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← mul_assoc, ← Finset.mul_sum]
  change w a * (V * P a * Vᴴ) i j * (U a * ρ.matrix * (U a)ᴴ).trace = _
  rw [hTrace, mul_one]

/-- A product output frame preserves PPT, on every finite bus. -/
theorem terminal_ppt_of_split_local_output_frame (ctx : QuantumContext B)
    (UA UB : CMatrix Qubit Qubit)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a, P a * P a = P a) (w : Qubit → ℂ) (hω : ctx.ω.matrix = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = ((UA ⊗ₖ UB) * P a) ⊗ₖ U a)
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rw [terminalMatter_eq_of_split_output_frame ctx (UA ⊗ₖ UB) P hP hPP w hω U hU hAct ρ]
  exact ppt_of_local_unitary UA UB _ (separableMatrix_partialTranspose_posSemidef _ ctx.hSep)

/-- The common local output-frame PPT statement on the literal model. -/
theorem quantum_strict_b2_r2_ii_not_gie_of_split_local_output_frame
    (m : Model) (ctx : QuantumContext B) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (UA UB : CMatrix Qubit Qubit)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a, P a * P a = P a) (w : Qubit → ℂ) (hω : ctx.ω.matrix = ∑ a, w a • P a)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = ((UA ⊗ₖ UB) * P a) ⊗ₖ U a) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact terminal_ppt_of_split_local_output_frame ctx UA UB P hP hPP w hω U hU hAct ρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIComplete
