import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1R12

/-!
# Diagonal B1 Type-I circuit cases and rank-one component returns

The basis-input lift uses annihilation of physical off-diagonal mediator units.
The mixed Type-(II, I) circuit cases use the Type-II orbit invariant and the
site-B reduced density. Equal site-B populations give equal diagonal blocks in
the output Y basis whenever the two output qubit labels are distinct.
On components where the sites can be regrouped, the final site's B1 channel
gives a sum of positive product matrices.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1R12TypeIAndR1

open SixBirdsQGGR.Verdict.FrozenCarrier
open SixBirdsQGGR.Verdict.Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1R12
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem inWordGroup_localCircuit_of_mem (word w : List (LocalLetter B))
    (hw : ∀ l ∈ w, l ∈ word) : InWordGroup word (localCircuit w) := by
  induction w with
  | nil => exact InWordGroup.one
  | cons l rest ih =>
    have hl := hw l List.mem_cons_self
    have hRest := ih (fun x hx => hw x (List.mem_cons_of_mem l hx))
    cases l with
    | siteA g => exact InWordGroup.mul hRest (InWordGroup.letterA hl)
    | siteB h => exact InWordGroup.mul hRest (InWordGroup.letterB hl)

omit [Nonempty B] in
private theorem inWordGroup_localCircuit (word : List (LocalLetter B)) :
    InWordGroup word (localCircuit word) :=
  inWordGroup_localCircuit_of_mem word word (fun _ h => h)

private theorem ppt_of_basis_inputs (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hBasis : ∀ m : Qubit × B, (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
        (localCircuit word)ᴴ))).PosSemidef)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  rw [b1_output_eq_diag_sum ctx hB1 _ (inWordGroup_mem_G ctx hWord (inWordGroup_localCircuit word)) ρM hρM]
  have hPT : Classification.partialTranspose (∑ m : Qubit × B, (ρM m m).re •
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
        (localCircuit word)ᴴ)) =
      ∑ m : Qubit × B, ((ρM m m).re : ℂ) • Classification.partialTranspose
        (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
          (localCircuit word)ᴴ)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Classification.partialTranspose, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  rw [hPT]
  apply Matrix.posSemidef_sum
  intro m _
  refine (hBasis m).smul ?_
  rw [Complex.nonneg_iff]
  exact ⟨(Complex.nonneg_iff.mp (hρM.diag_nonneg (i := m))).1, by simp⟩

private theorem matUnit_posSemidef {M : Type*} [Fintype M] [DecidableEq M] (m : M) :
    (matUnit m m : CMatrix M M).PosSemidef := by
  have hUnit : matUnit m m = Matrix.vecMulVec (Pi.single m (1 : ℂ)) (star (Pi.single m 1)) := by
    ext i j
    by_cases hi : i = m <;> by_cases hj : j = m <;>
      simp_all [matUnit, Matrix.vecMulVec_apply]
  rw [hUnit]
  exact Matrix.posSemidef_vecMulVec_self_star _

omit [Nonempty B] in
private theorem basis_density_exists (m : Qubit × B) :
    ∃ ρ : Density (Qubit × B), ρ.matrix = matUnit m m := by
  refine ⟨⟨matUnit m m, matUnit_posSemidef m, ?_⟩, rfl⟩
  simp [Matrix.trace, matUnit]

/-- The pure product branch of rank one, with an arbitrary PSD mediator input. -/
private theorem r1_pure_diagonal_b1_ppt_psd (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (ψA ψB : Qubit → ℂ) (hψA : ψA ≠ 0) (hψB : ψB ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψA (star ψA) ⊗ₖ Matrix.vecMulVec ψB (star ψB))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  refine ppt_of_basis_inputs ctx hB1 word hWord (fun m => ?_) ρM hρM
  obtain ⟨ρ, hρ⟩ := basis_density_exists m
  simpa only [hρ] using r1_pure_diagonal_b1_ppt ctx hB1 ψA ψB hψA hψB hω word hWord ρ

/-- The canonical Type-I slice, in the local basis supplied by the normal form. -/
abbrev TypeISlice (ω : CMatrix Path Path) : Prop :=
  sliceSubspaceA ω =
    Submodule.span ℂ ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} :
      Set (CMatrix Qubit Qubit))

/-- The canonical Type-II slice, with the overlap parameter of the normal form. -/
abbrev TypeIISlice (ω : CMatrix Path Path) (α : ℝ) : Prop :=
  let c : ℂ := (Real.sqrt ((1 + α) / 2) : ℝ)
  let s : ℂ := (Real.sqrt ((1 - α) / 2) : ℝ)
  let ψ₀ : Qubit → ℂ := ![c, s]
  let ψ₁ : Qubit → ℂ := ![c, -s]
  sliceSubspaceA ω =
    Submodule.span ℂ {Matrix.vecMulVec ψ₀ (star ψ₀), Matrix.vecMulVec ψ₁ (star ψ₁)}

private theorem typeI_diagonalA (ω : CMatrix Path Path) (hSlice : TypeISlice ω) :
    ∀ a c b d : Qubit, a ≠ c → ω (a, b) (c, d) = 0 := by
  apply omega_zA_diag_of_sliceSubspaceA_diag
  intro Y hY
  change sliceSubspaceA ω = _ at hSlice
  rw [hSlice] at hY
  refine Submodule.span_induction (p := fun X _ => X 0 1 = 0 ∧ X 1 0 = 0)
    ?_ (by simp) ?_ ?_ hY
  · intro X hX
    rcases hX with rfl | rfl <;> simp [matUnit]
  · intro X Z _ _ hX hZ
    simp [Matrix.add_apply, hX.1, hX.2, hZ.1, hZ.2]
  · intro c X _ hX
    simp [Matrix.smul_apply, hX.1, hX.2]

private theorem typeI_diagonalB (ω : CMatrix Path Path) (hSlice : TypeISlice (swapPathMatrix ω)) :
    ∀ a c b d : Qubit, b ≠ d → ω (a, b) (c, d) = 0 :=
  fun a c b d h => typeI_diagonalA (swapPathMatrix ω) hSlice b d a c h

private theorem partialTranspose_eq_of_diagonalB (ω : CMatrix Path Path)
    (hDiag : ∀ a c b d : Qubit, b ≠ d → ω (a, b) (c, d) = 0) :
    Classification.partialTranspose ω = ω := by
  ext ⟨a, b⟩ ⟨c, d⟩
  change ω (a, d) (c, b) = ω (a, b) (c, d)
  by_cases h : b = d
  · subst d
    rfl
  · rw [hDiag a c d b (Ne.symm h), hDiag a c b d h]

private theorem swap_word_mem (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∀ l ∈ word.map swapLocalLetter, l.toMatrix ∈ ctx.swap.G := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  change swapWholeMatrix (swapLocalLetter l').toMatrix ∈ ctx.G
  cases l' with
  | siteA g =>
    rw [show (swapLocalLetter (.siteA g : LocalLetter B)).toMatrix = localLiftB g from rfl,
      swapWholeMatrix_localLiftB]
    exact hWord _ hl'
  | siteB h =>
    rw [show (swapLocalLetter (.siteB h : LocalLetter B)).toMatrix = localLiftA h from rfl,
      swapWholeMatrix_localLiftA]
    exact hWord _ hl'

private theorem ppt_of_swap_ppt (ctx : QuantumContext B) (word : List (LocalLetter B))
    (ρM : CMatrix (Qubit × B) (Qubit × B))
    (hSwap : (Classification.partialTranspose (partialTraceRight
      (localCircuit (word.map swapLocalLetter) * (ctx.swap.ω.matrix ⊗ₖ ρM) *
        (localCircuit (word.map swapLocalLetter))ᴴ))).PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let R := partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)
  have hSwapOut : partialTraceRight (localCircuit (word.map swapLocalLetter) *
      (ctx.swap.ω.matrix ⊗ₖ ρM) * (localCircuit (word.map swapLocalLetter))ᴴ) =
      swapPathMatrix R := by
    simp only [← swapWholeMatrix_localCircuit word]
    have hKr : ctx.swap.ω.matrix ⊗ₖ ρM = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρM) := rfl
    rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [R, partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  rw [hSwapOut] at hSwap
  change (Classification.partialTranspose R).PosSemidef
  have hPT : Classification.partialTranspose R =
      (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R)))ᵀ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rfl
  rw [hPT]
  exact (hSwap.submatrix (Equiv.prodComm Qubit Qubit)).transpose

private theorem typeII_equal_y_blocks (ω : CMatrix Path Path)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hSlice : TypeIISlice ω α) :
    ∀ s b d : Qubit, ∑ a : Qubit, ∑ c : Qubit, star (uY s a) * ω (a, b) (c, d) * uY s c =
      (2 : ℂ)⁻¹ * reducedB ω b d := by
  have hSym := r2_typeII_sym_of_sliceA ω α hα0 hα1 hSlice
  have hA : ∀ b d : Qubit, ω (0, b) (1, d) = ω (1, b) (0, d) := by
    intro b d
    have hMem : sliceA ω (matUnit d b) ∈ sliceSubspaceA ω := ⟨matUnit d b, rfl⟩
    have hEval : ∀ a c, sliceA ω (matUnit d b) a c = ω (a, b) (c, d) := by
      intro a c
      simp only [sliceA, matUnit, Fin.sum_univ_two]
      fin_cases b <;> fin_cases d <;> simp
    simpa only [hEval] using (hSym _ hMem).1
  have hsquare : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  intro s b d
  fin_cases s <;> simp [uY, reducedB, Fin.sum_univ_two, hA b d] <;>
    linear_combination (ω (0, b) (0, d) + ω (1, b) (1, d)) * hsquare -
      ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ω (1, b) (1, d) * Complex.I_sq

/-- Type-I pairs of slices in the constant basis and monomial circuit cases.
The basis condition is evaluated separately for each connected component of the word. -/
theorem r2_typeI_typeI_ppt_of_basis_cases (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hSliceA : TypeISlice ctx.ω.matrix) (hSliceB : TypeISlice ctx.swap.ω.matrix)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hCases : ∀ m : Qubit × B,
      (∀ g, LocalLetter.siteA g ∈ word →
        ∃ c0 c1 : Qubit, c0 ≠ c1 ∧ ∀ i, ReachWord word m i →
          (∀ c k, g (c, k) (0, i) ≠ 0 → c = c0) ∧
          (∀ c k, g (c, k) (1, i) ≠ 0 → c = c1)) ∨
      (∀ h, LocalLetter.siteB h ∈ word →
        ∃ c0 c1 : Qubit, c0 ≠ c1 ∧ ∀ i, ReachWord word m i →
          (∀ c k, h (c, k) (0, i) ≠ 0 → c = c0) ∧
          (∀ c k, h (c, k) (1, i) ≠ 0 → c = c1)) ∨
      ((∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsMonomialCol g i) ∧
       (∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsMonomialCol h i)) ∨
      ((∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsBasisMonoCol g i) ∧
       (∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsMonomialCol h i)) ∨
      ((∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsMonomialCol g i) ∧
       (∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsBasisMonoCol h i)) ∨
      ((∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsBasisMonoCol g i) ∧
       (∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsBasisMonoCol h i)))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hA := typeI_diagonalA ctx.ω.matrix hSliceA
  have hB := typeI_diagonalB ctx.ω.matrix hSliceB
  refine ppt_of_basis_inputs ctx hB1 word hWord (fun m => ?_) ρM hρM
  rcases hCases m with h | h | ⟨hg, hh⟩ | ⟨hg, hh⟩ | ⟨hg, hh⟩ | ⟨hg, hh⟩
  · exact r2_typeI_constTypeZA_ppt ctx hA word m h
  · exact r2_typeI_constTypeZB_ppt ctx hB word m h
  · exact r2_typeI_monoA_monoB_ppt ctx hA word m hg hh
  · exact r2_typeI_basisMonoA_monoB_ppt ctx hA word m hg hh
  · exact r2_typeI_monoA_basisMonoB_ppt ctx hB word m hg hh
  · exact r2_typeI_basisMono_circuit_ppt ctx hA hB word m hg hh

omit [Nonempty B] in
private theorem isYMonomialWordOp_stepB_unconstrained
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hhMem : LocalLetter.siteB h ∈ word)
    (hMonoB : ∀ m, ReachWord word m0 m → IsMonomialCol h m)
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    (hW : IsYMonomialWordOp 0 (fun m => ReachWord word m0 m) W) :
    IsYMonomialWordOp 0 (fun m => ReachWord word m0 m) (localLiftB h * W) := by
  obtain ⟨sOut, xOut, BOut, hS, hBU, hW_eq, _⟩ := hW
  choose σh Vh hVh1 hVh2 hColH using fun (m : Qubit × B) (hm : ReachWord word m0 m) => hMonoB m hm
  have hσS : ∀ m (hm : ReachWord word m0 m), ReachWord word m0 (σh m hm) := by
    intro m hm
    have hEx : ∃ b d : Qubit, Vh m hm d b ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 := congrFun (congrFun (hVh2 m hm) 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, hall] at h0
      norm_num at h0
    obtain ⟨b, d, hbd⟩ := hEx
    exact ReachWord.stepB hm hhMem ⟨b, d, Or.inl (by rw [hColH m hm, if_pos rfl]; exact hbd)⟩
  let xOut' : Qubit → Qubit × B → Qubit × B := fun a r =>
    if hr : ReachWord word m0 r then σh (xOut a r) (hS a r hr) else r
  let BOut' : Qubit → Qubit × B → CMatrix Qubit Qubit := fun a r =>
    if hr : ReachWord word m0 r then Vh (xOut a r) (hS a r hr) * BOut a r else 1
  have hS' : ∀ a r, ReachWord word m0 r → ReachWord word m0 (xOut' a r) := by
    intro a r hr; simp only [xOut', dif_pos hr]; exact hσS _ _
  have hBU' : ∀ a r, ReachWord word m0 r → (BOut' a r)ᴴ * BOut' a r = 1 ∧ BOut' a r * (BOut' a r)ᴴ = 1 := by
    intro a r hr
    simp only [BOut', dif_pos hr]
    set V := Vh (xOut a r) (hS a r hr)
    have hV1 : Vᴴ * V = 1 := hVh1 (xOut a r) (hS a r hr)
    have hV2 : V * Vᴴ = 1 := hVh2 (xOut a r) (hS a r hr)
    have hB := hBU a r hr
    constructor
    · calc (V * BOut a r)ᴴ * (V * BOut a r)
          = (BOut a r)ᴴ * (Vᴴ * V) * BOut a r := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hV1, Matrix.mul_one, hB.1]
    · calc (V * BOut a r) * (V * BOut a r)ᴴ
          = V * (BOut a r * (BOut a r)ᴴ) * Vᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hB.2, Matrix.mul_one, hV2]
  have hW'_eq : ∀ a b c d r m, ReachWord word m0 r →
      (localLiftB h * W) ((c, d), m) ((a, b), r) =
        (if m = xOut' 0 r then uY (sOut 0 r) c * star (uY 0 a) * BOut' 0 r d b else 0) +
        (if m = xOut' 1 r then uY (sOut 1 r) c * star (uY 1 a) * BOut' 1 r d b else 0) := by
    intro a b c d r m hr
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hCol : ∀ m' : Qubit × B,
        ∑ q : Path, localLiftB h ((c, d), m) (q, m') * W (q, m') ((a, b), r) =
          (if m' = xOut 0 r then (if m = xOut' 0 r then uY (sOut 0 r) c * star (uY 0 a) * BOut' 0 r d b else 0) else 0) +
          (if m' = xOut 1 r then (if m = xOut' 1 r then uY (sOut 1 r) c * star (uY 1 a) * BOut' 1 r d b else 0) else 0) := by
      intro m'
      rw [Fintype.sum_prod_type]
      simp_rw [localLiftB_apply, hW_eq a b _ _ r m' hr]
      by_cases h0 : m' = xOut 0 r <;> by_cases h1 : m' = xOut 1 r
      · subst h0; simp only [ite_true, h1, Fin.sum_univ_two]
        have hVeq : Vh (xOut 0 r) (hS 0 r hr) = Vh (xOut 1 r) (hS 1 r hr) := by congr 1
        simp_rw [hColH (xOut 1 r) (hS 1 r hr)]
        simp only [xOut', BOut', dif_pos hr, Matrix.mul_apply, Fin.sum_univ_two, h1, hVeq]
        by_cases hm : m = σh (xOut 1 r) (hS 1 r hr) <;> fin_cases c <;> simp [hm] <;> ring
      · subst h0; simp only [ite_true, if_neg h1, add_zero, Fin.sum_univ_two]
        simp_rw [hColH (xOut 0 r) (hS 0 r hr)]
        simp only [xOut', BOut', dif_pos hr, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hm : m = σh (xOut 0 r) (hS 0 r hr) <;> fin_cases c <;> simp [hm] <;> ring
      · subst h1; simp only [ite_true, if_neg h0, zero_add, Fin.sum_univ_two]
        simp_rw [hColH (xOut 1 r) (hS 1 r hr)]
        simp only [xOut', BOut', dif_pos hr, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hm : m = σh (xOut 1 r) (hS 1 r hr) <;> fin_cases c <;> simp [hm] <;> ring
      · simp [h0, h1]
    simp_rw [hCol]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact ⟨sOut, xOut', BOut', hS', hBU', hW'_eq, fun _ _ => by simp [IsDiagInBasis]⟩

private def yBasis : CMatrix Qubit Qubit := fun i j => uY j i

private theorem yBasis_unitary : yBasisᴴ * yBasis = 1 ∧ yBasis * yBasisᴴ = 1 := by
  have h : yBasisᴴ * yBasis = 1 := by
    ext i j
    simpa [yBasis, Matrix.mul_apply, Matrix.conjTranspose_apply, vecIP, Matrix.one_apply]
      using vecIP_uY i j
  exact ⟨h, mul_eq_one_comm.mp h⟩

omit [Nonempty B] in
private theorem left_yBasis_apply (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (s b : Qubit) (m : Qubit × B) (p : Whole (Qubit × B)) :
    (((yBasisᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
      W) ((s, b), m) p = ∑ a : Qubit, star (uY s a) * W ((a, b), m) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, yBasis]
  trans ∑ q : Path, (star (uY s q.1) * (if b = q.2 then 1 else 0)) * W (q, m) p
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp

private theorem basis_contraction_apply {M P : Type} [Fintype M] [Fintype P]
    [DecidableEq M] (ω : CMatrix P P)
    (W : CMatrix (P × M) (P × M)) (r : M) (p q : P) :
    (∑ m : M, (W * (ω ⊗ₖ matUnit r r) * Wᴴ) (p, m) (q, m)) =
      ∑ m : M, ∑ j : P, ∑ i : P,
        W (p, m) (i, r) * ω i j * star (W (q, m) (j, r)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single r]
    · simp [Matrix.kroneckerMap_apply, matUnit]
    · intro x _ hx
      simp [Matrix.kroneckerMap_apply, matUnit, hx]
    · simp
  · intro x _ hx
    simp [Matrix.kroneckerMap_apply, matUnit, hx]
  · simp

omit [Nonempty B] in
private theorem basis_output_apply (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (r : Qubit × B) (p q : Path) :
    partialTraceRight (W * (ω ⊗ₖ matUnit r r) * Wᴴ) p q =
      ∑ m : Qubit × B, ∑ j : Path, ∑ i : Path,
        W (p, m) (i, r) * ω i j * star (W (q, m) (j, r)) :=
  basis_contraction_apply ω W r p q

omit [Nonempty B] in
private theorem yMonomial_ppt_of_maxMixB (ω : Density Path)
    (hDiag : ∀ s b d : Qubit, ∑ a : Qubit, ∑ c : Qubit,
      star (uY s a) * ω.matrix (a, b) (c, d) * uY s c = (2 : ℂ)⁻¹ * reducedB ω.matrix b d)
    (hMax : reducedB ω.matrix = (2 : ℂ)⁻¹ • (1 : CMatrix Qubit Qubit))
    (S : Qubit × B → Prop) (r : Qubit × B) (hr : S r)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hW : IsYMonomialWordOp 0 S W) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ω.matrix ⊗ₖ matUnit r r) * Wᴴ))).PosSemidef := by
  obtain ⟨sOut, xOut, BOut, _, hBU, hW_eq, _⟩ := hW
  let U : CMatrix Path Path := yBasisᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)
  let W' := (U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * W
  let R := partialTraceRight (W * (ω.matrix ⊗ₖ matUnit r r) * Wᴴ)
  let R' := partialTraceRight (W' * (ω.matrix ⊗ₖ matUnit r r) * W'ᴴ)
  have hRel : R' = U * R * Uᴴ := by
    rw [← HeadlineShadowGQuantumB1.partialTraceRight_conj_left]
    dsimp only [R', W', R]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨ρ, hρ⟩ := basis_density_exists r
  have hPSD : R'.PosSemidef := by
    dsimp only [R']
    rw [← hρ]
    exact partialTraceRight_posSemidef ((ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same W')
  have hW' : ∀ s b a c m, W' ((s, b), m) ((a, c), r) =
      (if m = xOut 0 r ∧ s = sOut 0 r then star (uY 0 a) * BOut 0 r b c else 0) +
      (if m = xOut 1 r ∧ s = sOut 1 r then star (uY 1 a) * BOut 1 r b c else 0) := by
    intro s b a c m
    change (((yBasisᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
      W) ((s, b), m) ((a, c), r) = _
    rw [left_yBasis_apply]
    simp_rw [hW_eq a c _ b r m hr, mul_add, Finset.sum_add_distrib]
    have hBranch (t : Qubit) : (∑ j : Qubit, star (uY s j) *
        (if m = xOut t r then uY (sOut t r) j * star (uY t a) * BOut t r b c else 0)) =
        (if m = xOut t r ∧ s = sOut t r then star (uY t a) * BOut t r b c else 0) := by
      by_cases hm : m = xOut t r
      · simp only [hm, if_true, true_and]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        change vecIP (uY s) (uY (sOut t r)) * star (uY t a) * BOut t r b c = _
        rw [vecIP_uY]
        split_ifs <;> simp
      · simp [hm]
    rw [hBranch 0, hBranch 1]
  have hR'_eval (s b t d : Qubit) : R' (s, b) (t, d) =
      ∑ m : Qubit × B, ∑ c₂ : Qubit, ∑ c₁ : Qubit, ∑ a₂ : Qubit, ∑ a₁ : Qubit,
        W' ((s, b), m) ((a₁, c₁), r) * ω.matrix (a₁, c₁) (a₂, c₂) *
          star (W' ((t, d), m) ((a₂, c₂), r)) := by
    dsimp only [R']
    rw [basis_output_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [Fintype.sum_prod_type]
    conv_lhs =>
      enter [2, a₂, 2, c₂]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_comm]
  have hPT' : (Classification.partialTranspose R').PosSemidef := by
    by_cases hs : sOut 0 r = sOut 1 r
    · have hMiss (s : Qubit) (h : s ≠ sOut 0 r) (b a c : Qubit) (m : Qubit × B) :
          W' ((s, b), m) ((a, c), r) = 0 := by
        rw [hW']
        simp [← hs, h]
      have hOff : ∀ s t b d : Qubit, s ≠ t → R' (s, b) (t, d) = 0 := by
        intro s t b d hst
        rw [hR'_eval]
        by_cases h : s = sOut 0 r
        · have ht : t ≠ sOut 0 r := by simpa [← h] using Ne.symm hst
          simp_rw [hMiss t ht, star_zero, mul_zero, Finset.sum_const_zero]
        · simp_rw [hMiss s h, zero_mul, Finset.sum_const_zero]
      -- The surviving block on B undergoes ordinary transpose.
      have hBlockPSD : ∀ s : Qubit, Matrix.PosSemidef (fun b d : Qubit => R' (s, b) (s, d)) :=
        fun s => hPSD.submatrix (fun b => (s, b))
      have hEq : Classification.partialTranspose R' =
          ∑ s : Qubit, matUnit s s ⊗ₖ (fun b d : Qubit => R' (s, d) (s, b) : CMatrix Qubit Qubit) := by
        ext ⟨s, b⟩ ⟨t, d⟩
        simp only [Classification.partialTranspose, Matrix.sum_apply, Matrix.kroneckerMap_apply, matUnit]
        by_cases ht : s = t
        · subst t
          simp [Finset.sum_ite_eq]
        · rw [hOff s t d b ht]
          apply Eq.symm
          apply Finset.sum_eq_zero
          intro j _
          have hj : ¬ (s = j ∧ t = j) := fun hj => ht (hj.1.trans hj.2.symm)
          simp [hj]
      rw [hEq]
      apply Matrix.posSemidef_sum
      intro s _
      exact (matUnit_posSemidef s).kronecker (Matrix.PosSemidef.transpose (hBlockPSD s))
    · have hBlock (j : Qubit) (b d : Qubit) : R' (sOut j r, b) (sOut j r, d) =
          (2 : ℂ)⁻¹ * (BOut j r * reducedB ω.matrix * (BOut j r)ᴴ) b d := by
        rw [hR'_eval]
        have hOwn (a c m : _) : W' ((sOut j r, b), m) ((a, c), r) =
            if m = xOut j r then star (uY j a) * BOut j r b c else 0 := by
          rw [hW']
          fin_cases j
          · simp [hs]
          · simp [Ne.symm hs]
        have hOwn' (a c m : _) : W' ((sOut j r, d), m) ((a, c), r) =
            if m = xOut j r then star (uY j a) * BOut j r d c else 0 := by
          rw [hW']
          fin_cases j
          · simp [hs]
          · simp [Ne.symm hs]
        simp_rw [hOwn, hOwn']
        rw [Finset.sum_eq_single (xOut j r)]
        · simp only [ite_true, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', star_star,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
          calc
            _ = BOut j r b c₁ * (∑ a₁ : Qubit, ∑ a₂ : Qubit,
                star (uY j a₁) * ω.matrix (a₁, c₁) (a₂, c₂) * uY j a₂) *
                  star (BOut j r d c₂) := by
              rw [Finset.sum_comm (s := (Finset.univ : Finset Qubit))]
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
              ring
            _ = _ := by rw [hDiag j c₁ c₂]; ring
        · intro m _ hm
          simp [hm]
        · simp
      have hBlocksEq (b d : Qubit) : R' (sOut 0 r, b) (sOut 0 r, d) =
          R' (sOut 1 r, b) (sOut 1 r, d) := by
        rw [hBlock, hBlock, hMax]
        simp [(hBU 0 r hr).2, (hBU 1 r hr).2]
      have hEq (b d : Qubit) : R' (0, b) (0, d) = R' (1, b) (1, d) := by
        generalize h0 : sOut 0 r = z₀ at hs hBlocksEq
        generalize h1 : sOut 1 r = z₁ at hs hBlocksEq
        fin_cases z₀ <;> fin_cases z₁
        · exact (hs rfl).elim
        · exact hBlocksEq b d
        · exact (hBlocksEq b d).symm
        · exact (hs rfl).elim
      exact lemmaE_equal_diagonal_blocks_ppt R' hPSD hEq
  have hBack := partialTranspose_conj_local_posSemidef yBasis (1 : CMatrix Qubit Qubit) R' hPT'
  have hId : (yBasis ⊗ₖ (1 : CMatrix Qubit Qubit)) * U = 1 := by
    dsimp only [U]
    rw [← Matrix.mul_kronecker_mul, yBasis_unitary.2, Matrix.mul_one, Matrix.one_kronecker_one]
  have hCancel : (yBasis ⊗ₖ (1 : CMatrix Qubit Qubit)) * R' *
      (yBasis ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = R := by
    rw [hRel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hId, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hId, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hCancel] at hBack
  exact hBack

/-- Type-(II, I) closure when site B is monomial on each reachable mediator column. -/
theorem r2_typeII_typeI_monomialB_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hSliceA : TypeIISlice ctx.ω.matrix α) (hSliceB : TypeISlice ctx.swap.ω.matrix)
    (hr2 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ m h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsMonomialCol h i)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hB := typeI_diagonalB ctx.ω.matrix hSliceB
  have hPT := partialTranspose_eq_of_diagonalB ctx.ω.matrix hB
  have hY := typeII_equal_y_blocks ctx.ω.matrix α hα0 hα1 hSliceA
  let d : Qubit → ℝ := fun b => (reducedB ctx.ω.matrix b b).re
  have hRed := reducedB_posDef_of_finrank_ge_two ctx.ω (by omega)
  have hd : ∀ b, 0 < d b := fun b => (Complex.pos_iff.mp (hRed.diag_pos (i := b))).1
  have hRedB : reducedB ctx.ω.matrix = Matrix.diagonal ![(d 0 : ℂ), (d 1 : ℂ)] := by
    ext b b'
    by_cases hbb : b = b'
    · subst b'
      have hre := (Complex.nonneg_iff.mp ((HeadlineShadowGQuantumB1R12.reducedB_posSemidef ctx.ω).diag_nonneg
        (i := b))).2
      have hEq : reducedB ctx.ω.matrix b b = (d b : ℂ) := Complex.ext rfl (by simpa using hre.symm)
      rw [hEq, Matrix.diagonal_apply_eq]
      fin_cases b <;> rfl
    · rw [Matrix.diagonal_apply_ne _ hbb]
      exact Finset.sum_eq_zero (fun a _ => hB a a b b' hbb)
  refine ppt_of_basis_inputs ctx hB1 word hWord (fun m => ?_) ρM hρM
  by_cases hPair : ∃ g, LocalLetter.siteA g ∈ word ∧
      ∃ x, ReachWord word m x ∧ IsTypeIIPairCol g x
  · obtain ⟨g, hg, x, hx, hgx⟩ := hPair
    have hOrb := (r2_typeII_noB_orbit_YMonomial ctx hB1 α hα0 hα1 hSliceA
      hY word hWord m (hMonoB m) hg hx hgx).2
    let V : CMatrix Qubit Qubit := if d 0 = d 1 then 0 else 1
    have hStepB (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hh : LocalLetter.siteB h ∈ word)
        {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
        (hIn : InWordGroup word W) (hInv : IsYMonomialWordOp V (fun i => ReachWord word m i) W) :
        IsYMonomialWordOp V (fun i => ReachWord word m i) (localLiftB h * W) := by
      by_cases heq : d 0 = d 1
      · simpa [V, heq] using isYMonomialWordOp_stepB_unconstrained word m h hh (hMonoB m h hh)
          (by simpa [V, heq] using hInv)
      · simpa [V, heq] using
          isYMonomialWordOp_stepB ctx hB1 α hα0 hα1 hSliceA hY 1 (by simp) (by simp)
            (d 0) (d 1) (hd 0) (hd 1) heq (by simpa using hRedB) word hWord m h hh
            (hWord _ hh) (hMonoB m h hh) hIn (by simpa [V, heq] using hInv)
    have hPref : ∀ (pref : List (LocalLetter B)), (∀ l ∈ pref, l ∈ word) →
        InWordGroup word (localCircuit pref) ∧
        IsYMonomialWordOp V (fun i => ReachWord word m i) (localCircuit pref) := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil =>
        intro _
        refine ⟨InWordGroup.one, ?_⟩
        by_cases heq : d 0 = d 1
        · simp only [V, if_pos heq]
          obtain ⟨sOut, xOut, BOut, hS, hU, hOne, _⟩ :=
            isYMonomialWordOp_one 1 (by simp) (fun i => ReachWord word m i)
          exact ⟨sOut, xOut, BOut, hS, hU, hOne, fun _ _ => by simp [IsDiagInBasis]⟩
        · simpa [V, heq, localCircuit] using
            isYMonomialWordOp_one 1 (by simp) (fun i => ReachWord word m i)
      | append_singleton rest l ih =>
        intro hSub
        obtain ⟨hIn, hRest⟩ := ih (fun a ha => hSub a (List.mem_append_left _ ha))
        have hl : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
        rw [localCircuit_append]
        simp only [localCircuit, Matrix.one_mul]
        cases l with
        | siteA g' =>
          exact ⟨InWordGroup.mul (InWordGroup.letterA hl) hIn,
            isYMonomialWordOp_stepA ctx hB1 α hα0 hα1 hSliceA V word m g' hl
              (hWord _ hl) (hOrb g' hl) hRest⟩
        | siteB h =>
          exact ⟨InWordGroup.mul (InWordGroup.letterB hl) hIn, hStepB h hl hIn hRest⟩
    obtain ⟨hIn, hInv⟩ := hPref word (fun _ h => h)
    by_cases heq : d 0 = d 1
    · have htr := HeadlineShadowGQuantumB1R12.trace_reducedB ctx.ω
      rw [hRedB, Matrix.trace_diagonal, Fin.sum_univ_two, ← heq] at htr
      have hd0 : d 0 = 1 / 2 := by
        have h := congrArg Complex.re htr
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.ofReal_re, Complex.one_re] at h
        linarith
      have hMax : reducedB ctx.ω.matrix = (2 : ℂ)⁻¹ • (1 : CMatrix Qubit Qubit) := by
        rw [hRedB, ← heq, hd0]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, Matrix.one_apply]
      exact yMonomial_ppt_of_maxMixB ctx.ω hY hMax _ m ReachWord.base _ (by
        simpa [V, heq] using hInv)
    · have hDiag : IsDiagInBasis 1 (reducedB ctx.ω.matrix) := by
        constructor <;> rw [hRedB] <;> simp
      exact isYMonomialWordOp_ppt ctx.ω hPT hY 1 (by
        intro i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) (by simp) (by simp) hDiag
        _ m ReachWord.base _ (ctx.hG_unit _ (inWordGroup_mem_G ctx hWord hIn)).1 (by
          simpa [V, heq] using hInv)
  · have hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsMonomialCol g i := by
      intro g hg i hi
      rcases r2_typeII_gate_of_mem_G ctx hB1 α hα0 hα1 hSliceA g (hWord _ hg) i with hm | hp
      · exact hm
      · exact (hPair ⟨g, hg, i, hi, hp⟩).elim
    exact r2_monoA_monoB_ppt_of_ppt ctx (hPT ▸ ctx.ω.positive) word m hMonoA (hMonoB m)

/-- The swap of the Type-(II, I) monomial-site-B result. -/
theorem r2_typeI_typeII_monomialA_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hSliceA : TypeISlice ctx.ω.matrix) (hSliceB : TypeIISlice ctx.swap.ω.matrix α)
    (hr2 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoA : ∀ m g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsMonomialCol g i)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hSwapSwap : ctx.swap.swap.ω.matrix = ctx.ω.matrix :=
    swapPathMatrix_involutive ctx.ω.matrix
  have hRank : Module.finrank ℂ (sliceSubspaceA ctx.swap.ω.matrix) = 2 := by
    change Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ctx.ω.matrix)) = 2
    rwa [finrank_sliceSubspaceA_swap]
  refine ppt_of_swap_ppt ctx word ρM (r2_typeII_typeI_monomialB_ppt ctx.swap
    (isDiagonalB1_swap ctx hB1) α hα0 hα1 hSliceB (by rwa [hSwapSwap]) hRank
    (word.map swapLocalLetter) (swap_word_mem ctx word hWord) ?_ ρM hρM)
  intro m g hg i hi
  obtain ⟨l, hl, heq⟩ := List.mem_map.mp hg
  cases l with
  | siteA g' =>
    simp only [swapLocalLetter, LocalLetter.siteB.injEq] at heq
    subst g'
    exact hMonoA m g hl i ((reachWord_swap_iff word m i).mp hi)
  | siteB h => simp [swapLocalLetter] at heq

private def qubitWeights (p : ℝ) : Qubit → ℝ :=
  fun b => if b = 0 then p else 1 - p

private theorem diag_of_qubitWeights (p : ℝ) :
    Matrix.diagonal (fun b => (qubitWeights p b : ℂ)) =
      Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
  congr 1
  funext b
  fin_cases b <;> rfl

private theorem vec_of_pure_qubit (R U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1) (p : ℝ) (hp : p = 0 ∨ p = 1)
    (hDiag : U * R * Uᴴ = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]) :
    ∃ ψ : Qubit → ℂ, ψ ≠ 0 ∧ R = Matrix.vecMulVec ψ (star ψ) := by
  have hDiag' : ∃ i : Qubit, U * R * Uᴴ = matUnit i i := by
    rcases hp with rfl | rfl
    · refine ⟨1, hDiag.trans ?_⟩
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [matUnit, Matrix.diagonal_apply]
    · refine ⟨0, hDiag.trans ?_⟩
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [matUnit, Matrix.diagonal_apply]
  obtain ⟨i, hi⟩ := hDiag'
  let ψ : Qubit → ℂ := fun a => Uᴴ a i
  have hR : R = Uᴴ * matUnit i i * U := by
    rw [← hi]
    calc
      R = (Uᴴ * U) * R * (Uᴴ * U) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * R * Uᴴ) * U := by simp only [Matrix.mul_assoc]
  refine ⟨ψ, ?_, hR.trans ?_⟩
  · intro hzero
    have hEntry : ∀ a, Uᴴ a i = 0 := fun a => congrFun hzero a
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    have heq := congrFun (congrFun hU' i) i
    simp only [Matrix.mul_apply, hEntry, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq, zero_ne_one] at heq
  · ext a b
    simp only [Matrix.mul_apply, matUnit, Matrix.vecMulVec_apply, Pi.star_apply, ψ]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.conjTranspose_apply]
    · intro j _ hj
      simp [hj]
    · simp

private theorem qubitWeights_unit_interval (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∀ i, 0 ≤ qubitWeights p i ∧ qubitWeights p i ≤ 1 := by
  intro i
  fin_cases i
  · exact ⟨hp₀, hp₁⟩
  · exact ⟨by change 0 ≤ 1 - p; linarith, by change 1 - p ≤ 1; linarith⟩

private theorem qubitWeights_pos_some (p : ℝ) :
    ∃ i, 0 < qubitWeights p i := by
  by_cases hp : 0 < p
  · exact ⟨0, by simpa [qubitWeights] using hp⟩
  · exact ⟨1, by simp [qubitWeights]; linarith⟩

/-- For an idempotent rank-one-slice density, the two marginals are pure.
The original product-state PPT result then gives the full PSD mediator return. -/
theorem quantum_diagonal_b1_r1_ppt_of_pure (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr1 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 1)
    (hPure : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let A := reducedA ctx.ω.matrix
  let C := reducedB ctx.ω.matrix
  have hω : ctx.ω.matrix = A ⊗ₖ C := r1_omega_eq_kronecker ctx.ω hr1
  obtain ⟨UA, pA, hUA1, _, hpA0, hpA1, hA⟩ :=
    diag_qubit_density A (HeadlineShadowGQuantumB1.reducedA_posSemidef ctx.ω) (trace_reducedA ctx.ω)
  obtain ⟨UB, pB, hUB1, _, hpB0, hpB1, hB⟩ :=
    diag_qubit_density C (HeadlineShadowGQuantumB1R12.reducedB_posSemidef ctx.ω)
      (HeadlineShadowGQuantumB1R12.trace_reducedB ctx.ω)
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let D : CMatrix Path Path := U * ctx.ω.matrix * Uᴴ
  have hUn : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA1, hUB1,
      Matrix.one_kronecker_one]
  have hIdem : D * D = D := by
    calc
      D * D = U * ctx.ω.matrix * (Uᴴ * U) * ctx.ω.matrix * Uᴴ := by
        simp only [D, Matrix.mul_assoc]
      _ = D := by rw [hUn, Matrix.mul_one, Matrix.mul_assoc U, hPure]
  have hD : D = Matrix.diagonal (fun z : Path => ((qubitWeights pA z.1 * qubitWeights pB z.2 : ℝ) : ℂ)) := by
    dsimp only [D, U]
    rw [hω, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hA, hB, ← diag_of_qubitWeights, ← diag_of_qubitWeights, Matrix.diagonal_kronecker_diagonal]
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : (a, b) = (c, d) <;> simp [h]
  have hWeight (a b : Qubit) :
      (qubitWeights pA a * qubitWeights pB b)^2 = qubitWeights pA a * qubitWeights pB b := by
    rw [hD, Matrix.diagonal_mul_diagonal] at hIdem
    have h := congrFun (congrFun hIdem (a, b)) (a, b)
    simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at h
    simpa [pow_two] using h
  have hPA : pA = 0 ∨ pA = 1 := by
    by_contra h
    push_neg at h
    obtain ⟨j, hj⟩ := qubitWeights_pos_some pB
    have hp0 : 0 < pA := lt_of_le_of_ne hpA0 (Ne.symm h.1)
    have hp1 : pA < 1 := lt_of_le_of_ne hpA1 h.2
    have hpos := mul_pos hp0 hj
    have hlt := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (qubitWeights_unit_interval pB hpB0 hpB1 j).2 hpA0)
      (show pA * 1 < 1 by simpa using hp1)
    have hWeight' := hWeight 0 j
    change (pA * qubitWeights pB j)^2 = pA * qubitWeights pB j at hWeight'
    nlinarith
  have hPB : pB = 0 ∨ pB = 1 := by
    by_contra h
    push_neg at h
    obtain ⟨i, hi⟩ := qubitWeights_pos_some pA
    have hp0 : 0 < pB := lt_of_le_of_ne hpB0 (Ne.symm h.1)
    have hp1 : pB < 1 := lt_of_le_of_ne hpB1 h.2
    have hpos := mul_pos hi hp0
    have hlt := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (qubitWeights_unit_interval pA hpA0 hpA1 i).2 hpB0)
      (show 1 * pB < 1 by simpa using hp1)
    have hWeight' := hWeight i 0
    change (qubitWeights pA i * pB)^2 = qubitWeights pA i * pB at hWeight'
    nlinarith
  obtain ⟨ψA, hψA, hPureA⟩ := vec_of_pure_qubit A UA hUA1 pA hPA hA
  obtain ⟨ψB, hψB, hPureB⟩ := vec_of_pure_qubit C UB hUB1 pB hPB hB
  apply r1_pure_diagonal_b1_ppt_psd ctx hB1 ψA ψB hψA hψB _ word hWord ρM hρM
  rw [hω, hPureA, hPureB]

/-- If the last site's mediator-to-qubit channel annihilates off-diagonal matrix units,
an A-then-B circuit on a product matter input has a positive product-sum output. -/
private theorem grouped_product_output_sep {M : Type} [Fintype M] [DecidableEq M]
    (A D : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hD : D.PosSemidef)
    (g h : CMatrix (Qubit × M) (Qubit × M))
    (hOff : ∀ i j : M, i ≠ j →
      partialTraceRight (h * (D ⊗ₖ matUnit i j) * hᴴ) = 0)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      ((localLiftB h * localLiftA g) * ((A ⊗ₖ D) ⊗ₖ ρ) *
        (localLiftB h * localLiftA g)ᴴ)) := by
  let R := g * (A ⊗ₖ ρ) * gᴴ
  let block : M → M → CMatrix Qubit Qubit := fun i j a c => R (a, i) (c, j)
  let V : M → M → CMatrix (Qubit × M) (Qubit × M) :=
    fun i j => h * (D ⊗ₖ matUnit i j) * hᴴ
  have hInit : (A ⊗ₖ D) ⊗ₖ ρ = (D ⊗ₖ (A ⊗ₖ ρ)).submatrix agLayout agLayout := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    change (A a c * D b d) * ρ i j = D b d * (A a c * ρ i j)
    ring
  have hFirst : localLiftA g * ((A ⊗ₖ D) ⊗ₖ ρ) * (localLiftA g)ᴴ =
      (D ⊗ₖ R).submatrix agLayout agLayout := by
    rw [hInit]
    simp only [localLiftA, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, R]
  have hExpand : (D ⊗ₖ R).submatrix agLayout agLayout =
      ∑ i : M, ∑ j : M, (block i j ⊗ₖ (D ⊗ₖ matUnit i j)).submatrix bgLayout bgLayout := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      agLayout, bgLayout, Equiv.coe_fn_mk, block, matUnit]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [Ne.symm hx]
    · simp
  have hSecond (i j : M) :
      localLiftB h * (block i j ⊗ₖ (D ⊗ₖ matUnit i j)).submatrix bgLayout bgLayout *
          (localLiftB h)ᴴ = (block i j ⊗ₖ V i j).submatrix bgLayout bgLayout := by
    simp only [localLiftB, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, V]
  have hOut : partialTraceRight
      ((localLiftB h * localLiftA g) * ((A ⊗ₖ D) ⊗ₖ ρ) *
        (localLiftB h * localLiftA g)ᴴ) =
        ∑ i : M, ∑ j : M, block i j ⊗ₖ partialTraceRight (V i j) := by
    have hAssoc : (localLiftB h * localLiftA g) * ((A ⊗ₖ D) ⊗ₖ ρ) *
        (localLiftB h * localLiftA g)ᴴ =
          localLiftB h * (localLiftA g * ((A ⊗ₖ D) ⊗ₖ ρ) * (localLiftA g)ᴴ) *
            (localLiftB h)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hFirst, hExpand]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, hSecond]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      bgLayout, Equiv.coe_fn_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hDiag : (∑ i : M, ∑ j : M, block i j ⊗ₖ partialTraceRight (V i j)) =
        ∑ i : M, block i i ⊗ₖ partialTraceRight (V i i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      rw [show partialTraceRight (V i j) = 0 from hOff i j (Ne.symm hj),
        Matrix.kronecker_zero]
    · simp
  refine ⟨M, inferInstance, fun i => block i i, fun i => partialTraceRight (V i i), ?_, ?_,
    hOut.trans hDiag⟩
  · intro i
    exact ((hA.kronecker hρ).mul_mul_conjTranspose_same g).submatrix (fun a => (a,i))
  · intro i
    exact partialTraceRight_posSemidef
      ((hD.kronecker (matUnit_posSemidef i)).mul_mul_conjTranspose_same h)

private theorem grouped_rankOne_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr1 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 1)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      ((localLiftB h * localLiftA g) * (ctx.ω.matrix ⊗ₖ ρM) *
        (localLiftB h * localLiftA g)ᴴ))).PosSemidef := by
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    rw [swapWholeMatrix_localLiftA]
    exact hh
  have hRed : reducedA ctx.swap.ω.matrix = reducedB ctx.ω.matrix := by
    ext b d
    rfl
  have hOff := (oneSiteA_b1_of_slice ctx.swap (isDiagonalB1_swap ctx hB1) h hhSwap).1 _
    (reducedA_mem_sliceSubspaceA ctx.swap.ω.matrix)
  rw [hRed] at hOff
  rw [r1_omega_eq_kronecker ctx.ω hr1]
  exact isPSDProductSum_ppt (grouped_product_output_sep _ _
    (HeadlineShadowGQuantumB1.reducedA_posSemidef ctx.ω)
    (HeadlineShadowGQuantumB1R12.reducedB_posSemidef ctx.ω) g h hOff ρM hρM)

private theorem grouped_typeIB_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hSlice : TypeISlice ctx.swap.ω.matrix)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      ((localLiftB h * localLiftA g) * (ctx.ω.matrix ⊗ₖ ρM) *
        (localLiftB h * localLiftA g)ᴴ))).PosSemidef := by
  let A : Qubit → CMatrix Qubit Qubit := fun b a c => ctx.ω.matrix (a,b) (c,b)
  let W := localLiftB h * localLiftA g
  have hDiag := typeI_diagonalB ctx.ω.matrix hSlice
  have hω : ctx.ω.matrix = ∑ b : Qubit, A b ⊗ₖ matUnit b b := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, matUnit]
    by_cases hk : b = d
    · subst d
      rw [Finset.sum_eq_single b]
      · simp [A]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · rw [hDiag a c b d hk]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro j _
      have hj : ¬ (b = j ∧ d = j) := fun he => hk (he.1.trans he.2.symm)
      simp [hj]
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  have hSliceBasis : ∀ b : Qubit, matUnit b b ∈ sliceSubspaceA ctx.swap.ω.matrix := by
    intro b
    change sliceSubspaceA ctx.swap.ω.matrix = _ at hSlice
    rw [hSlice]
    apply Submodule.subset_span
    fin_cases b
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hTerms (b : Qubit) :
      (Classification.partialTranspose
        (partialTraceRight (W * ((A b ⊗ₖ matUnit b b) ⊗ₖ ρM) * Wᴴ))).PosSemidef :=
    isPSDProductSum_ppt (grouped_product_output_sep _ _
      (ctx.ω.positive.submatrix (fun a => (a,b))) (matUnit_posSemidef b) g h
      ((oneSiteA_b1_of_slice ctx.swap (isDiagonalB1_swap ctx hB1) h hhSwap).1 _ (hSliceBasis b))
      ρM hρM)
  have hExpand : ctx.ω.matrix ⊗ₖ ρM = ∑ b : Qubit, (A b ⊗ₖ matUnit b b) ⊗ₖ ρM := by
    rw [hω]
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, add_mul]
  change (Classification.partialTranspose
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ))).PosSemidef
  rw [hExpand]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  have hSum : Classification.partialTranspose
      (partialTraceRight (∑ b : Qubit, W * ((A b ⊗ₖ matUnit b b) ⊗ₖ ρM) * Wᴴ)) =
        ∑ b : Qubit, Classification.partialTranspose
          (partialTraceRight (W * ((A b ⊗ₖ matUnit b b) ⊗ₖ ρM) * Wᴴ)) := by
    ext p q
    simp only [Classification.partialTranspose, partialTraceRight, Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [hSum]
  exact Matrix.posSemidef_sum Finset.univ (fun b _ => hTerms b)

/-- Compress the rows and columns to the component of one physical basis input. -/
private def restrictComponent (word : List (LocalLetter B)) (m : Qubit × B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  fun p q => if ReachWord word m p.2 ∧ ReachWord word m q.2 then W p q else 0

omit [Nonempty B] in
private theorem wordGroup_eq_zero_off_component {word : List (LocalLetter B)} {m : Qubit × B}
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hW : InWordGroup word W)
    (p q : Whole (Qubit × B)) (hq : ReachWord word m q.2) (hp : ¬ ReachWord word m p.2) :
    W p q = 0 := by
  by_contra hne
  exact hp (reachWord_trans hq (inWordGroup_reachWord hW hne))

omit [Nonempty B] in
private theorem restrictComponent_mul (word : List (LocalLetter B)) (m : Qubit × B)
    (U V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : InWordGroup word V) :
    restrictComponent word m (U * V) = restrictComponent word m U * restrictComponent word m V := by
  ext p q
  simp only [restrictComponent, Matrix.mul_apply]
  by_cases hp : ReachWord word m p.2 <;> by_cases hq : ReachWord word m q.2
  · simp only [hp, hq, and_self, if_true, true_and, and_true]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : ReachWord word m r.2
    · simp [hr]
    · simp [hr, wordGroup_eq_zero_off_component hV r q hq hr]
  · simp [hq]
  · simp [hp]
  · simp [hp]

omit [Nonempty B] in
/-- The products of the actual local letters commute after restriction to the
component of the physical basis input `m`. -/
def CommutesOnComponent (word : List (LocalLetter B)) (m : Qubit × B) : Prop :=
  ∀ g, LocalLetter.siteA g ∈ word → ∀ h, LocalLetter.siteB h ∈ word →
    ∀ p q : Whole (Qubit × B), ReachWord word m p.2 → ReachWord word m q.2 →
      (localLiftA g * localLiftB h) p q = (localLiftB h * localLiftA g) p q

omit [Nonempty B] in
abbrev CommutesOnReachableComponents (word : List (LocalLetter B)) : Prop :=
  ∀ m, CommutesOnComponent word m

omit [Nonempty B] in
private theorem grouped_component_word (word : List (LocalLetter B)) (m : Qubit × B)
    (hComm : CommutesOnComponent word m) :
    ∃ g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      InWordGroup word (localLiftA g) ∧ InWordGroup word (localLiftB h) ∧
        restrictComponent word m (localCircuit word) =
          restrictComponent word m (localLiftB h * localLiftA g) := by
  let cut := restrictComponent word m
  have hCutMul (U V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : InWordGroup word V) :
      cut (U * V) = cut U * cut V := restrictComponent_mul word m U V hV
  have hCommCut (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : LocalLetter.siteA g ∈ word) (hh : LocalLetter.siteB h ∈ word) :
      Commute (cut (localLiftA g)) (cut (localLiftB h)) := by
    change cut (localLiftA g) * cut (localLiftB h) = cut (localLiftB h) * cut (localLiftA g)
    rw [← hCutMul _ _ (InWordGroup.letterB hh), ← hCutMul _ _ (InWordGroup.letterA hg)]
    ext p q
    by_cases hpq : ReachWord word m p.2 ∧ ReachWord word m q.2
    · simp [cut, restrictComponent, hpq, hComm g hg h hh p q hpq.1 hpq.2]
    · simp [cut, restrictComponent, hpq]
  have hSort : ∀ w : List (LocalLetter B), (∀ l ∈ w, l ∈ word) →
      ∃ g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
        InWordGroup word (localLiftA g) ∧ InWordGroup word (localLiftB h) ∧
          cut (localCircuit w) = cut (localLiftB h) * cut (localLiftA g) ∧
          (∀ h₀, LocalLetter.siteB h₀ ∈ word →
            Commute (cut (localLiftA g)) (cut (localLiftB h₀))) := by
    intro w
    induction w with
    | nil =>
      intro _
      refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
      · simpa [HeadlineShadowGQFTExclusion.localLiftA_one] using (InWordGroup.one (word := word))
      · simpa [HeadlineShadowGQFTExclusion.localLiftB_one] using (InWordGroup.one (word := word))
      · simp only [localCircuit, HeadlineShadowGQFTExclusion.localLiftA_one,
          HeadlineShadowGQFTExclusion.localLiftB_one, ← hCutMul _ _ InWordGroup.one, mul_one]
      · intro h₀ hh₀
        change cut (localLiftA 1) * cut (localLiftB h₀) = cut (localLiftB h₀) * cut (localLiftA 1)
        rw [HeadlineShadowGQFTExclusion.localLiftA_one, ← hCutMul _ _ (InWordGroup.letterB hh₀),
          ← hCutMul _ _ InWordGroup.one, one_mul, mul_one]
    | cons l rest ih =>
      intro hSub
      obtain ⟨g, h, hg, hh, hSorted, hGC⟩ := ih (fun a ha => hSub a (List.mem_cons_of_mem _ ha))
      have hl := hSub l List.mem_cons_self
      cases l with
      | siteA g₀ =>
        refine ⟨g * g₀, h, ?_, hh, ?_, ?_⟩
        · rw [HeadlineShadowGQuantumB1.localLiftA_mul]
          exact InWordGroup.mul hg (InWordGroup.letterA hl)
        · simp only [localCircuit, LocalLetter.toMatrix, HeadlineShadowGQuantumB1.localLiftA_mul]
          rw [hCutMul _ _ (InWordGroup.letterA hl), hSorted, hCutMul _ _ (InWordGroup.letterA hl),
            Matrix.mul_assoc]
        · intro h₀ hh₀
          rw [HeadlineShadowGQuantumB1.localLiftA_mul, hCutMul _ _ (InWordGroup.letterA hl)]
          exact (hGC h₀ hh₀).mul_left (hCommCut g₀ h₀ hl hh₀)
      | siteB h₀ =>
        refine ⟨g, h * h₀, hg, ?_, ?_, hGC⟩
        · rw [HeadlineShadowGQuantumB1.localLiftB_mul]
          exact InWordGroup.mul hh (InWordGroup.letterB hl)
        · simp only [localCircuit, LocalLetter.toMatrix, HeadlineShadowGQuantumB1.localLiftB_mul]
          rw [hCutMul _ _ (InWordGroup.letterB hl), hSorted, hCutMul _ _ (InWordGroup.letterB hl),
            Matrix.mul_assoc, (hGC h₀ hl).eq, ← Matrix.mul_assoc]
  obtain ⟨g, h, hg, hh, hSorted, _⟩ := hSort word (fun _ hl => hl)
  exact ⟨g, h, hg, hh, hSorted.trans (hCutMul _ _ hg).symm⟩

omit [Nonempty B] in
private theorem basis_output_eq_of_component_eq (word : List (LocalLetter B))
    (m : Qubit × B) (ω : CMatrix Path Path)
    (W V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hW : InWordGroup word W) (hV : InWordGroup word V)
    (hEq : restrictComponent word m W = restrictComponent word m V) :
    partialTraceRight (W * (ω ⊗ₖ matUnit m m) * Wᴴ) =
    partialTraceRight (V * (ω ⊗ₖ matUnit m m) * Vᴴ) := by
  have hCol (p : Path) (i : Qubit × B) (q : Path) : W (p,i) (q,m) = V (p,i) (q,m) := by
    by_cases hi : ReachWord word m i
    · have h := congrFun (congrFun hEq (p,i)) (q,m)
      simpa [restrictComponent, hi, ReachWord.base (word := word) (m0 := m)] using h
    · rw [wordGroup_eq_zero_off_component hW (p,i) (q,m) ReachWord.base hi,
        wordGroup_eq_zero_off_component hV (p,i) (q,m) ReachWord.base hi]
  ext p q
  rw [basis_output_apply, basis_output_apply]
  simp only [hCol]

/-- Rank-one PPT when the sites commute on each reachable mediator component.
The proof uses the physical-basis channel for the regrouped word. -/
theorem quantum_diagonal_b1_r1_ppt_of_componentwise_commute
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr1 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hComm : CommutesOnReachableComponents word)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  refine ppt_of_basis_inputs ctx hB1 word hWord (fun m => ?_) ρM hρM
  obtain ⟨g, h, hg, hh, hEq⟩ := grouped_component_word word m (hComm m)
  rw [basis_output_eq_of_component_eq word m ctx.ω.matrix _ _
    (inWordGroup_localCircuit word) (InWordGroup.mul hh hg) hEq]
  exact grouped_rankOne_ppt ctx hB1 hr1 g h (inWordGroup_mem_G ctx hWord hh) _
    (matUnit_posSemidef m)

/-- A Type-I slice on site B gives PPT when the sites commute componentwise.
The state may have arbitrary slice rank on the other site. -/
theorem diagonal_b1_typeIB_ppt_of_componentwise_commute
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx) (hSlice : TypeISlice ctx.swap.ω.matrix)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hComm : CommutesOnReachableComponents word)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  refine ppt_of_basis_inputs ctx hB1 word hWord (fun m => ?_) ρM hρM
  obtain ⟨g, h, hg, hh, hEq⟩ := grouped_component_word word m (hComm m)
  rw [basis_output_eq_of_component_eq word m ctx.ω.matrix _ _
    (inWordGroup_localCircuit word) (InWordGroup.mul hh hg) hEq]
  exact grouped_typeIB_ppt ctx hB1 hSlice g h (inWordGroup_mem_G ctx hWord hh) _ (matUnit_posSemidef m)


omit [Nonempty B] in
/-- A matrix carries every column sourced in the chosen mediator component
into that same component. -/
def PreservesWordComponent (word : List (LocalLetter B)) (m : Qubit × B)
    (U : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) : Prop :=
  ∀ p q, ReachWord word m q.2 → ¬ ReachWord word m p.2 → U p q = 0

omit [Nonempty B] in
private theorem preservesWordComponent_of_wordGroup {word : List (LocalLetter B)} {m : Qubit × B}
    {U : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hU : InWordGroup word U) :
    PreservesWordComponent word m U :=
  wordGroup_eq_zero_off_component hU

omit [Nonempty B] in
private theorem preservesWordComponent_mul {word : List (LocalLetter B)} {m : Qubit × B}
    {U V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    (hU : PreservesWordComponent word m U) (hV : PreservesWordComponent word m V) :
    PreservesWordComponent word m (U * V) := by
  intro p q hq hp
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : ReachWord word m k.2
  · rw [hU p k hk hp, zero_mul]
  · rw [hV k q hq hk, mul_zero]

omit [Nonempty B] in
private theorem mul_congr_on_component {word : List (LocalLetter B)} {m : Qubit × B}
    {U V T : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    (hEq : ∀ p q, ReachWord word m q.2 → U p q = V p q)
    (hT : PreservesWordComponent word m T) :
    ∀ p q, ReachWord word m q.2 → (U * T) p q = (V * T) p q := by
  intro p q hq
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : ReachWord word m k.2
  · rw [hEq p k hk]
  · simp only [hT k q hq hk, mul_zero]

/-- The family of site-B factors used to regroup the word lies in the context
group and is closed under the required moves on the source columns. -/
def TransportsSiteBOnComponent (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (m : Qubit × B) : Prop :=
  ∃ H : Set (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
    1 ∈ H ∧
    (∀ h ∈ H, localLiftB h ∈ ctx.G) ∧
    (∀ b, LocalLetter.siteB b ∈ word → ∀ h ∈ H, b * h ∈ H) ∧
    (∀ g, LocalLetter.siteA g ∈ word → ∀ h ∈ H,
      PreservesWordComponent word m (localLiftB h) →
      ∃ h' ∈ H, ∀ p q : Whole (Qubit × B), ReachWord word m q.2 →
        (localLiftA g * localLiftB h) p q = (localLiftB h' * localLiftA g) p q)

/-- Global site-B conjugation closure supplies component transport. The moved
gate is certified by closure of `ctx.G` under products and adjoints. -/
theorem transportsSiteBOnComponent_of_conj
    (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (m : Qubit × B)
    (hConj : ∀ g, LocalLetter.siteA g ∈ word → ∀ h, localLiftB h ∈ ctx.G →
      PreservesWordComponent word m (localLiftB h) →
      ∃ h', localLiftA g * localLiftB h * (localLiftA g)ᴴ = localLiftB h') :
    TransportsSiteBOnComponent ctx word m := by
  refine ⟨{h | localLiftB h ∈ ctx.G}, ?_, fun _ hh => hh, ?_, ?_⟩
  · change localLiftB 1 ∈ ctx.G
    rw [HeadlineShadowGQFTExclusion.localLiftB_one]
    exact ctx.hG_one
  · intro b hb h hh
    change localLiftB (b * h) ∈ ctx.G
    rw [HeadlineShadowGQuantumB1.localLiftB_mul]
    exact ctx.hG_mul _ (hWord _ hb) _ hh
  · intro g hg h hh hPres
    obtain ⟨h', he⟩ := hConj g hg h hh hPres
    have hgMem : localLiftA g ∈ ctx.G := hWord _ hg
    have hhMem : localLiftB h' ∈ ctx.G := by
      rw [← he]
      exact ctx.hG_mul _ (ctx.hG_mul _ hgMem _ hh) _ (ctx.hG_adj _ hgMem)
    refine ⟨h', hhMem, ?_⟩
    intro p q _
    have hMove : localLiftA g * localLiftB h = localLiftB h' * localLiftA g := by
      rw [← he, Matrix.mul_assoc (localLiftA g * localLiftB h), (ctx.hG_unit _ hgMem).1,
        Matrix.mul_one]
    rw [hMove]

/-- A word-group transport certificate also certifies context-group transport. -/
theorem transportsSiteBOnComponent_of_wordGroup
    (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (m : Qubit × B)
    (hMove : ∀ g, LocalLetter.siteA g ∈ word → ∀ h, InWordGroup word (localLiftB h) →
      ∃ h', InWordGroup word (localLiftB h') ∧
        ∀ p q : Whole (Qubit × B), ReachWord word m p.2 → ReachWord word m q.2 →
          (localLiftA g * localLiftB h) p q = (localLiftB h' * localLiftA g) p q) :
    TransportsSiteBOnComponent ctx word m := by
  refine ⟨{h | InWordGroup word (localLiftB h)}, ?_,
    fun _ hh => inWordGroup_mem_G ctx hWord hh, ?_, ?_⟩
  · change InWordGroup word (localLiftB 1)
    rw [HeadlineShadowGQFTExclusion.localLiftB_one]
    exact InWordGroup.one
  · intro b hb h hh
    change InWordGroup word (localLiftB (b * h))
    rw [HeadlineShadowGQuantumB1.localLiftB_mul]
    exact InWordGroup.mul (InWordGroup.letterB hb) hh
  · intro g hg h hh _
    obtain ⟨h', hh', he⟩ := hMove g hg h hh
    refine ⟨h', hh', fun p q hq => ?_⟩
    by_cases hp : ReachWord word m p.2
    · exact he p q hp hq
    · rw [wordGroup_eq_zero_off_component (InWordGroup.mul (InWordGroup.letterA hg) hh) p q hq hp,
        wordGroup_eq_zero_off_component (InWordGroup.mul hh' (InWordGroup.letterA hg)) p q hq hp]

private theorem grouped_component_word_of_transport (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (m : Qubit × B)
    (hTransport : TransportsSiteBOnComponent ctx word m) :
    ∃ g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftB h ∈ ctx.G ∧ ∀ p q, ReachWord word m q.2 →
        localCircuit word p q = (localLiftB h * localLiftA g) p q := by
  obtain ⟨H, hId, hH, hLeft, hSlide⟩ := hTransport
  have hSort : ∀ w : List (LocalLetter B), (∀ l ∈ w, l ∈ word) →
      ∃ g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
        InWordGroup word (localLiftA g) ∧ h ∈ H ∧
          PreservesWordComponent word m (localLiftB h) ∧ ∀ p q, ReachWord word m q.2 →
            localCircuit w p q = (localLiftB h * localLiftA g) p q := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨1, 1, ?_, hId, ?_, ?_⟩
      · rw [HeadlineShadowGQFTExclusion.localLiftA_one]
        exact InWordGroup.one
      · rw [HeadlineShadowGQFTExclusion.localLiftB_one]
        exact preservesWordComponent_of_wordGroup InWordGroup.one
      · simp [localCircuit, HeadlineShadowGQFTExclusion.localLiftA_one,
          HeadlineShadowGQFTExclusion.localLiftB_one]
    | append_singleton rest l ih =>
      intro hSub
      obtain ⟨g, h, hg, hh, hPres, heq⟩ := ih (fun a ha => hSub a (List.mem_append_left _ ha))
      have hl := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
      have hReplay (p q : Whole (Qubit × B)) (hq : ReachWord word m q.2) :
          localCircuit (rest ++ [l]) p q =
            (l.toMatrix * (localLiftB h * localLiftA g)) p q := by
        rw [localCircuit_append]
        simp only [localCircuit, Matrix.one_mul]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun k _ => by rw [heq k q hq])
      cases l with
      | siteA g₀ =>
        obtain ⟨h', hh', hMove⟩ := hSlide g₀ hl h hh hPres
        have hg₀ : InWordGroup word (localLiftA g₀) := InWordGroup.letterA hl
        have hg₀Unit : localLiftA g₀ * (localLiftA g₀)ᴴ = 1 :=
          (ctx.hG_unit _ (hWord _ hl)).2
        have hPresMove := preservesWordComponent_mul (preservesWordComponent_of_wordGroup hg₀) hPres
        have hPres' : PreservesWordComponent word m (localLiftB h') := by
          intro p q hq hp
          have he := mul_congr_on_component hMove
            (preservesWordComponent_of_wordGroup (InWordGroup.adj hg₀)) p q hq
          rw [Matrix.mul_assoc (localLiftB h'), hg₀Unit, Matrix.mul_one] at he
          rw [← he]
          exact preservesWordComponent_mul hPresMove
            (preservesWordComponent_of_wordGroup (InWordGroup.adj hg₀)) p q hq hp
        refine ⟨g₀ * g, h', ?_, hh', hPres', ?_⟩
        · rw [HeadlineShadowGQuantumB1.localLiftA_mul]
          exact InWordGroup.mul hg₀ hg
        · intro p q hq
          rw [hReplay p q hq]
          simp only [LocalLetter.toMatrix, HeadlineShadowGQuantumB1.localLiftA_mul, ← Matrix.mul_assoc]
          exact mul_congr_on_component hMove (preservesWordComponent_of_wordGroup hg) p q hq
      | siteB h₀ =>
        refine ⟨g, h₀ * h, hg, hLeft h₀ hl h hh, ?_, ?_⟩
        · rw [HeadlineShadowGQuantumB1.localLiftB_mul]
          exact preservesWordComponent_mul
            (preservesWordComponent_of_wordGroup (InWordGroup.letterB hl)) hPres
        · intro p q hq
          rw [hReplay p q hq]
          simp only [LocalLetter.toMatrix, HeadlineShadowGQuantumB1.localLiftB_mul, Matrix.mul_assoc]
  obtain ⟨g, h, _, hh, _, hEq⟩ := hSort word (fun _ hl => hl)
  exact ⟨g, h, hH h hh, hEq⟩

/-- Componentwise PPT for rank-one and Type-I site-B inputs.
Transport preserves membership of the last site's grouped gate, so B1 controls
its final channel. Monomial components use the local-unitary return. Basis
monomial components use computational diagonality of the matter input. -/
theorem diagonal_b1_ppt_of_componentwise_transport_or_basis_cases
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hInput : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 1 ∨ TypeISlice ctx.swap.ω.matrix)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hCases : ∀ m, (CommutesOnComponent word m ∨ TransportsSiteBOnComponent ctx word m) ∨
      ((∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsMonomialCol g i) ∧
       (∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsMonomialCol h i)) ∨
      ((∀ a c b d : Qubit, a ≠ c → ctx.ω.matrix (a,b) (c,d) = 0) ∧
       (∀ a c b d : Qubit, b ≠ d → ctx.ω.matrix (a,b) (c,d) = 0) ∧
       (∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m i → IsBasisMonoCol g i) ∧
       (∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m i → IsBasisMonoCol h i)) ∨
      ((∀ a c b d : Qubit, a ≠ c → ctx.ω.matrix (a,b) (c,d) = 0) ∧
       (∀ g, LocalLetter.siteA g ∈ word →
         ∃ c₀ c₁ : Qubit, c₀ ≠ c₁ ∧ ∀ i, ReachWord word m i →
           (∀ c k, g (c,k) (0,i) ≠ 0 → c = c₀) ∧
           (∀ c k, g (c,k) (1,i) ≠ 0 → c = c₁))) ∨
      ((∀ a c b d : Qubit, b ≠ d → ctx.ω.matrix (a,b) (c,d) = 0) ∧
       (∀ h, LocalLetter.siteB h ∈ word →
         ∃ c₀ c₁ : Qubit, c₀ ≠ c₁ ∧ ∀ i, ReachWord word m i →
           (∀ c k, h (c,k) (0,i) ≠ 0 → c = c₀) ∧
           (∀ c k, h (c,k) (1,i) ≠ 0 → c = c₁))))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  refine ppt_of_basis_inputs ctx hB1 word hWord (fun m => ?_) ρM hρM
  rcases hCases m with hGrouped | ⟨hA, hB⟩ | ⟨hA, hB, hg, hh⟩ | ⟨hA, hg⟩ | ⟨hB, hh⟩
  · have hGroupedOutput :
        ∃ g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
          localLiftB h ∈ ctx.G ∧
            partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
              (localCircuit word)ᴴ) =
              partialTraceRight ((localLiftB h * localLiftA g) * (ctx.ω.matrix ⊗ₖ matUnit m m) *
                (localLiftB h * localLiftA g)ᴴ) := by
      rcases hGrouped with hComm | hTransport
      · obtain ⟨g, h, hg, hh, hEq⟩ := grouped_component_word word m hComm
        exact ⟨g, h, inWordGroup_mem_G ctx hWord hh,
          basis_output_eq_of_component_eq word m ctx.ω.matrix _ _
            (inWordGroup_localCircuit word) (InWordGroup.mul hh hg) hEq⟩
      · obtain ⟨g, h, hh, hEq⟩ := grouped_component_word_of_transport ctx word hWord m hTransport
        refine ⟨g, h, hh, ?_⟩
        have hCol (p q : Path) (i : Qubit × B) :
            localCircuit word (p,i) (q,m) = (localLiftB h * localLiftA g) (p,i) (q,m) :=
          hEq (p,i) (q,m) ReachWord.base
        ext p q
        rw [basis_output_apply, basis_output_apply]
        simp only [hCol]
    obtain ⟨g, h, hMem, hEq⟩ := hGroupedOutput
    rw [hEq]
    rcases hInput with hr1 | hSlice
    · exact grouped_rankOne_ppt ctx hB1 hr1 g h hMem _ (matUnit_posSemidef m)
    · exact grouped_typeIB_ppt ctx hB1 hSlice g h hMem _ (matUnit_posSemidef m)
  · exact r2_monoA_monoB_ppt_of_ppt ctx
      (isPSDProductSum_ppt (isPSDProductSum_of_separable ctx.hSep)) word m hA hB
  · exact r2_typeI_basisMono_circuit_ppt ctx hA hB word m hg hh
  · exact r2_typeI_constTypeZA_ppt ctx hA word m hg
  · exact r2_typeI_constTypeZB_ppt ctx hB word m hh

omit [Nonempty B] in
private theorem orderProj_mul_unit (c : Qubit) (i j : Qubit × B) :
    orderProj c * matUnit i j = if i.1 = c then matUnit i j else 0 := by
  ext x y
  simp only [orderProj, Matrix.diagonal_mul, matUnit]
  by_cases hx : x = i
  · subst x
    by_cases hc : i.1 = c <;> simp [hc, matUnit]
  · by_cases hc : i.1 = c <;> simp [hc, hx, matUnit]

omit [Nonempty B] in
private theorem unit_mul_orderProj (c : Qubit) (i j : Qubit × B) :
    matUnit i j * orderProj c = if j.1 = c then matUnit i j else 0 := by
  ext x y
  simp only [orderProj, Matrix.mul_diagonal, matUnit]
  by_cases hy : y = j
  · subst y
    by_cases hc : j.1 = c <;> simp [hc, matUnit]
  · by_cases hc : j.1 = c <;> simp [hc, hy, matUnit]

omit [Fintype B] [Nonempty B] in
private theorem orderProj_adjoint (c : Qubit) : (orderProj (B := B) c)ᴴ = orderProj c := by
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hc : x.1 = c <;> simp [orderProj, Matrix.conjTranspose_apply, hc]
  · simp [orderProj, Matrix.conjTranspose_apply, h, Ne.symm h]

omit [Nonempty B] in
private theorem temporal_conj_unit (LA LB : Qubit → CMatrix Qubit Qubit)
    (ω : CMatrix Path Path) (i j : Qubit × B) :
    sharedTemporalOp LA LB * (ω ⊗ₖ matUnit i j) * (sharedTemporalOp LA LB)ᴴ =
      ((LA i.1 ⊗ₖ LB i.1) * ω * (LA j.1 ⊗ₖ LB j.1)ᴴ) ⊗ₖ matUnit i j := by
  let U : Qubit → CMatrix Path Path := fun c => LA c ⊗ₖ LB c
  have hLeft : sharedTemporalOp LA LB * (ω ⊗ₖ matUnit i j) =
      (U i.1 * ω) ⊗ₖ matUnit i j := by
    change (∑ c : Qubit, U c ⊗ₖ orderProj c) * (ω ⊗ₖ matUnit i j) = _
    simp_rw [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, orderProj_mul_unit]
    rw [Finset.sum_eq_single i.1]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  rw [hLeft]
  change ((U i.1 * ω) ⊗ₖ matUnit i j) * (∑ c : Qubit, U c ⊗ₖ orderProj c)ᴴ = _
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, orderProj_adjoint,
    Matrix.mul_sum, ← Matrix.mul_kronecker_mul, unit_mul_orderProj]
  rw [Finset.sum_eq_single j.1]
  · simp [U, Matrix.conjTranspose_kronecker]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- Right insertion of the shared temporal gate yields the exact order-pair
probe for every legal word. The two order labels can differ. -/
theorem diagonal_b1_temporal_order_pair_probe (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j : Qubit × B) (hij : i ≠ j) :
    let U (c : Qubit) : CMatrix Path Path := ctx.LA c ⊗ₖ ctx.LB c
    let R := W * ((U i.1 * ctx.ω.matrix * (U j.1)ᴴ) ⊗ₖ matUnit i j) * Wᴴ
    partialTraceRight R = 0 ∧
      ∀ k : Qubit × B, ∑ p : Path, R (p,k) (p,k) = 0 := by
  dsimp only
  let T := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hMem : W * T ∈ ctx.G := ctx.hG_mul _ hW _ ctx.hD_mem
  have hExpand : (W * T) * (ctx.ω.matrix ⊗ₖ matUnit i j) * (W * T)ᴴ =
      W * (((ctx.LA i.1 ⊗ₖ ctx.LB i.1) * ctx.ω.matrix *
        (ctx.LA j.1 ⊗ₖ ctx.LB j.1)ᴴ) ⊗ₖ matUnit i j) * Wᴴ := by
    have heq := temporal_conj_unit ctx.LA ctx.LB ctx.ω.matrix i j
    rw [← heq]
    simp only [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨?_, fun k => ?_⟩
  · simpa only [hExpand] using b1_annihilates_matter ctx hB1 _ hMem i j hij
  · simpa only [hExpand] using b1_annihilates_pop ctx hB1 _ hMem i j k hij


omit [DecidableEq B] [Nonempty B] in
private theorem product_localA_trace (A D : CMatrix Qubit Qubit)
    (V : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (F : CMatrix (Qubit × B) (Qubit × B)) :
    partialTraceRight (localLiftA V * ((A ⊗ₖ D) ⊗ₖ F) * (localLiftA V)ᴴ) =
      partialTraceRight (V * (A ⊗ₖ F) * Vᴴ) ⊗ₖ D := by
  have hInit : (A ⊗ₖ D) ⊗ₖ F = (D ⊗ₖ (A ⊗ₖ F)).submatrix agLayout agLayout := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    change (A a c * D b d) * F i j = D b d * (A a c * F i j)
    ring
  rw [hInit]
  simp only [localLiftA, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [partialTraceRight, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    agLayout, Equiv.coe_fn_mk, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem trace_one_rankOne_factor_neq
    (p : ℝ) (hHalf : p ≠ 1 / 2) (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hOff : U 0 1 ≠ 0 ∨ U 1 0 ≠ 0) :
    let A := Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]
    U * A * Uᴴ ≠ A := by
  dsimp only
  intro h
  have he := congrArg (fun (T : CMatrix Qubit Qubit) => T * U) h
  change ((U * Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]) * Uᴴ) * U =
    Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] * U at he
  rw [Matrix.mul_assoc _ Uᴴ U, hU, Matrix.mul_one] at he
  have hNe : (p : ℂ) ≠ ((1 - p : ℝ) : ℂ) := by
    intro hEq
    have hp := Complex.ofReal_inj.mp hEq
    exact hHalf (by linarith)
  rcases hOff with hOff | hOff
  · have h01 := congrFun (congrFun he 0) 1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    rw [mul_comm (p : ℂ) (U 0 1)] at h01
    exact hNe (mul_left_cancel₀ hOff h01).symm
  · have h10 := congrFun (congrFun he 1) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h10
    rw [mul_comm (((1 - p : ℝ) : ℂ)) (U 1 0)] at h10
    exact hNe (mul_left_cancel₀ hOff h10)

/-- A mixed diagonal rank-one A marginal gives two independent probes on at
least one order sector. The temporal action contributes the rotated marginal
for every legal A-local gate tested on that sector. -/
theorem rankOne_diagonalA_temporal_slice_probe (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr1 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 1)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hDiag : reducedA ctx.ω.matrix = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]) :
    ∃ c : Qubit,
      let A := reducedA ctx.ω.matrix
      let A' := ctx.LA c * A * (ctx.LA c)ᴴ
      LinearIndependent ℂ ![A, A'] ∧
        ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
          ∀ i j : Qubit × B, i ≠ j → i.1 = c → j.1 = c →
            partialTraceRight (g * (A ⊗ₖ matUnit i j) * gᴴ) = 0 ∧
            partialTraceRight (g * (A' ⊗ₖ matUnit i j) * gᴴ) = 0 := by
  let A := reducedA ctx.ω.matrix
  let D := reducedB ctx.ω.matrix
  have hω : ctx.ω.matrix = A ⊗ₖ D := r1_omega_eq_kronecker ctx.ω hr1
  have hωDiag : ctx.ω.matrix = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ D := by
    simpa only [A, hDiag] using hω
  have hDPSD := HeadlineShadowGQuantumB1R12.reducedB_posSemidef ctx.ω
  have hHalf := r1_not_half_of_hTO ctx p D hDPSD hωDiag
  obtain ⟨c, hc⟩ := (r1_exists_noncomm_LA ctx p hp0 hp1 D hDPSD hωDiag).2
  let A' := ctx.LA c * A * (ctx.LA c)ᴴ
  let D' := ctx.LB c * D * (ctx.LB c)ᴴ
  have hA' : A' ≠ A := by
    simpa only [A', A, hDiag] using
      trace_one_rankOne_factor_neq p hHalf (ctx.LA c) (ctx.hLA_unit c).1 hc
  have hATr : Matrix.trace A = 1 := trace_reducedA ctx.ω
  have hA'Tr : Matrix.trace A' = 1 := by
    rw [show A' = ctx.LA c * A * (ctx.LA c)ᴴ from rfl, Matrix.trace_mul_cycle,
      (ctx.hLA_unit c).1, Matrix.one_mul, hATr]
  have hD'Tr : Matrix.trace D' = 1 := by
    rw [show D' = ctx.LB c * D * (ctx.LB c)ᴴ from rfl, Matrix.trace_mul_cycle,
      (ctx.hLB_unit c).1, Matrix.one_mul]
    exact HeadlineShadowGQuantumB1R12.trace_reducedB ctx.ω
  have hANe : A ≠ 0 := by
    intro hz
    rw [hz, Matrix.trace_zero] at hATr
    exact zero_ne_one hATr
  refine ⟨c, ?_, ?_⟩
  · apply (LinearIndependent.pair_iff' hANe).2
    intro z hz
    have hTrace := congrArg Matrix.trace hz
    rw [Matrix.trace_smul, hATr, hA'Tr, smul_eq_mul, mul_one] at hTrace
    subst z
    rw [one_smul] at hz
    exact hA' hz.symm
  · intro g hg i j hij hi hj
    refine ⟨(oneSiteA_b1_of_slice ctx hB1 g hg).1 _
      (reducedA_mem_sliceSubspaceA ctx.ω.matrix) i j hij, ?_⟩
    have hProbe := (diagonal_b1_temporal_order_pair_probe ctx hB1 _ hg i j hij).1
    have hRot : (ctx.LA c ⊗ₖ ctx.LB c) * ctx.ω.matrix * (ctx.LA c ⊗ₖ ctx.LB c)ᴴ =
        A' ⊗ₖ D' := by
      rw [hω, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul]
    rw [hi, hj, hRot, product_localA_trace] at hProbe
    have h := congrArg reducedA hProbe
    ext a b
    have hEnt := congrFun (congrFun h a) b
    simp only [reducedA, Matrix.kroneckerMap_apply, Matrix.zero_apply, Finset.sum_const_zero,
      ← Finset.mul_sum] at hEnt
    rw [show (∑ k : Qubit, D' k k) = 1 from hD'Tr, mul_one] at hEnt
    exact hEnt


private theorem sliceA_matUnit_entry (R : CMatrix Path Path) (a c b d : Qubit) :
    sliceA R (matUnit d b) a c = R (a, b) (c, d) := by
  simp only [sliceA, matUnit, Fin.sum_univ_two]
  fin_cases b <;> fin_cases d <;> simp

section SeparateMediatorFactors

variable {L MA MB : Type} [Fintype L] [Fintype MA] [Fintype MB]

private def laneLayout (e : L × (MA × MB) ≃ Qubit × B) :
    L × ((Qubit × MA) × (Qubit × MB)) ≃ Whole (Qubit × B) where
  toFun p := ((p.2.1.1, p.2.2.1), e (p.1, p.2.1.2, p.2.2.2))
  invFun p := ((e.symm p.2).1, ((p.1.1, (e.symm p.2).2.1), (p.1.2, (e.symm p.2).2.2)))
  left_inv := by rintro ⟨s, ⟨a, x⟩, ⟨b, y⟩⟩; simp
  right_inv := by rintro ⟨⟨a, b⟩, m⟩; simp

private def laneBlock (e : L × (MA × MB) ≃ Qubit × B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (s t : L) :
    CMatrix ((Qubit × MA) × (Qubit × MB)) ((Qubit × MA) × (Qubit × MB)) :=
  W.submatrix (fun p => laneLayout e (s, p)) (fun p => laneLayout e (t, p))

/-- In the physical basis given by `e`, each input lane has one output lane.
The block between those lanes acts on the two qubits with separate mediator factors. -/
def HasProductFactorsOnLanes (e : L × (MA × MB) ≃ Qubit × B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) : Prop :=
  ∀ t, ∃ (s : L) (G : CMatrix (Qubit × MA) (Qubit × MA))
      (H : CMatrix (Qubit × MB) (Qubit × MB)),
    ∀ u, laneBlock e W u t = if u = s then G ⊗ₖ H else 0

omit [Fintype B] [Nonempty B] [Fintype L] [Fintype MA] [Fintype MB] in
private theorem productFactorsOnLanes_one (e : L × (MA × MB) ≃ Qubit × B) :
    HasProductFactorsOnLanes e 1 := by
  intro t
  refine ⟨t, 1, 1, fun s => ?_⟩
  rw [Matrix.one_kronecker_one]
  ext p q
  by_cases hs : s = t <;> simp [laneBlock, Matrix.one_apply, hs]

omit [DecidableEq B] [Nonempty B] in
private theorem laneBlock_mul (e : L × (MA × MB) ≃ Qubit × B)
    (W V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (s t : L) :
    laneBlock e (W * V) s t = ∑ u : L, laneBlock e W s u * laneBlock e V u t := by
  ext p q
  simp only [laneBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (laneLayout e).sum_comp]
  rw [Fintype.sum_prod_type]

omit [DecidableEq B] [Nonempty B] in
private theorem productFactorsOnLanes_mul (e : L × (MA × MB) ≃ Qubit × B)
    {W V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    (hW : HasProductFactorsOnLanes e W) (hV : HasProductFactorsOnLanes e V) :
    HasProductFactorsOnLanes e (W * V) := by
  intro t
  obtain ⟨u, G, H, hVG⟩ := hV t
  obtain ⟨v, S, T, hWS⟩ := hW u
  refine ⟨v, S * G, T * H, fun s => ?_⟩
  rw [laneBlock_mul, Finset.sum_eq_single u]
  · rw [hVG, hWS, if_pos rfl]
    split_ifs
    · exact (Matrix.mul_kronecker_mul S G T H).symm
    · exact Matrix.zero_mul _
  · intro w _ hw
    simp [hVG, hw]
  · simp

omit [Nonempty B] in
private theorem productFactorsOnLanes_localCircuit (e : L × (MA × MB) ≃ Qubit × B)
    (word : List (LocalLetter B))
    (hFactors : ∀ l ∈ word, HasProductFactorsOnLanes e l.toMatrix) :
    HasProductFactorsOnLanes e (localCircuit word) := by
  induction word with
  | nil => exact productFactorsOnLanes_one e
  | cons l rest ih =>
    exact productFactorsOnLanes_mul e
      (ih fun x hx => hFactors x (List.mem_cons_of_mem l hx))
      (hFactors l List.mem_cons_self)

omit [Nonempty B] in
private theorem lane_product_basis_output (e : L × (MA × MB) ≃ Qubit × B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hW : HasProductFactorsOnLanes e W) (t : L) (x : MA) (y : MB) :
    ∃ (G : CMatrix (Qubit × MA) (Qubit × MA)) (H : CMatrix (Qubit × MB) (Qubit × MB)),
      ∀ A D : CMatrix Qubit Qubit,
        partialTraceRight (W * ((A ⊗ₖ D) ⊗ₖ matUnit (e (t, x, y)) (e (t, x, y))) * Wᴴ) =
        partialTraceRight (G * (A ⊗ₖ matUnit x x) * Gᴴ) ⊗ₖ
        partialTraceRight (H * (D ⊗ₖ matUnit y y) * Hᴴ) := by
  obtain ⟨s, G, H, hs⟩ := hW t
  refine ⟨G, H, fun A D => ?_⟩
  have hEntry (u : L) (p q : Path) (x' : MA) (y' : MB) :
      W (p, e (u, x', y')) (q, e (t, x, y)) =
        if u = s then G (p.1, x') (q.1, x) * H (p.2, y') (q.2, y) else 0 := by
    have h := congrFun (congrFun (hs u) ((p.1, x'), (p.2, y'))) ((q.1, x), (q.2, y))
    by_cases hu : u = s <;> simpa [laneBlock, laneLayout, Matrix.kroneckerMap_apply, hu] using h
  have hOn (p q : Path) (x' : MA) (y' : MB) :
      W (p, e (s, x', y')) (q, e (t, x, y)) =
        G (p.1, x') (q.1, x) * H (p.2, y') (q.2, y) := by
    simpa using hEntry s p q x' y'
  ext p q
  rw [basis_output_apply, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    simp only [partialTraceRight]
    rw [basis_contraction_apply, basis_contraction_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [hOn, Matrix.kroneckerMap_apply, star_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  · intro u _ hu
    simp [hEntry, hu]
  · simp

/-- With separate mediator factors on each lane, every native basis output is a
positive product sum. B1 then lifts its PPT property to all PSD mediator inputs. -/
theorem diagonal_b1_ppt_of_separate_mediator_factors (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (e : L × (MA × MB) ≃ Qubit × B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hFactors : ∀ l ∈ word, HasProductFactorsOnLanes e l.toMatrix)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply ppt_of_basis_inputs ctx hB1 word hWord _ ρM hρM
  intro m
  obtain ⟨⟨t, x, y⟩, rfl⟩ := e.surjective m
  obtain ⟨G, H, hOut⟩ := lane_product_basis_output e _ (productFactorsOnLanes_localCircuit e word hFactors) t x y
  obtain ⟨ι, _, A, D, hA, hD, hω⟩ := isPSDProductSum_of_separable ctx.hSep
  let V : ι → CMatrix Qubit Qubit := fun i => partialTraceRight (G * (A i ⊗ₖ matUnit x x) * Gᴴ)
  let R : ι → CMatrix Qubit Qubit := fun i => partialTraceRight (H * (D i ⊗ₖ matUnit y y) * Hᴴ)
  apply isPSDProductSum_ppt
  refine ⟨ι, inferInstance, V, R, ?_, ?_, ?_⟩
  · intro i
    exact partialTraceRight_posSemidef
      (((hA i).kronecker (matUnit_posSemidef x)).mul_mul_conjTranspose_same G)
  · intro i
    exact partialTraceRight_posSemidef
      (((hD i).kronecker (matUnit_posSemidef y)).mul_mul_conjTranspose_same H)
  · have hInit : ctx.ω.matrix ⊗ₖ matUnit (e (t, x, y)) (e (t, x, y)) =
        ∑ i : ι, (A i ⊗ₖ D i) ⊗ₖ matUnit (e (t, x, y)) (e (t, x, y)) := by
      rw [hω]
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    rw [hInit]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (congrFun (hOut (A i) (D i)) p) q


private def basisMatterMap {P M : Type} [Fintype P] [Fintype M] [DecidableEq M]
    (W : CMatrix (P × M) (P × M)) (m : M) : CMatrix P P →ₗ[ℂ] CMatrix P P where
  toFun A := partialTraceRight (W * (A ⊗ₖ matUnit m m) * Wᴴ)
  map_add' A D := by
    simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
    ext a c
    simp only [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' z A := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    ext a c
    simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem sliceA_sum_kronecker {J : Type} [Fintype J]
    (A D : J → CMatrix Qubit Qubit) (X : CMatrix Qubit Qubit) :
    sliceA (∑ j, A j ⊗ₖ D j) X =
      ∑ j, (∑ b : Qubit, ∑ d : Qubit, D j b d * X d b) • A j := by
  ext a c
  simp only [sliceA, Fin.sum_univ_two, Matrix.sum_apply, Finset.sum_mul,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Nonempty B] in
/-- Product evolution within each lane cannot increase the matter slice rank
on a native basis input, even for an arbitrary initial matter matrix. -/
theorem slice_finrank_basis_output_le_of_separate_mediator_factors
    (e : L × (MA × MB) ≃ Qubit × B) (word : List (LocalLetter B))
    (hFactors : ∀ l ∈ word, HasProductFactorsOnLanes e l.toMatrix)
    (ω : CMatrix Path Path) (m : Qubit × B) :
    Module.finrank ℂ (sliceSubspaceA (partialTraceRight
      (localCircuit word * (ω ⊗ₖ matUnit m m) * (localCircuit word)ᴴ))) ≤
      Module.finrank ℂ (sliceSubspaceA ω) := by
  obtain ⟨⟨t, x, y⟩, rfl⟩ := e.surjective m
  obtain ⟨G, H, hOut⟩ := lane_product_basis_output e _
    (productFactorsOnLanes_localCircuit e word hFactors) t x y
  let A : Path → CMatrix Qubit Qubit := fun p => sliceA ω (matUnit p.2 p.1)
  let D : Path → CMatrix Qubit Qubit := fun p => matUnit p.1 p.2
  have hExpand : ω = ∑ p : Path, A p ⊗ₖ D p := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [A, D, Matrix.sum_apply, Matrix.kroneckerMap_apply, sliceA_matUnit_entry,
      Fintype.sum_prod_type, matUnit, Fin.sum_univ_two]
    fin_cases b <;> fin_cases d <;> simp
  let F := basisMatterMap G x
  let K := basisMatterMap H y
  let V := basisMatterMap (localCircuit word) (e (t, x, y))
  change Module.finrank ℂ (sliceSubspaceA (V ω)) ≤ Module.finrank ℂ (sliceSubspaceA ω)
  have hV : V ω = ∑ p : Path, F (A p) ⊗ₖ K (D p) := by
    calc
      V ω = V (∑ p : Path, A p ⊗ₖ D p) := congrArg V hExpand
      _ = ∑ p : Path, F (A p) ⊗ₖ K (D p) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun p _ => hOut (A p) (D p)
  have hSub : sliceSubspaceA (V ω) ≤ (sliceSubspaceA ω).map F := by
    rintro _ ⟨X, rfl⟩
    change sliceA (V ω) X ∈ _
    rw [hV, sliceA_sum_kronecker]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    exact Submodule.mem_map_of_mem ⟨matUnit p.2 p.1, rfl⟩
  exact (Submodule.finrank_mono hSub).trans (Submodule.finrank_map_le F _)
end SeparateMediatorFactors

private theorem ppt_of_symmetric_siteA_slices_in_frame
    (ω : CMatrix Path Path) (hω : ω.PosSemidef) (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hSym : let V : CMatrix Path Path := U ⊗ₖ (1 : CMatrix Qubit Qubit)
      let R := V * ω * Vᴴ
      ∀ a c b d : Qubit, R (a,b) (c,d) = R (c,b) (a,d)) :
    (Classification.partialTranspose ω).PosSemidef := by
  let V : CMatrix Path Path := U ⊗ₖ (1 : CMatrix Qubit Qubit)
  let R := V * ω * Vᴴ
  have hPT : Classification.partialTranspose R = Rᵀ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact hSym a c d b
  have hPPT : (Classification.partialTranspose R).PosSemidef := by
    rw [hPT]
    exact (hω.mul_mul_conjTranspose_same V).transpose
  have hBack := partialTranspose_conj_local_posSemidef Uᴴ (1 : CMatrix Qubit Qubit) R hPPT
  have hUnconj : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hVR : (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * R *
      (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = ω := by
    have hV : (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) = Vᴴ := by
      simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hV, Matrix.conjTranspose_conjTranspose, show R = V * ω * Vᴴ from rfl,
      ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, hUnconj, Matrix.one_mul,
      Matrix.mul_assoc, hUnconj, Matrix.mul_one]
  rwa [hVR] at hBack

/-- A local frame that makes the native slices on one site symmetric gives PPT.
Both the site and its frame may depend on the physical basis input. -/
theorem diagonal_b1_ppt_of_adapted_symmetric_slices
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSym : ∀ m : Qubit × B,
      let R := partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
        (localCircuit word)ᴴ)
      ∃ (S : CMatrix Path Path) (U : CMatrix Qubit Qubit),
        (S = R ∨ S = swapPathMatrix R) ∧ Uᴴ * U = 1 ∧
        let V : CMatrix Path Path := U ⊗ₖ (1 : CMatrix Qubit Qubit)
        let R' := V * S * Vᴴ
        ∀ a c b d : Qubit, R' (a,b) (c,d) = R' (c,b) (a,d))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply ppt_of_basis_inputs ctx hB1 word hWord _ ρM hρM
  intro m
  let R := partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
    (localCircuit word)ᴴ)
  have hPSD : R.PosSemidef := partialTraceRight_positive _
    ((ctx.ω.positive.kronecker (matUnit_posSemidef m)).mul_mul_conjTranspose_same (localCircuit word))
  obtain ⟨S, U, hSite, hU, hNative⟩ := hSym m
  change S = R ∨ S = swapPathMatrix R at hSite
  rcases hSite with rfl | rfl
  · exact ppt_of_symmetric_siteA_slices_in_frame R hPSD U hU hNative
  · have hPSDswap : (swapPathMatrix R).PosSemidef := hPSD.submatrix (Equiv.prodComm Qubit Qubit)
    have hPPTswap := ppt_of_symmetric_siteA_slices_in_frame _ hPSDswap U hU hNative
    change (Classification.partialTranspose R).PosSemidef
    have hPT : Classification.partialTranspose R =
        (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R)))ᵀ := by
      ext ⟨a,b⟩ ⟨c,d⟩
      rfl
    rw [hPT]
    exact (hPPTswap.submatrix (Equiv.prodComm Qubit Qubit)).transpose

/-- Every normalized two-qubit positive matrix with slice rank at most two is PPT.
The rank-two return uses a local frame in which every site-A slice is symmetric. -/
theorem ppt_of_matter_slice_finrank_le_two (ω : Density Path)
    (hRank : Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤ 2) :
    (Classification.partialTranspose ω.matrix).PosSemidef := by
  have hPos := (finrank_sliceSubspaceA_bounds ω).1
  by_cases hOne : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 1
  · rw [r1_omega_eq_kronecker ω hOne]
    have hPT : Classification.partialTranspose (reducedA ω.matrix ⊗ₖ reducedB ω.matrix) =
        reducedA ω.matrix ⊗ₖ (reducedB ω.matrix)ᵀ := by
      ext ⟨a,b⟩ ⟨c,d⟩
      rfl
    rw [hPT]
    exact (HeadlineShadowGQuantumB1.reducedA_posSemidef ω).kronecker
      (HeadlineShadowGQuantumB1R12.reducedB_posSemidef ω).transpose
  · have hTwo : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 2 := by omega
    obtain ⟨U, hU, _, hNormal⟩ := r2_sliceA_normal_form ω hTwo
    let V : CMatrix Path Path := U ⊗ₖ (1 : CMatrix Qubit Qubit)
    let R := V * ω.matrix * Vᴴ
    change (_ ∧ (∀ a c b d : Qubit, a ≠ c → R (a,b) (c,d) = 0)) ∨ _ at hNormal
    have hSym (a c b d : Qubit) : R (a,b) (c,d) = R (c,b) (a,d) := by
      rcases hNormal with ⟨_, hDiag⟩ | ⟨α, _, _, _, hSlice⟩
      · by_cases hac : a = c
        · subst c
          rfl
        · rw [hDiag a c b d hac, hDiag c a b d (Ne.symm hac)]
      · have hMem : sliceA R (matUnit d b) ∈ sliceSubspaceA R := ⟨matUnit d b, rfl⟩
        have hOff := (hSlice _ hMem).1
        rw [sliceA_matUnit_entry, sliceA_matUnit_entry] at hOff
        fin_cases a <;> fin_cases c
        · rfl
        · exact hOff
        · exact hOff.symm
        · rfl
    exact ppt_of_symmetric_siteA_slices_in_frame ω.matrix ω.positive U hU hSym

/-- A bound on the slice rank of each native basis output suffices for PPT on
all PSD mediator inputs. The local frame used for the rank bound can vary with
the basis input. -/
theorem diagonal_b1_ppt_of_basis_output_slice_finrank_le_two
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hRank : ∀ m : Qubit × B, Module.finrank ℂ (sliceSubspaceA
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m m) *
        (localCircuit word)ᴴ))) ≤ 2)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply ppt_of_basis_inputs ctx hB1 word hWord _ ρM hρM
  intro m
  let W := localCircuit word
  have hU : Wᴴ * W = 1 :=
    (ctx.hG_unit W (inWordGroup_mem_G ctx hWord (inWordGroup_localCircuit word))).1
  obtain ⟨ρ, hρ⟩ := basis_density_exists m
  let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit m m) * Wᴴ)
  have hPSD : R.PosSemidef :=
    partialTraceRight_positive _ ((ctx.ω.positive.kronecker (matUnit_posSemidef m)).mul_mul_conjTranspose_same W)
  have hTrace : Matrix.trace R = 1 := by
    rw [show R = partialTraceRight _ from rfl, trace_partialTraceRight,
      Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_kronecker,
      ctx.ω.trace_one, ← hρ, ρ.trace_one, one_mul]
  exact ppt_of_matter_slice_finrank_le_two ⟨R, hPSD, hTrace⟩ (hRank m)

/-!
## Exact Type-(II, I) control for the basis-output criteria

Take two active mediator bits and an unchanged order bit. Write the initial
matter state as `((I+Z/2) ⊗ I + (I+Z/2) ⊗ Z/4 + X ⊗ Z/2)/4`, and the temporal
branches as `Y ⊗ Z` and `Z ⊗ X`. The matter state is block diagonal on B with
positive blocks. The relative temporal branch eigenbases are X on A and Y on B.
A same-ray decomposition in either basis would make the corresponding reduced
state diagonal there, whereas the two reduced states have nonzero Z bias.

The following unsigned Clifford generator tables reconstruct the exact control.
Encode a Pauli by base-four digits I=0, X=1, Z=2, Y=3, with A the least
significant digit, then B, then the two active mediator bits. For input labels
`[1, 2, 4, 8, 16, 32, 64, 128]`, take the following images, with positive signs
on the listed generators:
* A: `[163, 130, 4, 8, 178, 160, 115, 128]`
* B: `[1, 2, 156, 188, 36, 140, 196, 128]`

An exact check gives 76 labels in the joint orbit of the AB Pauli labels and
the nonidentity diagonal mediator Paulis. None has AB label in
`{0, 2, 8, 9, 10}` and an off-diagonal mediator label. This verifies both B1
annihilations by Pauli orthogonality. The temporal branches only change signs
within each order, and off-diagonal order blocks vanish at both readouts.
With T equal to the identity, the kernel consists exactly of zero-diagonal
mediator matrices, so linearity gives the full kernel annihilation.
The word B-A-B on active mediator input 00 has Pauli coefficients
`[[1,1/8,0,0],[0,0,0,1/2],[0,0,0,0],[1/2,1/4,0,0]]` in I, X, Y, Z
order on both sites. It has slice rank three and each site is Y-free.
This is an exact computational control for the rank and symmetry criteria.
-/

/-!
## Exact crossed-order mixed rank-one control

Use matter input `diag(3,1)/4 ⊗ diag(2,1)/3` and temporal branches
`D₀ = X ⊗ Z`, `D₁ = Z ⊗ X`. Generate the group with the temporal operator,
a flip F of the order bit, a site-A flip of the pivot bit controlled by A=0,
and a site-B Z on the same pivot controlled by B=0. The two local controls
fail to commute. The order and pivot flips connect all four mediator labels.

The exact support check has 64 permutation actions. For each i ≠ j and every
nonzero entry of either the original matter input or its cross-order temporal
probe `Dᵢ ω Dⱼᴴ`, the two columns land at different mediator labels.
Signs therefore play no role in either B1 annihilation. Every native basis
output is diagonal with slice rank one. The equally weighted mixture of
`D₀ ω D₀ᴴ` and `D₁ ω D₁ᴴ` has slice rank two, and both terms can be prepared
on the same order sector using the temporal operator and its F conjugate.
-/

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1R12TypeIAndR1
