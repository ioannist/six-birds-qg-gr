import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

/-! Full-word reductions for the two component-size branches of strict B2 at rank three. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs (ketBra)
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem swap_kernel (ctx : QuantumContext B) (X : CMatrix (Qubit × B) (Qubit × B)) :
    InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  have hPop (j : Qubit × B) :
      Matrix.trace (compressedEffect ctx.swap.ω.matrix ctx.swap.T j * X) =
      Matrix.trace (compressedEffect ctx.ω.matrix ctx.T j * X) := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
    have hEq : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ X) * ctx.swap.Tᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
      rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
      rfl
    rw [hEq]
    exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
      (fun q => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, j) (q, j))
  simp only [InQuantumShadowKernel, hPop]

private theorem liftA_mem_swap_iff
    (ctx : QuantumContext B) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    localLiftA g ∈ ctx.swap.G ↔ localLiftB g ∈ ctx.G := by
  change swapWholeMatrix (localLiftA g) ∈ ctx.G ↔ _
  rw [← localLiftA_swap]

private theorem equal_diagonal_blocks_of_equatorial (ω : CMatrix Path Path)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 - Y 1 1 = 0) :
    ∀ b₁ b₂ : Qubit, ω (0, b₁) (0, b₂) = ω (1, b₁) (1, b₂) := by
  intro b₁ b₂
  let O : CMatrix Qubit Qubit := Matrix.single b₂ b₁ 1
  have h := (hSlice (sliceA_r3 ω O)).mp ⟨O, rfl⟩
  apply sub_eq_zero.mp
  revert h
  fin_cases b₁ <;> fin_cases b₂ <;> simp [sliceA_r3, O, Matrix.single_apply]

private theorem swapped_word_ppt (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (ρM : CMatrix (Qubit × B) (Qubit × B))
    (hPPT : (Classification.partialTranspose (partialTraceRight
      (localCircuit (word.map LocalLetter.swap) * (ctx.swap.ω.matrix ⊗ₖ ρM) *
        (localCircuit (word.map LocalLetter.swap))ᴴ))).PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let R := partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)
  have hInner : localCircuit (word.map LocalLetter.swap) * (ctx.swap.ω.matrix ⊗ₖ ρM) *
      (localCircuit (word.map LocalLetter.swap))ᴴ =
      swapWholeMatrix (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ) := by
    rw [← localCircuit_swap, swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
    rfl
  rw [hInner] at hPPT
  have hEq : Classification.partialTranspose (partialTraceRight (swapWholeMatrix
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))) =
      (swapPathMatrix (Classification.partialTranspose R))ᵀ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rfl
  rw [hEq] at hPPT
  exact hPPT.transpose.submatrix (Equiv.prodComm Qubit Qubit)

private theorem mem_swapped_word (ctx : QuantumContext B) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∀ l ∈ word.map LocalLetter.swap, l.toMatrix ∈ ctx.swap.G := by
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  have h := hWord l₀ hl₀
  cases l₀ with
  | siteA g =>
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  | siteB g => exact (liftA_mem_swap_iff ctx g).mpr h

open private partialTraceRight_localLiftA_kron_prod from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private theorem one_siteA_product_sum (ctx : QuantumContext B)
    (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localLiftA U * (ctx.ω.matrix ⊗ₖ ρM) * (localLiftA U)ᴴ)) := by
  obtain ⟨n, hn, A, B', hA, hB, hEq⟩ := isPSDProductSum_of_separable ctx.hSep
  refine ⟨n, hn, fun i => partialTraceRight (U * (A i ⊗ₖ ρM) * Uᴴ), B', ?_, hB, ?_⟩
  · intro i
    exact partialTraceRight_posSemidef (((hA i).kronecker hρM).mul_mul_conjTranspose_same U)
  · rw [hEq]
    have hKron : (∑ i, A i ⊗ₖ B' i) ⊗ₖ ρM = ∑ i, (A i ⊗ₖ B' i) ⊗ₖ ρM := by
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    rw [hKron, Matrix.mul_sum, Finset.sum_mul, partialTraceRight_sum]
    exact Finset.sum_congr rfl fun i _ => partialTraceRight_localLiftA_kron_prod U (A i) (B' i) ρM

omit [Nonempty B] in
private theorem factorized_on_B_word (word : List (LocalLetter B))
    (hB : ∀ g, LocalLetter.siteB g ∈ word →
      ∃ (V : CMatrix Qubit Qubit) (S : CMatrix (Qubit × B) (Qubit × B)), g = V ⊗ₖ S) :
    ∃ (V : CMatrix Qubit Qubit) (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localCircuit word =
        (((1 : CMatrix Qubit Qubit) ⊗ₖ V) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
          localLiftA U := by
  induction word with
  | nil =>
    exact ⟨1, 1, by simp [localCircuit, HeadlineShadowGQFTExclusion.localLiftA_one]⟩
  | cons l tail ih =>
    obtain ⟨V, U, hTail⟩ := ih (fun g hg => hB g (List.mem_cons_of_mem _ hg))
    rw [localCircuit, hTail]
    cases l with
    | siteA g =>
      refine ⟨V, U * g, ?_⟩
      change (_ * localLiftA U) * localLiftA g = _
      rw [Matrix.mul_assoc, HeadlineShadowGQFTExclusion.localLiftA_mul]
    | siteB g =>
      obtain ⟨Vg, Sg, rfl⟩ := hB g (List.mem_cons_self ..)
      refine ⟨V * Vg, U * ((1 : CMatrix Qubit Qubit) ⊗ₖ Sg), ?_⟩
      change _ * localLiftB (Vg ⊗ₖ Sg) = _
      have hLift : localLiftB (Vg ⊗ₖ Sg) =
          (((1 : CMatrix Qubit Qubit) ⊗ₖ Vg) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
            localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ Sg) := by
        rw [localLiftB_kronecker, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      let lift (V : CMatrix Qubit Qubit) : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
        ((1 : CMatrix Qubit Qubit) ⊗ₖ V) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
      let E := (1 : CMatrix Qubit Qubit) ⊗ₖ Sg
      change (lift V * localLiftA U) * localLiftB (Vg ⊗ₖ Sg) =
        lift (V * Vg) * localLiftA (U * E)
      change localLiftB (Vg ⊗ₖ Sg) = lift Vg * localLiftA E at hLift
      have hComm : localLiftA U * lift Vg = lift Vg * localLiftA U := localLiftA_comm_siteB U Vg
      have hMul : lift V * lift Vg = lift (V * Vg) := by
        simp only [lift, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hLift]
      calc
        _ = lift V * ((localLiftA U * lift Vg) * localLiftA E) := by simp only [Matrix.mul_assoc]
        _ = (lift V * lift Vg) * (localLiftA U * localLiftA E) := by rw [hComm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hMul, HeadlineShadowGQFTExclusion.localLiftA_mul]

private theorem siteA_siteB_factor_ppt (ctx : QuantumContext B)
    (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (V : CMatrix Qubit Qubit)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    let W := (((1 : CMatrix Qubit Qubit) ⊗ₖ V) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * localLiftA U
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ))).PosSemidef := by
  let V' : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ V
  let Vb : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := V' ⊗ₖ 1
  let X := localLiftA U * (ctx.ω.matrix ⊗ₖ ρM) * (localLiftA U)ᴴ
  have hOut : partialTraceRight (Vb * X * Vbᴴ) = V' * partialTraceRight X * V'ᴴ := by
    dsimp only [Vb]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, partialTraceRight_conj_left]
  dsimp only
  rw [Matrix.conjTranspose_mul]
  change (Classification.partialTranspose (partialTraceRight
    ((Vb * localLiftA U) * (ctx.ω.matrix ⊗ₖ ρM) * ((localLiftA U)ᴴ * Vbᴴ)))).PosSemidef
  have hReassoc : (Vb * localLiftA U) * (ctx.ω.matrix ⊗ₖ ρM) * ((localLiftA U)ᴴ * Vbᴴ) =
      Vb * X * Vbᴴ := by simp only [X, Matrix.mul_assoc]
  rw [hReassoc, hOut]
  exact isPSDProductSum_ppt (isPSDProductSum_conj_local 1 V (one_siteA_product_sum ctx U ρM hρM))

/-- Arbitrary words are PPT when each B letter is a tensor product of a B operation and a mediator
operation. A letters may couple A and the mediator, including G16 gates. -/
theorem r3_full_word_ppt_of_factorized_siteB (ctx : QuantumContext B)
    (word : List (LocalLetter B))
    (hB : ∀ g, LocalLetter.siteB g ∈ word →
      ∃ (V : CMatrix Qubit Qubit) (S : CMatrix (Qubit × B) (Qubit × B)), g = V ⊗ₖ S)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨V, U, hW⟩ := factorized_on_B_word word hB
  rw [hW]
  exact siteA_siteB_factor_ppt ctx U V ρM hρM

/-- The coordinate projector on a set of mediator labels. -/
def mediatorSupportProj (S : Finset (Qubit × B)) : CMatrix (Qubit × B) (Qubit × B) :=
  Matrix.diagonal (fun i => if i ∈ S then 1 else 0)

private abbrev wholeSupportProj (S : Finset (Qubit × B)) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S

private abbrev pureB (U : CMatrix Qubit Qubit) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ U) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))

/-- A word carries a route of mediator supports. On each reached support, the B
letter may use its own B factor and its own mediator matrix. -/
inductive SiteBFactorRoute : List (LocalLetter B) → Finset (Qubit × B) → Prop
  | nil (S) : SiteBFactorRoute [] S
  | siteA (g) (w) (S T)
      (transport : wholeSupportProj T * (localLiftA g * wholeSupportProj S) =
        localLiftA g * wholeSupportProj S)
      (tail : SiteBFactorRoute w T) : SiteBFactorRoute (.siteA g :: w) S
  | siteB (g) (w) (S T)
      (U : CMatrix Qubit Qubit) (F : CMatrix (Qubit × B) (Qubit × B))
      (transport : wholeSupportProj T * (localLiftB g * wholeSupportProj S) =
        localLiftB g * wholeSupportProj S)
      (factor : localLiftB g * wholeSupportProj S = localLiftB (U ⊗ₖ F) * wholeSupportProj S)
      (tail : SiteBFactorRoute w T) : SiteBFactorRoute (.siteB g :: w) S

omit [Fintype B] [Nonempty B] in
private theorem wholeSupportProj_diag (S : Finset (Qubit × B)) :
    wholeSupportProj S = Matrix.diagonal (fun p : Whole (Qubit × B) =>
      if p.2 ∈ S then (1 : ℂ) else 0) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [wholeSupportProj, mediatorSupportProj, Matrix.kroneckerMap_apply, hab, hij]

omit [Nonempty B] in
/-- A monomial B letter with one qubit factor on the source labels extends a route.
The phase at each label is absorbed into the mediator factor. -/
theorem SiteBFactorRoute.siteB_of_uniform_columns
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (w : List (LocalLetter B)) (S T : Finset (Qubit × B))
    (π : (Qubit × B) → (Qubit × B)) (φ : (Qubit × B) → ℂ)
    (U : CMatrix Qubit Qubit)
    (hImage : ∀ i ∈ S, π i ∈ T)
    (hCols : ∀ i ∈ S, ∀ j a b, g (a, j) (b, i) = if j = π i then U a b * φ i else 0)
    (hTail : SiteBFactorRoute w T) :
    SiteBFactorRoute (.siteB g :: w) S := by
  let F : CMatrix (Qubit × B) (Qubit × B) := fun j i => if j = π i then φ i else 0
  apply SiteBFactorRoute.siteB g w S T U F ?_ ?_ hTail
  · rw [wholeSupportProj_diag, wholeSupportProj_diag]
    ext ⟨⟨a, b⟩, j⟩ ⟨⟨a', b'⟩, i⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ S
    · by_cases hj : j = π i
      · subst j
        simp [hi, hImage i hi]
      · simp [hi, HeadlineShadowGQFTExclusion.localLiftB_apply, hCols i hi, hj]
    · simp [hi]
  · rw [wholeSupportProj_diag, localLiftB_kronecker]
    ext ⟨⟨a, b⟩, j⟩ ⟨⟨a', b'⟩, i⟩
    by_cases hi : i ∈ S
    · by_cases hj : j = π i <;>
        simp [Matrix.mul_diagonal, HeadlineShadowGQFTExclusion.localLiftB_apply, hCols i hi,
          Matrix.kroneckerMap_apply, Matrix.one_apply, F, hi, hj]
    · simp [Matrix.mul_diagonal, hi]

omit [Nonempty B] in
/-- Exact transport of a coordinate projector supplies the A step of a factor route. -/
theorem SiteBFactorRoute.siteA_of_projector_transport
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hU : gᴴ * g = 1)
    (w : List (LocalLetter B)) (S T : Finset (Qubit × B))
    (hMove : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T)
    (hTail : SiteBFactorRoute w T) : SiteBFactorRoute (.siteA g :: w) S := by
  let P := (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S
  let Q := (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T
  have hRel : Q * g = g * P := by
    change g * P * gᴴ = Q at hMove
    rw [← hMove, Matrix.mul_assoc (g * P), hU, Matrix.mul_one]
  have hFull : wholeSupportProj T * localLiftA g = localLiftA g * wholeSupportProj S := by
    have e := congrArg localLiftA hRel
    simpa only [P, Q, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      localLiftA_kronecker, Matrix.one_kronecker_one] using e
  apply SiteBFactorRoute.siteA g w S T _ hTail
  rw [← Matrix.mul_assoc, hFull, Matrix.mul_assoc]
  simp only [wholeSupportProj_diag]
  have hId : (Matrix.diagonal (fun p : Whole (Qubit × B) => if p.2 ∈ S then (1 : ℂ) else 0)) *
      (Matrix.diagonal (fun p : Whole (Qubit × B) => if p.2 ∈ S then (1 : ℂ) else 0)) =
      (Matrix.diagonal (fun p : Whole (Qubit × B) => if p.2 ∈ S then (1 : ℂ) else 0)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext z
    by_cases hz : z.2 ∈ S <;> simp [hz]
  rw [hId]


omit [Fintype B] [Nonempty B] in
private theorem localLiftA_support (S : Finset (Qubit × B)) :
    localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S) = wholeSupportProj S := by
  rw [localLiftA_kronecker, Matrix.one_kronecker_one]

omit [Nonempty B] in
private theorem pureB_mul (U V : CMatrix Qubit Qubit) :
    pureB (B := B) U * pureB V = pureB (U * V) := by
  simp only [pureB, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Nonempty B] in
private theorem lifted_B_tensor_factor (U : CMatrix Qubit Qubit)
    (F : CMatrix (Qubit × B) (Qubit × B)) :
    localLiftB (U ⊗ₖ F) = pureB U * localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ F) := by
  rw [localLiftB_kronecker, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

omit [Nonempty B] in
/-- The B factors from a route pass through all later A operations on its initial support. -/
theorem r3_siteB_factor_route_circuit (word : List (LocalLetter B)) (S : Finset (Qubit × B))
    (route : SiteBFactorRoute word S) :
    ∃ (V : CMatrix Qubit Qubit) (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localCircuit word * wholeSupportProj S = pureB V * localLiftA U := by
  induction route with
  | nil S =>
    refine ⟨1, (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S, ?_⟩
    simp only [localCircuit, Matrix.one_mul, localLiftA_support, pureB, Matrix.one_kronecker_one]
  | siteA g w S T ht route ih =>
    obtain ⟨V, U, hW⟩ := ih
    refine ⟨V, U * (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S)), ?_⟩
    change localCircuit w * localLiftA g * wholeSupportProj S = _
    calc
      _ = (localCircuit w * wholeSupportProj T) * (localLiftA g * wholeSupportProj S) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ht]
      _ = _ := by
        rw [hW, ← localLiftA_support S, HeadlineShadowGQFTExclusion.localLiftA_mul,
          Matrix.mul_assoc, HeadlineShadowGQFTExclusion.localLiftA_mul]
  | siteB g w S T V F ht hf route ih =>
    obtain ⟨V', U, hW⟩ := ih
    let A := (1 : CMatrix Qubit Qubit) ⊗ₖ F
    let P := (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S
    refine ⟨V' * V, U * A * P, ?_⟩
    change localCircuit w * localLiftB g * wholeSupportProj S = _
    calc
      _ = (localCircuit w * wholeSupportProj T) * (localLiftB g * wholeSupportProj S) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ht]
      _ = (pureB V' * localLiftA U) * ((pureB V * localLiftA A) * localLiftA P) := by
        rw [hW, hf, lifted_B_tensor_factor, localLiftA_support]
      _ = (pureB V' * (localLiftA U * pureB V)) * (localLiftA A * localLiftA P) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [localLiftA_comm_siteB U V]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (pureB V'), pureB_mul]
        simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul]

/-- Full-word PPT on an initial support with a B factor route. -/
theorem r3_support_ppt_of_siteB_factor_route (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (S : Finset (Qubit × B)) (route : SiteBFactorRoute word S)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ S ∨ j ∉ S → ρ i j = 0) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let P := mediatorSupportProj S
  let W := localCircuit word
  let X := ctx.ω.matrix ⊗ₖ ρ
  have hP : Pᴴ = P := by
    ext i j
    by_cases h : i = j
    · subst j; by_cases hi : i ∈ S <;> simp [P, mediatorSupportProj, Matrix.conjTranspose_apply, hi]
    · simp [P, mediatorSupportProj, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hρP : P * ρ * P = ρ := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [P, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
    · simp [P, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj,
        hSupport i j (Or.inr hj)]
    all_goals simp [P, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj,
      hSupport i j (Or.inl hi)]
  have hX : wholeSupportProj S * X * (wholeSupportProj S)ᴴ = X := by
    change ((1 : CMatrix Path Path) ⊗ₖ P) * (ctx.ω.matrix ⊗ₖ ρ) *
        ((1 : CMatrix Path Path) ⊗ₖ P)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hρP]
  have he : W * X * Wᴴ =
      (W * wholeSupportProj S) * X * (W * wholeSupportProj S)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = W * (wholeSupportProj S * X * (wholeSupportProj S)ᴴ) * Wᴴ := by rw [hX]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨V, U, hW⟩ := r3_siteB_factor_route_circuit word S route
  change (Classification.partialTranspose (partialTraceRight (W * X * Wᴴ))).PosSemidef
  rw [he]
  change (Classification.partialTranspose (partialTraceRight
    ((localCircuit word * wholeSupportProj S) * X * (localCircuit word * wholeSupportProj S)ᴴ))).PosSemidef
  rw [hW]
  exact siteA_siteB_factor_ppt ctx U V ρ hρ

/-- Componentwise factor routes suffice for full-word PPT. The product factor may
be assigned to A on some input components and to B on others. -/
theorem r3_full_word_ppt_of_component_factor_routes (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hRoute : ∀ c : GraphComp H hH,
      SiteBFactorRoute word (compSet H hH c) ∨
        SiteBFactorRoute (word.map LocalLetter.swap) (compSet H hH c))
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let W := localCircuit word
  let f (c : GraphComp H hH) := partialTraceRight
    (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) c ρ) * Wᴴ)
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH)
    (fun _ _ h => H_eq_zero_across_comp H hH h) W (localCircuit_mem_G_of_3B3 ctx word hWord) ρ]
  change (Classification.partialTranspose (∑ c, f c)).PosSemidef
  have hSum : Classification.partialTranspose (∑ c, f c) =
      ∑ c, Classification.partialTranspose (f c) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hSum]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hp hq => hp.add hq) Matrix.PosSemidef.zero
  intro c _
  let ρc := componentBlock (compOf H hH) c ρ
  have hρc := componentBlock_posSemidef (compOf H hH) c ρ hρ
  have hs (i j : Qubit × B) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) :
      ρc i j = 0 := by
    dsimp only [ρc]
    rw [componentBlock_apply]
    apply if_neg
    rintro ⟨hi, hj⟩
    exact h.elim (fun e => e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun e => e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  rcases hRoute c with h | h
  · exact r3_support_ppt_of_siteB_factor_route ctx word _ h ρc hρc hs
  · exact swapped_word_ppt ctx word ρc
      (r3_support_ppt_of_siteB_factor_route ctx.swap (word.map LocalLetter.swap) _ h ρc hρc hs)


section SpectralReadout

variable {M : Type*} [Fintype M] [DecidableEq M]

private def weightedBusEffect (ω : CMatrix Path Path) (Y : CMatrix (Whole M) (Whole M)) :
    CMatrix M M :=
  fun i j => ∑ p : Path, ∑ q : Path, ω p q * Y (q, i) (p, j)

omit [DecidableEq M] in
private theorem weightedBusEffect_mul_left (ω : CMatrix Path Path)
    (Y : CMatrix (Whole M) (Whole M)) (K : CMatrix M M) :
    weightedBusEffect ω (((1 : CMatrix Path Path) ⊗ₖ K) * Y) =
      K * weightedBusEffect ω Y := by
  ext i j
  have hm (p q : Path) : (((1 : CMatrix Path Path) ⊗ₖ K) * Y) (q, i) (p, j) =
      ∑ k : M, K i k * Y (q, k) (p, j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
    · simp [Matrix.kroneckerMap_apply]
    · intro r _ hr
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr)]
    · simp
  rw [Matrix.mul_apply]
  simp only [weightedBusEffect, hm, Finset.mul_sum]
  calc
    _ = ∑ p : Path, ∑ k : M, ∑ q : Path, ω p q * (K i k * Y (q, k) (p, j)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => by ring

omit [DecidableEq M] in
private theorem weightedBusEffect_mul_right (ω : CMatrix Path Path)
    (Y : CMatrix (Whole M) (Whole M)) (K : CMatrix M M) :
    weightedBusEffect ω (Y * ((1 : CMatrix Path Path) ⊗ₖ K)) =
      weightedBusEffect ω Y * K := by
  ext i j
  have hm (p q : Path) : (Y * ((1 : CMatrix Path Path) ⊗ₖ K)) (q, i) (p, j) =
      ∑ k : M, Y (q, i) (p, k) * K k j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · simp [Matrix.kroneckerMap_apply]
    · intro r _ hr
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
    · simp
  rw [Matrix.mul_apply]
  simp only [weightedBusEffect, hm, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ p : Path, ∑ k : M, ∑ q : Path, ω p q * (Y (q, i) (p, k) * K k j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => by ring

omit [Fintype M] [DecidableEq M] in
private theorem weightedBusEffect_neg (ω : CMatrix Path Path) (Y : CMatrix (Whole M) (Whole M)) :
    weightedBusEffect ω (-Y) = -weightedBusEffect ω Y := by
  ext i j
  simp [weightedBusEffect, Finset.sum_neg_distrib]

omit [DecidableEq M] in
private theorem weightedBusEffect_trace (ω : CMatrix Path Path)
    (Y : CMatrix (Whole M) (Whole M)) (X : CMatrix M M) :
    Matrix.trace (weightedBusEffect ω Y * X) = Matrix.trace (Y * (ω ⊗ₖ X)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, weightedBusEffect,
    Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun x : Whole M =>
    Y _ x * (ω x.1 _ * X x.2 _))]
  calc
    _ = ∑ i : M, ∑ j : M, ∑ q : Path, ∑ p : Path,
        ω p q * Y (q, i) (p, j) * X j i := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i : M, ∑ q : Path, ∑ p : Path, ∑ j : M,
        Y (q, i) (p, j) * (ω p q * X j i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := Finset.sum_comm

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private theorem trace_weighted_word_observable (ω : CMatrix Path Path)
    (F : CMatrix (Whole M) (Whole M)) (O : CMatrix Path Path) (ρ : CMatrix M M) :
    Matrix.trace (weightedBusEffect ω (Fᴴ * (O ⊗ₖ (1 : CMatrix M M)) * F) * ρ) =
      Matrix.trace (O * partialTraceRight (F * (ω ⊗ₖ ρ) * Fᴴ)) := by
  rw [weightedBusEffect_trace, trace_mul_partialTraceRight]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Fᴴ]
  simp only [Matrix.mul_assoc]

private theorem shadow_opposite_eigenspaces_zero (P K C : CMatrix M M) (d : M → ℂ) (t : ℂ)
    (hC : C = Matrix.diagonal d + t • K)
    (hKdiag : ∀ i, K i i = 0) (hKsq : K * K = P)
    (i₀ : M) (hi₀ : P i₀ i₀ = 1)
    (hSum : K * C + C * K = 0)
    (hOneSide : K * C = C ∨ K * C = -C) :
    C = 0 := by
  have h0 := congrFun (congrFun hSum i₀) i₀
  simp only [hC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hKsq,
    Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hKdiag, zero_mul, mul_zero,
    zero_add, Matrix.smul_apply, smul_eq_mul, hi₀, mul_one, Matrix.zero_apply] at h0
  have ht : t = 0 := by linear_combination h0 / 2
  have hd : d = 0 := by
    funext i
    rcases hOneSide with he | he <;>
      have hh := congrFun (congrFun he i) i <;>
      simpa [hC, ht, Matrix.mul_diagonal, hKdiag] using hh.symm
  simp [hC, ht, hd]

private theorem diag_pauliZ_tensor_one {M' : Type*} [DecidableEq M'] :
    pauliZ ⊗ₖ (1 : CMatrix M' M') =
      Matrix.diagonal (fun p : Qubit × M' => pauliZ p.1 p.1) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;>
    simp [pauliZ, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]

private theorem pauliZ_matter_single (b₁ b₂ : Qubit) :
    let Z := pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)
    let O : CMatrix Path Path := Matrix.single (1, b₂) (0, b₁) (1 : ℂ)
    Z * O = -O ∧ O * Z = O := by
  dsimp only
  rw [diag_pauliZ_tensor_one]
  constructor <;> ext p q <;> simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    by_cases hp : p = (1, b₂) <;> by_cases hq : q = (0, b₁) <;>
    simp [eq_comm, hp, hq, pauliZ]

private theorem monomial_liftB_effect_column
    (h : CMatrix (Qubit × M) (Qubit × M)) (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (Y : CMatrix (Whole M) (Whole M)) (O : CMatrix Qubit Qubit) (K : CMatrix M M)
    (i j : M)
    (hY : ∀ a b a' b' (k : M), Y ((a, b), k) ((a', b'), π j) =
      (1 : CMatrix Qubit Qubit) a a' * O b b' * K k (π j)) :
    ∀ a b a' b', ((localLiftB h)ᴴ * Y * localLiftB h) ((a, b), i) ((a', b'), j) =
      (1 : CMatrix Qubit Qubit) a a' * ((U i)ᴴ * O * U j) b b' * K (π i) (π j) := by
  let L := localLiftB h
  have hEntry (r s r' s' : Qubit) (k k' : M) :
      L ((r, s), k) ((r', s'), k') = if r = r' ∧ k = π k' then U k' s s' else 0 := by
    by_cases hr : r = r' <;> by_cases hk : k = π k' <;>
      simp [L, HeadlineShadowGQFTExclusion.localLiftB_apply, hh, hr, hk]
  intro a b a' b'
  have hR (p : Path) (k : M) :
      (Y * L) (p, k) ((a', b'), j) = ∑ q : Qubit,
        Y (p, k) ((a', q), π j) * U j q b' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (r s : Qubit) :
        ∑ m, Y (p, k) ((r, s), m) * L ((r, s), m) ((a', b'), j) =
        if r = a' then Y (p, k) ((r, s), π j) * U j s b' else 0 := by
      by_cases hr : r = a'
      · rw [if_pos hr, Finset.sum_eq_single (π j)]
        · simp [hEntry, hr]
        · intro m _ hm; simp [hEntry, hm]
        · simp
      · simp [hEntry, hr]
    simp_rw [Fintype.sum_prod_type, hIn]
    rw [Finset.sum_eq_single a']
    · simp
    · intro r _ hr; simp [hr]
    · simp
  change (Lᴴ * Y * L) ((a, b), i) ((a', b'), j) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hIn (r s : Qubit) :
      ∑ m, Lᴴ ((a, b), i) ((r, s), m) * (Y * L) ((r, s), m) ((a', b'), j) =
      if r = a then star (U i s b) * (Y * L) ((r, s), π i) ((a', b'), j) else 0 := by
    by_cases hr : r = a
    · rw [if_pos hr, Finset.sum_eq_single (π i)]
      · simp [Matrix.conjTranspose_apply, hEntry, hr]
      · intro m _ hm; simp [Matrix.conjTranspose_apply, hEntry, hm]
      · simp
    · simp [Matrix.conjTranspose_apply, hEntry, hr]
  simp_rw [Fintype.sum_prod_type, hIn]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, hR, hY, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · intro r _ hr; simp [hr]
  · simp

end SpectralReadout

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

/-- A shadow-admitted word that transports the mediator sign of a component to the A qubit
has classical-on-A output for every PSD input supported on that component. -/
theorem r3_component_sign_transport_ppt
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (I : Finset (Qubit × B)) (hI : I.Nonempty)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (κ : ℂ) (hκ : κ ≠ 0)
    (K : CMatrix (Qubit × B) (Qubit × B)) (hKh : K.IsHermitian)
    (hKSq : K * K = Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0))
    (hK : K = κ • (Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0) * H *
      Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)))
    (hTransport : ((pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) *
        (W * ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0))) =
      W * ((1 : CMatrix Path Path) ⊗ₖ K))
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, i ∉ I ∨ j ∉ I → ρ i j = 0) :
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let M := Qubit × B
  let P : CMatrix M M := Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)
  let P' : CMatrix (Whole M) (Whole M) := (1 : CMatrix Path Path) ⊗ₖ P
  let K' : CMatrix (Whole M) (Whole M) := (1 : CMatrix Path Path) ⊗ₖ K
  let Z : CMatrix Path Path := pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)
  let Z' : CMatrix (Whole M) (Whole M) := Z ⊗ₖ (1 : CMatrix M M)
  let F := W * P'
  have hP : Pᴴ = P := by
    ext i j
    by_cases h : i = j
    · subst j; by_cases hi : i ∈ I <;> simp [P, Matrix.conjTranspose_apply, hi]
    · simp [P, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hP' : P'ᴴ = P' := by simp [P', Matrix.conjTranspose_kronecker, hP]
  have hKP : P * K = K := by
    rw [hK, Matrix.mul_smul]
    ext i j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [P, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  have hZ : Z'ᴴ = Z' := by simp [Z', Z, Matrix.conjTranspose_kronecker, pauliZ_herm.eq]
  have hF : Z' * F = F * K' := by
    change Z' * F = W * K' at hTransport
    rw [hTransport]
    dsimp only [F, K', P']
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hKP]
  have hF' : K' * Fᴴ = Fᴴ * Z' := by
    have hf := congrArg Matrix.conjTranspose hF
    have hKK : K'ᴴ = K' := by simp [K', Matrix.conjTranspose_kronecker, hKh.eq]
    simpa only [Matrix.conjTranspose_mul, hZ, hKK] using hf.symm
  have hPinch : P * ρ * P = ρ := by
    ext i j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
    · simp [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hSupport i j (Or.inr hj)]
    all_goals simp [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj, hSupport i j (Or.inl hi)]
  have hChange : F * (ctx.ω.matrix ⊗ₖ ρ) * Fᴴ =
      W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ := by
    dsimp only [F]
    rw [Matrix.conjTranspose_mul, hP']
    calc
      _ = W * (P' * (ctx.ω.matrix ⊗ₖ ρ) * P') * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        dsimp only [P']
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, hPinch]
  rw [← hChange]
  let R := partialTraceRight (F * (ctx.ω.matrix ⊗ₖ ρ) * Fᴴ)
  have hR : R.PosSemidef := partialTraceRight_posSemidef
    ((ctx.ω.positive.kronecker hρ).mul_mul_conjTranspose_same F)
  apply isPSDProductSum_ppt
  apply isPSDProductSum_of_posSemidef_diagA R hR
  have hZero (b₁ b₂ : Qubit) : R (0, b₁) (1, b₂) = 0 := by
    let O : CMatrix Path Path := Matrix.single (1, b₂) (0, b₁) (1 : ℂ)
    let O' : CMatrix (Whole M) (Whole M) := O ⊗ₖ (1 : CMatrix M M)
    let Y := Fᴴ * O' * F
    let C := weightedBusEffect ctx.ω.matrix Y
    have hLeft : Z' * O' = -O' := by
      dsimp only [Z', O']
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (pauliZ_matter_single b₁ b₂).1]
      ext p q
      simp [O, Matrix.kroneckerMap_apply]
    have hRight : O' * Z' = O' := by
      dsimp only [Z', O']
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (pauliZ_matter_single b₁ b₂).2]
    have hKY : K' * Y = -Y := by
      calc
        _ = Fᴴ * (Z' * O') * F := by
          simp only [Y, ← Matrix.mul_assoc, hF']
        _ = _ := by rw [hLeft, Matrix.mul_neg, Matrix.neg_mul]
    have hYK : Y * K' = Y := by
      calc
        _ = Fᴴ * (O' * Z') * F := by simp only [Y, Matrix.mul_assoc, ← hF]
        _ = _ := by rw [hRight]
    have hKC : K * C = -C := by
      simp only [K', ← weightedBusEffect_mul_left, hKY, weightedBusEffect_neg, C]
    have hCK : C * K = C := by
      simp only [K', ← weightedBusEffect_mul_right, hYK, C]
    have hBoth : K * C + C * K = 0 := by rw [hKC, hCK, neg_add_cancel]
    have hY : Y = P' * (Wᴴ * O' * W) * P' := by
      simp only [Y, F, Matrix.conjTranspose_mul, hP', Matrix.mul_assoc]
    obtain ⟨d, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O
    change weightedBusEffect ctx.ω.matrix (Wᴴ * O' * W) = Matrix.diagonal d + t • H at ht
    have hC : C = Matrix.diagonal (fun i => if i ∈ I then d i else 0) + (t / κ) • K := by
      dsimp only [C]
      rw [hY]
      dsimp only [P']
      rw [weightedBusEffect_mul_right, weightedBusEffect_mul_left, ht,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hK, smul_smul,
        div_mul_cancel₀ _ hκ]
      congr 1
      ext i j
      by_cases he : i = j
      · subst j; by_cases hi : i ∈ I <;> simp [P, Matrix.mul_diagonal, hi]
      · simp [P, Matrix.mul_diagonal, he]
    obtain ⟨i₀, hi₀⟩ := hI
    have hCzero := shadow_opposite_eigenspaces_zero P K C _ _ hC
      (fun i => by rw [hK]; simp [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hDiag])
      hKSq i₀ (by simp [P, hi₀]) hBoth (Or.inr hKC)
    have htR := trace_weighted_word_observable ctx.ω.matrix F O ρ
    change Matrix.trace (C * ρ) = Matrix.trace (O * R) at htR
    rw [hCzero, Matrix.zero_mul, Matrix.trace_zero] at htR
    dsimp only [O] at htR
    rw [Matrix.trace_single_mul, one_smul] at htR
    simpa using htR.symm
  intro a₁ a₂ b₁ b₂ hne
  fin_cases a₁ <;> fin_cases a₂
  · exact (hne rfl).elim
  · exact hZero b₁ b₂
  · have h := congrFun (congrFun hR.isHermitian.eq (1, b₁)) (0, b₂)
    simpa [Matrix.conjTranspose_apply, hZero] using h.symm
  · exact (hne rfl).elim


private def signedBEffect (ctx : QuantumContext B)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (O : CMatrix Qubit Qubit) : CMatrix (Qubit × B) (Qubit × B) :=
  let W := localLiftA g * localLiftB h
  weightedBusEffect ctx.ω.matrix
    (Wᴴ * ((pauliZ ⊗ₖ O) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * W)

private theorem signedBEffect_laws
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (I : Finset (Qubit × B))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (K : CMatrix (Qubit × B) (Qubit × B))
    (hSign : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K) :
    (∀ (O : CMatrix Qubit Qubit) (i j : Qubit × B), π j ∈ I →
      signedBEffect ctx g h O i j =
        (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          ((1 : CMatrix Qubit Qubit) q.1 p.1 * ((U i)ᴴ * O * U j) q.2 p.2)) * K (π i) (π j)) ∧
    (∀ O : CMatrix Qubit Qubit,
      ∃ t : ℂ, ∀ i j : Qubit × B, i ≠ j → signedBEffect ctx g h O i j = t * H i j) := by
  let M := Qubit × B
  let G := localLiftA g
  let L := localLiftB h
  let W := G * L
  let P : CMatrix M M := Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)
  let P' : CMatrix (Whole M) (Whole M) := (1 : CMatrix Path Path) ⊗ₖ P
  let Z : CMatrix (Whole M) (Whole M) :=
    (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)
  have hSignFull : Gᴴ * Z * G * P' = (1 : CMatrix Path Path) ⊗ₖ K := by
    have h := congrArg localLiftA hSign
    simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker,
      Matrix.one_kronecker_one] at h
    simpa only [G, Z, P', P, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using h
  let F := signedBEffect ctx g h
  have hRead (O : CMatrix Qubit Qubit) (i j : M) (hj : π j ∈ I) :
      F O i j = (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        ((1 : CMatrix Qubit Qubit) q.1 p.1 * ((U i)ᴴ * O * U j) q.2 p.2)) * K (π i) (π j) := by
    let Y := Gᴴ * ((pauliZ ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * G
    let UBO : CMatrix (Whole M) (Whole M) :=
      ((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)
    have hFac : (pauliZ ⊗ₖ O) ⊗ₖ (1 : CMatrix M M) = UBO * Z := by
      simp only [UBO, Z, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hComm : Gᴴ * UBO = UBO * Gᴴ := by
      dsimp only [G]
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact localLiftA_comm_siteB gᴴ O
    have hYmul : Y * P' = ((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ K := by
      calc
        _ = (Gᴴ * UBO) * Z * G * P' := by simp only [Y, hFac, Matrix.mul_assoc]
        _ = UBO * (Gᴴ * Z * G * P') := by rw [hComm]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hSignFull]; simp only [UBO, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hYcol (a b a' b' : Qubit) (k : M) :
        Y ((a, b), k) ((a', b'), π j) =
          (1 : CMatrix Qubit Qubit) a a' * O b b' * K k (π j) := by
      have hD : P' = Matrix.diagonal (fun z : Whole M => if z.2 ∈ I then (1 : ℂ) else 0) := by
        ext ⟨p, u⟩ ⟨q, v⟩
        by_cases hp : p = q <;> by_cases hm : u = v <;>
          simp [P', P, Matrix.kroneckerMap_apply, hp, hm]
      have h := congrFun (congrFun hYmul ((a, b), k)) ((a', b'), π j)
      rw [hD, Matrix.mul_diagonal] at h
      simpa [hj, Matrix.kroneckerMap_apply] using h
    have hObs : Wᴴ * ((pauliZ ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W = Lᴴ * Y * L := by
      simp only [W, Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change weightedBusEffect ctx.ω.matrix
      (Wᴴ * ((pauliZ ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) i j = _
    rw [hObs]
    simp only [weightedBusEffect, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rcases p with ⟨a', b'⟩
    rcases q with ⟨a, b⟩
    dsimp only [L]
    rw [monomial_liftB_effect_column h π U hh Y O K i j hYcol]
    ring
  have hCoeff (O : CMatrix Qubit Qubit) :
      ∃ t : ℂ, ∀ i j : M, i ≠ j → F O i j = t * H i j := by
    obtain ⟨d, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W
      (ctx.hG_mul _ hg _ hhG) (pauliZ ⊗ₖ O)
    refine ⟨t, fun i j hij => ?_⟩
    have he := congrFun (congrFun ht i) j
    simpa [F, signedBEffect, W, G, L, weightedBusEffect, Matrix.diagonal_apply, hij] using he
  exact ⟨hRead, hCoeff⟩


/-- If two qubit unitaries give identical off-diagonal Heisenberg readouts for
every observable, they differ by a nonzero phase scalar. -/
theorem r3_projective_unitary_of_offdiag_readouts
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hOff : ∀ (O : CMatrix Qubit Qubit) (a b : Qubit), a ≠ b →
      (Uᴴ * O * U) a b = (Vᴴ * O * V) a b) :
    ∃ z : ℂ, z ≠ 0 ∧ U = z • V := by
  have hVr := mul_eq_one_comm.mp hV
  have hE (a b : Qubit) (hab : a ≠ b) :
      U * Matrix.single a b (1 : ℂ) * Uᴴ = V * Matrix.single a b (1 : ℂ) * Vᴴ := by
    apply sub_eq_zero.mp
    apply eq_zero_of_trace_mul_eq_zero
    intro O
    let E : CMatrix Qubit Qubit := Matrix.single a b (1 : ℂ)
    have ht (W : CMatrix Qubit Qubit) :
        Matrix.trace ((W * E * Wᴴ) * O) = (Wᴴ * O * W) b a := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm W]
      rw [Matrix.mul_assoc E]
      dsimp only [E]
      rw [Matrix.trace_single_mul, one_smul]
    change Matrix.trace ((U * E * Uᴴ - V * E * Vᴴ) * O) = 0
    rw [Matrix.sub_mul, Matrix.trace_sub, ht, ht, hOff O b a hab.symm, sub_self]
  let W := Vᴴ * U
  have hComm (a b : Qubit) (hab : a ≠ b) :
      W * Matrix.single a b (1 : ℂ) = Matrix.single a b (1 : ℂ) * W := by
    let E : CMatrix Qubit Qubit := Matrix.single a b (1 : ℂ)
    have h := congrArg (fun X => Vᴴ * X * U) (hE a b hab)
    change Vᴴ * (U * E * Uᴴ) * U = Vᴴ * (V * E * Vᴴ) * U at h
    simp only [Matrix.mul_assoc] at h
    rw [hU, Matrix.mul_one,
      ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul] at h
    simpa only [W, Matrix.mul_assoc] using h
  have h01 := hComm 0 1 (by decide)
  have h10 := hComm 1 0 (by decide)
  have e₁ := congrFun (congrFun h01 1) 1
  have e₂ := congrFun (congrFun h10 0) 0
  have e₃ := congrFun (congrFun h01 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e₁ e₂ e₃
  let z := W 0 0
  have he : W = z • (1 : CMatrix Qubit Qubit) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [z, e₁, e₂, ← e₃]
  have hEq : U = z • V := by
    calc
      _ = V * W := by simp only [W, ← Matrix.mul_assoc, hVr, Matrix.one_mul]
      _ = _ := by rw [he, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨z, ?_, hEq⟩
  intro hz
  rw [hz, zero_smul] at hEq
  rw [hEq, Matrix.conjTranspose_zero, Matrix.zero_mul] at hU
  exact zero_ne_one hU


private theorem weightedB_trace (ctx : QuantumContext B) (A : CMatrix Qubit Qubit) :
    (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
      ((1 : CMatrix Qubit Qubit) q.1 p.1 * A q.2 p.2)) =
    Matrix.trace (reducedA_r3 ctx.swap.ω.matrix * A) := by
  have hInner (a b : Qubit) :
      (∑ q : Path, ctx.ω.matrix (a, b) q * ((1 : CMatrix Qubit Qubit) q.1 a * A q.2 b)) =
      ∑ d : Qubit, ctx.ω.matrix (a, b) (a, d) * A d b := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro z _ hza; simp [Matrix.one_apply_ne hza]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [hInner]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedA_r3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  rfl

/-- A signed A probe imposes one weighted B matrix law across all pairs in the selected
support. The two compared edges may lie in distinct components of that support. -/
theorem r3_sign_monomial_siteB_edge_balance
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (I : Finset (Qubit × B))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (K : CMatrix (Qubit × B) (Qubit × B))
    (hSign : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K)
    (i j k l : Qubit × B) (hij : i ≠ j) (hkl : k ≠ l) (hj : π j ∈ I) (hl : π l ∈ I) :
    let σ := reducedA_r3 ctx.swap.ω.matrix
    (H k l * K (π i) (π j)) • (U j * σ * (U i)ᴴ) =
      (H i j * K (π k) (π l)) • (U l * σ * (U k)ᴴ) := by
  let σ := reducedA_r3 ctx.swap.ω.matrix
  let L := (H k l * K (π i) (π j)) • (U j * σ * (U i)ᴴ)
  let R := (H i j * K (π k) (π l)) • (U l * σ * (U k)ᴴ)
  obtain ⟨hRead, hCoeff⟩ := signedBEffect_laws ctx H hDiag hNe hKern I g h hg hhG π U hh K hSign
  change L = R
  apply sub_eq_zero.mp
  apply eq_zero_of_trace_mul_eq_zero
  intro O
  have hEntry (a b : Qubit × B) (hb : π b ∈ I) :
      signedBEffect ctx g h O a b =
        Matrix.trace ((U b * σ * (U a)ᴴ) * O) * K (π a) (π b) := by
    rw [hRead O a b hb, weightedB_trace]
    congr 1
    change Matrix.trace (σ * ((U a)ᴴ * O * U b)) =
      Matrix.trace ((U b * σ * (U a)ᴴ) * O)
    rw [← Matrix.mul_assoc σ, ← Matrix.mul_assoc σ, Matrix.trace_mul_comm _ (U b)]
    simp only [Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := hCoeff O
  have e₁ := (hEntry i j hj).symm.trans (ht i j hij)
  have e₂ := (hEntry k l hl).symm.trans (ht k l hkl)
  simp only [L, R, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linear_combination H k l * e₁ - H i j * e₂

/-- At the two ends of a length-two path, nonzero signed edge weights force the
monomial B actions to agree up to a scalar. -/
theorem r3_sign_monomial_siteB_same_neighbor_projective
    (ctx : QuantumContext B)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (I : Finset (Qubit × B))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (K : CMatrix (Qubit × B) (Qubit × B))
    (hSign : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K)
    (i j k : Qubit × B) (hij : H i j ≠ 0) (hkj : H k j ≠ 0) (hj : π j ∈ I)
    (hu : (U j)ᴴ * U j = 1)
    (hki : K (π i) (π j) ≠ 0) (hkk : K (π k) (π j) ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ U i = z • U k := by
  let σ := reducedA_r3 ctx.swap.ω.matrix
  let a := H k j * K (π i) (π j)
  let b := H i j * K (π k) (π j)
  have ha : a ≠ 0 := mul_ne_zero hkj hki
  have hb : b ≠ 0 := mul_ne_zero hij hkk
  have e := r3_sign_monomial_siteB_edge_balance ctx H hDiag hNe hKern I g h hg hhG π U hh K hSign
    i j k j (fun he => hij (he ▸ hDiag i)) (fun he => hkj (he ▸ hDiag k)) hj hj
  change a • (U j * σ * (U i)ᴴ) = b • (U j * σ * (U k)ᴴ) at e
  rw [← Matrix.mul_smul, ← Matrix.mul_smul] at e
  have hCanc : σ * (a • (U i)ᴴ) = σ * (b • (U k)ᴴ) := by
    have he := congrArg ((U j)ᴴ * ·) e
    simpa only [← Matrix.mul_assoc, hu, Matrix.one_mul] using he
  have hσ : IsUnit σ := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    by_contra he
    have hn : x - y ≠ 0 := fun h => he (sub_eq_zero.mp h)
    have h0 : σ.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hr (x - y) hn
    change 0 < (star (x - y) ⬝ᵥ σ.mulVec (x - y)).re at hp
    simp [h0] at hp
  have hSc := congrArg (a⁻¹ • ·) (hσ.mul_left_cancel hCanc)
  simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at hSc
  refine ⟨star (a⁻¹ * b), star_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb), ?_⟩
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hSc

/-- A signed support in which every two distinct labels have a common signed neighbor
forces a single B factor for a monomial gate on its full preimage. -/
theorem r3_sign_monomial_siteB_uniform_of_common_neighbors
    (ctx : QuantumContext B)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (I : Finset (Qubit × B)) (hI : I.Nonempty)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (K : CMatrix (Qubit × B) (Qubit × B)) (hKDiag : ∀ i, K i i = 0)
    (hSign : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj I) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K)
    (hNeighbors : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ z ∈ I, K x z ≠ 0 ∧ K y z ≠ 0) :
    ∃ (U₀ : CMatrix Qubit Qubit) (phase : (Qubit × B) → ℂ), U₀ᴴ * U₀ = 1 ∧
      ∀ i, π i ∈ I → phase i ≠ 0 ∧ U i = phase i • U₀ := by
  obtain ⟨x₀, hx₀⟩ := hI
  let i₀ := π.symm x₀
  have hi₀ : π i₀ ∈ I := by simpa [i₀] using hx₀
  obtain ⟨hRead, hCoeff⟩ := signedBEffect_laws ctx H hDiag hNe hKern I g h hg hhG π U hh K hSign
  have hEdge (i j : Qubit × B) (hj : π j ∈ I) (hij : K (π i) (π j) ≠ 0) : H i j ≠ 0 := by
    have hne : i ≠ j := fun e => hij (e ▸ hKDiag (π i))
    let O := U i * (U j)ᴴ
    have hId : (U i)ᴴ * O * U j = 1 := by
      rw [show O = U i * (U j)ᴴ from rfl, ← Matrix.mul_assoc (U i)ᴴ, hU, Matrix.one_mul, hU]
    have hTrace := reducedA_r3_trace_one ctx.swap.ω
    obtain ⟨t, ht⟩ := hCoeff O
    have e := ht i j hne
    rw [hRead O i j hj, weightedB_trace, hId, Matrix.mul_one, hTrace, one_mul] at e
    exact fun hzero => hij (by simpa [hzero] using e)
  have hProj (i : Qubit × B) (hi : π i ∈ I) : ∃ z : ℂ, z ≠ 0 ∧ U i = z • U i₀ := by
    by_cases he : i = i₀
    · exact ⟨1, one_ne_zero, by rw [he, one_smul]⟩
    obtain ⟨z, hz, hK₁, hK₂⟩ := hNeighbors (π i) hi (π i₀) hi₀
      (fun e => he (π.injective e))
    let j := π.symm z
    have hj : π j ∈ I := by simpa [j] using hz
    have h₁ : K (π i) (π j) ≠ 0 := by simpa [j] using hK₁
    have h₂ : K (π i₀) (π j) ≠ 0 := by simpa [j] using hK₂
    exact r3_sign_monomial_siteB_same_neighbor_projective ctx hr H hDiag hNe hKern
      I g h hg hhG π U hh K hSign i j i₀ (hEdge i j hj h₁) (hEdge i₀ j hj h₂) hj (hU j) h₁ h₂
  classical
  let phase (i : Qubit × B) : ℂ := if hi : π i ∈ I then (hProj i hi).choose else 1
  exact ⟨U i₀, phase, hU i₀, fun i hi => by simpa only [phase, dif_pos hi] using (hProj i hi).choose_spec⟩

/-- A mediator-permuting B letter pulls a component carrying an A sign observable back to a
whole connected component. Joint A–B observables detect each edge independently. -/
theorem r3_sign_component_preimage_of_monomial_siteB
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (hc : 2 ≤ (compSet H hH c).card)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (κ : ℂ) (hκ : κ ≠ 0)
    (hSign : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ componentProj (compOf H hH) c) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ
        (κ • (componentProj (compOf H hH) c * H * componentProj (compOf H hH) c))) :
    ∃ c' : GraphComp H hH, ∀ i, compOf H hH (π i) = c ↔ compOf H hH i = c' := by
  let M := Qubit × B
  let P := componentProj (compOf H hH) c
  let K := κ • (P * H * P)
  have hSign' : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal (fun i => if i ∈ compSet H hH c then (1 : ℂ) else 0)) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ K := by
    simpa [compSet, componentProj, K, P] using hSign
  obtain ⟨hRead', hCoeff⟩ := signedBEffect_laws ctx H hDiag hNe hKern (compSet H hH c)
    g h hg hhG π U hh K hSign'
  have hRead (O : CMatrix Qubit Qubit) (i j : M) (hj : compOf H hH (π j) = c) :
      signedBEffect ctx g h O i j = (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        ((1 : CMatrix Qubit Qubit) q.1 p.1 * ((U i)ᴴ * O * U j) q.2 p.2)) * K (π i) (π j) :=
    hRead' O i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hRecover (i j : M) (hi : compOf H hH (π i) = c) (hj : compOf H hH (π j) = c) :
      signedBEffect ctx g h (U i * (U j)ᴴ) i j = κ * H (π i) (π j) := by
    rw [hRead _ i j hj]
    have hId : (U i)ᴴ * (U i * (U j)ᴴ) * U j = 1 := by
      rw [← Matrix.mul_assoc (U i)ᴴ, hU, Matrix.one_mul, hU]
    rw [hId]
    have hSum : ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        ((1 : CMatrix Qubit Qubit) q.1 p.1 * (1 : CMatrix Qubit Qubit) q.2 p.2) = 1 := by
      have hId' (p q : Path) :
          (1 : CMatrix Qubit Qubit) q.1 p.1 * (1 : CMatrix Qubit Qubit) q.2 p.2 =
            (1 : CMatrix Path Path) q p := by
        have he := congrFun (congrFun (Matrix.one_kronecker_one
          (m := Qubit) (n := Qubit) (α := ℂ)) q) p
        exact he
      simp_rw [hId']
      have hInner (p : Path) : ∑ q : Path, ctx.ω.matrix p q * (1 : CMatrix Path Path) q p =
          ctx.ω.matrix p p := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [Matrix.one_apply_ne hq]
        · simp
      simp_rw [hInner]
      exact ctx.ω.trace_one
    simp [hSum, K, P, componentProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  have hEdge (i j : M) (hi : compOf H hH (π i) = c) (hj : compOf H hH (π j) = c)
      (hne : π i ≠ π j) (hHne : H (π i) (π j) ≠ 0) : H i j ≠ 0 := by
    obtain ⟨t, ht⟩ := hCoeff (U i * (U j)ᴴ)
    have he := ht i j (fun h => hne (congrArg π h))
    rw [hRecover i j hi hj] at he
    exact fun h => mul_ne_zero hκ hHne (by simpa [h] using he)
  have hc' : 2 ≤ Fintype.card {i : M // compOf H hH i = c} := by
    simpa [compSet, Fintype.card_subtype] using hc
  obtain ⟨a, b, hab, hHab⟩ := restrictH_exists_offdiag_ne_zero H hH c hc'
  let i₀ := π.symm a.1
  let j₀ := π.symm b.1
  have hi₀ : compOf H hH (π i₀) = c := by simpa [i₀] using a.2
  have hj₀ : compOf H hH (π j₀) = c := by simpa [j₀] using b.2
  have hne₀ : i₀ ≠ j₀ := by
    intro he
    apply hab
    exact Subtype.ext (by simpa [i₀, j₀] using congrArg π he)
  obtain ⟨t, ht⟩ := hCoeff (U i₀ * (U j₀)ᴴ)
  have ht₀ : t ≠ 0 := by
    intro h
    have hEq := ht i₀ j₀ hne₀
    rw [hRecover i₀ j₀ hi₀ hj₀, h, zero_mul] at hEq
    exact mul_ne_zero hκ hHab (by simpa [i₀, j₀, restrictToComp] using hEq)
  have hClosed (i j : M) (hj : compOf H hH (π j) = c) (he : H i j ≠ 0) :
      compOf H hH (π i) = c := by
    by_contra hi
    have hh := ht i j (fun hij => hi (hij ▸ hj))
    rw [hRead _ i j hj] at hh
    have hk : K (π i) (π j) = 0 := by
      simp [K, P, componentProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi]
    exact mul_ne_zero ht₀ he (by simpa [hk] using hh.symm)
  refine ⟨compOf H hH i₀, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    have hPath := restrictH_isConnectedGraph H hH c ⟨π i, hi⟩ a
    have hLift (x y : {k : M // compOf H hH k = c})
        (hxy : Relation.ReflTransGen (fun (x y : {k : M // compOf H hH k = c}) =>
          x ≠ y ∧ restrictH H hH c x y ≠ 0) x y) :
        graphReach H (π.symm x.1) (π.symm y.1) := by
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail z y _ he ih =>
        refine Relation.ReflTransGen.tail ih ⟨?_, ?_⟩
        · intro hh'
          exact he.1 (Subtype.ext (π.symm.injective hh'))
        · apply hEdge
          · simpa using z.2
          · simpa using y.2
          · simpa using (fun h => he.1 (Subtype.ext h) : z.1 ≠ y.1)
          · simpa [restrictToComp] using he.2
    exact (compOf_eq_iff H hH i i₀).mpr (by simpa [i₀] using hLift _ _ hPath)
  · intro hi
    have hKeep (x y : M) (hxy : graphReach H x y) :
        compOf H hH (π y) = c → compOf H hH (π x) = c := by
      induction hxy with
      | refl => exact id
      | @tail z y _ he ih => intro hy; exact ih (hClosed z y hy he.2)
    exact hKeep i i₀ ((compOf_eq_iff H hH i i₀).mp hi) hi₀

section R3Ge3G16

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
variable (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hSliceB c₀ hGe3 hr in
/-- In the presence of a G16 gate on A, every admitted B gate has a split-or-local presentation. -/
theorem r3_ge3_g16A_siteB_split_or_local
    (hG16A : ∃ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G),
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (gB : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgB : localLiftB gB ∈ ctx.G) :
    ∃ S : Set (Qubit × B), IsR3SplitOrLocal gB S := by
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  have hgB' := (liftA_mem_swap_iff ctx gB).mpr hgB
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  rcases r3_ge3_oneSite_dichotomy ctx.swap hrB H hH hDiag hNe hKernB hSliceB c₀ hGe3 gB hgB'
    with hD | hG16B
  · exact ⟨_, (r3_classD_to_splitOrLocal ctx.swap H hH hDiag hNe hKernB hSliceB c₀ hGe3
      gB hgB' (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
  · obtain ⟨gA, hgA, hG16A⟩ := hG16A
    exact (r3_g16_siteA_excludes_g16_siteB ctx hr H hH hDiag hNe hKern hSliceA hSliceB
      c₀ hGe3 gA gB hgA hgB hG16A hKernB hgB' hG16B).elim

include hDiag hNe hKern c₀ hGe3 hr in
/-- The frozen G16 structure supplies the first transport of a factor route.
The suffix starts on the four labels reached by that gate, including a two-edge image. -/
theorem r3_ge3_g16A_factor_route_of_image_route
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (w : List (LocalLetter B))
    (hTail : ∀ T : Finset (Qubit × B), T.card = 4 →
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c₀)) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T → SiteBFactorRoute w T) :
    SiteBFactorRoute (.siteA g :: w) (compSet H hH c₀) := by
  obtain ⟨_, _, _, _, _, _, T, _, _, _, _, _, _, hT, _, _, _, _, hm, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg hG16
  have hm' : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c₀)) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T := by
    simpa [mediatorSupportProj, compSet] using hm
  exact SiteBFactorRoute.siteA_of_projector_transport g
    (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) w _ T hm' (hTail T hT hm')


include hDiag hNe hKern c₀ hGe3 hr in
/-- A monomial B gate transports entire four-vertex G16 components in the inverse routing
direction, including when the graph also has isolated vertices and edges. -/
theorem r3_ge3_g16A_preimage_component_of_monomial_siteB
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0) :
    ∃ c' : GraphComp H hH, (compSet H hH c').card = 4 ∧
      ∀ i, compOf H hH (π i) = c₀ ↔ compOf H hH i = c' := by
  let M := Qubit × B
  let P := componentProj (compOf H hH) c₀
  obtain ⟨hCard, _, k, _, ε, _, _, _, hk, _, _, hε, _, _, _, _, _, _, _, _, hZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg hG16
  let κ : ℝ := ε * (k / 2)
  have hκ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (by rcases hε with ho | ho <;> simp [ho]) (div_ne_zero hk two_ne_zero))
  have hEq : ((ε : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ
      (fun i j => if compOf H hH i = c₀ ∧ compOf H hH j = c₀ then ((k / 2 : ℝ) : ℂ) * H i j else 0))) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ ((κ : ℂ) • (P * H * P)) := by
    rw [← Matrix.kronecker_smul]
    congr 1
    ext i j
    by_cases hi : compOf H hH i = c₀ <;> by_cases hj : compOf H hH j = c₀ <;>
      simp [P, componentProj, κ, hi, hj, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  rw [hEq] at hZ
  obtain ⟨c', hC'⟩ := r3_sign_component_preimage_of_monomial_siteB ctx H hH hDiag hNe hKern
    c₀ (by omega) g h hg hhG π U hU hh κ hκ hZ
  have hSet : (compSet H hH c').map π.toEmbedding = compSet H hH c₀ := by
    ext x
    simp only [Finset.mem_map, compSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ (hC' y).mpr hy,
      fun hx => ⟨π.symm x, (hC' _).mp (by simpa using hx), π.apply_symm_apply x⟩⟩
  exact ⟨c', by simpa [hCard] using congrArg Finset.card hSet, hC'⟩


include hDiag hNe hKern c₀ hGe3 hr in
/-- A G16 A letter followed by an admitted suffix preserving A's Z observable is PPT
on every PSD input supported on the selected large component. -/
theorem r3_ge3_g16A_component_ppt_of_Z_commuting_suffix
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (hVZ : ((pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * V =
      V * ((pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))))
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, compOf H hH i ≠ c₀ ∨ compOf H hH j ≠ c₀ → ρ i j = 0) :
    let W := V * localLiftA g
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let M := Qubit × B
  let I := compSet H hH c₀
  let P : CMatrix M M := Matrix.diagonal (fun i => if i ∈ I then (1 : ℂ) else 0)
  obtain ⟨_, _, k, _, ε, _, _, _, hk, _, _, hε, _, _, _, _, hKsq, _, _, _, hZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg hG16
  let Kc : CMatrix M M := fun i j => if compOf H hH i = c₀ ∧ compOf H hH j = c₀
    then ((k / 2 : ℝ) : ℂ) * H i j else 0
  let κ : ℝ := ε * (k / 2)
  let K : CMatrix M M := (ε : ℂ) • Kc
  have hEqK : K = (κ : ℂ) • (P * H * P) := by
    ext i j
    by_cases hi : compOf H hH i = c₀ <;> by_cases hj : compOf H hH j = c₀ <;>
      simp [P, I, compSet, hi, hj, K, Kc, κ, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  have hKh : K.IsHermitian := by
    have hP : Pᴴ = P := by
      ext i j
      by_cases hh : i = j
      · subst j
        by_cases hi : i ∈ I <;> simp [P, Matrix.conjTranspose_apply, hi]
      · simp [P, Matrix.conjTranspose_apply, hh, Ne.symm hh]
    rw [Matrix.IsHermitian, hEqK, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hP, hH.eq]
    simp [Matrix.mul_assoc]
  have hEqPc : (Matrix.diagonal fun i => if compOf H hH i = c₀ then (1 : ℂ) else 0) = P := by
    ext i j
    by_cases h : i = j <;> simp [P, I, compSet, h]
  have hKSq : K * K = P := by
    change Kc * Kc = _ at hKsq
    rw [hEqPc] at hKsq
    rcases hε with he | he
    · simp [K, he, hKsq]
    · simp [K, he, hKsq]
  have hκ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (by rcases hε with h | h <;> simp [h]) (div_ne_zero hk two_ne_zero))
  have hZA : (pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) =
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ K) := by
    change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ _) = (ε : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ Kc) at hZ
    rw [hEqPc, ← Matrix.kronecker_smul] at hZ
    have hgU := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
    have h := congrArg (g * ·) hZ
    calc
      _ = g * ((gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) := by
        simp only [← Matrix.mul_assoc, hgU, Matrix.one_mul]
      _ = _ := h
  have hLift := congrArg localLiftA hZA
  simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul, localLiftA_kronecker,
    Matrix.one_kronecker_one] at hLift
  let W := V * localLiftA g
  let Z : CMatrix (Whole M) (Whole M) :=
    (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)
  have hTrans : Z * (W * ((1 : CMatrix Path Path) ⊗ₖ P)) =
      W * ((1 : CMatrix Path Path) ⊗ₖ K) := by
    change Z * V = V * Z at hVZ
    change Z * (localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ P)) =
      localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ K) at hLift
    simp only [W, ← Matrix.mul_assoc, hVZ]
    simpa only [Matrix.mul_assoc] using congrArg (V * ·) hLift
  exact r3_component_sign_transport_ppt ctx H hDiag hNe hKern I (compSet_nonempty H hH c₀)
    W (ctx.hG_mul _ hV _ hg) κ hκ K hKh hKSq hEqK hTrans ρ hρ
    (fun i j h => hSupport i j (by simpa [I, compSet] using h))


include hDiag hNe hKern c₀ hGe3 hr in
/-- The active input component has PPT output after a G16 A letter and an arbitrary
admitted word on B. No scalar or split restriction on the B letters is needed here. -/
theorem r3_ge3_g16A_component_ppt_of_siteB_suffix
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (suffix : List (LocalLetter B)) (hMem : ∀ l ∈ suffix, l.toMatrix ∈ ctx.G)
    (hSites : ∀ l ∈ suffix, ∃ h, l = LocalLetter.siteB h)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ i j, compOf H hH i ≠ c₀ ∨ compOf H hH j ≠ c₀ → ρ i j = 0) :
    let W := localCircuit (LocalLetter.siteA g :: suffix)
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let Z : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
    (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hComm (w : List (LocalLetter B)) (hw : ∀ l ∈ w, ∃ h, l = LocalLetter.siteB h) :
      Z * localCircuit w = localCircuit w * Z := by
    induction w with
    | nil => simp [localCircuit]
    | cons l tl ih =>
      obtain ⟨h, rfl⟩ := hw l (List.mem_cons_self ..)
      have hTail := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have hZB : Z * localLiftB h = localLiftB h * Z := localLiftB_comm_siteA h pauliZ
      change Z * (localCircuit tl * localLiftB h) = (localCircuit tl * localLiftB h) * Z
      rw [← Matrix.mul_assoc Z, hTail, Matrix.mul_assoc (localCircuit tl), hZB,
        Matrix.mul_assoc]
  exact r3_ge3_g16A_component_ppt_of_Z_commuting_suffix ctx H hH hDiag hNe hKern c₀ hGe3 hr
    hSliceA g hg hG16 (localCircuit suffix) (localCircuit_mem_G_of_3B3 ctx suffix hMem)
    (hComm suffix hSites) ρ hρ hSupport


include hDiag hNe hKern hr in
/-- With every input component large, a G16 A letter followed by any admitted B-only
suffix has PPT output for every PSD mediator input, including intercomponent coherence. -/
theorem r3_ge3_g16A_all_large_components_ppt_of_siteB_suffix
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (suffix : List (LocalLetter B)) (hMem : ∀ l ∈ suffix, l.toMatrix ∈ ctx.G)
    (hSites : ∀ l ∈ suffix, ∃ h, l = LocalLetter.siteB h)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let W := localCircuit (LocalLetter.siteA g :: suffix)
    (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let w := LocalLetter.siteA g :: suffix
  let W := localCircuit w
  have hW : W ∈ ctx.G := ctx.hG_mul _
    (localCircuit_mem_G_of_3B3 ctx suffix hMem) _ hg
  change (Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH)
    (fun _ _ h => H_eq_zero_across_comp H hH h) W hW ρ]
  let f (c : GraphComp H hH) := partialTraceRight
    (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) c ρ) * Wᴴ)
  have hPT : Classification.partialTranspose (∑ c, f c) =
      ∑ c, Classification.partialTranspose (f c) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  change (Classification.partialTranspose (∑ c, f c)).PosSemidef
  rw [hPT]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
  intro c _
  apply r3_ge3_g16A_component_ppt_of_siteB_suffix ctx H hH hDiag hNe hKern c (hLarge c) hr
    hSliceA g hg hG16 suffix hMem hSites _ (componentBlock_posSemidef _ _ _ hρ)
  intro i j hs
  rw [componentBlock_apply]
  exact if_neg fun hh => hs.elim (fun hi => hi hh.1) (fun hj => hj hh.2)


include H hH hDiag hNe hKern hSliceA hSliceB c₀ hGe3 in
/-- The equatorial Class-D dispatch. Its supplied premise is the return when both sites split. -/
theorem r3_ge3_classD_full_word_ppt_of_3B_III
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSplitA : ∀ g, LocalLetter.siteA g ∈ word → ∃ S : Set (Qubit × B), IsR3SplitOrLocal g S)
    (hSplitB : ∀ g, LocalLetter.siteB g ∈ word → ∃ S : Set (Qubit × B), IsR3SplitOrLocal g S)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hIII : Is3B3LegalWord ctx word →
      (Classification.partialTranspose
        (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hEqA := equal_diagonal_blocks_of_equatorial ctx.ω.matrix
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] using hSliceA)
  have hEqB : ∀ a₁ a₂ : Qubit, ctx.ω.matrix (a₁, 0) (a₂, 0) = ctx.ω.matrix (a₁, 1) (a₂, 1) :=
    equal_diagonal_blocks_of_equatorial ctx.swap.ω.matrix
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] using hSliceB)
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  by_cases hMonoA : ∀ g, LocalLetter.siteA g ∈ word → IsR3SplitOrLocal g ∅
  · by_cases hMonoB : ∀ g, LocalLetter.siteB g ∈ word → IsR3SplitOrLocal g ∅
    · exact r3_3B_I_full_word_ppt ctx word hWord hMonoA hMonoB ρM hρM
    · exact r3_3B_II_B_full_word_ppt ctx hSliceB hEqB H hH hDiag hNe hKernB c₀ hGe3
        word hWord hMonoA hSplitB ρM hρM
  · by_cases hMonoB : ∀ g, LocalLetter.siteB g ∈ word → IsR3SplitOrLocal g ∅
    · exact r3_3B_II_full_word_ppt ctx hSliceA hEqA H hH hDiag hNe hKern c₀ hGe3
        word ⟨hWord, hSplitA, hMonoB⟩ ρM hρM
    · exact hIII ⟨hWord, hSplitA, hSplitB⟩

/-- Equatorial large-component dispatch. One conditional G16 return in each orientation and the
Class-D return together suffice for every admitted word. -/
theorem r3_ge3_equatorial_ppt_of_side_returns
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B))
    (hA : (∃ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hg : localLiftA g ∈ ctx.G),
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef)
    (hBs : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hB : (∀ l ∈ word.map LocalLetter.swap, l.toMatrix ∈ ctx.swap.G) →
      (∃ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hg : localLiftA g ∈ ctx.swap.G),
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx.swap H hH hDiag hNe hBs (-1) hSliceB g hg).1) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit (word.map LocalLetter.swap) * (ctx.swap.ω.matrix ⊗ₖ ρM) *
          (localCircuit (word.map LocalLetter.swap))ᴴ))).PosSemidef)
    (hClassD : Is3B3LegalWord ctx word →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  by_contra hFail
  apply hFail
  apply hClassD
  refine ⟨hWord, ?_, ?_⟩
  · intro g hg
    have hg' : localLiftA g ∈ ctx.G := hWord _ hg
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg'
      with hD | hG16
    · exact ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSliceA c₀ hGe3
        g hg' (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
    · exact (hFail (hA ⟨g, hg', hG16⟩)).elim
  · intro g hg
    have hg' : localLiftA g ∈ ctx.swap.G := (liftA_mem_swap_iff ctx g).mpr (hWord _ hg)
    rcases r3_ge3_oneSite_dichotomy ctx.swap hrB H hH hDiag hNe hBs hSliceB c₀ hGe3 g hg'
      with hD | hG16
    · exact ⟨_, (r3_classD_to_splitOrLocal ctx.swap H hH hDiag hNe hBs hSliceB c₀ hGe3
        g hg' (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
    · exact (hFail (swapped_word_ppt ctx word ρM (hB (mem_swapped_word ctx word hWord) ⟨g, hg', hG16⟩))).elim

open private r3_classD_ge3_monomial_aux from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

private theorem trace_diagonal_pauli_block_zero
    {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgr : g * gᴴ = 1)
    (hOff : ∀ (O : CMatrix Qubit Qubit) (a b : Qubit) (i j : M), i ≠ j →
      (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, j) = 0)
    (i : M) (v : Fin 3 → ℝ) :
    ∑ a : Qubit, (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (a, i) = 0 := by
  let L : CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Qubit Qubit :=
    { toFun := fun O => Matrix.of fun a b =>
        (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, i)
      map_add' := fun X Y => by
        ext a b
        simp [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t X => by
        ext a b
        simp [Matrix.smul_kronecker] }
  have hMul (X Y : CMatrix Qubit Qubit) : L (X * Y) = L X * L Y := by
    have hG : gᴴ * ((X * Y) ⊗ₖ (1 : CMatrix M M)) * g =
        (gᴴ * (X ⊗ₖ (1 : CMatrix M M)) * g) *
          (gᴴ * (Y ⊗ₖ (1 : CMatrix M M)) * g) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul, ← Matrix.mul_assoc (X ⊗ₖ _),
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext a b
    change (gᴴ * ((X * Y) ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, i) = _
    rw [hG, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_eq_single i]
    · rfl
    · intro j _ hji
      rw [hOff X a c i j hji.symm, zero_mul]
    · simp
  have hZero (X Y Z : CMatrix Qubit Qubit) (hXY : X * Y = Complex.I • Z)
      (hYX : Y * X = (-Complex.I) • Z) : (L Z).trace = 0 := by
    have h := Matrix.trace_mul_comm (L X) (L Y)
    rw [← hMul, ← hMul, hXY, hYX, map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, neg_mul] at h
    have hEq : 2 * (Complex.I * (L Z).trace) = 0 := by linear_combination h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left (by norm_num))).resolve_left Complex.I_ne_zero
  have hx := hZero pauliY pauliZ pauliX pauliY_mul_pauliZ pauliZ_mul_pauliY
  have hy := hZero pauliZ pauliX pauliY pauliZ_mul_pauliX pauliX_mul_pauliZ
  have hz := hZero pauliX pauliY pauliZ pauliX_mul_pauliY pauliY_mul_pauliX
  change (L (pauliVec v)).trace = 0
  simp only [pauliVec, map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, hx, hy, hz, smul_zero, add_zero]

private theorem compressedEffect_of_liftA_proj
    (ctx : QuantumContext B) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (k : Qubit × B) (P : CMatrix (Qubit × B) (Qubit × B))
    (hP : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.single k k (1 : ℂ)) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ P) :
    compressedEffect ctx.ω.matrix (localLiftA gᴴ) k = P := by
  let M := Qubit × B
  have hTerm (a b : Qubit) (i j : M) :
      (∑ c : Qubit, g (b, i) (c, k) * star (g (a, j) (c, k))) =
        (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.single k k (1 : ℂ)) * gᴴ) (b, i) (a, j) := by
    have hK : ∀ c : Qubit, ∀ m : M,
        (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.single k k (1 : ℂ))) (b, i) (c, m) =
          if m = k then g (b, i) (c, k) else 0 := by
      intro c m
      by_cases hm : m = k
      · subst m
        simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.single_apply, mul_ite, eq_comm]
      · simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, hm, Ne.symm hm]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hK, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [compressedEffect_localLiftA_eq]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
    Pi.star_apply, gBlk, Matrix.conjTranspose_apply, star_star]
  simp only [hTerm, hP, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul, mul_ite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_zero, ← Finset.sum_mul]
  have hTr : ∑ a : Qubit, matterMarginalA ctx.ω.matrix a a = 1 := reducedA_r3_trace_one ctx.ω
  rw [hTr, one_mul]


include hDiag hNe hKern c₀ hGe3 in
/-- Diagonal one-site Heisenberg orbits give a mediator-permuting local gate on a large-component
strict kernel. Both adjoint orientations are used. -/
theorem r3_ge3_split_or_local_empty_of_diagonal_orbits
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (hOff : ∀ (O : CMatrix Qubit Qubit) (a b : Qubit) (i j : Qubit × B), i ≠ j →
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a, i) (b, j) = 0)
    (hOffAdj : ∀ (O : CMatrix Qubit Qubit) (a b : Qubit) (i j : Qubit × B), i ≠ j →
      (g * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * gᴴ) (a, i) (b, j) = 0) :
    IsR3SplitOrLocal g ∅ := by
  let M := Qubit × B
  have hU := (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hUr := mul_eq_one_comm.mp hU
  have hPC : IsPureChoiA H g := by
    intro O a b
    refine ⟨fun i => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, i), 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, hOff _ _ _ _ _ hij]
  let Fp := r3BlockFamily_of_isPureChoiA H hH hDiag hNe g hU hUr hPC
  let F := Fp.1
  obtain ⟨i, j, hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hn
    exact hNe (Matrix.ext hn)
  have hne : i ≠ j := fun h => hij (h ▸ hDiag i)
  have hc (v : Fin 3 → ℝ) : F.cK v = 0 := by
    have h := congrFun (congrFun (Fp.1.hK v) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hne,
      ite_false, zero_add, smul_eq_mul, Fp.2.1, Fp.2.2.2, hOff _ _ _ i j hne, mul_zero, sub_zero] at h
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hij)
  have hb (v : Fin 3 → ℝ) : F.b v = 0 := by
    have h := congrFun (congrFun (Fp.1.hB v) i) j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hne,
      ite_false, zero_add, smul_eq_mul, Fp.2.2.1, hOff _ _ _ i j hne] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hij
  have hDK (v : Fin 3 → ℝ) (k : M) : F.DK v k = 0 := by
    have h := congrFun (congrFun (Fp.1.hK v) k) k
    have hTr := trace_diagonal_pauli_block_zero g hUr hOff k v
    simp only [Fin.sum_univ_two] at hTr
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      hDiag, mul_zero, add_zero, smul_eq_mul, Fp.2.1, Fp.2.2.2, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul] at h
    change Fp.1.DK v k = 0
    exact Complex.ofReal_eq_zero.mp (by linear_combination hTr - h)
  have hEmpty : ∀ k : M, ¬ ∃ v, F.DK v k ≠ 0 := fun k ⟨v, hv⟩ => hv (hDK v k)
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hZ : pauliVec ![0, 0, 1] = pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec]
  have hNoPureRow (k : M) (ci : Qubit)
      (hPure : ∀ (a b : Qubit) (m : M), b ≠ ci → g (b, m) (a, k) = 0) : False := by
    have hDiagZ : pauliZ ⊗ₖ (1 : CMatrix M M) =
        Matrix.diagonal (fun p : Qubit × M => pauliZ p.1 p.1) := by
      ext ⟨a, i'⟩ ⟨b, j'⟩
      fin_cases a <;> fin_cases b <;>
        simp [pauliZ, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    have hZact (a : Qubit) (x : Qubit × M) :
        ((pauliZ ⊗ₖ (1 : CMatrix M M)) * g) x (a, k) = pauliZ ci ci * g x (a, k) := by
      rw [hDiagZ, Matrix.diagonal_mul]
      by_cases hx : x.1 = ci
      · rw [hx]
      · rw [show g x (a, k) = 0 from hPure a x.1 x.2 hx]
        simp
    have hVal (a : Qubit) :
        (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (a, k) (a, k) = pauliZ ci ci := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hZact, mul_left_comm _ (pauliZ ci ci), ← Finset.mul_sum]
      rw [← Matrix.mul_apply, hU, Matrix.one_apply_eq, mul_one]
    have hTr := trace_diagonal_pauli_block_zero g hUr hOff k ![0, 0, 1]
    rw [hZ, Fin.sum_univ_two, hVal, hVal] at hTr
    fin_cases ci <;> norm_num [pauliZ] at hTr
  have hMono := r3_classD_ge3_monomial_aux H hH hDiag c₀ hGe3 F hc hb g hU hUr
    (fun v k l => (Fp.2.1 v k l).symm) (fun v k l => (Fp.2.2.1 v k l).symm)
    (fun v k l => (Fp.2.2.2 v k l).symm)
    ⟨fun k hk => (hEmpty k hk).elim, fun k hk => (hEmpty k hk).elim⟩
    (fun _ => 0) 0 (by
      ext k l
      simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.diagonal_zero, Matrix.zero_apply]
      by_cases hkl : k = l
      · subst l
        have h := trace_diagonal_pauli_block_zero gᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using hU)
          (by simpa only [Matrix.conjTranspose_conjTranspose] using hOffAdj) k ![0, 0, 1]
        rw [hZ, Matrix.conjTranspose_conjTranspose] at h
        rw [h, mul_zero]
      · simp [hOffAdj _ _ _ k l hkl])
    (fun k P hP => compressedEffect_of_liftA_proj ctx g k P hP ▸
      compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hgAdj k)
    (fun k ci hPure => (hNoPureRow k ci hPure).elim)
  exact ⟨fun k _ => hMono.1 k (hEmpty k), fun k hk => (Set.notMem_empty k hk).elim⟩

include hDiag hNe hKern c₀ hGe3 hr in
private theorem r3_ge3_tilted_split_or_local_empty
    (lam : ℝ) (hl : -1 ≤ lam) (hu : lam < 0) (ht : lam ≠ -1)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    IsR3SplitOrLocal g ∅ := by
  have hOff (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hu' : localLiftA u ∈ ctx.G)
      (O : CMatrix Qubit Qubit) (a b : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
      (uᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * u) (a, i) (b, j) = 0 := by
    by_contra hc
    have hLe := r3_tilted_active_kills_ge3 ctx hr H hH hDiag hNe hKern lam hl hu ht hSlice
      u hu' ⟨O, a, b, i, j, hij, hc⟩ c₀
    omega
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  apply r3_ge3_split_or_local_empty_of_diagonal_orbits ctx H hH hDiag hNe hKern c₀ hGe3 g hg
    (hOff g hg)
  simpa only [Matrix.conjTranspose_conjTranspose] using hOff gᴴ hgAdj

include hDiag hNe hKern c₀ hGe3 hr in
/-- When both rank-three slice frames are tilted, the large-component branch is PPT for all words. -/
theorem r3_ge3_both_tilted_full_word_ppt
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_3B_I_full_word_ppt ctx word hWord _ _ ρM hρM
  · intro g hg
    exact r3_ge3_tilted_split_or_local_empty ctx H hH hDiag hNe hKern c₀ hGe3 hr lamA
      hloA.le hhiA hloA.ne' hA g (hWord _ hg)
  · intro g hg
    have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
      change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
      rwa [finrank_sliceSubspaceA_r3_swap]
    have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
    exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB c₀ hGe3 hrB lamB
      hloB.le hhiB hloB.ne' hB g ((liftA_mem_swap_iff ctx g).mpr (hWord _ hg))

include hKern hDiag hNe c₀ hGe3 hr in
/-- If B is tilted and A is equatorial, only an A-side G16 return is needed to close the
large-component branch. The Class-D words have an unconditional 3B-II return. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_g16
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (lamB : ℝ) (hlo : -1 < lamB) (hhi : lamB < 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hG16Return : (∃ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hg : localLiftA g ∈ ctx.G),
        IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  have hMonoB (g) (hg : LocalLetter.siteB g ∈ word) : IsR3SplitOrLocal g ∅ :=
    r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB c₀ hGe3 hrB lamB
      hlo.le hhi hlo.ne' hSliceB g ((liftA_mem_swap_iff ctx g).mpr (hWord _ hg))
  have hEqA := equal_diagonal_blocks_of_equatorial ctx.ω.matrix
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] using hSliceA)
  by_contra hFail
  apply hFail
  apply r3_3B_II_full_word_ppt ctx hSliceA hEqA H hH hDiag hNe hKern c₀ hGe3 word
    ⟨hWord, ?_, hMonoB⟩ ρM hρM
  intro g hg
  have hg' : localLiftA g ∈ ctx.G := hWord _ hg
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg' with hD | hG16
  · exact ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg'
      (fun v => (hD v).1) (fun v => (hD v).2)).1⟩
  · exact (hFail (hG16Return ⟨g, hg', hG16⟩)).elim

omit [Nonempty B] in
private theorem monomial_columns_of_empty_split
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hUnit : hᴴ * h = 1) (hEmpty : IsR3SplitOrLocal h ∅) :
    ∃ (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
      (∀ i, (U i)ᴴ * U i = 1) ∧
      ∀ a' j a i, h (a', j) (a, i) = if j = π i then U i a' a else 0 := by
  choose p U hUl hUr hCols using fun i => hEmpty.1 i (Set.notMem_empty i)
  have hInj : Function.Injective p := by
    intro i j hp
    by_contra hij
    have hZero : (U i)ᴴ * U j = 0 := by
      ext a b
      have he := congrFun (congrFun hUnit (a, i)) (b, j)
      have hn : (a, i) ≠ (b, j) := fun e => hij (congrArg Prod.snd e)
      rw [Matrix.one_apply_ne hn, Matrix.mul_apply, Fintype.sum_prod_type] at he
      simp only [Matrix.conjTranspose_apply, hCols, ← hp, apply_ite star, star_zero,
        ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] using he
    have hClear := congrArg (U i * ·) hZero
    change U i * ((U i)ᴴ * U j) = U i * 0 at hClear
    rw [← Matrix.mul_assoc, hUr i, Matrix.one_mul, Matrix.mul_zero] at hClear
    have he := hUl j
    rw [hClear, Matrix.mul_zero] at he
    exact zero_ne_one he
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hInj), U, hUl,
    fun a' j a i => hCols i a' j a⟩

include hDiag hNe hKern c₀ hGe3 hr in
/-- Full-word G16 PPT for a complete off-diagonal graph with monomial B letters.
The signed G16 support is the entire mediator, where common neighbors force each B letter
in the word to factor. -/
theorem r3_ge3_g16A_full_word_ppt_of_complete_graph
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hComplete : ∀ i j, i ≠ j → H i j ≠ 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSliceA g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → IsR3SplitOrLocal h ∅)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  let I := compSet H hH c₀
  have hCard : 3 ≤ I.card := hGe3
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hI
  have hxc : compOf H hH x = c₀ := (Finset.mem_filter.mp hx).2
  have hAll (y : M) : compOf H hH y = c₀ := by
    by_cases hxy : y = x
    · exact hxy ▸ hxc
    exact ((compOf_eq_iff H hH y x).mpr
      (Relation.ReflTransGen.single ⟨hxy, hComplete y x hxy⟩)).trans hxc
  have hIuniv : I = Finset.univ := by simp [I, compSet, hAll]
  obtain ⟨_, _, k, _, e, _, _, _, hk, _, _, he, _, _, _, _, _, _, _, _, hSign, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSliceA c₀ hGe3 g hg hG16
  let κ : ℂ := (e : ℂ) * ((k / 2 : ℝ) : ℂ)
  let K := κ • H
  have hκ : κ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by rcases he with he' | he' <;> simp [he']))
    (Complex.ofReal_ne_zero.mpr (div_ne_zero hk two_ne_zero))
  have hSign' : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj I) =
        (1 : CMatrix Qubit Qubit) ⊗ₖ K := by
    have hMat : (fun i j : M => if compOf H hH i = c₀ ∧ compOf H hH j = c₀ then
          ((k / 2 : ℝ) : ℂ) * H i j else 0) = ((k / 2 : ℝ) : ℂ) • H := by
      ext i j
      simp [hAll]
    rw [hMat] at hSign
    simpa only [I, mediatorSupportProj, compSet, Finset.mem_filter, Finset.mem_univ, true_and,
      K, κ, Matrix.kronecker_smul, mul_smul] using hSign
  have hNeigh (i : M) (hi : i ∈ I) (j : M) (hj : j ∈ I) (hij : i ≠ j) :
      ∃ z ∈ I, K i z ≠ 0 ∧ K j z ≠ 0 := by
    have hNot : ¬ I ⊆ {i, j} := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at hle
      omega
    obtain ⟨z, hz, hn⟩ := Finset.not_subset.mp hNot
    have hzi : i ≠ z := fun h => hn (h ▸ (Finset.mem_insert_self i {j}))
    have hzj : j ≠ z := fun h => hn (h ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
    exact ⟨z, hz, mul_ne_zero hκ (hComplete i z hzi), mul_ne_zero hκ (hComplete j z hzj)⟩
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  apply r3_full_word_ppt_of_factorized_siteB ctx word _ ρ hρ
  intro h hh
  have hhG : localLiftB h ∈ ctx.G := hWord _ hh
  obtain ⟨π, U, hU, hhU⟩ := monomial_columns_of_empty_split h
    (localLiftA_unitary_left h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hhG)).1) (hMonoB h hh)
  obtain ⟨V, phase, _, hUniform⟩ := r3_sign_monomial_siteB_uniform_of_common_neighbors ctx hrB H hDiag
    hNe hKern I ⟨x, hx⟩ g h hg hhG π U hU hhU K (fun i => by simp [K, hDiag]) hSign' hNeigh
  let F : CMatrix M M := fun i j => if i = π j then phase j else 0
  refine ⟨V, F, ?_⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  have hj : π j ∈ I := by rw [hIuniv]; exact Finset.mem_univ _
  rw [hhU, Matrix.kroneckerMap_apply, (hUniform j hj).2]
  by_cases hij : i = π j <;> simp [F, hij, mul_comm]

include hDiag hNe hKern c₀ hGe3 hr in
/-- The equatorial-A, tilted-B branch is full-word PPT on a complete off-diagonal graph. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_complete_graph
    (hComplete : ∀ i j, i ≠ j → H i j ≠ 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (lamB : ℝ) (hlo : -1 < lamB) (hhi : lamB < 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern c₀ hGe3 hr
    hSliceA lamB hlo hhi hSliceB word hWord ρ hρ
  rintro ⟨g, hg, hG16⟩
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  apply r3_ge3_g16A_full_word_ppt_of_complete_graph ctx H hH hDiag hNe hKern c₀ hGe3 hr
    hSliceA hComplete g hg hG16 word hWord _ ρ hρ
  intro h hh
  exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB c₀ hGe3 hrB lamB
    hlo.le hhi hlo.ne' hSliceB h ((liftA_mem_swap_iff ctx h).mpr (hWord _ hh))

end R3Ge3G16

section R3Le2

omit [Nonempty B] in
private theorem trace_single_input_blocks
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (i j : Qubit × B) :
    partialTraceRight (W * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) =
      ∑ m : Qubit × B,
        (Matrix.of fun p q => W (p, m) (q, i)) * ω *
          (Matrix.of fun p q => W (p, m) (q, j))ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_eq_single j]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  · intro t _ ht
    have hz : ∑ z : Whole (Qubit × B), W (p, k) z *
        (ω z.1 q' * Matrix.single i j 1 z.2 t) = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [Ne.symm ht]
    rw [hz, zero_mul]
  · simp

omit [Fintype B] [Nonempty B] in
private theorem outer_of_pair_support (i j : Qubit × B) (hij : i ≠ j) (v : Qubit × B → ℂ)
    (hv : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    Matrix.vecMulVec v (star v) =
      (v i * star (v i)) • Matrix.single i i 1 +
      (v j * star (v j)) • Matrix.single j j 1 +
      (v i * star (v j)) • Matrix.single i j 1 +
      (v j * star (v i)) • Matrix.single j i 1 := by
  ext k l
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst k
    by_cases hli : l = i
    · subst l; simp [hij.symm]
    · by_cases hlj : l = j
      · subst l; simp [hij, hij.symm]
      · simp [Ne.symm hli, Ne.symm hlj, hv l hli hlj]
  · by_cases hkj : k = j
    · subst k
      by_cases hli : l = i
      · subst l; simp [hij, hij.symm]
      · by_cases hlj : l = j
        · subst l; simp [hij]
        · simp [Ne.symm hli, Ne.symm hlj, hv l hli hlj]
    · simp [Ne.symm hki, Ne.symm hkj, hv k hki hkj]

set_option maxHeartbeats 600000 in
omit [Nonempty B] in
/-- An edge routed by a paired split with opposite relative signs has PPT on
every coherent input supported on that edge. Equal B reductions at the two
destinations make the interference terms cancel after tracing out the mediator. -/
theorem r3_le2_edge_ppt_of_paired_split
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (i j m₀ m₁ : Qubit × B) (hij : i ≠ j) (hm : m₀ ≠ m₁)
    (u v : Qubit → ℂ) (L₀ L₁ : Matrix Qubit Path ℂ) (D : CMatrix Qubit Qubit)
    (hEqual : L₀ * ω * L₀ᴴ = L₁ * ω * L₁ᴴ)
    (hi : ∀ a b q m, W ((a, b), m) (q, i) =
      if m = m₀ then u a * L₀ b q else if m = m₁ then u a * L₁ b q else 0)
    (hj : ∀ a b q m, W ((a, b), m) (q, j) =
      if m = m₀ then v a * (D * L₀) b q else if m = m₁ then -(v a * (D * L₁) b q) else 0)
    (x : Qubit × B → ℂ) (hx : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω ⊗ₖ Matrix.vecMulVec x (star x)) * Wᴴ))).PosSemidef := by
  let Ai (m : Qubit × B) : CMatrix Path Path := fun p q => W (p, m) (q, i)
  let Aj (m : Qubit × B) : CMatrix Path Path := fun p q => W (p, m) (q, j)
  have hBlock (s t : Qubit → ℂ) (L R : Matrix Qubit Path ℂ) :
      (Matrix.of fun (a, b) q => s a * L b q) * ω *
        (Matrix.of fun (a, b) q => t a * R b q)ᴴ =
        Matrix.vecMulVec s (star t) ⊗ₖ (L * ω * Rᴴ) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul',
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hii₀ : Ai m₀ = (Matrix.of fun (a, b) q => u a * L₀ b q) := by
    ext ⟨a, b⟩ q; simp [Ai, hi]
  have hii₁ : Ai m₁ = (Matrix.of fun (a, b) q => u a * L₁ b q) := by
    ext ⟨a, b⟩ q; simp [Ai, hi, hm.symm]
  have hjj₀ : Aj m₀ = (Matrix.of fun (a, b) q => v a * (D * L₀) b q) := by
    ext ⟨a, b⟩ q; simp [Aj, hj]
  have hjj₁ : Aj m₁ = -(Matrix.of fun (a, b) q => v a * (D * L₁) b q) := by
    ext ⟨a, b⟩ q; simp [Aj, hj, hm.symm]
  have hiz (m : Qubit × B) (hn : m ≠ m₀ ∧ m ≠ m₁) : Ai m = 0 := by
    ext ⟨a, b⟩ q; simp [Ai, hi, hn.1, hn.2]
  have hjz (m : Qubit × B) (hn : m ≠ m₀ ∧ m ≠ m₁) : Aj m = 0 := by
    ext ⟨a, b⟩ q; simp [Aj, hj, hn.1, hn.2]
  let Φ (X : CMatrix (Qubit × B) (Qubit × B)) :=
    partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)
  have hCross : Φ (Matrix.single i j 1) = 0 := by
    rw [show Φ (Matrix.single i j 1) = ∑ m, Ai m * ω * (Aj m)ᴴ from
      trace_single_input_blocks ω W i j, Finset.sum_eq_add m₀ m₁ hm]
    · rw [hii₀, hii₁, hjj₀, hjj₁, Matrix.conjTranspose_neg, Matrix.mul_neg, hBlock, hBlock,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [← Matrix.mul_assoc, hEqual, add_neg_cancel]
    · intro m _ hn; simp [hiz m hn]
    · simp
    · simp
  have hCross' : Φ (Matrix.single j i 1) = 0 := by
    have hAdj (Z : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) :
        (partialTraceRight Z)ᴴ = partialTraceRight Zᴴ := by
      ext p q
      simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    have h := congrArg Matrix.conjTranspose hCross
    simpa only [Φ, hAdj, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_single, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero,
      hω.1.eq, Matrix.mul_assoc, star_one] using h
  have hDiag (k : Qubit × B)
      (hA : ∀ m, ∃ w : Qubit → ℂ, ∃ L : Matrix Qubit Path ℂ,
        (Matrix.of fun p q => W (p, m) (q, k)) = (Matrix.of fun (a, b) q => w a * L b q)) :
      (Classification.partialTranspose (Φ (Matrix.single k k 1))).PosSemidef := by
    rw [show Φ (Matrix.single k k 1) = _ from trace_single_input_blocks ω W k k]
    let f (m : Qubit × B) : CMatrix Path Path :=
      (Matrix.of fun p q => W (p, m) (q, k)) * ω * (Matrix.of fun p q => W (p, m) (q, k))ᴴ
    change (Classification.partialTranspose (∑ m, f m)).PosSemidef
    have hPT (f : Qubit × B → CMatrix Path Path) :
        Classification.partialTranspose (∑ m, f m) = ∑ m, Classification.partialTranspose (f m) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Classification.partialTranspose, Matrix.sum_apply]
    rw [hPT]
    refine Finset.sum_induction (fun m => Classification.partialTranspose (f m))
      (fun R : CMatrix Path Path => R.PosSemidef) (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero ?_
    intro m _
    obtain ⟨w, L, hL⟩ := hA m
    dsimp only [f]
    rw [hL]
    exact r3_3B3_rank1A_gen_ppt ω hω w L
  have hiP := hDiag i (fun m => by
    by_cases h₀ : m = m₀
    · exact ⟨u, L₀, h₀ ▸ hii₀⟩
    by_cases h₁ : m = m₁
    · exact ⟨u, L₁, h₁ ▸ hii₁⟩
    refine ⟨u, 0, ?_⟩
    change Ai m = _
    rw [hiz m ⟨h₀, h₁⟩]
    ext ⟨a, b⟩ q; simp)
  have hjP := hDiag j (fun m => by
    by_cases h₀ : m = m₀
    · exact ⟨v, D * L₀, h₀ ▸ hjj₀⟩
    by_cases h₁ : m = m₁
    · refine ⟨fun a => -(v a), D * L₁, ?_⟩
      subst m
      change Aj m₁ = _
      rw [hjj₁]
      ext ⟨a, b⟩ q; simp
    refine ⟨v, 0, ?_⟩
    change Aj m = _
    rw [hjz m ⟨h₀, h₁⟩]
    ext ⟨a, b⟩ q; simp)
  change (Classification.partialTranspose (Φ (Matrix.vecMulVec x (star x)))).PosSemidef
  have hAdd (X Y : CMatrix (Qubit × B) (Qubit × B)) : Φ (X + Y) = Φ X + Φ Y := by
    simp only [Φ, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add]
  have hSc (c : ℂ) (X : CMatrix (Qubit × B) (Qubit × B)) : Φ (c • X) = c • Φ X := by
    simp only [Φ, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext p q
    simp only [partialTraceRight, Matrix.smul_apply, Finset.smul_sum]
  rw [outer_of_pair_support i j hij x hx, hAdd, hAdd, hAdd, hSc, hSc, hSc, hSc,
    hCross, hCross', smul_zero, smul_zero, add_zero, add_zero]
  have hPT (c d : ℂ) (X Y : CMatrix Path Path) :
      Classification.partialTranspose (c • X + d • Y) =
        c • Classification.partialTranspose X + d • Classification.partialTranspose Y := by
    ext ⟨a, b⟩ ⟨a', b'⟩; rfl
  rw [hPT]
  exact (hiP.smul (mul_star_self_nonneg (x i))).add (hjP.smul (mul_star_self_nonneg (x j)))

omit [Nonempty B] in
/-- A component of size at most two is either an isolated vertex or the endpoints of an edge. -/
private theorem small_component_vertices
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (c : GraphComp H hH) (hc : (compSet H hH c).card ≤ 2) :
    (∃ i, compSet H hH c = {i}) ∨
      ∃ i j, i ≠ j ∧ H i j ≠ 0 ∧ compSet H hH c = {i, j} := by
  have hCard : Fintype.card {i // compOf H hH i = c} = (compSet H hH c).card := by
    simpa [compSet] using Fintype.card_subtype (fun k => compOf H hH k = c)
  have hCases := comp_card_trichotomy H hH c
  rw [hCard] at hCases
  rcases hCases with hone | htwo | hlarge
  · exact Or.inl (Finset.card_eq_one.mp hone)
  · obtain ⟨i, j, hij, hSet⟩ := Finset.card_eq_two.mp htwo
    have hi : compOf H hH i = c := (Finset.mem_filter.mp
      (by rw [hSet]; simp : i ∈ compSet H hH c)).2
    have hj : compOf H hH j = c := (Finset.mem_filter.mp
      (by rw [hSet]; simp : j ∈ compSet H hH c)).2
    have hReach := (compOf_eq_iff H hH i j).mp (hi.trans hj.symm)
    refine Or.inr ⟨i, j, hij, ?_, hSet⟩
    cases hReach with
    | refl => exact (hij rfl).elim
    | @tail k _ hPrev hEdge =>
      have hk : compOf H hH k = c := ((compOf_eq_iff H hH i k).mpr hPrev).symm.trans hi
      have hk' : k ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hSet, Finset.mem_insert, Finset.mem_singleton] at hk'
      rcases hk' with rfl | rfl
      · exact hEdge.2
      · exact (hEdge.1 rfl).elim
  · omega

omit [Nonempty B] in
private theorem pure_supported_block_ppt
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (S : Finset (Qubit × B)) (X : CMatrix (Qubit × B) (Qubit × B)) (hX : X.PosSemidef)
    (hXSupport : ∀ i j, i ∉ S ∨ j ∉ S → X i j = 0)
    (hPure : ∀ v : Qubit × B → ℂ, (∀ i ∉ S, v i = 0) →
      (Classification.partialTranspose
        (partialTraceRight (W * (ω ⊗ₖ Matrix.vecMulVec v (star v)) * Wᴴ))).PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ))).PosSemidef := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  change X = Rᴴ * R at hR
  have hR0 (i : Qubit × B) (hi : i ∉ S) (k : Qubit × B) : R k i = 0 := by
    have h := congrFun (congrFun hR i) i
    rw [hXSupport i i (Or.inl hi), Matrix.mul_apply] at h
    have hSq : ∑ t, Complex.normSq (R t i) = 0 := by
      have hRe := congrArg Complex.re h.symm
      simpa only [Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def,
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.zero_re] using hRe
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hSq k (Finset.mem_univ _))
  let v (k i : Qubit × B) : ℂ := star (R k i)
  have hDecomp : X = ∑ k, Matrix.vecMulVec (v k) (star (v k)) := by
    ext i j
    rw [hR]
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, v, Matrix.conjTranspose_apply]
  have hKron : ω ⊗ₖ X = ∑ k, ω ⊗ₖ Matrix.vecMulVec (v k) (star (v k)) := by
    rw [hDecomp]
    ext ⟨p, i⟩ ⟨q, j⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hKron, Matrix.mul_sum, Finset.sum_mul, partialTraceRight_sum]
  have hPT (f : Qubit × B → CMatrix Path Path) :
      Classification.partialTranspose (∑ k, f k) = ∑ k, Classification.partialTranspose (f k) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero (fun k _ => hPure (v k) (fun i hi => by simp [v, hR0 i hi k]))

/-- To establish full-word PPT on a matching, it suffices to check pure mediator inputs on isolated
vertices and on individual edges. The entire word acts on the original mediator space. -/
theorem r3_le2_full_word_ppt_of_vertex_and_edge
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hVertex : ∀ (i : Qubit × B), compSet H hH (compOf H hH i) = {i} →
      ∀ v : Qubit × B → ℂ, (∀ k, k ≠ i → v k = 0) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec v (star v)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (hEdge : ∀ (i j : Qubit × B), i ≠ j → H i j ≠ 0 →
      ∀ v : Qubit × B → ℂ, (∀ k, k ≠ i → k ≠ j → v k = 0) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec v (star v)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let W := localCircuit word
  let f (c : GraphComp H hH) := partialTraceRight
    (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) c ρM) * Wᴴ)
  have hBlock (i j : Qubit × B) (hij : compOf H hH i ≠ compOf H hH j) : H i j = 0 := by
    by_contra hn
    exact hij ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single
      ⟨fun he => hij (congrArg (compOf H hH) he), hn⟩))
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH) hBlock W
    (localCircuit_mem_G_of_3B3 ctx word hWord) ρM]
  change (Classification.partialTranspose (∑ c, f c)).PosSemidef
  have hPT : Classification.partialTranspose (∑ c, f c) =
      ∑ c, Classification.partialTranspose (f c) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
  intro c _
  apply pure_supported_block_ppt ctx.ω.matrix W (compSet H hH c)
    (componentBlock (compOf H hH) c ρM) (componentBlock_posSemidef _ _ _ hρM)
  · intro i j h
    rw [componentBlock_apply]
    apply if_neg
    rintro ⟨hi, hj⟩
    exact h.elim (fun hni => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun hnj => hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  · intro v hv
    rcases small_component_vertices H hH c (hLe2 c) with ⟨i, hc⟩ | ⟨i, j, hij, hHij, hc⟩
    · have hi : compOf H hH i = c := (Finset.mem_filter.mp
        (by rw [hc]; simp : i ∈ compSet H hH c)).2
      exact hVertex i (hi.symm ▸ hc) v (fun k hk => hv k (by simpa [hc] using hk))
    · exact hEdge i j hij hHij v (fun k hki hkj => hv k (by simp [hc, hki, hkj]))

omit [Nonempty B] in
private theorem trace_outer_of_pair_support
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ k, H k k = 0)
    (i j : Qubit × B) (hij : i ≠ j) (v : Qubit × B → ℂ)
    (hv : ∀ k, k ≠ i → k ≠ j → v k = 0) :
    Matrix.trace (H * Matrix.vecMulVec v (star v)) =
      H j i * (v i * star (v j)) + H i j * (v j * star (v i)) := by
  rw [outer_of_pair_support i j hij v hv]
  simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single, hDiag, mul_comm, mul_left_comm]

private theorem rankOne_diagonal_phase (w z a : ℂ) (he : w = a * z) :
    w * star w =
      (a * (z.re : ℂ)) * star (a * (z.re : ℂ)) +
      (a * (z.im : ℂ)) * star (a * (z.im : ℂ)) := by
  rw [he, star_mul', star_mul', star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  have hz : z * (starRingEnd ℂ) z = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  linear_combination (a * (starRingEnd ℂ) a) * hz

/-- The matching edge test only needs real amplitudes in the phase selected by H j i.
The isolated vertex test only needs the basis density. -/
theorem r3_le2_full_word_ppt_of_real_edge_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hVertex : ∀ (i : Qubit × B), compSet H hH (compOf H hH i) = {i} →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.single i i (1 : ℂ)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (hEdge : ∀ (i j : Qubit × B), i ≠ j → H i j ≠ 0 → ∀ a b : ℝ,
      let u : Qubit × B → ℂ := fun k => if k = i then (a : ℂ) else if k = j then H j i * (b : ℂ) else 0
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  let W := localCircuit word
  let Φ : CMatrix M M → CMatrix Path Path := fun X =>
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)
  have hAdd (X Y : CMatrix M M) : Φ (X + Y) = Φ X + Φ Y := by
    simp only [Φ, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add]
  have hPTadd (X Y : CMatrix Path Path) :
      Classification.partialTranspose (X + Y) =
      Classification.partialTranspose X + Classification.partialTranspose Y := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rfl
  obtain ⟨_, _, _, hFormula⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern W
    (localCircuit_mem_G_of_3B3 ctx word hWord)
  apply r3_le2_full_word_ppt_of_vertex_and_edge ctx H hH hKern hLe2 word hWord _ _ ρM hρM
  · intro i hi v hv
    have hEq : Matrix.vecMulVec v (star v) = ((Complex.normSq (v i) : ℝ) : ℂ) • Matrix.single i i 1 := by
      ext k l
      by_cases hk : k = i <;> by_cases hl : l = i
      · subst k; subst l; simp [Matrix.vecMulVec_apply, Complex.mul_conj]
      · subst k; simp [Matrix.vecMulVec_apply, hv l hl, Ne.symm hl]
      · subst l; simp [Matrix.vecMulVec_apply, hv k hk, Ne.symm hk]
      · simp [Matrix.vecMulVec_apply, hv k hk, Ne.symm hk]
    rw [hEq]
    have hOut : Φ (((Complex.normSq (v i) : ℝ) : ℂ) • Matrix.single i i 1) =
        (Complex.normSq (v i) : ℂ) • Φ (Matrix.single i i 1) := by
      dsimp only [Φ]
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q
      simp [partialTraceRight, Finset.mul_sum]
    change (Classification.partialTranspose (Φ (_ • Matrix.single i i 1))).PosSemidef
    rw [hOut]
    exact (hVertex i hi).smul (by exact_mod_cast Complex.normSq_nonneg (v i))
  · intro i j hij hHij v hv
    let η := H j i
    have hη' : H i j = star η := by
      simpa [η, Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm
    have hη : η ≠ 0 := fun h => hHij (by rw [hη', h, star_zero])
    let x := v i
    let y := v j / η
    have hy : v j = η * y := by
      dsimp only [y]
      field_simp
    let u (r t : ℝ) : M → ℂ := fun k => if k = i then (r : ℂ) else if k = j then η * (t : ℂ) else 0
    let uR := u x.re y.re
    let uI := u x.im y.im
    let X := Matrix.vecMulVec v (star v)
    let R := Matrix.vecMulVec uR (star uR)
    let J := Matrix.vecMulVec uI (star uI)
    have hVdiag (k : M) : X k k = (R + J) k k := by
      by_cases hk : k = i
      · subst k
        simpa [X, R, J, uR, uI, u, Matrix.vecMulVec_apply] using
          rankOne_diagonal_phase (v i) x 1 (by simp [x])
      · by_cases hj : k = j
        · subst k
          simpa [X, R, J, uR, uI, u, Matrix.vecMulVec_apply, hij.symm] using
            rankOne_diagonal_phase (v j) y η hy
        · simp [X, R, J, uR, uI, u, Matrix.vecMulVec_apply, hk, hj, hv k hk hj]
    have hTr : Matrix.trace (H * X) = Matrix.trace (H * (R + J)) := by
      rw [Matrix.mul_add, Matrix.trace_add]
      have hUR (k : M) (hk : k ≠ i) (hl : k ≠ j) : uR k = 0 := by simp [uR, u, hk, hl]
      have hUI (k : M) (hk : k ≠ i) (hl : k ≠ j) : uI k = 0 := by simp [uI, u, hk, hl]
      simp only [X, R, J, trace_outer_of_pair_support H hDiag i j hij v hv,
        trace_outer_of_pair_support H hDiag i j hij uR hUR,
        trace_outer_of_pair_support H hDiag i j hij uI hUI]
      simp only [uR, uI, u, if_pos rfl, if_neg hij.symm, hy, hη', ← show x = v i from rfl,
        star_mul', Complex.star_def, Complex.conj_ofReal, if_true]
      change η * _ + _ = _
      have hRe : x * (starRingEnd ℂ) y + y * (starRingEnd ℂ) x =
          2 * ((x.re : ℂ) * (y.re : ℂ) + (x.im : ℂ) * (y.im : ℂ)) := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      linear_combination (η * (starRingEnd ℂ) η) * hRe
    have hRead : Φ X = Φ (R + J) := by
      dsimp only [Φ]
      rw [hFormula X, hFormula (R + J), hTr]
      simp only [hVdiag]
    change (Classification.partialTranspose (Φ X)).PosSemidef
    rw [hRead, hAdd, hPTadd]
    exact (hEdge i j hij hHij x.re y.re).add (hEdge i j hij hHij x.im y.im)


def letterInMediatorBasis (Q : CMatrix (Qubit × B) (Qubit × B)) :
    LocalLetter B → LocalLetter B
  | .siteA g => .siteA (((1 : CMatrix Qubit Qubit) ⊗ₖ Q)ᴴ * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q))
  | .siteB g => .siteB (((1 : CMatrix Qubit Qubit) ⊗ₖ Q)ᴴ * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q))

omit [Nonempty B] in
private theorem letterInMediatorBasis_lift (Q : CMatrix (Qubit × B) (Qubit × B))
    (l : LocalLetter B) :
    (letterInMediatorBasis Q l).toMatrix =
      ((1 : CMatrix Path Path) ⊗ₖ Q)ᴴ * l.toMatrix * ((1 : CMatrix Path Path) ⊗ₖ Q) := by
  cases l <;> simp only [letterInMediatorBasis, LocalLetter.toMatrix,
    ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
    ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
    ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
    localLiftA_kronecker, localLiftB_kronecker, Matrix.one_kronecker_one]

omit [Nonempty B] in
private theorem circuitInMediatorBasis (Q : CMatrix (Qubit × B) (Qubit × B))
    (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (word : List (LocalLetter B)) :
    localCircuit (word.map (letterInMediatorBasis Q)) =
      ((1 : CMatrix Path Path) ⊗ₖ Q)ᴴ * localCircuit word * ((1 : CMatrix Path Path) ⊗ₖ Q) := by
  let Q' := (1 : CMatrix Path Path) ⊗ₖ Q
  have hL : Q'ᴴ * Q' = 1 := by
    simp only [Q', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ.1, Matrix.one_kronecker_one]
  have hR : Q' * Q'ᴴ = 1 := mul_eq_one_comm.mp hL
  induction word with
  | nil => simpa only [List.map_nil, localCircuit, Matrix.mul_one] using hL.symm
  | cons l rest ih =>
    simp only [List.map_cons, localCircuit, letterInMediatorBasis_lift, ih]
    change (Q'ᴴ * localCircuit rest * Q') * (Q'ᴴ * l.toMatrix * Q') =
      Q'ᴴ * (localCircuit rest * l.toMatrix) * Q'
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q' Q'ᴴ, hR, Matrix.one_mul]

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

omit [Nonempty B] in
private theorem traceRight_mediator_basis_invariant (Q : CMatrix (Qubit × B) (Qubit × B))
    (hQ : Q * Qᴴ = 1) (R : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) :
    partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ Q)ᴴ * R * ((1 : CMatrix Path Path) ⊗ₖ Q)) =
      partialTraceRight R := by
  let V := (1 : CMatrix Path Path) ⊗ₖ Q
  let Q' := Vᴴ * R * V
  ext p q
  let O : CMatrix Path Path := Matrix.single q p (1 : ℂ)
  have hVComm : V * ((O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * Vᴴ) =
      O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hQ]
  have hTrace : Matrix.trace (O * partialTraceRight Q') = Matrix.trace (O * partialTraceRight R) := by
    rw [trace_mul_partialTraceRight, trace_mul_partialTraceRight]
    let O' : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
    change Matrix.trace (O' * Q') = Matrix.trace (O' * R)
    calc
      _ = Matrix.trace (((O' * Vᴴ) * R) * V) := by simp only [Q', Matrix.mul_assoc]
      _ = Matrix.trace ((V * (O' * Vᴴ)) * R) := by
        rw [Matrix.trace_mul_comm _ V]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVComm]
  change partialTraceRight Q' p q = _
  dsimp only [O] at hTrace
  simpa only [Matrix.trace_single_mul, one_smul] using hTrace

/-- Full-word PPT in a common mediator basis. Both sites may independently control their
local operations by the common mediator spectral labels. -/
theorem r3_full_word_ppt_of_common_mediator_basis
    (ctx : QuantumContext B) (Q : CMatrix (Qubit × B) (Qubit × B))
    (hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) (word : List (LocalLetter B))
    (hDiag : ∀ l ∈ word, IsMDiagLetter (letterInMediatorBasis Q l))
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let V := (1 : CMatrix Path Path) ⊗ₖ Q
  let ρ' := Qᴴ * ρ * Q
  let W := localCircuit word
  have hL : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQ.1, Matrix.one_kronecker_one]
  have hR : V * Vᴴ = 1 := mul_eq_one_comm.mp hL
  have hKron : ctx.ω.matrix ⊗ₖ ρ' = Vᴴ * (ctx.ω.matrix ⊗ₖ ρ) * V := by
    simp only [ρ', V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hW : localCircuit (word.map (letterInMediatorBasis Q)) = Vᴴ * W * V :=
    circuitInMediatorBasis Q hQ word
  have hCirc : (Vᴴ * W * V) * (Vᴴ * (ctx.ω.matrix ⊗ₖ ρ) * V) * (Vᴴ * W * V)ᴴ =
      Vᴴ * (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * V := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc V Vᴴ, hR, Matrix.one_mul]
  have hPPT := all_mdiag_word_ppt ctx.ω ctx.hSep (word.map (letterInMediatorBasis Q))
    (by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact hDiag x hx)
    ρ' (hρ.conjTranspose_mul_mul_same Q)
  rw [hKron, hW, hCirc, traceRight_mediator_basis_invariant Q hQ.2] at hPPT
  exact hPPT


/-- Express a local letter between separate input and output mediator bases. -/
def letterBetweenMediatorBases
    (Qin Qout : CMatrix (Qubit × B) (Qubit × B)) : LocalLetter B → LocalLetter B
  | .siteA g => .siteA (((1 : CMatrix Qubit Qubit) ⊗ₖ Qout)ᴴ * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Qin))
  | .siteB g => .siteB (((1 : CMatrix Qubit Qubit) ⊗ₖ Qout)ᴴ * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Qin))

/-- In coordinate bases, the letter permutes mediator rays with a local unitary
assigned to each incoming ray. -/
def IsMediatorRayPermutation (l : LocalLetter B) : Prop :=
  ∃ (π : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
    (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
    ∀ a i b j, (match l with | .siteA g => g (a, i) (b, j) | .siteB h => h (a, i) (b, j)) =
      if i = π j then U j a b else 0

/-- A sequence of mediator bases matched at every interface, allowing both changes of
basis and permutations of the rays. -/
inductive MediatorRayRoute :
    List (LocalLetter B) → CMatrix (Qubit × B) (Qubit × B) →
    CMatrix (Qubit × B) (Qubit × B) → Prop
  | nil (Q) (unitary : Qᴴ * Q = 1) : MediatorRayRoute [] Q Q
  | cons (letter) (word) (Qin Qmid Qout)
      (unitary : Qinᴴ * Qin = 1)
      (permutes : IsMediatorRayPermutation (letterBetweenMediatorBases Qin Qmid letter))
      (tail : MediatorRayRoute word Qmid Qout) : MediatorRayRoute (letter :: word) Qin Qout

private abbrev liftBasis (Q : CMatrix (Qubit × B) (Qubit × B)) : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  (1 : CMatrix Path Path) ⊗ₖ Q

omit [Nonempty B] in
private theorem liftBasis_unitary (Q : CMatrix (Qubit × B) (Qubit × B)) (hu : Qᴴ * Q = 1) :
    (liftBasis Q)ᴴ * liftBasis Q = 1 := by
  simp only [liftBasis, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hu, Matrix.one_kronecker_one]

omit [Nonempty B] in
private theorem letterBetweenMediatorBases_lift
    (Qin Qout : CMatrix (Qubit × B) (Qubit × B)) (l : LocalLetter B) :
    (letterBetweenMediatorBases Qin Qout l).toMatrix = (liftBasis Qout)ᴴ * l.toMatrix * liftBasis Qin := by
  cases l <;> simp only [letterBetweenMediatorBases, LocalLetter.toMatrix, liftBasis,
    ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
    ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
    ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
    localLiftA_kronecker, localLiftB_kronecker, Matrix.one_kronecker_one]

omit [Nonempty B] in
private theorem mediatorRayRoute_circuit (word : List (LocalLetter B))
    (Qin Qout : CMatrix (Qubit × B) (Qubit × B)) (h : MediatorRayRoute word Qin Qout) :
    Qinᴴ * Qin = 1 ∧ Qoutᴴ * Qout = 1 ∧
    ∃ w : List (LocalLetter B), (∀ l ∈ w, IsMediatorRayPermutation l) ∧
      localCircuit w = (liftBasis Qout)ᴴ * localCircuit word * liftBasis Qin := by
  induction h with
  | nil Q hQ =>
    refine ⟨hQ, hQ, [], fun l hl => (List.not_mem_nil hl).elim, ?_⟩
    simp only [localCircuit, Matrix.mul_one, liftBasis_unitary Q hQ]
  | cons l w Qi Qm Qo hQ hp ht ih =>
    obtain ⟨hm, ho, w', hl, hEq⟩ := ih
    refine ⟨hQ, ho, letterBetweenMediatorBases Qi Qm l :: w', ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp
      · exact hl a ha
    · rw [localCircuit, localCircuit, hEq, letterBetweenMediatorBases_lift]
      have hc := mul_eq_one_comm.mp (liftBasis_unitary Qm hm)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (liftBasis Qm) (liftBasis Qm)ᴴ, hc, Matrix.one_mul]

/-- Arbitrary-depth PPT for a compatible product-ray route, with independent
input and output mediator bases and no restriction on input coherence. -/
theorem r3_full_word_ppt_of_mediator_ray_route (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (Qin Qout : CMatrix (Qubit × B) (Qubit × B))
    (h : MediatorRayRoute word Qin Qout)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨hi, ho, w, hEach, hW⟩ := mediatorRayRoute_circuit word Qin Qout h
  have hAll : ∀ l ∈ w, match (l : LocalLetter B) with
      | .siteA g => ∃ (σ : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
        (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
        ∀ a1 m1 a2 m2, g (a1, m1) (a2, m2) = if m1 = σ m2 then U m2 a1 a2 else 0
      | .siteB g => ∃ (σ : (Qubit × B) ≃ (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
        (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
        ∀ a1 m1 a2 m2, g (a1, m1) (a2, m2) = if m1 = σ m2 then U m2 a1 a2 else 0 := by
    intro l hl
    cases l <;> exact hEach _ hl
  obtain ⟨σ, U, V, _, _, hForm⟩ := localCircuit_monomial_local_controlled w hAll
  let ρ' := Qinᴴ * ρ * Qin
  let Xi := liftBasis Qin
  let Xo := liftBasis Qout
  let W := localCircuit word
  change localCircuit w = Xoᴴ * W * Xi at hW
  have hPPT := monomial_local_controlled_ppt ctx.ω.matrix ctx.hSep ρ'
    (hρ.conjTranspose_mul_mul_same Qin) (localCircuit w) σ U V hForm
  have hρ' : ctx.ω.matrix ⊗ₖ ρ' = Xiᴴ * (ctx.ω.matrix ⊗ₖ ρ) * Xi := by
    simp only [ρ', Xi, liftBasis, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hI : Xi * Xiᴴ = 1 := mul_eq_one_comm.mp (liftBasis_unitary Qin hi)
  have hAll' : (Xoᴴ * W * Xi) * (Xiᴴ * (ctx.ω.matrix ⊗ₖ ρ) * Xi) * (Xoᴴ * W * Xi)ᴴ =
      Xoᴴ * (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * Xo := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Xi Xiᴴ, hI, Matrix.one_mul]
  rw [hW, hρ', hAll', traceRight_mediator_basis_invariant Qout (mul_eq_one_comm.mp ho)] at hPPT
  exact hPPT


end R3Le2

/-- Assemble the literal threshold exclusion from the two full-word component-size returns. -/
theorem quantum_strict_b2_r3_not_gie_of_context_of_branches
    (m : Model) (ctx : QuantumContext B) (hNotB1 : ¬ IsDiagonalB1 ctx)
    (word : List (LocalLetter B)) (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (hGe3Return : ∀ (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian),
      (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) →
      (∃ c : GraphComp H hH, 3 ≤ (compSet H hH c).card) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef)
    (hLe2Return : ∀ (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian),
      (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) →
      (∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨H, hH, hDiag, hNe, _, hKern, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
  apply not_gie_of_ppt_return m
  rw [hOut]
  by_cases hLarge : ∃ c : GraphComp H hH, 3 ≤ (compSet H hH c).card
  · exact hGe3Return H hH hDiag hNe hKern hLarge
  · exact hLe2Return H hH hDiag hNe hKern (fun c => by
      have h : ¬ 3 ≤ (compSet H hH c).card := fun hc => hLarge ⟨c, hc⟩
      omega)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
