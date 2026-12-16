import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete

/-! Phase exclusion on prepared terminal columns and block-diagonal order histories. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinal

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIComplete

open private matterBlock matterBlock_mul temporal_pow_block outputOrderSign_hermitian from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_adjoint from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private row_orthogonal_of_projection_gram population_single reached_column_block
  clocked_population_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete
open private labelProj compressedEffect_as_weighted_sum commute_adjoint_right
  diagonal_mediator_commutes_label from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private physicalSign physicalSign_injective physicalSign_star from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish
open private terminal_population_contrast temporal_power_mem from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private site_powers_admitted from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem phase_zero_of_column_population (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j)
    (hPop : ∀ r, (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace = 0) :
    H i j = 0 := by
  have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    refine ⟨hPop, fun a => ?_⟩
    rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun b _ => by
      have hn : ¬ ((a,b) = j ∧ (a,b) = i) := fun h => hij (h.2.symm.trans h.1)
      simp [matUnit, hn]
  simpa only [trace_mul_matUnit] using ((hk _).1 hIn).2

private theorem terminal_row_gram (ctx : QuantumContext B) (r : Label B) :
    ∑ k, matterBlock ctx.T r k * (matterBlock ctx.T r k)ᴴ = (1 : Matter) := by
  have he := congrArg (fun W => matterBlock W r r) (ctx.hG_unit _ ctx.hT_mem).2
  change matterBlock (ctx.T * ctx.Tᴴ) r r = matterBlock 1 r r at he
  rw [matterBlock_mul] at he
  simp_rw [matterBlock_adjoint] at he
  rw [he]
  ext a b
  simp [matterBlock, Matrix.one_apply]

private theorem terminal_population_zero_of_prepared_projection_gram
    (ctx : QuantumContext B)
    (P : Matter) (hP : P.IsHermitian) (hIdem : P * P = P)
    (hSupport : ctx.ω.matrix * P = ctx.ω.matrix)
    (r i j : Label B) (hij : i ≠ j)
    (hProj : let A := matterBlock ctx.T r i * P; (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ) :
    (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace = 0 := by
  let A (k : Label B) := matterBlock ctx.T r k
  let Q : Fin 2 → Matter := fun t => if t = 0 then P else 1 - P
  let C (k : Label B × Fin 2) := A k.1 * Q k.2
  have hQ (t : Fin 2) : (Q t)ᴴ = Q t ∧ Q t * Q t = Q t := by
    fin_cases t
    · simpa [Q] using And.intro hP.eq hIdem
    · change (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P
      constructor
      · simp [Matrix.conjTranspose_sub, hP.eq]
      · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hIdem,
          sub_self, sub_zero]
  have hGram (k : Label B) (t : Fin 2) : C (k,t) * (C (k,t))ᴴ = A k * Q t * (A k)ᴴ := by
    change (A k * Q t) * (A k * Q t)ᴴ = _
    rw [Matrix.conjTranspose_mul, (hQ t).1, ← Matrix.mul_assoc, Matrix.mul_assoc (A k),
      (hQ t).2]
  have hRow : ∑ k, C k * (C k)ᴴ = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hGram]
    calc
      _ = ∑ k, A k * (Q 0 + Q 1) * (A k)ᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by
        have hSum : Q 0 + Q 1 = 1 := by
          change P + (1 - P) = 1
          abel
        simpa only [hSum, Matrix.mul_one] using terminal_row_gram ctx r
  have hOrth (t : Fin 2) : (A i * P)ᴴ * C (j,t) = 0 := by
    have hne : (i, (0 : Fin 2)) ≠ (j,t) := fun h => hij (congrArg Prod.fst h)
    have h := row_orthogonal_of_projection_gram C (i,0) (j,t) hne hRow hProj
    exact h
  have hTotal : (A i * P)ᴴ * A j = 0 := by
    have hSplit : C (j,0) + C (j,1) = A j := by
      change A j * P + A j * (1 - P) = A j
      simp [Matrix.mul_sub]
    rw [← hSplit, Matrix.mul_add, hOrth, hOrth, add_zero]
  rw [population_single, Matrix.trace_mul_cycle]
  change (((A i)ᴴ * A j) * ctx.ω.matrix).trace = 0
  have hTrace : (((A i)ᴴ * A j) * ctx.ω.matrix).trace =
      (((A i * P)ᴴ * A j) * ctx.ω.matrix).trace := by
    rw [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc P, Matrix.mul_assoc P,
      Matrix.trace_mul_comm P, Matrix.mul_assoc ((A i)ᴴ * A j), hSupport]
  rw [hTrace, hTotal, Matrix.zero_mul, Matrix.trace_zero]

/-- Projection range Grams on the prepared support suffice for phase silence.
The unprepared part of a terminal arm may have a nonprojection range Gram. -/
theorem ctx_phase_zero_of_prepared_projection_gram_column
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (P : Matter) (hP : P.IsHermitian) (hIdem : P * P = P)
    (hSupport : ctx.ω.matrix * P = ctx.ω.matrix)
    (i j : Label B) (hij : i ≠ j)
    (hProj : ∀ r, let A := matterBlock ctx.T r i * P; (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ) :
    H i j = 0 :=
  phase_zero_of_column_population ctx H hk i j hij fun r =>
    terminal_population_zero_of_prepared_projection_gram ctx P hP hIdem hSupport r i j hij
      (hProj r)

private theorem terminal_order_population_sum_zero
    (ctx : QuantumContext B) (M : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      M ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hij : i ≠ j) (c : Qubit) :
    ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = c),
      (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace = 0 := by
  let F (r : Label B) := (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace
  let S (d : Qubit) := ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = d), F r
  have hOrder (d : Qubit) : d = 0 ∨ d = 1 := by fin_cases d <;> decide
  have hAdd : S 0 + S 1 = ∑ r, F r := by
    have hFilter : Finset.univ.filter (fun r : Label B => r.1 = 1) =
        Finset.univ.filter (fun r : Label B => ¬ r.1 = 0) := by
      ext r
      rcases hOrder r.1 with h | h <;> simp [h]
    dsimp only [S]
    rw [hFilter, Finset.sum_filter_add_sum_filter_not]
  have hTotal : (∑ r, F r) = 0 := by
    dsimp only [F]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul,
      sum_compressedEffect_univ _ ctx.ω.trace_one _ (ctx.hG_unit _ ctx.hT_mem).1,
      trace_mul_matUnit, Matrix.one_apply_ne hij]
  have hSub : S 0 - S 1 = ∑ r : Label B, physicalSign r.1 * F r := by
    simp only [S, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases hOrder r.1 with h | h <;> simp [h, physicalSign]
  have hContrast : (∑ r : Label B, physicalSign r.1 * F r) = 0 := by
    have h := terminal_population_contrast ctx M f hCompare (matUnit j i)
    rw [trace_mul_matUnit, Matrix.diagonal_apply_ne _ hij, mul_zero] at h
    exact h
  have ha := hAdd.trans hTotal
  have hs := hSub.trans hContrast
  change S c = 0
  fin_cases c
  · change S 0 = 0
    linear_combination (ha + hs) / 2
  · change S 1 = 0
    linear_combination (ha - hs) / 2

/-- Every phase-incident terminal column needs two nonprojection prepared
arms in the same physical output order. This follows from the literal
reached comparison and holds for arbitrary ranks and overlap matrices. -/
theorem ctx_phase_requires_two_nonprojection_prepared_arms_same_order
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (M : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      M ⊗ₖ Matrix.diagonal f)
    (P : Matter) (hP : P.IsHermitian) (hIdem : P * P = P)
    (hSupport : ctx.ω.matrix * P = ctx.ω.matrix)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0) :
    ∃ r s : Label B, r ≠ s ∧ r.1 = s.1 ∧
      (let A := matterBlock ctx.T r i * P; (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) ∧
      (let A := matterBlock ctx.T s i * P; (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) := by
  let F (r : Label B) := (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace
  have hNonzero : ∃ r, F r ≠ 0 := by
    by_contra! h
    exact he (phase_zero_of_column_population ctx H hk i j hij h)
  obtain ⟨r, hr⟩ := hNonzero
  have hSecond : ∃ s, r ≠ s ∧ s.1 = r.1 ∧ F s ≠ 0 := by
    by_contra! h
    have hz : ∑ s ∈ Finset.univ.filter (fun s : Label B => s.1 = r.1), F s = 0 :=
      terminal_order_population_sum_zero ctx M f hCompare i j hij r.1
    rw [Finset.sum_eq_single r] at hz
    · exact hr hz
    · intro s hs hne
      exact h s hne.symm (Finset.mem_filter.mp hs).2
    · simp
  obtain ⟨s, hrs, hsOrder, hs⟩ := hSecond
  refine ⟨r, s, hrs, hsOrder.symm, ?_, ?_⟩
  · exact fun h => hr (terminal_population_zero_of_prepared_projection_gram
      ctx P hP hIdem hSupport r i j hij h)
  · exact fun h => hs (terminal_population_zero_of_prepared_projection_gram
      ctx P hP hIdem hSupport s i j hij h)

/-- A column with at most one nonprojection prepared arm in each physical
order is phase silent, including when those arms have arbitrary rank. -/
theorem ctx_phase_zero_of_unique_nonprojection_prepared_arm
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (M : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      M ⊗ₖ Matrix.diagonal f)
    (P : Matter) (hP : P.IsHermitian) (hIdem : P * P = P)
    (hSupport : ctx.ω.matrix * P = ctx.ω.matrix)
    (i j : Label B) (hij : i ≠ j)
    (hUnique : ∀ r s : Label B, r.1 = s.1 →
      (let A := matterBlock ctx.T r i * P; (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) →
      (let A := matterBlock ctx.T s i * P; (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) → r = s) :
    H i j = 0 := by
  by_contra he
  obtain ⟨r,s,hrs,hOrder,hr,hs⟩ := ctx_phase_requires_two_nonprojection_prepared_arms_same_order
    ctx H hk M f hCompare P hP hIdem hSupport i j hij he
  exact hrs (hUnique r s hOrder hr hs)

private def clockMatrixSpan (ctx : QuantumContext B) (a b : Qubit) : Submodule ℂ Matter :=
  Submodule.span ℂ (Set.range (clockedMatter ctx a b))

private theorem overlap_zero_of_clock_moments (ctx : QuantumContext B) (a b : Qubit)
    (O : Matter) (hMoment : ∀ n : ℕ, (clockedMatter ctx a b n * O).trace = 0)
    (hSpan : Oᴴ ∈ clockMatrixSpan ctx a b) : O = 0 := by
  let L : Matter →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * O).trace
      map_add' := fun M N => by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun z M => by simp [Matrix.trace_smul] }
  have hLe : clockMatrixSpan ctx a b ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hMoment n)
  have hZero : (Oᴴ * O).trace = 0 := hLe hSpan
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((Matrix.trace_mul_comm O Oᴴ).trans hZero)

private theorem terminal_overlap_clock_trace_zero
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i : Label B) (he : H y x ≠ 0)
    (hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0)
    (r s : Label B) (hrs : r ≠ s) (n : ℕ) :
    (clockedMatter ctx s.1 r.1 n * (matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ)).trace = 0 := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact ctx_clocked_inverse_pairings_zero_of_missing_arm ctx H hH hd hk
    x y i he hMissing n s r hrs.symm

/-- A missing phase-anchor arm forces an arbitrary raw overlap to vanish when
its adjoint is in the corresponding clock span. No positivity or normality
of the overlap and no invertibility of either arm is needed. -/
theorem ctx_terminal_overlap_zero_of_clock_span
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i : Label B) (he : H y x ≠ 0)
    (hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0)
    (r s : Label B) (hrs : r ≠ s)
    (hSpan : (matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ)ᴴ ∈
      Submodule.span ℂ (Set.range (clockedMatter ctx s.1 r.1))) :
    matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ = 0 :=
  overlap_zero_of_clock_moments ctx s.1 r.1 _
    (terminal_overlap_clock_trace_zero ctx H hH hd hk x y i he hMissing r s hrs) hSpan

private theorem terminal_arm_projection_of_orthogonal (ctx : QuantumContext B)
    (i r : Label B)
    (hRaw : ∀ s, r ≠ s → matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ = 0) :
    let A := matterBlock ctx.T r i
    (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by
  let A (s : Label B) := matterBlock ctx.T s i
  have hCol : ∑ s, (A s)ᴴ * A s = (1 : Matter) := by
    have h := congrArg (fun W => matterBlock W i i) (ctx.hG_unit _ ctx.hT_mem).1
    change matterBlock (ctx.Tᴴ * ctx.T) i i = matterBlock 1 i i at h
    rw [matterBlock_mul] at h
    simp_rw [matterBlock_adjoint] at h
    change (∑ s, (A s)ᴴ * A s) = matterBlock 1 i i at h
    rw [h]
    ext u v
    simp [matterBlock, Matrix.one_apply]
  change (A r * (A r)ᴴ) * (A r * (A r)ᴴ) = A r * (A r)ᴴ
  have hPart : A r * (A r)ᴴ * A r = A r := by
    have h := congrArg (fun M : Matter => A r * M) hCol
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, Matrix.mul_one] at h
    rw [Finset.sum_eq_single r] at h
    · exact h
    · intro s _ hs
      rw [hRaw s hs.symm, Matrix.zero_mul]
    · simp
  rw [← Matrix.mul_assoc, hPart]

/-- A nonprojection arm at a column missing a phase-anchor arm necessarily
has a nonzero overlap with another arm that is invisible to every reverse
clock moment. The witness comes from the same column and nonprojection arm. -/
theorem ctx_nonprojection_arm_has_clock_invisible_overlap
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i r : Label B) (he : H y x ≠ 0)
    (hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0)
    (hBad : let A := matterBlock ctx.T r i; (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) :
    ∃ s : Label B, r ≠ s ∧
      let O := matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ
      O ≠ 0 ∧ ∀ n : ℕ, (clockedMatter ctx s.1 r.1 n * O).trace = 0 := by
  have hExist : ∃ s : Label B, r ≠ s ∧ matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ ≠ 0 := by
    by_contra! h
    exact hBad (terminal_arm_projection_of_orthogonal ctx i r h)
  obtain ⟨s, hrs, hNe⟩ := hExist
  exact ⟨s, hrs, hNe, terminal_overlap_clock_trace_zero ctx H hH hd hk x y i he hMissing r s hrs⟩

/-- When all raw overlaps of a column are seen by the corresponding inverse
clock spans, no phase is incident to that column. The spans can differ with
the physical order of each pair. -/
theorem ctx_phase_zero_of_clock_span_column
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i j : Label B) (he : H y x ≠ 0) (hij : i ≠ j)
    (hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0)
    (hSpan : ∀ r s : Label B, r ≠ s →
      (matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ)ᴴ ∈
        Submodule.span ℂ (Set.range (clockedMatter ctx s.1 r.1))) :
    H i j = 0 := by
  apply ctx_phase_zero_of_projection_gram_column ctx H hk i j hij
  intro r
  exact terminal_arm_projection_of_orthogonal ctx i r (fun s hrs =>
    ctx_terminal_overlap_zero_of_clock_span ctx H hH hd hk x y i he hMissing r s hrs (hSpan r s hrs))

/-- For a faithful preparation, the reached comparison makes any raw
overlap across distinct physical output orders vanish, even when both
arms are singular. -/
theorem ctx_faithful_terminal_cross_order_overlap_zero
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix)
    (K : Matter) (hK : K.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i r s : Label B) (hrs : r.1 ≠ s.1) :
    matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ = 0 := by
  obtain ⟨Q,hQ⟩ := hω.exists_right_inv
  let A (q : Label B) := matterBlock ctx.T q i
  have hAt (q : Label B) : physicalSign q.1 • A q = f i • (A q * K) := by
    have h := congrArg (fun M : Matter => M * Q)
      (reached_column_block ctx (K * ctx.ω.matrix) f hCompare q i)
    simpa only [A, Matrix.smul_mul, Matrix.mul_assoc, hQ, Matrix.mul_one] using h
  have hLeft : physicalSign r.1 • (A r * (A s)ᴴ) = f i • (A r * K * (A s)ᴴ) := by
    simpa only [Matrix.smul_mul] using congrArg (fun M : Matter => M * (A s)ᴴ) (hAt r)
  have hRight : physicalSign s.1 • (A r * (A s)ᴴ) = f i • (A r * K * (A s)ᴴ) := by
    have h := congrArg (fun M : Matter => A r * Mᴴ) (hAt s)
    simpa only [Matrix.conjTranspose_smul, physicalSign_star, hf, Matrix.conjTranspose_mul,
      hK.eq, Matrix.mul_smul, Matrix.mul_assoc] using h
  exact (smul_eq_zero.mp (show
    (physicalSign r.1 - physicalSign s.1) • (A r * (A s)ᴴ) = 0 by
      rw [sub_smul, hLeft, hRight, sub_self])).resolve_left
    (sub_ne_zero.mpr (fun h => hrs (physicalSign_injective h)))

private theorem faithful_terminal_overlap_clock_trace_zero
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0)
    (i r s : Label B) (hrs : r ≠ s) (n : ℕ) :
    (clockedMatter ctx s.1 r.1 n * (matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ)).trace = 0 := by
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB ^ n
  let Z : Gate B := outputOrderSign Prod.fst
  have hCrossPop : ∃ k i j : Label B, i.1 ≠ j.1 ∧ compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by
    have hSome : ∃ k, (compressedEffect ctx.ω.matrix ctx.T k * matUnit y x).trace ≠ 0 := by
      by_contra! h
      exact he (phase_zero_of_column_population ctx H hk x y
        (fun hxy => hCross (congrArg Prod.fst hxy)) h)
    obtain ⟨k,hk⟩ := hSome
    exact ⟨k,x,y,hCross,by simpa only [trace_mul_matUnit] using hk⟩
  have hD : Commute Z D := by
    show Z * D = D * Z
    ext ⟨p,u⟩ ⟨q,v⟩
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : u = v
    · subst v
      exact mul_comm _ _
    · have hEntry := congrFun (congrFun (temporal_pow_block ctx n u v) p) q
      have hZero : D (p,u) (q,v) = 0 := by simpa [D, matterBlock, h] using hEntry
      simp [hZero]
  have hInv := ctx_full_rank_twisted_inverse_diagonal_of_cross ctx hω K f hCompare hCrossPop
    Dᴴ 1 (commute_adjoint_right _ _ (outputOrderSign_hermitian Prod.fst) hD)
    (ctx.hG_adj _ (temporal_power_mem ctx n)) (Commute.one_right _) ctx.hG_one i r s hrs
  have hEntry := clocked_population_single ctx ctx.Tᴴ n i s r
  rw [trace_mul_matUnit] at hEntry
  change compressedEffect ctx.ω.matrix (ctx.Tᴴ * D) i r s = _ at hEntry
  simp only [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hInv
  rw [hInv, matterBlock_adjoint, matterBlock_adjoint, Matrix.conjTranspose_conjTranspose] at hEntry
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact hEntry.symm

/-- In the faithful case, every nonprojection range Gram requires a
nonzero clock-invisible overlap in its own physical output order. Both
arms of the cross-order phase anchor may be present in the column. -/
theorem ctx_faithful_nonprojection_arm_has_same_order_clock_invisible_overlap
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (hK : K.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0)
    (i r : Label B)
    (hBad : let A := matterBlock ctx.T r i; (A * Aᴴ) * (A * Aᴴ) ≠ A * Aᴴ) :
    ∃ s : Label B, r ≠ s ∧ r.1 = s.1 ∧
      let O := matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ
      O ≠ 0 ∧ ∀ n : ℕ, (clockedMatter ctx r.1 r.1 n * O).trace = 0 := by
  have hExist : ∃ s : Label B, r ≠ s ∧ matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ ≠ 0 := by
    by_contra! h
    exact hBad (terminal_arm_projection_of_orthogonal ctx i r h)
  obtain ⟨s,hrs,hNe⟩ := hExist
  have hOrder : r.1 = s.1 := by
    by_contra hn
    exact hNe (ctx_faithful_terminal_cross_order_overlap_zero ctx hω K hK f hf hCompare i r s hn)
  refine ⟨s,hrs,hOrder,hNe,fun n => ?_⟩
  simpa only [← hOrder] using
    faithful_terminal_overlap_clock_trace_zero ctx hω H hk K f hCompare x y hCross he i r s hrs n

/-- Same-order clock visibility closes a faithful terminal column with
arbitrary overlaps, including when both cross-order anchor arms appear. -/
theorem ctx_faithful_phase_zero_of_same_order_clock_span_column
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (hK : K.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0)
    (i j : Label B) (hij : i ≠ j)
    (hSpan : ∀ r s : Label B, r ≠ s → r.1 = s.1 →
      (matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ)ᴴ ∈
        Submodule.span ℂ (Set.range (clockedMatter ctx r.1 r.1))) :
    H i j = 0 := by
  apply ctx_phase_zero_of_projection_gram_column ctx H hk i j hij
  intro r
  by_contra hBad
  obtain ⟨s,hrs,hSame,hNe,hMoment⟩ :=
    ctx_faithful_nonprojection_arm_has_same_order_clock_invisible_overlap ctx hω H hk
      K hK f hf hCompare x y hCross he i r hBad
  exact hNe (overlap_zero_of_clock_moments ctx r.1 r.1 _ hMoment (hSpan r s hrs hSame))

private def labelCommutator (E : Gate B) : Gate B →ₗ[ℂ] Gate B where
  toFun X := X * E - E * X
  map_add' X Y := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' z X := by simp [smul_sub]

/-- Arbitrary matter matrices are allowed in the diagonal label blocks of
the history. Commutation along the entire backward orbit with one label
projection suffices to silence the corresponding terminal population on
every cross-order probe. -/
theorem ctx_cross_population_zero_of_label_block_order_history
    (ctx : QuantumContext B) (k i j : Label B) (hij : i.1 ≠ j.1)
    (hBack : ∀ n : ℕ, Commute
      ((ctx.Tᴴ ^ n) * outputOrderSign Prod.fst * (ctx.Tᴴ ^ n)ᴴ)
      ((1 : Matter) ⊗ₖ Matrix.single k k 1)) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  let Z : Gate B := outputOrderSign Prod.fst
  let E : Gate B := labelProj k
  let Ω : Gate B := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
  have hu := ctx.hG_unit _ ctx.hT_mem
  have hHist : labelCommutator E (ctx.T * Z * ctx.Tᴴ) = 0 := by
    have hh := inverse_word_annihilation_of_forward_powers ctx.Tᴴ (1 : Gate B)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.1)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
      (labelCommutator E) Z (fun n => by
        simp only [Matrix.one_mul]
        exact sub_eq_zero.mpr (hBack n).eq)
    simpa only [Matrix.one_mul, Matrix.conjTranspose_conjTranspose] using hh
  have hMove : Commute Z (ctx.Tᴴ * E * ctx.T) := by
    have he := congrArg (fun X : Gate B => ctx.Tᴴ * X * ctx.T)
      (sub_eq_zero.mp hHist : (ctx.T * Z * ctx.Tᴴ) * E = E * (ctx.T * Z * ctx.Tᴴ))
    calc
      _ = ctx.Tᴴ * ((ctx.T * Z * ctx.Tᴴ) * E) * ctx.T := by
        simp only [← Matrix.mul_assoc, hu.1, Matrix.one_mul]
      _ = ctx.Tᴴ * (E * (ctx.T * Z * ctx.Tᴴ)) * ctx.T := he
      _ = _ := by
        simp only [Matrix.mul_assoc, hu.1, Matrix.mul_one]
  have hΩ : Commute Z Ω := by
    show Z * Ω = Ω * Z
    ext ⟨p,u⟩ ⟨q,v⟩
    by_cases h : u = v
    · subst v
      simp [Z, Ω, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply, mul_comm]
    · simp [Z, Ω, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply, h]
  have hWeighted := hMove.mul_right hΩ
  rw [compressedEffect_as_weighted_sum]
  apply Finset.sum_eq_zero
  intro p _
  have he := congrFun (congrFun hWeighted.eq (p,i)) (p,j)
  let a := (ctx.Tᴴ * E * ctx.T * Ω) (p,i) (p,j)
  have hSign : physicalSign i.1 * a = physicalSign j.1 * a := by
    rw [mul_comm (physicalSign j.1)]
    simpa only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_apply_eq, physicalSign, a] using he
  exact (mul_eq_zero.mp (show (physicalSign i.1 - physicalSign j.1) * a = 0 by
    rw [sub_mul, hSign, sub_self])).resolve_left
      (sub_ne_zero.mpr (fun h => hij (physicalSign_injective h)))

/-- The strict cross-order phase cannot coexist with an order history that
stays block diagonal in mediator labels, even if its matter blocks are
nonscalar and change at every step. -/
theorem ctx_no_cross_phase_of_label_block_order_history
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hBack : ∀ (k : Label B) (n : ℕ), Commute
      ((ctx.Tᴴ ^ n) * outputOrderSign Prod.fst * (ctx.Tᴴ ^ n)ᴴ)
      ((1 : Matter) ⊗ₖ Matrix.single k k 1)) : False := by
  apply he
  apply phase_zero_of_column_population ctx H hk x y
    (fun h => hCross (congrArg Prod.fst h))
  intro k
  rw [trace_mul_matUnit]
  exact ctx_cross_population_zero_of_label_block_order_history ctx k x y hCross (hBack k)

omit [Fintype B] [Nonempty B] in
private theorem physical_order_sign_eq_projector :
    outputOrderSign (M := Label B) Prod.fst =
      (2 : ℂ) • ((1 : Matter) ⊗ₖ orderProj (B := B) 0) - 1 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q
  · subst q
    by_cases hi : i = j
    · subst j
      by_cases ho : i.1 = 0 <;>
        norm_num [outputOrderSign, orderProj, Matrix.kroneckerMap_apply, ho]
    · simp [outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hi]
  · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp]

private theorem label_commute_from_backward_projector
    (ctx : QuantumContext B) (k : Label B) (n : ℕ)
    (hBack : Commute
      ((ctx.Tᴴ ^ n) * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ ^ n)ᴴ)
      ((1 : Matter) ⊗ₖ Matrix.single k k 1)) :
    Commute ((ctx.Tᴴ ^ n) * outputOrderSign Prod.fst * (ctx.Tᴴ ^ n)ᴴ)
      ((1 : Matter) ⊗ₖ Matrix.single k k 1) := by
  let W := ctx.Tᴴ ^ n
  let P : Gate B := (1 : Matter) ⊗ₖ orderProj 0
  let E : Gate B := labelProj k
  have hW := (ctx.hG_unit _ (site_powers_admitted ctx _ ctx.hT_mem n)).2
  change Commute (W * outputOrderSign Prod.fst * Wᴴ) E
  rw [physical_order_sign_eq_projector]
  change Commute (W * ((2 : ℂ) • P - 1) * Wᴴ) E
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW]
  change Commute (W * P * Wᴴ) E at hBack
  show ((2 : ℂ) • (W * P * Wᴴ) - 1) * E = E * ((2 : ℂ) • (W * P * Wᴴ) - 1)
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hBack.eq,
    Matrix.one_mul, Matrix.mul_one]

/-- In a mixed phase of paired cross rank at least seven, the backward
history must contain a projector that is both non-mediator and coupled
across labels. The other iterates may have arbitrary matter blocks. -/
theorem ctx_mixed_phase_requires_nonmediator_label_coupled_history
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y u v : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (huv : u.1 = v.1)
    (hxy : H y x ≠ 0) (he : H v u ≠ 0) :
    ∃ n : ℕ, let P := (ctx.Tᴴ ^ n) * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ ^ n)ᴴ
      (¬ ∃ D : BusMat B, P = (1 : Matter) ⊗ₖ D) ∧
      ∃ k : Label B, ¬ Commute P ((1 : Matter) ⊗ₖ Matrix.single k k 1) := by
  by_contra h
  have hCross : y.1 ≠ x.1 := by simp [hx,hy]
  apply ctx_no_cross_phase_of_label_block_order_history ctx H hk y x hCross hxy
  intro k n
  apply label_commute_from_backward_projector ctx k n
  by_cases hMed : ∃ D : BusMat B,
      (ctx.Tᴴ ^ n) * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ ^ n)ᴴ =
        (1 : Matter) ⊗ₖ D
  · obtain ⟨D,hD⟩ := hMed
    have hDiag := ctx_mixed_phase_mediator_order_transport_diagonal ctx H hH hd hk hr
      x y u v hx hy huv hxy he _ (site_powers_admitted ctx _ ctx.hT_mem n) 0 D hD
    rw [hD, hDiag]
    exact diagonal_mediator_commutes_label _ _ k
  · by_contra hk
    exact h ⟨n,hMed,k,hk⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinal
