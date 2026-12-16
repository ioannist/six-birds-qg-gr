import SixBirdsQGGR.Verdict.HeadlineFreeMatter
import SixBirdsQGGR.Verdict.NativeEffectCommutators
import SixBirdsQGGR.Mediation.MixedComparison

/-! Structural reduction, partial-transpose calculus, quantitative relaxation bridge,
rank-≤3 PPT (`Lemma E+`), inter-order transport (`Theorem CROSS-4`), and arbitrary-`n`
Sub-Theorem B1 reductions (`Theorem B1-Pure` / `p6914` §3 and `Theorem B1-r4`) for the
single remaining headline `.shadowG` decision bit
`Membership (OriginalDisjointControl.row .gpt) .shadowG`.

Sections:
1. PPT implies zero negativity, contradicting headline `GIE+`, plus the exact
   reduction `headline_shadowG_data` combining `HeadlineShadowGDomain`,
   `HeadlineFreeMatter`, and `HeadlineDisjointScope`.
2. Exact partial-transpose identities on `Whole M = (Qubit × Qubit) × M`
   (arbitrary-depth `PT-Chain` step laws) and **Theorem A**: a universal depth-2
   PPT theorem covering every separable two-qubit state `ω` (all operator-Schmidt
   ranks `r ∈ {1, 2, 3, 4}`), arbitrary finite mediator `M`, and every
   real-gaugeable one-phase shadow `L = D + ℝ H`.
3. **Quantitative Relaxation Bridge:** Any PSD slack `E` with `ρ^{Γ_B} + E ≥ 0`
   satisfies `negativity(ρ^{Γ_B}) ≤ Tr(E)`; specialized to `E = ε (ρ_A ⊗ I_B)`
   with `2 ε ≤ 11/1000` (`ε ≤ 11/2000`), this contradicts headline `GIE+`.
4. **`Lemma E` & `Lemma E+`:** Every two-qubit PSD matrix admitting a nonzero
   Hermitian annihilating slice `Tr_A((N ⊗ I_B) ρ) = 0` (equivalently
   `det C(ρ) = 0`, operator-Schmidt rank `≤ 3`) is PPT, contradicting `GIE+`.
5. **`Theorem CROSS-4`:** Arbitrary finite `Bus` (`n = 2 |Bus|`): full 4D crossed
   annihilation on inter-order units `Y ⊗ E_{(0,s1),(1,s2)}` forces
   `g (I_A ⊗ P_0) gᴴ = I_A ⊗ Q_0` with `Q_0` a Hermitian projection on `M`.
6. **`Lemma R`, `Theorem B1-Pure` (arbitrary finite `M`, arbitrary depth `k`,
   mechanizing `p6914` §3), and `Theorem B1-r4` (block-monomiality for full 4D
   `A`-slice span at arbitrary finite `M`).**
7. **Order-Preserving B2 → B1 Collapse (Astra Consultation #2 §3):** Exact trace
   duality for compressed native population effects `D_j(T)` and the 3-line
   collapse proving that whenever `T` transports `P_0` onto a subset `S` of
   physical output labels, `P_0 ∈ span_ℝ {D_j(T)}`, ruling out strict B2.
8. **P6963 Bare-Word & Inverse Annihilation Extraction from `DynamicsThroughG`:**
   Purely algebraic finite-dimensional recurrence (`linear_vanish_of_pos_powers`),
   bare-word extraction (`bare_word_annihilation_of_post_terminal`), inverse-word
   closure (`inverse_word_annihilation_of_forward_powers`), and direct wiring to
   literal `DynamicsThroughG m` (`dynamicsThroughG_bare_word_eq`) covering both
   `.qft` and `.quantum`.
9. **`P7002` Spectral-Width Local-Gate Rigidity:** `PosSemidef`-characterized
   extreme-eigenvalue calculus (`specMax`/`specMin`), unitary/scalar/Gram
   invariance (`specMax_conjTranspose_mul_eq`, `specMin_conjTranspose_mul_eq`),
   and `p7002_spectral_width_rigidity` for arbitrary finite bus `B` and arbitrary
   unitary bus histories `V₀, V₁` (feeding `.qft` transported-order induction
   and `.quantum` directly).
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: PPT contradicts `GIE+` and exact headline `.shadowG` reduction -/

theorem negativity_eq_zero_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hPos : A.PosSemidef) (htrace : Matrix.trace A = 1) :
    negativity A = 0 := by
  rw [negativity_eq_sum_negative A hPos.isHermitian htrace]
  apply Finset.sum_eq_zero
  intro i _
  have hnonneg : 0 ≤ hPos.isHermitian.eigenvalues i := hPos.eigenvalues_nonneg i
  exact max_eq_left (neg_nonpos.mpr hnonneg)

theorem partialTranspose_trace {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (R : CMatrix (A × B) (A × B)) :
    Matrix.trace (Classification.partialTranspose R) = Matrix.trace R := by
  simp only [Matrix.trace, Matrix.diag_apply, Classification.partialTranspose]

theorem not_gie_of_ppt (m : Model)
    (hPPT : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  intro hgie
  have htr : Matrix.trace (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix) = 1 := by
    rw [partialTranspose_trace]
    exact (FrozenCarrier.nativeOutput m.core m.point).marginalRight.trace_one
  have hzero : entanglementSignal m = 0 :=
    negativity_eq_zero_of_posSemidef _ hPPT htr
  change (1 / 100 : ℝ) + 1 / 1000 < entanglementSignal m at hgie
  rw [hzero] at hgie
  norm_num at hgie

/-- All verified necessary structural conditions on any headline `.shadowG` model
for `OriginalDisjointControl.row kappa`. -/
structure HeadlineShadowGData (kappa : Comparator) (m : Model) : Prop where
  direct_none : m.core.direct = none
  shared_word : SharedWordLaw m
  mediator_free : m.domain.mediator = none
  target_fixed : ∃ target, m.domain.target = some target
  matter_fixed : m.domain.matter = some m.point.matter
  matter_separable : Classification.SeparableMatrix m.point.matter.matrix
  background_q_or_qft : m.core.background = .quantum ∨ m.core.background = .qft
  dynamics_through_G : DynamicsThroughG m
  base_lawful : ∃ d : Package m, BaseLawful m d
  gie_pos : (1 / 100 : ℝ) + 1 / 1000 < entanglementSignal m

theorem headline_shadowG_data (kappa : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m) :
    HeadlineShadowGData kappa m := by
  have hdom := HeadlineShadowGDomain.headline_shadowG_domain kappa m hB hG
  have hshared := HeadlineDisjointScope.headline_certificate_has_shared_word kappa m hB .shadowG hG
  obtain ⟨R, hR⟩ := HeadlineFreeMatter.shadowG_matter_fixed kappa m hB hG
  have hpoint_matter : selected m.domain.matter m.point.matter := hB.1.2.1.1
  rw [hR] at hpoint_matter
  have hR_eq : m.point.matter = R := hpoint_matter
  have htemp : temporalKnown (OriginalDisjointControl.row kappa) := by
    change (Tri.pos : Tri) ≠ .unknown
    decide
  have hsep : Classification.SeparableMatrix m.point.matter.matrix :=
    (hB.2.1.2.2.2.1 htemp).2.2
  have hgie : (1 / 100 : ℝ) + 1 / 1000 < entanglementSignal m := hB.2.2.2.1
  exact
    { direct_none := hB.2.1.1.1
      shared_word := hshared
      mediator_free := hdom.1
      target_fixed := hdom.2.1
      matter_fixed := by rw [hR, hR_eq]
      matter_separable := hsep
      background_q_or_qft := hdom.2.2
      dynamics_through_G := hG.2.2.1
      base_lawful := hG.2.1
      gie_pos := hgie }

/-! ### Section 2: Partial-transpose calculus on `Whole M` and Theorem A (Depth-2 PPT) -/

section PartialTransposeCalculus

variable {M : Type*}

/-- Local gate on `A × M`, embedded into `Whole M = (Qubit × Qubit) × M`. -/
def embedA (g : CMatrix (Qubit × M) (Qubit × M)) : CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ g).submatrix agLayout agLayout

/-- Local gate on `B × M`, embedded into `Whole M = (Qubit × Qubit) × M`. -/
def embedB (h : CMatrix (Qubit × M) (Qubit × M)) : CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ h).submatrix bgLayout bgLayout

/-- Entrywise complex conjugate of a complex matrix. -/
def entryConj {ι : Type*} (X : CMatrix ι ι) : CMatrix ι ι :=
  fun i j => star (X i j)

/-- Partial transpose on register `B` inside `Whole M = (Qubit × Qubit) × M`. -/
def partialTransposeB (X : CMatrix (Whole M) (Whole M)) : CMatrix (Whole M) (Whole M) :=
  fun i j => X ((i.1.1, j.1.2), i.2) ((j.1.1, i.1.2), j.2)

/-- Partial transpose on register `M` inside `Whole M = (Qubit × Qubit) × M`. -/
def partialTransposeM (X : CMatrix (Whole M) (Whole M)) : CMatrix (Whole M) (Whole M) :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- Partial transpose on registers `B × M` inside `Whole M = (Qubit × Qubit) × M`. -/
def partialTransposeBM (X : CMatrix (Whole M) (Whole M)) : CMatrix (Whole M) (Whole M) :=
  fun i j => X ((i.1.1, j.1.2), j.2) ((j.1.1, i.1.2), i.2)

theorem embedA_apply (g : CMatrix (Qubit × M) (Qubit × M)) (i j : Whole M) :
    embedA g i j = if i.1.2 = j.1.2 then g (i.1.1, i.2) (j.1.1, j.2) else 0 := by
  simp only [embedA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  split_ifs <;> simp

theorem embedB_apply (h : CMatrix (Qubit × M) (Qubit × M)) (i j : Whole M) :
    embedB h i j = if i.1.1 = j.1.1 then h (i.1.2, i.2) (j.1.2, j.2) else 0 := by
  simp only [embedB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.coe_fn_mk]
  split_ifs <;> simp

theorem entryConj_conjTranspose {ι : Type*} (X : CMatrix ι ι) :
    (entryConj X)ᴴ = X.transpose := by
  ext i j
  simp [entryConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem partialTransposeBM_eq_comp (X : CMatrix (Whole M) (Whole M)) :
    partialTransposeBM X = partialTransposeM (partialTransposeB X) := rfl

theorem partialTransposeM_involutive (X : CMatrix (Whole M) (Whole M)) :
    partialTransposeM (partialTransposeM X) = X := rfl

theorem partialTransposeB_kronecker (ω : CMatrix Path Path) (ρ : CMatrix M M) :
    partialTransposeB (ω ⊗ₖ ρ) = Classification.partialTranspose ω ⊗ₖ ρ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rfl

theorem partialTransposeM_kronecker (ω : CMatrix Path Path) (ρ : CMatrix M M) :
    partialTransposeM (ω ⊗ₖ ρ) = ω ⊗ₖ ρ.transpose := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rfl

theorem partialTransposeBM_kronecker (ω : CMatrix Path Path) (ρ : CMatrix M M) :
    partialTransposeBM (ω ⊗ₖ ρ) = Classification.partialTranspose ω ⊗ₖ ρ.transpose := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rfl

variable [Fintype M]

theorem partialTraceRight_partialTransposeB (X : CMatrix (Whole M) (Whole M)) :
    Classification.partialTranspose (partialTraceRight X) =
      partialTraceRight (partialTransposeB X) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rfl

theorem partialTraceRight_partialTransposeM (X : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (partialTransposeM X) = partialTraceRight X := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rfl

theorem partialTraceRight_sub {A B : Type*} [Fintype B] (X Y : CMatrix (A × B) (A × B)) :
    partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
  ext a1 a2
  simp [partialTraceRight, Matrix.sub_apply, Finset.sum_sub_distrib]

private theorem sum_ite_eq_outer {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (f : α → β → ℂ) :
    (∑ x : α, ∑ y : β, if a = x then f x y else 0) = ∑ y : β, f a y := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_ite_eq_outer2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] (a : α) (f : α → β → γ → ℂ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, if a = x then f x y z else 0) = ∑ y : β, ∑ z : γ, f a y z := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_swap_pair {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 : ∀ a : α, (∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ b : β, f a b c d := by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]

private theorem sum_mv2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ x : α, ∑ c1 : β, ∑ c2 : γ, f x c1 c2) =
      ∑ c1 : β, ∑ c2 : γ, ∑ x : α, f x c1 c2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c1 _
  rw [Finset.sum_comm]

/-- `T_B` commutes with conjugation by any `A`-local gate `embedA g`. -/
theorem partialTransposeB_embedA_conj (g : CMatrix (Qubit × M) (Qubit × M))
    (X : CMatrix (Whole M) (Whole M)) :
    partialTransposeB (embedA g * X * (embedA g)ᴴ) =
      embedA g * partialTransposeB X * (embedA g)ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [partialTransposeB, Matrix.mul_apply, Matrix.conjTranspose_apply, embedA_apply]
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  trans (∑ a' : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
      g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m'')))
  · have hL : ∀ (a'' : Qubit) (b'' : Qubit) (m'' : M),
        (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
          (if b2 = b' then g (a1, m1) (a', m') else 0) * X ((a', b'), m') ((a'', b''), m'') *
            star (if b1 = b'' then g (a2, m2) (a'', m'') else 0)) =
        if b1 = b'' then
          ∑ a' : Qubit, ∑ m' : M,
            g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m''))
        else 0 := by
      intro a'' b'' m''
      by_cases hb1 : b1 = b''
      · subst hb1
        simp only [ite_true]
        apply Finset.sum_congr rfl; intro a' _
        rw [Finset.sum_eq_single b2]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hb1]
    simp only [hL]
    have hOuter : ∀ a'' : Qubit,
        (∑ b'' : Qubit, ∑ m'' : M,
          if b1 = b'' then
            ∑ a' : Qubit, ∑ m' : M,
              g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m''))
          else 0) =
        ∑ m'' : M, ∑ a' : Qubit, ∑ m' : M,
          g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m'')) := by
      intro a''
      exact sum_ite_eq_outer b1 (fun _ m'' => ∑ a' : Qubit, ∑ m' : M,
        g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m'')))
    simp only [hOuter]
    exact sum_swap_pair _
  · symm
    have hR : ∀ (a'' : Qubit) (b'' : Qubit) (m'' : M),
        (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
          (if b1 = b' then g (a1, m1) (a', m') else 0) * X ((a', b''), m') ((a'', b'), m'') *
            star (if b2 = b'' then g (a2, m2) (a'', m'') else 0)) =
        if b2 = b'' then
          ∑ a' : Qubit, ∑ m' : M,
            g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m''))
        else 0 := by
      intro a'' b'' m''
      by_cases hb2 : b2 = b''
      · subst hb2
        simp only [ite_true]
        apply Finset.sum_congr rfl; intro a' _
        rw [Finset.sum_eq_single b1]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hb2]
    simp only [hR]
    have hOuter : ∀ a'' : Qubit,
        (∑ b'' : Qubit, ∑ m'' : M,
          if b2 = b'' then
            ∑ a' : Qubit, ∑ m' : M,
              g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m''))
          else 0) =
        ∑ m'' : M, ∑ a' : Qubit, ∑ m' : M,
          g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m'')) := by
      intro a''
      exact sum_ite_eq_outer b2 (fun _ m'' => ∑ a' : Qubit, ∑ m' : M,
        g (a1, m1) (a', m') * X ((a', b2), m') ((a'', b1), m'') * star (g (a2, m2) (a'', m'')))
    simp only [hOuter]
    exact sum_swap_pair _

/-- `T_{BM}` conjugates any `B`-local gate `embedB h` to `embedB (entryConj h)`. -/
theorem partialTransposeBM_embedB_conj (h : CMatrix (Qubit × M) (Qubit × M))
    (X : CMatrix (Whole M) (Whole M)) :
    partialTransposeBM (embedB h * X * (embedB h)ᴴ) =
      embedB (entryConj h) * partialTransposeBM X * (embedB (entryConj h))ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [partialTransposeBM, Matrix.mul_apply, Matrix.conjTranspose_apply, embedB_apply,
    entryConj]
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  trans (∑ b' : Qubit, ∑ m' : M, ∑ b'' : Qubit, ∑ m'' : M,
      h (b2, m2) (b', m') * X ((a1, b'), m') ((a2, b''), m'') * star (h (b1, m1) (b'', m'')))
  · have hL : ∀ (a'' : Qubit) (b'' : Qubit) (m'' : M),
        (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
          (if a1 = a' then h (b2, m2) (b', m') else 0) * X ((a', b'), m') ((a'', b''), m'') *
            star (if a2 = a'' then h (b1, m1) (b'', m'') else 0)) =
        if a2 = a'' then
          ∑ b' : Qubit, ∑ m' : M,
            h (b2, m2) (b', m') * X ((a1, b'), m') ((a2, b''), m'') * star (h (b1, m1) (b'', m''))
        else 0 := by
      intro a'' b'' m''
      by_cases ha2 : a2 = a''
      · subst ha2
        simp only [ite_true]
        rw [Finset.sum_eq_single a1]
        · simp
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · simp [ha2]
    simp only [hL]
    rw [sum_ite_eq_outer2 a2 (fun _ b'' m'' => ∑ b' : Qubit, ∑ m' : M,
      h (b2, m2) (b', m') * X ((a1, b'), m') ((a2, b''), m'') * star (h (b1, m1) (b'', m'')))]
    exact sum_swap_pair _
  · symm
    have hR : ∀ (a'' : Qubit) (b'' : Qubit) (m'' : M),
        (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
          (if a1 = a' then star (h (b1, m1) (b', m')) else 0) *
            X ((a', b''), m'') ((a'', b'), m') *
            star (if a2 = a'' then star (h (b2, m2) (b'', m'')) else 0)) =
        if a2 = a'' then
          ∑ b' : Qubit, ∑ m' : M,
            h (b2, m2) (b'', m'') * X ((a1, b''), m'') ((a2, b'), m') * star (h (b1, m1) (b', m'))
        else 0 := by
      intro a'' b'' m''
      by_cases ha2 : a2 = a''
      · subst ha2
        simp only [ite_true, star_star]
        rw [Finset.sum_eq_single a1]
        · simp only [ite_true]
          apply Finset.sum_congr rfl; intro b' _
          apply Finset.sum_congr rfl; intro m' _
          ring
        · intro a' _ ha'; simp [Ne.symm ha']
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · simp [ha2]
    simp only [hR]
    rw [sum_ite_eq_outer2 a2 (fun _ b'' m'' => ∑ b' : Qubit, ∑ m' : M,
      h (b2, m2) (b'', m'') * X ((a1, b''), m'') ((a2, b'), m') * star (h (b1, m1) (b', m')))]

/-- Arbitrary-depth `PT-Chain` step law at a `B`-local gate `embedB h`:
`T_B` passes through `embedB h` by conjugating `h` to `entryConj h` and bracketing
with `T_M` on both sides. -/
theorem pt_step_B (h : CMatrix (Qubit × M) (Qubit × M))
    (X : CMatrix (Whole M) (Whole M)) :
    partialTransposeB (embedB h * X * (embedB h)ᴴ) =
      partialTransposeM
        (embedB (entryConj h) * partialTransposeM (partialTransposeB X) *
          (embedB (entryConj h))ᴴ) := by
  rw [← partialTransposeBM_eq_comp, ← partialTransposeBM_embedB_conj,
    partialTransposeBM_eq_comp, partialTransposeM_involutive]

/-- Extracting an `(b1, b2)` block on `B` from `embedA g` annihilation:
if `partialTraceRight (embedA g * (ω ⊗ₖ K) * (embedA g)ᴴ) = 0`, then for every
`b1, b2 : Qubit` the `A × M` slice on the `(b1, b2)` block of `ω` is also annihilated. -/
theorem block_annihilation_A (g : CMatrix (Qubit × M) (Qubit × M))
    (ω : CMatrix Path Path) (K : CMatrix M M)
    (hKill : partialTraceRight (embedA g * (ω ⊗ₖ K) * (embedA g)ᴴ) = 0)
    (a1 a2 b1 b2 : Qubit) :
    ∑ m : M, ∑ a' : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
      g (a1, m) (a', m') * ω (a', b1) (a'', b2) * K m' m'' * star (g (a2, m) (a'', m'')) = 0 := by
  have hEntry := congrArg (fun R : CMatrix Path Path => R (a1, b1) (a2, b2)) hKill
  simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    embedA_apply, Matrix.kroneckerMap_apply] at hEntry
  simp only [Fintype.sum_prod_type, Finset.sum_mul] at hEntry
  have hCollapse : ∀ (m : M) (a'' : Qubit) (b'' : Qubit) (m'' : M),
      (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
        (if b1 = b' then g (a1, m) (a', m') else 0) * (ω (a', b') (a'', b'') * K m' m'') *
          star (if b2 = b'' then g (a2, m) (a'', m'') else 0)) =
      if b2 = b'' then
        ∑ a' : Qubit, ∑ m' : M,
          g (a1, m) (a', m') * ω (a', b1) (a'', b2) * K m' m'' * star (g (a2, m) (a'', m''))
      else 0 := by
    intro m a'' b'' m''
    by_cases hb2 : b2 = b''
    · subst hb2
      simp only [ite_true]
      apply Finset.sum_congr rfl; intro a' _
      rw [Finset.sum_eq_single b1]
      · simp only [ite_true]
        apply Finset.sum_congr rfl; intro m' _
        ring
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    · simp [hb2]
  simp only [hCollapse] at hEntry
  have hEntry' : (∑ m : M, ∑ a'' : Qubit, ∑ m'' : M, ∑ a' : Qubit, ∑ m' : M,
      g (a1, m) (a', m') * ω (a', b1) (a'', b2) * K m' m'' * star (g (a2, m) (a'', m''))) = 0 := by
    convert hEntry using 1
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro a'' _
    exact (sum_ite_eq_outer b2 (fun _ m'' => ∑ a' : Qubit, ∑ m' : M,
      g (a1, m) (a', m') * ω (a', b1) (a'', b2) * K m' m'' * star (g (a2, m) (a'', m'')))).symm
  rw [← hEntry']
  apply Finset.sum_congr rfl; intro m _
  exact sum_swap_pair _

/-- **Theorem A (Exact Depth-2 Identity, All `r ∈ {1,2,3,4}`, Real-Gaugeable `H`, Any Finite `M`).**
If `embedA g` annihilates `ω ⊗ K` under `Tr_M` for every skew-symmetric `K` (`Kᵀ = -K`),
then for ANY `B`-local gate `h` and ANY mediator matrix `ρ`, the partial transpose on `B`
of the depth-2 output `Tr_M(g h (ω ⊗ ρ) h† g†)` equals the manifest positive-channel output
`Tr_M(g h^* (ω^{T_B} ⊗ ρᵀ) (h^*)† g†)`. -/
theorem theoremA_depth2_exact_identity
    (g h : CMatrix (Qubit × M) (Qubit × M))
    (ω : CMatrix Path Path) (ρ : CMatrix M M)
    (hKillA : ∀ K : CMatrix M M, K.transpose = -K →
      partialTraceRight (embedA g * (ω ⊗ₖ K) * (embedA g)ᴴ) = 0) :
    Classification.partialTranspose
      (partialTraceRight (embedA g * (embedB h * (ω ⊗ₖ ρ) * (embedB h)ᴴ) * (embedA g)ᴴ)) =
    partialTraceRight
      (embedA g *
        (embedB (entryConj h) * (Classification.partialTranspose ω ⊗ₖ ρ.transpose) *
          (embedB (entryConj h))ᴴ) *
        (embedA g)ᴴ) := by
  let Z : CMatrix (Whole M) (Whole M) :=
    embedB (entryConj h) * (Classification.partialTranspose ω ⊗ₖ ρ.transpose) *
      (embedB (entryConj h))ᴴ
  have hLHS : Classification.partialTranspose
      (partialTraceRight (embedA g * (embedB h * (ω ⊗ₖ ρ) * (embedB h)ᴴ) * (embedA g)ᴴ)) =
      partialTraceRight (embedA g * partialTransposeM Z * (embedA g)ᴴ) := by
    rw [partialTraceRight_partialTransposeB, partialTransposeB_embedA_conj,
      pt_step_B, partialTransposeB_kronecker, partialTransposeM_kronecker]
  rw [hLHS]
  -- It suffices to show `partialTraceRight (embedA g * (partialTransposeM Z - Z) * (embedA g)ᴴ) = 0`.
  apply sub_eq_zero.mp
  rw [← partialTraceRight_sub]
  have hsub : embedA g * partialTransposeM Z * (embedA g)ᴴ - embedA g * Z * (embedA g)ᴴ =
      embedA g * (partialTransposeM Z - Z) * (embedA g)ᴴ := by
    rw [mul_sub, sub_mul]
  rw [hsub]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    embedA_apply]
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  have hColA : ∀ (m : M) (a'' : Qubit) (b'' : Qubit) (m'' : M),
      (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
        (if b1 = b' then g (a1, m) (a', m') else 0) *
          (partialTransposeM Z - Z) ((a', b'), m') ((a'', b''), m'') *
          star (if b2 = b'' then g (a2, m) (a'', m'') else 0)) =
      if b2 = b'' then
        ∑ a' : Qubit, ∑ m' : M,
          g (a1, m) (a', m') * (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') *
            star (g (a2, m) (a'', m''))
      else 0 := by
    intro m a'' b'' m''
    by_cases hb2 : b2 = b''
    · subst hb2
      simp only [ite_true]
      apply Finset.sum_congr rfl; intro a' _
      rw [Finset.sum_eq_single b1]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    · simp [hb2]
  simp only [hColA]
  have hStep1 : (∑ m : M, ∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : M,
      if b2 = b'' then
        ∑ a' : Qubit, ∑ m' : M,
          g (a1, m) (a', m') * (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') *
            star (g (a2, m) (a'', m''))
      else 0) =
      ∑ m : M, ∑ a' : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
        g (a1, m) (a', m') * (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') *
          star (g (a2, m) (a'', m'')) := by
    apply Finset.sum_congr rfl; intro m _
    have h1 : ∀ a'' : Qubit,
        (∑ b'' : Qubit, ∑ m'' : M,
          if b2 = b'' then
            ∑ a' : Qubit, ∑ m' : M,
              g (a1, m) (a', m') * (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') *
                star (g (a2, m) (a'', m''))
          else 0) =
        ∑ m'' : M, ∑ a' : Qubit, ∑ m' : M,
          g (a1, m) (a', m') * (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') *
            star (g (a2, m) (a'', m'')) := by
      intro a''
      exact sum_ite_eq_outer b2 (fun _ m'' => ∑ a' : Qubit, ∑ m' : M,
        g (a1, m) (a', m') * (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') *
          star (g (a2, m) (a'', m'')))
    simp only [h1]
    exact sum_swap_pair _
  rw [hStep1]
  let Mblk (c1 c2 : Qubit) : CMatrix M M := fun m' m'' =>
    ∑ k1 : M, ∑ k2 : M,
      star (h (b1, m') (c1, k1)) * ρ k2 k1 * h (b2, m'') (c2, k2)
  have hZ_expand : ∀ (a' a'' : Qubit) (m' m'' : M),
      Z ((a', b1), m') ((a'', b2), m'') =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ω (a', c2) (a'', c1) * Mblk c1 c2 m' m'' := by
    intro a' a'' m' m''
    simp only [Z, Mblk, Matrix.mul_apply, Matrix.conjTranspose_apply, embedB_apply, entryConj,
      Matrix.kroneckerMap_apply, Classification.partialTranspose, Matrix.transpose_apply]
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    have hColB : ∀ (xA : Qubit) (c2 : Qubit) (k2 : M),
        (∑ yA : Qubit, ∑ c1 : Qubit, ∑ k1 : M,
          (if a' = yA then star (h (b1, m') (c1, k1)) else 0) *
            (ω (yA, c2) (xA, c1) * ρ k2 k1) *
            star (if a'' = xA then star (h (b2, m'') (c2, k2)) else 0)) =
        if a'' = xA then
          ∑ c1 : Qubit, ∑ k1 : M,
            ω (a', c2) (a'', c1) * (star (h (b1, m') (c1, k1)) * ρ k2 k1 * h (b2, m'') (c2, k2))
        else 0 := by
      intro xA c2 k2
      by_cases ha : a'' = xA
      · subst ha
        simp only [ite_true, star_star]
        rw [Finset.sum_eq_single a']
        · simp only [ite_true]
          apply Finset.sum_congr rfl; intro c1 _
          apply Finset.sum_congr rfl; intro k1 _
          ring
        · intro yA _ hy; simp [Ne.symm hy]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · simp [ha]
    simp only [hColB]
    rw [sum_ite_eq_outer2 a'' (fun _ c2 k2 => ∑ c1 : Qubit, ∑ k1 : M,
      ω (a', c2) (a'', c1) * (star (h (b1, m') (c1, k1)) * ρ k2 k1 * h (b2, m'') (c2, k2)))]
    have hSwap : ∀ c2 : Qubit,
        (∑ k2 : M, ∑ c1 : Qubit, ∑ k1 : M,
          ω (a', c2) (a'', c1) * (star (h (b1, m') (c1, k1)) * ρ k2 k1 * h (b2, m'') (c2, k2))) =
        ∑ c1 : Qubit, ω (a', c2) (a'', c1) *
          (∑ k1 : M, ∑ k2 : M, star (h (b1, m') (c1, k1)) * ρ k2 k1 * h (b2, m'') (c2, k2)) := by
      intro c2
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c1 _
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k1 _
      rw [Finset.mul_sum]
    simp only [hSwap]
    rw [Finset.sum_comm]
  have hDiff_expand : ∀ (a' a'' : Qubit) (m' m'' : M),
      (partialTransposeM Z - Z) ((a', b1), m') ((a'', b2), m'') =
        ∑ c1 : Qubit, ∑ c2 : Qubit,
          ω (a', c2) (a'', c1) * ((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' := by
    intro a' a'' m' m''
    simp only [Matrix.sub_apply, partialTransposeM, Matrix.transpose_apply,
      hZ_expand a' a'' m'' m', hZ_expand a' a'' m' m'', ← Finset.sum_sub_distrib, mul_sub]
  simp only [hDiff_expand]
  have hPull :
      (∑ m : M, ∑ a' : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
        g (a1, m) (a', m') *
          (∑ c1 : Qubit, ∑ c2 : Qubit,
            ω (a', c2) (a'', c1) * ((Mblk c1 c2).transpose - Mblk c1 c2) m' m'') *
          star (g (a2, m) (a'', m''))) =
      ∑ c1 : Qubit, ∑ c2 : Qubit,
        ∑ m : M, ∑ a' : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * ω (a', c2) (a'', c1) *
            ((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m'')) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have s4 : ∀ (m : M) (a' : Qubit) (m' : M) (a'' : Qubit),
        (∑ m'' : M, ∑ c1 : Qubit, ∑ c2 : Qubit,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m''))))) =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m'')))) :=
      fun _ _ _ _ => sum_mv2 _
    simp_rw [s4]
    have s3 : ∀ (m : M) (a' : Qubit) (m' : M),
        (∑ a'' : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m''))))) =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a'' : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m'')))) :=
      fun _ _ _ => sum_mv2 _
    simp_rw [s3]
    have s2 : ∀ (m : M) (a' : Qubit),
        (∑ m' : M, ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a'' : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m''))))) =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m'')))) :=
      fun _ _ => sum_mv2 _
    simp_rw [s2]
    have s1 : ∀ m : M,
        (∑ a' : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m''))))) =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a' : Qubit, ∑ m' : M, ∑ a'' : Qubit, ∑ m'' : M,
          g (a1, m) (a', m') * (ω (a', c2) (a'', c1) *
            (((Mblk c1 c2).transpose - Mblk c1 c2) m' m'' * star (g (a2, m) (a'', m'')))) :=
      fun _ => sum_mv2 _
    simp_rw [s1]
    exact sum_mv2 _
  rw [hPull]
  apply Finset.sum_eq_zero; intro c1 _
  apply Finset.sum_eq_zero; intro c2 _
  have hSkew : ((Mblk c1 c2).transpose - Mblk c1 c2).transpose =
      -((Mblk c1 c2).transpose - Mblk c1 c2) := by
    ext x y
    simp [Matrix.transpose_apply, Matrix.sub_apply]
  exact block_annihilation_A g ω _ (hKillA _ hSkew) a1 a2 c2 c1

/-- **Theorem A (Universal Depth-2 PPT for ALL `r ∈ {1,2,3,4}`, Real-Gaugeable `H`, Any Finite `M`).**
Under the same skew-annihilation hypothesis on `g`, the depth-2 output
`Tr_M(g h (ω ⊗ ρ) h† g†)` is PPT (`partialTranspose` is `PosSemidef`) for EVERY
separable two-qubit state `ω`, EVERY `B`-local gate `h`, and EVERY positive
semidefinite mediator matrix `ρ`. -/
theorem theoremA_depth2_ppt [DecidableEq M]
    (g h : CMatrix (Qubit × M) (Qubit × M))
    (ω : CMatrix Path Path) (ρ : CMatrix M M)
    (hSep : Classification.SeparableMatrix ω)
    (hPos : ρ.PosSemidef)
    (hKillA : ∀ K : CMatrix M M, K.transpose = -K →
      partialTraceRight (embedA g * (ω ⊗ₖ K) * (embedA g)ᴴ) = 0) :
    (Classification.partialTranspose
      (partialTraceRight (embedA g * (embedB h * (ω ⊗ₖ ρ) * (embedB h)ᴴ) * (embedA g)ᴴ))).PosSemidef := by
  rw [theoremA_depth2_exact_identity g h ω ρ hKillA]
  have h1 : (Classification.partialTranspose ω ⊗ₖ ρ.transpose).PosSemidef :=
    (Classification.separable_partialTranspose_positive ω hSep).kronecker hPos.transpose
  have h2 : (embedB (entryConj h) * (Classification.partialTranspose ω ⊗ₖ ρ.transpose) *
      (embedB (entryConj h))ᴴ).PosSemidef :=
    h1.mul_mul_conjTranspose_same (embedB (entryConj h))
  have h3 : (embedA g * (embedB (entryConj h) * (Classification.partialTranspose ω ⊗ₖ ρ.transpose) *
      (embedB (entryConj h))ᴴ) * (embedA g)ᴴ).PosSemidef :=
    h2.mul_mul_conjTranspose_same (embedA g)
  exact partialTraceRight_positive _ h3

end PartialTransposeCalculus

/-! ### Section 3: Quantitative Relaxation Bridge (`(L) ≤ 1 + 11/2000` contradicts `GIE+`) -/

section QuantitativeRelaxation

/-- Spectral bound on negativity under a PSD additive slack `E`:
if `A` is Hermitian of trace `1`, `E ≥ 0`, and `A + E ≥ 0`, then
`negativity A ≤ (Matrix.trace E).re`. -/
theorem negativity_le_trace_of_posSemidef_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E : CMatrix ι ι) (hA : A.IsHermitian) (htrace : Matrix.trace A = 1)
    (hE : E.PosSemidef) (hAE : (A + E).PosSemidef) :
    negativity A ≤ (Matrix.trace E).re := by
  rw [negativity_eq_sum_negative A hA htrace]
  let U : CMatrix ι ι := hA.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hdiagA : Uᴴ * A * U = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    calc
      Uᴴ * A * U
          = Uᴴ * (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) * U := by
            conv_lhs => rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
            rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hE' : (Uᴴ * E * U).PosSemidef := hE.conjTranspose_mul_mul_same U
  have hAE' : (Uᴴ * (A + E) * U).PosSemidef := hAE.conjTranspose_mul_mul_same U
  have hsplit : Uᴴ * (A + E) * U =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) + Uᴴ * E * U := by
    rw [Matrix.mul_add, Matrix.add_mul, hdiagA]
  have hterm : ∀ i : ι, max 0 (-hA.eigenvalues i) ≤ ((Uᴴ * E * U) i i).re := by
    intro i
    apply max_le
    · exact (Complex.nonneg_iff.mp (hE'.diag_nonneg (i := i))).1
    · have hnonneg : 0 ≤ ((Uᴴ * (A + E) * U) i i).re :=
        (Complex.nonneg_iff.mp (hAE'.diag_nonneg (i := i))).1
      rw [hsplit, Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.add_re,
        Complex.ofReal_re] at hnonneg
      linarith
  have htraceE : (Matrix.trace (Uᴴ * E * U)).re = (Matrix.trace E).re := by
    have ht : Matrix.trace (Uᴴ * E * U) = Matrix.trace E := by
      rw [Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
    rw [ht]
  calc
    ∑ i : ι, max 0 (-hA.eigenvalues i)
        ≤ ∑ i : ι, ((Uᴴ * E * U) i i).re := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Matrix.trace (Uᴴ * E * U)).re := by
        simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    _ = (Matrix.trace E).re := htraceE

/-- Any PSD slack `E` of trace at most `11/1000` certifying `ρ^{Γ_B} + E ≥ 0`
contradicts the headline `GIE+` threshold (`1/100 + 1/1000 < entanglementSignal m`). -/
theorem not_gie_of_posSemidef_add_margin (m : Model) (E : CMatrix Path Path)
    (hE : E.PosSemidef)
    (hAE : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix + E).PosSemidef)
    (htrE : (Matrix.trace E).re ≤ 11 / 1000) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  intro hgie
  let ρ := (FrozenCarrier.nativeOutput m.core m.point).marginalRight
  have hHerm : (Classification.partialTranspose ρ.matrix).IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hρ := congrFun (congrFun ρ.positive.isHermitian (a1, b2)) (a2, b1)
    simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using hρ
  have htr : Matrix.trace (Classification.partialTranspose ρ.matrix) = 1 := by
    rw [partialTranspose_trace]
    exact ρ.trace_one
  have hbound : entanglementSignal m ≤ (Matrix.trace E).re :=
    negativity_le_trace_of_posSemidef_add (Classification.partialTranspose ρ.matrix) E hHerm htr hE hAE
  change (1 / 100 : ℝ) + 1 / 1000 < entanglementSignal m at hgie
  linarith

/-- Quantitative overlap-filter bridge (`ε ≤ 11/2000`): if
`ρ^{Γ_B} + ε (ρ_A ⊗ I_B) ≥ 0` with `0 ≤ ε` and `2 * ε ≤ 11/1000`,
then `negativity(ρ^{Γ_B}) ≤ 2 * ε ≤ 11/1000`, contradicting `GIE+`. -/
theorem not_gie_of_relaxed_filter (m : Model) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : 2 * ε ≤ 11 / 1000)
    (hAE : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix +
      ε • (partialTraceRight (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix ⊗ₖ
        (1 : CMatrix Qubit Qubit))).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let ρ := (FrozenCarrier.nativeOutput m.core m.point).marginalRight
  let E : CMatrix Path Path :=
    ε • (partialTraceRight ρ.matrix ⊗ₖ (1 : CMatrix Qubit Qubit))
  have hE : E.PosSemidef := by
    have hA : (partialTraceRight ρ.matrix).PosSemidef :=
      partialTraceRight_positive ρ.matrix ρ.positive
    exact (hA.kronecker Matrix.PosSemidef.one).smul hε0
  have htrE : (Matrix.trace E).re ≤ 11 / 1000 := by
    have htr1 : Matrix.trace (partialTraceRight ρ.matrix ⊗ₖ (1 : CMatrix Qubit Qubit)) = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        mul_one, Fintype.sum_prod_type]
      have hA : ∑ a : Qubit, partialTraceRight ρ.matrix a a = 1 := by
        simpa [Matrix.trace, Matrix.diag_apply] using
          (trace_partialTraceRight ρ.matrix).trans ρ.trace_one
      have hsum : (∑ a : Qubit, ∑ _b : Qubit, partialTraceRight ρ.matrix a a) =
          (2 : ℂ) * ∑ a : Qubit, partialTraceRight ρ.matrix a a := by
        simp [Fin.sum_univ_two, two_mul, Finset.sum_add_distrib]
      rw [hsum, hA, mul_one]
    have htrE_eq : Matrix.trace E = (ε : ℂ) * 2 := by
      change Matrix.trace (ε • (partialTraceRight ρ.matrix ⊗ₖ (1 : CMatrix Qubit Qubit))) = _
      rw [Matrix.trace_smul, htr1, Complex.real_smul]
    rw [htrE_eq]
    have hre : ((ε : ℂ) * 2).re = 2 * ε := by
      simp [mul_comm]
    linarith
  exact not_gie_of_posSemidef_add_margin m E hE hAE htrE

end QuantitativeRelaxation

/-! ### Section 4: `Lemma E` & `Lemma E+` (Rank-`≤ 3` / Zero-Slice Two-Qubit PPT Theorem) -/

section LemmaEPlus

/-- Partial transpose on register `A` inside `Path = Qubit × Qubit`. -/
def partialTransposeA (ρ : CMatrix Path Path) : CMatrix Path Path :=
  fun i j => ρ (j.1, i.2) (i.1, j.2)

theorem partialTranspose_eq_transpose_partialTransposeA (ρ : CMatrix Path Path) :
    Classification.partialTranspose ρ = (partialTransposeA ρ).transpose := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rfl

theorem partialTranspose_conj_left (F : CMatrix Qubit Qubit) (ρ : CMatrix Path Path) :
    Classification.partialTranspose
      ((F ⊗ₖ (1 : CMatrix Qubit Qubit)) * ρ * (F ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) =
    (F ⊗ₖ (1 : CMatrix Qubit Qubit)) * Classification.partialTranspose ρ *
      (F ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  trans (∑ a' : Qubit, ∑ a'' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a''))
  · have h1 : ∀ (a'' b'' : Qubit),
        (∑ a' : Qubit, ∑ b' : Qubit,
          (F a1 a' * if b2 = b' then 1 else 0) * ρ (a', b') (a'', b'') *
            star (F a2 a'' * if b1 = b'' then 1 else 0)) =
        if b1 = b'' then ∑ a' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a'') else 0 := by
      intro a'' b''
      by_cases hb1 : b1 = b''
      · subst hb1
        simp only [ite_true, mul_one]
        apply Finset.sum_congr rfl; intro a' _
        rw [Finset.sum_eq_single b2]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hb1]
    simp only [h1]
    have h2 : ∀ a'' : Qubit,
        (∑ b'' : Qubit, if b1 = b'' then
          ∑ a' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a'') else 0) =
        ∑ a' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a'') := by
      intro a''
      rw [Finset.sum_eq_single b1]
      · simp
      · intro b'' _ hb''; simp [Ne.symm hb'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [h2]
    exact Finset.sum_comm
  · symm
    have h1 : ∀ (a'' b'' : Qubit),
        (∑ a' : Qubit, ∑ b' : Qubit,
          (F a1 a' * if b1 = b' then 1 else 0) * ρ (a', b'') (a'', b') *
            star (F a2 a'' * if b2 = b'' then 1 else 0)) =
        if b2 = b'' then ∑ a' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a'') else 0 := by
      intro a'' b''
      by_cases hb2 : b2 = b''
      · subst hb2
        simp only [ite_true, mul_one]
        apply Finset.sum_congr rfl; intro a' _
        rw [Finset.sum_eq_single b1]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hb2]
    simp only [h1]
    have h2 : ∀ a'' : Qubit,
        (∑ b'' : Qubit, if b2 = b'' then
          ∑ a' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a'') else 0) =
        ∑ a' : Qubit, F a1 a' * ρ (a', b2) (a'', b1) * star (F a2 a'') := by
      intro a''
      rw [Finset.sum_eq_single b2]
      · simp
      · intro b'' _ hb''; simp [Ne.symm hb'']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [h2]
    exact Finset.sum_comm

/-- **Lemma E (Equal-Diagonal-Block PPT):** Any two-qubit PSD matrix `ρ` with equal
`A`-diagonal blocks `ρ (0, b1) (0, b2) = ρ (1, b1) (1, b2)` is PPT, because
`partialTransposeA ρ = (X ⊗ I) ρ (X ⊗ I)ᴴ ≥ 0`. -/
theorem lemmaE_equal_diagonal_blocks_ppt (ρ : CMatrix Path Path) (hρ : ρ.PosSemidef)
    (heq : ∀ b1 b2 : Qubit, ρ (0, b1) (0, b2) = ρ (1, b1) (1, b2)) :
    (Classification.partialTranspose ρ).PosSemidef := by
  let pauliX : CMatrix Qubit Qubit := fun i j => if i ≠ j then 1 else 0
  have hptA : partialTransposeA ρ =
      (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)) * ρ * (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTransposeA, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp [heq]
  rw [partialTranspose_eq_transpose_partialTransposeA, hptA]
  exact (hρ.mul_mul_conjTranspose_same (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit))).transpose

/-- PSD zero-diagonal entry forces the entire row and column to vanish. -/
theorem posSemidef_row_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : CMatrix ι ι) (hH : H.PosSemidef) (i : ι) (hi : H i i = 0) :
    ∀ j : ι, H i j = 0 ∧ H j i = 0 := by
  let U : CMatrix ι ι := hH.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hH.isHermitian.eigenvalues
  have hspec : H = U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  have hterm_re : ∀ k : ι, 0 ≤ d k * Complex.normSq (U i k) :=
    fun k => mul_nonneg (hH.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
  have hsum0 : ∑ k : ι, d k * Complex.normSq (U i k) = 0 := by
    have hdiag : (H i i).re = ((U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ) i i).re :=
      congrArg (fun M : CMatrix ι ι => (M i i).re) hspec
    rw [hi, Complex.zero_re] at hdiag
    have hcalc : ((U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ) i i).re =
        ∑ k : ι, d k * Complex.normSq (U i k) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
      apply Finset.sum_congr rfl; intro k _
      have hmul : U i k * (d k : ℂ) * star (U i k) = (d k : ℂ) * (U i k * star (U i k)) := by ring
      have hns : U i k * star (U i k) = (Complex.normSq (U i k) : ℂ) := by
        simpa [Complex.star_def] using Complex.mul_conj (U i k)
      rw [hmul, hns, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have hzero_k : ∀ k : ι, (d k : ℂ) * U i k = 0 := by
    intro k
    have hk0 : d k * Complex.normSq (U i k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hterm_re r)).mp hsum0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with hd0 | hu0
    · simp [hd0]
    · have hU0 : U i k = 0 := Complex.normSq_eq_zero.mp hu0
      simp [hU0]
  intro j
  constructor
  · rw [hspec, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    apply Finset.sum_eq_zero; intro k _
    have : U i k * (d k : ℂ) = 0 := by rw [mul_comm]; exact hzero_k k
    rw [this, zero_mul]
  · rw [hspec, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    apply Finset.sum_eq_zero; intro k _
    have hstar : (d k : ℂ) * star (U i k) = 0 := by
      have h1 := congrArg star (hzero_k k)
      simpa using h1
    rw [mul_assoc, hstar, mul_zero]

/-- If a two-qubit PSD matrix vanishes on one `A`-diagonal block (`a = a0`), it is
supported on the complementary `A`-block alone and is therefore trivially PPT. -/
theorem lemmaE_single_block_ppt (ρ : CMatrix Path Path) (hρ : ρ.PosSemidef)
    (a0 : Qubit) (h0 : ∀ b : Qubit, ρ (a0, b) (a0, b) = 0) :
    (Classification.partialTranspose ρ).PosSemidef := by
  have hptA : partialTransposeA ρ = ρ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases h1 : a1 = a0
    · subst h1
      have hr1 := (posSemidef_row_zero_of_diag_zero ρ hρ (a1, b1) (h0 b1) (a2, b2)).1
      have hc1 := (posSemidef_row_zero_of_diag_zero ρ hρ (a1, b2) (h0 b2) (a2, b1)).2
      simp only [partialTransposeA, hr1, hc1]
    · by_cases h2 : a2 = a0
      · subst h2
        have hr2 := (posSemidef_row_zero_of_diag_zero ρ hρ (a2, b1) (h0 b1) (a1, b2)).1
        have hc2 := (posSemidef_row_zero_of_diag_zero ρ hρ (a2, b2) (h0 b2) (a1, b1)).2
        simp only [partialTransposeA, hr2, hc2]
      · have heq : a1 = a2 := by fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all
        subst heq
        rfl
  rw [partialTranspose_eq_transpose_partialTransposeA, hptA]
  exact hρ.transpose

/-- **Lemma E+ (Zero-Slice / Rank-`≤ 3` Two-Qubit PPT Theorem):**
Every two-qubit PSD matrix `ρ ≥ 0` admitting a nonzero Hermitian `N : CMatrix Qubit Qubit`
with `Tr_A((N ⊗ I_B) ρ) = 0` (equivalently `det C(ρ) = 0`, operator-Schmidt rank `≤ 3`)
is PPT (`(Classification.partialTranspose ρ).PosSemidef`). -/
theorem lemmaE_plus_zero_slice_ppt (ρ : CMatrix Path Path) (hρ : ρ.PosSemidef)
    (N : CMatrix Qubit Qubit) (hN : N.IsHermitian) (hN0 : N ≠ 0)
    (hSlice : ∀ b1 b2 : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, N a1 a2 * ρ (a2, b1) (a1, b2) = 0) :
    (Classification.partialTranspose ρ).PosSemidef := by
  let U : CMatrix Qubit Qubit := hN.eigenvectorUnitary
  let d : Qubit → ℝ := hN.eigenvalues
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hN.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hN.eigenvectorUnitary
  have hspec : N = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hN.spectral_theorem
  have hN_ne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN0
    rw [hspec]
    have hd0 : Matrix.diagonal (fun i : Qubit => (d i : ℂ)) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h.1, h.2]
    rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
  let σ : CMatrix Path Path :=
    (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ρ * (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
  have hσ : σ.PosSemidef := hρ.mul_mul_conjTranspose_same (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))
  have hρ_of_σ : ρ = (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * σ * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
    simp only [σ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose]
    calc
      ρ = ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) * ρ *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
            rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
      _ = ((U * Uᴴ) ⊗ₖ ((1 : CMatrix Qubit Qubit) * 1)) * ρ *
          ((U * Uᴴ) ⊗ₖ ((1 : CMatrix Qubit Qubit) * 1)) := by
            rw [hU_right, Matrix.mul_one]
      _ = (U ⊗ₖ 1) * ((Uᴴ ⊗ₖ 1) * ρ * (U ⊗ₖ 1)) * (Uᴴ ⊗ₖ 1) := by
            rw [Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
  -- Translate the zero-slice condition into the eigenbasis of `N`:
  -- `d 0 * σ (0, b1) (0, b2) + d 1 * σ (1, b1) (1, b2) = 0`.
  have hσ_slice : ∀ b1 b2 : Qubit,
      (d 0 : ℂ) * σ (0, b1) (0, b2) + (d 1 : ℂ) * σ (1, b1) (1, b2) = 0 := by
    intro b1 b2
    have hdiag_slice : ∑ k : Qubit, (d k : ℂ) * σ (k, b1) (k, b2) =
        ∑ a1 : Qubit, ∑ a2 : Qubit, N a1 a2 * ρ (a2, b1) (a1, b2) := by
      have hσ_entry : ∀ k : Qubit, σ (k, b1) (k, b2) =
          ∑ a2 : Qubit, ∑ a1 : Qubit, star (U a2 k) * ρ (a2, b1) (a1, b2) * U a1 k := by
        intro k
        simp only [σ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
        have h1 : ∀ a1 b' : Qubit,
            (∑ a2 : Qubit, ∑ b'' : Qubit,
              (star (U a2 k) * if b1 = b'' then 1 else 0) * ρ (a2, b'') (a1, b') *
                star (star (U a1 k) * if b2 = b' then 1 else 0)) =
            if b2 = b' then ∑ a2 : Qubit, star (U a2 k) * ρ (a2, b1) (a1, b2) * U a1 k else 0 := by
          intro a1 b'
          by_cases hb2 : b2 = b'
          · subst hb2
            simp only [ite_true, mul_one, star_star]
            apply Finset.sum_congr rfl; intro a2 _
            rw [Finset.sum_eq_single b1]
            · simp
            · intro b'' _ hb''; simp [Ne.symm hb'']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [hb2]
        simp only [h1]
        have h2 : ∀ a1 : Qubit,
            (∑ b' : Qubit, if b2 = b' then
              ∑ a2 : Qubit, star (U a2 k) * ρ (a2, b1) (a1, b2) * U a1 k else 0) =
            ∑ a2 : Qubit, star (U a2 k) * ρ (a2, b1) (a1, b2) * U a1 k := by
          intro a1
          rw [Finset.sum_eq_single b2]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [h2]
        exact Finset.sum_comm
      have hN_entry : ∀ a1 a2 : Qubit, N a1 a2 = ∑ k : Qubit, U a1 k * (d k : ℂ) * star (U a2 k) := by
        intro a1 a2
        rw [hspec, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp_rw [hσ_entry, hN_entry, Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ k : Qubit, ∑ a2 : Qubit, ∑ a1 : Qubit,
            (d k : ℂ) * (star (U a2 k) * ρ (a2, b1) (a1, b2) * U a1 k)
            = ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ k : Qubit,
                U a1 k * (d k : ℂ) * star (U a2 k) * ρ (a2, b1) (a1, b2) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a2 _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a1 _
              apply Finset.sum_congr rfl; intro k _
              ring
        _ = ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ k : Qubit,
              U a1 k * (d k : ℂ) * star (U a2 k) * ρ (a2, b1) (a1, b2) := Finset.sum_comm
    rw [hSlice b1 b2] at hdiag_slice
    simpa [Fin.sum_univ_two] using hdiag_slice
  -- It suffices to prove `σ` is PPT, then conjugate back by `U ⊗ I`.
  suffices hσ_ppt : (Classification.partialTranspose σ).PosSemidef by
    rw [hρ_of_σ, partialTranspose_conj_left]
    exact hσ_ppt.mul_mul_conjTranspose_same (U ⊗ₖ (1 : CMatrix Qubit Qubit))
  -- Split into semidefinite (`d 0 * d 1 ≥ 0`) vs indefinite (`d 0 * d 1 < 0`).
  by_cases hsign : 0 ≤ d 0 * d 1
  · -- Case 1: `N` is positive or negative semidefinite; some `A`-block of `σ` vanishes.
    by_cases hd0 : d 0 = 0
    · have hd1 : d 1 ≠ 0 := hN_ne.resolve_left (not_not.mpr hd0)
      apply lemmaE_single_block_ppt σ hσ 1
      intro b
      have hs := hσ_slice b b
      rw [hd0, Complex.ofReal_zero, zero_mul, zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (Complex.ofReal_ne_zero.mpr hd1)
    · by_cases hd1 : d 1 = 0
      · apply lemmaE_single_block_ppt σ hσ 0
        intro b
        have hs := hσ_slice b b
        rw [hd1, Complex.ofReal_zero, zero_mul, add_zero] at hs
        exact (mul_eq_zero.mp hs).resolve_left (Complex.ofReal_ne_zero.mpr hd0)
      · -- Both `d 0` and `d 1` nonzero with same sign: both diagonal blocks vanish!
        apply lemmaE_single_block_ppt σ hσ 0
        intro b
        have hs := congrArg Complex.re (hσ_slice b b)
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.zero_re] at hs
        have h0_nn : 0 ≤ (σ (0, b) (0, b)).re := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := (0, b)))).1
        have h1_nn : 0 ≤ (σ (1, b) (1, b)).re := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := (1, b)))).1
        have h0_im : (σ (0, b) (0, b)).im = 0 := (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := (0, b)))).2.symm
        have hre0 : (σ (0, b) (0, b)).re = 0 := by
          rcases lt_or_gt_of_ne hd0 with hlt | hgt
          · have hd1_neg : d 1 < 0 := by
              by_contra hc; push_neg at hc
              have h1pos : 0 < d 1 := lt_of_le_of_ne hc (Ne.symm hd1)
              nlinarith
            nlinarith
          · have hd1_pos : 0 < d 1 := by
              by_contra hc; push_neg at hc
              have h1neg : d 1 < 0 := lt_of_le_of_ne hc hd1
              nlinarith
            nlinarith
        exact Complex.ext hre0 h0_im
  · -- Case 2: `d 0 * d 1 < 0` (indefinite `N`). Apply invertible filter `D = diag(√|d 0|, √|d 1|)`.
    push_neg at hsign
    have ha0 : 0 < |d 0| := abs_pos.mpr (by intro h; rw [h, zero_mul] at hsign; linarith)
    have ha1 : 0 < |d 1| := abs_pos.mpr (by intro h; rw [h, mul_zero] at hsign; linarith)
    have hsq0 : Real.sqrt |d 0| ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
    have hsq1 : Real.sqrt |d 1| ≠ 0 := (Real.sqrt_pos.mpr ha1).ne'
    let D : CMatrix Qubit Qubit := Matrix.diagonal (fun i => ((Real.sqrt |d i| : ℝ) : ℂ))
    let Dinv : CMatrix Qubit Qubit := Matrix.diagonal (fun i => (((Real.sqrt |d i|)⁻¹ : ℝ) : ℂ))
    have hD_inv : Dinv * D = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Dinv, hsq0, hsq1]
    have hD_herm : Dᴴ = D := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    have hDinv_herm : Dinvᴴ = Dinv := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Dinv]
    let τ : CMatrix Path Path :=
      (D ⊗ₖ (1 : CMatrix Qubit Qubit)) * σ * (D ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
    have hτ : τ.PosSemidef := hσ.mul_mul_conjTranspose_same (D ⊗ₖ (1 : CMatrix Qubit Qubit))
    have hτ_entry : ∀ (a b1 b2 : Qubit), τ (a, b1) (a, b2) = ((|d a| : ℝ) : ℂ) * σ (a, b1) (a, b2) := by
      intro a b1 b2
      simp only [τ, hD_herm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b1 <;> fin_cases b2 <;>
        · simp [D]
          rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
    have hτ_eq : ∀ b1 b2 : Qubit, τ (0, b1) (0, b2) = τ (1, b1) (1, b2) := by
      intro b1 b2
      rw [hτ_entry 0 b1 b2, hτ_entry 1 b1 b2]
      have hs := hσ_slice b1 b2
      rcases lt_or_gt_of_ne (by intro h; rw [h, zero_mul] at hsign; linarith : d 0 ≠ 0) with h0neg | h0pos
      · have h1pos : 0 < d 1 := by nlinarith
        rw [abs_of_neg h0neg, abs_of_pos h1pos]
        push_cast
        linear_combination -hs
      · have h1neg : d 1 < 0 := by nlinarith
        rw [abs_of_pos h0pos, abs_of_neg h1neg]
        push_cast
        linear_combination hs
    have hτ_ppt : (Classification.partialTranspose τ).PosSemidef :=
      lemmaE_equal_diagonal_blocks_ppt τ hτ hτ_eq
    have hσ_of_τ : σ = (Dinv ⊗ₖ (1 : CMatrix Qubit Qubit)) * τ * (Dinv ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
      simp only [τ, hD_herm, hDinv_herm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      calc
        σ = ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) * σ *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
              rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
        _ = ((Dinv * D) ⊗ₖ ((1 : CMatrix Qubit Qubit) * 1)) * σ *
            ((D * Dinv) ⊗ₖ ((1 : CMatrix Qubit Qubit) * 1)) := by
              have hD_invR : D * Dinv = 1 := mul_eq_one_comm.mp hD_inv
              rw [hD_inv, hD_invR, Matrix.mul_one]
        _ = (Dinv ⊗ₖ 1) * ((D ⊗ₖ 1) * σ * (D ⊗ₖ 1)) * (Dinv ⊗ₖ 1) := by
              rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
              simp only [Matrix.mul_assoc]
    rw [hσ_of_τ, partialTranspose_conj_left]
    exact hτ_ppt.mul_mul_conjTranspose_same (Dinv ⊗ₖ (1 : CMatrix Qubit Qubit))

/-- Composition of `Lemma E+` with `not_gie_of_ppt`: any model whose terminal two-qubit
matter state admits a nonzero Hermitian annihilating slice `Tr_A((N ⊗ I_B) ρ) = 0`
cannot satisfy headline `GIE+`. -/
theorem not_gie_of_zero_slice (m : Model)
    (N : CMatrix Qubit Qubit) (hN : N.IsHermitian) (hN0 : N ≠ 0)
    (hSlice : ∀ b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit,
        N a1 a2 * (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix (a2, b1) (a1, b2) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m
    (lemmaE_plus_zero_slice_ppt _ (FrozenCarrier.nativeOutput m.core m.point).marginalRight.positive
      N hN hN0 hSlice)

end LemmaEPlus

/-! ### Section 5: `Theorem CROSS-4` (Order-Projector Transport for Arbitrary Finite Bus) -/

section TheoremCross4

/-- Elementary matrix unit `|i⟩⟨j|` on any finite type. -/
def matUnit {ι : Type*} [DecidableEq ι] (i j : ι) : CMatrix ι ι :=
  fun x y => if x = i ∧ y = j then 1 else 0

/-- Partial trace over the left (`Qubit`) tensor factor. -/
def partialTraceLeftQ {M : Type*} (X : CMatrix (Qubit × M) (Qubit × M)) : CMatrix M M :=
  fun m1 m2 => ∑ a : Qubit, X (a, m1) (a, m2)

/-- Order-`0` projector on a shared order-bus mediator `Qubit × Bus`. -/
def orderProj0 {Bus : Type*} [DecidableEq Bus] :
    CMatrix (Qubit × Bus) (Qubit × Bus) :=
  fun p1 p2 => if p1.1 = 0 ∧ p2.1 = 0 ∧ p1.2 = p2.2 then 1 else 0

private theorem trace_kronecker_one_mul {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (O : CMatrix A A) (X : CMatrix (A × B) (A × B)) :
    Matrix.trace ((O ⊗ₖ (1 : CMatrix B B)) * X) =
      Matrix.trace (O * partialTraceRight X) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, partialTraceRight, Fintype.sum_prod_type, Finset.mul_sum]
  trans (∑ a : A, ∑ b : B, ∑ a' : A, O a a' * X (a', b) (a, b))
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]

private theorem trace_mul_matUnit_kronecker {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (X : CMatrix (A × B) (A × B))
    (a1 a2 : A) (b1 b2 : B) :
    Matrix.trace (X * (matUnit a2 a1 ⊗ₖ matUnit b1 b2)) = X (a1, b2) (a2, b1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    matUnit, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a1]
  · rw [Finset.sum_eq_single b2]
    · rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single b1]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        simp [ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b' _
      simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem comm_orderProj0_of_block_diag {Bus : Type*} [Fintype Bus] [DecidableEq Bus]
    (X : CMatrix (Qubit × (Qubit × Bus)) (Qubit × (Qubit × Bus)))
    (h01 : ∀ (a1 a2 : Qubit) (s1 s2 : Bus), X (a1, (0, s1)) (a2, (1, s2)) = 0)
    (h10 : ∀ (a1 a2 : Qubit) (s1 s2 : Bus), X (a1, (1, s2)) (a2, (0, s1)) = 0) :
    X * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) * X := by
  ext ⟨a1, ⟨c1, s1⟩⟩ ⟨a2, ⟨c2, s2⟩⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj0,
    Fintype.sum_prod_type]
  have hLHS : (∑ x : Qubit, ∑ c : Qubit, ∑ s : Bus,
      X (a1, (c1, s1)) (x, (c, s)) *
        ((if x = a2 then 1 else 0) * (if c = 0 ∧ c2 = 0 ∧ s = s2 then 1 else 0))) =
      if c2 = 0 then X (a1, (c1, s1)) (a2, (0, s2)) else 0 := by
    by_cases hc2 : c2 = 0
    · subst hc2
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single (0 : Qubit)]
        · rw [Finset.sum_eq_single s2]
          · simp
          · intro s _ hs; simp [hs]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hc2]
  have hRHS : (∑ x : Qubit, ∑ c : Qubit, ∑ s : Bus,
      ((if a1 = x then 1 else 0) * (if c1 = 0 ∧ c = 0 ∧ s1 = s then 1 else 0)) *
        X (x, (c, s)) (a2, (c2, s2))) =
      if c1 = 0 then X (a1, (0, s1)) (a2, (c2, s2)) else 0 := by
    by_cases hc1 : c1 = 0
    · subst hc1
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single (0 : Qubit)]
        · rw [Finset.sum_eq_single s1]
          · simp
          · intro s _ hs; simp [Ne.symm hs]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hc1]
  rw [hLHS, hRHS]
  fin_cases c1 <;> fin_cases c2
  · simp
  · simp [h01 a1 a2 s1 s2]
  · simp [h10 a1 a2 s2 s1]
  · simp

private theorem comm_kronecker_left_entry {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Qubit × M) (Qubit × M))
    (hComm : ∀ O : CMatrix Qubit Qubit, (O ⊗ₖ (1 : CMatrix M M)) * R = R * (O ⊗ₖ (1 : CMatrix M M)))
    (a1 a2 : Qubit) (m1 m2 : M) :
    R (a1, m1) (a2, m2) = if a1 = a2 then R (0, m1) (0, m2) else 0 := by
  have hMu : ∀ (x y a1 a2 : Qubit) (m1 m2 : M),
      (if a1 = x then R (y, m1) (a2, m2) else 0) =
      (if y = a2 then R (a1, m1) (x, m2) else 0) := by
    intro x y a1 a2 m1 m2
    have hc : ((matUnit x y ⊗ₖ (1 : CMatrix M M)) * R) (a1, m1) (a2, m2) =
        (R * (matUnit x y ⊗ₖ (1 : CMatrix M M))) (a1, m1) (a2, m2) :=
      congrArg (fun X => X (a1, m1) (a2, m2)) (hComm (matUnit x y))
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Matrix.one_apply,
      Fintype.sum_prod_type] at hc
    have hL : (∑ a : Qubit, ∑ m : M,
        ((if a1 = x ∧ a = y then 1 else 0) * if m1 = m then 1 else 0) * R (a, m) (a2, m2)) =
        if a1 = x then R (y, m1) (a2, m2) else 0 := by
      by_cases hax : a1 = x
      · subst hax
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single m1]
          · simp
          · intro m _ hm; simp [Ne.symm hm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hax]
    have hR' : (∑ a : Qubit, ∑ m : M,
        R (a1, m1) (a, m) * ((if a = x ∧ a2 = y then 1 else 0) * if m = m2 then 1 else 0)) =
        if y = a2 then R (a1, m1) (x, m2) else 0 := by
      by_cases hya : y = a2
      · subst hya
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single m2]
          · simp
          · intro m _ hm; simp [hm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hya, Ne.symm hya]
    rw [hL, hR'] at hc
    exact hc
  fin_cases a1 <;> fin_cases a2
  · simp
  · simpa using hMu 0 0 0 1 m1 m2
  · simpa using (hMu 0 0 1 0 m1 m2).symm
  · simpa using hMu 0 1 0 1 m1 m2

/-- **Theorem CROSS-4 (Arbitrary Finite `Bus`, `n = 2 |Bus|`):**
If a local unitary `g` on `Qubit × (Qubit × Bus)` annihilates `Y ⊗ E_{(0,s1),(1,s2)}`
under `Tr_M` for every `Y : CMatrix Qubit Qubit` and all `s1, s2 : Bus` (full 4D
crossed span), then `g` transports the order-0 projector `1 ⊗ P_0` purely on the
mediator: `g * (1 ⊗ P_0) * gᴴ = 1 ⊗ Q_0`, where `Q_0` is a Hermitian orthogonal
projection on `Qubit × Bus`. -/
theorem theorem_cross4_order_transport {Bus : Type*} [Fintype Bus] [DecidableEq Bus]
    (g : CMatrix (Qubit × (Qubit × Bus)) (Qubit × (Qubit × Bus)))
    (hUg1 : g * gᴴ = 1) (hUg2 : gᴴ * g = 1)
    (hCross : ∀ (Y : CMatrix Qubit Qubit) (s1 s2 : Bus),
      partialTraceRight (g * (Y ⊗ₖ matUnit (0, s1) (1, s2)) * gᴴ) = 0) :
    let Q0 : CMatrix (Qubit × Bus) (Qubit × Bus) :=
      ((2 : ℂ)⁻¹) • partialTraceLeftQ (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) * gᴴ)
    g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Q0 ∧
      Q0ᴴ = Q0 ∧ Q0 * Q0 = Q0 := by
  have hBlock10 : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (s1 s2 : Bus),
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g) (a1, (1, s2)) (a2, (0, s1)) = 0 := by
    intro O a1 a2 s1 s2
    have htr0 : Matrix.trace ((O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) *
        (g * (matUnit a2 a1 ⊗ₖ matUnit (0, s1) (1, s2)) * gᴴ)) = 0 := by
      rw [trace_kronecker_one_mul, hCross (matUnit a2 a1) s1 s2, Matrix.mul_zero, Matrix.trace_zero]
    have hcyc : Matrix.trace ((gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g) *
        (matUnit a2 a1 ⊗ₖ matUnit (0, s1) (1, s2))) = 0 := by
      calc
        Matrix.trace ((gᴴ * (O ⊗ₖ 1) * g) * (matUnit a2 a1 ⊗ₖ matUnit (0, s1) (1, s2)))
            = Matrix.trace (gᴴ * ((O ⊗ₖ 1) * (g * (matUnit a2 a1 ⊗ₖ matUnit (0, s1) (1, s2))))) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((O ⊗ₖ 1) * (g * (matUnit a2 a1 ⊗ₖ matUnit (0, s1) (1, s2)))) * gᴴ) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((O ⊗ₖ 1) * (g * (matUnit a2 a1 ⊗ₖ matUnit (0, s1) (1, s2)) * gᴴ)) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := htr0
    rwa [trace_mul_matUnit_kronecker] at hcyc
  have hBlock01 : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (s1 s2 : Bus),
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g) (a1, (0, s1)) (a2, (1, s2)) = 0 := by
    intro O a1 a2 s1 s2
    have h := hBlock10 Oᴴ a2 a1 s1 s2
    have hconj : (gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g)ᴴ =
        gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    have h1 : (gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g)ᴴ (a1, (0, s1)) (a2, (1, s2)) =
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g) (a1, (0, s1)) (a2, (1, s2)) :=
      congrArg (fun M : CMatrix _ _ => M (a1, (0, s1)) (a2, (1, s2))) hconj
    rw [Matrix.conjTranspose_apply, h, star_zero] at h1
    exact h1.symm
  have hCommPull : ∀ O : CMatrix Qubit Qubit,
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) *
        (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * g) :=
    fun O => comm_orderProj0_of_block_diag _ (hBlock01 O) (hBlock10 O)
  let R : CMatrix (Qubit × (Qubit × Bus)) (Qubit × (Qubit × Bus)) :=
    g * ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj0) * gᴴ
  have hCommR : ∀ O : CMatrix Qubit Qubit,
      (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * R =
        R * (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) := by
    intro O
    calc
      (O ⊗ₖ (1 : CMatrix (Qubit × Bus) (Qubit × Bus))) * R
          = (g * gᴴ) * (O ⊗ₖ 1) * g * ((1 ⊗ₖ orderProj0) * gᴴ) := by
            rw [hUg1, Matrix.one_mul]; simp only [R, Matrix.mul_assoc]
      _ = g * ((gᴴ * (O ⊗ₖ 1) * g) * (1 ⊗ₖ orderProj0)) * gᴴ := by
            simp only [Matrix.mul_assoc]
      _ = g * ((1 ⊗ₖ orderProj0) * (gᴴ * (O ⊗ₖ 1) * g)) * gᴴ := by
            rw [hCommPull O]
      _ = g * (1 ⊗ₖ orderProj0) * (gᴴ * (O ⊗ₖ 1) * (g * gᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = R * (O ⊗ₖ 1) := by
            rw [hUg1, Matrix.mul_one]; simp only [R, Matrix.mul_assoc]
  have hR_entry : ∀ (a1 a2 : Qubit) (m1 m2 : Qubit × Bus),
      R (a1, m1) (a2, m2) = if a1 = a2 then R (0, m1) (0, m2) else 0 :=
    comm_kronecker_left_entry R hCommR
  dsimp only
  set Q0 : CMatrix (Qubit × Bus) (Qubit × Bus) := ((2 : ℂ)⁻¹) • partialTraceLeftQ R
  have hQ0_eq : ∀ m1 m2 : Qubit × Bus, Q0 m1 m2 = R (0, m1) (0, m2) := by
    intro m1 m2
    simp only [Q0, Matrix.smul_apply, partialTraceLeftQ, Fin.sum_univ_two, smul_eq_mul]
    rw [hR_entry 1 1 m1 m2]
    simp only [ite_true]
    ring
  have hR_tensor : R = (1 : CMatrix Qubit Qubit) ⊗ₖ Q0 := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    rw [hR_entry a1 a2 m1 m2, Matrix.kroneckerMap_apply, Matrix.one_apply, hQ0_eq m1 m2]
    split_ifs <;> simp
  have hP0_herm : (orderProj0 (Bus := Bus))ᴴ = orderProj0 := by
    ext ⟨c1, s1⟩ ⟨c2, s2⟩
    simp only [Matrix.conjTranspose_apply, orderProj0]
    by_cases h : c1 = 0 ∧ c2 = 0 ∧ s1 = s2
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have h' : ¬ (c2 = 0 ∧ c1 = 0 ∧ s2 = s1) := fun ⟨h1, h2, h3⟩ => h ⟨h2, h1, h3.symm⟩
      simp [h, h']
  have hP0_idem : (orderProj0 (Bus := Bus)) * orderProj0 = orderProj0 := by
    ext ⟨c1, s1⟩ ⟨c2, s2⟩
    simp only [Matrix.mul_apply, orderProj0, Fintype.sum_prod_type]
    by_cases h : c1 = 0 ∧ c2 = 0 ∧ s1 = s2
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single s1]
        · simp
        · intro s _ hs; simp [hs]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · intro c _ hc; simp [hc]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    · simp only [h, ite_false]
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro s _
      by_cases h1 : c1 = 0 ∧ c = 0 ∧ s1 = s
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have h2 : ¬ (c2 = 0 ∧ s1 = s2) := fun ⟨hc2, hs⟩ => h ⟨rfl, hc2, hs⟩
        simp [h2]
      · simp [h1]
  have hR_herm : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP0_herm, Matrix.mul_assoc]
  have hR_idem : R * R = R := by
    calc
      R * R = g * ((1 ⊗ₖ orderProj0) * (gᴴ * g) * (1 ⊗ₖ orderProj0)) * gᴴ := by
        simp only [R, Matrix.mul_assoc]
      _ = g * ((1 ⊗ₖ orderProj0) * (1 ⊗ₖ orderProj0)) * gᴴ := by
        rw [hUg2, Matrix.mul_one]
      _ = R := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hP0_idem]
  refine ⟨hR_tensor, ?_, ?_⟩
  · ext m1 m2
    have h1 : Rᴴ (0, m1) (0, m2) = R (0, m1) (0, m2) :=
      congrArg (fun M : CMatrix _ _ => M (0, m1) (0, m2)) hR_herm
    rw [hR_tensor] at h1
    simpa [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] using h1
  · ext m1 m2
    have h1 : (R * R) (0, m1) (0, m2) = R (0, m1) (0, m2) :=
      congrArg (fun M : CMatrix _ _ => M (0, m1) (0, m2)) hR_idem
    rw [hR_tensor, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h1
    simpa [Matrix.kroneckerMap_apply] using h1

end TheoremCross4

/-! ### Section 6: `Lemma R`, `Theorem B1-Pure` (and `p6914` §3), and `Theorem B1-r4` -/

section SubtheoremB1ArbitraryN

variable {M : Type*} [Fintype M] [DecidableEq M]

private theorem mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj z

private theorem star_ofReal_eq (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  simp

/-- Orthonormal-column expansion in `M → ℂ` via `mul_eq_one_comm`:
if `{e_i}_{i : M}` are pairwise orthonormal vectors in `M → ℂ` and `w : M → ℂ` is
orthogonal to every `e_j` with `j ≠ i`, then `w` is a scalar multiple of `e_i`. -/
theorem ortho_complement_singleton (e : M → M → ℂ)
    (hOrtho : ∀ i j : M, ∑ m : M, star (e i m) * e j m = if i = j then 1 else 0)
    (i : M) (w : M → ℂ)
    (hPerp : ∀ j : M, j ≠ i → ∑ m : M, star (e j m) * w m = 0) :
    ∃ c : ℂ, ∀ m : M, w m = c * e i m := by
  let E : CMatrix M M := fun m j => e j m
  have hE1 : Eᴴ * E = 1 := by
    ext j1 j2
    simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hOrtho j1 j2
  have hE2 : E * Eᴴ = 1 := mul_eq_one_comm.mp hE1
  refine ⟨∑ m : M, star (e i m) * w m, ?_⟩
  intro m
  have hmv : ((E * Eᴴ).mulVec w) m = w m := by rw [hE2, Matrix.one_mulVec]
  rw [← hmv]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
  trans (∑ j : M, (∑ m' : M, star (e j m') * w m') * e j m)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro m' _
    ring
  · rw [Finset.sum_eq_single i]
    · intro j _ hj; rw [hPerp j hj, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Lemma R (Row-Space Orthogonality Lemma, Arbitrary Finite `S` and `M`):**
If `W : CMatrix (S × M) (S × M)` is unitary and a unit vector `ψ : S → ℂ` satisfies
`Tr_M(W (|ψ⟩⟨ψ| ⊗ E_{ij}) Wᴴ) = 0` for all `i ≠ j : M`, then every column
`W (|ψ⟩ ⊗ |i⟩)` is a pure product `|η_i⟩_S ⊗ |φ_i⟩_M` with `{φ_i}` orthonormal in `M → ℂ`
and each `η_i` a unit vector in `S → ℂ`. -/
theorem lemmaR_row_space_orthogonality {S : Type*} [Fintype S] [DecidableEq S]
    (W : CMatrix (S × M) (S × M)) (hW : Wᴴ * W = 1)
    (ψ : S → ℂ) (hψ : ∑ s : S, ψ s * star (ψ s) = 1)
    (hKill : ∀ i j : M, i ≠ j →
      partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j) * Wᴴ) = 0) :
    ∃ (η : M → S → ℂ) (φ : M → M → ℂ),
      (∀ i : M, ∑ s : S, η i s * star (η i s) = 1) ∧
      (∀ i j : M, ∑ m : M, star (φ i m) * φ j m = if i = j then 1 else 0) ∧
      (∀ (i : M) (s : S) (m : M),
        ∑ s' : S, W (s, m) (s', i) * ψ s' = η i s * φ i m) := by
  let v : M → S → M → ℂ := fun i s m => ∑ s' : S, W (s, m) (s', i) * ψ s'
  -- Step 1: Unitarity gives unit Frobenius norm for each `v i`.
  have hNorm : ∀ i : M, ∑ s : S, ∑ m : M, star (v i s m) * v i s m = 1 := by
    intro i
    have h1 : (∑ s : S, ∑ m : M, star (v i s m) * v i s m) =
        ∑ s1 : S, ∑ s2 : S, star (ψ s1) * ((Wᴴ * W) (s1, i) (s2, i)) * ψ s2 := by
      simp only [v, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      trans (∑ s : S, ∑ m : M, ∑ s1 : S, ∑ s2 : S,
          star (ψ s1) * (star (W (s, m) (s1, i)) * W (s, m) (s2, i)) * ψ s2)
      · apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s1 _
        apply Finset.sum_congr rfl; intro s2 _
        ring
      · rw [sum_swap_pair]
    rw [h1, hW]
    have h2 : (∑ s1 : S, ∑ s2 : S, star (ψ s1) * ((1 : CMatrix (S × M) (S × M)) (s1, i) (s2, i)) * ψ s2) =
        ∑ s1 : S, ψ s1 * star (ψ s1) := by
      apply Finset.sum_congr rfl; intro s1 _
      rw [Finset.sum_eq_single s1]
      · simp; ring
      · intro s2 _ hs2; simp [Ne.symm hs2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h2, hψ]
  -- Step 2: `hKill` gives row-space orthogonality `⟨v j t, v i s⟩ = 0` for `i ≠ j`.
  have hRowOrtho : ∀ (i j : M), i ≠ j → ∀ (s t : S),
      ∑ m : M, star (v j t m) * v i s m = 0 := by
    intro i j hij s t
    have hEntry := congrArg (fun R : CMatrix S S => R s t) (hKill i j hij)
    simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, matUnit, Pi.star_apply,
      Fintype.sum_prod_type] at hEntry
    have hSimp : ∀ m : M,
        (∑ s2 : S, ∑ m2 : M,
          (∑ s1 : S, ∑ m1 : M,
            W (s, m) (s1, m1) * (ψ s1 * star (ψ s2) * if m1 = i ∧ m2 = j then 1 else 0)) *
          star (W (t, m) (s2, m2))) =
        star (v j t m) * v i s m := by
      intro m
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · trans (∑ s2 : S, ((∑ s1 : S, W (s, m) (s1, i) * ψ s1) * star (ψ s2)) * star (W (t, m) (s2, j)))
        · apply Finset.sum_congr rfl; intro s2 _
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro s1 _
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro m1 _ hm1; simp [hm1]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [v, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s1 _
          apply Finset.sum_congr rfl; intro s2 _
          ring
      · intro m2 _ hm2
        apply Finset.sum_eq_zero; intro s2 _
        have : ∀ m1 : M, ¬ (m1 = i ∧ m2 = j) := fun _ h => hm2 h.2
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hSimp] at hEntry
    exact hEntry
  -- Step 3: For each `i`, pick a nonzero slice `s0 i` and normalize to `φ i`.
  have hExS : ∀ i : M, ∃ s0 : S, 0 < ∑ m : M, Complex.normSq (v i s0 m) := by
    intro i
    by_contra hall
    push_neg at hall
    have hsum0 : ∑ s : S, ∑ m : M, Complex.normSq (v i s m) = 0 := by
      apply Finset.sum_eq_zero; intro s _
      exact le_antisymm (hall s) (Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _)
    have h1 := congrArg Complex.re (hNorm i)
    have hre : (∑ s : S, ∑ m : M, star (v i s m) * v i s m).re =
        ∑ s : S, ∑ m : M, Complex.normSq (v i s m) := by
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro m _
      rw [mul_comm, mul_star_eq_normSq, Complex.ofReal_re]
    rw [hre, hsum0, Complex.one_re] at h1
    norm_num at h1
  choose s0 hs0 using hExS
  let φ : M → M → ℂ := fun i m => (((Real.sqrt (∑ m' : M, Complex.normSq (v i (s0 i) m')))⁻¹ : ℝ) : ℂ) * v i (s0 i) m
  have hφ_ortho : ∀ i j : M, ∑ m : M, star (φ i m) * φ j m = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, φ]
      have hpos : 0 < ∑ m' : M, Complex.normSq (v i (s0 i) m') := hs0 i
      have hsq : Real.sqrt (∑ m' : M, Complex.normSq (v i (s0 i) m')) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      set cR : ℝ := (Real.sqrt (∑ m' : M, Complex.normSq (v i (s0 i) m')))⁻¹
      have hcalc : (∑ m : M, star ((cR : ℂ) * v i (s0 i) m) * ((cR : ℂ) * v i (s0 i) m)) =
          (((cR * cR) * ∑ m : M, Complex.normSq (v i (s0 i) m) : ℝ) : ℂ) := by
        simp only [star_mul, star_ofReal_eq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _
        have hmc : star (v i (s0 i) m) * v i (s0 i) m = (Complex.normSq (v i (s0 i) m) : ℂ) := by
          rw [mul_comm, mul_star_eq_normSq]
        calc
          star (v i (s0 i) m) * (cR : ℂ) * ((cR : ℂ) * v i (s0 i) m)
              = ((cR : ℂ) * (cR : ℂ)) * (star (v i (s0 i) m) * v i (s0 i) m) := by ring
          _ = ((cR : ℂ) * (cR : ℂ)) * (Complex.normSq (v i (s0 i) m) : ℂ) := by rw [hmc]
      rw [hcalc]
      have hr : cR * cR * ∑ m : M, Complex.normSq (v i (s0 i) m) = 1 := by
        have hmul := Real.mul_self_sqrt hpos.le
        simp only [cR]
        field_simp [hsq]
        linarith
      rw [hr, Complex.ofReal_one]
    · simp only [hij, ite_false, φ]
      set ci : ℝ := (Real.sqrt (∑ m' : M, Complex.normSq (v i (s0 i) m')))⁻¹
      set cj : ℝ := (Real.sqrt (∑ m' : M, Complex.normSq (v j (s0 j) m')))⁻¹
      have hfactor : (∑ m : M, star ((ci : ℂ) * v i (s0 i) m) * ((cj : ℂ) * v j (s0 j) m)) =
          (ci : ℂ) * (cj : ℂ) * ∑ m : M, star (v i (s0 i) m) * v j (s0 j) m := by
        simp only [star_mul, star_ofReal_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
      rw [hfactor, hRowOrtho j i (Ne.symm hij) (s0 j) (s0 i), mul_zero]
  -- Step 4: Every slice `v i s` lies in `span {φ i}` by `ortho_complement_singleton`.
  have hFactor : ∀ (i : M) (s : S), ∃ c : ℂ, ∀ m : M, v i s m = c * φ i m := by
    intro i s
    apply ortho_complement_singleton φ hφ_ortho i (v i s)
    intro j hji
    set cj : ℝ := (Real.sqrt (∑ m' : M, Complex.normSq (v j (s0 j) m')))⁻¹
    have hf : (∑ m : M, star (φ j m) * v i s m) =
        (cj : ℂ) * ∑ m : M, star (v j (s0 j) m) * v i s m := by
      simp only [φ, cj, star_mul, star_ofReal_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [hf, hRowOrtho i j (Ne.symm hji) s (s0 j), mul_zero]
  choose η hη using hFactor
  refine ⟨η, φ, ?_, hφ_ortho, hη⟩
  intro i
  have h1 := hNorm i
  simp_rw [hη] at h1
  have h2 : (∑ s : S, ∑ m : M, star (η i s * φ i m) * (η i s * φ i m)) =
      (∑ s : S, η i s * star (η i s)) * (∑ m : M, star (φ i m) * φ i m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [star_mul]
    ring
  rw [h2, hφ_ortho i i, if_pos rfl, mul_one] at h1
  exact h1

/-- Reduced density on `A` of a pure two-qubit vector `α : Path → ℂ`. -/
def pureReducedA (α : Path → ℂ) : CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b : Qubit, α (a1, b) * star (α (a2, b))

/-- Reduced density on `B` of a pure two-qubit vector `α : Path → ℂ`. -/
def pureReducedB (α : Path → ℂ) : CMatrix Qubit Qubit :=
  fun b1 b2 => ∑ a : Qubit, α (a, b1) * star (α (a, b2))

/-- Pure bipartite Schmidt purity symmetry: `Tr(ρ_A^2) = Tr(ρ_B^2)` for every two-qubit ket `α`. -/
theorem pureReducedA_purity_eq_pureReducedB_purity (α : Path → ℂ) :
    Matrix.trace (pureReducedA α * pureReducedA α) =
      Matrix.trace (pureReducedB α * pureReducedB α) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureReducedA, pureReducedB,
    Fin.sum_univ_two]
  ring

/-- A two-qubit unit vector `α` with pure `A`-reduction (`Tr(ρ_A^2) = 1`) is a product ket
`a ⊗ b` (equivalently `α(0,0)α(1,1) = α(0,1)α(1,0)`), so `|α⟩⟨α|` is `SeparableMatrix`. -/
theorem separable_of_pure_unit_purity_one (α : Path → ℂ)
    (hunit : ∑ s : Path, α s * star (α s) = 1)
    (hpure : Matrix.trace (pureReducedA α * pureReducedA α) = 1) :
    Classification.SeparableMatrix (Matrix.vecMulVec α (star α)) := by
  -- Identity: `(∑ |α|^2)^2 - Tr(ρ_A^2) = 2 |α(0,0)α(1,1) - α(0,1)α(1,0)|^2`.
  have hdet0 : α (0, 0) * α (1, 1) - α (0, 1) * α (1, 0) = 0 := by
    have hid : (∑ s : Path, α s * star (α s)) * (∑ s : Path, α s * star (α s)) -
        Matrix.trace (pureReducedA α * pureReducedA α) =
        2 * ((α (0, 0) * α (1, 1) - α (0, 1) * α (1, 0)) *
          star (α (0, 0) * α (1, 1) - α (0, 1) * α (1, 0))) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureReducedA,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_sub, star_mul']
      ring
    rw [hunit, hpure, mul_one, sub_self, mul_star_eq_normSq] at hid
    have hre := congrArg Complex.re hid
    simp only [Complex.zero_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact Complex.normSq_eq_zero.mp (by linarith)
  have hdet : α (0, 0) * α (1, 1) = α (0, 1) * α (1, 0) := sub_eq_zero.mp hdet0
  -- Extract a nonzero row `a0` and normalize `(a_vec, b_vec)`.
  have hNormRe : ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (α (a, b)) = 1 := by
    have h1 := congrArg Complex.re hunit
    simp only [Fintype.sum_prod_type, Complex.re_sum, Complex.one_re] at h1
    convert h1 using 2 with a
    apply Finset.sum_congr rfl; intro b _
    rw [mul_star_eq_normSq, Complex.ofReal_re]
  have hRowPos : 0 < (∑ b : Qubit, Complex.normSq (α (0, b))) ∨
      0 < (∑ b : Qubit, Complex.normSq (α (1, b))) := by
    by_contra hc; push_neg at hc
    have h0 : ∑ b : Qubit, Complex.normSq (α (0, b)) = 0 :=
      le_antisymm hc.1 (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have h1 : ∑ b : Qubit, Complex.normSq (α (1, b)) = 0 :=
      le_antisymm hc.2 (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    rw [Fin.sum_univ_two, h0, h1] at hNormRe
    norm_num at hNormRe
  -- Helper constructing `PureProductEnsemble` from any factorization `α (a, b) = u a * v b`.
  have hmk : ∀ (u v : Qubit → ℂ), (∀ a b, α (a, b) = u a * v b) →
      (∑ b : Qubit, v b * star (v b) = 1) →
      Classification.SeparableMatrix (Matrix.vecMulVec α (star α)) := by
    intro u v huv hv1
    have hu1 : ∑ a : Qubit, u a * star (u a) = 1 := by
      have h := hunit
      simp only [Fintype.sum_prod_type, huv, star_mul] at h
      have hf : (∑ a : Qubit, ∑ b : Qubit, u a * v b * (star (v b) * star (u a))) =
          (∑ a : Qubit, u a * star (u a)) * (∑ b : Qubit, v b * star (v b)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        ring
      rw [hf, hv1, mul_one] at h
      exact h
    have hmat : Matrix.vecMulVec α (star α) =
        ((Density.pure u hu1).tensor (Density.pure v hv1)).matrix := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Density.tensor, Density.pure,
        Matrix.kroneckerMap_apply, huv, star_mul]
      ring
    rw [hmat]
    exact Classification.product_density_separable _ _
  -- Construct `(u, v)` from whichever row has positive norm.
  rcases hRowPos with hpos | hpos
  · let r := Real.sqrt (∑ b : Qubit, Complex.normSq (α (0, b)))
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    let v : Qubit → ℂ := fun b => ((r⁻¹ : ℝ) : ℂ) * α (0, b)
    let u : Qubit → ℂ := fun a => ∑ b : Qubit, α (a, b) * star (v b)
    have hv1 : ∑ b : Qubit, v b * star (v b) = 1 := by
      simp only [v, star_mul, star_ofReal_eq]
      have h1 : (∑ b : Qubit, ((r⁻¹ : ℝ) : ℂ) * α (0, b) * (star (α (0, b)) * ((r⁻¹ : ℝ) : ℂ))) =
          (((r⁻¹ * r⁻¹) * ∑ b : Qubit, Complex.normSq (α (0, b)) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [← mul_star_eq_normSq]; ring
      rw [h1]
      have h2 : r⁻¹ * r⁻¹ * ∑ b : Qubit, Complex.normSq (α (0, b)) = 1 := by
        have hsq := Real.mul_self_sqrt hpos.le
        change r * r = _ at hsq
        field_simp [hr]; linarith
      rw [h2, Complex.ofReal_one]
    apply hmk u v _ hv1
    intro a b
    have hr2 : (r : ℂ) * (r : ℂ) = ∑ b' : Qubit, α (0, b') * star (α (0, b')) := by
      have hsq : r * r = ∑ b' : Qubit, Complex.normSq (α (0, b')) := Real.mul_self_sqrt hpos.le
      calc
        (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
        _ = ((∑ b' : Qubit, Complex.normSq (α (0, b')) : ℝ) : ℂ) := by rw [hsq]
        _ = ∑ b' : Qubit, α (0, b') * star (α (0, b')) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro b' _; exact (mul_star_eq_normSq _).symm
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hinv : ((r⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by simp
    simp only [u, v, hinv, star_mul, star_inv₀, star_ofReal_eq, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · have hc : α (0, 0) * ((r : ℂ) * (r : ℂ)) =
          (α (0, 0) * star (α (0, 0)) + α (0, 1) * star (α (0, 1))) * α (0, 0) := by
        rw [hr2, Fin.sum_univ_two]; ring
      field_simp [hrc]
      linear_combination hc
    · have hc : α (0, 1) * ((r : ℂ) * (r : ℂ)) =
          (α (0, 0) * star (α (0, 0)) + α (0, 1) * star (α (0, 1))) * α (0, 1) := by
        rw [hr2, Fin.sum_univ_two]; ring
      field_simp [hrc]
      linear_combination hc
    · have hc : α (1, 0) * ((r : ℂ) * (r : ℂ)) =
          (α (1, 0) * star (α (0, 0)) + α (1, 1) * star (α (0, 1))) * α (0, 0) := by
        rw [hr2, Fin.sum_univ_two]
        linear_combination -star (α (0, 1)) * hdet
      field_simp [hrc]
      linear_combination hc
    · have hc : α (1, 1) * ((r : ℂ) * (r : ℂ)) =
          (α (1, 0) * star (α (0, 0)) + α (1, 1) * star (α (0, 1))) * α (0, 1) := by
        rw [hr2, Fin.sum_univ_two]
        linear_combination star (α (0, 0)) * hdet
      field_simp [hrc]
      linear_combination hc
  · let r := Real.sqrt (∑ b : Qubit, Complex.normSq (α (1, b)))
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    let v : Qubit → ℂ := fun b => ((r⁻¹ : ℝ) : ℂ) * α (1, b)
    let u : Qubit → ℂ := fun a => ∑ b : Qubit, α (a, b) * star (v b)
    have hv1 : ∑ b : Qubit, v b * star (v b) = 1 := by
      simp only [v, star_mul, star_ofReal_eq]
      have h1 : (∑ b : Qubit, ((r⁻¹ : ℝ) : ℂ) * α (1, b) * (star (α (1, b)) * ((r⁻¹ : ℝ) : ℂ))) =
          (((r⁻¹ * r⁻¹) * ∑ b : Qubit, Complex.normSq (α (1, b)) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [← mul_star_eq_normSq]; ring
      rw [h1]
      have h2 : r⁻¹ * r⁻¹ * ∑ b : Qubit, Complex.normSq (α (1, b)) = 1 := by
        have hsq := Real.mul_self_sqrt hpos.le
        change r * r = _ at hsq
        field_simp [hr]; linarith
      rw [h2, Complex.ofReal_one]
    apply hmk u v _ hv1
    intro a b
    have hr2 : (r : ℂ) * (r : ℂ) = ∑ b' : Qubit, α (1, b') * star (α (1, b')) := by
      have hsq : r * r = ∑ b' : Qubit, Complex.normSq (α (1, b')) := Real.mul_self_sqrt hpos.le
      calc
        (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
        _ = ((∑ b' : Qubit, Complex.normSq (α (1, b')) : ℝ) : ℂ) := by rw [hsq]
        _ = ∑ b' : Qubit, α (1, b') * star (α (1, b')) := by
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro b' _; exact (mul_star_eq_normSq _).symm
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hinv : ((r⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by simp
    simp only [u, v, hinv, star_mul, star_inv₀, star_ofReal_eq, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · have hc : α (0, 0) * ((r : ℂ) * (r : ℂ)) =
          (α (0, 0) * star (α (1, 0)) + α (0, 1) * star (α (1, 1))) * α (1, 0) := by
        rw [hr2, Fin.sum_univ_two]
        linear_combination star (α (1, 1)) * hdet
      field_simp [hrc]
      linear_combination hc
    · have hc : α (0, 1) * ((r : ℂ) * (r : ℂ)) =
          (α (0, 0) * star (α (1, 0)) + α (0, 1) * star (α (1, 1))) * α (1, 1) := by
        rw [hr2, Fin.sum_univ_two]
        linear_combination -star (α (1, 0)) * hdet
      field_simp [hrc]
      linear_combination hc
    · have hc : α (1, 0) * ((r : ℂ) * (r : ℂ)) =
          (α (1, 0) * star (α (1, 0)) + α (1, 1) * star (α (1, 1))) * α (1, 0) := by
        rw [hr2, Fin.sum_univ_two]; ring
      field_simp [hrc]
      linear_combination hc
    · have hc : α (1, 1) * ((r : ℂ) * (r : ℂ)) =
          (α (1, 0) * star (α (1, 0)) + α (1, 1) * star (α (1, 1))) * α (1, 1) := by
        rw [hr2, Fin.sum_univ_two]; ring
      field_simp [hrc]
      linear_combination hc

/-- Local gate alphabet (either an `A`-mediator unitary `embedA g` or a `B`-mediator unitary `embedB h`). -/
inductive LocalGate (M : Type*) [Fintype M] [DecidableEq M] where
  | onA (g : CMatrix (Qubit × M) (Qubit × M)) (hUg : gᴴ * g = 1)
  | onB (h : CMatrix (Qubit × M) (Qubit × M)) (hUh : hᴴ * h = 1)

def LocalGate.matrix (u : LocalGate M) : CMatrix (Whole M) (Whole M) :=
  match u with
  | .onA g _ => embedA g
  | .onB h _ => embedB h

def localWordMatrix : List (LocalGate M) → CMatrix (Whole M) (Whole M)
  | [] => 1
  | u :: rest => u.matrix * localWordMatrix rest

theorem embedA_unitary (g : CMatrix (Qubit × M) (Qubit × M)) (hUg : gᴴ * g = 1) :
    (embedA g)ᴴ * embedA g = 1 := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedA_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases hb : b1 = b2
  · subst hb
    have h1 : ∀ b' : Qubit,
        (∑ a' : Qubit, ∑ m' : M,
          star (if b' = b1 then g (a', m') (a1, m1) else 0) *
          (if b' = b1 then g (a', m') (a2, m2) else 0)) =
        if b' = b1 then (gᴴ * g) (a1, m1) (a2, m2) else 0 := by
      intro b'
      by_cases h' : b' = b1
      · subst h'; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      · simp [h']
    have h2 : (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
        star (if b' = b1 then g (a', m') (a1, m1) else 0) *
        (if b' = b1 then g (a', m') (a2, m2) else 0)) =
        ∑ b' : Qubit, if b' = b1 then (gᴴ * g) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b' _
      exact h1 b'
    rw [h2]
    simp [hUg, Matrix.one_apply, Prod.ext_iff]
  · simp only [Prod.ext_iff, hb, and_false, false_and, ite_false]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro m' _
    by_cases h1 : b' = b1
    · subst h1; simp [hb]
    · simp [h1]

theorem embedB_unitary (h : CMatrix (Qubit × M) (Qubit × M)) (hUh : hᴴ * h = 1) :
    (embedB h)ᴴ * embedB h = 1 := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedB_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  by_cases ha : a1 = a2
  · subst ha
    have h1 : ∀ a' : Qubit,
        (∑ b' : Qubit, ∑ m' : M,
          star (if a' = a1 then h (b', m') (b1, m1) else 0) *
          (if a' = a1 then h (b', m') (b2, m2) else 0)) =
        if a' = a1 then (hᴴ * h) (b1, m1) (b2, m2) else 0 := by
      intro a'
      by_cases h' : a' = a1
      · subst h'; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      · simp [h']
    simp_rw [h1]
    simp [hUh, Matrix.one_apply, Prod.ext_iff]
  · simp only [Prod.ext_iff, ha, false_and, ite_false]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro m' _
    by_cases h1 : a' = a1
    · subst h1; simp [ha]
    · simp [h1]

theorem localWordMatrix_unitary (w : List (LocalGate M)) :
    (localWordMatrix w)ᴴ * localWordMatrix w = 1 := by
  induction w with
  | nil => simp [localWordMatrix]
  | cons u rest ih =>
    have hu : u.matrixᴴ * u.matrix = 1 := by
      cases u with
      | onA g hg => exact embedA_unitary g hg
      | onB h hh => exact embedB_unitary h hh
    simp only [localWordMatrix, Matrix.conjTranspose_mul]
    calc
      (localWordMatrix rest)ᴴ * u.matrixᴴ * (u.matrix * localWordMatrix rest)
          = (localWordMatrix rest)ᴴ * (u.matrixᴴ * u.matrix) * localWordMatrix rest := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, Matrix.mul_one, ih]

private theorem sum_unitary_inner {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (U : CMatrix α β) (hU : Uᴴ * U = 1) (x y : β → ℂ) :
    ∑ a : α, (∑ b : β, U a b * x b) * star (∑ b : β, U a b * y b) =
      ∑ b : β, x b * star (y b) := by
  have h1 : (∑ a : α, (∑ b : β, U a b * x b) * star (∑ b : β, U a b * y b)) =
      ∑ b1 : β, ∑ b2 : β, (Uᴴ * U) b2 b1 * (x b1 * star (y b2)) := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    trans (∑ a : α, ∑ b1 : β, ∑ b2 : β, star (U a b2) * U a b1 * (x b1 * star (y b2)))
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b1 _
      apply Finset.sum_congr rfl; intro b2 _; ring
    · rw [sum_mv2]
  rw [h1, hU]
  apply Finset.sum_congr rfl; intro b1 _
  rw [Finset.sum_eq_single b1]
  · simp
  · intro b2 _ hb2; simp [hb2]
  · intro hx; exact (hx (Finset.mem_univ _)).elim

/-- **Theorem B1-Pure (Arbitrary Finite `M`, Arbitrary Depth `k`, Mechanizing `p6914` §3):**
Let `ψ = a0 ⊗ b0` be any pure product two-qubit ket and `w` any finite word of local
`A`-mediator and `B`-mediator unitaries such that EVERY suffix `w'` of `w` annihilates
`|ψ⟩⟨ψ| ⊗ E_{ij}` (`i ≠ j`) under `Tr_M`. Then for EVERY mediator density `ρ`,
the terminal two-qubit output `Tr_M(W (|ψ⟩⟨ψ| ⊗ ρ) Wᴴ)` is `SeparableMatrix` (hence PPT). -/
theorem theorem_B1_pure_separable (a0 b0 : Qubit → ℂ)
    (ha0 : ∑ a : Qubit, a0 a * star (a0 a) = 1)
    (hb0 : ∑ b : Qubit, b0 b * star (b0 b) = 1)
    (w : List (LocalGate M))
    (hSuffixKill : ∀ suf : List (LocalGate M), suf <:+ w → ∀ i j : M, i ≠ j →
      partialTraceRight (localWordMatrix suf *
        (Matrix.vecMulVec (fun p : Path => a0 p.1 * b0 p.2)
          (star (fun p : Path => a0 p.1 * b0 p.2)) ⊗ₖ matUnit i j) *
        (localWordMatrix suf)ᴴ) = 0)
    (ρ : Density M) :
    Classification.SeparableMatrix
      (partialTraceRight (localWordMatrix w *
        (Matrix.vecMulVec (fun p : Path => a0 p.1 * b0 p.2)
          (star (fun p : Path => a0 p.1 * b0 p.2)) ⊗ₖ ρ.matrix) *
        (localWordMatrix w)ᴴ)) := by
  let ψ : Path → ℂ := fun p => a0 p.1 * b0 p.2
  have hψ : ∑ s : Path, ψ s * star (ψ s) = 1 := by
    simp only [ψ, Fintype.sum_prod_type, star_mul]
    have hf : (∑ a : Qubit, ∑ b : Qubit, a0 a * b0 b * (star (b0 b) * star (a0 a))) =
        (∑ a : Qubit, a0 a * star (a0 a)) * (∑ b : Qubit, b0 b * star (b0 b)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      ring
    rw [hf, ha0, hb0, mul_one]
  -- Induction on `w`: every column `W(|ψ⟩ ⊗ |i⟩)` is a product `|η_i⟩ ⊗ |φ_i⟩` with `Tr(ρ_A(η_i)^2) = 1`.
  have hInd : ∀ (v : List (LocalGate M)),
      (∀ suf : List (LocalGate M), suf <:+ v → ∀ i j : M, i ≠ j →
        partialTraceRight (localWordMatrix suf *
          (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j) * (localWordMatrix suf)ᴴ) = 0) →
      ∃ (η : M → Path → ℂ) (φ : M → M → ℂ),
        (∀ i : M, ∑ s : Path, η i s * star (η i s) = 1) ∧
        (∀ i : M, Matrix.trace (pureReducedA (η i) * pureReducedA (η i)) = 1) ∧
        (∀ i j : M, ∑ m : M, star (φ i m) * φ j m = if i = j then 1 else 0) ∧
        (∀ (i : M) (s : Path) (m : M),
          ∑ s' : Path, localWordMatrix v (s, m) (s', i) * ψ s' = η i s * φ i m) := by
    intro v
    induction v with
    | nil =>
      intro _
      refine ⟨fun _ => ψ, fun i m => if m = i then 1 else 0, fun _ => hψ, ?_, ?_, ?_⟩
      · intro _
        have hred : pureReducedA ψ = Matrix.vecMulVec a0 (star a0) := by
          ext a1 a2
          simp only [pureReducedA, ψ, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
          have hf : (∑ b : Qubit, a0 a1 * b0 b * (star (b0 b) * star (a0 a2))) =
              a0 a1 * star (a0 a2) * (∑ b : Qubit, b0 b * star (b0 b)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
          rw [hf, hb0, mul_one]
        rw [hred]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply]
        have hf : (∑ a1 : Qubit, ∑ a2 : Qubit, a0 a1 * star (a0 a2) * (a0 a2 * star (a0 a1))) =
            (∑ a1 : Qubit, a0 a1 * star (a0 a1)) * (∑ a2 : Qubit, a0 a2 * star (a0 a2)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a1 _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a2 _; ring
        rw [hf, ha0, mul_one]
      · intro i j
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij]
        · intro m _ hm; simp [hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i s m
        simp only [localWordMatrix, Matrix.one_apply]
        by_cases hmi : m = i
        · subst hmi
          rw [Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'; simp [Prod.ext_iff, Ne.symm hs']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hmi, ite_false, mul_zero]
          apply Finset.sum_eq_zero; intro s' _
          simp [Prod.ext_iff, hmi]
    | cons u rest ih =>
      intro hSuf
      have hRest : ∀ suf : List (LocalGate M), suf <:+ rest → ∀ i j : M, i ≠ j →
          partialTraceRight (localWordMatrix suf *
            (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j) * (localWordMatrix suf)ᴴ) = 0 :=
        fun suf hsuf => hSuf suf (hsuf.trans (List.suffix_cons u rest))
      obtain ⟨η0, φ0, hη0_u, hη0_p, hφ0_o, hCol0⟩ := ih hRest
      obtain ⟨η1, φ1, hη1_u, hφ1_o, hCol1⟩ :=
        lemmaR_row_space_orthogonality (localWordMatrix (u :: rest)) (localWordMatrix_unitary (u :: rest))
          ψ hψ (hSuf (u :: rest) (List.suffix_refl _))
      refine ⟨η1, φ1, hη1_u, ?_, hφ1_o, hCol1⟩
      intro i
      -- Step identity: `η1 i s * φ1 i m = ∑ s' m', u.matrix (s, m) (s', m') * (η0 i s' * φ0 i m')`.
      have hStep : ∀ (s : Path) (m : M),
          η1 i s * φ1 i m = ∑ s' : Path, ∑ m' : M, u.matrix (s, m) (s', m') * (η0 i s' * φ0 i m') := by
        intro s m
        rw [← hCol1 i s m]
        calc
          ∑ s'' : Path, localWordMatrix (u :: rest) (s, m) (s'', i) * ψ s''
              = ∑ s'' : Path, (∑ x : Path × M, u.matrix (s, m) x * localWordMatrix rest x (s'', i)) * ψ s'' := by
                simp only [localWordMatrix, Matrix.mul_apply]
          _ = ∑ s'' : Path, (∑ s' : Path, ∑ m' : M, u.matrix (s, m) (s', m') * localWordMatrix rest (s', m') (s'', i)) * ψ s'' := by
                apply Finset.sum_congr rfl; intro s'' _
                rw [Fintype.sum_prod_type]
          _ = ∑ s' : Path, ∑ m' : M, u.matrix (s, m) (s', m') *
                  (∑ s'' : Path, localWordMatrix rest (s', m') (s'', i) * ψ s'') := by
                simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact sum_mv2 _
          _ = ∑ s' : Path, ∑ m' : M, u.matrix (s, m) (s', m') * (η0 i s' * φ0 i m') := by
                simp_rw [hCol0]
      cases u with
      | onA g hUg =>
        -- `embedA g` leaves `pureReducedB` invariant via `sum_unitary_inner`!
        have hRedB : pureReducedB (η1 i) = pureReducedB (η0 i) := by
          ext b1 b2
          have hL : pureReducedB (η1 i) b1 b2 =
              ∑ p : Qubit × M, (η1 i (p.1, b1) * φ1 i p.2) * star (η1 i (p.1, b2) * φ1 i p.2) := by
            rw [Fintype.sum_prod_type]
            simp only [pureReducedB, star_mul]
            have h1 : (∑ a : Qubit, ∑ m : M, η1 i (a, b1) * φ1 i m * (star (φ1 i m) * star (η1 i (a, b2)))) =
                (∑ a : Qubit, η1 i (a, b1) * star (η1 i (a, b2))) * (∑ m : M, star (φ1 i m) * φ1 i m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            rw [h1, hφ1_o i i, if_pos rfl, mul_one]
          have hR : pureReducedB (η0 i) b1 b2 =
              ∑ p : Qubit × M, (η0 i (p.1, b1) * φ0 i p.2) * star (η0 i (p.1, b2) * φ0 i p.2) := by
            rw [Fintype.sum_prod_type]
            simp only [pureReducedB, star_mul]
            have h1 : (∑ a : Qubit, ∑ m : M, η0 i (a, b1) * φ0 i m * (star (φ0 i m) * star (η0 i (a, b2)))) =
                (∑ a : Qubit, η0 i (a, b1) * star (η0 i (a, b2))) * (∑ m : M, star (φ0 i m) * φ0 i m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            rw [h1, hφ0_o i i, if_pos rfl, mul_one]
          have hStepA : ∀ (p : Qubit × M) (b : Qubit),
              η1 i (p.1, b) * φ1 i p.2 = ∑ q : Qubit × M, g p q * (η0 i (q.1, b) * φ0 i q.2) := by
            intro ⟨a, m⟩ b
            rw [hStep (a, b) m, Fintype.sum_prod_type]
            simp only [LocalGate.matrix, embedA_apply, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro a' _
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hx; exact (hx (Finset.mem_univ _)).elim
          rw [hL, hR]
          simp_rw [hStepA]
          exact sum_unitary_inner g hUg
            (fun q => η0 i (q.1, b1) * φ0 i q.2) (fun q => η0 i (q.1, b2) * φ0 i q.2)
        rw [pureReducedA_purity_eq_pureReducedB_purity, hRedB,
          ← pureReducedA_purity_eq_pureReducedB_purity, hη0_p i]
      | onB h hUh =>
        -- `embedB h` leaves `pureReducedA` invariant via `sum_unitary_inner`!
        have hRedA : pureReducedA (η1 i) = pureReducedA (η0 i) := by
          ext a1 a2
          have hL : pureReducedA (η1 i) a1 a2 =
              ∑ p : Qubit × M, (η1 i (a1, p.1) * φ1 i p.2) * star (η1 i (a2, p.1) * φ1 i p.2) := by
            rw [Fintype.sum_prod_type]
            simp only [pureReducedA, star_mul]
            have h1 : (∑ b : Qubit, ∑ m : M, η1 i (a1, b) * φ1 i m * (star (φ1 i m) * star (η1 i (a2, b)))) =
                (∑ b : Qubit, η1 i (a1, b) * star (η1 i (a2, b))) * (∑ m : M, star (φ1 i m) * φ1 i m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            rw [h1, hφ1_o i i, if_pos rfl, mul_one]
          have hR : pureReducedA (η0 i) a1 a2 =
              ∑ p : Qubit × M, (η0 i (a1, p.1) * φ0 i p.2) * star (η0 i (a2, p.1) * φ0 i p.2) := by
            rw [Fintype.sum_prod_type]
            simp only [pureReducedA, star_mul]
            have h1 : (∑ b : Qubit, ∑ m : M, η0 i (a1, b) * φ0 i m * (star (φ0 i m) * star (η0 i (a2, b)))) =
                (∑ b : Qubit, η0 i (a1, b) * star (η0 i (a2, b))) * (∑ m : M, star (φ0 i m) * φ0 i m) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            rw [h1, hφ0_o i i, if_pos rfl, mul_one]
          have hStepB : ∀ (p : Qubit × M) (a : Qubit),
              η1 i (a, p.1) * φ1 i p.2 = ∑ q : Qubit × M, h p q * (η0 i (a, q.1) * φ0 i q.2) := by
            intro ⟨b, m⟩ a
            rw [hStep (a, b) m, Fintype.sum_prod_type]
            simp only [LocalGate.matrix, embedB_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; simp [Ne.symm ha']
            · intro hx; exact (hx (Finset.mem_univ _)).elim
          rw [hL, hR]
          simp_rw [hStepB]
          exact sum_unitary_inner h hUh
            (fun q => η0 i (a1, q.1) * φ0 i q.2) (fun q => η0 i (a2, q.1) * φ0 i q.2)
        rw [hRedA, hη0_p i]
  obtain ⟨η, φ, hη_u, hη_p, hφ_o, hCol⟩ := hInd w hSuffixKill
  -- Step 5: Evaluate `Tr_M(W (|ψ⟩⟨ψ| ⊗ ρ) Wᴴ) = ∑ i, (ρ i i).re • |η i⟩⟨η i|`.
  have hOut : partialTraceRight (localWordMatrix w * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ ρ.matrix) * (localWordMatrix w)ᴴ) =
      ∑ i : M, (ρ.matrix i i).re • Matrix.vecMulVec (η i) (star (η i)) := by
    ext s1 s2
    have hSplit : ∀ f : Path × M → ℂ, (∑ x : Path × M, f x) = ∑ s : Path, ∑ m : M, f (s, m) :=
      fun f => Fintype.sum_prod_type f
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply,
      Matrix.smul_apply]
    simp_rw [hSplit]
    have hExp : (∑ m : M, ∑ s2' : Path, ∑ j : M,
        (∑ s1' : Path, ∑ i : M, localWordMatrix w (s1, m) (s1', i) * (ψ s1' * star (ψ s2') * ρ.matrix i j)) *
        star (localWordMatrix w (s2, m) (s2', j))) =
        ∑ i : M, ∑ j : M, ρ.matrix i j * (η i s1 * star (η j s2)) * (∑ m : M, φ i m * star (φ j m)) := by
      have hCol' : ∀ (s : Path) (m i : M),
          (∑ s' : Path, localWordMatrix w (s, m) (s', i) * ψ s') = η i s * φ i m :=
        fun s m i => hCol i s m
      have hTerm : ∀ m : M,
          (∑ s2' : Path, ∑ j : M,
            (∑ s1' : Path, ∑ i : M, localWordMatrix w (s1, m) (s1', i) * (ψ s1' * star (ψ s2') * ρ.matrix i j)) *
            star (localWordMatrix w (s2, m) (s2', j))) =
          ∑ i : M, ∑ j : M, ρ.matrix i j * (η i s1 * star (η j s2)) * (φ i m * star (φ j m)) := by
        intro m
        have h1 : ∀ (s2' : Path) (j : M),
            (∑ s1' : Path, ∑ i : M, localWordMatrix w (s1, m) (s1', i) * (ψ s1' * star (ψ s2') * ρ.matrix i j)) =
            ∑ i : M, (η i s1 * φ i m) * star (ψ s2') * ρ.matrix i j := by
          intro s2' j
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [← hCol' s1 m i, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro s1' _; ring
        simp_rw [h1, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans (∑ j : M, ∑ i : M, ρ.matrix i j * (η i s1 * star (η j s2)) * (φ i m * star (φ j m)))
        · apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          have h2 : (∑ s2' : Path, star (localWordMatrix w (s2, m) (s2', j)) * star (ψ s2')) =
              star (η j s2 * φ j m) := by
            rw [← hCol' s2 m j, star_sum]
            apply Finset.sum_congr rfl; intro s2' _; simp only [ψ, star_mul]; ring
          have h3 : (∑ s2' : Path, η i s1 * φ i m * star (ψ s2') * ρ.matrix i j * star (localWordMatrix w (s2, m) (s2', j))) =
              ρ.matrix i j * (η i s1 * φ i m) *
              (∑ s2' : Path, star (localWordMatrix w (s2, m) (s2', j)) * star (ψ s2')) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s2' _; ring
          rw [h3, h2, star_mul]; ring
        · exact Finset.sum_comm
      simp_rw [hTerm]
      rw [sum_mv2]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    rw [hExp]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i]
    · have h1 : ∑ m : M, φ i m * star (φ i m) = 1 := by
        convert hφ_o i i using 1
        · apply Finset.sum_congr rfl; intro m _; ring
        · simp
      have hreal : ρ.matrix i i = ((ρ.matrix i i).re : ℂ) := by
        apply Complex.ext
        · simp
        · exact (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := i))).2.symm
      rw [h1, mul_one, hreal, Complex.real_smul, Complex.ofReal_re]
    · intro j _ hji
      have h0 : ∑ m : M, φ i m * star (φ j m) = 0 := by
        convert hφ_o j i using 1
        · apply Finset.sum_congr rfl; intro m _; ring
        · simp [hji]
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hOut]
  -- Each `|η i⟩⟨η i|` is `SeparableMatrix`, so their convex combination with weights `(ρ i i).re` is `SeparableMatrix`!
  have hSepI : ∀ i : M, Classification.SeparableMatrix (Matrix.vecMulVec (η i) (star (η i))) :=
    fun i => separable_of_pure_unit_purity_one (η i) (hη_u i) (hη_p i)
  -- Convert each `i : M` to a single product density `α_i ⊗ β_i` (note `separable_of_pure_unit_purity_one` yields length 1!).
  choose n_i p_i α_i β_i hp_nn hp_sum hmat_i using hSepI
  let idx := (i : M) × Fin (n_i i)
  let e := Fintype.equivFin idx
  refine ⟨Fintype.card idx,
    fun k => (ρ.matrix (e.symm k).1 (e.symm k).1).re * p_i (e.symm k).1 (e.symm k).2,
    fun k => α_i (e.symm k).1 (e.symm k).2,
    fun k => β_i (e.symm k).1 (e.symm k).2,
    ?_, ?_, ?_⟩
  · intro k
    exact mul_nonneg (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := (e.symm k).1))).1 (hp_nn _ _)
  · rw [Fintype.sum_equiv e.symm _ (fun x : idx => (ρ.matrix x.1 x.1).re * p_i x.1 x.2) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    have h1 : (∑ i : M, ∑ j : Fin (n_i i), (ρ.matrix i i).re * p_i i j) = ∑ i : M, (ρ.matrix i i).re := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum, hp_sum i, mul_one]
    rw [h1]
    have ht := congrArg Complex.re ρ.trace_one
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using ht
  · rw [Fintype.sum_equiv e.symm _ (fun x : idx =>
        ((ρ.matrix x.1 x.1).re * p_i x.1 x.2) • ((α_i x.1 x.2).matrix ⊗ₖ (β_i x.1 x.2).matrix)) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro i _
    rw [hmat_i i, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_smul]

/-- **Theorem B1-r4 (Full 4D `A`-Slice Span, Arbitrary Finite `M`):**
If a local unitary `g` on `Qubit × M` satisfies the diagonal `r = 4` annihilation
condition for both `g` and `gᴴ` (`Tr_M(g (X ⊗ E_{ij}) gᴴ) = 0` and
`Tr_M(gᴴ (X ⊗ E_{ij}) g) = 0` for all `X : CMatrix Qubit Qubit` and `i ≠ j`), AND
satisfies `(B1-H)(ii)` on a single trace-1 marginal `ω_A`
(`∀ i ≠ j, ∀ k, (Tr_A(g (ω_A ⊗ E_{ij}) gᴴ)) k k = 0`),
then `g` is **block-monomial**: there exists a bijection `π : M ≃ M` and unitaries
`W : M → CMatrix Qubit Qubit` such that
`g (c, m) (a, i) = if m = π i then W i c a else 0`. -/
theorem theorem_B1_r4_block_monomial
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hUg1 : g * gᴴ = 1) (hUg2 : gᴴ * g = 1)
    (hKill : ∀ (X : CMatrix Qubit Qubit) (i j : M), i ≠ j →
      partialTraceRight (g * (X ⊗ₖ matUnit i j) * gᴴ) = 0)
    (hKillAdj : ∀ (X : CMatrix Qubit Qubit) (i j : M), i ≠ j →
      partialTraceRight (gᴴ * (X ⊗ₖ matUnit i j) * g) = 0)
    (ωA : CMatrix Qubit Qubit) (hTrωA : Matrix.trace ωA = 1)
    (hDiag : ∀ (i j : M), i ≠ j → ∀ k : M,
      partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k = 0) :
    ∃ (π : M ≃ M) (W : M → CMatrix Qubit Qubit),
      (∀ i : M, (W i)ᴴ * W i = 1) ∧
      (∀ (c a : Qubit) (m i : M), g (c, m) (a, i) = if m = π i then W i c a else 0) := by
  -- Step 1: Apply `lemmaR` to `|0⟩` and `|1⟩`, and use cross-terms `X = E_{0,1}` to get a common `φ i`.
  have hSliceOrtho : ∀ (i j : M), i ≠ j → ∀ (c1 a1 c2 a2 : Qubit),
      ∑ m : M, star (g (c2, m) (a2, j)) * g (c1, m) (a1, i) = 0 := by
    intro i j hij c1 a1 c2 a2
    have hE := congrArg (fun R : CMatrix Qubit Qubit => R c1 c2) (hKill (matUnit a1 a2) i j hij)
    simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type] at hE
    have hSimp : ∀ m : M,
        (∑ a' : Qubit, ∑ m' : M,
          (∑ a'' : Qubit, ∑ m'' : M,
            g (c1, m) (a'', m'') * ((if a'' = a1 ∧ a' = a2 then 1 else 0) * (if m'' = i ∧ m' = j then 1 else 0))) *
          star (g (c2, m) (a', m'))) =
        star (g (c2, m) (a2, j)) * g (c1, m) (a1, i) := by
      intro m
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single i]
            · simp; ring
            · intro m'' _ hm''; simp [hm'']
            · intro hx; exact (hx (Finset.mem_univ _)).elim
          · intro a'' _ ha''; simp [ha'']
          · intro hx; exact (hx (Finset.mem_univ _)).elim
        · intro m' _ hm'
          have : ∀ m'' : M, ¬ (m'' = i ∧ m' = j) := fun _ h => hm' h.2
          simp [this]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro m' _
        have : ∀ a'' : Qubit, ¬ (a'' = a1 ∧ a' = a2) := fun _ h => ha' h.2
        simp [this]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    simp_rw [hSimp] at hE
    exact hE
  -- Apply `lemmaR` at `ψ = |0⟩` to obtain orthonormal `{φ i}_{i : M}`.
  have hKet0 : ∑ a : Qubit, (if a = (0 : Qubit) then (1 : ℂ) else 0) * star (if a = 0 then 1 else 0) = 1 := by
    simp
  have hKill0 : ∀ i j : M, i ≠ j →
      partialTraceRight (g * (Matrix.vecMulVec (fun a => if a = (0 : Qubit) then (1 : ℂ) else 0)
        (star (fun a => if a = (0 : Qubit) then (1 : ℂ) else 0)) ⊗ₖ matUnit i j) * gᴴ) = 0 := by
    intro i j hij
    exact hKill _ i j hij
  obtain ⟨η0, φ, _, hφ_o, hCol0⟩ := lemmaR_row_space_orthogonality g hUg2 _ hKet0 hKill0
  -- Every slice `m ↦ g (c, m) (a, i)` is orthogonal to `φ j` for all `j ≠ i`, hence proportional to `φ i`!
  have hU_exists : ∀ (i : M) (c a : Qubit), ∃ u : ℂ, ∀ m : M, g (c, m) (a, i) = u * φ i m := by
    intro i c a
    apply ortho_complement_singleton φ hφ_o i (fun m => g (c, m) (a, i))
    intro j hji
    have hcol : ∀ c' m, g (c', m) (0, j) = η0 j c' * φ j m := by
      intro c' m
      simpa [Fin.sum_univ_two] using hCol0 j c' m
    have hη_sum : ∑ c' : Qubit, η0 j c' * star (η0 j c') = 1 := by
      have h1 : (∑ c' : Qubit, ∑ m : M, star (g (c', m) (0, j)) * g (c', m) (0, j)) = 1 := by
        have h := congrArg (fun X : CMatrix _ _ => X (0, j) (0, j)) hUg2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] using h
      simp_rw [hcol, star_mul] at h1
      have h2 : (∑ c' : Qubit, ∑ m : M, star (φ j m) * star (η0 j c') * (η0 j c' * φ j m)) =
          (∑ c' : Qubit, η0 j c' * star (η0 j c')) * (∑ m : M, star (φ j m) * φ j m) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c' _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      rw [h2, hφ_o j j, if_pos rfl, mul_one] at h1
      exact h1
    calc
      ∑ m : M, star (φ j m) * g (c, m) (a, i)
          = (∑ c' : Qubit, η0 j c' * star (η0 j c')) * (∑ m : M, star (φ j m) * g (c, m) (a, i)) := by
            rw [hη_sum, one_mul]
      _ = ∑ c' : Qubit, η0 j c' * (∑ m : M, star (η0 j c' * φ j m) * g (c, m) (a, i)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c' _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
            rw [star_mul]; ring
      _ = ∑ c' : Qubit, η0 j c' * (∑ m : M, star (g (c', m) (0, j)) * g (c, m) (a, i)) := by
            simp_rw [hcol]
      _ = 0 := by
            apply Finset.sum_eq_zero; intro c' _
            rw [hSliceOrtho i j (Ne.symm hji) c a c' 0, mul_zero]
  -- Define `U i c a` directly as `∑ m, star (φ i m) * g (c, m) (a, i)`.
  let U : M → CMatrix Qubit Qubit := fun i c a => ∑ m : M, star (φ i m) * g (c, m) (a, i)
  have hg_factor : ∀ (c a : Qubit) (m i : M), g (c, m) (a, i) = U i c a * φ i m := by
    intro c a m i
    obtain ⟨u, hu⟩ := hU_exists i c a
    have hUeq : U i c a = u := by
      simp only [U, hu]
      have hf : (∑ m' : M, star (φ i m') * (u * φ i m')) = u * ∑ m' : M, star (φ i m') * φ i m' := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m' _; ring
      rw [hf, hφ_o i i, if_pos rfl, mul_one]
    rw [hUeq, hu m]
  have hU_unit : ∀ i : M, (U i)ᴴ * U i = 1 := by
    intro i
    ext a1 a2
    have h := congrArg (fun X : CMatrix _ _ => X (a1, i) (a2, i)) hUg2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      hg_factor, star_mul, Matrix.one_apply, Prod.ext_iff, and_true] at h
    have hf : (∑ c : Qubit, ∑ m : M, star (φ i m) * star (U i c a1) * (U i c a2 * φ i m)) =
        (∑ c : Qubit, star (U i c a1) * U i c a2) * (∑ m : M, star (φ i m) * φ i m) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hf, hφ_o i i, if_pos rfl, mul_one] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  -- Step 2: Apply `hKillAdj` to get `gᴴ` also factors as `V k a c * ψ k i`, hence whenever
  -- `φ i k ≠ 0 ∧ φ j k ≠ 0`, `(U j)ᴴ * U i` is a nonzero scalar multiple of `1`!
  have hAdj_ortho : ∀ (k1 k2 : M), k1 ≠ k2 → ∀ (a1 c1 a2 c2 : Qubit),
      ∑ i : M, star (gᴴ (a2, i) (c2, k2)) * gᴴ (a1, i) (c1, k1) = 0 := by
    intro k1 k2 hk a1 c1 a2 c2
    set G : CMatrix (Qubit × M) (Qubit × M) := gᴴ
    have hE0 : partialTraceRight (G * (matUnit c1 c2 ⊗ₖ matUnit k1 k2) * Gᴴ) = 0 := by
      simpa [G, Matrix.conjTranspose_conjTranspose] using hKillAdj (matUnit c1 c2) k1 k2 hk
    have hE : partialTraceRight (G * (matUnit c1 c2 ⊗ₖ matUnit k1 k2) * Gᴴ) a1 a2 = 0 :=
      congrArg (fun R : CMatrix Qubit Qubit => R a1 a2) hE0
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type] at hE
    have hSimp : ∀ i : M,
        (∑ c' : Qubit, ∑ k' : M,
          (∑ c'' : Qubit, ∑ k'' : M,
            G (a1, i) (c'', k'') * ((if c'' = c1 ∧ c' = c2 then 1 else 0) * (if k'' = k1 ∧ k' = k2 then 1 else 0))) *
          star (G (a2, i) (c', k'))) =
        star (G (a2, i) (c2, k2)) * G (a1, i) (c1, k1) := by
      intro i
      rw [Finset.sum_eq_single c2]
      · rw [Finset.sum_eq_single k2]
        · rw [Finset.sum_eq_single c1]
          · rw [Finset.sum_eq_single k1]
            · simp; ring
            · intro k'' _ hk''; simp [hk'']
            · intro hx; exact (hx (Finset.mem_univ _)).elim
          · intro c'' _ hc''; simp [hc'']
          · intro hx; exact (hx (Finset.mem_univ _)).elim
        · intro k' _ hk'
          have : ∀ k'' : M, ¬ (k'' = k1 ∧ k' = k2) := fun _ h => hk' h.2
          simp [this]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      · intro c' _ hc'
        apply Finset.sum_eq_zero; intro k' _
        have : ∀ c'' : Qubit, ¬ (c'' = c1 ∧ c' = c2) := fun _ h => hc' h.2
        simp [this]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    simp_rw [hSimp] at hE
    exact hE
  have hKillAdj0 : ∀ k1 k2 : M, k1 ≠ k2 →
      partialTraceRight (gᴴ * (Matrix.vecMulVec (fun c => if c = (0 : Qubit) then (1 : ℂ) else 0)
        (star (fun c => if c = (0 : Qubit) then (1 : ℂ) else 0)) ⊗ₖ matUnit k1 k2) * (gᴴ)ᴴ) = 0 := by
    intro k1 k2 hk
    simpa [Matrix.conjTranspose_conjTranspose] using hKillAdj _ k1 k2 hk
  have hUgAdj : (gᴴ)ᴴ * gᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hUg1
  obtain ⟨η0', ψ, _, hψ_o, hCol0'⟩ := lemmaR_row_space_orthogonality gᴴ hUgAdj _ hKet0 hKillAdj0
  have hV_exists : ∀ (k : M) (a c : Qubit), ∃ v : ℂ, ∀ i : M, gᴴ (a, i) (c, k) = v * ψ k i := by
    intro k a c
    apply ortho_complement_singleton ψ hψ_o k (fun i => gᴴ (a, i) (c, k))
    intro k2 hk2
    have hcol : ∀ a' i, gᴴ (a', i) (0, k2) = η0' k2 a' * ψ k2 i := by
      intro a' i; simpa [Fin.sum_univ_two] using hCol0' k2 a' i
    have hη_sum : ∑ a' : Qubit, η0' k2 a' * star (η0' k2 a') = 1 := by
      have h1 : (∑ a' : Qubit, ∑ i : M, star (gᴴ (a', i) (0, k2)) * gᴴ (a', i) (0, k2)) = 1 := by
        have h := congrArg (fun X : CMatrix _ _ => X (0, k2) (0, k2)) hUgAdj
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] using h
      simp_rw [hcol, star_mul] at h1
      have h2 : (∑ a' : Qubit, ∑ i : M, star (ψ k2 i) * star (η0' k2 a') * (η0' k2 a' * ψ k2 i)) =
          (∑ a' : Qubit, η0' k2 a' * star (η0' k2 a')) * (∑ i : M, star (ψ k2 i) * ψ k2 i) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h2, hψ_o k2 k2, if_pos rfl, mul_one] at h1
      exact h1
    calc
      ∑ i : M, star (ψ k2 i) * gᴴ (a, i) (c, k)
          = (∑ a' : Qubit, η0' k2 a' * star (η0' k2 a')) * (∑ i : M, star (ψ k2 i) * gᴴ (a, i) (c, k)) := by
            rw [hη_sum, one_mul]
      _ = ∑ a' : Qubit, η0' k2 a' * (∑ i : M, star (gᴴ (a', i) (0, k2)) * gᴴ (a, i) (c, k)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [hcol, star_mul]; ring
      _ = 0 := by
            apply Finset.sum_eq_zero; intro a' _
            rw [hAdj_ortho k k2 (Ne.symm hk2) a c a' 0, mul_zero]
  let V : M → CMatrix Qubit Qubit := fun k a c => ∑ i : M, star (ψ k i) * gᴴ (a, i) (c, k)
  have hgAdj_factor : ∀ (a c : Qubit) (i k : M), gᴴ (a, i) (c, k) = V k a c * ψ k i := by
    intro a c i k
    obtain ⟨v, hv⟩ := hV_exists k a c
    have hVeq : V k a c = v := by
      simp only [V, hv]
      have hf : (∑ i' : M, star (ψ k i') * (v * ψ k i')) = v * ∑ i' : M, star (ψ k i') * ψ k i' := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i' _; ring
      rw [hf, hψ_o k k, if_pos rfl, mul_one]
    rw [hVeq, hv i]
  have hV_unit : ∀ k : M, (V k)ᴴ * V k = 1 := by
    intro k
    ext c1 c2
    have h : ((gᴴ)ᴴ * gᴴ) (c1, k) (c2, k) = (1 : CMatrix (Qubit × M) (Qubit × M)) (c1, k) (c2, k) :=
      congrArg (fun X : CMatrix _ _ => X (c1, k) (c2, k)) hUgAdj
    have hstep : ((gᴴ)ᴴ * gᴴ) (c1, k) (c2, k) =
        ∑ a : Qubit, ∑ i : M, star (gᴴ (a, i) (c1, k)) * gᴴ (a, i) (c2, k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [hstep] at h
    simp only [hgAdj_factor, star_mul, Matrix.one_apply, Prod.ext_iff, and_true] at h
    have hf : (∑ a : Qubit, ∑ i : M, star (ψ k i) * star (V k a c1) * (V k a c2 * ψ k i)) =
        (∑ a : Qubit, star (V k a c1) * V k a c2) * (∑ i : M, star (ψ k i) * ψ k i) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hf, hψ_o k k, if_pos rfl, mul_one] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  -- Step 3: Compare the two factorizations `U i c a * φ i k = star (V k a c) * star (ψ k i)`.
  -- Whenever `φ i k ≠ 0` and `φ j k ≠ 0`, `U i` and `U j` are proportional to `(V k)ᴴ`!
  -- Plugging into `hDiag` with `Tr(ωA) = 1` forces `φ i k * star (φ j k) = 0` for all `i ≠ j`!
  have hDisjoint : ∀ (i j : M), i ≠ j → ∀ k : M, φ i k = 0 ∨ φ j k = 0 := by
    intro i j hij k
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hi0, hj0⟩
    have hRel : ∀ (x : M) (c a : Qubit), U x c a * φ x k = (V k)ᴴ c a * star (ψ k x) := by
      intro x c a
      have h1 : g (c, k) (a, x) = star (gᴴ (a, x) (c, k)) := by simp [Matrix.conjTranspose_apply]
      rw [hg_factor, hgAdj_factor, star_mul] at h1
      simpa [Matrix.conjTranspose_apply, mul_comm] using h1
    have hψi : ψ k i ≠ 0 := by
      intro h0
      have hU0 : U i = 0 := by
        ext c a
        have hr := hRel i c a
        rw [h0, star_zero, mul_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_right hi0
      have h1 := congrArg (fun X : CMatrix Qubit Qubit => X 0 0) (hU_unit i)
      rw [hU0] at h1
      simp at h1
    have hψj : ψ k j ≠ 0 := by
      intro h0
      have hU0 : U j = 0 := by
        ext c a
        have hr := hRel j c a
        rw [h0, star_zero, mul_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_right hj0
      have h1 := congrArg (fun X : CMatrix Qubit Qubit => X 0 0) (hU_unit j)
      rw [hU0] at h1
      simp at h1
    -- Express `U i = α_i • (V k)ᴴ` and `U j = α_j • (V k)ᴴ` with `α_i, α_j ≠ 0`.
    let αi : ℂ := star (ψ k i) / φ i k
    let αj : ℂ := star (ψ k j) / φ j k
    have hαi : αi ≠ 0 := div_ne_zero (star_ne_zero.mpr hψi) hi0
    have hαj : αj ≠ 0 := div_ne_zero (star_ne_zero.mpr hψj) hj0
    have hUi : U i = αi • (V k)ᴴ := by
      ext c a
      have hr := hRel i c a
      simp only [Matrix.smul_apply, smul_eq_mul, αi]
      field_simp [hi0]
      linear_combination hr
    have hUj : U j = αj • (V k)ᴴ := by
      ext c a
      have hr := hRel j c a
      simp only [Matrix.smul_apply, smul_eq_mul, αj]
      field_simp [hj0]
      linear_combination hr
    -- Now evaluate `hDiag i j hij k`:
    -- `0 = (Tr_A(g (ωA ⊗ E_{ij}) gᴴ)) k k = Tr(U i * ωA * (U j)ᴴ) * (φ i k * star (φ j k))`.
    have hd := hDiag i j hij k
    have hd_eval : partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k =
        Matrix.trace (U i * ωA * (U j)ᴴ) * (φ i k * star (φ j k)) := by
      simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, matUnit, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      have hInner : ∀ c : Qubit,
          (∑ a2 : Qubit, ∑ m2 : M,
            (∑ a1 : Qubit, ∑ m1 : M, g (c, k) (a1, m1) * (ωA a1 a2 * if m1 = i ∧ m2 = j then 1 else 0)) *
            star (g (c, k) (a2, m2))) =
          (∑ a2 : Qubit, (∑ a1 : Qubit, U i c a1 * ωA a1 a2) * star (U j c a2)) * (φ i k * star (φ j k)) := by
        intro c
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a2 _
        rw [Finset.sum_eq_single j]
        · have h1 : (∑ a1 : Qubit, ∑ m1 : M, g (c, k) (a1, m1) * (ωA a1 a2 * if m1 = i ∧ j = j then 1 else 0)) =
              (∑ a1 : Qubit, U i c a1 * ωA a1 a2) * φ i k := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a1 _
            rw [Finset.sum_eq_single i]
            · simp [hg_factor]; ring
            · intro m1 _ hm1; simp [hm1]
            · intro hx; exact (hx (Finset.mem_univ _)).elim
          rw [h1, hg_factor, star_mul]; ring
        · intro m2 _ hm2
          have : ∀ m1 : M, ¬ (m1 = i ∧ m2 = j) := fun _ h => hm2 h.2
          simp [this]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      simp_rw [hInner, ← Finset.sum_mul]
    rw [hd_eval, hUi, hUj] at hd
    have hTrVal : Matrix.trace ((αi • (V k)ᴴ) * ωA * (αj • (V k)ᴴ)ᴴ) = αi * star αj := by
      have hVV : (V k) * (V k)ᴴ = 1 := mul_eq_one_comm.mp (hV_unit k)
      calc
        Matrix.trace ((αi • (V k)ᴴ) * ωA * (αj • (V k)ᴴ)ᴴ)
            = Matrix.trace ((αi * star αj) • ((V k)ᴴ * ωA * V k)) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm αi (star αj)]
        _ = (αi * star αj) * Matrix.trace ((V k)ᴴ * ωA * V k) := by
              rw [Matrix.trace_smul, smul_eq_mul]
        _ = (αi * star αj) * Matrix.trace ωA := by
              rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
        _ = αi * star αj := by rw [hTrωA, mul_one]
    rw [hTrVal] at hd
    have hprod_ne : αi * star αj * (φ i k * star (φ j k)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hαi (star_ne_zero.mpr hαj))
        (mul_ne_zero hi0 (star_ne_zero.mpr hj0))
    exact hprod_ne hd
  -- Step 4: Disjoint supports + orthonormality force `φ i` to be a computational basis vector `π i` up to phase!
  let E : CMatrix M M := fun m i => φ i m
  have hE1 : Eᴴ * E = 1 := by
    ext i j; simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hφ_o i j
  have hE2 : E * Eᴴ = 1 := mul_eq_one_comm.mp hE1
  have hRowSum : ∀ k : M, ∑ i : M, φ i k * star (φ i k) = 1 := by
    intro k
    have h := congrArg (fun X : CMatrix M M => X k k) hE2
    simpa [E, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hExI : ∀ k : M, ∃ i : M, φ i k ≠ 0 := by
    intro k
    by_contra hall; push_neg at hall
    have h1 := hRowSum k
    simp [hall] at h1
  choose σ hσ using hExI
  have hσ_uniq : ∀ (k i : M), i ≠ σ k → φ i k = 0 := by
    intro k i hi
    exact (hDisjoint i (σ k) hi k).resolve_right (hσ k)
  have hσ_norm1 : ∀ k : M, φ (σ k) k * star (φ (σ k) k) = 1 := by
    intro k
    have h1 := hRowSum k
    rw [Finset.sum_eq_single (σ k)] at h1
    · exact h1
    · intro i _ hi; rw [hσ_uniq k i hi, zero_mul]
    · intro hx; exact (hx (Finset.mem_univ _)).elim
  have hσ_inj : Function.Injective σ := by
    intro k1 k2 hEq
    by_contra hne
    have hSum := congrArg Complex.re (hφ_o (σ k1) (σ k1))
    simp only [ite_true, Complex.one_re, Complex.re_sum] at hSum
    have hGe : Complex.normSq (φ (σ k1) k1) + Complex.normSq (φ (σ k1) k2) ≤
        ∑ m : M, (star (φ (σ k1) m) * φ (σ k1) m).re := by
      have hterm : ∀ m : M, (star (φ (σ k1) m) * φ (σ k1) m).re = Complex.normSq (φ (σ k1) m) := by
        intro m; rw [mul_comm, mul_star_eq_normSq, Complex.ofReal_re]
      simp_rw [hterm]
      have hsub : ({k1, k2} : Finset M) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ m ∈ ({k1, k2} : Finset M), Complex.normSq (φ (σ k1) m) ≤
          ∑ m : M, Complex.normSq (φ (σ k1) m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Complex.normSq_nonneg (φ (σ k1) m))
      rwa [Finset.sum_pair hne] at hle
    have h1 : Complex.normSq (φ (σ k1) k1) = 1 := by
      have h := congrArg Complex.re (hσ_norm1 k1)
      rwa [mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at h
    have h2 : Complex.normSq (φ (σ k1) k2) = 1 := by
      rw [hEq]
      have h := congrArg Complex.re (hσ_norm1 k2)
      rwa [mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at h
    linarith
  let eσ : M ≃ M := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  let π : M ≃ M := eσ.symm
  let W : M → CMatrix Qubit Qubit := fun i => (φ i (π i)) • U i
  refine ⟨π, W, ?_, ?_⟩
  · intro i
    have hph : φ i (π i) * star (φ i (π i)) = 1 := by
      have h1 := hσ_norm1 (π i)
      have hσπ : σ (π i) = i := eσ.apply_symm_apply i
      rwa [hσπ] at h1
    simp only [W, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hph, one_smul, hU_unit i]
  · intro c a m i
    rw [hg_factor c a m i]
    by_cases hm : m = π i
    · subst hm
      simp only [ite_true, W, Matrix.smul_apply, smul_eq_mul]
      ring
    · have hne : i ≠ σ m := by
        intro hEq
        apply hm
        exact ((eσ.symm_apply_eq).mpr hEq).symm
      rw [hσ_uniq m i hne, mul_zero, if_neg hm]

end SubtheoremB1ArbitraryN


private theorem star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

private theorem ofReal_nonneg_iff (r : ℝ) : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  rw [Complex.nonneg_iff]
  simp

private theorem posSemidef_mul_conjTranspose_self' {ι : Type*} [Fintype ι]
    (M : CMatrix ι ι) : (M * Mᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Mᴴ

/-! ### Section 7: Order-Preserving B2 → B1 Collapse (Astra Consultation #2 §3) -/

section OrderPreservingCollapse

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Compressed native population effect `D_j(T) = Tr_{AB}((ω ⊗ I_M) Tᴴ (I_{AB} ⊗ E_{jj}) T)`. -/
def compressedEffect (ω : CMatrix Path Path) (T : CMatrix (Whole M) (Whole M)) (j : M) :
    CMatrix M M :=
  fun a b =>
    ∑ p : Path, ∑ q : Path,
      ω p q * (Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T) (q, a) (p, b)

/-- Diagonal projector onto a finset `S : Finset M` of physical mediator labels. -/
def diagProj (S : Finset M) : CMatrix M M :=
  Matrix.diagonal (fun j : M => if j ∈ S then (1 : ℂ) else 0)

omit [Fintype M] in
theorem diagProj_eq_sum_single (S : Finset M) :
    diagProj S = ∑ j ∈ S, Matrix.single j j (1 : ℂ) := by
  ext a b
  simp only [diagProj, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a ∈ S
    · simp only [ite_true, ha]
      symm
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro h; exact (h ha).elim
    · simp only [ite_true, ha, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      simp [hja]
  · simp only [hab, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases hja : j = a
    · subst hja; simp [hab]
    · simp [hja]

/-- Exact trace duality `Tr(D_j(T) * K) = Tr((I_{AB} ⊗ E_{jj}) * T * (ω ⊗ K) * Tᴴ)`. -/
theorem compressedEffect_trace_duality (ω : CMatrix Path Path)
    (T : CMatrix (Whole M) (Whole M)) (j : M) (K : CMatrix M M) :
    Matrix.trace (compressedEffect ω T j * K) =
      Matrix.trace (((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) *
        (T * (ω ⊗ₖ K) * Tᴴ)) := by
  let A : CMatrix (Whole M) (Whole M) :=
    Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T
  have hL : Matrix.trace (compressedEffect ω T j * K) =
      ∑ a : M, ∑ b : M, ∑ p : Path, ∑ q : Path, ω p q * A (q, a) (p, b) * K b a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, compressedEffect, A,
      Finset.sum_mul]
  have hR : Matrix.trace (((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) *
        (T * (ω ⊗ₖ K) * Tᴴ)) =
      Matrix.trace (A * (ω ⊗ₖ K)) := by
    have h1 : ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * (T * (ω ⊗ₖ K) * Tᴴ) =
        (((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T * (ω ⊗ₖ K)) * Tᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [A, Matrix.mul_assoc]
  rw [hL, hR]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  have hSplit : ∀ f : Whole M → ℂ, ∑ x : Whole M, f x = ∑ p : Path, ∑ a : M, f (p, a) :=
    fun f => Fintype.sum_prod_type f
  rw [hSplit]
  simp_rw [hSplit]
  calc ∑ a : M, ∑ b : M, ∑ p : Path, ∑ q : Path, ω p q * A (q, a) (p, b) * K b a
      = ∑ a : M, ∑ b : M, ∑ p : Path, ∑ q : Path, A (q, a) (p, b) * (ω p q * K b a) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ a : M, ∑ p : Path, ∑ b : M, ∑ q : Path, A (q, a) (p, b) * (ω p q * K b a) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : M, ∑ p : Path, ∑ q : Path, ∑ b : M, A (q, a) (p, b) * (ω p q * K b a) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ a : M, ∑ q : Path, ∑ p : Path, ∑ b : M, A (q, a) (p, b) * (ω p q * K b a) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ q : Path, ∑ a : M, ∑ p : Path, ∑ b : M, A (q, a) (p, b) * (ω p q * K b a) :=
        Finset.sum_comm

private theorem kronecker_sum_right {α β γ : Type*} (A : CMatrix α α) (S : Finset γ)
    (B : γ → CMatrix β β) :
    A ⊗ₖ (∑ j ∈ S, B j) = ∑ j ∈ S, (A ⊗ₖ B j) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- If `T` transports an input mediator operator `P` onto a subset `S` of physical output labels
(`Tᴴ (I_{AB} ⊗ diagProj S) T = I_{AB} ⊗ P`) and `Tr(ω) = 1`, then `∑_{j ∈ S} D_j(T) = P`. -/
theorem sum_compressedEffect_subset_eq_proj (ω : CMatrix Path Path)
    (hω : Matrix.trace ω = 1) (T : CMatrix (Whole M) (Whole M))
    (S : Finset M) (P : CMatrix M M)
    (hTrans : Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ diagProj S) * T =
      (1 : CMatrix Path Path) ⊗ₖ P) :
    ∑ j ∈ S, compressedEffect ω T j = P := by
  ext a b
  simp only [Matrix.sum_apply, compressedEffect]
  have hSwap :
      ∑ j ∈ S, ∑ p : Path, ∑ q : Path,
        ω p q * (Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T) (q, a) (p, b) =
      ∑ p : Path, ∑ q : Path,
        ω p q * ∑ j ∈ S,
          (Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T) (q, a) (p, b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  rw [hSwap]
  have hPull : ∀ p q : Path,
      ∑ j ∈ S, (Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T) (q, a) (p, b) =
      ((1 : CMatrix Path Path) ⊗ₖ P) (q, a) (p, b) := by
    intro p q
    have hMat : ∑ j ∈ S, (Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * T) =
        (1 : CMatrix Path Path) ⊗ₖ P := by
      rw [← hTrans, diagProj_eq_sum_single, kronecker_sum_right, Matrix.mul_sum, Matrix.sum_mul]
    simpa only [Matrix.sum_apply] using congrFun (congrFun hMat (q, a)) (p, b)
  simp_rw [hPull]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hInner : ∀ p : Path,
      ∑ q : Path, ω p q * ((if q = p then (1 : ℂ) else 0) * P a b) = ω p p * P a b := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  simp_rw [hInner, ← Finset.sum_mul]
  have htr : ∑ p : Path, ω p p = 1 := hω
  rw [htr, one_mul]

/-- **Astra Consultation #2 §3 (Order-Preserving B2 → B1 Collapse):**
Whenever `T` transports the input order projector `P_0` onto a subset `S` of physical output
labels (`Tᴴ (I_{AB} ⊗ diagProj S) T = I_{AB} ⊗ P_0`), `P_0` already lies in the real span of the
native compressed population effects `{D_j(T)}`. Thus adjoining `P_0` adds zero new dimension
(`L_actual(T) = span{D_j(T)}`), ruling out strict B2 (`dim L_actual = n + 1`) unconditionally. -/
theorem theorem_orderPreserving_B2_to_B1_collapse (ω : CMatrix Path Path)
    (hω : Matrix.trace ω = 1) (T : CMatrix (Whole M) (Whole M))
    (S : Finset M) (P0 : CMatrix M M)
    (hTrans : Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ diagProj S) * T =
      (1 : CMatrix Path Path) ⊗ₖ P0) :
    P0 ∈ Submodule.span ℝ (Set.range (compressedEffect ω T)) ∧
    Submodule.span ℝ (Set.range (compressedEffect ω T) ∪ {P0}) =
      Submodule.span ℝ (Set.range (compressedEffect ω T)) := by
  have hMem : P0 ∈ Submodule.span ℝ (Set.range (compressedEffect ω T)) := by
    rw [← sum_compressedEffect_subset_eq_proj ω hω T S P0 hTrans]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨hMem, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro X (hX | rfl)
    · exact Submodule.subset_span hX
    · exact hMem
  · exact Submodule.span_mono Set.subset_union_left

end OrderPreservingCollapse

/-! ### Section 8: P6963 Bare-Word & Inverse Annihilation Extraction from `DynamicsThroughG` -/

section BareWordExtraction

/-- Purely algebraic finite-dimensional recurrence (no topology needed):
if `f : V →ₗ[ℂ] V` is injective on a finite-dimensional complex vector space `V` and a linear
map `L : V →ₗ[ℂ] W` vanishes on `(f ^ (k + 1)) v` for all `k : ℕ`, then `L v = 0`. -/
theorem linear_vanish_of_pos_powers {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] V) (hf : Function.Injective f) (L : V →ₗ[ℂ] W) (v : V)
    (hPow : ∀ k : ℕ, L ((f ^ (k + 1)) v) = 0) : L v = 0 := by
  let S : Submodule ℂ V := Submodule.span ℂ (Set.range (fun k : ℕ => (f ^ (k + 1)) v))
  have hS_inv : ∀ x ∈ S, f x ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩
      have hStep : f ((f ^ (k + 1)) v) = (f ^ (k + 2)) v := by
        change (f * f ^ (k + 1)) v = (f ^ (k + 2)) v
        rw [← pow_succ']
      rw [hStep]
      exact Submodule.subset_span ⟨k + 1, rfl⟩
    · simp only [map_zero]; exact S.zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact S.smul_mem c ha
  let fS : S →ₗ[ℂ] S := LinearMap.restrict f hS_inv
  have hfS_inj : Function.Injective fS := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val hxy
  have hfS_surj : Function.Surjective fS := LinearMap.injective_iff_surjective.mp hfS_inj
  have hfv_mem : f v ∈ S := by
    have h1 : (f ^ 1) v = f v := by simp
    rw [← h1]
    exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨⟨w, hwS⟩, hwEq⟩ := hfS_surj ⟨f v, hfv_mem⟩
  have hvw : w = v := hf (congrArg Subtype.val hwEq)
  have hvS : v ∈ S := hvw ▸ hwS
  have hS_ker : S ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hPow k
  exact hS_ker hvS

/-- Unitary conjugation `X ↦ U * X * Uᴴ` as a `ℂ`-linear endomorphism of `CMatrix ι ι`. -/
def conjLinear {ι : Type*} [Fintype ι] [DecidableEq ι] (U : CMatrix ι ι) :
    CMatrix ι ι →ₗ[ℂ] CMatrix ι ι where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

theorem conjLinear_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (U X : CMatrix ι ι) :
    conjLinear U X = U * X * Uᴴ := rfl

theorem conjLinear_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (U : CMatrix ι ι) (k : ℕ)
    (X : CMatrix ι ι) :
    ((conjLinear U) ^ k) X = U ^ k * X * (U ^ k)ᴴ := by
  induction k with
  | zero => simp [conjLinear]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, conjLinear_apply]
    simp only [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjLinear_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (U : CMatrix ι ι)
    (hU : Uᴴ * U = 1) : Function.Injective (conjLinear U) := by
  intro X Y hXY
  have h1 := congrArg (fun Z => Uᴴ * Z * U) hXY
  simp only [conjLinear_apply] at h1
  calc X = (Uᴴ * U) * X * (Uᴴ * U) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * X * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (U * Y * Uᴴ) * U := h1
    _ = (Uᴴ * U) * Y * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- **Bare-Word Extraction (P6963 / P7002 §1):**
If a linear readout `L` on `CMatrix ι ι` annihilates `W * T^(k+1) * X * (W * T^(k+1))ᴴ` for all
`k : ℕ`, where `T` is unitary (`Tᴴ * T = 1`), then `L` annihilates the bare word `W * X * Wᴴ`. -/
theorem bare_word_annihilation_of_post_terminal {ι WOut : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup WOut] [Module ℂ WOut]
    (T W : CMatrix ι ι) (hT : Tᴴ * T = 1)
    (L : CMatrix ι ι →ₗ[ℂ] WOut) (X : CMatrix ι ι)
    (hPost : ∀ k : ℕ, L ((W * T ^ (k + 1)) * X * (W * T ^ (k + 1))ᴴ) = 0) :
    L (W * X * Wᴴ) = 0 := by
  let LW : CMatrix ι ι →ₗ[ℂ] WOut := L.comp (conjLinear W)
  have hPow : ∀ k : ℕ, LW (((conjLinear T) ^ (k + 1)) X) = 0 := by
    intro k
    rw [LinearMap.comp_apply, conjLinear_pow, conjLinear_apply]
    have hEq : W * (T ^ (k + 1) * X * (T ^ (k + 1))ᴴ) * Wᴴ =
        (W * T ^ (k + 1)) * X * (W * T ^ (k + 1))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    exact hPost k
  exact linear_vanish_of_pos_powers (conjLinear T) (conjLinear_injective T hT) LW X hPow

/-- **Inverse-Word Closure (Algebraic Group Extension):**
If a linear readout `L` annihilates `W1 * U^k * X * (W1 * U^k)ᴴ` for all `k : ℕ` (including `k = 0`)
and `U` is unitary (`U * Uᴴ = 1`, `Uᴴ * U = 1`), then `L` also annihilates `W1 * Uᴴ * X * U * W1ᴴ`. -/
theorem inverse_word_annihilation_of_forward_powers {ι WOut : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup WOut] [Module ℂ WOut]
    (U W1 : CMatrix ι ι) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (L : CMatrix ι ι →ₗ[ℂ] WOut) (X : CMatrix ι ι)
    (hFwd : ∀ k : ℕ, L ((W1 * U ^ k) * X * (W1 * U ^ k)ᴴ) = 0) :
    L ((W1 * Uᴴ) * X * (W1 * Uᴴ)ᴴ) = 0 := by
  let LW1 : CMatrix ι ι →ₗ[ℂ] WOut := L.comp (conjLinear W1)
  have hPow : ∀ k : ℕ, LW1 (((conjLinear U) ^ (k + 1)) (Uᴴ * X * U)) = 0 := by
    intro k
    rw [LinearMap.comp_apply, conjLinear_pow, conjLinear_apply]
    have hStep : U ^ (k + 1) * (Uᴴ * X * U) * (U ^ (k + 1))ᴴ = U ^ k * X * (U ^ k)ᴴ := by
      rw [pow_succ, Matrix.conjTranspose_mul]
      calc U ^ k * U * (Uᴴ * X * U) * (Uᴴ * (U ^ k)ᴴ)
          = U ^ k * (U * Uᴴ) * X * (U * Uᴴ) * (U ^ k)ᴴ := by simp only [Matrix.mul_assoc]
        _ = U ^ k * X * (U ^ k)ᴴ := by rw [hU1, Matrix.mul_one, Matrix.mul_one]
    rw [hStep]
    have hEq : W1 * (U ^ k * X * (U ^ k)ᴴ) * W1ᴴ = (W1 * U ^ k) * X * (W1 * U ^ k)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    exact hFwd k
  have hRes := linear_vanish_of_pos_powers (conjLinear U) (conjLinear_injective U hU2) LW1
    (Uᴴ * X * U) hPow
  simpa only [LW1, LinearMap.comp_apply, conjLinear_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hRes

/-- Repeat a word list `k` times. -/
def repeatWord {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | k + 1 => w ++ repeatWord w k

theorem circuit_append_rev {Code M : Type*} [Fintype M] [DecidableEq M]
    (A : ProcessEmbedding.NativeAlphabet Code M) (u v : List Code) :
    ProcessEmbedding.circuit A (u ++ v) =
      ProcessEmbedding.circuit A v * ProcessEmbedding.circuit A u := by
  induction u with
  | nil => simp [ProcessEmbedding.circuit]
  | cons a u ih =>
    simp only [List.cons_append, ProcessEmbedding.circuit, ih, Matrix.mul_assoc]

theorem circuit_repeatWord {Code M : Type*} [Fintype M] [DecidableEq M]
    (A : ProcessEmbedding.NativeAlphabet Code M) (w : List Code) (k : ℕ) :
    ProcessEmbedding.circuit A (repeatWord w k) = (ProcessEmbedding.circuit A w) ^ k := by
  induction k with
  | zero => simp [repeatWord, ProcessEmbedding.circuit]
  | succ k ih =>
    rw [repeatWord, circuit_append_rev, ih, pow_succ]

/-- Partial trace over `M` as a `ℂ`-linear map on `CMatrix (Path × M) (Path × M)`. -/
def partialTraceRightLinear (M : Type*) [Fintype M] :
    CMatrix (Path × M) (Path × M) →ₗ[ℂ] CMatrix Path Path where
  toFun X := partialTraceRight X
  map_add' X Y := by
    ext p q; simp only [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q; simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

/-- Diagonal mediator population readout `X ↦ (i ↦ Tr_{AB}(X_{·,i;·,i}))` as a `ℂ`-linear map. -/
def mediatorDiagLinear (M : Type*) [Fintype M] :
    CMatrix (Path × M) (Path × M) →ₗ[ℂ] (M → ℂ) where
  toFun X i := ∑ p : Path, X (p, i) (p, i)
  map_add' X Y := by
    funext i; simp only [Pi.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    funext i; simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

/-- **Literal `DynamicsThroughG` Fibre Equality:**
Equal terminal geometry on two states `j₁, j₂ : State m` forces equal future quantum and future
geometry readouts under EVERY native continuation word `u`. -/
theorem dynamicsThroughG_fibre_eq (m : Model) (hDyn : DynamicsThroughG m)
    (j₁ j₂ : State m) (hGeo : geometry m j₁ = geometry m j₂)
    (u : List (Fin m.core.primitiveCount)) :
    futureQuantum m u [] j₁ = futureQuantum m u [] j₂ ∧
    futureGeometry m u [] j₁ = futureGeometry m u [] j₂ := by
  obtain ⟨f, hf⟩ := hDyn u []
  have h1 := hf j₁
  have h2 := hf j₂
  have hsub : (⟨geometry m j₁, j₁, rfl⟩ : Set.range (geometry m)) = ⟨geometry m j₂, j₂, rfl⟩ :=
    Subtype.ext hGeo
  rw [hsub, h2] at h1
  exact Prod.mk.inj h1.symm

/-- **Literal `DynamicsThroughG` Bare-Word Matter & Population Annihilation (P6963):**
For any model `m` with `m.core.direct = none` and `DynamicsThroughG m`, if two preparations
`p₁, p₂ : Preparation m` have equal terminal geometry (`geometry m (actualState m p₁) =
geometry m (actualState m p₂)`), then for EVERY bare native word `u` (WITHOUT the terminal
prefix `T`!):
1. The bare matter outputs agree: `Tr_M(W * Δ * Wᴴ) = 0` where
   `W = ProcessEmbedding.circuit m.core.alphabet u` and `Δ = X₁ - X₂`.
2. In the `.quantum` background, the bare mediator population diagonals ALSO agree! -/
theorem dynamicsThroughG_bare_word_eq (m : Model) (hDirect : m.core.direct = none)
    (hDyn : DynamicsThroughG m) (p₁ p₂ : Preparation m)
    (hGeo : geometry m (actualState m p₁) = geometry m (actualState m p₂))
    (u : List (Fin m.core.primitiveCount)) :
    let W := ProcessEmbedding.circuit m.core.alphabet u
    let Δ := p₁.val.matter.matrix ⊗ₖ p₁.val.mediator.matrix -
             p₂.val.matter.matrix ⊗ₖ p₂.val.mediator.matrix
    partialTraceRight (W * Δ * Wᴴ) = 0 ∧
    (m.core.background = .quantum →
      ∀ i : Fin m.core.mediatorSize,
        (∑ q : Path, (W * Δ * Wᴴ) (q, i) (q, i)) = 0) := by
  let T := ProcessEmbedding.circuit m.core.alphabet m.core.word
  let W := ProcessEmbedding.circuit m.core.alphabet u
  let X₁ := p₁.val.matter.matrix ⊗ₖ p₁.val.mediator.matrix
  let X₂ := p₂.val.matter.matrix ⊗ₖ p₂.val.mediator.matrix
  let Δ := X₁ - X₂
  have hT_unit : Tᴴ * T = 1 :=
    ProcessEmbedding.circuit_valid m.core.alphabet m.core.word
  have hAct : ∀ p : Preparation m,
      (actualState m p).val.1 = T * (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix) * Tᴴ := by
    intro p
    change (FrozenCarrier.nativeOutput m.core p.val).matrix = _
    unfold FrozenCarrier.nativeOutput FrozenCarrier.directInput
    rw [hDirect]
    rfl
  have hPostQ : ∀ k : ℕ,
      partialTraceRightLinear (Fin m.core.mediatorSize)
        ((W * T ^ (k + 1)) * Δ * (W * T ^ (k + 1))ᴴ) = 0 := by
    intro k
    let u' := repeatWord m.core.word k ++ u
    have hEq := (dynamicsThroughG_fibre_eq m hDyn (actualState m p₁) (actualState m p₂) hGeo u').1
    have hMat : partialTraceRight (futureObject m u' [] (actualState m p₁)).1 =
        partialTraceRight (futureObject m u' [] (actualState m p₂)).1 :=
      congrArg Prod.fst hEq
    have hW' : ProcessEmbedding.circuit m.core.alphabet u' * T = W * T ^ (k + 1) := by
      simp only [u', circuit_append_rev, circuit_repeatWord, W, T, pow_succ, Matrix.mul_assoc]
    have hF : ∀ p : Preparation m,
        (futureObject m u' [] (actualState m p)).1 =
        (W * T ^ (k + 1)) * (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix) *
          (W * T ^ (k + 1))ᴴ := by
      intro p
      simp only [futureObject, hAct p, ← hW', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hF p₁, hF p₂] at hMat
    simp only [partialTraceRightLinear, LinearMap.coe_mk, AddHom.coe_mk, Δ, Matrix.mul_sub,
      Matrix.sub_mul, partialTraceRight_sub]
    exact sub_eq_zero.mpr hMat
  have hBareQ : partialTraceRight (W * Δ * Wᴴ) = 0 :=
    bare_word_annihilation_of_post_terminal T W hT_unit
      (partialTraceRightLinear (Fin m.core.mediatorSize)) Δ hPostQ
  refine ⟨hBareQ, ?_⟩
  intro hBg
  have hPostG : ∀ k : ℕ,
      mediatorDiagLinear (Fin m.core.mediatorSize)
        ((W * T ^ (k + 1)) * Δ * (W * T ^ (k + 1))ᴴ) = 0 := by
    intro k
    let u' := repeatWord m.core.word k ++ u
    have hEq := (dynamicsThroughG_fibre_eq m hDyn (actualState m p₁) (actualState m p₂) hGeo u').2
    have hG1 := congrArg Prod.fst hEq
    simp only [futureGeometry, hBg] at hG1
    have hFun := Sum.inl.inj hG1
    have hW' : ProcessEmbedding.circuit m.core.alphabet u' * T = W * T ^ (k + 1) := by
      simp only [u', circuit_append_rev, circuit_repeatWord, W, T, pow_succ, Matrix.mul_assoc]
    have hF : ∀ p : Preparation m,
        (futureObject m u' [] (actualState m p)).1 =
        (W * T ^ (k + 1)) * (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix) *
          (W * T ^ (k + 1))ᴴ := by
      intro p
      simp only [futureObject, hAct p, ← hW', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    funext i
    have hi := congrFun hFun i
    rw [hF p₁, hF p₂] at hi
    have hHerm : ∀ p : Preparation m,
        ((W * T ^ (k + 1)) * (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix) *
          (W * T ^ (k + 1))ᴴ).IsHermitian := by
      intro p
      have hPos : (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix).PosSemidef :=
        (p.val.matter.tensor p.val.mediator).positive
      exact (hPos.mul_mul_conjTranspose_same (W * T ^ (k + 1))).isHermitian
    have hDiagReal : ∀ (A : CMatrix (Path × Fin m.core.mediatorSize)
        (Path × Fin m.core.mediatorSize)), A.IsHermitian →
        ∀ i, (∑ q : Path, A (q, i) (q, i)).im = 0 := by
      intro A hA i
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro q _
      have hq : star (A (q, i) (q, i)) = A (q, i) (q, i) := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq (q, i)) (q, i)
      have hq' := congrArg Complex.im hq
      simp only [Complex.star_def, Complex.conj_im] at hq'
      linarith
    have hSub : ∀ (A : CMatrix (Path × Fin m.core.mediatorSize)
        (Path × Fin m.core.mediatorSize)),
        (partialTraceRight (A.submatrix
          (Equiv.prodComm Path (Fin m.core.mediatorSize)).symm
          (Equiv.prodComm Path (Fin m.core.mediatorSize)).symm) i i) =
        ∑ q : Path, A (q, i) (q, i) := by
      intro A
      simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hSub, hSub] at hi
    have hCeq : (∑ q : Path, ((W * T ^ (k + 1)) * X₁ * (W * T ^ (k + 1))ᴴ) (q, i) (q, i)) =
        (∑ q : Path, ((W * T ^ (k + 1)) * X₂ * (W * T ^ (k + 1))ᴴ) (q, i) (q, i)) := by
      apply Complex.ext
      · exact hi
      · rw [hDiagReal _ (hHerm p₁) i, hDiagReal _ (hHerm p₂) i]
    simp only [mediatorDiagLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Δ,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hCeq
  have hBareG := bare_word_annihilation_of_post_terminal T W hT_unit
    (mediatorDiagLinear (Fin m.core.mediatorSize)) Δ hPostG
  intro i
  exact congrFun hBareG i

end BareWordExtraction

/-! ### Section 9: P7002 Spectral-Width Lemma & Transported-Order Local-Gate Rigidity -/

section P7002SpectralWidth

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Maximum eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
def specMax {H : CMatrix B B} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues

/-- Minimum eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
def specMin {H : CMatrix B B} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

theorem specMax_le_iff {H : CMatrix B B} (hH : H.IsHermitian) (c : ℝ) :
    specMax hH ≤ c ↔ ((c : ℂ) • (1 : CMatrix B B) - H).PosSemidef := by
  let U : CMatrix B B := (hH.eigenvectorUnitary : CMatrix B B)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hDiag : Uᴴ * ((c : ℂ) • (1 : CMatrix B B) - H) * U =
      Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUHU]
    have hH' : Uᴴ * H * U = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      calc Uᴴ * H * U
          = Uᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U := by rw [← hspec]
        _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
            rw [hUHU, Matrix.one_mul, Matrix.mul_one]
    rw [hH']
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_sub]
    · simp [hij]
  constructor
  · intro hle
    have hD : (Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hi : hH.eigenvalues i ≤ c := le_trans (Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)) hle
      exact (ofReal_nonneg_iff _).mpr (sub_nonneg.mpr hi)
    have hConj := hD.mul_mul_conjTranspose_same U
    have hBack : U * (Uᴴ * ((c : ℂ) • (1 : CMatrix B B) - H) * U) * Uᴴ =
        (c : ℂ) • (1 : CMatrix B B) - H := by
      calc U * (Uᴴ * ((c : ℂ) • (1 : CMatrix B B) - H) * U) * Uᴴ
          = (U * Uᴴ) * ((c : ℂ) • (1 : CMatrix B B) - H) * (U * Uᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (c : ℂ) • (1 : CMatrix B B) - H := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rwa [← hDiag, hBack] at hConj
  · intro hPos
    have hD : (Matrix.diagonal (fun i => ((c - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
      rw [← hDiag]; exact hPos.conjTranspose_mul_mul_same U
    rw [Matrix.posSemidef_diagonal_iff] at hD
    rw [specMax, Finset.sup'_le_iff]
    intro i _
    have hi := (ofReal_nonneg_iff _).mp (hD i)
    linarith

theorem le_specMin_iff {H : CMatrix B B} (hH : H.IsHermitian) (c : ℝ) :
    c ≤ specMin hH ↔ (H - (c : ℂ) • (1 : CMatrix B B)).PosSemidef := by
  let U : CMatrix B B := (hH.eigenvectorUnitary : CMatrix B B)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hDiag : Uᴴ * (H - (c : ℂ) • (1 : CMatrix B B)) * U =
      Matrix.diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUHU]
    have hH' : Uᴴ * H * U = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      calc Uᴴ * H * U
          = Uᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U := by rw [← hspec]
        _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
            rw [hUHU, Matrix.one_mul, Matrix.mul_one]
    rw [hH']
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_sub]
    · simp [hij]
  constructor
  · intro hle
    have hD : (Matrix.diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hi : c ≤ hH.eigenvalues i := le_trans hle (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i))
      exact (ofReal_nonneg_iff _).mpr (sub_nonneg.mpr hi)
    have hConj := hD.mul_mul_conjTranspose_same U
    have hBack : U * (Uᴴ * (H - (c : ℂ) • (1 : CMatrix B B)) * U) * Uᴴ =
        H - (c : ℂ) • (1 : CMatrix B B) := by
      calc U * (Uᴴ * (H - (c : ℂ) • (1 : CMatrix B B)) * U) * Uᴴ
          = (U * Uᴴ) * (H - (c : ℂ) • (1 : CMatrix B B)) * (U * Uᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = H - (c : ℂ) • (1 : CMatrix B B) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rwa [← hDiag, hBack] at hConj
  · intro hPos
    have hD : (Matrix.diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ))).PosSemidef := by
      rw [← hDiag]; exact hPos.conjTranspose_mul_mul_same U
    rw [Matrix.posSemidef_diagonal_iff] at hD
    rw [specMin, Finset.le_inf'_iff]
    intro i _
    have hi := (ofReal_nonneg_iff _).mp (hD i)
    linarith

theorem specMax_congr {H₁ H₂ : CMatrix B B} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian)
    (heq : H₁ = H₂) : specMax h1 = specMax h2 := by
  subst heq; rfl

theorem specMin_congr {H₁ H₂ : CMatrix B B} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian)
    (heq : H₁ = H₂) : specMin h1 = specMin h2 := by
  subst heq; rfl

theorem specMax_conj_unitary {H V : CMatrix B B} (hH : H.IsHermitian)
    (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1) (hVH : (Vᴴ * H * V).IsHermitian) :
    specMax hVH = specMax hH := by
  apply le_antisymm
  · rw [specMax_le_iff]
    have h0 : ((specMax hH : ℂ) • (1 : CMatrix B B) - H).PosSemidef :=
      (specMax_le_iff hH (specMax hH)).mp le_rfl
    have h1 := h0.conjTranspose_mul_mul_same V
    have hEq : Vᴴ * ((specMax hH : ℂ) • (1 : CMatrix B B) - H) * V =
        (specMax hH : ℂ) • (1 : CMatrix B B) - Vᴴ * H * V := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV2]
    rwa [hEq] at h1
  · rw [specMax_le_iff]
    have h0 : ((specMax hVH : ℂ) • (1 : CMatrix B B) - Vᴴ * H * V).PosSemidef :=
      (specMax_le_iff hVH (specMax hVH)).mp le_rfl
    have h1 := h0.mul_mul_conjTranspose_same V
    have hEq : V * ((specMax hVH : ℂ) • (1 : CMatrix B B) - Vᴴ * H * V) * Vᴴ =
        (specMax hVH : ℂ) • (1 : CMatrix B B) - H := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV1]
      congr 1
      calc V * (Vᴴ * H * V) * Vᴴ = (V * Vᴴ) * H * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
    rwa [hEq] at h1

theorem specMin_conj_unitary {H V : CMatrix B B} (hH : H.IsHermitian)
    (hV1 : V * Vᴴ = 1) (hV2 : Vᴴ * V = 1) (hVH : (Vᴴ * H * V).IsHermitian) :
    specMin hVH = specMin hH := by
  apply le_antisymm
  · rw [le_specMin_iff]
    have h0 : (Vᴴ * H * V - (specMin hVH : ℂ) • (1 : CMatrix B B)).PosSemidef :=
      (le_specMin_iff hVH (specMin hVH)).mp le_rfl
    have h1 := h0.mul_mul_conjTranspose_same V
    have hEq : V * (Vᴴ * H * V - (specMin hVH : ℂ) • (1 : CMatrix B B)) * Vᴴ =
        H - (specMin hVH : ℂ) • (1 : CMatrix B B) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV1]
      congr 1
      calc V * (Vᴴ * H * V) * Vᴴ = (V * Vᴴ) * H * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
    rwa [hEq] at h1
  · rw [le_specMin_iff]
    have h0 : (H - (specMin hH : ℂ) • (1 : CMatrix B B)).PosSemidef :=
      (le_specMin_iff hH (specMin hH)).mp le_rfl
    have h1 := h0.conjTranspose_mul_mul_same V
    have hEq : Vᴴ * (H - (specMin hH : ℂ) • (1 : CMatrix B B)) * V =
        Vᴴ * H * V - (specMin hH : ℂ) • (1 : CMatrix B B) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV2]
    rwa [hEq] at h1

theorem specMax_sub_scalar {H : CMatrix B B} (hH : H.IsHermitian) (s : ℝ)
    (hS : ((s : ℂ) • (1 : CMatrix B B) - H).IsHermitian) :
    specMax hS = s - specMin hH := by
  apply le_antisymm
  · rw [specMax_le_iff]
    have h0 : (H - (specMin hH : ℂ) • (1 : CMatrix B B)).PosSemidef :=
      (le_specMin_iff hH (specMin hH)).mp le_rfl
    have hEq : ((s - specMin hH : ℝ) : ℂ) • (1 : CMatrix B B) - ((s : ℂ) • 1 - H) =
        H - (specMin hH : ℂ) • (1 : CMatrix B B) := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rwa [hEq]
  · have h0 : ((specMax hS : ℂ) • (1 : CMatrix B B) - ((s : ℂ) • 1 - H)).PosSemidef :=
      (specMax_le_iff hS (specMax hS)).mp le_rfl
    have hEq : (specMax hS : ℂ) • (1 : CMatrix B B) - ((s : ℂ) • 1 - H) =
        H - ((s - specMax hS : ℝ) : ℂ) • (1 : CMatrix B B) := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [hEq] at h0
    have hle := (le_specMin_iff hH (s - specMax hS)).mpr h0
    linarith

theorem specMin_sub_scalar {H : CMatrix B B} (hH : H.IsHermitian) (s : ℝ)
    (hS : ((s : ℂ) • (1 : CMatrix B B) - H).IsHermitian) :
    specMin hS = s - specMax hH := by
  apply le_antisymm
  · have h0 : (((s : ℂ) • 1 - H) - (specMin hS : ℂ) • (1 : CMatrix B B)).PosSemidef :=
      (le_specMin_iff hS (specMin hS)).mp le_rfl
    have hEq : ((s : ℂ) • 1 - H) - (specMin hS : ℂ) • (1 : CMatrix B B) =
        ((s - specMin hS : ℝ) : ℂ) • (1 : CMatrix B B) - H := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [hEq] at h0
    have hle := (specMax_le_iff hH (s - specMin hS)).mpr h0
    linarith
  · rw [le_specMin_iff]
    have h0 : ((specMax hH : ℂ) • (1 : CMatrix B B) - H).PosSemidef :=
      (specMax_le_iff hH (specMax hH)).mp le_rfl
    have hEq : ((s : ℂ) • 1 - H) - ((s - specMax hH : ℝ) : ℂ) • (1 : CMatrix B B) =
        (specMax hH : ℂ) • (1 : CMatrix B B) - H := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rwa [hEq]

theorem specMax_smul_nonneg {H : CMatrix B B} (hH : H.IsHermitian) (p : ℝ) (hp : 0 ≤ p)
    (hpH : ((p : ℂ) • H).IsHermitian) :
    specMax hpH = p * specMax hH := by
  by_cases hp0 : p = 0
  · subst hp0
    set c0 : ℝ := specMax hpH
    apply le_antisymm
    · rw [specMax_le_iff]
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      exact Matrix.PosSemidef.zero
    · have hpos : ((c0 : ℂ) • (1 : CMatrix B B) - ((0 : ℝ) : ℂ) • H).PosSemidef :=
        (specMax_le_iff hpH c0).mp le_rfl
      simp only [Complex.ofReal_zero, zero_smul, sub_zero] at hpos
      have hb : B := Classical.arbitrary B
      have hdiag := hpos.diag_nonneg (i := hb)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        ofReal_nonneg_iff] at hdiag
      linarith
  · apply le_antisymm
    · rw [specMax_le_iff]
      have h0 : ((specMax hH : ℂ) • (1 : CMatrix B B) - H).PosSemidef :=
        (specMax_le_iff hH (specMax hH)).mp le_rfl
      have h1 := h0.smul hp
      have hEq : p • ((specMax hH : ℂ) • (1 : CMatrix B B) - H) =
          ((p * specMax hH : ℝ) : ℂ) • (1 : CMatrix B B) - (p : ℂ) • H := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, mul_sub, mul_assoc]
      rwa [hEq] at h1
    · have h0 : ((specMax hpH : ℂ) • (1 : CMatrix B B) - (p : ℂ) • H).PosSemidef :=
        (specMax_le_iff hpH (specMax hpH)).mp le_rfl
      have h1 := h0.smul (inv_nonneg.mpr hp)
      have hEq : p⁻¹ • ((specMax hpH : ℂ) • (1 : CMatrix B B) - (p : ℂ) • H) =
          ((p⁻¹ * specMax hpH : ℝ) : ℂ) • (1 : CMatrix B B) - H := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, mul_sub]
        have hpinv : ((p⁻¹ : ℝ) : ℂ) * (p : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hp0, Complex.ofReal_one]
        rw [← mul_assoc, ← mul_assoc, hpinv, one_mul]
      rw [hEq] at h1
      have hle := (specMax_le_iff hH (p⁻¹ * specMax hpH)).mpr h1
      have hmul := mul_le_mul_of_nonneg_left hle hp
      rwa [← mul_assoc, mul_inv_cancel₀ hp0, one_mul] at hmul

theorem specMin_smul_nonneg {H : CMatrix B B} (hH : H.IsHermitian) (p : ℝ) (hp : 0 ≤ p)
    (hpH : ((p : ℂ) • H).IsHermitian) :
    specMin hpH = p * specMin hH := by
  by_cases hp0 : p = 0
  · subst hp0
    set c0 : ℝ := specMin hpH
    apply le_antisymm
    · have hpos : (((0 : ℝ) : ℂ) • H - (c0 : ℂ) • (1 : CMatrix B B)).PosSemidef :=
        (le_specMin_iff hpH c0).mp le_rfl
      simp only [Complex.ofReal_zero, zero_smul, zero_sub] at hpos
      have hb : B := Classical.arbitrary B
      have hdiag := hpos.diag_nonneg (i := hb)
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        ← Complex.ofReal_neg, ofReal_nonneg_iff] at hdiag
      linarith
    · rw [le_specMin_iff]
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      exact Matrix.PosSemidef.zero
  · apply le_antisymm
    · have h0 : ((p : ℂ) • H - (specMin hpH : ℂ) • (1 : CMatrix B B)).PosSemidef :=
        (le_specMin_iff hpH (specMin hpH)).mp le_rfl
      have h1 := h0.smul (inv_nonneg.mpr hp)
      have hEq : p⁻¹ • ((p : ℂ) • H - (specMin hpH : ℂ) • (1 : CMatrix B B)) =
          H - ((p⁻¹ * specMin hpH : ℝ) : ℂ) • (1 : CMatrix B B) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, mul_sub]
        have hpinv : ((p⁻¹ : ℝ) : ℂ) * (p : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hp0, Complex.ofReal_one]
        rw [← mul_assoc, ← mul_assoc, hpinv, one_mul]
      rw [hEq] at h1
      have hle := (le_specMin_iff hH (p⁻¹ * specMin hpH)).mpr h1
      have hmul := mul_le_mul_of_nonneg_left hle hp
      rwa [← mul_assoc, mul_inv_cancel₀ hp0, one_mul] at hmul
    · rw [le_specMin_iff]
      have h0 : (H - (specMin hH : ℂ) • (1 : CMatrix B B)).PosSemidef :=
        (le_specMin_iff hH (specMin hH)).mp le_rfl
      have h1 := h0.smul hp
      have hEq : p • (H - (specMin hH : ℂ) • (1 : CMatrix B B)) =
          (p : ℂ) • H - ((p * specMin hH : ℝ) : ℂ) • (1 : CMatrix B B) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, mul_sub, mul_assoc]
      rwa [hEq] at h1

theorem eq_smul_one_of_specMax_eq_specMin {H : CMatrix B B} (hH : H.IsHermitian)
    (hEq : specMax hH = specMin hH) :
    H = (specMin hH : ℂ) • (1 : CMatrix B B) := by
  let U : CMatrix B B := (hH.eigenvectorUnitary : CMatrix B B)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hall : ∀ i : B, hH.eigenvalues i = specMin hH := by
    intro i
    apply le_antisymm
    · exact le_trans (Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)) hEq.le
    · exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
  have hD : Matrix.diagonal (fun i : B => (hH.eigenvalues i : ℂ)) =
      (specMin hH : ℂ) • (1 : CMatrix B B) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hall i]
    · simp [hij]
  calc H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := hspec
    _ = U * ((specMin hH : ℂ) • (1 : CMatrix B B)) * Uᴴ := by rw [hD]
    _ = (specMin hH : ℂ) • (1 : CMatrix B B) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]

omit [DecidableEq B] [Nonempty B] in
/-- Helper: `(Mᴴ * M).mulVec v = 0 ↔ M.mulVec v = 0`. -/
private theorem conjTranspose_mul_mulVec_eq_zero_iff (M : CMatrix B B) (v : B → ℂ) :
    (Mᴴ * M).mulVec v = 0 ↔ M.mulVec v = 0 := by
  constructor
  · intro h
    have hdot : star (M.mulVec v) ⬝ᵥ M.mulVec v = 0 := by
      have h1 : star (M.mulVec v) ⬝ᵥ M.mulVec v = star v ⬝ᵥ (Mᴴ * M).mulVec v := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        calc ∑ x : B, ∑ z : B, ∑ y : B, star (M x y) * star (v y) * (M x z * v z)
            = ∑ x : B, ∑ y : B, ∑ z : B, star (M x y) * star (v y) * (M x z * v z) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ y : B, ∑ x : B, ∑ z : B, star (M x y) * star (v y) * (M x z * v z) :=
              Finset.sum_comm
          _ = ∑ y : B, ∑ z : B, ∑ x : B, star (M x y) * star (v y) * (M x z * v z) :=
              Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ y : B, ∑ z : B, ∑ x : B, star (v y) * (star (M x y) * M x z * v z) :=
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h, dotProduct_zero]
    funext i
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    simp_rw [star_mul_self_re] at hre
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hre i
      (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp h0
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

omit [Nonempty B] in
private theorem eigenvectorBasis_star_dot_self {H : CMatrix B B} (hH : H.IsHermitian) (i : B) :
    star (hH.eigenvectorBasis i : B → ℂ) ⬝ᵥ (hH.eigenvectorBasis i : B → ℂ) = 1 := by
  let v : B → ℂ := hH.eigenvectorBasis i
  have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  rw [EuclideanSpace.norm_eq] at hnorm
  have hsq : ∑ j : B, ‖v j‖ ^ 2 = 1 := by
    have hnn : 0 ≤ ∑ j : B, ‖v j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    nlinarith [Real.sq_sqrt hnn]
  apply Complex.ext
  · change (∑ j : B, star (v j) * v j).re = 1
    rw [Complex.re_sum]
    have hterm : ∀ j : B, (star (v j) * v j).re = ‖v j‖ ^ 2 := by
      intro j; rw [star_mul_self_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]; exact hsq
  · change (∑ j : B, star (v j) * v j).im = 0
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro j _; exact star_mul_self_im (v j)

/-- Helper: for any square matrix `M : CMatrix B B`, `specMax (Mᴴ * M) ≤ specMax (M * Mᴴ)`. -/
private theorem specMax_conjTranspose_mul_le (M : CMatrix B B)
    (h1 : (Mᴴ * M).IsHermitian) (h2 : (M * Mᴴ).IsHermitian) :
    specMax h1 ≤ specMax h2 := by
  have hPos : ((specMax h2 : ℂ) • (1 : CMatrix B B) - M * Mᴴ).PosSemidef :=
    (specMax_le_iff h2 (specMax h2)).mp le_rfl
  have hPull := hPos.conjTranspose_mul_mul_same M
  rw [specMax, Finset.sup'_le_iff]
  intro i _
  let v : B → ℂ := h1.eigenvectorBasis i
  have hv_norm : star v ⬝ᵥ v = 1 := eigenvectorBasis_star_dot_self h1 i
  have hv_eig : (Mᴴ * M).mulVec v = (h1.eigenvalues i : ℂ) • v := by
    simpa [v] using h1.mulVec_eigenvectorBasis i
  have hnonneg : 0 ≤ h1.eigenvalues i := (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i
  have hQuad : 0 ≤ star v ⬝ᵥ (Mᴴ * ((specMax h2 : ℂ) • (1 : CMatrix B B) - M * Mᴴ) * M).mulVec v :=
    hPull.dotProduct_mulVec_nonneg v
  have hEval : star v ⬝ᵥ (Mᴴ * ((specMax h2 : ℂ) • (1 : CMatrix B B) - M * Mᴴ) * M).mulVec v =
      ((h1.eigenvalues i * (specMax h2 - h1.eigenvalues i) : ℝ) : ℂ) := by
    have hMat : Mᴴ * ((specMax h2 : ℂ) • (1 : CMatrix B B) - M * Mᴴ) * M =
        (specMax h2 : ℂ) • (Mᴴ * M) - (Mᴴ * M) * (Mᴴ * M) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have hv_sq : ((Mᴴ * M) * (Mᴴ * M)).mulVec v =
        ((h1.eigenvalues i : ℂ) * (h1.eigenvalues i : ℂ)) • v := by
      rw [← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, hv_eig, smul_smul]
    rw [hMat, Matrix.sub_mulVec, Matrix.smul_mulVec, hv_eig, hv_sq, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, hv_norm]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [hEval] at hQuad
  have hR : 0 ≤ h1.eigenvalues i * (specMax h2 - h1.eigenvalues i) := (ofReal_nonneg_iff _).mp hQuad
  by_cases h0 : h1.eigenvalues i = 0
  · rw [h0]
    have hb : B := Classical.arbitrary B
    exact le_trans ((posSemidef_mul_conjTranspose_self' M).eigenvalues_nonneg hb)
      (Finset.le_sup' h2.eigenvalues (Finset.mem_univ hb))
  · have hpos : 0 < h1.eigenvalues i := lt_of_le_of_ne hnonneg (Ne.symm h0)
    nlinarith

theorem specMax_conjTranspose_mul_eq (M : CMatrix B B)
    (h1 : (Mᴴ * M).IsHermitian) (h2 : (M * Mᴴ).IsHermitian) :
    specMax h1 = specMax h2 := by
  apply le_antisymm
  · exact specMax_conjTranspose_mul_le M h1 h2
  · have h1' : ((Mᴴ)ᴴ * Mᴴ).IsHermitian := by simpa using h2
    have h2' : (Mᴴ * (Mᴴ)ᴴ).IsHermitian := by simpa using h1
    have hle := specMax_conjTranspose_mul_le Mᴴ h1' h2'
    have hEq1 : specMax h1' = specMax h2 := specMax_congr h1' h2 (by simp)
    have hEq2 : specMax h2' = specMax h1 := specMax_congr h2' h1 (by simp)
    linarith

/-- Helper: for any square matrix `M : CMatrix B B`, `specMin (M * Mᴴ) ≤ specMin (Mᴴ * M)`. -/
private theorem specMin_mul_conjTranspose_le (M : CMatrix B B)
    (h1 : (Mᴴ * M).IsHermitian) (h2 : (M * Mᴴ).IsHermitian) :
    specMin h2 ≤ specMin h1 := by
  by_cases hMin0 : specMin h1 = 0
  · rw [hMin0]
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h1.eigenvalues
    let v : B → ℂ := h1.eigenvectorBasis i0
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖h1.eigenvectorBasis i0‖ = 1 := h1.eigenvectorBasis.orthonormal.1 i0
      have hzero : h1.eigenvectorBasis i0 = 0 := by
        ext j; exact congrFun h0 j
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hMv0 : M.mulVec v = 0 := by
      rw [← conjTranspose_mul_mulVec_eq_zero_iff]
      have heig : (Mᴴ * M).mulVec v = (h1.eigenvalues i0 : ℂ) • v := by
        simpa [v] using h1.mulVec_eigenvectorBasis i0
      rw [heig, ← hi0, ← specMin, hMin0, Complex.ofReal_zero, zero_smul]
    have hDet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv0⟩
    have hDetH0 : Mᴴ.det = 0 := by rw [Matrix.det_conjTranspose, hDet0, star_zero]
    obtain ⟨w, hw_ne, hMw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetH0
    have hPos : (M * Mᴴ - (specMin h2 : ℂ) • (1 : CMatrix B B)).PosSemidef :=
      (le_specMin_iff h2 (specMin h2)).mp le_rfl
    have hQuad : 0 ≤ star w ⬝ᵥ (M * Mᴴ - (specMin h2 : ℂ) • (1 : CMatrix B B)).mulVec w :=
      hPos.dotProduct_mulVec_nonneg w
    have hMMw : (M * Mᴴ).mulVec w = 0 := by rw [← Matrix.mulVec_mulVec, hMw0, Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, hMMw, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
      dotProduct_smul] at hQuad
    have hw_pos : 0 < (star w ⬝ᵥ w).re := by
      have hre : (star w ⬝ᵥ w).re = ∑ j : B, Complex.normSq (w j) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ => star_mul_self_re (w j)
      rw [hre]
      have hnn : 0 ≤ ∑ j : B, Complex.normSq (w j) := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hw_ne ?_)
      funext j
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp h0 j (Finset.mem_univ j))
    have hreQ : 0 ≤ -specMin h2 * (star w ⬝ᵥ w).re := by
      have h1' := (Complex.nonneg_iff.mp hQuad).1
      simp only [Complex.neg_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at h1'
      linarith
    nlinarith
  · have hPos : (M * Mᴴ - (specMin h2 : ℂ) • (1 : CMatrix B B)).PosSemidef :=
      (le_specMin_iff h2 (specMin h2)).mp le_rfl
    have hPull := hPos.conjTranspose_mul_mul_same M
    change specMin h2 ≤ Finset.univ.inf' Finset.univ_nonempty h1.eigenvalues
    rw [Finset.le_inf'_iff]
    intro i _
    let v : B → ℂ := h1.eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := eigenvectorBasis_star_dot_self h1 i
    have hv_eig : (Mᴴ * M).mulVec v = (h1.eigenvalues i : ℂ) • v := by
      simpa [v] using h1.mulVec_eigenvectorBasis i
    have hMin_nn : 0 ≤ specMin h1 := by
      rw [specMin, Finset.le_inf'_iff]
      intro j _; exact (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg j
    have hpos : 0 < h1.eigenvalues i :=
      lt_of_lt_of_le (lt_of_le_of_ne hMin_nn (Ne.symm hMin0))
        (Finset.inf'_le h1.eigenvalues (Finset.mem_univ i))
    have hQuad : 0 ≤ star v ⬝ᵥ (Mᴴ * (M * Mᴴ - (specMin h2 : ℂ) • (1 : CMatrix B B)) * M).mulVec v :=
      hPull.dotProduct_mulVec_nonneg v
    have hEval : star v ⬝ᵥ (Mᴴ * (M * Mᴴ - (specMin h2 : ℂ) • (1 : CMatrix B B)) * M).mulVec v =
        ((h1.eigenvalues i * (h1.eigenvalues i - specMin h2) : ℝ) : ℂ) := by
      have hMat : Mᴴ * (M * Mᴴ - (specMin h2 : ℂ) • (1 : CMatrix B B)) * M =
          (Mᴴ * M) * (Mᴴ * M) - (specMin h2 : ℂ) • (Mᴴ * M) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      have hv_sq : ((Mᴴ * M) * (Mᴴ * M)).mulVec v =
          ((h1.eigenvalues i : ℂ) * (h1.eigenvalues i : ℂ)) • v := by
        rw [← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, hv_eig, smul_smul]
      rw [hMat, Matrix.sub_mulVec, Matrix.smul_mulVec, hv_eig, hv_sq, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, hv_norm]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    rw [hEval] at hQuad
    have hR : 0 ≤ h1.eigenvalues i * (h1.eigenvalues i - specMin h2) := (ofReal_nonneg_iff _).mp hQuad
    nlinarith

theorem specMin_conjTranspose_mul_eq (M : CMatrix B B)
    (h1 : (Mᴴ * M).IsHermitian) (h2 : (M * Mᴴ).IsHermitian) :
    specMin h1 = specMin h2 := by
  apply le_antisymm
  · have h1' : ((Mᴴ)ᴴ * Mᴴ).IsHermitian := by simpa using h2
    have h2' : (Mᴴ * (Mᴴ)ᴴ).IsHermitian := by simpa using h1
    have hle := specMin_mul_conjTranspose_le Mᴴ h1' h2'
    have hEq1 : specMin h1' = specMin h2 := specMin_congr h1' h2 (by simp)
    have hEq2 : specMin h2' = specMin h1 := specMin_congr h2' h1 (by simp)
    linarith
  · exact specMin_mul_conjTranspose_le M h1 h2

/-- **P7002 §2 Spectral-Width Local-Gate Rigidity Theorem (Arbitrary Finite Bus `B`, Arbitrary
Unitary Bus Histories `V₀, V₁`):**
Let `U₀₀, U₀₁, U₁₀, U₁₁ : CMatrix B B` be the four `B × B` blocks of a local unitary on
`Qubit × B` (`U₀₀ U₀₀ᴴ + U₀₁ U₀₁ᴴ = 1`, `U₀₀ᴴ U₀₀ + U₁₀ᴴ U₁₀ = 1`, `U₀₁ᴴ U₀₁ + U₁₁ᴴ U₁₁ = 1`),
and let `V₀, V₁ : CMatrix B B` be arbitrary unitary bus histories.
If unequal nonnegative weights `p, q : ℝ` (`p ≥ 0, q ≥ 0, p ≠ q`) give a constant active-site
marginal in its eigenbasis:
- Eq. (1): `p • (V₀ᴴ * U₀₀ᴴ * U₀₀ * V₀) + q • (V₁ᴴ * U₀₁ᴴ * U₀₁ * V₁) = s • 1`, and
- Eq. (2): `p • (V₀ᴴ * U₁₀ᴴ * U₀₀ * V₀) + q • (V₁ᴴ * U₁₁ᴴ * U₀₁ * V₁) = 0`,
then the gate is **strictly block-monomial** in the matter basis: either
`U₀₀ = 0 ∧ U₁₁ = 0` (exact matter flip with unitary bus responses `U₀₁, U₁₀`), or
`U₀₁ = 0 ∧ U₁₀ = 0` (exact matter preservation with unitary bus responses `U₀₀, U₁₁`). -/
theorem p7002_spectral_width_rigidity
    (U₀₀ U₀₁ U₁₀ U₁₁ V₀ V₁ : CMatrix B B) (p q s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q)
    (hV0_1 : V₀ * V₀ᴴ = 1) (hV0_2 : V₀ᴴ * V₀ = 1)
    (hV1_1 : V₁ * V₁ᴴ = 1) (hV1_2 : V₁ᴴ * V₁ = 1)
    (hRow0 : U₀₀ * U₀₀ᴴ + U₀₁ * U₀₁ᴴ = 1)
    (hCol0 : U₀₀ᴴ * U₀₀ + U₁₀ᴴ * U₁₀ = 1)
    (hCol1 : U₀₁ᴴ * U₀₁ + U₁₁ᴴ * U₁₁ = 1)
    (hEq1 : (p : ℂ) • (V₀ᴴ * (U₀₀ᴴ * U₀₀) * V₀) + (q : ℂ) • (V₁ᴴ * (U₀₁ᴴ * U₀₁) * V₁) =
      (s : ℂ) • (1 : CMatrix B B))
    (hEq2 : (p : ℂ) • (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀) + (q : ℂ) • (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁) = 0) :
    (U₀₀ = 0 ∧ U₁₁ = 0 ∧ U₀₁ᴴ * U₀₁ = 1 ∧ U₁₀ᴴ * U₁₀ = 1) ∨
    (U₀₁ = 0 ∧ U₁₀ = 0 ∧ U₀₀ᴴ * U₀₀ = 1 ∧ U₁₁ᴴ * U₁₁ = 1) := by
  have hA : (U₀₀ᴴ * U₀₀).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self U₀₀).isHermitian
  have hA' : (U₀₀ * U₀₀ᴴ).IsHermitian := (posSemidef_mul_conjTranspose_self' U₀₀).isHermitian
  have hB : (U₀₁ᴴ * U₀₁).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self U₀₁).isHermitian
  have hB' : (U₀₁ * U₀₁ᴴ).IsHermitian := (posSemidef_mul_conjTranspose_self' U₀₁).isHermitian
  have hAt : (V₀ᴴ * (U₀₀ᴴ * U₀₀) * V₀).IsHermitian :=
    ((Matrix.posSemidef_conjTranspose_mul_self U₀₀).conjTranspose_mul_mul_same V₀).isHermitian
  have hBt : (V₁ᴴ * (U₀₁ᴴ * U₀₁) * V₁).IsHermitian :=
    ((Matrix.posSemidef_conjTranspose_mul_self U₀₁).conjTranspose_mul_mul_same V₁).isHermitian
  have hpAt : ((p : ℂ) • (V₀ᴴ * (U₀₀ᴴ * U₀₀) * V₀)).IsHermitian := by
    have := ((Matrix.posSemidef_conjTranspose_mul_self U₀₀).conjTranspose_mul_mul_same V₀).smul hp
    simpa only [Complex.real_smul] using this.isHermitian
  have hqBt : ((q : ℂ) • (V₁ᴴ * (U₀₁ᴴ * U₀₁) * V₁)).IsHermitian := by
    have := ((Matrix.posSemidef_conjTranspose_mul_self U₀₁).conjTranspose_mul_mul_same V₁).smul hq
    simpa only [Complex.real_smul] using this.isHermitian
  -- Step 1: Same spectral width for A = U₀₀ᴴ U₀₀ and B = U₀₁ᴴ U₀₁
  have hB'_eq : ((1 : ℝ) : ℂ) • (1 : CMatrix B B) - U₀₀ * U₀₀ᴴ = U₀₁ * U₀₁ᴴ := by
    simp only [Complex.ofReal_one, one_smul]
    exact (eq_sub_of_add_eq' hRow0).symm
  have hS1 : (((1 : ℝ) : ℂ) • (1 : CMatrix B B) - U₀₀ * U₀₀ᴴ).IsHermitian := hB'_eq.symm ▸ hB'
  have hWidthAB : specMax hB - specMin hB = specMax hA - specMin hA := by
    have h1 := specMax_conjTranspose_mul_eq U₀₀ hA hA'
    have h2 := specMin_conjTranspose_mul_eq U₀₀ hA hA'
    have h3 := specMax_conjTranspose_mul_eq U₀₁ hB hB'
    have h4 := specMin_conjTranspose_mul_eq U₀₁ hB hB'
    have hMaxB' : specMax hB' = 1 - specMin hA' := by
      rw [← specMax_congr hS1 hB' hB'_eq]
      exact specMax_sub_scalar hA' 1 hS1
    have hMinB' : specMin hB' = 1 - specMax hA' := by
      rw [← specMin_congr hS1 hB' hB'_eq]
      exact specMin_sub_scalar hA' 1 hS1
    linarith
  -- Step 2: From Eq. (1), p * width(A) = q * width(B) = q * width(A), so width(A) = 0
  have hpAt_eq : (s : ℂ) • (1 : CMatrix B B) - (q : ℂ) • (V₁ᴴ * (U₀₁ᴴ * U₀₁) * V₁) =
      (p : ℂ) • (V₀ᴴ * (U₀₀ᴴ * U₀₀) * V₀) :=
    (eq_sub_of_add_eq hEq1).symm
  have hS2 : ((s : ℂ) • (1 : CMatrix B B) - (q : ℂ) • (V₁ᴴ * (U₀₁ᴴ * U₀₁) * V₁)).IsHermitian :=
    hpAt_eq.symm ▸ hpAt
  have hMax1 : p * specMax hA = s - q * specMin hB := by
    have h1 := specMax_smul_nonneg hAt p hp hpAt
    have h2 := specMax_conj_unitary hA hV0_1 hV0_2 hAt
    have h3 := specMin_smul_nonneg hBt q hq hqBt
    have h4 := specMin_conj_unitary hB hV1_1 hV1_2 hBt
    have h5 : specMax hpAt = s - specMin hqBt := by
      rw [← specMax_congr hS2 hpAt hpAt_eq]
      exact specMax_sub_scalar hqBt s hS2
    rw [h2] at h1
    rw [h4] at h3
    rw [h1, h3] at h5
    exact h5
  have hMin1 : p * specMin hA = s - q * specMax hB := by
    have h1 := specMin_smul_nonneg hAt p hp hpAt
    have h2 := specMin_conj_unitary hA hV0_1 hV0_2 hAt
    have h3 := specMax_smul_nonneg hBt q hq hqBt
    have h4 := specMax_conj_unitary hB hV1_1 hV1_2 hBt
    have h5 : specMin hpAt = s - specMax hqBt := by
      rw [← specMin_congr hS2 hpAt hpAt_eq]
      exact specMin_sub_scalar hqBt s hS2
    rw [h2] at h1
    rw [h4] at h3
    rw [h1, h3] at h5
    exact h5
  have hWidth0 : specMax hA = specMin hA := by
    set wA : ℝ := specMax hA - specMin hA
    set wB : ℝ := specMax hB - specMin hB
    have hwEq : wB = wA := hWidthAB
    have hpqW : p * wA = q * wB := by
      change p * (specMax hA - specMin hA) = q * (specMax hB - specMin hB)
      calc p * (specMax hA - specMin hA)
          = p * specMax hA - p * specMin hA := by ring
        _ = (s - q * specMin hB) - (s - q * specMax hB) := by rw [hMax1, hMin1]
        _ = q * (specMax hB - specMin hB) := by ring
    rw [hwEq] at hpqW
    have hDiff : (p - q) * wA = 0 := by linarith
    have hZero : wA = 0 := (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hpq)
    linarith
  have hWidthB0 : specMax hB = specMin hB := by linarith
  -- Step 3: U₀₀ᴴ U₀₀ = α • 1 and U₀₁ᴴ U₀₁ = (1 - α) • 1
  set α : ℝ := specMin hA
  have hA_sc : U₀₀ᴴ * U₀₀ = (α : ℂ) • (1 : CMatrix B B) :=
    eq_smul_one_of_specMax_eq_specMin hA hWidth0
  have hMinB_eq : specMin hB = 1 - α := by
    have h1 := specMax_conjTranspose_mul_eq U₀₀ hA hA'
    have h2 := specMin_conjTranspose_mul_eq U₀₁ hB hB'
    have hMinB' : specMin hB' = 1 - specMax hA' := by
      rw [← specMin_congr hS1 hB' hB'_eq]
      exact specMin_sub_scalar hA' 1 hS1
    linarith
  have hB_sc : U₀₁ᴴ * U₀₁ = ((1 - α : ℝ) : ℂ) • (1 : CMatrix B B) := by
    rw [← hMinB_eq]
    exact eq_smul_one_of_specMax_eq_specMin hB hWidthB0
  have hU10_sc : U₁₀ᴴ * U₁₀ = ((1 - α : ℝ) : ℂ) • (1 : CMatrix B B) := by
    have h := eq_sub_of_add_eq' hCol0
    rw [h, hA_sc, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hU11_sc : U₁₁ᴴ * U₁₁ = (α : ℂ) • (1 : CMatrix B B) := by
    have h := eq_sub_of_add_eq' hCol1
    rw [h, hB_sc, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
  have hZeroOf : ∀ (M : CMatrix B B), Mᴴ * M = 0 → M = 0 := by
    intro M hM
    ext i j
    have hdiag := congrFun (congrFun hM j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.zero_re] at hre
    simp_rw [star_mul_self_re] at hre
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hre i
        (Finset.mem_univ i))
  have hSqComm : ∀ (M : CMatrix B B) (c : ℝ), Mᴴ * M = (c : ℂ) • (1 : CMatrix B B) →
      M * Mᴴ = (c : ℂ) • (1 : CMatrix B B) := by
    intro M c hM
    by_cases hc : c = 0
    · subst hc
      simp only [Complex.ofReal_zero, zero_smul] at hM ⊢
      rw [hZeroOf M hM, Matrix.zero_mul]
    · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have hInv : ((c : ℂ)⁻¹ • Mᴴ) * M = 1 := by
        rw [Matrix.smul_mul, hM, smul_smul, inv_mul_cancel₀ hcC, one_smul]
      have hComm := mul_eq_one_comm.mp hInv
      calc M * Mᴴ = (c : ℂ) • (M * ((c : ℂ)⁻¹ • Mᴴ)) := by
            rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcC, one_smul]
        _ = (c : ℂ) • (1 : CMatrix B B) := by rw [hComm]
  have hU10_r : U₁₀ * U₁₀ᴴ = ((1 - α : ℝ) : ℂ) • (1 : CMatrix B B) := hSqComm U₁₀ (1 - α) hU10_sc
  have hU11_r : U₁₁ * U₁₁ᴴ = (α : ℂ) • (1 : CMatrix B B) := hSqComm U₁₁ α hU11_sc
  -- Step 4: Use Eq. (2) to force α * (1 - α) = 0
  have hM0_sq : (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀)ᴴ * (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀) =
      ((α * (1 - α) : ℝ) : ℂ) • (1 : CMatrix B B) := by
    calc (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀)ᴴ * (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀)
        = (V₀ᴴ * (U₀₀ᴴ * U₁₀) * V₀) * (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V₀ᴴ * U₀₀ᴴ * U₁₀ * (V₀ * V₀ᴴ) * U₁₀ᴴ * U₀₀ * V₀ := by simp only [Matrix.mul_assoc]
      _ = V₀ᴴ * U₀₀ᴴ * (U₁₀ * U₁₀ᴴ) * U₀₀ * V₀ := by
          rw [hV0_1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((1 - α : ℝ) : ℂ) • (V₀ᴴ * (U₀₀ᴴ * U₀₀) * V₀) := by
          rw [hU10_r]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((α * (1 - α) : ℝ) : ℂ) • (1 : CMatrix B B) := by
          rw [hA_sc]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV0_2, smul_smul,
            Complex.ofReal_mul]
          congr 1; ring
  have hM1_sq : (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁)ᴴ * (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁) =
      ((α * (1 - α) : ℝ) : ℂ) • (1 : CMatrix B B) := by
    calc (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁)ᴴ * (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁)
        = (V₁ᴴ * (U₀₁ᴴ * U₁₁) * V₁) * (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V₁ᴴ * U₀₁ᴴ * U₁₁ * (V₁ * V₁ᴴ) * U₁₁ᴴ * U₀₁ * V₁ := by simp only [Matrix.mul_assoc]
      _ = V₁ᴴ * U₀₁ᴴ * (U₁₁ * U₁₁ᴴ) * U₀₁ * V₁ := by
          rw [hV1_1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (α : ℂ) • (V₁ᴴ * (U₀₁ᴴ * U₀₁) * V₁) := by
          rw [hU11_r]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((α * (1 - α) : ℝ) : ℂ) • (1 : CMatrix B B) := by
          rw [hB_sc]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV1_2, smul_smul,
            Complex.ofReal_mul]
  have hEq2' : (p : ℂ) • (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀) =
      -((q : ℂ) • (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁)) := eq_neg_of_add_eq_zero_left hEq2
  have hGram : ((p : ℂ) • (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀))ᴴ * ((p : ℂ) • (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀)) =
      (-((q : ℂ) • (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁)))ᴴ * (-((q : ℂ) • (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁))) := by
    rw [hEq2']
  have hLHS : ((p : ℂ) • (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀))ᴴ * ((p : ℂ) • (V₀ᴴ * (U₁₀ᴴ * U₀₀) * V₀)) =
      ((p * p * (α * (1 - α)) : ℝ) : ℂ) • (1 : CMatrix B B) := by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hM0_sq, Complex.ofReal_mul]
    congr 1; ring
  have hRHS : (-((q : ℂ) • (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁)))ᴴ *
      (-((q : ℂ) • (V₁ᴴ * (U₁₁ᴴ * U₀₁) * V₁))) =
      ((q * q * (α * (1 - α)) : ℝ) : ℂ) • (1 : CMatrix B B) := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hM1_sq, Complex.ofReal_mul]
    congr 1; ring
  rw [hLHS, hRHS] at hGram
  have hb : B := Classical.arbitrary B
  have hEntry := congrArg Complex.re (congrFun (congrFun hGram hb) hb)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.ofReal_re] at hEntry
  have hpq2 : p * p ≠ q * q := by
    intro h
    apply hpq
    nlinarith
  have hα01 : α * (1 - α) = 0 := by
    have hDiff : (p * p - q * q) * (α * (1 - α)) = 0 := by linarith
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hpq2)
  rcases mul_eq_zero.mp hα01 with hα0 | hα1
  · left
    rw [hα0] at hA_sc hB_sc hU10_sc hU11_sc
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, Complex.ofReal_one, one_smul] at hA_sc hB_sc hU10_sc hU11_sc
    exact ⟨hZeroOf U₀₀ hA_sc, hZeroOf U₁₁ hU11_sc, hB_sc, hU10_sc⟩
  · right
    have hα_eq1 : α = 1 := by linarith
    rw [hα_eq1] at hA_sc hB_sc hU10_sc hU11_sc
    simp only [Complex.ofReal_one, one_smul, sub_self, Complex.ofReal_zero, zero_smul] at hA_sc hB_sc hU10_sc hU11_sc
    exact ⟨hZeroOf U₀₁ hB_sc, hZeroOf U₁₀ hU10_sc, hA_sc, hU11_sc⟩

end P7002SpectralWidth

end SixBirdsQGGR.Verdict.HeadlineShadowGDecision
