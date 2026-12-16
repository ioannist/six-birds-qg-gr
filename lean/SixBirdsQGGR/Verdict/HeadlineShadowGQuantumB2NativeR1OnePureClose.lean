import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! # Prepared eigenspaces and order separation for one-pure product sources -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR1CloseAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchFinish

open private factored_population_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

/-- The two prepared weights in the product eigenbasis, with Alice in state zero. -/
def preparationWeights (p : ℝ) (v : Path) : ℂ :=
  if v.1 = 0 then (if v.2 = 0 then (p : ℂ) else (1 - p : ℂ)) else 0

private abbrev orderSign (c : Qubit) : ℂ := if c = 0 then 1 else -1

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A maximally mixed Bob factor violates the temporal same-ray guard. -/
theorem onePure_half_excluded (ctx : QuantumContext B)
    (hω : ctx.ω.matrix = Matrix.diagonal (preparationWeights (1 / 2))) : False := by
  let A : QMat := Matrix.diagonal (fun i => if i = 0 then 1 / 2 else 0)
  have hA : A.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  apply ctx_typeI_scalar_siteB_excluded ctx A hA
  rw [hω]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [A, preparationWeights, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]

private theorem simple_diagonal_sign {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : CMatrix ι ι) (d : ι → ℂ) (hComm : Commute K (Matrix.diagonal d))
    (hSq : K * K * Matrix.diagonal d = Matrix.diagonal d)
    (i : ι) (hi : d i ≠ 0) (hsep : ∀ j, j ≠ i → d j ≠ d i) :
    (K i i = 1 ∨ K i i = -1) ∧ ∀ j, j ≠ i → K j i = 0 := by
  have hz (j : ι) (hj : j ≠ i) : K j i = 0 := by
    have h := congrArg (fun M : CMatrix ι ι => M j i) hComm.eq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact (mul_eq_zero.mp (show (d j - d i) * K j i = 0 by linear_combination -h)).resolve_left
      (sub_ne_zero.mpr (hsep j hj))
  have h := congrArg (fun M : CMatrix ι ι => M i i) hSq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at h
  have h1 : (K * K) i i = 1 := mul_right_cancel₀ hi (by rwa [one_mul])
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · exact ⟨mul_self_eq_one_iff.mp h1, hz⟩
  · intro j _ hj
    rw [hz j hj, mul_zero]
  · simp

private theorem preparation_weight_nonzero (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (b : Qubit) : preparationWeights p (0,b) ≠ 0 := by
  fin_cases b
  · simpa [preparationWeights] using hp.ne'
  · simp only [preparationWeights, if_true, Fin.isValue]
    exact sub_ne_zero.mpr (by exact_mod_cast hp'.ne.symm)

private theorem preparation_weight_simple (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hne : p ≠ 1 / 2) (b : Qubit) (q : Path) (hq : q ≠ (0,b)) :
    preparationWeights p q ≠ preparationWeights p (0,b) := by
  rcases q with ⟨a,c⟩
  by_cases ha : a = 0
  · subst a
    have hc : c ≠ b := fun he => hq (by rw [he])
    have hdiff : (p : ℂ) ≠ 1 - (p : ℂ) := by
      intro he
      apply hne
      have hh := congrArg Complex.re he
      simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at hh
      linarith
    fin_cases c <;> fin_cases b <;>
      simp_all [preparationWeights, Ne.symm hdiff]
  · simp only [preparationWeights, if_neg ha, if_true]
    exact Ne.symm (preparation_weight_nonzero p hp hp' b)

/-- The reached matter sign is diagonal on the two supported product eigenrays.
The result specifies its weighted action, which is insensitive to the nullspace. -/
theorem onePure_weighted_sign (ctx : QuantumContext B) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hω : ctx.ω.matrix = Matrix.diagonal (preparationWeights p))
    (K : Matter) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix) :
    ∃ ε : Qubit → ℂ, (∀ b, ε b = 1 ∨ ε b = -1) ∧
      K * ctx.ω.matrix = Matrix.diagonal (fun q => ε q.2 * preparationWeights p q) := by
  have hne : p ≠ 1 / 2 := by
    rintro rfl
    exact onePure_half_excluded ctx hω
  let ε (b : Qubit) := K (0,b) (0,b)
  rw [hω] at hComm hSq ⊢
  have hCol (b : Qubit) := simple_diagonal_sign K _ hComm hSq (0,b)
    (preparation_weight_nonzero p hp hp' b) (fun q => preparation_weight_simple p hp hp' hne b q)
  refine ⟨ε, fun b => (hCol b).1, ?_⟩
  ext q r
  rw [Matrix.mul_diagonal]
  by_cases hr : r.1 = 0
  · obtain ⟨a,b⟩ := r
    change a = 0 at hr
    subst a
    by_cases hqr : q = (0,b)
    · subst q
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hqr, (hCol b).2 q hqr, zero_mul]
  · have hz : preparationWeights p r = 0 := if_neg hr
    by_cases hqr : q = r
    · subst q
      rw [Matrix.diagonal_apply_eq, hz, mul_zero, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hqr, hz, mul_zero]

/-- Every prepared terminal column belongs to the physical output order
picked by its matter sign and its reached input sign. -/
theorem onePure_terminal_column_sectors (ctx : QuantumContext B)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hω : ctx.ω.matrix = Matrix.diagonal (preparationWeights p))
    (K : Matter) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∃ ε : Qubit → ℂ, (∀ b, ε b = 1 ∨ ε b = -1) ∧
      K * ctx.ω.matrix = Matrix.diagonal (fun q => ε q.2 * preparationWeights p q) ∧
      ∀ (b : Qubit) (i : Label B) (q : Path) (k : Label B),
        orderSign k.1 ≠ ε b * f i → ctx.T (q,k) ((0,b),i) = 0 := by
  obtain ⟨ε, hε, hK⟩ := onePure_weighted_sign ctx p hp hp' hω K hComm hSq
  refine ⟨ε, hε, hK, ?_⟩
  let Z : CMatrix (Whole (Label B)) (Whole (Label B)) := outputOrderSign Prod.fst
  have hT : Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    rw [← hCompare, reachedOrderReflection]
    simp only [Z, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  rw [hK,hω, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal] at hT
  intro b i q k hne
  have h := congrArg (fun W : CMatrix (Whole (Label B)) (Whole (Label B)) =>
    W (q,k) ((0,b),i)) hT
  simp only [Z, outputOrderSign, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_one] at h
  change orderSign k.1 * ctx.T (q,k) ((0,b),i) * preparationWeights p (0,b) =
    ctx.T (q,k) ((0,b),i) * (ε b * preparationWeights p (0,b) * f i) at h
  have h0 : (orderSign k.1 - ε b * f i) * ctx.T (q,k) ((0,b),i) *
      preparationWeights p (0,b) = 0 := by linear_combination h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
    (preparation_weight_nonzero p hp hp' b))).resolve_left (sub_ne_zero.mpr hne)

/-- At arbitrary finite bus size a scalar comparison cannot support strict
edges in both reached signs. The surviving possibility has opposite signs on
Bob's two occupied eigenrays in the product eigenbasis. -/
theorem onePure_two_phase_signs_require_split (ctx : QuantumContext B)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hω : ctx.ω.matrix = Matrix.diagonal (preparationWeights p))
    (K : Matter) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hPlus : ∃ i j, H i j ≠ 0 ∧ f i = 1 ∧ f j = 1)
    (hMinus : ∃ i j, H i j ≠ 0 ∧ f i = -1 ∧ f j = -1) :
    ∃ ε : Qubit → ℂ, (∀ b, ε b = 1 ∨ ε b = -1) ∧ ε 0 = -ε 1 ∧
      K * ctx.ω.matrix = Matrix.diagonal (fun q => ε q.2 * preparationWeights p q) := by
  obtain ⟨ε,hε,hK⟩ := onePure_weighted_sign ctx p hp hp' hω K hComm hSq
  refine ⟨ε,hε,?_,hK⟩
  have hm : ε 0 ≠ ε 1 := by
    intro he
    apply strict_phase_not_single_matter_sign ctx H hH hd hne hk K f hCompare hPlus hMinus _
      (hε 0)
    have hconst (b : Qubit) : ε b = ε 0 := by
      fin_cases b
      · rfl
      · exact he.symm
    rw [hK, hω, ← Matrix.diagonal_smul]
    congr 1
    funext q
    exact congrArg (fun z : ℂ => z * preparationWeights p q) (hconst q.2)
  rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> simp_all

/-- For a pure Site-A factor, its rows on one output order are vectors in
the physical bus coordinate space. -/
def pureOrderRows (g : Gate B) (u : Qubit → ℂ) (i : Label B) (c : Qubit) :
    CMatrix Qubit B :=
  fun a b => (localLetterBlock g (c,b) i *ᵥ u) a

omit [DecidableEq B] [Nonempty B] in
private theorem pureOrderRows_gram (g : Gate B) (u : Qubit → ℂ)
    (i j : Label B) (c : Qubit) :
    pureOrderRows g u i c * (pureOrderRows g u j c)ᴴ =
      orderUnitReadout g (Matrix.vecMulVec u (star u)) i j c := by
  ext a d
  simp only [pureOrderRows, Matrix.mul_apply, Matrix.conjTranspose_apply,
    orderUnitReadout, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  have h :
      localLetterBlock g (c,b) i * Matrix.vecMulVec u (star u) *
          (localLetterBlock g (c,b) j)ᴴ =
        Matrix.vecMulVec (localLetterBlock g (c,b) i *ᵥ u)
          (star (localLetterBlock g (c,b) j *ᵥ u)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  exact congrArg (fun Q : QMat => Q a d) h.symm

/-- Both local order readouts vanish on every pair of different reached signs.
For Alice this is an unweighted Gram orthogonality on her prepared vector. -/
theorem onePure_cross_sign_order_readouts (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (i j : Label B) (hij : f i ≠ f j) (c : Qubit) :
    (∀ g : Gate B, localLiftA g ∈ ctx.G →
      pureOrderRows g u i c * (pureOrderRows g u j c)ᴴ = 0) ∧
    (∀ g : Gate B, localLiftB g ∈ ctx.G → orderUnitReadout g τ i j c = 0) := by
  have hzero : H j i = 0 := by
    by_contra he
    exact hij (hEdge j i he).symm
  have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j 1) :=
    offdiag_unit_kernel ctx H hk i j (fun he => hij (congrArg f he)) hzero
  have hu := Matrix.posSemidef_vecMulVec_self_star u
  constructor
  · intro g hg
    rw [pureOrderRows_gram]
    have hr := r1_siteA_order_separation ctx _ τ hu hτ hω g hg _ hx c
    simpa only [orderReadout, Matrix.single_apply, ite_and, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      using hr
  · intro g hg
    have hr := r1_siteB_order_separation ctx _ τ hu hτ hω g hg _ hx c
    simpa only [orderReadout, Matrix.single_apply, ite_and, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      using hr

/-- On a two-dimensional bus, two independent rows of one comparison sign
exclude every row of the opposite sign in that same physical output order.
The two rows may come from different input labels. -/
theorem onePure_two_bus_independent_rows_exclude_opposite_sign
    (ctx : QuantumContext Qubit) (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat Qubit) (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label Qubit → ℂ) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (g : Gate Qubit) (hg : localLiftA g ∈ ctx.G) (c : Qubit)
    (i : Qubit → Label Qubit) (a : Qubit → Qubit) (j : Label Qubit)
    (hij : ∀ r, f (i r) ≠ f j)
    (hIndependent : IsUnit (Matrix.of fun r b => pureOrderRows g u (i r) c (a r) b : QMat)) :
    pureOrderRows g u j c = 0 := by
  let M : QMat := fun r b => pureOrderRows g u (i r) c (a r) b
  let V : QMat := pureOrderRows g u j c
  have h : M * Vᴴ = 0 := by
    ext r d
    have hr := (onePure_cross_sign_order_readouts ctx u τ hτ hω H hk f hEdge
      (i r) j (hij r) c).1 g hg
    exact congrArg (fun N : QMat => N (a r) d) hr
  have hUnit : IsUnit M := hIndependent
  have h0 : Vᴴ = 0 := hUnit.mul_left_cancel (h.trans (Matrix.mul_zero M).symm)
  have := congrArg Matrix.conjTranspose h0
  simpa only [V, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using this

/-- An occupied opposite sign supplies a common line for all pure-site
rows of the other sign in that output order. -/
theorem onePure_two_bus_rows_in_line_of_opposite_nonzero
    (ctx : QuantumContext Qubit) (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat Qubit) (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label Qubit → ℂ) (hEdge : ∀ i j, H i j ≠ 0 → f i = f j)
    (g : Gate Qubit) (hg : localLiftA g ∈ ctx.G) (c : Qubit)
    (j : Label Qubit) (d : Qubit) (hv : pureOrderRows g u j c d ≠ 0) :
    ∃ v : Qubit → ℂ, v ≠ 0 ∧ ∀ i, f i ≠ f j → ∀ a,
      ∃ z : ℂ, pureOrderRows g u i c a = z • v := by
  let w : Qubit → ℂ := pureOrderRows g u j c d
  have hDot (i : Label Qubit) (hi : f i ≠ f j) (a : Qubit) :
      pureOrderRows g u i c a 0 * star (w 0) +
        pureOrderRows g u i c a 1 * star (w 1) = 0 := by
    have h := (onePure_cross_sign_order_readouts ctx u τ hτ hω H hk f hEdge i j hi c).1 g hg
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Fin.sum_univ_two, w] using congrArg (fun N : QMat => N a d) h
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro hz
      apply hv
      change w = 0
      funext b
      fin_cases b
      · exact h0
      · exact hz
    refine ⟨![1,0], by
      intro he
      exact one_ne_zero (congrFun he 0), ?_⟩
    intro i hi a
    refine ⟨pureOrderRows g u i c a 0, ?_⟩
    funext b
    fin_cases b
    · simp [Pi.smul_apply, smul_eq_mul]
    · have hz := hDot i hi a
      rw [h0, star_zero, mul_zero, zero_add] at hz
      simpa [Pi.smul_apply, smul_eq_mul] using
        (mul_eq_zero.mp hz).resolve_right (star_ne_zero.mpr h1)
  · refine ⟨![-(star (w 1) / star (w 0)),1], by
      intro he
      exact one_ne_zero (congrFun he 1), ?_⟩
    intro i hi a
    refine ⟨pureOrderRows g u i c a 1, ?_⟩
    funext b
    fin_cases b
    · change pureOrderRows g u i c a 0 =
        pureOrderRows g u i c a 1 * -(star (w 1) / star (w 0))
      rw [mul_neg, ← mul_div_assoc, ← neg_div]
      apply (eq_div_iff (star_ne_zero.mpr h0)).2
      linear_combination hDot i hi a
    · simp [Pi.smul_apply, smul_eq_mul]

/-- Any admitted matter-independent mediator matrix transports the actual
terminal kernel to itself. The population tests on this word and on its
composition with the terminal supply the two defining geometry readouts. -/
theorem admitted_mediator_conjugation_preserves_kernel (ctx : QuantumContext B)
    (R : BusMat B) (hR : (1 : Matter) ⊗ₖ R ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (R * X * Rᴴ) := by
  let W := (1 : Matter) ⊗ₖ R
  let Y := R * X * Rᴴ
  have hTransport : W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ = ctx.ω.matrix ⊗ₖ Y := by
    simp only [W, Y, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro k
    have hz := (ctx.hAnn _ (ctx.hG_mul _ ctx.hT_mem W hR) X hX).2 k
    rw [compressedEffect_trace_eq_diag_sum] at hz ⊢
    have he : (ctx.T * W) * (ctx.ω.matrix ⊗ₖ X) * (ctx.T * W)ᴴ =
        ctx.T * (ctx.ω.matrix ⊗ₖ Y) * ctx.Tᴴ := by
      rw [← hTransport, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simpa only [he] using hz
  · intro c
    rw [trace_orderProj_mul]
    apply Finset.sum_eq_zero
    intro b _
    have he := (ctx.hAnn W hR X hX).2 (c,b)
    rw [compressedEffect_trace_eq_diag_sum, hTransport] at he
    simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at he
    change ctx.ω.matrix.trace * Y (c,b) (c,b) = 0 at he
    rwa [ctx.ω.trace_one, one_mul] at he

/-- Forward and inverse mediator-only population tests disallow a common
destination for a nonedge. This applies to a factor of the literal word
whether or not the terminal itself has the same zero pattern. -/
theorem admitted_mediator_nonedge_support (ctx : QuantumContext B)
    (H : BusMat B) (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (R : BusMat B) (hR : (1 : Matter) ⊗ₖ R ∈ ctx.G)
    (i j k : Label B) (hij : i ≠ j) (hzero : H i j = 0) :
    R k j * star (R k i) = 0 ∧ star (R j k) * R i k = 0 := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i 1) :=
    offdiag_unit_kernel ctx H hk j i hij.symm hzero
  have hTest (V : BusMat B) (hV : (1 : Matter) ⊗ₖ V ∈ ctx.G) :
      V k j * star (V k i) = 0 := by
    have h := (ctx.hAnn _ hV _ hX).2 k
    have hE : compressedEffect ctx.ω.matrix ((1 : Matter) ⊗ₖ V) k i j = 0 := by
      simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using h
    rwa [factored_population_entry ctx.ω 1 (by simp)] at hE
  refine ⟨hTest R hR, ?_⟩
  have hAdj : (1 : Matter) ⊗ₖ Rᴴ ∈ ctx.G := by
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      using ctx.hG_adj _ hR
  simpa only [Matrix.conjTranspose_apply, star_star] using hTest Rᴴ hAdj

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureClose
