import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

/-! Literal terminal exclusions for equatorial rank-three strict matchings. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private liftA_mem_swap_iff monomial_columns_of_empty_split swap_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private three_edges_have_two from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private compressedEffect_zero_of_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private terminal_population_contrast from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B

/-- The equatorial–equatorial slice of the exact rank-three matching branch. -/
structure EquatorialMatchingContext (ctx : QuantumContext B) where
  H : CMatrix (Bus B) (Bus B)
  hermitian : H.IsHermitian
  diagonal_zero : ∀ i, H i i = 0
  nonzero : H ≠ 0
  kernel : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0
  small : ∀ c : GraphComp H hermitian, (compSet H hermitian c).card ≤ 2
  sliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ Y 0 0 = Y 1 1
  sliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 = Y 1 1

private theorem strict_not_diagonal (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    ¬ IsDiagonalB1 ctx := by
  intro hd
  apply h.nonzero
  ext i j
  by_cases hij : i = j
  · subst j
    exact h.diagonal_zero i
  · have he := ((h.kernel _).mp (hd j i (Ne.symm hij))).2
    rwa [trace_mul_matUnit] at he

private theorem phase_mem_shadow (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    h.H ∈ actualShadowSubspace ctx := by
  obtain ⟨k,i,j,hij,hk⟩ := r3_terminal_has_nondiagonal_population ctx h.H
    h.diagonal_zero h.nonzero h.kernel
  obtain ⟨d,t,ht⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel ctx.T ctx.hT_mem k
  have ht0 : t ≠ 0 := by
    intro hz
    apply hk
    rw [ht, hz]
    simp [Matrix.diagonal_apply_ne _ hij]
  have hd : Matrix.diagonal (fun r => (d r : ℂ)) ∈ actualShadowSubspace ctx := by
    apply diagRealSubspace_le_actualShadow ctx
    let D := diagRealSubspace (Bus B)
    have hsum : (∑ r : Bus B, d r • Matrix.single r r (1 : ℂ)) ∈ D :=
      D.sum_mem fun r _ => D.smul_mem _ (Submodule.subset_span ⟨r,rfl⟩)
    convert hsum using 1
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
    by_cases he : r = s
    · subst s
      rw [Finset.sum_eq_single r]
      · simp [Complex.real_smul]
      · intro x _ hx; simp [hx]
      · simp
    · rw [Matrix.diagonal_apply_ne _ he]
      symm
      exact Finset.sum_eq_zero fun x _ => by
        rw [if_neg (fun hx => he (hx.1.symm.trans hx.2)), smul_zero]
  have he : compressedEffect ctx.ω.matrix ctx.T k ∈ actualShadowSubspace ctx :=
    Submodule.subset_span (Or.inl ⟨k,rfl⟩)
  rw [ht] at he
  have hs := (actualShadowSubspace ctx).sub_mem he hd
  rw [add_sub_cancel_left] at hs
  have hReal : t • h.H = (t : ℂ) • h.H := by
    ext i j
    simp [Complex.real_smul]
  rw [← hReal] at hs
  simpa only [smul_smul, inv_mul_cancel₀ ht0, one_smul] using
    (actualShadowSubspace ctx).smul_mem t⁻¹ hs

/-- The shared phase coefficient forces every edge to have a common
destination at the same output label as every other edge. -/
theorem terminal_matching_common_arrival (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) :
    ∃ k : Bus B, ∀ i j : Bus B, h.H i j ≠ 0 →
      (∃ p q : Path, ctx.T (p,k) (q,i) ≠ 0) ∧ (∃ p q : Path, ctx.T (p,k) (q,j) ≠ 0) := by
  obtain ⟨k,a,b,hab,hk⟩ := r3_terminal_has_nondiagonal_population ctx h.H
    h.diagonal_zero h.nonzero h.kernel
  obtain ⟨d,t,ht⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel ctx.T ctx.hT_mem k
  have hEntry (i j : Bus B) (hij : i ≠ j) :
      compressedEffect ctx.ω.matrix ctx.T k i j = (t : ℂ) * h.H i j := by
    rw [ht]
    simp [Matrix.diagonal_apply_ne _ hij]
  have ht0 : (t : ℂ) ≠ 0 := fun hz => hk (by rw [hEntry _ _ hab, hz, zero_mul])
  have arrival (i j : Bus B) (he : h.H i j ≠ 0) : ∃ p q : Path, ctx.T (p,k) (q,i) ≠ 0 := by
    by_contra! hz
    have hOff : i ≠ j := fun e => he (e ▸ h.diagonal_zero j)
    exact mul_ne_zero ht0 he ((hEntry _ _ hOff).symm.trans
      (compressedEffect_zero_of_column ctx.ω.matrix ctx.T k i j hz))
  refine ⟨k,fun i j he => ⟨arrival i j he, arrival j i ?_⟩⟩
  intro hz
  have hsym := congrFun (congrFun h.hermitian.eq i) j
  exact he (by simpa [Matrix.conjTranspose_apply, hz] using hsym.symm)

/-- With at least two edges, a terminal made of inactive letters is
impossible even when active letters are admitted elsewhere in the group. -/
theorem inactive_letters_matching_no_terminal (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx)
    (hCount : 2 ≤ ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hInactive : ∀ l ∈ word, match l with
      | .siteA g => HasDiagonalMediatorOrbit g
      | .siteB g => HasDiagonalMediatorOrbit g)
    (hT : localCircuit word = ctx.T) : False := by
  obtain ⟨a,b,i,j,hab,hij,hDist⟩ := three_edges_have_two h.H h.hermitian hCount
  have hColumns := fun (q : QuantumContext B)
      (hKernel : ∀ X, InQuantumShadowKernel q.ω.matrix q.T X ↔
        (∀ k, X k k = 0) ∧ Matrix.trace (h.H * X) = 0)
      (g : CMatrix (Qubit × Bus B) (Qubit × Bus B))
      (hg : localLiftA g ∈ q.G) (hOff : HasDiagonalMediatorOrbit g) => by
    have hu := localLiftA_unitary_left g (q.hG_unit _ hg).1
    have hm := siteA_monomial_of_two_edges q h.H h.hermitian h.diagonal_zero h.nonzero
      hKernel a b i j hab hij hDist g hg hOff
    exact monomial_columns_of_empty_split g hu hm
  have hForm : ∀ l ∈ word, match l with
      | .siteA g => ∃ (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit),
          (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
          ∀ x m y k, g (x,m) (y,k) = if m = π k then U k x y else 0
      | .siteB g => ∃ (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit),
          (∀ k, (U k)ᴴ * U k = 1 ∧ U k * (U k)ᴴ = 1) ∧
          ∀ x m y k, g (x,m) (y,k) = if m = π k then U k x y else 0 := by
    intro l hl
    have hg := hWord l hl
    have ho := hInactive l hl
    cases l with
    | siteA g =>
        obtain ⟨π,U,hU,hg⟩ := hColumns ctx h.kernel g hg ho
        exact ⟨π,U,fun k => ⟨hU k,mul_eq_one_comm.mp (hU k)⟩,hg⟩
    | siteB g =>
        obtain ⟨π,U,hU,hg⟩ := hColumns ctx.swap (fun X => (swap_kernel ctx X).trans (h.kernel X))
          g ((liftA_mem_swap_iff ctx g).mpr hg) ho
        exact ⟨π,U,fun k => ⟨hU k,mul_eq_one_comm.mp (hU k)⟩,hg⟩
  obtain ⟨π,_,_,_,_,hCircuit⟩ := localCircuit_monomial_local_controlled word hForm
  obtain ⟨k,hk⟩ := terminal_matching_common_arrival ctx h
  have hAt (u : Bus B) (hu : ∃ p q : Path, ctx.T (p,k) (q,u) ≠ 0) : k = π u := by
    obtain ⟨p,q,hpq⟩ := hu
    by_contra hn
    exact hpq (by rw [← hT, hCircuit, if_neg hn])
  have he := π.injective ((hAt a (hk a b hab).1).symm.trans (hAt b (hk a b hab).2))
  exact hab (he ▸ h.diagonal_zero b)

private theorem offdiag_contrast (ctx : QuantumContext B) (K : CMatrix Path Path)
    (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      K ⊗ₖ Matrix.diagonal f)
    {i j : Bus B} (hij : i ≠ j) :
    ∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) *
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  simpa only [trace_mul_matUnit, Matrix.diagonal_apply_ne _ hij, mul_zero] using
    terminal_population_contrast ctx K f hCompare (matUnit j i)

/-- A same-order edge needs three output labels, and a cross-order edge
with only two output labels must send both to the same output order. -/
theorem terminal_matching_two_label_exclusion (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      K ⊗ₖ Matrix.diagonal f)
    (i j u v : Bus B) (hEdge : h.H j i ≠ 0) (huv : u ≠ v)
    (hOrder : i.1 = j.1 ∨ u.1 ≠ v.1)
    (hArrival : ∀ k, k ≠ u → k ≠ v → ∀ p q : Path,
      ctx.T (p,k) (q,i) = 0 ∧ ctx.T (p,k) (q,j) = 0) : False := by
  rcases hOrder with hs | ho
  · obtain ⟨k,hku,hkv,p,q,hc⟩ := r3_terminal_same_order_edge_requires_third_arrival_label
      ctx h.H h.diagonal_zero h.kernel i j u v hEdge hs huv
    exact hc.elim (fun he => he (hArrival k hku hkv p q).1)
      (fun he => he (hArrival k hku hkv p q).2)
  have hij : j ≠ i := fun e => hEdge (e ▸ h.diagonal_zero i)
  let E (k : Bus B) := compressedEffect ctx.ω.matrix ctx.T k j i
  have hOut (k : Bus B) (hku : k ≠ u) (hkv : k ≠ v) : E k = 0 :=
    compressedEffect_zero_of_column ctx.ω.matrix ctx.T k j i
      (fun p q => (hArrival k hku hkv p q).2)
  have hPair (w : Bus B → ℂ) : ∑ k, w k * E k = w u * E u + w v * E v := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Bus B))) (fun k _ hk => by
      have he : k ≠ u ∧ k ≠ v := by simpa using hk
      rw [hOut k he.1 he.2, mul_zero]), Finset.sum_pair huv]
  have hTotal := congrFun (congrFun (sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one
    ctx.T (ctx.hG_unit _ ctx.hT_mem).1) j) i
  simp only [Matrix.sum_apply, Matrix.one_apply_ne hij] at hTotal
  have hSum : E u + E v = 0 := by
    have hp : (∑ k, E k) = E u + E v := by simpa only [one_mul] using hPair (fun _ => 1)
    exact hp.symm.trans hTotal
  have hSign := offdiag_contrast ctx K f hCompare hij
  change (∑ k, (if k.1 = 0 then (1 : ℂ) else -1) * E k) = 0 at hSign
  rw [hPair] at hSign
  have hFirst : E u = 0 := by
    by_cases hu : u.1 = 0
    · have hv : v.1 ≠ 0 := fun he => ho (hu.trans he.symm)
      simp only [hu, hv, if_true, if_false, one_mul, neg_mul] at hSign
      linear_combination (hSum + hSign) / 2
    · have hv : v.1 = 0 := by
        by_contra hn
        exact ho ((Fin.eq_one_of_ne_zero _ hu).trans (Fin.eq_one_of_ne_zero _ hn).symm)
      simp only [hu, hv, if_true, if_false, one_mul, neg_mul] at hSign
      linear_combination (hSum - hSign) / 2
  have hSecond : E v = 0 := by simpa only [hFirst, zero_add] using hSum
  have hz (k : Bus B) : E k = 0 := by
    by_cases hku : k = u
    · simpa [hku] using hFirst
    by_cases hkv : k = v
    · simpa [hkv] using hSecond
    exact hOut k hku hkv
  have hK : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    refine ⟨fun k => ?_, fun c => ?_⟩
    · simpa only [trace_mul_matUnit] using hz k
    · simp [trace_mul_matUnit, orderProj, Matrix.diagonal_apply_ne _ hij]
  exact hEdge (by simpa only [trace_mul_matUnit] using ((h.kernel _).mp hK).2)

/-- The sign of the physical order, independent of the bus label. -/
def physicalSign (i : Bus B) : ℂ := if i.1 = 0 then 1 else -1

private theorem terminal_sign_not_physical (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (K : CMatrix Path Path)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      K ⊗ₖ Matrix.diagonal physicalSign) : False := by
  have hInd := (quantum_shadow_dichotomy ctx).resolve_left (strict_not_diagonal ctx h)
  obtain ⟨_, _, _, _, _, _, hInd⟩ := hInd
  let s (k : Bus B) : ℝ := if k.1 = 0 then 1 else -1
  let E := compressedEffect ctx.ω.matrix ctx.T
  have hSum : ∑ k, s k • E k = K.trace • Matrix.diagonal physicalSign := by
    ext i j
    have he := terminal_population_contrast ctx K physicalSign hCompare (matUnit j i)
    simp only [trace_mul_matUnit] at he
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← he]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 = 0 <;> simp [s, E, hk]
  have hHerm : (∑ k, s k • E k)ᴴ = ∑ k, s k • E k := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul]
    simp only [star_trivial, E, (compressedEffect_isHermitian _ ctx.ω.positive.isHermitian _ _).eq]
  let b : B := Classical.arbitrary B
  rw [hSum] at hHerm
  have ht : ((K.trace.re : ℝ) : ℂ) = K.trace := Complex.conj_eq_iff_re.mp (by
    simpa only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, physicalSign, if_true, mul_one] using
      congrFun (congrFun hHerm (0,b)) (0,b))
  let t := K.trace.re
  have hDiag : Matrix.diagonal (physicalSign (B := B)) = (2 : ℝ) • orderProj 0 - 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i.1 = 0 <;> norm_num [physicalSign, orderProj, hi]
    · simp [orderProj, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hReal : ∑ k, s k • E k = t • ((2 : ℝ) • orderProj 0 - 1) := by
    rw [hSum, hDiag, ← ht]
    rfl
  let c : Option (Bus B) → ℝ := Option.elim' (-2 * t) (fun k => s k + t)
  have hRelation : ∑ k, c k • (Option.elim' (orderProj 0) E) k = 0 := by
    rw [Fintype.sum_option]
    change (-2 * t) • orderProj 0 + ∑ k, (s k + t) • E k = 0
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hReal]
    dsimp only [E]
    rw [sum_compressedEffect_univ _ ctx.ω.trace_one _ (ctx.hG_unit _ ctx.hT_mem).1]
    module
  have hAll := Fintype.linearIndependent_iff.mp hInd c hRelation
  have ht0 : t = 0 := by
    have h0 : -2 * t = 0 := hAll none
    linarith
  have h0 : s (0,b) + t = 0 := hAll (some (0,b))
  norm_num [s, ht0] at h0

/-- A strict terminal must route physical order differently somewhere on the
bus. Both a globally order-preserving terminal and a global order flip are
excluded, independently of the activity of the letters. -/
theorem terminal_matching_global_order_relabeling_excluded (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (sign : ℂ)
    (hRoute : ∀ p q : Path, ∀ i j : Bus B, physicalSign i ≠ sign * physicalSign j →
      ctx.T (p,i) (q,j) = 0) : False := by
  let Z := outputOrderSign (M := Bus B) Prod.fst
  let F : CMatrix (Bus B) (Bus B) := Matrix.diagonal physicalSign
  have hZT : Z * ctx.T = sign • (ctx.T * Z) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul]
    change physicalSign i * ctx.T (p,i) (q,j) = sign * (ctx.T (p,i) (q,j) * physicalSign j)
    by_cases he : physicalSign i = sign * physicalSign j
    · rw [he]
      ring
    · simp [hRoute p q i j he]
  have hZ : Z = (1 : CMatrix Path Path) ⊗ₖ F := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [Z, F, outputOrderSign, physicalSign, hp, hi]
  apply terminal_sign_not_physical ctx h (sign • ctx.ω.matrix)
  calc
    _ = (ctx.Tᴴ * (Z * ctx.T)) * (ctx.ω.matrix ⊗ₖ 1) := by
      simp only [reachedOrderReflection, Z, Matrix.mul_assoc]
    _ = sign • (Z * (ctx.ω.matrix ⊗ₖ 1)) := by
      rw [hZT, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc ctx.Tᴴ ctx.T Z,
        (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
    _ = _ := by
      rw [hZ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_kronecker]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem edge_sign_at_zero (f : Bus B → ℂ) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (i j : Bus B) (hOrder : i.1 = j.1) (hEdge : f i = f j) :
    f (0,i.2) = f (0,j.2) := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change a = c at hOrder
  subst c
  fin_cases a
  · exact hEdge
  · change f (1,b) = f (1,d) at hEdge
    rw [hOpp b, hOpp d, hEdge]

/-- The signs provided by the literal comparison are balanced, agree along
every phase edge, and vary over the bus at a fixed physical order. -/
private theorem literal_matching_sign (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hLayout : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (h : EquatorialMatchingContext ctx) :
    ∃ (K : CMatrix Path Path) (f : Bus (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
      Commute (Matrix.diagonal f) h.H ∧ (∀ i j, h.H i j ≠ 0 → f i = f j) ∧
      (∃ b d, f (0,b) ≠ f (0,d)) ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
        K ⊗ₖ Matrix.diagonal f := by
  obtain ⟨f,F,rfl,hf,hOpp,_,_,_,hComm,hEdges,K,hWeighted,_⟩ :=
    ctx_reached_comparison_sign_commutes_H kappa m hBase hShadow hBg e hLayout ctx hω hT
      h.H (phase_mem_shadow ctx h)
  have hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
        K ⊗ₖ Matrix.diagonal f := by
    calc
      _ = ctx.Tᴴ * ((outputOrderSign Prod.fst * ctx.T) *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))) := by
        simp only [reachedOrderReflection, Matrix.mul_assoc]
      _ = _ := by rw [hWeighted, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  refine ⟨K,f,hf,hOpp,hComm,?_,?_,hCompare⟩
  · intro i j he
    simpa only [Matrix.diagonal_apply_eq] using hEdges i j he
  · by_contra! hUniform
    let b : Fin rest := Classical.arbitrary (Fin rest)
    have hAlign (i : Bus (Fin rest)) : f i = f (0,b) * physicalSign i := by
      rcases i with ⟨a,d⟩
      fin_cases a
      · simpa [physicalSign] using hUniform d b
      · change f (1,d) = f (0,b) * physicalSign (1,d)
        have ha : f (1,d) = -f (0,d) := by rw [hOpp d, neg_neg]
        rw [ha, hUniform d b]
        norm_num [physicalSign]
    have hDiag : Matrix.diagonal f = f (0,b) • Matrix.diagonal physicalSign := by
      ext i j
      by_cases hij : i = j
      · subst j
        simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] using hAlign i
      · simp [Matrix.diagonal_apply_ne _ hij]
    apply terminal_sign_not_physical ctx h (f (0,b) • K)
    rw [hCompare, Matrix.smul_kronecker, hDiag, Matrix.kronecker_smul]

omit [Nonempty B] in
private theorem same_order_edge_excluded_on_two_buses (f : Bus B → ℂ)
    (hOpp : ∀ b, f (0,b) = -f (1,b)) (hVar : ∃ b d, f (0,b) ≠ f (0,d))
    (hCard : Fintype.card B = 2) (i j : Bus B) (hij : i ≠ j)
    (hOrder : i.1 = j.1) (he : f i = f j) : False := by
  have hBus : i.2 ≠ j.2 := fun e => hij (Prod.ext hOrder e)
  have hCover : ({i.2,j.2} : Finset B) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hCard, Finset.card_pair hBus]
  have hEq := edge_sign_at_zero f hOpp i j hOrder he
  obtain ⟨b,d,hd⟩ := hVar
  have hw (k : B) : f (0,k) = f (0,i.2) := by
    have hk : k ∈ ({i.2,j.2} : Finset B) := by rw [hCover]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hk with hk | hk
    · rw [hk]
    · rw [Finset.mem_singleton.mp hk, hEq]
  exact hd ((hw b).trans (hw d).symm)

/-- These branches have unconditional returns within the literal model.
The terminal support cases allow active local letters on either site. -/
inductive MatchingExclusionCase (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) : Prop
  | singletonBus (hCard : Fintype.card B = 1)
  | inactiveSites (hA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
      (hB : ∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g)
  | sameBusEdge (i j : Bus B) (hEdge : h.H i j ≠ 0) (hBus : i.2 = j.2)
  | twoBusSameOrderEdge (hCard : Fintype.card B = 2) (i j : Bus B)
      (hEdge : h.H i j ≠ 0) (hOrder : i.1 = j.1)
  | sameOrderEdgesConnectBus (hReach : ∀ b d : B,
      Relation.ReflTransGen (fun x y : B => ∃ a : Qubit, h.H (a,x) (a,y) ≠ 0) b d)
  | globalOrderRelabeling (sign : ℂ)
      (hRoute : ∀ p q : Path, ∀ i j : Bus B, physicalSign i ≠ sign * physicalSign j →
        ctx.T (p,i) (q,j) = 0)
  | separateEdgeDestinations (a b i j : Bus B) (hEdge : h.H a b ≠ 0) (hOther : h.H i j ≠ 0)
      (hSeparate : ∀ k : Bus B,
        (∀ p q : Path, ctx.T (p,k) (q,a) = 0) ∨ (∀ p q : Path, ctx.T (p,k) (q,i) = 0))
  | twoLabelEdgeDestination (i j u v : Bus B) (hEdge : h.H j i ≠ 0) (huv : u ≠ v)
      (hOrder : i.1 = j.1 ∨ u.1 ≠ v.1)
      (hArrival : ∀ k, k ≠ u → k ≠ v → ∀ p q : Path,
        ctx.T (p,k) (q,i) = 0 ∧ ctx.T (p,k) (q,j) = 0)

/-- Literal GIE exclusion for the checked equatorial matching cases on any
finite nonempty bus. In particular a fixed edge pair is excluded in either
physical order configuration, even if either local alphabet is active. -/
theorem quantum_model_r3_equatorial_equatorial_le2_verified_cases_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialMatchingContext ctx, MatchingExclusionCase ctx h) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hLayout,hω,hWord,hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hCase⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  obtain ⟨K,f,hf,hOpp,hComm,hEdges,hVar,hCompare⟩ :=
    literal_matching_sign kappa m hBase hShadow hBg e hLayout ctx hω hCirc h
  cases hCase with
  | singletonBus hCard =>
      exact (ctx_strictB2_cardB_eq_one_false h.H h.hermitian h.diagonal_zero h.nonzero
        f hf hOpp hComm hCard).elim
  | inactiveSites hA hB =>
      apply not_gie_of_ppt_return m
      rw [← hOut, ← hT]
      exact r3_le2_full_word_ppt_of_inactive_sites ctx h.H h.hermitian h.diagonal_zero h.nonzero
        h.kernel h.small ((h.sliceA _).mpr (by simp)) ((h.sliceA _).mpr (by simp))
        ((h.sliceB _).mpr (by simp)) ((h.sliceB _).mpr (by simp)) hA hB word hWord
        _ (m.point.mediator.reindex e).positive
  | sameBusEdge i j he hb =>
      have hn : i ≠ j := fun e => he (e ▸ h.diagonal_zero j)
      have hne : i.1 ≠ j.1 := fun ho => hn (Prod.ext ho hb)
      rcases i with ⟨a,b⟩
      rcases j with ⟨c,d⟩
      change b = d at hb
      subst d
      have heq := hEdges _ _ he
      have hsign : f (0,b) ≠ f (1,b) := by
        intro hv
        have hContra := hOpp b
        rw [← hv] at hContra
        rcases hf (0,b) with hp | hp <;> rw [hp] at hContra <;> norm_num at hContra
      exfalso
      fin_cases a <;> fin_cases c
      · exact hne rfl
      · exact hsign heq
      · exact hsign heq.symm
      · exact hne rfl
  | twoBusSameOrderEdge hCard i j he ho =>
      have hn : i ≠ j := fun e => he (e ▸ h.diagonal_zero j)
      exact (same_order_edge_excluded_on_two_buses f hOpp hVar hCard i j hn ho
        (hEdges _ _ he)).elim
  | sameOrderEdgesConnectBus hReach =>
      have hConst (b d : Fin rest)
          (hPath : Relation.ReflTransGen
            (fun x y : Fin rest => ∃ a : Qubit, h.H (a,x) (a,y) ≠ 0) b d) :
          f (0,b) = f (0,d) := by
        induction hPath with
        | refl => rfl
        | tail _ he ih =>
            obtain ⟨a,ha⟩ := he
            exact ih.trans (edge_sign_at_zero f hOpp (a,_) (a,_) rfl (hEdges _ _ ha))
      obtain ⟨b,d,hd⟩ := hVar
      exact (hd (hConst b d (hReach b d))).elim
  | globalOrderRelabeling sign hRoute =>
      exact (terminal_matching_global_order_relabeling_excluded ctx h sign hRoute).elim
  | separateEdgeDestinations a b i j he he' hDisjoint =>
      obtain ⟨k,hk⟩ := terminal_matching_common_arrival ctx h
      obtain ⟨p,q,hpq⟩ := (hk a b he).1
      obtain ⟨r,s,hrs⟩ := (hk i j he').1
      exact ((hDisjoint k).elim (fun hz => hpq (hz p q)) (fun hz => hrs (hz r s))).elim
  | twoLabelEdgeDestination i j u v he huv ho hs =>
      exact (terminal_matching_two_label_exclusion ctx h K f hCompare i j u v he huv ho hs).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open Mediation
open FixedMediatorWords hiding Qubit

open private sign_card from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private three_edges_have_two from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem faithful_reached_order_factor (ctx : QuantumContext B)
    (hFaithful : IsUnit ctx.ω.matrix.det) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f := by
  let A := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  let R := ctx.ω.matrix⁻¹ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hAR : A * R = 1 := by
    dsimp only [A, R]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hFaithful,
      Matrix.mul_one, Matrix.one_kronecker_one]
  calc
    reachedOrderReflection ctx = reachedOrderReflection ctx * A * R := by
      rw [Matrix.mul_assoc, hAR, Matrix.mul_one]
    _ = ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * R := by
      dsimp only [A]
      rw [hCompare]
    _ = _ := by
      dsimp only [R]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc K,
        Matrix.mul_nonsing_inv _ hFaithful, Matrix.mul_one, Matrix.mul_one]

omit [Nonempty B] in
private theorem reached_factor_commutes_population (K : CMatrix Path Path)
    (f : Bus B → ℂ) (k : Bus B) :
    Commute (K ⊗ₖ Matrix.diagonal f)
      ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
  show (K ⊗ₖ Matrix.diagonal f) * (1 ⊗ₖ Matrix.single k k (1 : ℂ)) =
    (1 ⊗ₖ Matrix.single k k (1 : ℂ)) * (K ⊗ₖ Matrix.diagonal f)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  · have hn : ¬(k = i ∧ k = j) := fun e => hij (e.1.symm.trans e.2)
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hn]

omit [Nonempty B] in
private theorem conjugate_population_commutes_order
    (K : CMatrix Path Path) (f : Bus B → ℂ)
    (U V : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hUV : U * V = 1)
    (hVU : V * U = 1)
    (hFactor : V * outputOrderSign Prod.fst * U = K ⊗ₖ Matrix.diagonal f)
    (k : Bus B) :
    Commute (U * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * V)
      (outputOrderSign (M := Bus B) Prod.fst) := by
  let Z := outputOrderSign (M := Bus B) Prod.fst
  let J := K ⊗ₖ Matrix.diagonal f
  let P := (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)
  have hZ : Z = U * J * V := by
    dsimp only [J]
    rw [← hFactor]
    calc
      _ = (U * V) * Z * (U * V) := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Z, Matrix.mul_assoc]
  change (U * P * V) * Z = Z * (U * P * V)
  calc
    _ = U * (P * (V * U) * J) * V := by rw [hZ]; simp only [Matrix.mul_assoc]
    _ = U * (J * (V * U) * P) * V := by
      rw [hVU, Matrix.mul_one, Matrix.mul_one]
      have hJP : J * P = P * J := (reached_factor_commutes_population K f k).eq
      rw [hJP]
    _ = _ := by rw [hZ]; simp only [Matrix.mul_assoc]

omit [Nonempty B] in
private theorem cross_order_compressed_population_zero
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (k : Bus B)
    (hOrderComm : Commute (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * W)
      (outputOrderSign (M := Bus B) Prod.fst))
    (i j : Bus B) (hOrder : i.1 ≠ j.1) :
    compressedEffect ω W k i j = 0 := by
  have hs : physicalSign j ≠ physicalSign i := by
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    fin_cases a <;> fin_cases c <;> norm_num [physicalSign] at *
  let A := Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * W
  unfold compressedEffect
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  have h := congrFun (congrFun hOrderComm.eq (q,i)) (p,j)
  simp only [outputOrderSign, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hz : A (q,i) (p,j) * (physicalSign j - physicalSign i) = 0 := by
    rw [mul_sub, mul_comm (A (q,i) (p,j)) (physicalSign i)]
    exact sub_eq_zero.mpr h
  change ω p q * A (q,i) (p,j) = 0
  rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hs), mul_zero]

/-- Faithful reached comparison makes every adjoint population projector
commute with the physical order reflection. -/
theorem faithful_adjoint_population_projectors_commute_orderZ
    (ctx : QuantumContext B) (hFaithful : IsUnit ctx.ω.matrix.det)
    (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) (k : Bus B) :
    Commute (ctx.T * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.Tᴴ)
      (outputOrderSign (M := Bus B) Prod.fst) := by
  obtain ⟨hVU,hUV⟩ := ctx.hG_unit _ ctx.hT_mem
  exact conjugate_population_commutes_order K f ctx.T ctx.Tᴴ hUV hVU
    (faithful_reached_order_factor ctx hFaithful K f hCompare) k

/-- One cross-order phase edge forces every compressed adjoint population
effect to be diagonal in the faithful setting. -/
theorem faithful_cross_order_edge_adjoint_populations_diagonal
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hFaithful : IsUnit ctx.ω.matrix.det) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Bus B) (hOrder : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0) :
    ∀ k u v : Bus B, u ≠ v → compressedEffect ctx.ω.matrix ctx.Tᴴ k u v = 0 := by
  intro k u v huv
  have hComm : Commute ((ctx.Tᴴ)ᴴ *
      ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.Tᴴ)
      (outputOrderSign (M := Bus B) Prod.fst) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      faithful_adjoint_population_projectors_commute_orderZ ctx hFaithful K f hCompare k
  have hz := cross_order_compressed_population_zero ctx.ω.matrix ctx.Tᴴ k hComm i j hOrder
  obtain ⟨d,t,ht⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem) k
  have coeff (a b : Bus B) (hab : a ≠ b) :
      compressedEffect ctx.ω.matrix ctx.Tᴴ k a b = (t : ℂ) * h.H a b := by
    rw [ht]
    simp [Matrix.diagonal_apply_ne _ hab]
  rw [coeff i j (fun e => hOrder (congrArg Prod.fst e))] at hz
  rw [coeff u v huv, (mul_eq_zero.mp hz).resolve_right hEdge, zero_mul]

/-- The physical order reflection cannot commute with the terminal square
when a faithful preparation has a cross-order strict phase edge. -/
theorem faithful_cross_order_edge_T_sq_moves_orderZ
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hFaithful : IsUnit ctx.ω.matrix.det) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Bus B) (hOrder : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0) :
    ¬ Commute (ctx.T * ctx.T) (outputOrderSign (M := Bus B) Prod.fst) := by
  let Z := outputOrderSign (M := Bus B) Prod.fst
  have hFactor := faithful_reached_order_factor ctx hFaithful K f hCompare
  obtain ⟨hVU,hUV⟩ := ctx.hG_unit _ ctx.hT_mem
  intro hSq
  have hRev : ctx.T * Z * ctx.Tᴴ = K ⊗ₖ Matrix.diagonal f := by
    calc
      _ = (ctx.Tᴴ * ctx.T) * ctx.T * Z * ctx.Tᴴ := by rw [hVU, Matrix.one_mul]
      _ = ctx.Tᴴ * ((ctx.T * ctx.T) * Z) * ctx.Tᴴ := by simp only [Matrix.mul_assoc]
      _ = ctx.Tᴴ * (Z * (ctx.T * ctx.T)) * ctx.Tᴴ := by rw [hSq.eq]
      _ = (ctx.Tᴴ * Z * ctx.T) * (ctx.T * ctx.Tᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUV, Matrix.mul_one]; exact hFactor
  have hUnit : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    constructor
    · intro k
      rw [trace_mul_matUnit]
      exact cross_order_compressed_population_zero ctx.ω.matrix ctx.T k
        (conjugate_population_commutes_order K f ctx.Tᴴ ctx.T hVU hUV hRev k)
        i j hOrder
    · intro c
      rw [trace_mul_matUnit]
      exact Matrix.diagonal_apply_ne _ (fun e => hOrder (congrArg Prod.fst e))
  exact hEdge (by simpa only [trace_mul_matUnit] using ((h.kernel _).mp hUnit).2)

/-- Uniform matter sign confines the strict matching to a single comparison
sector. With two buses that sector can contain at most one edge. -/
theorem two_bus_uniform_K_at_most_one_edge
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hCard : Fintype.card B = 2) (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
      (fun c => (compSet h.H h.hermitian c).card = 2)).card ≤ 1 := by
  obtain ⟨s,hs,hSign,_,_⟩ := ctx_uniform_comparison_single_sign_edges ctx h.H h.hermitian
    h.diagonal_zero h.nonzero h.kernel K f hf hOpp hCompare hUniform
  by_contra! hCount
  obtain ⟨i,j,k,l,hij,hkl,hDist⟩ := three_edges_have_two h.H h.hermitian (by omega)
  have hij' : i ≠ j := fun e => hij (e ▸ h.diagonal_zero j)
  have hik : i ≠ k := fun e => hDist (congrArg (compOf h.H h.hermitian) e)
  have hjk : j ≠ k := by
    intro e
    subst k
    exact hDist ((compOf_eq_iff h.H h.hermitian i j).mpr
      (Relation.ReflTransGen.single ⟨hij',hij⟩))
  let S := {a : Bus B // f a = s}
  let a : S := ⟨i,(hSign i j hij).1⟩
  let b : S := ⟨j,(hSign i j hij).2⟩
  let c : S := ⟨k,(hSign k l hkl).1⟩
  have hab : a ≠ b := fun e => hij' (congrArg Subtype.val e)
  have hac : a ≠ c := fun e => hik (congrArg Subtype.val e)
  have hbc : b ≠ c := fun e => hjk (congrArg Subtype.val e)
  have hc := Finset.card_le_univ ({a,b,c} : Finset S)
  have hsCard : Fintype.card S = 2 := (sign_card f hf hOpp s hs).trans hCard
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, hsCard] at hc
  omega

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
