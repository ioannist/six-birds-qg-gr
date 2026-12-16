import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchComplete
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish

/-! Full-alphabet consequences and mixed-comparison PPT for Eq–Tilted matchings. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinal

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedComplete HeadlineShadowGQuantumB2NativeR1MixedTwoBusFinish
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private equatorial_diagonal_pair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish
open private RestrictsToEdge.mul RestrictsToEdge.adj RestrictsToEdge.entry RestrictsToEdge.outside
  onWhole incidence mul_incidence_apply incidence_mul_image edge_restricted_readout embed_single
  embedMatrix PreservesMatterLabels preservesMatterLabels_mul matter_diagonal_gate_ppt from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private clockOnPair clockOnPair_cross phaseExchange phaseExchange_unitary unit01
  phaseExchange_cross_readout clock_relation_of_equal_diagonal phaseExchange_clock_sandwich_entry
  pair_clock_restricts population_on_pair monomial_of_top_row_overlap from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
open private order_sign_tensor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqComplete
open private comparisonReflection_sq sharedTemporalOp_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private equatorial_blocks tilted_blocks native_path_mass_ne cross_link_of_slice
  uniform_of_parallel_links from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchComplete
open private rayIn transported_ray_annihilation rayIn_heisenberg_entry
  slice_annihilator_is_normal sliceNormal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private rayOuter from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private swap_kernel from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)
private abbrev QMat := CMatrix Qubit Qubit

private theorem phaseExchange_clock_population_of_marginal (η : Qubit → Qubit → ℂ)
    (hη : ∀ a m, η a m * star (η a m) = 1)
    (A F : Qubit → QMat) (hF : ∀ a, (F a)ᴴ * F a = 1)
    (ω : CMatrix Path Path) (hω : ∀ a : Qubit, ∑ b : Qubit, ω (a,b) (a,b) = 1 / 2) (r : Qubit) :
    let V := phaseExchange η * clockOnPair (fun i => A i ⊗ₖ F i) * (phaseExchange η)ᴴ
    (∑ p : Path, (V * (ω ⊗ₖ unit01) * Vᴴ) (p,r) (p,r)) =
      (1/2 : ℂ) * ∑ a : Qubit, star (η 0 a) * η 1 a * A a r 0 * star (A a r 1) := by
  intro V
  let R (a : Qubit) : QMat := fun b d => ω (a,b) (a,d)
  let c (a : Qubit) : ℂ := star (η 0 a) * η 1 a * A a r 0 * star (A a r 1)
  have he (a b : Qubit) :
      (V * (ω ⊗ₖ unit01) * Vᴴ) ((a,b),r) ((a,b),r) =
      (η r a * star (η r a)) * (c a * ((F a) * R a * (F a)ᴴ) b b) := by
    have hVentry (x y k z w l : Qubit) :
        V ((x,y),k) ((z,w),l) =
          if x = z then η k x * star (η l x) * A x k l * F x y w else 0 :=
      phaseExchange_clock_sandwich_entry η A F x y k z w l
    fin_cases a <;>
      simp [R, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, hVentry] <;> ring
  have htrace (a : Qubit) : (F a * R a * (F a)ᴴ).trace = 1/2 := by
    rw [Matrix.trace_mul_cycle, hF a, Matrix.one_mul]
    exact hω a
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [he, hη, one_mul, ← Finset.mul_sum]
  change c a * (F a * R a * (F a)ᴴ).trace = (1/2 : ℂ) * c a
  rw [htrace, mul_comm]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem equatorial_A_marginal_mass (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (a : Qubit) :
    ∑ b : Qubit, ctx.ω.matrix (a,b) (a,b) = 1 / 2 := by
  have hEq (b : Qubit) : ctx.ω.matrix (0,b) (0,b) = ctx.ω.matrix (1,b) (1,b) :=
    equatorial_diagonal_pair ctx.ω.matrix h.sliceA b b
  have ht := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at ht ⊢
  fin_cases a
  · change ctx.ω.matrix (0,0) (0,0) + ctx.ω.matrix (0,1) (0,1) = 1 / 2
    linear_combination ht / 2 + hEq 0 / 2 + hEq 1 / 2
  · change ctx.ω.matrix (1,0) (1,0) + ctx.ω.matrix (1,1) (1,1) = 1 / 2
    linear_combination ht / 2 - hEq 0 / 2 - hEq 1 / 2

/-- An opposite-order phased exchange on an off-phase pair is excluded.
Alice's marginal weights are equal even though Bob's are tilted. -/
theorem eq_tilted_cross_order_off_phase_exchangeA_excluded
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOrder : (e 0).1 ≠ (e 1).1)
    (hOff : h.H (e 0) (e 1) = 0)
    (S : Gate (Bus B)) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSform : RestrictsToEdge e S (phaseExchange η)) : False := by
  have hOff' : h.H (e 1) (e 0) = 0 := by
    have he := congrFun (congrFun h.hermitian.eq (e 0)) (e 1)
    exact star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply, hOff] using he)
  have hSigns := r3_phased_edge_swap_relative_signs ctx h.H h.kernel e
    (hOff.trans hOff'.symm) S hS η hSform
    (fun b d => (equatorial_diagonal_pair ctx.ω.matrix h.sliceA b d).symm)
  have hη0 (a m : Qubit) : η a m ≠ 0 := by
    intro hz
    simpa [hz] using hη a m
  let A (i : Qubit) := ctx.LA (e i).1
  let F (i : Qubit) := ctx.LB (e i).1
  let D : Gate (Bus B) := sharedTemporalOp ctx.LA ctx.LB
  let C := clockOnPair fun i => A i ⊗ₖ F i
  have hD : RestrictsToEdge e D C := pair_clock_restricts ctx e
  have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single (e 0) (e 1) 1) := by
    apply (h.kernel _).mpr
    constructor
    · intro i
      simp only [Matrix.single_apply]
      split_ifs with he
      · exact (e.injective.ne (by decide : (0 : Qubit) ≠ 1) (he.1.trans he.2.symm)).elim
      · rfl
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff'
  have hm := (ctx.hAnn (S * D) (ctx.hG_mul _ hS _ ctx.hD_mem) _ hx).1
  rw [← embed_single e 0 1 1] at hm
  have hRead := edge_restricted_readout e ctx.ω.matrix (S * D) (phaseExchange η * C)
    (RestrictsToEdge.mul hSform hD) unit01
  change partialTraceRight ((S * D) * (ctx.ω.matrix ⊗ₖ embedMatrix e unit01) * (S * D)ᴴ) =
    _ at hRead
  rw [hRead] at hm
  have hRot :
      (phaseExchange η * C) * (ctx.ω.matrix ⊗ₖ unit01) * (phaseExchange η * C)ᴴ =
      phaseExchange η * (((A 0 ⊗ₖ F 0) * ctx.ω.matrix * (A 1 ⊗ₖ F 1)ᴴ) ⊗ₖ unit01) *
        (phaseExchange η)ᴴ := by
    rw [← clockOnPair_cross (fun i => A i ⊗ₖ F i) ctx.ω.matrix]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, C]
  rw [hRot] at hm
  have hEq (b d : Qubit) :
      ((A 0 ⊗ₖ F 0) * ctx.ω.matrix * (A 1 ⊗ₖ F 1)ᴴ) (0,b) (0,d) =
      ((A 0 ⊗ₖ F 0) * ctx.ω.matrix * (A 1 ⊗ₖ F 1)ᴴ) (1,b) (1,d) := by
    have he := congrFun (congrFun hm (0,b)) (1,d)
    rw [phaseExchange_cross_readout, hSigns, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      Matrix.zero_apply] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (hη0 _ _) (star_ne_zero.mpr (hη0 _ _))))
  obtain ⟨zeta,hzeta,hRel⟩ := clock_relation_of_equal_diagonal ctx.ω.matrix h.sliceA
    (A 0) (A 1) (F 0) (F 1) (ctx.hLA_unit _).2 (ctx.hLA_unit _).2
    (ctx.hLB_unit _).1 (ctx.hLB_unit _).1 hEq
  have hsC := RestrictsToEdge.mul (RestrictsToEdge.mul hSform hD)
    (RestrictsToEdge.adj hSform (ctx.hG_unit _ hS).1 (phaseExchange_unitary η hη))
  have hp := (ctx.hAnn (S * D * Sᴴ) (ctx.hG_mul _ (ctx.hG_mul _ hS _ ctx.hD_mem)
    _ (ctx.hG_adj _ hS)) _ hx).2 (e 0)
  rw [population_on_pair ctx e _ _ hsC 0,
    phaseExchange_clock_population_of_marginal η hη A F (fun a => (ctx.hLB_unit _).1)
      ctx.ω.matrix (equatorial_A_marginal_mass ctx h)] at hp
  have hZconj (U : QMat) (i j : Qubit) :
      (pauliZ * U * pauliZ) i j = if i = j then U i j else -U i j := by
    have hZ : pauliZ = Matrix.diagonal (fun a : Qubit => if a = 0 then 1 else -1) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pauliZ]
    rw [hZ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hAngle : A 0 0 0 * star (A 0 0 1) = -(A 1 0 0 * star (A 1 0 1)) := by
    have ha := congrFun (congrFun hRel (0 : Qubit)) (0 : Qubit)
    have hb := congrFun (congrFun hRel (0 : Qubit)) (1 : Qubit)
    simp [hZconj] at ha hb
    calc
      _ = -(zeta * star zeta) * (A 1 0 0 * star (A 1 0 1)) := by
        rw [ha,hb, star_neg, star_mul']
        ring
      _ = _ := by rw [hzeta, neg_one_mul]
  have hPhase : star (η 0 1) * η 1 1 = -(star (η 0 0) * η 1 0) := by
    have he := congrArg (fun z : ℂ => z * η 1 1 * star (η 0 0)) hSigns
    linear_combination he - (η 1 0 * star (η 0 0)) * (hη 1 1) -
      (η 1 1 * star (η 0 1)) * (hη 0 0)
  simp only [Fin.sum_univ_two, hPhase] at hp
  have hZero : (star (η 0 0) * η 1 0) * (A 0 0 0 * star (A 0 0 1)) = 0 := by
    linear_combination hp + (star (η 0 0) * η 1 0) * hAngle / 2
  have hmRow := (mul_eq_zero.mp hZero).resolve_left
    (mul_ne_zero (star_ne_zero.mpr (hη0 _ _)) (hη0 _ _))
  have hNorm := monomial_of_top_row_overlap (A 0) (ctx.hLA_unit _).1 hmRow
  have hNorm' : (A 1 0 0 = 0 ∧ A 1 1 1 = 0) ∨ (A 1 0 1 = 0 ∧ A 1 1 0 = 0) := by
    have hc (i j : Qubit) (hz : A 0 i j = 0) : A 1 i j = 0 := by
      have hh := congrFun (congrFun hRel i) j
      rw [hz, Matrix.smul_apply, smul_eq_mul, hZconj] at hh
      have hzeta0 : zeta ≠ 0 := by intro hf; simp [hf] at hzeta
      have hz' := (mul_eq_zero.mp hh.symm).resolve_left hzeta0
      by_cases he : i = j <;> simpa [he] using hz'
    rcases hNorm with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨hc _ _ ha,hc _ _ hb⟩
    · exact Or.inr ⟨hc _ _ ha,hc _ _ hb⟩
  have hProp : ∃ mu : ℂ, A 0 = mu • A 1 := by
    rcases hNorm' with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · refine ⟨-zeta,hRel.trans ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hZconj, ha, hb]
    · refine ⟨zeta,hRel.trans ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hZconj, ha, hb]
  obtain ⟨mu,hmu⟩ := hProp
  change ctx.LA (e 0).1 = mu • ctx.LA (e 1).1 at hmu
  rcases (show ∀ i : Qubit, i = 0 ∨ i = 1 by intro i; fin_cases i <;> decide) ((e 0).1) with he | he
  · have he' : (e 1).1 = 1 := by
      rcases (show ∀ i : Qubit, i = 0 ∨ i = 1 by intro i; fin_cases i <;> decide) ((e 1).1) with hj | hj
      · exact (hOrder (he.trans hj.symm)).elim
      · exact hj
    exact ctx.hTO_not_prop.1 mu (by rwa [he, he'] at hmu)
  · have he' : (e 1).1 = 0 := by
      rcases (show ∀ i : Qubit, i = 0 ∨ i = 1 by intro i; fin_cases i <;> decide) ((e 1).1) with hj | hj
      · exact hj
      · exact (hOrder (he.trans hj.symm)).elim
    rw [he,he'] at hmu
    have hmu0 : mu ≠ 0 := by
      intro hz
      have hu := (ctx.hLA_unit 1).1
      rw [hmu,hz,zero_smul,Matrix.mul_zero] at hu
      exact zero_ne_one hu
    apply ctx.hTO_not_prop.1 mu⁻¹
    rw [hmu,smul_smul,inv_mul_cancel₀ hmu0,one_smul]

/-- At the tilted site a phased exchange on any off-phase label pair
contradicts the bare matter readout. -/
theorem eq_tilted_off_phase_exchangeB_excluded
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (e : Qubit ↪ Bus B) (hOff : h.H (e 0) (e 1) = 0)
    (S : Gate (Bus B)) (hS : S ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (hSform : RestrictsToEdge e S (localLiftB (phasedEdgeSwap η))) : False := by
  have hMem : swapWholeMatrix S ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix S) ∈ ctx.G
    rwa [swapWholeMatrix_involutive]
  have hRestrict : RestrictsToEdge e (swapWholeMatrix S) (phaseExchange η) := by
    let V := phaseExchange η
    change _ * incidence (onWhole e) = incidence (onWhole e) * V
    ext ⟨p,k⟩ ⟨q,i⟩
    rw [mul_incidence_apply]
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hk
      change _ = (incidence (onWhole e) * V) (onWhole e (p,j)) (q,i)
      rw [incidence_mul_image]
      change S ((p.2,p.1),e j) ((q.2,q.1),e i) = _
      rw [RestrictsToEdge.entry hSform]
      rfl
    · have hOut : S ((p.2,p.1),k) ((q.2,q.1),e i) = 0 :=
        RestrictsToEdge.outside hSform _ _ _ _ hk
      change S ((p.2,p.1),k) ((q.2,q.1),e i) = _
      rw [hOut, Matrix.mul_apply]
      symm
      exact Finset.sum_eq_zero fun x _ =>
        mul_eq_zero_of_left (if_neg (fun h => hk ⟨x.2,(congrArg Prod.snd h).symm⟩)) _
  have hOff' : h.H (e 1) (e 0) = 0 := by
    have he := congrFun (congrFun h.hermitian.eq (e 0)) (e 1)
    exact star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply, hOff] using he)
  have hx : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T (Matrix.single (e 0) (e 1) 1) := by
    apply (swap_kernel ctx _).mpr
    apply (h.kernel _).mpr
    constructor
    · intro i
      simp only [Matrix.single_apply]
      split_ifs with he
      · exact (e.injective.ne (by decide : (0 : Qubit) ≠ 1) (he.1.trans he.2.symm)).elim
      · rfl
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff'
  have hm := (ctx.swap.hAnn _ hMem _ hx).1
  rw [← embed_single e 0 1 1] at hm
  have hRead := edge_restricted_readout e ctx.swap.ω.matrix (swapWholeMatrix S) (phaseExchange η)
    hRestrict unit01
  change partialTraceRight (swapWholeMatrix S * (ctx.swap.ω.matrix ⊗ₖ embedMatrix e unit01) *
    (swapWholeMatrix S)ᴴ) = _ at hRead
  rw [hRead] at hm
  have he := congrFun (congrFun hm (0,0)) (1,0)
  rw [phaseExchange_cross_readout, Matrix.zero_apply] at he
  change η 0 0 * star (η 0 1) * ctx.ω.matrix (0,0) (0,0) +
    η 1 0 * star (η 1 1) * ctx.ω.matrix (0,1) (0,1) = 0 at he
  let r : ℂ := -(h.lamB : ℂ)
  have hRatio : ctx.ω.matrix (0,0) (0,0) = r * ctx.ω.matrix (0,1) (0,1) :=
    tilted_blocks ctx h 0 0
  let u := η 0 0 * star (η 0 1)
  let v := η 1 0 * star (η 1 1)
  have hSum : (u * r + v) * ctx.ω.matrix (0,1) (0,1) = 0 := by
    rw [hRatio] at he
    dsimp only [u,v]
    linear_combination he
  have hEq : v = -(u * r) :=
    eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hSum).resolve_right (native_path_mass_ne ctx h 0 1))
  have hAbs (a : Qubit) :
      (η a 0 * star (η a 1)) * star (η a 0 * star (η a 1)) = 1 := by
    rw [star_mul', star_star]
    calc
      _ = (η a 0 * star (η a 0)) * (η a 1 * star (η a 1)) := by ring
      _ = 1 := by rw [hη, hη, one_mul]
  have hReal : star r = r := by simp [r]
  have hSq : r * r = 1 := by
    have hv : v * star v = 1 := hAbs 1
    have hu : u * star u = 1 := hAbs 0
    rw [hEq, star_neg, star_mul', hReal] at hv
    calc
      _ = (u * star u) * (r * r) := by rw [hu, one_mul]
      _ = (-(u * r)) * (-(star u * r)) := by ring
      _ = 1 := hv
  have hr : r ≠ 1 ∧ r ≠ -1 := by
    constructor <;> intro he <;>
      have hn := congrArg Complex.re he <;> simp [r] at hn <;> linarith [h.hloB, h.hhiB]
  exact (mul_self_eq_one_iff.mp hSq).elim hr.1 hr.2

/-- Exclusion from an exchange in the actual native word. Alice's exchange
must cross physical orders, while the tilted Bob exclusion uses either order. -/
theorem quantum_strict_b2_r3_eq_tilted_off_phase_exchange_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (word : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word → localCircuit word = ctx.T →
        (∀ l ∈ word, l.toMatrix ∈ ctx.G) →
        ∃ (h : EquatorialTiltedMatchingContext ctx) (l : LocalLetter (Fin rest)), l ∈ word ∧
          ∃ (label : Qubit ↪ Bus (Fin rest)) (η : Qubit → Qubit → ℂ),
            h.H (label 0) (label 1) = 0 ∧ (∀ a k, η a k * star (η a k) = 1) ∧
            (((label 0).1 ≠ (label 1).1 ∧
              RestrictsToEdge label l.toMatrix (localLiftA (phasedEdgeSwap η))) ∨
              RestrictsToEdge label l.toMatrix (localLiftB (phasedEdgeSwap η)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,word,hLayout,hω,hWord,hT,hCirc,_⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,l,hl,label,η,hOff,hη,hExchange⟩ :=
    hBranch rest hrest e ctx word hLayout hω hCirc hT hWord
  rcases hExchange with ⟨hOrder,hA⟩ | hB
  · exact (eq_tilted_cross_order_off_phase_exchangeA_excluded ctx h label hOrder hOff
      _ (hWord l hl) η hη hA).elim
  · exact (eq_tilted_off_phase_exchangeB_excluded ctx h label hOff _ (hWord l hl) η hη hB).elim

/-- Alice's local pullbacks are determined off-diagonal modulo Pauli Z. -/
theorem eq_tilted_localA_offDiagonal_phase_mod_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) :
    let P := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
    ∃ C : QMat, ∀ i j : Bus B, i ≠ j → ∃ z : ℂ,
      (fun a b : Qubit => P (a,i) (b,j)) = h.H i j • C + z • pauliZ := by
  intro P
  have hRead (Y : QMat) (hY : Y 0 0 = Y 1 1) :
      ∃ c : ℂ, ∀ i j : Bus B, i ≠ j →
        (∑ a : Qubit, ∑ b : Qubit, Y a b * P (b,i) (a,j)) = c * h.H i j := by
    obtain ⟨d,c,hc⟩ := r3_localA_slice_in_L_complex ctx h.H h.diagonal_zero h.nonzero h.kernel
      g hg Y ((h.sliceA Y).mpr hY) O
    refine ⟨c,fun i j hij => ?_⟩
    have he := congrFun (congrFun hc i) j
    simpa [Matrix.diagonal_apply_ne _ hij] using he
  obtain ⟨c01,h01⟩ := hRead (Matrix.single 1 0 1) (by simp)
  obtain ⟨c10,h10⟩ := hRead (Matrix.single 0 1 1) (by simp)
  obtain ⟨cTr,hTr⟩ := hRead 1 (by simp)
  let C : QMat := !![cTr/2,c01;c10,cTr/2]
  refine ⟨C, fun i j hij => ?_⟩
  have h₀₁ : P (0,i) (1,j) = c01 * h.H i j := by simpa [Fin.sum_univ_two] using h01 i j hij
  have h₁₀ : P (1,i) (0,j) = c10 * h.H i j := by simpa [Fin.sum_univ_two] using h10 i j hij
  have htrace : P (0,i) (0,j) + P (1,i) (1,j) = cTr * h.H i j := by
    simpa [Fin.sum_univ_two] using hTr i j hij
  refine ⟨P (0,i) (0,j) - h.H i j * (cTr/2), ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [C, pauliZ]
  · rw [h₀₁, mul_comm]
  · rw [h₁₀, mul_comm]
  · linear_combination htrace

private theorem clock_on_coordinate_ray (ctx : QuantumContext B) (i : Bus B) :
    sharedTemporalOp ctx.LA ctx.LB * rayIn Path (Pi.single i (1 : ℂ)) =
      rayIn Path (Pi.single i (1 : ℂ)) * (ctx.LA i.1 ⊗ₖ ctx.LB i.1) := by
  ext ⟨p,j⟩ q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp_rw [sharedTemporalOp_entry, rayIn, Pi.single_apply]
  by_cases hj : j = i
  · subst j
    simp [ite_mul, mul_ite]
  · simp [hj, mul_ite, eq_comm]

/-- A nonzero off-phase Alice block forces the clock to transport the
unobserved Z line between the two native order labels. This uses the
clocked readout of an arbitrary admitted Alice gate. -/
theorem eq_tilted_localA_off_phase_clock_transport (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : localLiftA g ∈ ctx.G)
    (O : QMat) (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) :
    let P := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
    (fun a b : Qubit => P (a,i) (b,j)) = (0 : QMat) ∨
      ∃ z : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = z • pauliZ := by
  intro P
  obtain ⟨C,hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg O
  obtain ⟨z,hz⟩ := hC i j hij
  have hBlock : (fun a b : Qubit => P (a,i) (b,j)) = z • pauliZ := by
    simpa only [hOff, zero_smul, zero_add] using hz
  by_cases hZero : z = 0
  · exact Or.inl (hBlock.trans (by simp [hZero]))
  let x : Bus B → ℂ := Pi.single j 1
  let y : Bus B → ℂ := Pi.single i 1
  have hProbe : rayOuter x y = (Matrix.single j i 1 : CMatrix (Bus B) (Bus B)) := by
    ext k l
    simp [rayOuter, Matrix.vecMulVec_apply, x, y, Pi.single_apply, Matrix.single_apply, eq_comm, mul_ite]
    split_ifs <;> simp_all
  have hInvisible : InQuantumShadowKernel ctx.ω.matrix ctx.T (rayOuter x y) := by
    rw [hProbe]
    apply (h.kernel _).mpr
    constructor
    · intro k
      simp [show ¬ (j = k ∧ i = k) from fun he => hij (he.2.trans he.1.symm)]
    · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
  have hP : (rayIn Qubit y)ᴴ * P * rayIn Qubit x = z • pauliZ := by
    rw [← hBlock]
    ext a b
    rw [rayIn_heisenberg_entry]
    simp [x, y, Pi.single_apply, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ), eq_comm]
  let Z := (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1
  have hAnn (Y : QMat) (hY : Y ∈ sliceSubspaceA_r3 ctx.ω.matrix) : (Z * Y).trace = 0 := by
    have he := transported_ray_annihilation ctx _ ctx.hD_mem x y x y hInvisible
      (ctx.LA j.1) (ctx.LA i.1) (ctx.LB j.1) (ctx.LB i.1)
      (ctx.hLB_unit _).1 (ctx.hLB_unit _).1 (clock_on_coordinate_ray ctx j)
      (clock_on_coordinate_ray ctx i) g hg O Y hY
    change ((ctx.LA i.1)ᴴ * ((rayIn Qubit y)ᴴ * P * rayIn Qubit x) * ctx.LA j.1 * Y).trace = 0 at he
    rw [hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hZero
  have he := slice_annihilator_is_normal ctx.ω.matrix (-1)
    (fun Y => (h.sliceA Y).trans (by simpa only [Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, sub_eq_add_neg] using (sub_eq_zero : Y 0 0 - Y 1 1 = 0 ↔ _).symm)) Z hAnn
  have hZ : sliceNormal (-1) = pauliZ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sliceNormal, pauliZ]
  exact Or.inr ⟨Z 0 0, he.trans (congrArg (Z 0 0 • ·) hZ)⟩

/-- All admitted readouts share the same phase line, including jointly the
local word, its adjoints and its clock insertions. -/
theorem eq_tilted_full_group_readouts_factor (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    ∃ v, ∀ P ∈ zeroDiagonal (Bus B),
      familyReadout ctx (fun W : { W : Gate (Bus B) // W ∈ ctx.G } => W.val) P =
        (h.H * P).trace • v :=
  strictB2_family_factors_through_phase ctx
    (fun W : { W : Gate (Bus B) // W ∈ ctx.G } => W.val) (fun W => W.property)
    h.H h.diagonal_zero h.nonzero h.kernel

/-- The tilted site has pure Choi pullbacks for every admitted Bob gate,
with the same phase matrix as the equatorial Alice factorization. -/
theorem eq_tilted_localB_pureChoi (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : localLiftB g ∈ ctx.G) :
    IsPureChoiA h.H g := by
  have hSwap : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rw [← swapWholeMatrix_localLiftB g, swapWholeMatrix_involutive]
    exact hg
  exact r3_tilted_isPureChoiA ctx.swap h.H h.hermitian h.diagonal_zero h.nonzero
    (fun P => (swap_kernel ctx P).trans (h.kernel P)) h.lamB h.hloB.le h.hhiB h.hloB.ne'
    h.sliceB g hSwap

/-- Native matter-label preservation and a mixed matter comparison suffice
for PPT, even when only one reached sign contains phase edges. -/
theorem eq_tilted_mixed_matter_sign_native_labels_ppt (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hT : ∀ p q : Path, ∀ i j : Bus B, p ≠ q → ctx.T (p,i) (q,j) = 0)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
    (hPlus : A ≠ ctx.ω.matrix) (hMinus : A ≠ -ctx.ω.matrix)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  have hX := mixed_matter_sign_forces_xstate_and_one_corner ctx h hT A hA f hf hCompare hPlus hMinus
  exact matter_diagonal_gate_ppt ctx hX.1 ctx.T (ctx.hG_unit _ ctx.hT_mem).1 hT ρ hρ

private theorem reached_comparison_row_signs_of_reflection
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hJ : PreservesMatterLabels (reachedOrderReflection ctx))
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f) :
    ∃ ε : Path → ℂ, (∀ p, ε p = 1 ∨ ε p = -1) ∧
      (∀ p q, A p q = ε p * ctx.ω.matrix p q) ∧
      ∀ p q, ctx.ω.matrix p q ≠ 0 → ε p = ε q := by
  let J := reachedOrderReflection ctx
  have hEntry (p q : Path) (i j : Bus B) :
      J (p,i) (p,j) * ctx.ω.matrix p q = A p q * Matrix.diagonal f i j := by
    have he := congrFun (congrFun hCompare (p,i)) (q,j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at he
    change (∑ r : Path, ∑ k : Bus B, J (p,i) (r,k) *
      (ctx.ω.matrix r q * (1 : CMatrix (Bus B) (Bus B)) k j)) =
      A p q * Matrix.diagonal f i j at he
    rw [Finset.sum_eq_single p] at he
    · rw [Finset.sum_eq_single j] at he
      · simpa using he
      · intro k _ hk
        rw [Matrix.one_apply_ne hk, mul_zero, mul_zero]
      · simp
    · intro r _ hr
      exact Finset.sum_eq_zero fun k _ => by
        change reachedOrderReflection ctx (p,i) (r,k) * _ = 0
        rw [hJ p r i k hr.symm, zero_mul]
    · simp
  have hDiag (p q : Path) (i j : Bus B) (hne : (p,i) ≠ (q,j)) : J (p,i) (q,j) = 0 := by
    by_cases hpq : p = q
    · subst q
      have hij : i ≠ j := fun e => hne (Prod.ext rfl e)
      have he := hEntry p p i j
      rw [Matrix.diagonal_apply_ne _ hij, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (native_path_mass_ne ctx h p.1 p.2)
    · exact hJ p q i j hpq
  have hSq (p : Path) (i : Bus B) : J (p,i) (p,i) * J (p,i) (p,i) = 1 := by
    have he := congrFun (congrFun (comparisonReflection_sq ctx) (p,i)) (p,i)
    change (J * J) (p,i) (p,i) = _ at he
    rw [Matrix.mul_apply, Finset.sum_eq_single (p,i)] at he
    · simpa using he
    · rintro ⟨q,j⟩ _ hn
      rw [hDiag p q i j hn.symm, zero_mul]
    · simp
  let k : Bus B := (0, Classical.choice inferInstance)
  let ε (p : Path) := f k * J (p,k) (p,k)
  have hF : f k * f k = 1 := mul_self_eq_one_iff.mpr (hf k)
  have hε (p : Path) : ε p = 1 ∨ ε p = -1 := by
    apply mul_self_eq_one_iff.mp
    dsimp only [ε]
    calc
      _ = (f k * f k) * (J (p,k) (p,k) * J (p,k) (p,k)) := by ring
      _ = 1 := by rw [hF, hSq, mul_one]
  have hLeft (p q : Path) : A p q = ε p * ctx.ω.matrix p q := by
    have he := hEntry p q k k
    rw [Matrix.diagonal_apply_eq] at he
    dsimp only [ε]
    rw [mul_assoc, he, ← mul_assoc (f k) (A p q), mul_comm (f k) (A p q),
      mul_assoc, hF, mul_one]
  refine ⟨ε, hε, hLeft, fun p q hn => ?_⟩
  have hReal : star (ε q) = ε q := by rcases hε q with he | he <;> simp [he]
  have hRight : A p q = ε q * ctx.ω.matrix p q := by
    have he := congrArg star (hLeft q p)
    rw [star_mul', hReal] at he
    have hAH := congrFun (congrFun hA.eq p) q
    have hωH := congrFun (congrFun ctx.ω.positive.isHermitian.eq p) q
    rw [Matrix.conjTranspose_apply] at hAH hωH
    rw [hAH, hωH] at he
    exact he
  exact mul_right_cancel₀ hn ((hLeft p q).symm.trans hRight)

private theorem mixed_comparison_of_label_preserving_reflection (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hJ : PreservesMatterLabels (reachedOrderReflection ctx))
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
    (hPlus : A ≠ ctx.ω.matrix) (hMinus : A ≠ -ctx.ω.matrix) :
    ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0 := by
  obtain ⟨ε,hε,hLeft,hEqual⟩ :=
    reached_comparison_row_signs_of_reflection ctx h hJ A hA f hf hCompare
  have hNonuniform : ¬ ∀ p, ε p = ε (0,0) := by
    intro hU
    rcases hε (0,0) with hp | hm
    · apply hPlus
      ext p q
      rw [hLeft, hU p, hp, one_mul]
    · apply hMinus
      ext p q
      rw [hLeft, hU p, hm, neg_one_mul, Matrix.neg_apply]
  have hAcrossA := cross_link_of_slice ctx.ω.matrix ((h.sliceA _).mpr (by simp))
  have hAcrossB := cross_link_of_slice ctx.swap.ω.matrix ((h.sliceB _).mpr (by simp))
  have hB0 : ctx.ω.matrix (0,0) (0,1) = 0 := by
    by_contra hb
    apply hNonuniform
    refine uniform_of_parallel_links ctx.ω.matrix ε hEqual (fun a => ?_) hAcrossA
    fin_cases a
    · exact hb
    · change ctx.ω.matrix (1,0) (1,1) ≠ 0
      rwa [← equatorial_blocks ctx h]
  have hA1 : ctx.ω.matrix (0,1) (1,1) = 0 := by
    by_contra ha
    apply hNonuniform
    have hSwap := uniform_of_parallel_links ctx.swap.ω.matrix (fun p => ε (p.2,p.1))
      (fun ⟨a,b⟩ ⟨c,d⟩ hn => hEqual (b,a) (d,c) hn) (fun b => ?_) hAcrossB
    · intro p
      exact hSwap (p.2,p.1)
    · fin_cases b
      · change ctx.ω.matrix (0,0) (1,0) ≠ 0
        rw [tilted_blocks ctx h]
        have hl : (h.lamB : ℂ) ≠ 0 := by exact_mod_cast h.hhiB.ne
        exact mul_ne_zero (neg_ne_zero.mpr hl) ha
      · exact ha
  have hB1 : ctx.ω.matrix (1,0) (1,1) = 0 := (equatorial_blocks ctx h 0 1).symm.trans hB0
  have hA0 : ctx.ω.matrix (0,0) (1,0) = 0 := by rw [tilted_blocks ctx h, hA1, mul_zero]
  have hRev (p q : Path) (hz : ctx.ω.matrix p q = 0) : ctx.ω.matrix q p = 0 := by
    have he := congrFun (congrFun ctx.ω.positive.isHermitian.eq q) p
    simpa [Matrix.conjTranspose_apply, hz] using he.symm
  have hB0r := hRev _ _ hB0
  have hB1r := hRev _ _ hB1
  have hA0r := hRev _ _ hA0
  have hA1r := hRev _ _ hA1
  rintro ⟨a,b⟩ ⟨c,d⟩ hn hc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | contradiction | exact hB0 | exact hB1 | exact hA0 | exact hA1 |
      exact hB0r | exact hB1r | exact hA0r | exact hA1r

/-- A common product output rotation preserves the Eq–Tilted PPT conclusion
for X-state preparations or a genuinely mixed reached matter comparison. -/
theorem eq_tilted_product_output_frame_ppt
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (W : Gate (Bus B)) (hW : PreservesMatterLabels W)
    (hT : ctx.T = ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W)
    (hCase : (∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0) ∨
      ∃ (K : CMatrix Path Path) (f : Bus B → ℂ),
        (K * ctx.ω.matrix).IsHermitian ∧ (∀ i, f i = 1 ∨ f i = -1) ∧
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
        K * ctx.ω.matrix ≠ ctx.ω.matrix ∧ K * ctx.ω.matrix ≠ -ctx.ω.matrix)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let V : Gate (Bus B) := U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA, hUB,
      Matrix.one_kronecker_one]
  have hV : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hTV : ctx.T = V * W := hT
  have hWU : Wᴴ * W = 1 := by
    have he := (ctx.hG_unit _ ctx.hT_mem).1
    rw [hTV, Matrix.conjTranspose_mul] at he
    calc
      _ = Wᴴ * (Vᴴ * V) * W := by rw [hV, Matrix.mul_one]
      _ = _ := by simpa only [Matrix.mul_assoc] using he
  have hX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0 := by
    rcases hCase with hZero | ⟨K,f,hA,hf,hCompare,hPlus,hMinus⟩
    · exact hZero
    let Z : Gate (Bus B) := outputOrderSign (M := Bus B) Prod.fst
    have hComm : Commute Z V := by
      change outputOrderSign Prod.fst * V = V * outputOrderSign Prod.fst
      rw [order_sign_tensor, show V = _ from rfl,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have hJ : reachedOrderReflection ctx = Wᴴ * Z * W := by
      change ctx.Tᴴ * Z * ctx.T = _
      rw [hTV, Matrix.conjTranspose_mul]
      calc
        _ = Wᴴ * (Vᴴ * (Z * V)) * W := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hComm.eq, ← Matrix.mul_assoc Vᴴ V Z, hV, Matrix.one_mul]
    have hWadj : PreservesMatterLabels Wᴴ := by
      intro p q i j hpq
      rw [Matrix.conjTranspose_apply, hW q p j i hpq.symm, star_zero]
    have hZ : PreservesMatterLabels Z := by
      intro p q i j hpq
      exact Matrix.diagonal_apply_ne _ (fun e => hpq (congrArg Prod.fst e))
    have hPres : PreservesMatterLabels (reachedOrderReflection ctx) := by
      rw [hJ]
      exact preservesMatterLabels_mul _ _ (preservesMatterLabels_mul _ _ hWadj hZ) hW
    exact mixed_comparison_of_label_preserving_reflection ctx h hPres _ hA f hf hCompare hPlus hMinus
  have hp := matter_diagonal_gate_ppt ctx hX W hWU hW ρ hρ
  have hOutput : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      U * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * Uᴴ := by
    rw [hTV]
    calc
      _ = partialTraceRight (V * (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * Vᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := partialTraceRight_conj_left U _
  rw [hOutput]
  exact HeadlineShadowGQuantumB1.partialTranspose_conj_local_posSemidef UA UB _ hp

/-- Literal GIE exclusion for X-state preparation or mixed comparison in a
common product output frame, including singleton phase components. -/
theorem quantum_strict_b2_r3_eq_tilted_product_output_frame_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ (_h : EquatorialTiltedMatchingContext ctx) (UA UB : QMat) (W : Gate (Bus (Fin rest))),
          UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧ PreservesMatterLabels W ∧
          ctx.T = ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * W ∧
          ((∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0) ∨
            ∀ f : Bus (Fin rest) → ℂ,
              reachedOrderReflection ctx *
                (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) ≠
                ctx.ω.matrix ⊗ₖ Matrix.diagonal f)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,_word,hLayout,hω,_hWord,_hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,UA,UB,W,hUA,hUB,hPreserves,hFrame,hCase⟩ := hBranch rest hrest e ctx hω hCirc
  apply not_gie_of_ppt_return m
  rw [← hOut]
  refine eq_tilted_product_output_frame_ppt ctx h UA UB hUA hUB W hPreserves hFrame
    ?_ _ (m.point.mediator.reindex e).positive
  rcases hCase with hX | hMixed
  · exact Or.inl hX
  right
  obtain ⟨K,f,hf,_,hK,hComm,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    show (K * ctx.ω.matrix)ᴴ = _
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
  have hPlus : K * ctx.ω.matrix ≠ ctx.ω.matrix := by
    intro he
    exact hMixed f (by rwa [he] at hCompare)
  have hMinus : K * ctx.ω.matrix ≠ -ctx.ω.matrix := by
    intro he
    apply hMixed (fun i => -f i)
    rw [hCompare, he]
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hij : i = j <;> simp [Matrix.kroneckerMap_apply, hij]
  exact ⟨K,f,hA,hf,hCompare,hPlus,hMinus⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinal
