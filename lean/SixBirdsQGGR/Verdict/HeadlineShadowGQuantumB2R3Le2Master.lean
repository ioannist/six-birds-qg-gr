import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

/-! Destination constraints for rank-three strict B2 matchings. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3PureChoi
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private commute_pauli_tensor_one_eq_r3 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi

variable {M : Type} [Fintype M] [DecidableEq M]
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

omit [Fintype M] in
private theorem siteSupport_diagonal (S : Finset M) :
    (1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) =
      Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ S then (1 : ℂ) else 0) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [Matrix.kroneckerMap_apply, hab, hij]

omit [Fintype M] [DecidableEq M] in
private theorem kron_one_left_injective {P Q : CMatrix M M}
    (h : (1 : CMatrix Qubit Qubit) ⊗ₖ P = (1 : CMatrix Qubit Qubit) ⊗ₖ Q) : P = Q := by
  ext i j
  simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun h (0,i)) (0,j)

private theorem pureChoi_commutes_support
    {H : CMatrix M M} {g : CMatrix (Qubit × M) (Qubit × M)}
    (hPC : IsPureChoiA H g) (S : Finset M)
    (hCut : ∀ i j, (i ∈ S ↔ j ∈ S) ∨ H i j = 0)
    (O : CMatrix Qubit Qubit) :
    let P := (1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal
      (fun i => if i ∈ S then (1 : ℂ) else 0)
    P * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) =
      (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) * P := by
  dsimp only
  rw [siteSupport_diagonal]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases hCut i j with h | h
  · by_cases hi : i ∈ S
    · simp [hi, h.mp hi]
    · have hj : j ∉ S := fun hj => hi (h.mpr hj)
      simp [hi, hj]
  · by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [hi]
    · obtain ⟨d,t,he⟩ := hPC O a b
      have hz := congrFun (congrFun he i) j
      have hz' : (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a,i) (b,j) = 0 := by
        simpa [Matrix.diagonal_apply_ne _ hij, h] using hz
      rw [hz', mul_zero, zero_mul]

private theorem compressedEffect_support_sum
    (ctx : QuantumContext B) (g : SiteGate B) (S : Finset (Bus B))
    (P : CMatrix (Bus B) (Bus B))
    (h : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ P) :
    ∑ j ∈ S, compressedEffect ctx.ω.matrix (localLiftA gᴴ) j = P := by
  let W := localLiftA gᴴ
  have hS : (∑ j ∈ S, Matrix.single j j (1 : ℂ)) = mediatorSupportProj S := by
    ext i k
    by_cases h : i = k
    · subst k
      simp [Matrix.sum_apply, Matrix.single_apply, mediatorSupportProj, eq_comm]
    · have hz (j : Bus B) : ¬(j = i ∧ j = k) := fun hj => h (hj.1.symm.trans hj.2)
      simp [Matrix.sum_apply, mediatorSupportProj, h, hz]
  have hK : (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S =
      ∑ j ∈ S, (1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    rw [← hS]
    ext ⟨p,i⟩ ⟨q,k⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have hLift : Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S) * W =
      (1 : CMatrix Path Path) ⊗ₖ P := by
    have e := congrArg localLiftA h
    simpa only [W, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose,
      localLiftA_kronecker, Matrix.one_kronecker_one] using e
  have hSum : (∑ j ∈ S, Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single j j (1 : ℂ)) * W) =
      (1 : CMatrix Path Path) ⊗ₖ P := by
    simpa only [hK, Matrix.mul_sum, Matrix.sum_mul] using hLift
  ext i k
  change (∑ j ∈ S, compressedEffect ctx.ω.matrix W j) i k = _
  simp only [Matrix.sum_apply, compressedEffect, Finset.sum_comm (s := S),
    ← Finset.mul_sum]
  simp_rw [← Matrix.sum_apply, hSum, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have ht : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ← Finset.sum_mul, ht]

/-- A pure Choi gate transports every union of phase components to a mediator
projector in the strict shadow space. This uses the admitted inverse gate. -/
theorem r3_pure_choi_component_projector
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hPC : IsPureChoiA H g)
    (S : Finset (Bus B)) (hCut : ∀ i j, (i ∈ S ↔ j ∈ S) ∨ H i j = 0) :
    ∃ P : CMatrix (Bus B) (Bus B),
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ P ∧
      P.IsHermitian ∧ P * P = P ∧ Matrix.trace P = (S.card : ℂ) ∧ InStrictB2LReal H P := by
  let D := mediatorSupportProj S
  let E := (1 : CMatrix Qubit Qubit) ⊗ₖ D
  let R := g * E * gᴴ
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hR := mul_eq_one_comm.mp hL
  have hComm (O : CMatrix Qubit Qubit) :
      R * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * R := by
    have hp := pureChoi_commutes_support hPC S hCut O
    change E * (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) =
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) * E at hp
    have e := congrArg (fun A => g * A * gᴴ) hp
    simpa only [R, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hR, Matrix.one_mul,
      ← Matrix.mul_assoc (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) g gᴴ,
      Matrix.mul_one] using e
  let P : CMatrix (Bus B) (Bus B) := fun i j => R (0,i) (0,j)
  have hForm : R = (1 : CMatrix Qubit Qubit) ⊗ₖ P :=
    commute_pauli_tensor_one_eq_r3 R (hComm pauliX) (hComm pauliZ)
  have hdH : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i ∈ S <;> simp [D, mediatorSupportProj, Matrix.conjTranspose_apply, hi]
    · simp [D, mediatorSupportProj, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hEH : Eᴴ = E := by simp only [E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hdH]
  have hDsq : D * D = D := by
    dsimp only [D, mediatorSupportProj]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hEsq : E * E = E := by
    simp only [E, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hDsq]
  have hRH : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hEH, Matrix.mul_assoc]
  have hPherm : P.IsHermitian := by
    apply kron_one_left_injective
    simpa only [hForm, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using hRH
  have hRsq : R * R = R := by
    calc
      _ = g * (E * (gᴴ * g) * E) * gᴴ := by simp only [R, Matrix.mul_assoc]
      _ = R := by rw [hL, Matrix.mul_one, hEsq]
  have hPsq : P * P = P := by
    apply kron_one_left_injective
    simpa only [hForm, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hRsq
  have hTr : Matrix.trace R = Matrix.trace E := by
    dsimp only [R]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hTrD : Matrix.trace D = (S.card : ℂ) := by
    simp [D, mediatorSupportProj, Matrix.trace, Finset.sum_ite_mem]
  rw [hForm, show E = (1 : CMatrix Qubit Qubit) ⊗ₖ D from rfl,
    trace_kronecker_eq, trace_kronecker_eq, hTrD] at hTr
  have hTrOne : Matrix.trace (1 : CMatrix Qubit Qubit) = 2 := by simp
  rw [hTrOne] at hTr
  refine ⟨P, hForm, hPherm, hPsq, mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hTr, ?_⟩
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  apply mem_L_real_of_herm_ann_kern H hH hDiag hNe P hPherm
  apply mem_L_complex_of_ann_kern H hDiag hNe P
  intro X hXd hTrX
  rw [← compressedEffect_support_sum ctx g S P hForm, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun j _ => (ctx.hAnn _ hgAdj X ((hKern X).mpr ⟨hXd,hTrX⟩)).2 j

omit [DecidableEq B] [Nonempty B] in
private theorem cut_of_component
    {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian) (c : GraphComp H hH) :
    ∀ i j, (i ∈ compSet H hH c ↔ j ∈ compSet H hH c) ∨ H i j = 0 := by
  intro i j
  by_cases h : compOf H hH i = compOf H hH j
  · exact Or.inl (by simp [compSet, h])
  · exact Or.inr (H_eq_zero_across_comp H hH h)

open private small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

omit [Nonempty B] in
/-- A projector in the shadow space with a nonzero phase coefficient has
trace at least the number of matching edges. Each two-vertex component
then contributes exactly one to its trace. -/
theorem matching_projector_trace_lower_bound
    (H P : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hP : P.IsHermitian) (hIdem : P * P = P)
    (d : Bus B → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hForm : P = Matrix.diagonal (fun i => (d i : ℂ)) + (t : ℂ) • H) :
    let edges := (Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)
    (edges.card : ℝ) ≤ (Matrix.trace P).re := by
  let edges := (Finset.univ : Finset (GraphComp H hH)).filter
    (fun c => (compSet H hH c).card = 2)
  have hOff (i j : Bus B) (hne : i ≠ j) : P i j = (t : ℂ) * H i j := by
    simpa [Matrix.diagonal_apply_ne _ hne] using congrFun (congrFun hForm i) j
  have hPsd : P.PosSemidef := by
    simpa only [hP.eq, hIdem] using Matrix.posSemidef_conjTranspose_mul_self P
  have hD (i : Bus B) : 0 ≤ (P i i).re := by
    simpa only [Complex.le_def, Complex.zero_re] using (hPsd.diag_nonneg (i := i)).1
  have hPair (c : GraphComp H hH) (hc : c ∈ edges) :
      ∑ i ∈ compSet H hH c, (P i i).re = 1 := by
    rcases small_component_vertices H hH c (hLe2 c) with ⟨i, hi⟩ | ⟨i,j,hij,he,hs⟩
    · have hCard : (compSet H hH c).card = 2 := (Finset.mem_filter.mp hc).2
      rw [hi, Finset.card_singleton] at hCard
      omega
    have hi : compOf H hH i = c := (Finset.mem_filter.mp
      (show i ∈ compSet H hH c by simp [hs])).2
    have hzero (k : Bus B) (hk : k ∉ ({i,j} : Finset (Bus B))) : P i k = 0 := by
      have hki : i ≠ k := fun h => hk (by simp [← h])
      have hComp : compOf H hH i ≠ compOf H hH k := by
        intro h
        apply hk
        rw [← hs]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.symm.trans hi⟩
      rw [hOff i k hki, H_eq_zero_across_comp H hH hComp, mul_zero]
    have hEq := congrFun (congrFun hIdem i) j
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {i,j})
      (fun k _ hk => by rw [hzero k hk, zero_mul]), Finset.sum_pair hij] at hEq
    have hp : P i j ≠ 0 := by
      rw [hOff i j hij]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) he
    have htr : P i i + P j j = 1 := by
      apply mul_right_cancel₀ hp
      linear_combination hEq
    simpa only [hs, Finset.sum_pair hij, Complex.add_re, Complex.one_re] using
      congrArg Complex.re htr
  change (edges.card : ℝ) ≤ (Matrix.trace P).re
  rw [Matrix.trace, Complex.re_sum]
  calc
    _ = ∑ c ∈ edges, ∑ i ∈ compSet H hH c, (P i i).re := by
      rw [Finset.sum_congr rfl hPair]
      simp
    _ = ∑ i ∈ edges.biUnion (compSet H hH), (P i i).re := by
      rw [Finset.sum_biUnion]
      intro c _ d' _ hcd
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact hcd ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hD i

omit [Nonempty B] in
private theorem diagonal_projector_is_support {P : CMatrix (Bus B) (Bus B)}
    (d : Bus B → ℝ) (hP : P = Matrix.diagonal (fun i => (d i : ℂ))) (hIdem : P * P = P) :
    ∃ T : Finset (Bus B), P = mediatorSupportProj T ∧ Matrix.trace P = (T.card : ℂ) := by
  let T := Finset.univ.filter (fun i => d i = 1)
  have hd (i : Bus B) : d i = 0 ∨ d i = 1 := by
    have h := hIdem
    rw [hP, Matrix.diagonal_mul_diagonal] at h
    have he : (d i : ℂ) * (d i : ℂ) = (d i : ℂ) := by
      simpa using congrFun (congrFun h i) i
    have hz : (d i : ℂ) * ((d i : ℂ) - 1) = 0 := by
      linear_combination he
    simpa only [mul_eq_zero, sub_eq_zero, Complex.ofReal_eq_zero, ← Complex.ofReal_one,
      Complex.ofReal_inj] using hz
  have hPT : P = mediatorSupportProj T := by
    rw [hP, mediatorSupportProj]
    congr 1
    funext i
    rcases hd i with h | h <;> simp [T, h]
  refine ⟨T, hPT, ?_⟩
  simp [hPT, mediatorSupportProj, Matrix.trace, Finset.sum_ite_mem]

/-- If the input support is smaller than the number of phase edges, its
destination under an admitted pure Choi gate is a coordinate support of
the same size. For an isolated input label two edges suffice. For a phase
edge three edges suffice. -/
theorem r3_pure_choi_coordinate_destination
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hPC : IsPureChoiA H g)
    (S : Finset (Bus B)) (hCut : ∀ i j, (i ∈ S ↔ j ∈ S) ∨ H i j = 0)
    (hCard : S.card < ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card) :
    ∃ T : Finset (Bus B), T.card = S.card ∧
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T := by
  obtain ⟨P, hgP, hP, hIdem, hTr, d, t, hForm⟩ :=
    r3_pure_choi_component_projector ctx H hH hDiag hNe hKern g hg hPC S hCut
  have ht : t = 0 := by
    by_contra ht
    have h := matching_projector_trace_lower_bound H P hH hLe2 hP hIdem d t ht hForm
    dsimp only at h
    rw [hTr, Complex.natCast_re] at h
    exact (not_le_of_gt hCard) (by exact_mod_cast h)
  have hD : P = Matrix.diagonal (fun i => (d i : ℂ)) := by simpa [ht] using hForm
  obtain ⟨T, hPT, hTrT⟩ := diagonal_projector_is_support d hD hIdem
  exact ⟨T, by exact_mod_cast hTrT.symm.trans hTr, hgP.trans (by rw [hPT])⟩

omit [Nonempty B] in
private theorem support_intertwiner_entries
    (g : SiteGate B) (S T : Finset (Bus B))
    (h : ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T) * g =
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S))
    (a b : Qubit) (m i : Bus B) (hne : ¬ (i ∈ S ↔ m ∈ T)) :
    g (a,m) (b,i) = 0 := by
  simp only [mediatorSupportProj, siteSupport_diagonal] at h
  have h₁ := congrFun (congrFun h (a,m)) (b,i)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h₁
  by_cases hi : i ∈ S <;> by_cases hm : m ∈ T
  · exact (hne (by simp [hi, hm])).elim
  · simpa [hi, hm] using h₁.symm
  · simpa [hi, hm] using h₁
  · exact (hne (by simp [hi, hm])).elim

omit [Nonempty B] in
private theorem pureChoi_has_active_edge
    {H : CMatrix (Bus B) (Bus B)} {g : SiteGate B}
    (hPC : IsPureChoiA H g) (hAct : ¬ HasDiagonalMediatorOrbit g)
    (i j : Bus B) (hij : i ≠ j) (he : H i j ≠ 0) :
    ∃ (O : CMatrix Qubit Qubit) (a b : Qubit),
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a,i) (b,j) ≠ 0 := by
  unfold HasDiagonalMediatorOrbit at hAct
  push_neg at hAct
  obtain ⟨O,a,b,k,l,hkl,hnz⟩ := hAct
  obtain ⟨d,t,hEq⟩ := hPC O a b
  have hEntry (x y : Bus B) (hxy : x ≠ y) :
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a,x) (b,y) =
        t * H x y := by
    simpa [Matrix.diagonal_apply_ne _ hxy] using congrFun (congrFun hEq x) y
  have ht : t ≠ 0 := fun h => hnz (by rw [hEntry k l hkl, h, zero_mul])
  exact ⟨O,a,b, by rw [hEntry i j hij]; exact mul_ne_zero ht he⟩

/-- On a matching with at least three phase edges, a pure Choi gate with
a nontrivial Heisenberg orbit sends each phase edge to a phase edge,
provided its adjoint also has pure Choi form. -/
theorem r3_active_pure_choi_edge_destination
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hPC : IsPureChoiA H g) (hPCAdj : IsPureChoiA H gᴴ)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (c : GraphComp H hH) (hc : (compSet H hH c).card = 2) :
    ∃ d : GraphComp H hH, (compSet H hH d).card = 2 ∧
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH d) := by
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hR := mul_eq_one_comm.mp hL
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  let S := compSet H hH c
  obtain ⟨T, hT, hMove⟩ :=
    r3_pure_choi_coordinate_destination ctx H hH hDiag hNe hKern hLe2 g hg hPC
      S (cut_of_component hH c) (by change (compSet H hH c).card < _; omega)
  have ht : T.card = 2 := hT.trans hc
  obtain ⟨u,v,huv,hPair⟩ := Finset.card_eq_two.mp ht
  let d := compOf H hH u
  have hu : u ∈ compSet H hH d := by simp [compSet, d]
  have hDest : T = compSet H hH d := by
    apply Finset.eq_of_subset_of_card_le _ (ht.symm ▸ hLe2 d)
    by_contra! hNot
    have hv : v ∉ compSet H hH d := by
      intro hv
      apply hNot
      rw [hPair]
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hu
      · exact hv
    let D := compSet H hH d
    obtain ⟨R, _, hBack⟩ :=
      r3_pure_choi_coordinate_destination ctx H hH hDiag hNe hKern hLe2 gᴴ hgAdj hPCAdj
        D (cut_of_component hH d) (lt_of_le_of_lt (hLe2 d) (by omega))
    let E (K : Finset (Bus B)) := (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj K
    change g * E S * gᴴ = E T at hMove
    change gᴴ * E D * gᴴᴴ = E R at hBack
    have hgST : E T * g = g * E S := by
      rw [← hMove, Matrix.mul_assoc (g * E S), hL, Matrix.mul_one]
    have hgRD : E D * g = g * E R := by
      rw [← hBack, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc gᴴ, ← Matrix.mul_assoc g gᴴ,
        hR, Matrix.one_mul]
    have hArrive (m : Bus B) (hm : m ∈ T) :
        ∃ i ∈ S, ∃ b : Qubit, g (0,m) (b,i) ≠ 0 := by
      by_contra! hnone
      have hZero (b : Qubit) (i : Bus B) : g (0,m) (b,i) = 0 := by
        by_cases hi : i ∈ S
        · exact hnone i hi b
        · exact support_intertwiner_entries g S T hgST 0 b m i (by simp [hi, hm])
      have hz := congrFun (congrFun hR (0,m)) (0,m)
      simp [Matrix.mul_apply, hZero] at hz
    obtain ⟨i, hi, b, hgi⟩ := hArrive u (by simp [hPair])
    obtain ⟨j, hj, b', hgj⟩ := hArrive v (by simp [hPair])
    have hiR : i ∈ R := by
      by_contra hiR
      exact hgi (support_intertwiner_entries g R D hgRD 0 b u i (by simp [hiR, D, hu]))
    have hjR : j ∉ R := by
      intro hjR
      exact hgj (support_intertwiner_entries g R D hgRD 0 b' v j (by simp [hjR, D, hv]))
    have hij : i ≠ j := fun eq => hjR (eq ▸ hiR)
    have he : H i j ≠ 0 := by
      rcases small_component_vertices H hH c (hLe2 c) with ⟨k,hk⟩ | ⟨k,l,hkl,he,hkl'⟩
      · rw [show S = {k} from hk] at hi hj
        exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
      · rw [show S = {k,l} from hkl'] at hi hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact (hij rfl).elim
        · exact he
        · exact (show ∀ x y, H x y ≠ 0 → H y x ≠ 0 from fun x y hxy => by
            have h := congrFun (congrFun hH.eq y) x
            simpa only [Matrix.conjTranspose_apply, ← h] using star_ne_zero.mpr hxy) _ _ he
        · exact (hij rfl).elim
    obtain ⟨O,a,a',hNZ⟩ := pureChoi_has_active_edge hPC hAct i j hij he
    let K := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
    have hdComm : E D * K = K * E D := by
      simp only [E, K, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hComm : E R * (gᴴ * K * g) = (gᴴ * K * g) * E R := by
      have e := congrArg (fun A => gᴴ * A * g) hdComm
      rw [← hBack, Matrix.conjTranspose_conjTranspose]
      calc
        _ = gᴴ * (E D * K) * g := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hR, Matrix.one_mul]
        _ = gᴴ * (K * E D) * g := e
        _ = _ := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hR, Matrix.one_mul]
    simp only [E, mediatorSupportProj, siteSupport_diagonal] at hComm
    have he := congrFun (congrFun hComm (a,i)) (a',j)
    exact hNZ (by simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, hiR, hjR] using he)
  refine ⟨d, hDest ▸ ht, ?_⟩
  rwa [← hDest]

/-- Both tilted hypotheses are used in the word problem. For the single-site
destination constraint, the tilt of the acted-on site suffices. -/
theorem r3_tilted_active_edge_destination
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (c : GraphComp H hH) (hc : (compSet H hH c).card = 2) :
    ∃ d : GraphComp H hH, (compSet H hH d).card = 2 ∧
      g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * gᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH d) := by
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  apply r3_active_pure_choi_edge_destination ctx H hH hDiag hNe hKern hLe2 hCount g hg _ _ hAct c hc
  · exact r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  · exact r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice gᴴ hgAdj

/-- An admitted matter-independent mediator gate preserves the actual
shadow kernel. The native comparison is tested after the gate, and the
identity population readout supplies the diagonal part of the test. -/
theorem admitted_mediator_preserves_shadow
    (ctx : QuantumContext B) (V : CMatrix (Bus B) (Bus B))
    (hV : (1 : CMatrix Path Path) ⊗ₖ V ∈ ctx.G)
    {X : CMatrix (Bus B) (Bus B)} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (V * X * Vᴴ) := by
  let W := (1 : CMatrix Path Path) ⊗ₖ V
  let Y := V * X * Vᴴ
  have hWY : W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ = ctx.ω.matrix ⊗ₖ Y := by
    simp only [W, Y, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hTWY : (ctx.T * W) * (ctx.ω.matrix ⊗ₖ X) * (ctx.T * W)ᴴ =
      ctx.T * (ctx.ω.matrix ⊗ₖ Y) * ctx.Tᴴ := by
    rw [← hWY, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  constructor
  · intro j
    have h := (ctx.hAnn _ (ctx.hG_mul _ ctx.hT_mem W hV) _ hX).2 j
    rwa [compressedEffect_trace_eq_diag_sum, hTWY, ← compressedEffect_trace_eq_diag_sum] at h
  · intro c
    rw [trace_orderProj_mul]
    apply Finset.sum_eq_zero
    intro j _
    have h := (ctx.hAnn W hV _ hX).2 (c,j)
    rw [compressedEffect_trace_eq_diag_sum, hWY] at h
    have ht : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
    simpa only [Matrix.kroneckerMap_apply, ← Finset.sum_mul, ht, one_mul] using h

/-- A mediator permutation with a phase on each source column. -/
def mediatorMonomial (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) : CMatrix (Bus B) (Bus B) :=
  fun m j => if m = π j then φ j else 0

omit [Nonempty B] in
private theorem mediatorMonomial_conj_single
    (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) (i j : Bus B) :
    let V := mediatorMonomial π φ
    V * Matrix.single i j 1 * Vᴴ = Matrix.single (π i) (π j) (φ i * star (φ j)) := by
  dsimp only
  have h (m k : Bus B) :
      (mediatorMonomial π φ * (Matrix.single i j 1 : CMatrix (Bus B) (Bus B))) m k =
        if k = j then mediatorMonomial π φ m i else 0 := by
    by_cases hk : k = j
    · subst k
      simp [Matrix.mul_single_apply_same]
    · simp [Matrix.mul_single_apply_of_ne, hk]
  ext m k
  rw [Matrix.mul_apply]
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mediatorMonomial, Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases hm : m = π i
  · subst m
    by_cases hk : k = π j
    · subst k
      simp
    · simp [hk, Ne.symm hk]
  · simp [hm, Ne.symm hm]

/-- A matter-independent admitted monomial transports the phase graph.
The implication from an invisible input pair uses the terminal comparison. -/
theorem admitted_mediatorMonomial_preserves_phase_edges
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) (hφ : ∀ j, φ j ≠ 0)
    (hV : (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) :
    H (π i) (π j) = 0 ↔ H i j = 0 := by
  have hZero (π : Bus B ≃ Bus B) (φ : Bus B → ℂ)
      (hφ : ∀ j, φ j ≠ 0)
      (hV : (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ ∈ ctx.G)
      (i j : Bus B) (hij : i ≠ j) (hH : H i j = 0) : H (π i) (π j) = 0 := by
    let X : CMatrix (Bus B) (Bus B) := Matrix.single j i 1
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (hKern X).mpr
      refine ⟨fun k => ?_, by simp [X, Matrix.trace_mul_single, hH]⟩
      have hn : ¬(j = k ∧ i = k) := fun h => hij (h.2.trans h.1.symm)
      simp [X, hn]
    have hM := admitted_mediator_preserves_shadow ctx _ hV hX
    change InQuantumShadowKernel _ _ (mediatorMonomial π φ * Matrix.single j i 1 *
      (mediatorMonomial π φ)ᴴ) at hM
    rw [mediatorMonomial_conj_single] at hM
    have hz := ((hKern _).mp hM).2
    rw [Matrix.trace_mul_single] at hz
    exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (hφ j) (star_ne_zero.mpr (hφ i)))
  refine ⟨?_, hZero π φ hφ hV i j hij⟩
  intro h
  let ψ : Bus B → ℂ := fun k => star (φ (π.symm k))
  have hV' : (mediatorMonomial π φ)ᴴ = mediatorMonomial π.symm ψ := by
    ext k l
    have he : l = π k ↔ k = π.symm l := by rw [Equiv.eq_symm_apply, eq_comm]
    by_cases hk : k = π.symm l
    · simp [mediatorMonomial, ψ, Matrix.conjTranspose_apply, hk]
    · simp [mediatorMonomial, ψ, Matrix.conjTranspose_apply, he, hk]
  have ha := ctx.hG_adj _ hV
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hV'] at ha
  simpa only [Equiv.symm_apply_apply] using
    hZero π.symm ψ (fun k => star_ne_zero.mpr (hφ (π.symm k))) ha
      (π i) (π j) (π.injective.ne hij) h

open private incidence onWhole mul_incidence_apply incidence_mul_image from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

omit [Nonempty B] in
private theorem mediatorMonomial_incidence
    (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) (e : Qubit ↪ Bus B) :
    let W := (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ
    let D := Matrix.diagonal (fun pm : Whole Qubit => φ (e pm.2))
    W * incidence (onWhole e) = incidence (onWhole (e.trans π.toEmbedding)) * D := by
  dsimp only
  ext ⟨p,k⟩ ⟨q,j⟩
  rw [mul_incidence_apply, Matrix.mul_diagonal]
  by_cases hp : p = q <;> by_cases hk : k = π (e j) <;>
    simp [incidence, onWhole, Matrix.kroneckerMap_apply, mediatorMonomial, hp, hk]

omit [Nonempty B] in
private theorem edgeSwap_diagonal_conjugation (ξ : Qubit → ℂ) (η : Qubit → Qubit → ℂ) :
    let D := Matrix.diagonal (fun pm : Whole Qubit => ξ pm.2)
    D * localLiftA (phasedEdgeSwap η) * Dᴴ =
      localLiftA (phasedEdgeSwap (fun a m => ξ a * η a m * star (ξ m))) := by
  dsimp only
  rw [Matrix.diagonal_conjTranspose]
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply,
    HeadlineShadowGQFTExclusion.localLiftA_apply, phasedEdgeSwap]
  by_cases hb : b = d <;> by_cases ha : a = j <;> by_cases hi : i = c <;> simp [hb, ha, hi]

/-- An admitted matter-independent monomial moves a phased split along its
mediator permutation. The output phases include the two monomial column
phases at each input and output label of the swap. -/
theorem r3_mediatorMonomial_transports_phased_split
    (ctx : QuantumContext B) (π : Bus B ≃ Bus B) (φ : Bus B → ℂ)
    (hφ : ∀ k, φ k * star (φ k) = 1)
    (hW : (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ ∈ ctx.G)
    (e : Qubit ↪ Bus B) (S : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (hS : S ∈ ctx.G) (η : Qubit → Qubit → ℂ)
    (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η))) :
    let W := (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ
    let f := e.trans π.toEmbedding
    W * S * Wᴴ ∈ ctx.G ∧
      RestrictsToEdge f (W * S * Wᴴ)
        (localLiftA (phasedEdgeSwap (fun a m => φ (e a) * η a m * star (φ (e m))))) := by
  let W := (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ
  let f := e.trans π.toEmbedding
  let E := incidence (onWhole e)
  let F := incidence (onWhole f)
  let D := Matrix.diagonal (fun pm : Whole Qubit => φ (e pm.2))
  let A := localLiftA (phasedEdgeSwap η)
  have hWD : W * E = F * D := mediatorMonomial_incidence π φ e
  have hD : D * Dᴴ = 1 := by
    dsimp only [D]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    exact hφ (e p.2)
  have hAdj : Wᴴ * F = E * Dᴴ := by
    calc
      _ = Wᴴ * (F * D) * Dᴴ := by rw [Matrix.mul_assoc Wᴴ, Matrix.mul_assoc F, hD, Matrix.mul_one]
      _ = _ := by
        rw [← hWD, ← Matrix.mul_assoc Wᴴ W, (ctx.hG_unit _ hW).1, Matrix.one_mul]
  refine ⟨ctx.hG_mul _ (ctx.hG_mul _ hW _ hS) _ (ctx.hG_adj _ hW), ?_⟩
  change S * E = E * A at hSplit
  change (W * S * Wᴴ) * F = _
  rw [Matrix.mul_assoc (W * S), hAdj, ← Matrix.mul_assoc (W * S), Matrix.mul_assoc W S,
    hSplit, ← Matrix.mul_assoc W E, hWD, Matrix.mul_assoc F D, Matrix.mul_assoc F]
  exact congrArg (F * ·) (edgeSwap_diagonal_conjugation (fun i => φ (e i)) η)

/-- The excluded real rotation law applies at a moved edge with a
phase-symmetric restriction of the strict shadow. -/
theorem r3_moved_phased_split_excludes_real_edge_rotation
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ O : CMatrix Qubit Qubit, O ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ O 0 0 - O 1 1 = 0)
    (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) (hφ : ∀ k, φ k * star (φ k) = 1)
    (hW : (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ ∈ ctx.G)
    (e : Qubit ↪ Bus B) (hSym : H (π (e 0)) (π (e 1)) = H (π (e 1)) (π (e 0)))
    (S R : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hS : S ∈ ctx.G) (hR : R ∈ ctx.G)
    (η : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m * star (η a m) = 1)
    (c s : ℝ) (hSplit : RestrictsToEdge e S (localLiftA (phasedEdgeSwap η)))
    (hRot : RestrictsToEdge (e.trans π.toEmbedding) R
      (localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ realEdgeRotation c s))) :
    c = 0 ∨ s = 0 := by
  obtain ⟨hwS, hMove⟩ := r3_mediatorMonomial_transports_phased_split ctx π φ hφ hW e S hS η hSplit
  apply r3_phased_split_excludes_real_edge_rotation ctx H hKern hSlice (e.trans π.toEmbedding)
    hSym _ R hwS hR _ _ c s hMove hRot
  intro a m
  simp only [star_mul', star_star]
  calc
    _ = (φ (e a) * star (φ (e a))) * (η a m * star (η a m)) *
          (φ (e m) * star (φ (e m))) := by ring
    _ = 1 := by rw [hφ, hφ, hη, mul_one, mul_one]

/-- Two opposed splits remain incompatible when one is transported to the
other's phase-symmetric edge by an admitted matter-independent monomial. -/
theorem r3_moved_opposite_paired_edge_splits_impossible
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) (hφ : ∀ k, φ k * star (φ k) = 1)
    (hW : (1 : CMatrix Path Path) ⊗ₖ mediatorMonomial π φ ∈ ctx.G)
    (e : Qubit ↪ Bus B) (hSym : H (π (e 0)) (π (e 1)) = H (π (e 1)) (π (e 0)))
    (A F : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hA : A ∈ ctx.G) (hF : F ∈ ctx.G)
    (η ξ : Qubit → Qubit → ℂ) (hη : ∀ a m, η a m ≠ 0)
    (hξ : ∀ b m, ξ b m * star (ξ b m) = 1)
    (hAS : RestrictsToEdge e A (localLiftA (phasedEdgeSwap η)))
    (hFS : RestrictsToEdge (e.trans π.toEmbedding) F (localLiftB (phasedEdgeSwap ξ))) : False := by
  obtain ⟨hAdm,hMove⟩ := r3_mediatorMonomial_transports_phased_split ctx π φ hφ hW e A hA η hAS
  refine r3_opposite_paired_edge_splits_impossible ctx H hKern (e.trans π.toEmbedding) hSym
    _ F hAdm hF _ ξ (fun a m => ?_) hξ hMove hFS
  have hNZ (i : Bus B) : φ i ≠ 0 := left_ne_zero_of_mul (by rw [hφ]; exact one_ne_zero)
  exact mul_ne_zero (mul_ne_zero (hNZ _) (hη _ _)) (star_ne_zero.mpr (hNZ _))


open private siteA_ray_columns_of_diagonal_orbit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private structure RayColumns (H : CMatrix (Bus B) (Bus B)) (g : SiteGate B) where
  ray : CMatrix (Bus B) (Bus B)
  control : Bus B → CMatrix Qubit Qubit
  rayNorm : ∀ i, ∑ k, star (ray k i) * ray k i = 1
  rayShadow : ∀ i, InStrictB2LReal H (Matrix.vecMulVec (fun k => ray k i) (star (fun k => ray k i)))
  controlUnitary : ∀ i, (control i)ᴴ * control i = 1 ∧ control i * (control i)ᴴ = 1
  entry : ∀ a b m i, g (a,m) (b,i) = control i a b * ray m i

private noncomputable def rayColumnsOfInactive
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hOff : HasDiagonalMediatorOrbit g) :
    RayColumns H g := by
  choose u U hn hU hUL hUR hEntry using
    siteA_ray_columns_of_diagonal_orbit ctx H hH hDiag hNe hKern g hg hOff
  exact ⟨fun m i => u i m, U, hn, hU, fun i => ⟨hUL i, hUR i⟩, fun a b m i => hEntry i a m b⟩

omit [Nonempty B] in
private theorem RayColumns.overlap
    {H : CMatrix (Bus B) (Bus B)} {g : SiteGate B} (C : RayColumns H g)
    (i m n : Bus B) (hmn : m ≠ n) (hm : C.ray m i ≠ 0) (hn : C.ray n i ≠ 0) :
    H m n ≠ 0 := by
  obtain ⟨d,t,hEq⟩ := C.rayShadow i
  have he := congrFun (congrFun hEq m) n
  simp [Matrix.vecMulVec_apply, Matrix.diagonal_apply_ne _ hmn] at he
  intro hz
  rw [hz, mul_zero] at he
  exact mul_ne_zero hm (star_ne_zero.mpr hn) he

omit [Nonempty B] in
private theorem RayColumns.row_orthogonal
    {H : CMatrix (Bus B) (Bus B)} {g : SiteGate B} (C : RayColumns H g)
    (hUnit : g * gᴴ = 1) : C.ray * C.rayᴴ = 1 := by
  ext m n
  have h := congrFun (congrFun hUnit (0,m)) (0,n)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq, true_and] at h ⊢
  rw [Finset.sum_comm] at h
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hOne := congrFun (congrFun (C.controlUnitary i).2 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hOne
  simp only [C.entry, star_mul']
  calc
    _ = (∑ b, C.control i 0 b * star (C.control i 0 b)) *
          (C.ray m i * star (C.ray n i)) := by rw [hOne, one_mul]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring

omit [Nonempty B] in
private theorem RayColumns.adj_support
    {H : CMatrix (Bus B) (Bus B)} {g : SiteGate B} (C : RayColumns H g)
    (D : RayColumns H gᴴ) (i m : Bus B) (hm : C.ray m i ≠ 0) : D.ray i m ≠ 0 := by
  intro h
  have hZero (a b : Qubit) : g (a,m) (b,i) = 0 := by
    apply star_eq_zero.mp
    simpa [Matrix.conjTranspose_apply, h] using D.entry b a i m
  have hcz : C.control i = 0 := by
    ext a b
    exact (mul_eq_zero.mp ((C.entry a b m i).symm.trans (hZero a b))).resolve_right hm
  have he := (C.controlUnitary i).1
  simp [hcz] at he

omit [Nonempty B] in
private theorem RayColumns.monomial_column
    {H : CMatrix (Bus B) (Bus B)} {g : SiteGate B} (C : RayColumns H g)
    (i : Bus B) (h : ∀ m n, C.ray m i ≠ 0 → C.ray n i ≠ 0 → m = n) :
    ∃ m U, Uᴴ * U = (1 : CMatrix Qubit Qubit) ∧ U * Uᴴ = 1 ∧
      ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0 := by
  obtain ⟨m, hm⟩ : ∃ m, C.ray m i ≠ 0 := by
    by_contra! hn
    have he := C.rayNorm i
    simp [hn] at he
  have hz (n : Bus B) (hn : n ≠ m) : C.ray n i = 0 := by
    by_contra hne
    exact hn (h n m hne hm)
  have he := C.rayNorm i
  rw [Finset.sum_eq_single m] at he
  · refine ⟨m, C.ray m i • C.control i, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (C.ray m i), he,
        one_smul, (C.controlUnitary i).1]
    · rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        he, one_smul, (C.controlUnitary i).2]
    · intro a n b
      by_cases hn : n = m
      · subst n; simp [C.entry, mul_comm]
      · simp [C.entry, hn, hz n hn]
  · intro n _ hn
    simp [hz n hn]
  · simp

private structure UniformEdge (g : SiteGate B) (u v : Bus B) where
  control : CMatrix Qubit Qubit
  unitary : controlᴴ * control = 1 ∧ control * controlᴴ = 1
  mediator : CMatrix (Bus B) (Bus B)
  outside : ∀ i ∈ ({u,v} : Finset (Bus B)), ∀ m ∉ ({u,v} : Finset (Bus B)), mediator m i = 0
  cols : ∀ i ∈ ({u,v} : Finset (Bus B)), ∀ a b m, g (a,m) (b,i) = control a b * mediator m i

private structure MixingEdge (g : SiteGate B) (u v : Bus B) extends UniformEdge g u v where
  overlap : ∀ i ∈ ({u,v} : Finset (Bus B)), ∀ m ∈ ({u,v} : Finset (Bus B)), mediator m i ≠ 0

omit [Nonempty B] in
private theorem unique_edge_overlap
    {H : CMatrix (Bus B) (Bus B)} {u v : Bus B}
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    {g : SiteGate B} (C : RayColumns H g) (i m n : Bus B)
    (hne : m ≠ n) (hm : C.ray m i ≠ 0) (hn : C.ray n i ≠ 0) :
    (m = u ∧ n = v) ∨ (m = v ∧ n = u) :=
  hOnly m n (C.overlap i m n hne hm hn)

omit [Nonempty B] in
private theorem RayColumns.mono_or_mixingEdge
    {H : CMatrix (Bus B) (Bus B)} {u v : Bus B} (huv : u ≠ v)
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    {g : SiteGate B} (C : RayColumns H g) (D : RayColumns H gᴴ)
    (hUnit : g * gᴴ = 1) :
    IsR3SplitOrLocal g ∅ ∨ Nonempty (MixingEdge g u v) := by
  by_cases hMono : ∀ i m n, C.ray m i ≠ 0 → C.ray n i ≠ 0 → m = n
  · exact Or.inl ⟨fun i _ => C.monomial_column i (hMono i),
      fun i hi => (Set.notMem_empty i hi).elim⟩
  push_neg at hMono
  obtain ⟨k,m,n,hm,hn,hmn⟩ := hMono
  have hEdge (k m n : Bus B) (hne : m ≠ n) (hm : C.ray m k ≠ 0) (hn : C.ray n k ≠ 0) :
      C.ray u k ≠ 0 ∧ C.ray v k ≠ 0 := by
    rcases unique_edge_overlap hOnly C k m n hne hm hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hm,hn⟩
    · exact ⟨hn,hm⟩
  obtain ⟨hku,hkv⟩ := hEdge k m n hmn hm hn
  obtain ⟨l,hlk,hlu,hlv⟩ : ∃ l, l ≠ k ∧ C.ray u l ≠ 0 ∧ C.ray v l ≠ 0 := by
    by_contra! hnone
    have he := congrFun (congrFun (C.row_orthogonal hUnit) u) v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne huv] at he
    rw [Finset.sum_eq_single k] at he
    · exact mul_ne_zero hku (star_ne_zero.mpr hkv) he
    · intro l _ hlk
      by_cases h : C.ray u l = 0
      · rw [h, zero_mul]
      · rw [hnone l hlk h, star_zero, mul_zero]
    · simp
  have hkl : (k = u ∧ l = v) ∨ (k = v ∧ l = u) :=
    unique_edge_overlap hOnly D u k l hlk.symm (C.adj_support D k u hku) (C.adj_support D l u hlu)
  have hray (i m : Bus B) (hi : i ∈ ({u,v} : Finset (Bus B))) (hm : m ∈ ({u,v} : Finset (Bus B))) :
      C.ray m i ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hm
    rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hi with rfl | rfl <;> rcases hm with rfl | rfl <;> assumption
  let U := (D.control u)ᴴ
  let F : CMatrix (Bus B) (Bus B) := fun m i => star (D.ray i u) * (C.ray m i / C.ray u i)
  refine Or.inr ⟨⟨⟨U, ⟨?_, ?_⟩, F, ?_, ?_⟩, ?_⟩⟩
  · simpa [U] using (D.controlUnitary u).2
  · simpa [U] using (D.controlUnitary u).1
  · intro i hi m hm
    have hmu : m ≠ u := fun h => hm (by simp [h])
    have hr : C.ray m i = 0 := by
      by_contra hn
      rcases unique_edge_overlap hOnly C i m u hmu hn (hray i u hi (by simp)) with h | h
      · exact hmu h.1
      · exact hm (by simp [h.1])
    simp [F, hr]
  · intro i hi a b m
    have hEq := congrArg star (D.entry b a i u)
    simp only [Matrix.conjTranspose_apply, star_star, star_mul'] at hEq
    have hL : g (a,u) (b,i) = U a b * star (D.ray i u) := hEq
    rw [C.entry] at hL
    rw [C.entry]
    change _ = U a b * (star (D.ray i u) * (C.ray m i / C.ray u i))
    rw [← mul_assoc, ← hL]
    field_simp [hray i u hi (by simp)]
  · intro i hi m hm
    exact mul_ne_zero (star_ne_zero.mpr (C.adj_support D i u (hray i u hi (by simp))))
      (div_ne_zero (hray i m hi hm) (hray i u hi (by simp)))

private abbrev phasePair (u v : Bus B) : Finset (Bus B) := {u,v}

private abbrev siteSupport (S : Finset (Bus B)) : SiteGate B :=
  (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj S

omit [Nonempty B] in
private theorem UniformEdge.gate_on_support
    {g : SiteGate B} {u v : Bus B} (F : UniformEdge g u v) :
    g * siteSupport (phasePair u v) =
      (F.control ⊗ₖ F.mediator) * siteSupport (phasePair u v) := by
  simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal]
  ext ⟨a,m⟩ ⟨b,i⟩
  simp only [Matrix.mul_diagonal]
  by_cases hi : i ∈ phasePair u v
  · simpa [hi, Matrix.kroneckerMap_apply] using F.cols i hi a b m
  · simp [hi]

omit [Nonempty B] in
private theorem UniformEdge.supported
    {g : SiteGate B} {u v : Bus B} (F : UniformEdge g u v) :
    siteSupport (phasePair u v) * (g * siteSupport (phasePair u v)) = g * siteSupport (phasePair u v) := by
  rw [F.gate_on_support]
  simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal]
  ext ⟨a,m⟩ ⟨b,i⟩
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.kroneckerMap_apply]
  by_cases hi : i ∈ phasePair u v
  · by_cases hm : m ∈ phasePair u v
    · simp [hi, hm]
    · simp [hi, hm, F.outside i hi m hm]
  · simp [hi]

omit [Nonempty B] in
private theorem UniformEdge.mul
    {g k : SiteGate B} {u v : Bus B} (F : UniformEdge k u v) (G : UniformEdge g u v) :
    Nonempty (UniformEdge (k * g) u v) := by
  let P := siteSupport (phasePair u v)
  have hF : k * P = (F.control ⊗ₖ F.mediator) * P := F.gate_on_support
  have hG : g * P = (G.control ⊗ₖ G.mediator) * P := G.gate_on_support
  have hSup : P * (g * P) = g * P := G.supported
  let U := F.control * G.control
  let R := F.mediator * G.mediator
  have hProd : (k * g) * P = (U ⊗ₖ R) * P := by
    calc
      _ = (k * P) * (g * P) := by rw [Matrix.mul_assoc k P, hSup, Matrix.mul_assoc k g]
      _ = _ := by rw [hF, Matrix.mul_assoc, hSup, hG, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  have hL : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.controlᴴ F.control, F.unitary.1, Matrix.one_mul, G.unitary.1]
  refine ⟨⟨U, ⟨hL,mul_eq_one_comm.mp hL⟩, R, ?_, ?_⟩⟩
  · intro i hi m hm
    simp only [R, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ phasePair u v
    · rw [F.outside j hj m hm, zero_mul]
    · rw [G.outside i hi j hj, mul_zero]
  · intro i hi a b m
    simp only [P, siteSupport, mediatorSupportProj, siteSupport_diagonal] at hProd
    have h := congrFun (congrFun hProd (a,m)) (b,i)
    simp only [Matrix.mul_diagonal, Matrix.kroneckerMap_apply, hi, if_true, mul_one] at h
    exact h

omit [Nonempty B] in
private theorem MixingEdge.adjoint_not_monomial
    {g : SiteGate B} {u v : Bus B} (huv : u ≠ v) (F : MixingEdge g u v) :
    ¬ IsR3SplitOrLocal gᴴ ∅ := by
  intro h
  obtain ⟨m, _, _, _, hcol⟩ := h.1 u (Set.notMem_empty u)
  have hNo (i : Bus B) (hi : i ∈ phasePair u v) (him : i ≠ m) : False := by
    have hZ : F.control = 0 := by
      ext a b
      have h := hcol b i a
      simp only [Matrix.conjTranspose_apply, if_neg him, star_eq_zero] at h
      rw [F.cols i hi] at h
      exact (mul_eq_zero.mp h).resolve_right (F.overlap i hi u (by simp))
    have h := F.unitary.1
    simp [hZ] at h
  by_cases hu : u = m
  · exact hNo v (by simp) (hu ▸ huv.symm)
  · exact hNo u (by simp) hu

open private monomial_columns_of_empty_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

omit [Nonempty B] in
private theorem mixing_mul_monomial_not_monomial
    {g k : SiteGate B} {u v : Bus B} (huv : u ≠ v)
    (F : MixingEdge k u v) (hg : gᴴ * g = 1) (hMono : IsR3SplitOrLocal g ∅) :
    ¬ IsR3SplitOrLocal (k * g) ∅ := by
  obtain ⟨π,U,hU,hg⟩ := monomial_columns_of_empty_split g hg hMono
  intro h
  let i := π.symm u
  obtain ⟨m, _, _, _, hcol⟩ := h.1 i (Set.notMem_empty i)
  have hEntry (a b : Qubit) (n : Bus B) :
      (k * g) (a,n) (b,i) = (F.control * U i) a b * F.mediator n u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hg, (show π i = u from π.apply_symm_apply u), mul_ite]
    simp only [mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp_rw [F.cols u (by simp : u ∈ phasePair u v)]
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hNZ : F.control * U i ≠ 0 := by
    intro h
    have hz := congrArg (fun A => F.controlᴴ * A) h
    change F.controlᴴ * (F.control * U i) = F.controlᴴ * 0 at hz
    rw [← Matrix.mul_assoc, F.unitary.1, Matrix.one_mul, Matrix.mul_zero] at hz
    have he := hU i
    simp [hz] at he
  have hTest (n : Bus B) (hn : n ∈ phasePair u v) (hnm : n ≠ m) : False := by
    apply hNZ
    ext a b
    have he := hcol a n b
    rw [hEntry, if_neg hnm] at he
    exact (mul_eq_zero.mp he).resolve_right (F.overlap u (by simp) n hn)
  by_cases hu : u = m
  · exact hTest v (by simp) (hu ▸ huv.symm)
  · exact hTest u (by simp) hu

private theorem inactive_gate_classification
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (u v : Bus B) (huv : u ≠ v)
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hOff : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    IsR3SplitOrLocal g ∅ ∨ Nonempty (MixingEdge g u v) := by
  have ha : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  exact RayColumns.mono_or_mixingEdge huv hOnly
    (rayColumnsOfInactive ctx H hH hDiag hNe hKern g hg (hOff g hg))
    (rayColumnsOfInactive ctx H hH hDiag hNe hKern gᴴ ha (hOff gᴴ ha))
    (mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1))

private theorem uniform_edge_of_same_site_mixer
    (ctx : QuantumContext B) (u v : Bus B) (huv : u ≠ v)
    (hClass : ∀ g, localLiftA g ∈ ctx.G → IsR3SplitOrLocal g ∅ ∨ Nonempty (MixingEdge g u v))
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (K : MixingEdge k u v)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    Nonempty (UniformEdge g u v) := by
  rcases hClass g hg with hMono | ⟨hMix⟩
  · have ha : localLiftA kᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hk
    have hp : localLiftA (k * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hk _ hg
    obtain ⟨KA⟩ := (hClass kᴴ ha).resolve_left (K.adjoint_not_monomial huv)
    obtain ⟨KG⟩ := (hClass (k * g) hp).resolve_left
      (mixing_mul_monomial_not_monomial huv K (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) hMono)
    have h := KA.toUniformEdge.mul KG.toUniformEdge
    rwa [← Matrix.mul_assoc, localLiftA_unitary_left k (ctx.hG_unit _ hk).1, Matrix.one_mul] at h
  · obtain ⟨F⟩ := hMix
    exact ⟨F.toUniformEdge⟩

private abbrev PreservesSiteSupport (g : SiteGate B) (S : Finset (Bus B)) : Prop :=
  siteSupport S * (g * siteSupport S) = g * siteSupport S

omit [Nonempty B] in
private theorem preservesSiteSupport_of_columns
    (g : SiteGate B) (S : Finset (Bus B))
    (h : ∀ i ∈ S, ∀ m ∉ S, ∀ a b, g (a,m) (b,i) = 0) : PreservesSiteSupport g S := by
  simp only [PreservesSiteSupport, siteSupport, mediatorSupportProj, siteSupport_diagonal]
  ext ⟨a,m⟩ ⟨b,i⟩
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i ∈ S
  · by_cases hm : m ∈ S
    · simp [hi,hm]
    · simp [hi,hm,h i hi m hm a b]
  · simp [hi]

omit [Nonempty B] in
private theorem PreservesSiteSupport.zero
    {g : SiteGate B} {S : Finset (Bus B)} (h : PreservesSiteSupport g S)
    (i m : Bus B) (hi : i ∈ S) (hm : m ∉ S) (a b : Qubit) :
    g (a,m) (b,i) = 0 := by
  simp only [PreservesSiteSupport, siteSupport, mediatorSupportProj, siteSupport_diagonal] at h
  have he := congrFun (congrFun h (a,m)) (b,i)
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hm, if_false, if_true,
    zero_mul, mul_one, eq_comm] using he

omit [Nonempty B] in
private theorem inactive_column_outside_edge
    {H : CMatrix (Bus B) (Bus B)} {g : SiteGate B} {u v : Bus B}
    (C : RayColumns H g) (hPres : PreservesSiteSupport gᴴ (phasePair u v))
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (i : Bus B) (hi : i ∉ phasePair u v) :
    ∃ m ∉ phasePair u v, ∃ U, Uᴴ * U = (1 : CMatrix Qubit Qubit) ∧
      ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0 := by
  have hZero (m : Bus B) (hm : m ∈ phasePair u v) (a b : Qubit) :
      g (a,m) (b,i) = 0 := by
    have h := hPres.zero m i hm hi b a
    exact star_eq_zero.mp h
  have hRay (m : Bus B) (hm : m ∈ phasePair u v) : C.ray m i = 0 := by
    by_contra h
    have hU : C.control i = 0 := by
      ext a b
      have hz := hZero m hm a b
      rw [C.entry] at hz
      exact (mul_eq_zero.mp hz).resolve_right h
    have h' := (C.controlUnitary i).1
    simp [hU] at h'
  have hMono (m n : Bus B) (hm : C.ray m i ≠ 0) (hn : C.ray n i ≠ 0) : m = n := by
    by_contra hne
    rcases unique_edge_overlap hOnly C i m n hne hm hn with h | h <;>
      exact hm (hRay m (by simp [h.1]))
  obtain ⟨m,U,hU,_,hForm⟩ := C.monomial_column i hMono
  refine ⟨m, ?_, U, hU, hForm⟩
  intro hm
  have hU0 : U = 0 := by
    ext a b
    simpa [hForm] using hZero m hm a b
  simp [hU0] at hU

open private swap_kernel liftA_mem_swap_iff swapped_word_ppt mem_swapped_word
  wholeSupportProj_diag wholeSupportProj localLiftA_support from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private theorem opposite_monomial_preserves_single_edge
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (h01 : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (h10 : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (u v : Bus B) (huv : u ≠ v)
    (hOnly : ∀ i j, H i j ≠0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (K : MixingEdge k u v)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (hMono : IsR3SplitOrLocal g ∅) :
    PreservesSiteSupport g (phasePair u v) := by
  have hgl := localLiftA_unitary_left g (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx g).mpr hg)).1
  obtain ⟨π,U,hU,hgForm⟩ := monomial_columns_of_empty_split g hgl hMono
  let α := fun m => K.mediator m u
  let β := fun m => K.mediator m v
  have hMK (i : Bus B) (hi : i ∈ phasePair u v) (m : Bus B) :
      mediatorEntry (localLiftA k) m i =
        K.mediator m i • (K.control ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : b = d <;>
      simp [mediatorEntry, HeadlineShadowGQFTExclusion.localLiftA_apply,
        K.cols i hi, Matrix.kroneckerMap_apply, h, mul_comm]
  have hMG (m i : Bus B) : mediatorEntry (localLiftB g) m i =
      if m = π i then (1 : CMatrix Qubit Qubit) ⊗ₖ U i else 0 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = c <;> by_cases hm : m = π i <;>
      simp [mediatorEntry, HeadlineShadowGQFTExclusion.localLiftB_apply, hgForm,
        Matrix.kroneckerMap_apply, h, hm]
  have he := r3_monomial_arrival_preserves_mixed_edge ctx H hKern h01 h10 u v huv
    K.control K.unitary.1 α β (fun m hm hn => K.outside u (by simp) m (by simp [hm, hn]))
    (mul_ne_zero (K.overlap u (by simp) u (by simp)) (star_ne_zero.mpr (K.overlap v (by simp) u (by simp))))
    (localLiftA k) hk (hMK u (by simp)) (hMK v (by simp)) (localLiftB g) hg π U hU hMG
  have hPair : ∀ i ∈ phasePair u v, π i ∈ phasePair u v := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> rcases hOnly _ _ he with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
    · exact Or.inl h.1
    · exact Or.inr h.1
  apply preservesSiteSupport_of_columns
  intro i hi m hm a b
  exact (hgForm a m b i).trans (if_neg (fun h : m = π i => hm (h.symm ▸ hPair i hi)))

omit [Nonempty B] in
private theorem siteB_route_inactive_supported
    (word : List (LocalLetter B)) (u v : Bus B)
    (hA : ∀ g, LocalLetter.siteA g ∈ word → PreservesSiteSupport g (phasePair u v))
    (hB : ∀ g, LocalLetter.siteB g ∈ word → Nonempty (UniformEdge g u v)) :
    SiteBFactorRoute word (phasePair u v) := by
  let E := phasePair u v
  induction word with
  | nil => exact SiteBFactorRoute.nil E
  | cons l w ih =>
    have ht := ih (fun g hg => hA g (List.mem_cons_of_mem _ hg)) (fun g hg => hB g (List.mem_cons_of_mem _ hg))
    cases l with
    | siteA g =>
      have h := hA g (by simp)
      apply SiteBFactorRoute.siteA g w E E _ ht
      have e := congrArg localLiftA h
      simpa only [← HeadlineShadowGQFTExclusion.localLiftA_mul, ← localLiftA_support] using e
    | siteB g =>
      obtain ⟨F⟩ := hB g (by simp)
      apply SiteBFactorRoute.siteB g w E E F.control F.mediator _ _ ht
      · have e := congrArg localLiftB F.supported
        simpa only [← HeadlineShadowGQFTExclusion.localLiftB_mul, siteSupport,
          localLiftB_kronecker, Matrix.one_kronecker_one] using e
      · have e := congrArg localLiftB F.gate_on_support
        simpa only [← HeadlineShadowGQFTExclusion.localLiftB_mul, siteSupport,
          localLiftB_kronecker, Matrix.one_kronecker_one] using e

omit [Nonempty B] in
private theorem siteB_route_singletons
    (word : List (LocalLetter B)) (good : Bus B → Prop)
    (hA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, good i →
      ∃ m, good m ∧ ∃ U : CMatrix Qubit Qubit,
        ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0)
    (hB : ∀ g, LocalLetter.siteB g ∈ word → ∀ i, good i →
      ∃ m, good m ∧ ∃ U : CMatrix Qubit Qubit,
        ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0)
    (i : Bus B) (hi : good i) :
    SiteBFactorRoute word {i} := by
  induction word generalizing i with
  | nil => exact SiteBFactorRoute.nil {i}
  | cons l w ih =>
    have ht (m : Bus B) (hm : good m) : SiteBFactorRoute w {m} :=
      ih (fun g hg => hA g (List.mem_cons_of_mem _ hg)) (fun g hg => hB g (List.mem_cons_of_mem _ hg)) m hm
    cases l with
    | siteA g =>
      obtain ⟨m,hm,U,hg⟩ := hA g (by simp) i hi
      apply SiteBFactorRoute.siteA g w {i} {m} _ (ht m hm)
      rw [wholeSupportProj_diag, wholeSupportProj_diag]
      ext ⟨⟨a,b⟩,n⟩ ⟨⟨c,d⟩,j⟩
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mem_singleton]
      by_cases hj : j = i
      · subst j
        by_cases hn : n = m <;> simp [hn, HeadlineShadowGQFTExclusion.localLiftA_apply, hg]
      · simp [hj]
    | siteB g =>
      obtain ⟨m,hm,U,hg⟩ := hB g (by simp) i hi
      apply SiteBFactorRoute.siteB_of_uniform_columns g w {i} {m} (fun _ => m) (fun _ => 1)
        U (by simp) _ (ht m hm)
      intro j hj n a b
      obtain rfl := Finset.mem_singleton.mp hj
      simpa using hg a n b

private theorem one_edge_inactive_ppt_of_siteB_mixer
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (u v : Bus B) (huv : u ≠ v) (he : H u v ≠ 0)
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (h01 : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (h10 : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (hOffA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (hOffB : ∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (k : SiteGate B) (hk : localLiftB k ∈ ctx.G) (K : MixingEdge k u v)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hKsw := fun X => (swap_kernel ctx X).trans (hKern X)
  have hOffB' : ∀ g, localLiftA g ∈ ctx.swap.G → HasDiagonalMediatorOrbit g :=
    fun g hg => hOffB g ((liftA_mem_swap_iff ctx g).mp hg)
  have hClassA := inactive_gate_classification ctx H hH hDiag hNe hKern u v huv hOnly hOffA
  have hClassB := inactive_gate_classification ctx.swap H hH hDiag hNe hKsw u v huv hOnly hOffB'
  have hUniformB (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) : Nonempty (UniformEdge g u v) :=
    uniform_edge_of_same_site_mixer ctx.swap u v huv hClassB k ((liftA_mem_swap_iff ctx k).mpr hk)
      K g ((liftA_mem_swap_iff ctx g).mpr hg)
  have hPresB (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) : PreservesSiteSupport g (phasePair u v) := by
    obtain ⟨F⟩ := hUniformB g hg
    exact F.supported
  have hPresA (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) : PreservesSiteSupport g (phasePair u v) := by
    rcases hClassA g hg with hgM | ⟨F⟩
    · have hs : ctx.swap.swap = ctx := by cases ctx; rfl
      have hg' : localLiftB g ∈ ctx.swap.G := by
        apply (liftA_mem_swap_iff ctx.swap g).mp
        simpa only [hs] using hg
      exact opposite_monomial_preserves_single_edge ctx.swap H hKsw
        (by simpa only [hs] using h01) (by simpa only [hs] using h10) u v huv hOnly
        k ((liftA_mem_swap_iff ctx k).mpr hk) K g hg' hgM
    · obtain ⟨G⟩ := F
      exact G.toUniformEdge.supported
  have hEdgeRoute : SiteBFactorRoute word (phasePair u v) :=
    siteB_route_inactive_supported word u v
      (fun g hg => hPresA g (hWord _ hg)) (fun g hg => hUniformB g (hWord _ hg))
  have hOutsideA (g : SiteGate B) (hg : LocalLetter.siteA g ∈ word)
      (i : Bus B) (hi : i ∉ phasePair u v) :
      ∃ m ∉ phasePair u v, ∃ U : CMatrix Qubit Qubit,
        ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0 := by
    have hga : localLiftA g ∈ ctx.G := hWord _ hg
    have ha : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hga
    obtain ⟨m,hm,U,_,hForm⟩ := inactive_column_outside_edge
      (rayColumnsOfInactive ctx H hH hDiag hNe hKern g hga (hOffA g hga)) (hPresA gᴴ ha) hOnly i hi
    exact ⟨m,hm,U,hForm⟩
  have hOutsideB (g : SiteGate B) (hg : LocalLetter.siteB g ∈ word)
      (i : Bus B) (hi : i ∉ phasePair u v) :
      ∃ m ∉ phasePair u v, ∃ U : CMatrix Qubit Qubit,
        ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0 := by
    have hgb : localLiftB g ∈ ctx.G := hWord _ hg
    have ha : localLiftB gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
      exact ctx.hG_adj _ hgb
    obtain ⟨m,hm,U,_,hForm⟩ := inactive_column_outside_edge
      (rayColumnsOfInactive ctx.swap H hH hDiag hNe hKsw g
        ((liftA_mem_swap_iff ctx g).mpr hgb) (hOffB g hgb)) (hPresB gᴴ ha) hOnly i hi
    exact ⟨m,hm,U,hForm⟩
  apply r3_le2_full_word_ppt_of_factor_and_split_routes ctx H hH hDiag hNe hKern word hWord _ ρ hρ
  intro c
  left
  rcases small_component_vertices H hH c (hLe2 c) with ⟨i,hi⟩ | ⟨i,j,_,he',hs⟩
  · rw [hi]
    apply siteB_route_singletons word (fun k => k ∉ phasePair u v) hOutsideA hOutsideB i
    intro h
    have huv' : compOf H hH u = compOf H hH v :=
      (compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨huv,he⟩)
    have hi' : compOf H hH i = c := (Finset.mem_filter.mp (show i ∈ compSet H hH c by simp [hi])).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · have hv' : v ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'.symm.trans hi'⟩
      exact huv.symm (by simpa [hi] using hv')
    · have hu' : u ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'.trans hi'⟩
      exact huv (by simpa [hi] using hu')
  · rcases hOnly _ _ he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [hs] using hEdgeRoute
    · simpa only [hs, Finset.pair_comm] using hEdgeRoute

private theorem one_edge_inactive_ppt
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (u v : Bus B) (huv : u ≠ v) (he : H u v ≠ 0)
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (h01A : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (h10A : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (h01B : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (h10B : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hOffA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (hOffB : ∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hKsw := fun X => (swap_kernel ctx X).trans (hKern X)
  have hA : ∀ g, localLiftA g ∈ ctx.swap.G → HasDiagonalMediatorOrbit g :=
    fun g hg => hOffB g ((liftA_mem_swap_iff ctx g).mp hg)
  have hB : ∀ g, localLiftB g ∈ ctx.swap.G → HasDiagonalMediatorOrbit g := by
    have hs : ctx.swap.swap = ctx := by cases ctx; rfl
    intro g hg
    apply hOffA g
    simpa only [hs] using (liftA_mem_swap_iff ctx.swap g).mpr hg
  by_cases hMixB : ∃ k, localLiftB k ∈ ctx.G ∧ Nonempty (MixingEdge k u v)
  · obtain ⟨k,hk,⟨K⟩⟩ := hMixB
    exact one_edge_inactive_ppt_of_siteB_mixer ctx H hH hDiag hNe hKern hLe2 u v huv he hOnly
      h01A h10A hOffA hOffB k hk K word hWord ρ hρ
  by_cases hMixA : ∃ k, localLiftA k ∈ ctx.G ∧ Nonempty (MixingEdge k u v)
  · obtain ⟨k,hk,⟨K⟩⟩ := hMixA
    have hs : ctx.swap.swap = ctx := by cases ctx; rfl
    have hk' : localLiftB k ∈ ctx.swap.G := (liftA_mem_swap_iff ctx.swap k).mp (by simpa only [hs] using hk)
    apply swapped_word_ppt ctx word
    exact one_edge_inactive_ppt_of_siteB_mixer ctx.swap H hH hDiag hNe hKsw hLe2 u v huv he hOnly
      h01B h10B hA hB k hk' K _ (mem_swapped_word ctx word hWord) ρ hρ
  apply r3_3B_I_full_word_ppt ctx word hWord _ _ ρ hρ
  · intro g hg
    exact (inactive_gate_classification ctx H hH hDiag hNe hKern u v huv hOnly
      hOffA g (hWord _ hg)).resolve_right fun h => hMixA ⟨g,hWord _ hg,h⟩
  · intro g hg
    exact (inactive_gate_classification ctx.swap H hH hDiag hNe hKsw u v huv hOnly hA g
      ((liftA_mem_swap_iff ctx g).mpr (hWord _ hg))).resolve_right fun h => hMixB ⟨g,hWord _ hg,h⟩

/-- On any finite matching, both diagonal-orbit one-site alphabets give
arbitrary-depth PPT. The single-edge branch allows genuine mediator
mixing and uses closure of the entire admitted one-site alphabets. -/
theorem r3_le2_full_word_ppt_of_inactive_sites
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (h01A : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (h10A : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (h01B : Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (h10B : Matrix.single 1 0 1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hOffA : ∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (hOffB : ∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨u,v,he⟩ : ∃ u v, H u v ≠ 0 := by
    by_contra! hz
    exact hNe (Matrix.ext hz)
  have huv : u ≠ v := fun h => he (h ▸ hDiag u)
  by_cases hTwo : ∃ i j, H i j ≠ 0 ∧ compOf H hH u ≠ compOf H hH i
  · obtain ⟨i,j,he',hc⟩ := hTwo
    apply r3_le2_diagonal_orbit_word_ppt_of_two_edges ctx H hH hDiag hKern u v i j he he' hc
      word hWord _ ρ hρ
    intro l hl
    cases l with
    | siteA g => exact hOffA g (hWord _ hl)
    | siteB g => exact hOffB g (hWord _ hl)
  have hComp (i j : Bus B) (hij : H i j ≠ 0) : compOf H hH i = compOf H hH j :=
    (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨fun h => hij (h ▸ hDiag i), hij⟩)
  let c := compOf H hH u
  have hv : compOf H hH v = c := (hComp u v he).symm
  have hSet : phasePair u v = compSet H hH c := by
    apply Finset.eq_of_subset_of_card_le _ (by simpa [Finset.card_pair huv] using hLe2 c)
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [compSet, c]
    · simp [compSet, hv]
  have hOnly (i j : Bus B) (hij : H i j ≠ 0) :
      (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    have hi : compOf H hH i = c := by
      by_contra h
      exact hTwo ⟨i,j,hij,fun hci => h hci.symm⟩
    have hj : compOf H hH j = c := (hComp i j hij).symm.trans hi
    have hm (k : Bus B) (hk : compOf H hH k = c) : k = u ∨ k = v := by
      have h : k ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      simpa only [← hSet, Finset.mem_insert, Finset.mem_singleton] using h
    rcases hm i hi with rfl | rfl <;> rcases hm j hj with rfl | rfl
    · exact (hij (hDiag _)).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (hij (hDiag _)).elim
  exact one_edge_inactive_ppt ctx H hH hDiag hNe hKern hLe2 u v huv he hOnly
    h01A h10A h01B h10B hOffA hOffB word hWord ρ hρ

omit [Nonempty B] in
private theorem moveSupport_of_monomial
    (g : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ i, U i * (U i)ᴴ = 1)
    (hForm : ∀ a m b i, g (a,m) (b,i) = if m = π i then U i a b else 0)
    (i : Bus B) : g * siteSupport {i} * gᴴ = siteSupport {π i} := by
  simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal]
  ext ⟨a,m⟩ ⟨b,n⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_diagonal, Finset.mem_singleton, Matrix.conjTranspose_apply,
    mul_ite, mul_zero, zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hForm]
  by_cases hm : m = π i <;> by_cases hn : n = π i
  · subst m; subst n
    simpa only [if_true, Matrix.diagonal_apply, Prod.mk.injEq, and_true, eq_self,
      Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_one] using
      congrFun (congrFun (hU i) a) b
  · simp [hm, hn, Ne.symm hn]
  · simp [hm, hn]
  · simp [hm, hn, Matrix.diagonal_apply]

omit [Nonempty B] in
private theorem diagonalOrbit_of_moves_singletons
    (g : SiteGate B) (hg : g * gᴴ = 1)
    (hMove : ∀ i : Bus B, ∃ j : Bus B, g * siteSupport {i} * gᴴ = siteSupport {j}) :
    HasDiagonalMediatorOrbit g := by
  intro O a b i j hij
  obtain ⟨m, h⟩ := hMove i
  let K := O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hTarget : siteSupport {m} * K = K * siteSupport {m} := by
    simp only [siteSupport, K, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hgl := mul_eq_one_comm.mp hg
  have hComm : siteSupport {i} * (gᴴ * K * g) = (gᴴ * K * g) * siteSupport {i} := by
    have hSrc : gᴴ * siteSupport {m} * g = siteSupport {i} := by
      rw [← h]
      simp only [Matrix.mul_assoc, hgl, Matrix.mul_one]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
    calc
      _ = gᴴ * (siteSupport {m} * K) * g := by
        rw [← hSrc]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hg, Matrix.one_mul]
      _ = gᴴ * (K * siteSupport {m}) * g := by rw [hTarget]
      _ = _ := by rw [← hSrc]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g gᴴ, hg, Matrix.one_mul]
  simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal] at hComm
  have he := congrFun (congrFun hComm (a,i)) (b,j)
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hij] using he

omit [Nonempty B] in
private theorem eq_of_equal_site_conjugates (g : SiteGate B) (hg : gᴴ * g = 1)
    {P Q : SiteGate B} (h : g * P * gᴴ = g * Q * gᴴ) : P = Q := by
  have he := congrArg (fun A => gᴴ * A * g) h
  simp only [Matrix.mul_assoc, hg, Matrix.mul_one] at he
  rwa [← Matrix.mul_assoc gᴴ g P, ← Matrix.mul_assoc gᴴ g Q, hg, Matrix.one_mul,
    Matrix.one_mul] at he

omit [Nonempty B] in
private theorem support_injective (g : SiteGate B) (hg : gᴴ * g = 1)
    {S T : Finset (Bus B)} (h : g * siteSupport S * gᴴ = g * siteSupport T * gᴴ) : S = T := by
  have hm := kron_one_left_injective (eq_of_equal_site_conjugates g hg h)
  ext i
  have hi := congrFun (congrFun hm i) i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [mediatorSupportProj]

omit [Nonempty B] in
private theorem three_edges_have_two
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hEdges : 2 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card) :
    ∃ i j k l : Bus B, H i j ≠ 0 ∧ H k l ≠ 0 ∧ compOf H hH i ≠ compOf H hH k := by
  obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp (show 1 < _ from hEdges)
  have h2 (c : GraphComp H hH) (hc : (compSet H hH c).card = 2) :
      ∃ i j, compOf H hH i = c ∧ H i j ≠ 0 := by
    rcases small_component_vertices H hH c (le_of_eq hc) with ⟨i,hi⟩ | ⟨i,j,_,hj,hi⟩
    · rw [hi, Finset.card_singleton] at hc
      omega
    · exact ⟨i,j,(Finset.mem_filter.mp (show i ∈ compSet H hH c by simp [hi])).2,hj⟩
  obtain ⟨i,j,hi,hij⟩ := h2 c (Finset.mem_filter.mp hc).2
  obtain ⟨k,l,hk,hkl⟩ := h2 d (Finset.mem_filter.mp hd).2
  exact ⟨i,j,k,l,hij,hkl,fun h => hcd (hi.symm.trans (h.trans hk))⟩

open private siteA_monomial_of_two_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private theorem tilted_edge_bijection_of_active_alphabet
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    let Edge := {c : GraphComp H hH // (compSet H hH c).card = 2}
    ∃ π : Edge ≃ Edge, ∀ c : Edge,
      g * siteSupport (compSet H hH c.1) * gᴴ = siteSupport (compSet H hH (π c).1) := by
  let Edge := {c : GraphComp H hH // (compSet H hH c).card = 2}
  have hPromote (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G)
      (h : ∀ c : Edge, ∃ d : Edge,
        g₀ * siteSupport (compSet H hH c.1) * g₀ᴴ = siteSupport (compSet H hH d.1)) :
      ∃ π : Edge ≃ Edge, ∀ c : Edge,
        g₀ * siteSupport (compSet H hH c.1) * g₀ᴴ = siteSupport (compSet H hH (π c).1) := by
    choose p hp using h
    have hinj : Function.Injective p := by
      intro c d hpd
      apply Subtype.ext
      have hSame : siteSupport (compSet H hH (p c).1) = siteSupport (compSet H hH (p d).1) := by
        rw [hpd]
      have hEq := (hp c).trans (hSame.trans (hp d).symm)
      have hSet := support_injective g₀ (localLiftA_unitary_left g₀ (ctx.hG_unit _ hg₀).1) hEq
      obtain ⟨i,hi⟩ : ∃ i, i ∈ compSet H hH c.1 := Finset.card_pos.mp (by rw [c.2]; decide)
      have hd : i ∈ compSet H hH d.1 := hSet ▸ hi
      exact ((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hd).2
    exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), hp⟩
  have hActive (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (ha : ¬ HasDiagonalMediatorOrbit g₀) :
      ∃ π : Edge ≃ Edge, ∀ c : Edge,
        g₀ * siteSupport (compSet H hH c.1) * g₀ᴴ = siteSupport (compSet H hH (π c).1) := by
    apply hPromote g₀ hg₀
    intro c
    obtain ⟨d,hd,h⟩ := r3_tilted_active_edge_destination ctx H hH hDiag hNe hKern hLe2
      hCount lam hlo hhi hSlice g₀ hg₀ ha c.1 c.2
    exact ⟨⟨d,hd⟩,h⟩
  by_cases hga : HasDiagonalMediatorOrbit g
  · obtain ⟨i,j,m,n,hij,hmn,hc⟩ := three_edges_have_two H hH (by omega)
    have hMono (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (h : HasDiagonalMediatorOrbit g₀) :
        IsR3SplitOrLocal g₀ ∅ :=
      siteA_monomial_of_two_edges ctx H hH hDiag hNe hKern i j m n hij hmn hc g₀ hg₀ h
    have hProd : localLiftA (k * g) ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hk _ hg
    have hU := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have hKU := localLiftA_unitary_left k (ctx.hG_unit _ hk).1
    have hProdU := localLiftA_unitary_left (k*g) (ctx.hG_unit _ hProd).1
    have hProdAct : ¬ HasDiagonalMediatorOrbit (k * g) := by
      intro hOff
      obtain ⟨σ,V,hV,hF⟩ := monomial_columns_of_empty_split g hU (hMono g hg hga)
      obtain ⟨τ,W,hW,hG⟩ := monomial_columns_of_empty_split (k*g) hProdU
        (hMono (k*g) hProd hOff)
      apply hAct (diagonalOrbit_of_moves_singletons k (mul_eq_one_comm.mp hKU) ?_)
      intro r
      let s := σ.symm r
      have hh : σ s = r := σ.apply_symm_apply r
      refine ⟨τ s, ?_⟩
      rw [← hh, ← moveSupport_of_monomial g σ V (fun i => mul_eq_one_comm.mp (hV i)) hF s]
      have e := moveSupport_of_monomial (k*g) τ W (fun i => mul_eq_one_comm.mp (hW i)) hG s
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using e
    obtain ⟨π,hπ⟩ := hActive k hk hAct
    obtain ⟨τ,hτ⟩ := hActive (k*g) hProd hProdAct
    refine ⟨τ.trans π.symm, ?_⟩
    intro c
    apply eq_of_equal_site_conjugates k hKU
    change k * (g * siteSupport (compSet H hH c.1) * gᴴ) * kᴴ =
      k * siteSupport (compSet H hH (π.symm (τ c)).1) * kᴴ
    rw [hπ, π.apply_symm_apply]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hτ c
  · exact hActive g hg hga

omit [Nonempty B] in
private theorem siteSupport_inter (S T : Finset (Bus B)) :
    siteSupport S * siteSupport T = siteSupport (S ∩ T) := by
  simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases hs : p.2 ∈ S <;> by_cases ht : p.2 ∈ T <;> simp [hs,ht]

private theorem isolated_support_of_tilted_active_alphabet
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    let good := fun i => compSet H hH (compOf H hH i) = {i}
    ∀ i, good i → ∃ m, good m ∧ g * siteSupport {i} * gᴴ = siteSupport {m} := by
  dsimp only
  intro i hi
  have hgi := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  have hCut : ∀ a b, (a ∈ ({i} : Finset (Bus B)) ↔ b ∈ ({i} : Finset (Bus B))) ∨ H a b = 0 := by
    rw [← hi]
    exact cut_of_component hH (compOf H hH i)
  obtain ⟨T,hT,hMove⟩ := r3_pure_choi_coordinate_destination ctx H hH hDiag hNe
    hKern hLe2 g hg hPC {i} hCut (by rw [Finset.card_singleton]; omega)
  have ht : T.card = 1 := hT.trans (Finset.card_singleton i)
  obtain ⟨m,rfl⟩ := Finset.card_eq_one.mp ht
  change g * siteSupport {i} * gᴴ = siteSupport {m} at hMove
  have hImage : compSet H hH (compOf H hH m) = {m} := by
    let d := compOf H hH m
    have hm : m ∈ compSet H hH d := by simp [compSet, d]
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · simpa using hm
    have hlt : (compSet H hH d).card ≠ 2 := by
      intro hd
      obtain ⟨π,hπ⟩ := tilted_edge_bijection_of_active_alphabet ctx H hH hDiag hNe hKern hLe2
        hCount lam hlo hhi hSlice k hk hAct g hg
      let d' : {c : GraphComp H hH // (compSet H hH c).card = 2} := ⟨d,hd⟩
      let c := π.symm d'
      have hC := hπ c
      rw [show π c = d' from π.apply_symm_apply d'] at hC
      have hni : i ∉ compSet H hH c.1 := by
        intro ha
        have he : compOf H hH i = c.1 := (Finset.mem_filter.mp ha).2
        have hTwo := c.2
        rw [← he, hi, Finset.card_singleton] at hTwo
        omega
      have hInter : ({i} : Finset (Bus B)) ∩ compSet H hH c.1 = ∅ := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hz⟩
        exact hni hz
      have hInter' : ({m} : Finset (Bus B)) ∩ compSet H hH d = {m} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro rfl
          exact ⟨rfl, hm⟩
      have hzero : siteSupport (∅ : Finset (Bus B)) = 0 := by simp [siteSupport, mediatorSupportProj]
      have he : siteSupport {m} = 0 := by
        calc
          _ = siteSupport {m} * siteSupport (compSet H hH d) := by rw [siteSupport_inter, hInter']
          _ = g * (siteSupport {i} * siteSupport (compSet H hH c.1)) * gᴴ := by
            rw [← hMove, ← hC]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc gᴴ g, hgi, Matrix.one_mul]
          _ = _ := by rw [siteSupport_inter, hInter, hzero, Matrix.mul_zero, Matrix.zero_mul]
      have hz := congrFun (congrFun he (0,m)) (0,m)
      simp [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply] at hz
    have := hLe2 d
    change (compSet H hH d).card ≤ ({m} : Finset (Bus B)).card
    rw [Finset.card_singleton]
    omega
  exact ⟨m,hImage,hMove⟩

private theorem isolated_columns_of_tilted_active_alphabet
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (k : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    let good := fun i => compSet H hH (compOf H hH i) = {i}
    ∀ i, good i → ∃ m, good m ∧ ∃ U : CMatrix Qubit Qubit,
      ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0 := by
  dsimp only
  intro i hi
  obtain ⟨m,hImage,hMove⟩ := isolated_support_of_tilted_active_alphabet ctx H hH hDiag hNe hKern hLe2
    hCount lam hlo hhi hSlice k hk hAct g hg i hi
  have hgi := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hRel : siteSupport {m} * g = g * siteSupport {i} := by
    rw [← hMove, Matrix.mul_assoc (g * siteSupport {i}), hgi, Matrix.mul_one]
  refine ⟨m,hImage,(fun a b => g (a,m) (b,i)), ?_⟩
  intro a n b
  by_cases hn : n = m
  · subst n
    simp
  · rw [if_neg hn]
    exact support_intertwiner_entries g {i} {m} hRel a b n i (by simp [hn])

/-- For two tilted sites with active gates in their admitted alphabets,
every isolated-vertex probe gives PPT at arbitrary depth on a matching
with at least three phase edges. -/
theorem r3_le2_tilted_tilted_isolated_vertex_ppt
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hActiveA : ∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)
    (hActiveB : ∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (i : Bus B) (hi : compSet H hH (compOf H hH i) = {i})
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hSupport : ∀ j k, j ≠ i ∨ k ≠ i → ρ j k = 0) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  obtain ⟨kA,hkA,hActA⟩ := hActiveA
  obtain ⟨kB,hkB,hActB⟩ := hActiveB
  have hKsw := fun X => (swap_kernel ctx X).trans (hKern X)
  let good := fun j => compSet H hH (compOf H hH j) = {j}
  have hRoute : SiteBFactorRoute word {i} := by
    apply siteB_route_singletons word good _ _ i hi
    · intro g hg
      exact isolated_columns_of_tilted_active_alphabet ctx H hH hDiag hNe hKern hLe2 hCount
        lamA hloA hhiA hSliceA kA hkA hActA g (hWord _ hg)
    · intro g hg
      exact isolated_columns_of_tilted_active_alphabet ctx.swap H hH hDiag hNe hKsw hLe2 hCount
        lamB hloB hhiB hSliceB kB ((liftA_mem_swap_iff ctx kB).mpr hkB) hActB
        g ((liftA_mem_swap_iff ctx g).mpr (hWord _ hg))
  exact r3_support_ppt_of_siteB_factor_route ctx word {i} hRoute ρ hρ
    (fun j k h => hSupport j k (by simpa only [Finset.mem_singleton] using h))

private theorem slice_trace_duality (ω : CMatrix Path Path) (A B : CMatrix Qubit Qubit) :
    Matrix.trace (A * sliceA_r3 ω B) =
      Matrix.trace (B * sliceA_r3 (swapPathMatrix ω) A) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3,
    swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two]
  ring

private theorem dependent_diagonals_annihilated (x y : Qubit → ℂ) (a b : ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hx : a * x 0 + b * x 1 = 0) (hy : a * y 0 + b * y 1 = 0) :
    ∃ p q : ℂ, (p ≠ 0 ∨ q ≠ 0) ∧ ∀ i, p * x i + q * y i = 0 := by
  have hd : x 0 * y 1 - x 1 * y 0 = 0 := by
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination y 1 * hx - x 1 * hy
    · apply mul_left_cancel₀ hb
      linear_combination x 0 * hy - y 0 * hx
  by_cases h0 : x 0 = 0
  · by_cases h1 : x 1 = 0
    · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
      intro i
      fin_cases i <;> simp [h0,h1]
    · have hy0 : y 0 = 0 := by
        have h : x 1 * y 0 = 0 := by linear_combination -hd + y 1 * h0
        exact (mul_eq_zero.mp h).resolve_left h1
      refine ⟨-y 1, x 1, Or.inr h1, ?_⟩
      intro i
      fin_cases i
      · simp [h0,hy0]
      · change -y 1 * x 1 + x 1 * y 1 = 0
        ring
  · refine ⟨-y 0, x 0, Or.inr h0, ?_⟩
    intro i
    fin_cases i
    · change -y 0 * x 0 + x 0 * y 0 = 0
      ring
    · change -y 0 * x 1 + x 0 * y 1 = 0
      linear_combination hd

/-- The two tilted slice spaces exclude zero anti-diagonal in any common
matter frame. The hypotheses are the trace-pairing properties preserved by
local unitary conjugation. -/
theorem zero_antidiagonal_excluded_of_tilted_annihilators
    (ω : CMatrix Path Path)
    (hA : ∀ A : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ω, Matrix.trace (A * Y) = 0) →
      Matrix.trace A = 0 → A = 0)
    (hB : ∃ B : CMatrix Qubit Qubit, Matrix.trace B ≠ 0 ∧
      ∀ Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω), Matrix.trace (B * Y) = 0) :
    ¬ (∀ a d b f : Qubit, a ≠ d → b ≠ f → ω (a,b) (d,f) = 0) := by
  intro hAnti
  obtain ⟨B,hTrB,hB⟩ := hB
  let L := sliceALinear_r3 (swapPathMatrix ω)
  let E : CMatrix Qubit Qubit := Matrix.single 0 1 1
  let F : CMatrix Qubit Qubit := Matrix.single 1 0 1
  have hOff (i j : Qubit) (hij : i ≠ j) :
      L E i j = 0 ∧ L F i j = 0 := by
    change sliceA_r3 (swapPathMatrix ω) E i j = 0 ∧ sliceA_r3 (swapPathMatrix ω) F i j = 0
    simpa [sliceA_r3, swapPathMatrix, Fin.sum_univ_two, E, F] using
      And.intro (hAnti 1 0 i j (by decide) hij) (hAnti 0 1 i j (by decide) hij)
  have hDiagTrace (Z : CMatrix Qubit Qubit) (hZ : ∀ i j, i ≠ j → Z i j = 0) :
      Matrix.trace (B * Z) = B 0 0 * Z 0 0 + B 1 1 * Z 1 1 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hZ 0 1 (by decide), hZ 1 0 (by decide)]
  have he := hB (L E) ⟨E,rfl⟩
  have hf := hB (L F) ⟨F,rfl⟩
  rw [hDiagTrace _ (fun i j h => (hOff i j h).1)] at he
  rw [hDiagTrace _ (fun i j h => (hOff i j h).2)] at hf
  have hb : B 0 0 ≠ 0 ∨ B 1 1 ≠ 0 := by
    by_contra! h
    exact hTrB (by simp [Matrix.trace, Fin.sum_univ_two, h.1, h.2])
  obtain ⟨p,q,hpq,hzero⟩ := dependent_diagonals_annihilated
    (fun i => L E i i) (fun i => L F i i) (B 0 0) (B 1 1) hb he hf
  let A := p • E + q • F
  have hLA : L A = 0 := by
    simp only [A, map_add, map_smul]
    ext i j
    by_cases hij : i = j
    · subst j
      exact hzero i
    · simp [(hOff i j hij).1, (hOff i j hij).2]
  have hTr : Matrix.trace A = 0 := by
    simp [A,E,F,Matrix.trace, Fin.sum_univ_two]
  have hAz : A = 0 := by
    apply hA A _ hTr
    rintro Y ⟨Z,rfl⟩
    change Matrix.trace (A * sliceA_r3 ω Z) = 0
    rw [slice_trace_duality]
    change Matrix.trace (Z * L A) = 0
    simp [hLA]
  have hp := congrFun (congrFun hAz 0) 1
  have hq := congrFun (congrFun hAz 1) 0
  exact hpq.elim (fun h => h (by simpa [A,E,F] using hp)) (fun h => h (by simpa [A,E,F] using hq))

private theorem normalized_tilted_annihilators (ω : CMatrix Path Path)
    (lam : ℝ) (hlo : -1 < lam)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0) :
    (∀ A : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ω, Matrix.trace (A * Y) = 0) →
      Matrix.trace A = 0 → A = 0) ∧
    (∃ B : CMatrix Qubit Qubit, Matrix.trace B ≠ 0 ∧
      ∀ Y ∈ sliceSubspaceA_r3 ω, Matrix.trace (B * Y) = 0) := by
  have hne : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  constructor
  · intro A hA ht
    have h01 := hA (Matrix.single 1 0 1) ((hSlice _).mpr (by simp))
    have h10 := hA (Matrix.single 0 1 1) ((hSlice _).mpr (by simp))
    simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h01 h10
    let Z : CMatrix Qubit Qubit := Matrix.diagonal ![-(lam : ℂ), 1]
    have hZ := hA Z ((hSlice Z).mpr (by simp [Z]))
    simp only [Z, Matrix.mul_diagonal, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hZ
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
    have h0 : A 0 0 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hne
      linear_combination ht - hZ
    have h1 : A 1 1 = 0 := by linear_combination ht - h0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1,h01,h10]
  · let N : CMatrix Qubit Qubit := Matrix.diagonal ![1,(lam : ℂ)]
    refine ⟨N,?_,?_⟩
    · simpa [N, Matrix.trace, Fin.sum_univ_two] using hne
    · intro Y hY
      simpa [N, Matrix.diagonal_mul, Matrix.trace, Fin.sum_univ_two] using (hSlice Y).mp hY

/-- With both slice traces tilted, the two-contrast dichotomy returns an
X-state. The normalizer return then covers complex phases on the letters. -/
theorem r3_le2_tilted_case1_ppt_of_two_contrasts
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hA : ∀ A : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, Matrix.trace (A * Y) = 0) →
      Matrix.trace A = 0 → A = 0)
    (hB : ∃ B : CMatrix Qubit Qubit, Matrix.trace B ≠ 0 ∧
      ∀ Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix, Matrix.trace (B * Y) = 0)
    (forward : EdgeCase1Contrast ctx H) (reverse : EdgeCase1Contrast ctx.swap H)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word, match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hX := (r3_case1_zero_anti_or_xstate ctx H hKern forward reverse).resolve_left
    (zero_antidiagonal_excluded_of_tilted_annihilators ctx.ω.matrix hA hB)
  exact r3_matter_normalizer_xstate_word_ppt ctx hX word hWord hNorm ρ hρ

private theorem trace_compare_conjugations (U N Y : CMatrix Qubit Qubit) :
    Matrix.trace ((Uᴴ * N * U) * Y) = Matrix.trace (N * (U * Y * Uᴴ)) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc]

private theorem transport_tilted_annihilators
    (S S' : Submodule ℂ (CMatrix Qubit Qubit)) (U : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hMap : ∀ Y, Y ∈ S' ↔ Uᴴ * Y * U ∈ S)
    (h : (∀ A : CMatrix Qubit Qubit, (∀ Y ∈ S, Matrix.trace (A * Y) = 0) →
      Matrix.trace A = 0 → A = 0) ∧
      ∃ B : CMatrix Qubit Qubit, Matrix.trace B ≠ 0 ∧ ∀ Y ∈ S, Matrix.trace (B * Y) = 0) :
    (∀ A : CMatrix Qubit Qubit, (∀ Y ∈ S', Matrix.trace (A * Y) = 0) →
      Matrix.trace A = 0 → A = 0) ∧
      ∃ B : CMatrix Qubit Qubit, Matrix.trace B ≠ 0 ∧ ∀ Y ∈ S', Matrix.trace (B * Y) = 0 := by
  constructor
  · intro A hAnn hTr
    have hEq (Y : CMatrix Qubit Qubit) : Uᴴ * (U * Y * Uᴴ) * U = Y := by
      simp only [Matrix.mul_assoc, hU.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc Uᴴ U, hU.1, Matrix.one_mul]
    have hZero : Uᴴ * A * U = 0 := by
      apply h.1 _ _ _
      · intro Y hY
        rw [trace_compare_conjugations]
        exact hAnn _ ((hMap _).mpr (by rwa [hEq]))
      · simpa only [Matrix.mul_one, Matrix.one_mul, hU.2, hTr] using
          trace_compare_conjugations U A 1
    have h := congrArg (fun X => U * X * Uᴴ) hZero
    change U * (Uᴴ * A * U) * Uᴴ = U * 0 * Uᴴ at h
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, hU.2, Matrix.mul_one] at h
    rwa [← Matrix.mul_assoc U Uᴴ, hU.2, Matrix.one_mul] at h
  · obtain ⟨N,hn,hAnn⟩ := h.2
    refine ⟨U * N * Uᴴ, ?_, ?_⟩
    · have ht := trace_compare_conjugations Uᴴ N 1
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hU.1] at ht
      rwa [ht]
    · intro Y hY
      have hp := trace_compare_conjugations Uᴴ N Y
      rw [Matrix.conjTranspose_conjTranspose] at hp
      rw [hp]
      exact hAnn _ ((hMap Y).mp hY)

/-- The two-contrast PPT return in an arbitrary common local frame. Tilting
is verified in the original normalized slice frames. The transported
contrast witnesses and common normalizer remain explicit hypotheses. -/
theorem r3_le2_tilted_case1_ppt_of_local_frame
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hloB : -1 < lamB)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (UA UB : CMatrix Qubit Qubit)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (forward : EdgeCase1Contrast (ctxConjLocalAB_r3 ctx UA UB hUA hUB) H)
    (reverse : EdgeCase1Contrast (ctxConjLocalAB_r3 ctx UA UB hUA hUB).swap H)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word.map (localLetterConjAB UA UB), match l with
      | .siteA g => PreservesZOnA g
      | .siteB g => PreservesZOnA g)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let c := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  obtain ⟨hK,_,_,hSliceA',hSliceB',_⟩ := ctxConjLocalAB_r3_props ctx UA UB hUA hUB
  have hA := (transport_tilted_annihilators _ _ UA hUA hSliceA'
    (normalized_tilted_annihilators ctx.ω.matrix lamA hloA hSliceA)).1
  have hB := (transport_tilted_annihilators _ _ UB hUB hSliceB'
    (normalized_tilted_annihilators ctx.swap.ω.matrix lamB hloB hSliceB)).2
  have hX := (r3_case1_zero_anti_or_xstate c H (fun X => (hK X).trans (hKern X))
    forward reverse).resolve_left (zero_antidiagonal_excluded_of_tilted_annihilators c.ω.matrix hA hB)
  exact r3_matter_normalizer_xstate_word_ppt_of_local_frame ctx UA UB hUA hUB
    hX word hWord hNorm ρ hρ

/-- With two active tilted alphabets and at least three phase edges, the
remaining matching PPT obligation comprises the phase-aligned real edge
probes. All isolated probes are discharged by the admitted alphabets. -/
theorem r3_le2_tilted_tilted_full_word_ppt_of_real_edge_probes
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0)
    (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hActiveA : ∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)
    (hActiveB : ∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hEdge : ∀ i j : Bus B, i ≠ j → H i j ≠ 0 → ∀ a b : ℝ,
      let u : Bus B → ℂ := fun k => if k = i then (a : ℂ) else if k = j then H j i * (b : ℂ) else 0
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_le2_full_word_ppt_of_real_edge_probes ctx H hH hDiag hNe hKern hLe2 word hWord _ hEdge ρ hρ
  intro i hi
  apply r3_le2_tilted_tilted_isolated_vertex_ppt ctx H hH hDiag hNe hKern hLe2 hCount
    lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB hActiveA hActiveB word hWord i hi
  · rw [Matrix.single_eq_single_vecMulVec_single]
    let v : Bus B → ℂ := Pi.single i 1
    have hStar : star v = v := by
      ext j
      by_cases hj : j = i <;> simp [v, hj]
    change (Matrix.vecMulVec v v).PosSemidef
    simpa only [hStar] using Matrix.posSemidef_vecMulVec_self_star v
  · intro j k hk
    have hn : ¬(i = j ∧ i = k) := fun h => hk.elim (fun e => e h.1.symm) (fun e => e h.2.symm)
    simp [hn]

section MixedMonomial

open private cK_eq_zero_of_isPureChoiA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
open private weightedBusEffect trace_weighted_word_observable from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private mediatorEntry_mul mediatorEntry_adj from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private abbrev siteBlock (g : SiteGate B) (i j : Bus B) : CMatrix Qubit Qubit :=
  fun a b => g (a,i) (b,j)

omit [Nonempty B] in
private theorem pure_choi_offdiag_traceless
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (g : SiteGate B) (hL : gᴴ * g = 1) (hR : g * gᴴ = 1) (hPC : IsPureChoiA H g)
    (i j : Bus B) (hij : i ≠ j) (O : CMatrix Qubit Qubit) :
    Matrix.trace (siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j) = 0 := by
  let F := r3BlockFamily_of_isPureChoiA H hH hDiag hNe g hL hR hPC
  have hPauli (v : Fin 3 → ℝ) :
      Matrix.trace (siteBlock (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j) = 0 := by
    have he := congrFun (congrFun (F.1.hK v) i) j
    have hc := cK_eq_zero_of_isPureChoiA H hH hDiag hNe g hL hR hPC v
    change F.1.cK v = 0 at hc
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
      hc, Complex.ofReal_zero, zero_add, zero_mul, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_mul, F.2.1, F.2.2.2, sub_neg_eq_add] at he
    simpa only [siteBlock, add_comm] using he
  have hI : Matrix.trace (siteBlock (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) * g) i j) = 0 := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one, hL]
    simp [Matrix.trace, hij]
  have hO : O = ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
      ((O 0 1 + O 1 0) / 2) • pauliVec ![1,0,0] +
      (Complex.I * (O 0 1 - O 1 0) / 2) • pauliVec ![0,1,0] +
      ((O 0 0 - O 1 1) / 2) • pauliVec ![0,0,1] := by
    ext a b
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  let L : CMatrix Qubit Qubit →ₗ[ℂ] ℂ :=
    { toFun := fun A => Matrix.trace (siteBlock (gᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j)
      map_add' := by
        intro A C
        have hK : (A + C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) = A ⊗ₖ 1 + C ⊗ₖ 1 := by
          ext ⟨a,m⟩ ⟨b,n⟩
          simp [Matrix.kroneckerMap_apply, add_mul]
        rw [hK, Matrix.mul_add, Matrix.add_mul]
        simp [siteBlock, Matrix.trace, Finset.sum_add_distrib]
      map_smul' := by
        intro z A
        have hK : (z • A) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) = z • (A ⊗ₖ 1) := by
          ext ⟨a,m⟩ ⟨b,n⟩
          simp [Matrix.kroneckerMap_apply, mul_assoc]
        rw [hK, Matrix.mul_smul, Matrix.smul_mul]
        change Matrix.trace (z • siteBlock (gᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j) = _
        rw [Matrix.trace_smul]
        rfl }
  change L O = 0
  have hLI : L 1 = 0 := hI
  have hLP (v : Fin 3 → ℝ) : L (pauliVec v) = 0 := hPauli v
  rw [hO]
  simp [hLI, hLP]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftA_mediatorEntry (g : SiteGate B) (i j : Bus B) :
    mediatorEntry (localLiftA g) i j = siteBlock g i j ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : b = d <;>
    simp [mediatorEntry, HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, h]

omit [Fintype B] [Nonempty B] in
private theorem liftB_monomial_mediatorEntry
    (g : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hForm : ∀ a m b i, g (a,m) (b,i) = if m = π i then U i a b else 0)
    (m i : Bus B) :
    mediatorEntry (localLiftB g) m i =
      if m = π i then (1 : CMatrix Qubit Qubit) ⊗ₖ U i else 0 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases ha : a = c <;> by_cases hm : m = π i <;>
    simp [mediatorEntry, HeadlineShadowGQFTExclusion.localLiftB_apply, hForm,
      Matrix.kroneckerMap_apply, ha, hm]

omit [Nonempty B] in
private theorem B_monomial_sandwich_entry
    (F Y : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hF : ∀ m i, mediatorEntry F m i = if m = π i then (1 : CMatrix Qubit Qubit) ⊗ₖ U i else 0)
    (i j : Bus B) :
    mediatorEntry (Fᴴ * Y * F) i j =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ U i)ᴴ * mediatorEntry Y (π i) (π j)) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ U j) := by
  rw [mediatorEntry_mul, Finset.sum_eq_single (π j)]
  · rw [hF, if_pos rfl, mediatorEntry_mul, Finset.sum_eq_single (π i)]
    · rw [mediatorEntry_adj, hF, if_pos rfl]
    · intro m _ hm
      rw [mediatorEntry_adj, hF, if_neg hm, Matrix.conjTranspose_zero, Matrix.zero_mul]
    · simp
  · intro m _ hm
    rw [hF, if_neg hm, Matrix.mul_zero]
  · simp

omit [Nonempty B] in
private theorem liftA_heisenberg_tensor_entry
    (g : SiteGate B) (O Z : CMatrix Qubit Qubit) (i j : Bus B) :
    mediatorEntry ((localLiftA g)ᴴ * ((O ⊗ₖ Z) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) i j =
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j ⊗ₖ Z := by
  let ZA := ((1 : CMatrix Qubit Qubit) ⊗ₖ Z) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  let K := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  have hZ : (O ⊗ₖ Z) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
      localLiftA (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * ZA := by
    simp only [ZA, localLiftA_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hComm : ZA * localLiftA g = localLiftA g * ZA := (localLiftA_comm_siteB g Z).symm
  have he : (localLiftA g)ᴴ * ((O ⊗ₖ Z) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g =
      localLiftA K * ZA := by
    rw [hZ, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    calc
      _ = (localLiftA gᴴ * localLiftA (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) * ZA := by
        simp only [Matrix.mul_assoc, hComm]
      _ = _ := by rw [← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
  have hz (m j : Bus B) : mediatorEntry ZA m j =
      if m = j then (1 : CMatrix Qubit Qubit) ⊗ₖ Z else 0 := by
    ext p q
    by_cases h : m = j <;> simp [mediatorEntry, ZA, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  rw [he, mediatorEntry_mul, Finset.sum_eq_single j]
  · rw [hz, if_pos rfl, liftA_mediatorEntry, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · intro m _ hm
    rw [hz, if_neg hm, Matrix.mul_zero]
  · simp

private theorem trace_tensor_slice (ω : CMatrix Path Path) (A Z : CMatrix Qubit Qubit) :
    Matrix.trace (ω * (A ⊗ₖ Z)) = Matrix.trace (A * sliceA_r3 ω Z) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- An active pure Choi gate detects the preimage of every phase edge under
an opposite-site monomial. The mixed matter probe spans the whole opposite
slice because both monomial column blocks are unitary. -/
theorem r3_opposite_monomial_preserves_active_edges
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0)
    (i j : Bus B) (he : H (π i) (π j) ≠ 0) : H i j ≠ 0 := by
  have hij : i ≠ j := fun e => he (e ▸ hDiag (π i))
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  have hL := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨O,a,b,hnz⟩ := pureChoi_has_active_edge hPC hAct (π i) (π j) (π.injective.ne hij) he
  let K := siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (π i) (π j)
  have hTrK : Matrix.trace K = 0 := pure_choi_offdiag_traceless H hH hDiag hNe g hL
    (mul_eq_one_comm.mp hL) hPC _ _ (π.injective.ne hij) O
  intro hz
  apply hnz
  have hZero : K = 0 := by
    apply (normalized_tilted_annihilators ctx.ω.matrix lam hlo hSlice).1 K _ hTrK
    rintro Y ⟨Z,rfl⟩
    let C := U i * Z * (U j)ᴴ
    let W := localLiftA g * localLiftB h
    let L := Wᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
    let X : CMatrix (Bus B) (Bus B) := Matrix.single j i 1
    have hx : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (hKern X).mpr
      refine ⟨fun k => ?_, by simp [X, Matrix.trace_mul_single, hz]⟩
      have hn : ¬(j = k ∧ i = k) := fun e => hij (e.2.trans e.1.symm)
      simp [X, hn]
    have hAnn := (ctx.hAnn W (ctx.hG_mul _ hg _ hh) X hx).1
    have hW : Matrix.trace (weightedBusEffect ctx.ω.matrix L * X) = 0 := by
      rw [trace_weighted_word_observable, hAnn, Matrix.mul_zero, Matrix.trace_zero]
    have hEntry : mediatorEntry L i j = K ⊗ₖ Z := by
      have hEq : L = (localLiftB h)ᴴ *
          ((localLiftA g)ᴴ * ((O ⊗ₖ C) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g) *
          localLiftB h := by simp only [L, W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hEq, B_monomial_sandwich_entry _ _ π U (liftB_monomial_mediatorEntry h π U hForm),
        liftA_heisenberg_tensor_entry]
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, C, Matrix.mul_assoc, hU, K]
      rw [← Matrix.mul_assoc (U i)ᴴ (U i), hU, Matrix.one_mul]
    have hTr : weightedBusEffect ctx.ω.matrix L i j = Matrix.trace (K * sliceA_r3 ctx.ω.matrix Z) := by
      rw [← trace_tensor_slice, ← hEntry]
      rfl
    change Matrix.trace (K * sliceA_r3 ctx.ω.matrix Z) = 0
    rw [← hTr]
    simpa only [X, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hW
  exact congrFun (congrFun hZero a) b

end MixedMonomial

section TiltedContrast

private theorem trace_annihilator_diagonal_of_no_B_singles
    (ω : CMatrix Path Path)
    (hRigidB : ∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω), Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0)
    (hSingle : ∀ a b d : Qubit, b ≠ d → ω (a,b) (a,d) = 0)
    (N : CMatrix Qubit Qubit)
    (hN : ∀ Y ∈ sliceSubspaceA_r3 ω, Matrix.trace (N * Y) = 0) :
    N 0 1 = 0 ∧ N 1 0 = 0 := by
  by_contra! hn
  let L := sliceALinear_r3 ω
  let E : CMatrix Qubit Qubit := Matrix.single 0 1 1
  let F : CMatrix Qubit Qubit := Matrix.single 1 0 1
  have hD (i : Qubit) : L E i i = 0 ∧ L F i i = 0 := by
    change sliceA_r3 ω E i i = 0 ∧ sliceA_r3 ω F i i = 0
    simpa [sliceA_r3, Fin.sum_univ_two, E, F] using
      And.intro (hSingle i 1 0 (by decide)) (hSingle i 0 1 (by decide))
  have hTr (Z : CMatrix Qubit Qubit) (hZ : ∀ i, Z i i = 0) :
      Matrix.trace (N * Z) = N 1 0 * Z 0 1 + N 0 1 * Z 1 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hZ 0, hZ 1, add_comm]
  have hE := hN (L E) ⟨E,rfl⟩
  have hF := hN (L F) ⟨F,rfl⟩
  rw [hTr _ (fun i => (hD i).1)] at hE
  rw [hTr _ (fun i => (hD i).2)] at hF
  have hNnz : N 1 0 ≠ 0 ∨ N 0 1 ≠ 0 := by
    by_cases h : N 0 1 = 0
    · exact Or.inl (hn h)
    · exact Or.inr h
  let pair (Z : CMatrix Qubit Qubit) : Qubit → ℂ := fun i =>
    if i = 0 then Z 0 1 else Z 1 0
  obtain ⟨p,q,hpq,hz⟩ := dependent_diagonals_annihilated (pair (L E)) (pair (L F))
    (N 1 0) (N 0 1) hNnz (by simpa [pair] using hE) (by simpa [pair] using hF)
  let M := p • E + q • F
  have hLM : L M = 0 := by
    simp only [M, map_add, map_smul]
    have hz0 := hz 0
    have hz1 := hz 1
    ext i j
    fin_cases i <;> fin_cases j
    · change p * L E 0 0 + q * L F 0 0 = 0
      simp [(hD 0).1, (hD 0).2]
    · change p * L E 0 1 + q * L F 0 1 = 0
      simpa [pair] using hz0
    · change p * L E 1 0 + q * L F 1 0 = 0
      simpa [pair] using hz1
    · change p * L E 1 1 + q * L F 1 1 = 0
      simp [(hD 1).1, (hD 1).2]
  have hTrM : Matrix.trace M = 0 := by
    simp [M,E,F,Matrix.trace, Fin.sum_univ_two]
  have hM : M = 0 := by
    apply hRigidB M _ hTrM
    rintro Y ⟨O,rfl⟩
    change Matrix.trace (M * sliceA_r3 (swapPathMatrix ω) O) = 0
    have he := (slice_trace_duality ω O M).symm
    rw [he]
    change Matrix.trace (O * L M) = 0
    simp [hLM]
  exact hpq.elim (fun h => h (by simpa [M,E,F] using congrFun (congrFun hM 0) 1))
    (fun h => h (by simpa [M,E,F] using congrFun (congrFun hM 1) 0))

private theorem tilted_diagonal_bias_of_no_B_singles
    (ω : Density Path)
    (hExistA : ∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
      ∀ Y ∈ sliceSubspaceA_r3 ω.matrix, Matrix.trace (N * Y) = 0)
    (hRigidB : ∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω.matrix), Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0)
    (hSingle : ∀ a b d : Qubit, b ≠ d → ω.matrix (a,b) (a,d) = 0) :
    reducedA_r3 ω.matrix 0 0 ≠ reducedA_r3 ω.matrix 1 1 := by
  obtain ⟨N,hTr,hN⟩ := hExistA
  have hD := trace_annihilator_diagonal_of_no_B_singles ω.matrix hRigidB hSingle N hN
  let D := reducedA_r3 ω.matrix
  change D 0 0 ≠ D 1 1
  have hZD : Matrix.trace (N * D) = 0 :=
    hN D ⟨1, (reducedA_r3_eq_sliceA_one ω.matrix).symm⟩
  intro hEq
  have hzero : Matrix.trace N * D 0 0 = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hD.1, hD.2, zero_mul, zero_add, add_zero] at hZD ⊢
    rw [← hEq] at hZD
    rwa [add_mul]
  have h0 := (mul_eq_zero.mp hzero).resolve_left hTr
  have h1 : Matrix.trace D = 1 := reducedA_r3_trace_one ω
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, ← hEq, h0, add_zero] at h1
  exact zero_ne_one h1

private theorem reducedA_diagonal_star (ω : Density Path) (a : Qubit) :
    star (reducedA_r3 ω.matrix a a) = reducedA_r3 ω.matrix a a := by
  simp only [reducedA_r3, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simpa only [Matrix.conjTranspose_apply] using
    congrFun (congrFun ω.positive.isHermitian.eq (a,b)) (a,b)

/-- A nonzero mixed overlap with two tilted slices cannot satisfy both the
Case 1 skew identity and the aligned population identity. The latter identity
tests the same overlap against the bias of the A marginal. -/
theorem r3_tilted_contrasts_excluded_by_aligned_population
    (ω : Density Path)
    (hA : (∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ω.matrix, Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0) ∧
      (∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
        ∀ Y ∈ sliceSubspaceA_r3 ω.matrix, Matrix.trace (N * Y) = 0))
    (hB : (∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω.matrix), Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0) ∧
      (∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
        ∀ Y ∈ sliceSubspaceA_r3 (swapPathMatrix ω.matrix), Matrix.trace (N * Y) = 0))
    (c : ℂ) (lam : Qubit → ℂ) (hLam : ∀ a, lam a * star (lam a) = 1)
    (hSkew : ∀ a d b f : Qubit, b ≠ f →
      (c - star c * lam a * lam d) * ω.matrix (a,b) (d,f) = 0)
    (hPop : let z := star c * (reducedA_r3 ω.matrix 0 0 * lam 0 + reducedA_r3 ω.matrix 1 1 * lam 1)
      star z = z) :
    c = 0 ∨ lam 0 = lam 1 := by
  by_contra! h
  obtain ⟨hc,hne⟩ := h
  have hPhase : c = star c * lam 0 * lam 1 := by
    by_contra hPhase
    apply zero_antidiagonal_excluded_of_tilted_annihilators ω.matrix hA.1 hB.2
    intro a d b f had hbf
    have he := hSkew a d b f hbf
    have hCoeff : c - star c * lam 0 * lam 1 ≠ 0 := sub_ne_zero.mpr hPhase
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (had rfl).elim
    · exact (mul_eq_zero.mp he).resolve_left hCoeff
    · exact (mul_eq_zero.mp he).resolve_left (by
        rwa [show star c * lam 1 * lam 0 = star c * lam 0 * lam 1 by ring])
    · exact (had rfl).elim
  have hSingle (a b f : Qubit) (hbf : b ≠ f) : ω.matrix (a,b) (a,f) = 0 := by
    apply (mul_eq_zero.mp (hSkew a a b f hbf)).resolve_left
    intro he
    have hN (a : Qubit) : lam a ≠ 0 := left_ne_zero_of_mul (by rw [hLam]; exact one_ne_zero)
    have hc' := star_ne_zero.mpr hc
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    apply hne
    apply sub_eq_zero.mp
    rcases ha with rfl | rfl
    · apply (mul_eq_zero.mp (show (star c * lam 0) * (lam 0 - lam 1) = 0 by
        linear_combination hPhase - he)).resolve_left (mul_ne_zero hc' (hN 0))
    · apply (mul_eq_zero.mp (show (star c * lam 1) * (lam 0 - lam 1) = 0 by
        linear_combination he - hPhase)).resolve_left (mul_ne_zero hc' (hN 1))
  have hBias := tilted_diagonal_bias_of_no_B_singles ω hA.2 hB.1 hSingle
  have hs₀ : c * star (lam 0) = star c * lam 1 := by
    conv_lhs => rw [hPhase]
    calc
      _ = (star c * lam 1) * (lam 0 * star (lam 0)) := by ring
      _ = _ := by rw [hLam, mul_one]
  have hs₁ : c * star (lam 1) = star c * lam 0 := by
    conv_lhs => rw [hPhase]
    rw [mul_assoc (star c * lam 0), hLam, mul_one]
  dsimp only at hPop
  simp only [star_mul', star_add, star_star, reducedA_diagonal_star, mul_add] at hPop
  have he : (star c * (reducedA_r3 ω.matrix 0 0 - reducedA_r3 ω.matrix 1 1)) *
      (lam 0 - lam 1) = 0 := by
    linear_combination -hPop + reducedA_r3 ω.matrix 0 0 * hs₀ + reducedA_r3 ω.matrix 1 1 * hs₁
  exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hc) (sub_ne_zero.mpr hBias)) (sub_ne_zero.mpr hne) he

end TiltedContrast

section RelativeControlPopulation

open private embedMatrix edge_incidence_kronecker embedMatrix_image skew_edge_in_shadow
  matterControlledGate edgeMixBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

omit [Nonempty B] in
private theorem edge_transport_embed_output
    (e f : Qubit ↪ Bus B) (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (V : CMatrix (Whole Qubit) (Whole Qubit))
    (h : W * incidence (onWhole e) = incidence (onWhole f) * V)
    (X : CMatrix Qubit Qubit) :
    W * (ω ⊗ₖ embedMatrix e X) * Wᴴ =
      embedMatrix (onWhole f) (V * (ω ⊗ₖ X) * Vᴴ) := by
  let J := incidence (onWhole e)
  have hTensor : ω ⊗ₖ embedMatrix e X = J * (ω ⊗ₖ X) * Jᴴ := by
    rw [show J = (1 : CMatrix Path Path) ⊗ₖ incidence e from edge_incidence_kronecker e,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [hTensor]
  calc
    _ = (W * J) * (ω ⊗ₖ X) * (W * J)ᴴ := by simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = _ := by
      change W * J = incidence (onWhole f) * V at h
      rw [h]
      simp only [embedMatrix, Matrix.mul_assoc, Matrix.conjTranspose_mul]

private theorem relative_controls_population_zero_row
    (ω : Density Path) (T : CMatrix Qubit Qubit) (lam μ : Qubit → ℂ) :
    let V := edgeRelativeControls T lam μ
    let z := star (T 0 0 * star (T 0 1)) *
      (reducedA_r3 ω.matrix 0 0 * lam 0 + reducedA_r3 ω.matrix 1 1 * lam 1)
    ∑ p : Path, (V * (ω.matrix ⊗ₖ pauliY) * Vᴴ) (p,0) (p,0) =
      (-Complex.I) * (star z - z) := by
  intro V z
  have he (p : Path) : (V * (ω.matrix ⊗ₖ pauliY) * Vᴴ) (p,0) (p,0) =
      (-Complex.I) * ω.matrix p p *
      ((T 0 0 * star (T 0 1)) * star (lam p.1) - star (T 0 0 * star (T 0 1)) * lam p.1) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun r : Whole Qubit => _), Finset.sum_eq_single p]
    · rw [Fin.sum_univ_two]
      have hInner (j : Qubit) :
          (V * (ω.matrix ⊗ₖ pauliY)) (p,0) (p,j) =
            ∑ i : Qubit, edgeMixBlock T lam μ p 0 i * (ω.matrix p p * pauliY i j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type (f := fun r : Whole Qubit => _), Finset.sum_eq_single p]
        · simp [V, edgeRelativeControls, matterControlledGate, Matrix.kroneckerMap_apply]
        · intro q _ hq
          exact Finset.sum_eq_zero fun i _ => by
            simp [V, edgeRelativeControls, matterControlledGate, Ne.symm hq]
        · simp
      rw [hInner 0, hInner 1]
      simp [Matrix.conjTranspose_apply, V, edgeRelativeControls, matterControlledGate,
        edgeMixBlock, pauliY, Fin.sum_univ_two, star_mul']
      ring
    · intro q _ hq
      exact Finset.sum_eq_zero fun i _ => by
        simp [Matrix.conjTranspose_apply, V, edgeRelativeControls, matterControlledGate, Ne.symm hq]
    · simp
  simp_rw [he]
  rw [Fintype.sum_prod_type (f := fun p : Path => _)]
  change (∑ a : Qubit, ∑ b : Qubit, (-Complex.I) * ω.matrix (a,b) (a,b) *
    ((T 0 0 * star (T 0 1)) * star (lam a) - star (T 0 0 * star (T 0 1)) * lam a)) = _
  have hStar (p : Path) : star (ω.matrix p p) = ω.matrix p p := by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun ω.positive.isHermitian.eq p) p
  simp only [z, star_mul', star_add, star_star, reducedA_r3, Fin.sum_univ_two, hStar]
  ring

/-- An admitted literal two-contrast normal form is incompatible with two
tilted slices. The population of its first output bus label gives the aligned
population identity for the same overlap used by the matter skew test. -/
theorem r3_tilted_edgeCase1Contrast_isEmpty
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hA : (∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0) ∧
      (∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
        ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, Matrix.trace (N * Y) = 0))
    (hB : (∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix, Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0) ∧
      (∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
        ∀ Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix, Matrix.trace (N * Y) = 0)) :
    IsEmpty (EdgeCase1Contrast ctx H) := by
  constructor
  intro w
  let X := embedMatrix w.edge pauliY
  let V := edgeRelativeControls w.transition w.lam w.mu
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    skew_edge_in_shadow ctx H hKern w.edge w.phase
  have hPop := (ctx.hAnn w.matrix w.admitted X hX).2 (w.edge 0)
  rw [compressedEffect_trace_eq_diag_sum] at hPop
  have hEq : w.matrix * (ctx.ω.matrix ⊗ₖ X) * w.matrixᴴ =
      embedMatrix (onWhole w.edge) (V * (ctx.ω.matrix ⊗ₖ pauliY) * Vᴴ) :=
    edge_transport_embed_output w.edge w.edge _ _ _ w.form pauliY
  rw [hEq] at hPop
  simp only [show ∀ p : Path, (p, w.edge 0) = onWhole w.edge (p,0) from fun _ => rfl,
    embedMatrix_image] at hPop
  rw [relative_controls_population_zero_row ctx.ω w.transition w.lam w.mu] at hPop
  have hReal := sub_eq_zero.mp ((mul_eq_zero.mp hPop).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  have hSkew := r3_case1_edge_shadow_identity ctx H hKern w.edge w.phase w.matrix w.admitted
    w.transition w.unitary w.lam w.mu w.lamUnit w.muUnit w.muContrast w.form
  exact (r3_tilted_contrasts_excluded_by_aligned_population ctx.ω hA hB _ w.lam
    w.lamUnit hSkew hReal).elim w.overlap w.lamContrast

end RelativeControlPopulation

section MatchingTransport

open private mediatorEntry_mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

omit [Fintype B] [Nonempty B] in
private theorem adjoint_monomial_form
    (h : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0)
    (a : Qubit) (m : Bus B) (b : Qubit) (i : Bus B) :
    hᴴ (a,m) (b,i) = if m = π.symm i then (U (π.symm i))ᴴ a b else 0 := by
  have hEq : i = π m ↔ m = π.symm i := by rw [Equiv.eq_symm_apply, eq_comm]
  by_cases hm : m = π.symm i
  · simp [Matrix.conjTranspose_apply, hForm, hm]
  · simp [Matrix.conjTranspose_apply, hForm, hEq, hm]

private theorem opposite_monomial_phase_iff
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0) :
    ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 := by
  intro i j
  refine ⟨r3_opposite_monomial_preserves_active_edges ctx H hH hDiag hNe hKern
    lam hlo hhi hSlice g h hg hh hAct π U hU hForm i j, ?_⟩
  intro he
  have hh' : localLiftB hᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hh
  have hU' (k : Bus B) : ((U (π.symm k))ᴴ)ᴴ * (U (π.symm k))ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (hU _)
  exact r3_opposite_monomial_preserves_active_edges ctx H hH hDiag hNe hKern
    lam hlo hhi hSlice g hᴴ hg hh' hAct π.symm (fun k => (U (π.symm k))ᴴ) hU'
    (adjoint_monomial_form h π U hForm) (π i) (π j) (by simpa using he)

omit [Nonempty B] in
private theorem moveSupport_of_monomial_map
    (h : SiteGate B) (hR : h * hᴴ = 1) (π : Bus B ≃ Bus B)
    (U : Bus B → CMatrix Qubit Qubit)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0)
    (S : Finset (Bus B)) :
    h * siteSupport S * hᴴ = siteSupport (S.map π.toEmbedding) := by
  have hRel : siteSupport (S.map π.toEmbedding) * h = h * siteSupport S := by
    simp only [siteSupport, mediatorSupportProj, siteSupport_diagonal]
    ext ⟨a,m⟩ ⟨b,i⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hForm]
    by_cases hm : m = π i
    · subst m
      by_cases hi : i ∈ S <;> simp [hi]
    · simp [hm]
  rw [← hRel, Matrix.mul_assoc, hR, Matrix.mul_one]

omit [DecidableEq B] [Nonempty B] in
private theorem map_component_of_phase_iff
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (π : Bus B ≃ Bus B) (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0)
    (i : Bus B) :
    (compSet H hH (compOf H hH i)).map π.toEmbedding = compSet H hH (compOf H hH (π i)) := by
  have hEq (a b : Bus B) : compOf H hH (π a) = compOf H hH (π b) ↔ compOf H hH a = compOf H hH b := by
    rw [compOf_eq_iff H hH, compOf_eq_iff H hH]
    constructor
    · intro h
      have he := h.lift (p := graphAdj H) π.symm (fun x y hxy => by
        refine ⟨π.symm.injective.ne hxy.1, (hGraph (π.symm x) (π.symm y)).mp ?_⟩
        simpa using hxy.2)
      simpa using he
    · intro h
      exact h.lift (p := graphAdj H) π (fun x y hxy => ⟨π.injective.ne hxy.1, (hGraph x y).mpr hxy.2⟩)
  ext m
  obtain ⟨j,rfl⟩ := π.surjective m
  have hMem : π j ∈ (compSet H hH (compOf H hH i)).map π.toEmbedding ↔
      j ∈ compSet H hH (compOf H hH i) := by simp
  rw [hMem]
  simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hEq j i).symm

private abbrev MovesMatchingComponents
    {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian) (g : SiteGate B) : Prop :=
  ∀ c : GraphComp H hH, ∃ d : GraphComp H hH,
    (compSet H hH d).card = (compSet H hH c).card ∧
      g * siteSupport (compSet H hH c) * gᴴ = siteSupport (compSet H hH d)

private theorem tilted_moves_components_of_active_alphabet
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (k g : SiteGate B) (hk : localLiftA k ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit k)
    (hg : localLiftA g ∈ ctx.G) :
    MovesMatchingComponents hH g := by
  intro c
  rcases small_component_vertices H hH c (hLe2 c) with ⟨i,hi⟩ | ⟨i,j,hij,_,hS⟩
  · have hc : compOf H hH i = c :=
      (Finset.mem_filter.mp (show i ∈ compSet H hH c by rw [hi]; simp)).2
    obtain ⟨m,hm,hMove⟩ := isolated_support_of_tilted_active_alphabet ctx H hH hDiag hNe hKern hLe2
      hCount lam hlo hhi hSlice k hk hAct g hg i (by change compSet H hH (compOf H hH i) = {i}; rwa [hc])
    exact ⟨compOf H hH m, by rw [hm,hi]; simp, by rw [hi,hm]; exact hMove⟩
  · have hTwo : (compSet H hH c).card = 2 := by rw [hS, Finset.card_pair hij]
    obtain ⟨π,hπ⟩ := tilted_edge_bijection_of_active_alphabet ctx H hH hDiag hNe hKern hLe2
      hCount lam hlo hhi hSlice k hk hAct g hg
    let d := π ⟨c,hTwo⟩
    exact ⟨d.1, d.2.trans hTwo.symm, hπ ⟨c,hTwo⟩⟩

private theorem monomial_moves_components_of_opposite_tilt
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hAct : ¬ HasDiagonalMediatorOrbit g) (hMono : IsR3SplitOrLocal h ∅) :
    MovesMatchingComponents hH h := by
  have hL := localLiftA_unitary_left h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).1
  obtain ⟨π,U,hU,hForm⟩ := monomial_columns_of_empty_split h hL hMono
  have hGraph := opposite_monomial_phase_iff ctx H hH hDiag hNe hKern lam hlo hhi hSlice
    g h hg hh hAct π U hU hForm
  intro c
  obtain ⟨i,rfl⟩ := compOf_surjective H hH c
  have hSet := map_component_of_phase_iff H hH π hGraph i
  refine ⟨compOf H hH (π i), by rw [← hSet, Finset.card_map], ?_⟩
  rw [← hSet]
  exact moveSupport_of_monomial_map h (mul_eq_one_comm.mp hL) π U hForm _

private theorem both_alphabets_move_matching
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0) (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hSome : (∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
      (∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)) :
    (∀ g, localLiftA g ∈ ctx.G → MovesMatchingComponents hH g) ∧
    (∀ g, localLiftB g ∈ ctx.G → MovesMatchingComponents hH g) := by
  have hK' := fun X => (swap_kernel ctx X).trans (hKern X)
  have hs : ctx.swap.swap = ctx := by cases ctx; rfl
  have mono (c : QuantumContext B) (hK : ∀ X, InQuantumShadowKernel c.ω.matrix c.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
      (g : SiteGate B) (hg : localLiftA g ∈ c.G) (hOff : HasDiagonalMediatorOrbit g) :
      IsR3SplitOrLocal g ∅ := by
    obtain ⟨i,j,k,l,he,hf,hc⟩ := three_edges_have_two H hH (by omega)
    exact siteA_monomial_of_two_edges c H hH hDiag hNe hK i j k l he hf hc g hg hOff
  constructor
  · intro g hg
    by_cases ha : ∃ k, localLiftA k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k
    · obtain ⟨k,hk,hAct⟩ := ha
      exact tilted_moves_components_of_active_alphabet ctx H hH hDiag hNe hKern hLe2 hCount
        lamA hloA hhiA hSliceA k g hk hAct hg
    · obtain ⟨k,hk,hAct⟩ := hSome.resolve_left ha
      have hB : localLiftB g ∈ ctx.swap.G := by
        apply (liftA_mem_swap_iff ctx.swap g).mp
        simpa only [hs] using hg
      exact monomial_moves_components_of_opposite_tilt ctx.swap H hH hDiag hNe hK'
        lamB hloB hhiB hSliceB k g ((liftA_mem_swap_iff ctx k).mpr hk) hB hAct
        (mono ctx hKern g hg (by by_contra hn; exact ha ⟨g,hg,hn⟩))
  · intro g hg
    by_cases hb : ∃ k, localLiftB k ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit k
    · obtain ⟨k,hk,hAct⟩ := hb
      exact tilted_moves_components_of_active_alphabet ctx.swap H hH hDiag hNe hK' hLe2 hCount
        lamB hloB hhiB hSliceB k g ((liftA_mem_swap_iff ctx k).mpr hk) hAct ((liftA_mem_swap_iff ctx g).mpr hg)
    · obtain ⟨k,hk,hAct⟩ := hSome.resolve_right hb
      exact monomial_moves_components_of_opposite_tilt ctx H hH hDiag hNe hKern
        lamA hloA hhiA hSliceA k g hk hg hAct
        (mono ctx.swap hK' g ((liftA_mem_swap_iff ctx g).mpr hg) (by by_contra hn; exact hb ⟨g,hg,hn⟩))

omit [Nonempty B] in
private theorem word_moves_whole_supports
    {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian) (word : List (LocalLetter B))
    (hLetters : ∀ l ∈ word, match l with
      | .siteA g => MovesMatchingComponents hH g
      | .siteB g => MovesMatchingComponents hH g)
    (c : GraphComp H hH) :
    ∃ d : GraphComp H hH, (compSet H hH d).card = (compSet H hH c).card ∧
      localCircuit word * wholeSupportProj (compSet H hH c) * (localCircuit word)ᴴ =
        wholeSupportProj (compSet H hH d) := by
  induction word generalizing c with
  | nil => exact ⟨c, rfl, by simp [localCircuit]⟩
  | cons l w ih =>
    have hLetter := hLetters l (by simp)
    have hOne : ∃ d : GraphComp H hH, (compSet H hH d).card = (compSet H hH c).card ∧
        l.toMatrix * wholeSupportProj (compSet H hH c) * l.toMatrixᴴ =
          wholeSupportProj (compSet H hH d) := by
      cases l with
      | siteA g =>
        obtain ⟨d,hd,h⟩ := hLetter c
        refine ⟨d,hd,?_⟩
        simpa only [LocalLetter.toMatrix, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
          HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, ← localLiftA_support] using congrArg localLiftA h
      | siteB g =>
        obtain ⟨d,hd,h⟩ := hLetter c
        refine ⟨d,hd,?_⟩
        simpa only [LocalLetter.toMatrix, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
          HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, siteSupport, localLiftB_kronecker,
          Matrix.one_kronecker_one] using congrArg localLiftB h
    obtain ⟨d,hd,hMove⟩ := hOne
    obtain ⟨e,he,hRest⟩ := ih (fun a ha => hLetters a (List.mem_cons_of_mem _ ha)) d
    refine ⟨e, he.trans hd, ?_⟩
    calc
      _ = localCircuit w * (l.toMatrix * wholeSupportProj (compSet H hH c) * l.toMatrixᴴ) *
          (localCircuit w)ᴴ := by simp only [localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hMove, hRest]

open private population_of_matrix_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

/-- With at least one active tilted alphabet, every literal admissible word
permutes the components and its population effects are diagonal on the
original bus. -/
theorem r3_tilted_tilted_ge3_edges_word_transport_and_population
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0) (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hSome : (∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
      (∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    (∃ π : GraphComp H hH ≃ GraphComp H hH, ∀ c,
      (compSet H hH (π c)).card = (compSet H hH c).card ∧
      localCircuit word * ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (compSet H hH c)) *
        (localCircuit word)ᴴ =
      (1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj (compSet H hH (π c))) ∧
    ∀ m i j, i ≠ j → compressedEffect ctx.ω.matrix (localCircuit word) m i j = 0 := by
  have hAll := both_alphabets_move_matching ctx H hH hDiag hNe hKern hLe2 hCount
    lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB hSome
  have hLetters : ∀ l ∈ word, match l with
      | .siteA g => MovesMatchingComponents hH g
      | .siteB g => MovesMatchingComponents hH g := by
    rintro (g | g) hg
    · exact hAll.1 g (hWord _ hg)
    · exact hAll.2 g (hWord _ hg)
  let W := localCircuit word
  have hW := localCircuit_mem_G_of_3B3 ctx word hWord
  have hU : Wᴴ * W = 1 := (ctx.hG_unit _ hW).1
  choose π hCard hMove using word_moves_whole_supports hH word hLetters
  have hInj : Function.Injective π := by
    intro c d he
    have hEqual : W * wholeSupportProj (compSet H hH c) * Wᴴ =
        W * wholeSupportProj (compSet H hH d) * Wᴴ := by
      dsimp only [W]
      rw [hMove c, hMove d, he]
    have hBack := congrArg (fun K => Wᴴ * K * W) hEqual
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one] at hBack
    rw [← Matrix.mul_assoc Wᴴ W (wholeSupportProj (compSet H hH c)),
      ← Matrix.mul_assoc Wᴴ W (wholeSupportProj (compSet H hH d)), hU, Matrix.one_mul, Matrix.one_mul,
      wholeSupportProj_diag, wholeSupportProj_diag] at hBack
    obtain ⟨i,hi⟩ := compSet_nonempty H hH c
    by_contra h
    have hj : i ∉ compSet H hH d := fun hm =>
      h ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hm).2)
    have he' := congrFun (congrFun hBack ((0,0),i)) ((0,0),i)
    simp [hi,hj] at he'
  refine ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hInj), fun c => ⟨hCard c, hMove c⟩⟩, ?_⟩
  have hZero (m i : Bus B) (h : compOf H hH m ≠ π (compOf H hH i)) :
      mediatorEntry W m i = 0 := by
    let c := compOf H hH i
    have he : wholeSupportProj (compSet H hH (π c)) * W = W * wholeSupportProj (compSet H hH c) := by
      rw [← hMove c]
      change W * wholeSupportProj (compSet H hH c) * Wᴴ * W = _
      rw [Matrix.mul_assoc (W * _), hU, Matrix.mul_one]
    rw [wholeSupportProj_diag, wholeSupportProj_diag] at he
    ext p q
    have hz := congrFun (congrFun he (p,m)) (q,i)
    have hm : m ∉ compSet H hH (π c) := fun h' => h (Finset.mem_filter.mp h').2
    have hi : i ∈ compSet H hH c := by simp [compSet, c]
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, hm, hi, mediatorEntry, eq_comm] using hz
  obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH (by omega)
  intro m i j hij
  obtain ⟨D,t,hD⟩ := compressedEffect_in_L_real ctx H hH hDiag hNe hKern W hW m
  have hRead (a b : Bus B) (hab : a ≠ b) (hm : compOf H hH m ≠ π (compOf H hH b))
      (hn : H a b ≠ 0) : (t : ℂ) = 0 := by
    have ht : compressedEffect ctx.ω.matrix W m a b = 0 := by
      have hp := population_of_matrix_unit ctx.ω.matrix W m b a
      rw [hZero m b hm, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero] at hp
      simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hp
    have heq := congrFun (congrFun hD a) b
    rw [ht] at heq
    have he' : (t : ℂ) * H a b = 0 := by simpa [Matrix.diagonal_apply_ne _ hab] using heq.symm
    exact (mul_eq_zero.mp he').resolve_right hn
  have hv := (compOf_eq_iff H hH u v).mpr
    (Relation.ReflTransGen.single ⟨fun h => he (h ▸ hDiag u),he⟩)
  have hy := (compOf_eq_iff H hH x y).mpr
    (Relation.ReflTransGen.single ⟨fun h => hf (h ▸ hDiag x),hf⟩)
  have ht : (t : ℂ) = 0 := by
    by_cases h : compOf H hH m = π (compOf H hH v)
    · refine hRead x y (fun e => hf (e ▸ hDiag x)) (fun e => hcd ?_) hf
      exact hv.trans ((hInj (h.symm.trans e)).trans hy.symm)
    · exact hRead u v (fun e => he (e ▸ hDiag u)) h he
  simpa [Matrix.diagonal_apply_ne _ hij, ht] using congrFun (congrFun hD i) j

omit [Nonempty B] in
private theorem moves_components_moves_isolated_column
    {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian) (g : SiteGate B) (hU : gᴴ * g = 1)
    (hMove : MovesMatchingComponents hH g) (i : Bus B) (hi : compSet H hH (compOf H hH i) = {i}) :
    ∃ m, compSet H hH (compOf H hH m) = {m} ∧ ∃ U : CMatrix Qubit Qubit,
      ∀ a n b, g (a,n) (b,i) = if n = m then U a b else 0 := by
  obtain ⟨d,hd,h⟩ := hMove (compOf H hH i)
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp (hd.trans (by rw [hi, Finset.card_singleton]))
  have hcomp : compOf H hH m = d :=
    (Finset.mem_filter.mp (show m ∈ compSet H hH d by rw [hm]; simp)).2
  rw [hi, hm] at h
  have hRel : siteSupport {m} * g = g * siteSupport {i} := by
    rw [← h, Matrix.mul_assoc (g * siteSupport {i}), hU, Matrix.mul_one]
  refine ⟨m, by rw [hcomp, hm], fun a b => g (a,m) (b,i), ?_⟩
  intro a n b
  by_cases hn : n = m
  · subst n
    simp
  · rw [if_neg hn]
    exact support_intertwiner_entries g {i} {m} hRel a b n i (by simp [hn])

/-- For two tilted slices and at least three phase edges, the real
phase-aligned edge probes alone suffice for full-word PPT. When either
alphabet is active, component transport pays all isolated probes. When both
are inactive, the whole word already has the diagonal-orbit return. -/
theorem r3_le2_tilted_tilted_ge3_edges_full_word_ppt_of_real_edge_probes
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lamA lamB : ℝ) (hloA : -1 < lamA) (hhiA : lamA < 0) (hloB : -1 < lamB) (hhiB : lamB < 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hEdge : ∀ i j : Bus B, i ≠ j → H i j ≠ 0 → ∀ a b : ℝ,
      let u : Bus B → ℂ := fun k => if k = i then (a : ℂ) else if k = j then H j i * (b : ℂ) else 0
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec u (star u)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  by_cases hSome : (∃ g, localLiftA g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g) ∨
      (∃ g, localLiftB g ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit g)
  · have hAll := both_alphabets_move_matching ctx H hH hDiag hNe hKern hLe2 hCount
      lamA lamB hloA hhiA hloB hhiB hSliceA hSliceB hSome
    apply r3_le2_full_word_ppt_of_real_edge_probes ctx H hH hDiag hNe hKern hLe2 word hWord _ hEdge ρ hρ
    intro i hi
    let good := fun j => compSet H hH (compOf H hH j) = {j}
    have hRoute : SiteBFactorRoute word {i} := by
      apply siteB_route_singletons word good _ _ i hi
      · intro g hg
        have hU := localLiftA_unitary_left g (ctx.hG_unit _ (hWord _ hg)).1
        exact moves_components_moves_isolated_column hH g hU (hAll.1 g (hWord _ hg))
      · intro g hg
        have hMem := (liftA_mem_swap_iff ctx g).mpr (hWord _ hg)
        have hU := localLiftA_unitary_left g (ctx.swap.hG_unit _ hMem).1
        exact moves_components_moves_isolated_column hH g hU (hAll.2 g (hWord _ hg))
    apply r3_support_ppt_of_siteB_factor_route ctx word {i} hRoute
    · rw [Matrix.single_eq_single_vecMulVec_single]
      let v : Bus B → ℂ := Pi.single i 1
      have hStar : star v = v := by
        ext j
        by_cases hj : j = i <;> simp [v,hj]
      change (Matrix.vecMulVec v v).PosSemidef
      simpa only [hStar] using Matrix.posSemidef_vecMulVec_self_star v
    · intro j k hk
      have hn : ¬(i = j ∧ i = k) := fun h => hk.elim
        (fun e => e (Finset.mem_singleton.mpr h.1.symm)) (fun e => e (Finset.mem_singleton.mpr h.2.symm))
      simp [hn]
  · apply r3_le2_full_word_ppt_of_inactive_sites ctx H hH hDiag hNe hKern hLe2
      ((hSliceA _).mpr (by simp)) ((hSliceA _).mpr (by simp))
      ((hSliceB _).mpr (by simp)) ((hSliceB _).mpr (by simp)) _ _ word hWord ρ hρ
    · intro g hg
      by_contra h
      exact hSome (Or.inl ⟨g,hg,h⟩)
    · intro g hg
      by_contra h
      exact hSome (Or.inr ⟨g,hg,h⟩)

omit [Nonempty B] in
private theorem monomial_B_orbit_entries
    (h : SiteGate B) (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0)
    (O : CMatrix Qubit Qubit) (i j : Bus B) :
    mediatorEntry ((localLiftB h)ᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) * localLiftB h) i j =
      if i = j then (1 : CMatrix Qubit Qubit) ⊗ₖ ((U i)ᴴ * O * U i) else 0 := by
  rw [B_monomial_sandwich_entry _ _ π U (liftB_monomial_mediatorEntry h π U hForm)]
  have he (x y : Bus B) :
      mediatorEntry (((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y =
        if x = y then (1 : CMatrix Qubit Qubit) ⊗ₖ O else 0 := by
    ext p q
    by_cases h : x = y <;> simp [mediatorEntry, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  rw [he]
  by_cases h : i = j
  · subst j
    simp only [if_true, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · simp [h, π.injective.ne h]

omit [Nonempty B] in
private theorem diagonal_orbit_eq_on_nonzero_commuting_block
    (K L : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (D : Bus B → CMatrix Qubit Qubit) (i j : Bus B) (S : CMatrix Qubit Qubit)
    (a b : Qubit) (hs : S a b ≠ 0)
    (hK : mediatorEntry K i j = S ⊗ₖ (1 : CMatrix Qubit Qubit))
    (hL : ∀ x y, mediatorEntry L x y =
      if x = y then (1 : CMatrix Qubit Qubit) ⊗ₖ D x else 0)
    (hc : K * L = L * K) :
    D j = D i := by
  have hKL : mediatorEntry (K * L) i j = S ⊗ₖ D j := by
    rw [mediatorEntry_mul, Finset.sum_eq_single j]
    · rw [hL, if_pos rfl, hK, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · intro x _ hx
      rw [hL, if_neg hx, Matrix.mul_zero]
    · simp
  have hLK : mediatorEntry (L * K) i j = S ⊗ₖ D i := by
    rw [mediatorEntry_mul, Finset.sum_eq_single i]
    · rw [hL, if_pos rfl, hK, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    · intro x _ hx
      rw [hL, if_neg hx.symm, Matrix.zero_mul]
    · simp
  have he : S ⊗ₖ D j = S ⊗ₖ D i := hKL.symm.trans ((congrArg (fun A => mediatorEntry A i j) hc).trans hLK)
  ext c d
  have hh := congrFun (congrFun he (a,c)) (b,d)
  change S a b * D j c d = S a b * D i c d at hh
  exact mul_left_cancel₀ hs hh

omit [Nonempty B] in
private theorem monomial_controls_proportional_of_commuting_orbits
    {H : CMatrix (Bus B) (Bus B)} {g h : SiteGate B} (hPC : IsPureChoiA H g)
    (hAct : ¬ HasDiagonalMediatorOrbit g)
    (π : Bus B ≃ Bus B) (U : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hForm : ∀ a m b i, h (a,m) (b,i) = if m = π i then U i a b else 0)
    (hComm : ∀ (P Q : CMatrix Qubit Qubit),
      Commute (localLiftA (gᴴ * (P ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g))
        ((localLiftB h)ᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ Q) ⊗ₖ
          (1 : CMatrix (Bus B) (Bus B))) * localLiftB h))
    (i j : Bus B) (hij : i ≠ j) (he : H i j ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ U j = z • U i := by
  obtain ⟨P,a,b,hn⟩ := pureChoi_has_active_edge hPC hAct i j hij he
  let A : SiteGate B := gᴴ * (P ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  apply r3_projective_unitary_of_offdiag_readouts (U j) (U i) (hU j) (hU i)
  intro Q c d _
  let L : CMatrix (Whole (Bus B)) (Whole (Bus B)) :=
    (localLiftB h)ᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ Q) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) * localLiftB h
  have hL (x y : Bus B) : mediatorEntry L x y =
      if x = y then (1 : CMatrix Qubit Qubit) ⊗ₖ ((U x)ᴴ * Q * U x) else 0 := by
    dsimp only [L]
    exact monomial_B_orbit_entries (B := B) h π U hForm Q x y
  have hc : localLiftA A * L = L * localLiftA A := by
    dsimp only [A,L]
    exact (hComm P Q).eq
  have he : (U j)ᴴ * Q * U j = (U i)ᴴ * Q * U i :=
    diagonal_orbit_eq_on_nonzero_commuting_block (localLiftA A) L (fun x => (U x)ᴴ * Q * U x)
      i j (siteBlock A i j) a b hn (liftA_mediatorEntry A i j) hL hc
  exact congrFun (congrFun he c) d

/-- With one active tilted alphabet and an opposite diagonal-orbit alphabet,
commutation of the pulled-back matter observables forces a uniform
opposite-site factor on each edge and gives full-word PPT. -/
theorem r3_le2_tilted_ge3_edges_ppt_of_inactive_B_commuting_orbits
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hLe2 : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hCount : 3 ≤ ((Finset.univ : Finset (GraphComp H hH)).filter
      (fun c => (compSet H hH c).card = 2)).card)
    (lam : ℝ) (hlo : -1 < lam) (hhi : lam < 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hAct : ¬ HasDiagonalMediatorOrbit g)
    (hOffB : ∀ h, localLiftB h ∈ ctx.G → HasDiagonalMediatorOrbit h)
    (hComm : ∀ h, localLiftB h ∈ ctx.G → ∀ (P Q : CMatrix Qubit Qubit),
      Commute (localLiftA (gᴴ * (P ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g))
        ((localLiftB h)ᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ Q) ⊗ₖ
          (1 : CMatrix (Bus B) (Bus B))) * localLiftB h))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hPC := r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lam hlo.le hhi hlo.ne' hSlice g hg
  have hKsw := fun X => (swap_kernel ctx X).trans (hKern X)
  obtain ⟨u,v,x,y,he,hf,hcd⟩ := three_edges_have_two H hH (by omega)
  have hUniform (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (c : GraphComp H hH) :
      ∃ (d : GraphComp H hH) (π : Bus B ≃ Bus B) (φ : Bus B → ℂ) (U : CMatrix Qubit Qubit),
        (∀ i ∈ compSet H hH c, π i ∈ compSet H hH d) ∧
        ∀ i ∈ compSet H hH c, ∀ m a b, h (a,m) (b,i) = if m = π i then U a b * φ i else 0 := by
    have hsw := (liftA_mem_swap_iff ctx h).mpr hh
    have hL := localLiftA_unitary_left h (ctx.swap.hG_unit _ hsw).1
    obtain ⟨π,V,hV,hForm⟩ := monomial_columns_of_empty_split h hL
      (siteA_monomial_of_two_edges ctx.swap H hH hDiag hNe hKsw u v x y he hf hcd h hsw (hOffB h hh))
    have hGraph := opposite_monomial_phase_iff ctx H hH hDiag hNe hKern
      lam hlo hhi hSlice g h hg hh hAct π V hV hForm
    obtain ⟨i,hi⟩ := compOf_surjective H hH c
    have hiMem : i ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hPivot (j : Bus B) (hj : j ∈ compSet H hH c) :
        ∃ z : ℂ, V j = z • V i := by
      by_cases hij : i = j
      · subst j
        exact ⟨1, by simp⟩
      have hEdge : H i j ≠ 0 := by
        rcases small_component_vertices H hH c (hLe2 c) with ⟨k,hSet⟩ | ⟨k,l,hkl,he,hSet⟩
        · rw [hSet] at hiMem hj
          exact (hij ((Finset.mem_singleton.mp hiMem).trans (Finset.mem_singleton.mp hj).symm)).elim
        · rw [hSet] at hiMem hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hiMem hj
          rcases hiMem with rfl | rfl <;> rcases hj with rfl | rfl
          · exact (hij rfl).elim
          · exact he
          · have heq := congrFun (congrFun hH.eq i) j
            simp only [Matrix.conjTranspose_apply] at heq
            exact heq ▸ star_ne_zero.mpr he
          · exact (hij rfl).elim
      obtain ⟨z,_,hz⟩ := monomial_controls_proportional_of_commuting_orbits hPC hAct π V hV
        hForm (hComm h hh) i j hij hEdge
      exact ⟨z,hz⟩
    let φ : Bus B → ℂ := fun j => if hj : j ∈ compSet H hH c then Classical.choose (hPivot j hj) else 0
    refine ⟨compOf H hH (π i),π,φ,V i,?_,?_⟩
    · intro j hj
      rw [← map_component_of_phase_iff H hH π hGraph i, hi]
      exact Finset.mem_map.mpr ⟨j,hj,rfl⟩
    · intro j hj m a b
      have hz := Classical.choose_spec (hPivot j hj)
      rw [hForm, hz]
      simp [φ,hj, Matrix.smul_apply, mul_comm]
  have hRoute : ∀ c : GraphComp H hH, SiteBFactorRoute word (compSet H hH c) := by
    intro c
    induction word generalizing c with
    | nil => exact SiteBFactorRoute.nil _
    | cons l w ih =>
      have hl := hWord l (by simp)
      have hTail := ih (fun k hk => hWord _ (List.mem_cons_of_mem _ hk))
      cases l with
      | siteA k =>
        obtain ⟨d,_,hd⟩ := tilted_moves_components_of_active_alphabet ctx H hH hDiag hNe hKern hLe2
          hCount lam hlo hhi hSlice g k hg hAct hl c
        exact SiteBFactorRoute.siteA_of_projector_transport k (localLiftA_unitary_left k (ctx.hG_unit _ hl).1)
          w _ _ hd (hTail d)
      | siteB h =>
        obtain ⟨d,π,φ,U,hm,hForm⟩ := hUniform h hl c
        exact SiteBFactorRoute.siteB_of_uniform_columns h w _ _ π φ U hm hForm (hTail d)
  apply r3_le2_full_word_ppt_of_factor_and_split_routes ctx H hH hDiag hNe hKern word hWord _ ρ hρ
  exact fun c => Or.inl (hRoute c)

end MatchingTransport

section MovingRelativeControls

open private embedMatrix embedMatrix_image trace_embed_whole relative_controls_skew_readout
  unit_phase_distinct_factor from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private theorem trace_population_after_matter_unitary
    (C : CMatrix Path Path) (hC : Cᴴ * C = 1)
    (Z : CMatrix (Whole Qubit) (Whole Qubit)) (k : Qubit) :
    (∑ p : Path, ((C ⊗ₖ (1 : CMatrix Qubit Qubit)) * Z *
      (C ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (p,k) (p,k)) = ∑ p : Path, Z (p,k) (p,k) := by
  let P := C ⊗ₖ (1 : CMatrix Qubit Qubit)
  let E := (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)
  change (∑ p : Path, (P * Z * Pᴴ) (p,k) (p,k)) = _
  rw [← trace_single_right_mul k (P * Z * Pᴴ), ← trace_single_right_mul k Z]
  change Matrix.trace (E * (P * Z * Pᴴ)) = Matrix.trace (E * Z)
  have h : Pᴴ * (E * P) = E := by
    simp only [P,E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hC]
  calc
    _ = Matrix.trace ((E * P * Z) * Pᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Pᴴ * (E * P)) * Z) := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private theorem trace_after_edge_mediator_unitary
    (R : CMatrix Qubit Qubit) (hR : Rᴴ * R = 1)
    (Z : CMatrix (Whole Qubit) (Whole Qubit)) :
    partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ R) * Z *
      ((1 : CMatrix Path Path) ⊗ₖ R)ᴴ) = partialTraceRight Z := by
  let F := (1 : CMatrix Path Path) ⊗ₖ R
  ext p q
  let O : CMatrix Path Path := Matrix.single q p 1
  let E := O ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hF : Fᴴ * (E * F) = E := by
    simp only [F,E,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hR]
  have ht : Matrix.trace (O * partialTraceRight (F * Z * Fᴴ)) =
      Matrix.trace (O * partialTraceRight Z) := by
    rw [trace_mul_partialTraceRight, trace_mul_partialTraceRight]
    change Matrix.trace (E * (F * Z * Fᴴ)) = Matrix.trace (E * Z)
    calc
      _ = Matrix.trace ((E * F * Z) * Fᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Fᴴ * (E * F)) * Z) := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF]
  change partialTraceRight (F * Z * Fᴴ) p q = _
  simpa only [O, Matrix.trace_single_mul, one_smul] using ht

omit [Nonempty B] in
private theorem edge_transport_after_incoming_frame
    (e f : Qubit ↪ Bus B) (ω : CMatrix Path Path)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (Q : CMatrix Qubit Qubit) (hQ : Qᴴ * Q = 1)
    (A V : CMatrix (Whole Qubit) (Whole Qubit))
    (hForm : W * incidence (onWhole e) = incidence (onWhole f) *
      (A * V * ((1 : CMatrix Path Path) ⊗ₖ Qᴴ))) :
    W * (ω ⊗ₖ embedMatrix e (Q * pauliY * Qᴴ)) * Wᴴ =
      embedMatrix (onWhole f) (A * (V * (ω ⊗ₖ pauliY) * Vᴴ) * Aᴴ) := by
  let D := (1 : CMatrix Path Path) ⊗ₖ Q
  have hD : Dᴴ * D = 1 := by
    simp only [D, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hQ, Matrix.one_kronecker_one]
  have hInp : ω ⊗ₖ (Q * pauliY * Qᴴ) = D * (ω ⊗ₖ pauliY) * Dᴴ := by
    simp only [D, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hForm' : W * incidence (onWhole e) = incidence (onWhole f) * (A * V * Dᴴ) := by
    simpa only [D, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using hForm
  rw [edge_transport_embed_output e f ω W _ hForm' (Q * pauliY * Qᴴ), hInp]
  congr 1
  have hCancel : (A * V * Dᴴ) * D = A * V := by rw [Matrix.mul_assoc, hD, Matrix.mul_one]
  calc
    _ = ((A * V * Dᴴ) * D) * (ω ⊗ₖ pauliY) * ((A * V * Dᴴ) * D)ᴴ := by
      simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = _ := by rw [hCancel]; simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]

/-- Two moving-edge restrictions with the same incoming skew and relative
A control exclude a nontrivial mixed overlap when the population probe
measures a nonzero real multiple of that overlap. The mixed word may end
in an arbitrary unitary mediator frame. -/
theorem r3_tilted_moving_relative_controls_no_overlap
    (ctx : QuantumContext B)
    (hA : (∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0) ∧
      (∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
        ∀ Y ∈ sliceSubspaceA_r3 ctx.ω.matrix, Matrix.trace (N * Y) = 0))
    (hB : (∀ N : CMatrix Qubit Qubit,
      (∀ Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix, Matrix.trace (N * Y) = 0) →
      Matrix.trace N = 0 → N = 0) ∧
      (∃ N : CMatrix Qubit Qubit, Matrix.trace N ≠ 0 ∧
        ∀ Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix, Matrix.trace (N * Y) = 0))
    (e f m : Qubit ↪ Bus B) (W P : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (hW : W ∈ ctx.G) (hP : P ∈ ctx.G)
    (Q T N R : CMatrix Qubit Qubit) (hQ : Qᴴ * Q = 1) (hT : Tᴴ * T = 1) (hR : Rᴴ * R = 1)
    (C D : CMatrix Path Path) (hC : Cᴴ * C = 1) (hD : Dᴴ * D = 1)
    (lam μ : Qubit → ℂ) (hLam : ∀ a, lam a * star (lam a) = 1)
    (hMu : ∀ a, μ a * star (μ a) = 1) (hContrast : μ 0 ≠ μ 1)
    (r : ℝ) (hr : r ≠ 0) (hAlign : N 0 0 * star (N 0 1) = (r : ℂ) * (T 0 0 * star (T 0 1)))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (embedMatrix e (Q * pauliY * Qᴴ)))
    (hForm : W * incidence (onWhole e) = incidence (onWhole f) *
      ((C ⊗ₖ R) * edgeRelativeControls T lam μ * ((1 : CMatrix Path Path) ⊗ₖ Qᴴ)))
    (hFormP : P * incidence (onWhole e) = incidence (onWhole m) *
      ((D ⊗ₖ (1 : CMatrix Qubit Qubit)) * edgeRelativeControls N lam (fun _ => 1) *
        ((1 : CMatrix Path Path) ⊗ₖ Qᴴ))) :
    T 0 0 * star (T 0 1) = 0 ∨ lam 0 = lam 1 := by
  let X := embedMatrix e (Q * pauliY * Qᴴ)
  let V := edgeRelativeControls T lam μ
  let Z := V * (ctx.ω.matrix ⊗ₖ pauliY) * Vᴴ
  let Vp := edgeRelativeControls N lam (fun _ => 1)
  let Zp := Vp * (ctx.ω.matrix ⊗ₖ pauliY) * Vpᴴ
  have hOut := edge_transport_after_incoming_frame e f ctx.ω.matrix W Q hQ (C ⊗ₖ R) V hForm
  have hOutP := edge_transport_after_incoming_frame e m ctx.ω.matrix P Q hQ
    (D ⊗ₖ (1 : CMatrix Qubit Qubit)) Vp hFormP
  have hPop := (ctx.hAnn P hP X hX).2 (m 0)
  rw [compressedEffect_trace_eq_diag_sum, hOutP] at hPop
  simp only [show ∀ p : Path, (p, m 0) = onWhole m (p,0) from fun _ => rfl, embedMatrix_image] at hPop
  change (∑ p : Path, ((D ⊗ₖ (1 : CMatrix Qubit Qubit)) * Zp *
    (D ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (p,0) (p,0)) = 0 at hPop
  rw [trace_population_after_matter_unitary D hD Zp 0] at hPop
  change (∑ p : Path, (Vp * (ctx.ω.matrix ⊗ₖ pauliY) * Vpᴴ) (p,0) (p,0)) = 0 at hPop
  rw [relative_controls_population_zero_row ctx.ω N lam (fun _ => 1)] at hPop
  have hReal := sub_eq_zero.mp ((mul_eq_zero.mp hPop).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  let z := star (T 0 0 * star (T 0 1)) *
    (reducedA_r3 ctx.ω.matrix 0 0 * lam 0 + reducedA_r3 ctx.ω.matrix 1 1 * lam 1)
  let zN := star (N 0 0 * star (N 0 1)) *
    (reducedA_r3 ctx.ω.matrix 0 0 * lam 0 + reducedA_r3 ctx.ω.matrix 1 1 * lam 1)
  have hrStar : star (r : ℂ) = (r : ℂ) := by simp
  have hScaleZ : zN = (r : ℂ) * z := by
    simp only [zN, z, hAlign, star_mul', hrStar]
    ring
  change star zN = zN at hReal
  rw [hScaleZ, star_mul', hrStar] at hReal
  have hz : star z = z := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) hReal
  have hRead := (ctx.hAnn W hW X hX).1
  rw [hOut, trace_embed_whole] at hRead
  let F := (1 : CMatrix Path Path) ⊗ₖ R
  let A := C ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hFactor : C ⊗ₖ R = A * F := by
    simp only [A,F,← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change partialTraceRight ((C ⊗ₖ R) * Z * (C ⊗ₖ R)ᴴ) = 0 at hRead
  have hRead' : partialTraceRight (A * (F * Z * Fᴴ) * Aᴴ) = 0 := by
    rw [hFactor] at hRead
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hRead
  have hCov : partialTraceRight (A * (F * Z * Fᴴ) * Aᴴ) = C * partialTraceRight Z * Cᴴ := by
    rw [show Aᴴ = Cᴴ ⊗ₖ (1 : CMatrix Qubit Qubit) by
      dsimp only [A]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]]
    change partialTraceRight ((C ⊗ₖ (1 : CMatrix Qubit Qubit)) * (F * Z * Fᴴ) *
      (Cᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))) = _
    rw [HeadlineShadowGQFTExclusion.partialTraceRight_conj_left, trace_after_edge_mediator_unitary R hR]
  rw [hCov] at hRead'
  have hRead0 : partialTraceRight Z = 0 := by
    have he := congrArg (fun M => Cᴴ * M * C) hRead'
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, hC, Matrix.mul_one] at he
    rwa [← Matrix.mul_assoc Cᴴ C, hC, Matrix.one_mul] at he
  apply r3_tilted_contrasts_excluded_by_aligned_population ctx.ω hA hB _ lam hLam _ hz
  intro a d b f hbf
  have he := congrFun (congrFun hRead0 (a,b)) (d,f)
  change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ pauliY) * Vᴴ) (a,b) (d,f) = 0 at he
  rw [relative_controls_skew_readout ctx.ω.matrix T hT lam μ (a,b) (d,f)] at he
  have he' := (mul_eq_zero.mp he).resolve_right (unit_phase_distinct_factor μ hMu hContrast b f hbf)
  change (-Complex.I) * ctx.ω.matrix (a,b) (d,f) *
    ((T 0 0 * star (T 0 1)) * star (lam d) - star (T 0 0 * star (T 0 1)) * lam a) = 0 at he'
  rw [mul_assoc] at he'
  have hz := (mul_eq_zero.mp he').resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hScale := congrArg (fun x : ℂ => x * lam d) hz
  have hD1 : star (lam d) * lam d = 1 := by rw [mul_comm, hLam]
  linear_combination hScale - ((T 0 0 * star (T 0 1)) * ctx.ω.matrix (a,b) (d,f)) * hD1

end MovingRelativeControls

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
