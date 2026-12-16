import SixBirdsQGGR.Verdict.OriginalDisjointCoverage
import Mathlib.Analysis.Matrix.PosDef

/-! The unchanged headline has a general disjoint-source exclusion from
certificate membership. Lawful canonical routes require reached dephasing,
and a fixed disjoint source cannot supply it at positive temporal Bell score. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineDisjointScope
open Process Mediation Packages ConcreteSemantics
open FixedMediatorWords (encoding_mul)

private def numerator (X : CMatrix Classification.Path Classification.Path) : ℝ :=
  (Matrix.trace (TemporalTest.chshOperator * X)).re

private theorem numerator_sum {ι : Type*} [Fintype ι]
    (X : ι → CMatrix Classification.Path Classification.Path) :
    numerator (∑ i, X i) = ∑ i, numerator (X i) := by
  simp [numerator, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem numerator_smul (p : ℝ) (X : CMatrix Classification.Path Classification.Path) :
    numerator (p • X) = p * numerator X := by
  simp [numerator, Matrix.trace_smul, Complex.real_smul]

private theorem local_density_coordinates (ρ : Density Qubit) :
    let y := -2 * (ρ.matrix 0 1).im
    let z := (ρ.matrix 0 0).re - (ρ.matrix 1 1).re
    Matrix.trace (TemporalTest.y * ρ.matrix) = (y : ℂ) ∧
      Matrix.trace (TemporalTest.z * ρ.matrix) = (z : ℂ) ∧ y^2 + z^2 ≤ 1 := by
  have h10 : ρ.matrix 1 0 = star (ρ.matrix 0 1) := by
    exact (ρ.positive.isHermitian.apply 1 0).symm
  have hi0 := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := 0))).2.symm
  have hi1 := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i := 1))).2.symm
  have htrace : (ρ.matrix 0 0).re + (ρ.matrix 1 1).re = 1 := by
    have hr := congrArg Complex.re ρ.trace_one
    simpa only [Matrix.trace, Fin.sum_univ_two, Complex.add_re, Complex.one_re] using hr
  have hdet := (Complex.nonneg_iff.mp ρ.positive.det_nonneg).1
  rw [Matrix.det_fin_two, h10] at hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, hi0, hi1, mul_zero, sub_zero] at hdet
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;>
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, TemporalTest.y,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, h10]; ring
  · apply Complex.ext <;>
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, TemporalTest.z,
        Classification.pauliZ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hi0, hi1]; ring
  · nlinarith [congrArg (fun x : ℝ => x^2) htrace, sq_nonneg ((ρ.matrix 0 1).re)]

private theorem product_bound (α β : Density Qubit) :
    |numerator (α.matrix ⊗ₖ β.matrix)| ≤ 2 := by
  let a := -2 * (α.matrix 0 1).im
  let b := (α.matrix 0 0).re - (α.matrix 1 1).re
  let c := -2 * (β.matrix 0 1).im
  let d := (β.matrix 0 0).re - (β.matrix 1 1).re
  obtain ⟨hay, hbz, hab⟩ := local_density_coordinates α
  obtain ⟨hcy, hdz, hcd⟩ := local_density_coordinates β
  change a^2 + b^2 ≤ 1 at hab
  change c^2 + d^2 ≤ 1 at hcd
  have hdisk : |a*c-b*d| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (a+c),sq_nonneg (b-d)],
     by nlinarith [sq_nonneg (a-c),sq_nonneg (b+d)]⟩
  have hroot : 1 ≤ Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hnum : numerator (α.matrix ⊗ₖ β.matrix) = (Real.sqrt 2)⁻¹ * (2 * (a*c-b*d)) := by
    rw [numerator, OriginalTOPlusCore.chsh_operator]
    simp only [Matrix.smul_mul, Matrix.sub_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_kronecker, hay, hbz, hcy, hdz]
    change (((Real.sqrt 2 : ℂ)⁻¹) * (2 * ((a : ℂ) * c - (b : ℂ) * d))).re = _
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    norm_num [Complex.mul_re, Complex.sub_re]
  rw [hnum, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (Real.sqrt 2)⁻¹ * (2 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdisk (by norm_num)) (inv_nonneg.mpr (by linarith))
    _ ≤ 2 := by
      rw [mul_one, inv_mul_eq_div]
      apply (div_le_iff₀ (by linarith : 0 < Real.sqrt 2)).mpr
      linarith

private theorem separable_numerator (X : CMatrix Classification.Path Classification.Path)
    (hX : Classification.SeparableMatrix X) : |numerator X| ≤ 2 := by
  obtain ⟨n,p,α,β,hp,hs,rfl⟩ := hX
  rw [numerator_sum]
  simp only [numerator_smul]
  calc
    _ ≤ ∑ i, |p i * numerator ((α i).matrix ⊗ₖ (β i).matrix)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (product_bound (α i) (β i)) (hp i)
    _ = 2 := by rw [← Finset.sum_mul, hs, one_mul]

private theorem local_product_channel
    (A B : CMatrix Qubit Qubit) (hA : IsEncoding A) (hB : IsEncoding B)
    (X : CMatrix Classification.Path Classification.Path) (hX : Classification.SeparableMatrix X) :
    Classification.SeparableMatrix ((A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨n,p,α,β,hp,hs,rfl⟩ := hX
  refine ⟨n,p,fun i => (α i).encode A hA, fun i => (β i).encode B hB,hp,hs,?_⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

private theorem branch_separable (s : TemporalSource) (c : Qubit)
    (ρ : Density Classification.Path) (hρ : Classification.SeparableMatrix ρ.matrix) :
    Classification.SeparableMatrix (orderBranch s c * ρ.matrix * (orderBranch s c)ᴴ) := by
  unfold orderBranch
  split_ifs
  · exact local_product_channel _ _ (encoding_mul _ _ s.b1.legal s.a1.legal)
      (encoding_mul _ _ s.b2.legal s.a2.legal) _ hρ
  · exact local_product_channel _ _ (encoding_mul _ _ s.a1.legal s.b1.legal)
      (encoding_mul _ _ s.a2.legal s.b2.legal) _ hρ

private theorem branch_trace (s : TemporalSource) (c : Qubit) (ρ : Density Classification.Path) :
    Matrix.trace (orderBranch s c * ρ.matrix * (orderBranch s c)ᴴ) = 1 := by
  have hu : IsEncoding (orderBranch s c) := by
    unfold orderBranch
    split_ifs
    · exact OriginalTOPlusCore.tensor_unitary _ _ (encoding_mul _ _ s.b1.legal s.a1.legal)
        (encoding_mul _ _ s.b2.legal s.a2.legal)
    · exact OriginalTOPlusCore.tensor_unitary _ _ (encoding_mul _ _ s.a1.legal s.b1.legal)
        (encoding_mul _ _ s.a2.legal s.b2.legal)
  exact (ρ.encode _ hu).trace_one

private theorem order_projected_mass (z c : Qubit) :
    let P := TemporalTest.orderProjector z
    Matrix.trace (P * Matrix.single c c (1 : ℂ) * Pᴴ) = 1/2 := by
  fin_cases z <;> fin_cases c <;>
    norm_num [TemporalTest.orderProjector, Classification.plusDensity, Matrix.one_apply,
      Matrix.sub_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem selected_controlled (z : Qubit)
    (X : Qubit → CMatrix Classification.Path Classification.Path) :
    let K := TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)
    partialTraceRight ((K * ControlledSchur.controlled X * Kᴴ).submatrix
      (Equiv.prodComm Qubit Classification.Path).symm (Equiv.prodComm Qubit Classification.Path).symm) =
        ∑ c, (1/2 : ℂ) • X c := by
  let P := TemporalTest.orderProjector z
  let I : CMatrix Classification.Path Classification.Path := 1
  let E : Qubit → CMatrix Qubit Qubit := fun c => Matrix.single c c 1
  have hX : ControlledSchur.controlled X = ∑ c, E c ⊗ₖ X c := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i=j
    · subst j
      simp [ControlledSchur.controlled, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        E, Matrix.single_apply]
    · have h (c : Qubit) : E c i j = 0 := by
        simp only [E, Matrix.single_apply]
        split_ifs with he
        · exact (hij (he.1.symm.trans he.2)).elim
        · rfl
      simp [ControlledSchur.controlled, Matrix.sum_apply, Matrix.kroneckerMap_apply, hij, h]
  have hM : (P ⊗ₖ I) * ControlledSchur.controlled X * (P ⊗ₖ I)ᴴ =
      ∑ c, (P * E c * Pᴴ) ⊗ₖ X c := by
    rw [hX, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_kronecker]
    simp only [← Matrix.mul_kronecker_mul, I, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  change partialTraceRight (((P ⊗ₖ I) * ControlledSchur.controlled X * (P ⊗ₖ I)ᴴ).submatrix
    (Equiv.prodComm Qubit Classification.Path).symm (Equiv.prodComm Qubit Classification.Path).symm) = _
  rw [hM]
  ext a b
  simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ i, (P * E c * Pᴴ) i i * X c a b) = _
  rw [← Finset.sum_mul]
  change Matrix.trace (P * E c * Pᴴ) * X c a b = _
  rw [order_projected_mass]

private theorem diagonal_selection (m : Model) (z : Qubit)
    (hL : ZychPrimitiveLaw m.temporal)
    (hd : diagonalControl (FrozenCarrier.orderControl m.core m.point).matrix =
      (FrozenCarrier.orderControl m.core m.point).matrix) :
    temporalSelected m m.point z =
      ∑ c, (((FrozenCarrier.orderControl m.core m.point).matrix c c).re / 2) •
        (orderBranch m.temporal c * m.point.matter.matrix * (orderBranch m.temporal c)ᴴ) := by
  let σ := FrozenCarrier.orderControl m.core m.point
  let R := m.point.matter.matrix
  let U := orderBranch m.temporal
  have hinput : σ.matrix ⊗ₖ R = ControlledSchur.controlled (fun c => σ.matrix c c • R) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hab : a=b
    · subst b
      simp [ControlledSchur.controlled, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    · have hz : σ.matrix a b = 0 := by
        rw [← hd]
        simp [diagonalControl, hab]
      simp [ControlledSchur.controlled, Matrix.kroneckerMap_apply, hab, hz]
  have ht : (temporalDensity m m.point).matrix =
      ControlledSchur.controlled (fun c => σ.matrix c c • (U c * R * (U c)ᴴ)) := by
    change m.temporal.operation * (σ.matrix ⊗ₖ R) * m.temporal.operationᴴ = _
    rw [hL.1, hinput, ControlledSchur.controlled_adjoint, ControlledSchur.controlled_mul,
      ControlledSchur.controlled_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, U]
  unfold temporalSelected
  rw [ht, selected_controlled]
  apply Finset.sum_congr rfl
  intro c _
  have hre : σ.matrix c c = ((σ.matrix c c).re : ℂ) := by
    have h := σ.positive.diag_nonneg (i := c)
    exact Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm
  rw [smul_smul]
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [← hre]
  ring

/-- Under the literal temporal law, classical order weights can only mix
the locally transformed separable matter states, including both D outcomes. -/
theorem diagonal_order_not_positive (m : Model)
    (hL : ZychPrimitiveLaw m.temporal)
    (hρ : Classification.SeparableMatrix m.point.matter.matrix)
    (hd : diagonalControl (FrozenCarrier.orderControl m.core m.point).matrix =
      (FrozenCarrier.orderControl m.core m.point).matrix) :
    ¬ temporalCompatible .pos m := by
  rintro ⟨z,_,hpos⟩
  let σ := FrozenCarrier.orderControl m.core m.point
  let p : Qubit → ℝ := fun c => (σ.matrix c c).re
  let R := fun c => orderBranch m.temporal c * m.point.matter.matrix * (orderBranch m.temporal c)ᴴ
  have hp (i : Qubit) : 0 ≤ p i := (Complex.nonneg_iff.mp (σ.positive.diag_nonneg (i := i))).1
  have hs : ∑ c, p c = 1 := by
    simpa only [p, Matrix.trace, Complex.re_sum, Complex.one_re] using congrArg Complex.re σ.trace_one
  have hsel : temporalSelected m m.point z = ∑ c, (p c / 2) • R c :=
    diagonal_selection m z hL hd
  have hm : bellMass m m.point z = 1/2 := by
    change (Matrix.trace (temporalSelected m m.point z)).re = _
    rw [hsel]
    simp only [Matrix.trace_sum, Matrix.trace_smul, R, branch_trace, Complex.real_smul,
      mul_one, Complex.re_sum, Complex.ofReal_re]
    rw [← Finset.sum_div, hs]
  have hn : |numerator (temporalSelected m m.point z)| ≤ 1 := by
    rw [hsel, numerator_sum]
    simp only [numerator_smul]
    calc
      _ ≤ ∑ i, |p i / 2 * numerator (R i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i / 2 * 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hpi := div_nonneg (hp i) (by norm_num : (0 : ℝ) ≤ 2)
        rw [abs_mul, abs_of_nonneg hpi]
        exact mul_le_mul_of_nonneg_left
          (separable_numerator _ (branch_separable _ _ _ hρ)) hpi
      _ = ∑ i, p i := by apply Finset.sum_congr rfl; intro i _; ring
      _ = 1 := hs
  have hb : |bellScore m m.point z| ≤ 2 := by
    change |numerator (temporalSelected m m.point z) / bellMass m m.point z| ≤ 2
    rw [hm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    linarith
  norm_num [TemporalTest.scoreError] at hpos
  linarith

/-- Reached-object closure makes a fixed disjoint order state diagonal.
The recovered preparation need not have the same target as the point. -/
theorem disjoint_order_diagonal_of_lawful (m : Model) (r : Row)
    (p : Density Qubit) (ho : m.core.order = .disjoint p)
    (h : LawfulCompatible r m) :
    diagonalControl p.matrix = p.matrix := by
  obtain ⟨hm,d,hd⟩ := h
  let j := actualState m ⟨m.point,hm.1.2.1⟩
  have matched := hd.1
  have hL : d.L = represented m := matched.2.2.2.2.1
  have hroute : d.laws.routeUA = dephaseObject m := matched.2.2.2.2.2.2.2.1
  let k := runWord d.action d.routeWordA j
  have hk := hd.2.2.2.2.1.1 j
  change d.laws.routeUA (d.L j) = d.L k at hk
  rw [hL, hroute] at hk
  have hphase : dephase k.val.2 = k.val.2 := by
    have he := congrArg Prod.snd hk.symm
    change k.val.2 = dephase j.val.2 at he
    rw [he, dephase_idempotent]
  obtain ⟨q,hq⟩ := k.property
  rw [← hq] at hphase
  have hp : FrozenCarrier.orderControl m.core q.val = p := by
    unfold FrozenCarrier.orderControl
    rw [ho]
  change dephase (switch q.val.target (FrozenCarrier.orderControl m.core q.val).matrix) =
    switch q.val.target (FrozenCarrier.orderControl m.core q.val).matrix at hphase
  rw [hp, dephase_switch] at hphase
  exact switch_injective q.val.target q.val.target_normalized hphase

/-- No disjoint source in the frozen positive-temporal headline is a lawful
refinement, regardless of comparator, preparations, menu size or capacity. -/
theorem disjoint_headline_not_lawful (κ : Comparator) (m : Model)
    (p : Density Qubit) (ho : m.core.order = .disjoint p) :
    ¬ LawfulCompatible (OriginalDisjointControl.row κ) m := by
  intro h
  have ht := h.1.2.1.2.2.2.1
    (by change (Tri.pos : Tri) ≠ .unknown; decide)
  have hp : FrozenCarrier.orderControl m.core m.point = p := by
    unfold FrozenCarrier.orderControl
    rw [ho]
  apply diagonal_order_not_positive m ht.1 ht.2.2 _ h.1.2.2.2.2.1
  rw [hp]
  exact disjoint_order_diagonal_of_lawful m _ p ho h

/-- A universal model-class exclusion for the same frozen headline.
The existence of one legitimate same-system refinement separately
excludes FORECLOSURE as a label on the whole row. -/
theorem disjoint_headline_no_certificate (κ : Comparator) (m : Model)
    (p : Density Qubit) (ho : m.core.order = .disjoint p)
    (hm : m ∈ B (OriginalDisjointControl.row κ)) (label : Label) :
    ¬ certificate (OriginalDisjointControl.row κ) label m := by
  cases label with
  | join =>
    intro h
    obtain ⟨n,e,he,_⟩ := h.1
    rw [ho] at he
    cases he
  | shadowQ =>
    intro h
    exact disjoint_headline_not_lawful κ m p ho ⟨hm,h.2.1⟩
  | shadowG =>
    intro h
    exact disjoint_headline_not_lawful κ m p ho ⟨hm,h.2.1⟩
  | foreclosure => exact OriginalDisjointCoverage.no_foreclosure κ

/-- The retained same-system law is necessary for every certified model of
the original headline, including either shadow. -/
theorem headline_certificate_has_shared_word (κ : Comparator) (m : Model)
    (hm : m ∈ B (OriginalDisjointControl.row κ)) (label : Label)
    (hlabel : certificate (OriginalDisjointControl.row κ) label m) :
    SharedWordLaw m := by
  cases ho : m.core.order with
  | shared rest e =>
    have ht := hm.2.1.2.2.2.1
      (by change (Tri.pos : Tri) ≠ .unknown; decide)
    simpa only [TemporalAttachmentLaw, ho] using ht.2.1
  | disjoint p => exact (disjoint_headline_no_certificate κ m p ho hm label hlabel).elim

/-- The support set can be computed on shared-word candidates. The frozen
coverage test still quantifies over the original compatible model universe. -/
theorem headline_support_iff_shared_witness (κ : Comparator) (label : Label) :
    label ∈ V (OriginalDisjointControl.row κ) ↔
      ∃ m, m ∈ B (OriginalDisjointControl.row κ) ∧ SharedWordLaw m ∧
        certificate (OriginalDisjointControl.row κ) label m := by
  constructor
  · rintro ⟨m, hm, hc⟩
    exact ⟨m, hm, headline_certificate_has_shared_word κ m hm label hc, hc⟩
  · rintro ⟨m, hm, _, hc⟩
    exact ⟨m, hm, hc⟩

end SixBirdsQGGR.Verdict.HeadlineDisjointScope
