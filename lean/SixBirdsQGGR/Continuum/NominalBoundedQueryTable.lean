import SixBirdsQGGR.Continuum.ActualCorrelatedPayload
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Basic
import SixBirdsQGGR.Stage2.NativeD3Bridge
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! SOURCE ONLY. Uniform bounds for the ORIGINAL trusted-lab quantum testers
on the full finite native Wire matrix carrier, in the Elementwise norm.
All word lengths, public outcomes, hidden Kraus labels and Fin16 final questions
are retained. Nominal conditional returns below use the actual nominal flag
normalizer theorem; no assertion is made for arbitrary continued contexts.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.NominalTrustedQueryNorm
open Process
open Operational

/-- PSD plus actual diagonal bounds controls every complex entry, including
singular matrices; no operator-bound field is supplied. -/
theorem psd_entry_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : CMatrix I I) (hA : A.PosSemidef)
    (hd : ∀ i, (A i i).re ≤ 1) (i j : I) : ‖A i j‖ ≤ 1 := by
  let f : Fin 2 → I := fun k => if k = 0 then i else j
  have hp := hA.submatrix f
  have hdet := (Complex.nonneg_iff.mp hp.det_nonneg).1
  have hi := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
  have hj := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).1
  have hi0 : (A i i).im = 0 :=
    (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).2.symm
  have hj0 : (A j j).im = 0 :=
    (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).2.symm
  have hji : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, f, if_pos rfl,
    show (1 : Fin 2) ≠ 0 by decide, if_true, if_false, hji, Complex.sub_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hi0, hj0] at hdet
  have hprod : (A i i).re * (A j j).re ≤ 1 :=
    (mul_le_mul (hd i) (hd j) hj (by norm_num)).trans (by norm_num)
  have hsq : ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hdet]
  nlinarith [norm_nonneg (A i j)]

/-- The selected word branch is trace-nonincreasing: positivity and the
actual total trusted-word TP identity bound each of its diagonal entries. -/
theorem word_choi_diagonal_bound (P : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (a x : Qubit) :
    (TrustedLab.wordChoi P w (a,x) (a,x)).re ≤ 1 := by
  have hn (v : TrustedLab.Outcomes P) (y : Qubit) :
      0 ≤ (TrustedLab.wordChoi P v (a,y) (a,y)).re :=
    (Complex.nonneg_iff.mp (TrustedLab.word_choi_positive P v).diag_nonneg).1
  have ht : (∑ y : Qubit, ∑ v : TrustedLab.Outcomes P,
      (TrustedLab.wordChoi P v (a,y) (a,y)).re) = 1 := by
    have h := congrArg Complex.re (TrustedLab.word_total_tp P a a)
    simpa only [Matrix.sum_apply, Complex.re_sum, if_pos rfl, Complex.one_re] using h
  calc
    _ ≤ ∑ v : TrustedLab.Outcomes P,
        (TrustedLab.wordChoi P v (a,x) (a,x)).re :=
      Finset.single_le_sum (fun v _ => hn v x) (Finset.mem_univ w)
    _ ≤ ∑ y : Qubit, ∑ v : TrustedLab.Outcomes P,
        (TrustedLab.wordChoi P v (a,y) (a,y)).re :=
      Finset.single_le_sum
        (fun y _ => Finset.sum_nonneg (fun v _ => hn v y)) (Finset.mem_univ x)
    _ = 1 := ht

theorem word_choi_entry_bound (P : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (i j : Qubit × Qubit) :
    ‖TrustedLab.wordChoi P w i j‖ ≤ 1 :=
  psd_entry_bound _ (TrustedLab.word_choi_positive P w)
    (fun p => word_choi_diagonal_bound P w p.1 p.2) i j

theorem final_effect_diagonal_bound (r : LocalFrame.Setting) (o : Qubit)
    (i : Qubit × Qubit) : (LocalFrame.finalEffect r o i i).re ≤ 1 := by
  have hn (b : Qubit) : 0 ≤ (LocalFrame.finalEffect r b i i).re :=
    (Complex.nonneg_iff.mp (LocalFrame.final_positive r b).diag_nonneg).1
  have ht : (∑ b : Qubit, (LocalFrame.finalEffect r b i i).re) = 1 := by
    have h := congrArg (fun M : Choi => (M i i).re) (LocalFrame.final_complete r)
    simpa only [Matrix.sum_apply, Complex.re_sum, Matrix.one_apply,
      if_pos rfl, Complex.one_re] using h
  calc
    _ ≤ ∑ b : Qubit, (LocalFrame.finalEffect r b i i).re :=
      Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ o)
    _ = 1 := ht

theorem final_effect_entry_bound (r : LocalFrame.Setting) (o : Qubit)
    (i j : Qubit × Qubit) : ‖LocalFrame.finalEffect r o i j‖ ≤ 1 :=
  psd_entry_bound _ (LocalFrame.final_positive r o)
    (final_effect_diagonal_bound r o) i j

/-- Literal coefficients of the original bornFinal contraction, not a
replacement tester alphabet. -/
def tester (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) :
    CMatrix (Lab × (Qubit × Qubit)) (Lab × (Qubit × Qubit)) :=
  labTest (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) ⊗ₖ
    LocalFrame.finalEffect r o

theorem tester_entry_bound (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit)
    (i j : Lab × (Qubit × Qubit)) : ‖tester P Q w v r o i j‖ ≤ 1 := by
  change ‖(TrustedLab.wordChoi P w (i.1.1,i.1.2.1) (j.1.1,j.1.2.1) *
      TrustedLab.wordChoi Q v (i.1.2.2.1,i.1.2.2.2) (j.1.2.2.1,j.1.2.2.2)) *
      LocalFrame.finalEffect r o i.2 j.2‖ ≤ 1
  rw [norm_mul, norm_mul]
  have hP := word_choi_entry_bound P w (i.1.1,i.1.2.1) (j.1.1,j.1.2.1)
  have hQ := word_choi_entry_bound Q v (i.1.2.2.1,i.1.2.2.2) (j.1.2.2.1,j.1.2.2.2)
  have hE := final_effect_entry_bound r o i.2 j.2
  exact (mul_le_mul
    (mul_le_mul hP hQ (norm_nonneg _) (by norm_num)) hE
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem trace_pairing_bound {I : Type*} [Fintype I]
    (T D : CMatrix I I) (R : ℝ)
    (hT : ∀ i j, ‖T i j‖ ≤ 1) (hD : ∀ i j, ‖D i j‖ ≤ R) :
    ‖Matrix.trace (T * D)‖ ≤ (Fintype.card I : ℝ)^2 * R := by
  calc
    _ = ‖∑ i : I, ∑ j : I, T i j * D j i‖ := rfl
    _ ≤ ∑ i : I, ‖∑ j : I, T i j * D j i‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, ∑ j : I, ‖T i j * D j i‖ :=
      Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : I, ∑ _j : I, R := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact (mul_le_mul (hT i j) (hD j i) (norm_nonneg _) (by norm_num)).trans_eq
        (one_mul R)
    _ = (Fintype.card I : ℝ)^2 * R := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- ONE numerical constant for every trusted word, outcome and Fin16 setting,
on the entire complex 64-by-64 native matrix space, with its Elementwise norm. -/
theorem bornFinal_uniform_bound (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) (D : CMatrix Wire Wire) :
    ‖bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
      (LocalFrame.finalEffect r o) D‖ ≤ 4096 * ‖D‖ := by
  have h := trace_pairing_bound (tester P Q w v r o)
    (D.submatrix splitWire.symm splitWire.symm) ‖D‖
    (tester_entry_bound P Q w v r o)
    (fun i j => Matrix.norm_entry_le_entrywise_sup_norm D
      (i := splitWire.symm i) (j := splitWire.symm j))
  change ‖bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
    (LocalFrame.finalEffect r o) D‖ ≤ _ at h
  have hc : (Fintype.card (Lab × (Qubit × Qubit)) : ℝ)^2 = 4096 := by
    dsimp only [Lab, Qubit]
    norm_num only [Fintype.card_prod, Fintype.card_fin]
  rw [hc] at h
  exact h

def queryLinear (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : CMatrix Wire Wire →ₗ[ℝ] ℝ where
  toFun D := (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
    (LocalFrame.finalEffect r o) D).re
  map_add' D E := by
    have hsub :
        (D + E).submatrix splitWire.symm splitWire.symm =
          D.submatrix splitWire.symm splitWire.symm +
          E.submatrix splitWire.symm splitWire.symm := by
      ext i j
      rfl
    change (Matrix.trace (tester P Q w v r o *
      (D + E).submatrix splitWire.symm splitWire.symm)).re =
        (Matrix.trace (tester P Q w v r o *
          D.submatrix splitWire.symm splitWire.symm)).re +
        (Matrix.trace (tester P Q w v r o *
          E.submatrix splitWire.symm splitWire.symm)).re
    rw [hsub, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' t D := by
    have hsub :
        (t • D).submatrix splitWire.symm splitWire.symm =
          t • D.submatrix splitWire.symm splitWire.symm := by
      ext i j
      rfl
    change (Matrix.trace (tester P Q w v r o *
      (t • D).submatrix splitWire.symm splitWire.symm)).re =
        t • (Matrix.trace (tester P Q w v r o *
          D.submatrix splitWire.symm splitWire.symm)).re
    rw [hsub, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]

theorem queryLinear_bound (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) (D : CMatrix Wire Wire) :
    ‖queryLinear P Q w v r o D‖ ≤ 4096 * ‖D‖ := by
  simpa only [Real.norm_eq_abs] using
    (Complex.abs_re_le_norm _).trans (bornFinal_uniform_bound P Q w v r o D)

def queryMap (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : CMatrix Wire Wire →L[ℝ] ℝ :=
  (queryLinear P Q w v r o).mkContinuous 4096 (queryLinear_bound P Q w v r o)

theorem queryMap_apply (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) (D : CMatrix Wire Wire) :
    queryMap P Q w v r o D =
      (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
        (LocalFrame.finalEffect r o) D).re := rfl

theorem queryMap_norm_bound (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) : ‖queryMap P Q w v r o‖ ≤ 4096 :=
  (queryLinear P Q w v r o).mkContinuous_norm_le (by norm_num)
    (queryLinear_bound P Q w v r o)

theorem readout_difference_bound (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) (D E : CMatrix Wire Wire) :
    |(bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
      (LocalFrame.finalEffect r o) D).re -
      (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
        (LocalFrame.finalEffect r o) E).re| ≤ 4096 * ‖D-E‖ := by
  have h := queryLinear_bound P Q w v r o (D-E)
  rw [map_sub] at h
  simpa only [Real.norm_eq_abs] using h

/-- All original native nominal questions are controlled, not just tomography
entries. No spectral floor is needed for comparison of the conditional matrices. -/
theorem nominal_quantum_difference_bound (a b : Operational.Experiments.Physical.Nominal.Carrier) (c : Qubit)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P)
    (v : TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    |Operational.Experiments.Physical.Nominal.quantum a c P Q w v r o - Operational.Experiments.Physical.Nominal.quantum b c P Q w v r o| ≤
      4096 * ‖Operational.Experiments.Physical.Nominal.quantumMatrix a c - Operational.Experiments.Physical.Nominal.quantumMatrix b c‖ := by
  rw [Operational.Experiments.Physical.Nominal.quantum_return, Operational.Experiments.Physical.Nominal.quantum_return]
  exact readout_difference_bound P Q w v r o _ _

theorem retained_context_floor (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : ActualCorrelatedStages.SourceMatrices) (hA : A ∈ ActualCorrelatedStages.compatible) (c : Qubit)
    (eta : ℝ) (hfloor : eta ≤ (ActualCorrelatedStages.control n (A n) c c).re)
    (P Q : List TrustedLab.Symbol) (r : LocalFrame.Setting) :
    eta ≤ History.ContinuationReadouts.normalizer
      (ActualCorrelatedStages.retainedNominal n psi hpsi A hA).val c P Q r := by
  rw [ActualCorrelatedStages.retainedNominal_context_normalizer]
  have h := congrArg Complex.re (ActualCorrelatedStages.retainedNominal_geometry n psi hpsi A hA c)
  have he : Operational.Experiments.Physical.Nominal.geometry (ActualCorrelatedStages.retainedNominal n psi hpsi A hA) c =
      (ActualCorrelatedStages.control n (A n) c c).re := by
    exact h
  rw [he]
  exact hfloor

/-- The real positive source flag margin makes the actual nominal conditional
comb exactly the original branch; it is not a full-joint Loewner floor. -/
theorem retained_quantum_branch (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : ActualCorrelatedStages.SourceMatrices) (hA : A ∈ ActualCorrelatedStages.compatible) (c : Qubit)
    (eta : ℝ) (heta : 0 < eta) (hfloor : eta ≤ (ActualCorrelatedStages.control n (A n) c c).re)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P)
    (v : TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    Operational.Experiments.Physical.Nominal.quantum (ActualCorrelatedStages.retainedNominal n psi hpsi A hA) c P Q w v r o =
      (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
        (LocalFrame.finalEffect r o) (Process.branch psi c)).re := by
  have hc : ActualCorrelatedStages.control n (A n) c c ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hfloor
    linarith
  rw [ActualCorrelatedStages.retainedNominal_all_queries, ActualCorrelatedStages.original_switch_return,
    conditionalComb_switch_nonzero psi hpsi _ c hc]

/-- Uniform all-word nominal comparison after the genuine growing-source
discard return. The bound has no spectator dimension or word-length factor. -/
theorem retained_quantum_difference_bound
    (n m : ℕ) (psi phi : Qubit → ℂ) (hpsi : Normalized psi) (hphi : Normalized phi)
    (A B : ActualCorrelatedStages.SourceMatrices) (hA : A ∈ ActualCorrelatedStages.compatible) (hB : B ∈ ActualCorrelatedStages.compatible)
    (c : Qubit) (eta : ℝ) (heta : 0 < eta)
    (hfloorA : eta ≤ (ActualCorrelatedStages.control n (A n) c c).re)
    (hfloorB : eta ≤ (ActualCorrelatedStages.control m (B m) c c).re)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P)
    (v : TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    |Operational.Experiments.Physical.Nominal.quantum (ActualCorrelatedStages.retainedNominal n psi hpsi A hA) c P Q w v r o -
      Operational.Experiments.Physical.Nominal.quantum (ActualCorrelatedStages.retainedNominal m phi hphi B hB) c P Q w v r o| ≤
      4096 * ‖Process.branch psi c - Process.branch phi c‖ := by
  rw [retained_quantum_branch n psi hpsi A hA c eta heta hfloorA,
    retained_quantum_branch m phi hphi B hB c eta heta hfloorB]
  exact readout_difference_bound P Q w v r o _ _

end SixBirdsQGGR.Continuum.NominalTrustedQueryNorm

#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.word_choi_entry_bound
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.tester_entry_bound
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.bornFinal_uniform_bound
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.queryMap_norm_bound
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.nominal_quantum_difference_bound
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.retained_context_floor
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.retained_quantum_branch
#print axioms SixBirdsQGGR.Continuum.NominalTrustedQueryNorm.retained_quantum_difference_bound

-- P3773_EXTENSION_BEGIN

/-! A genuine bounded table for the SAME original dependent question indices.
Finite conditional matrices are inputs; every unbounded-length question is an
output coordinate. Infinite-table analyticity below uses the derived CLM, not
a pointwise-to-uniform analytic inference. -/
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise Topology ContDiff
open Filter

namespace SixBirdsQGGR.Continuum.NominalBoundedQueryTable
open Process Operational NominalTrustedQueryNorm

/-- Only actual question data: no bound, return, validity or target is a field. -/
structure Question where
  flag : Qubit
  P : List TrustedLab.Symbol
  Q : List TrustedLab.Symbol
  w : TrustedLab.Outcomes P
  v : TrustedLab.Outcomes Q
  r : LocalFrame.Setting
  o : Qubit

/-- The two ACTUAL conditional Wire matrices, with their finite maximum norm. -/
abbrev FlagMatrices := Qubit → CMatrix Wire Wire

/-- Supremum norm over ALL actual questions; no topology on a word index is
substituted for this norm. -/
abbrev Table := lp (fun _ : Question => ℝ) (⊤ : ENNReal)

theorem coordinate_bound (D : FlagMatrices) (x : Question) :
    ‖queryLinear x.P x.Q x.w x.v x.r x.o (D x.flag)‖ ≤ 4096 * ‖D‖ :=
  (queryLinear_bound x.P x.Q x.w x.v x.r x.o (D x.flag)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm D x.flag) (by norm_num))

theorem table_mem (D : FlagMatrices) :
    Memℓp (fun x : Question => queryLinear x.P x.Q x.w x.v x.r x.o (D x.flag))
      (⊤ : ENNReal) := by
  apply memℓp_infty
  refine ⟨4096 * ‖D‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact coordinate_bound D x

def table (D : FlagMatrices) : Table :=
  ⟨(fun x => queryLinear x.P x.Q x.w x.v x.r x.o (D x.flag)), table_mem D⟩

theorem table_add (D E : FlagMatrices) : table (D+E) = table D + table E := by
  apply lp.ext
  funext x
  exact (queryLinear x.P x.Q x.w x.v x.r x.o).map_add (D x.flag) (E x.flag)

theorem table_smul (t : ℝ) (D : FlagMatrices) : table (t • D) = t • table D := by
  apply lp.ext
  funext x
  exact (queryLinear x.P x.Q x.w x.v x.r x.o).map_smul t (D x.flag)

theorem table_bound (D : FlagMatrices) : ‖table D‖ ≤ 4096 * ‖D‖ :=
  lp.norm_le_of_forall_le (mul_nonneg (by norm_num) (norm_nonneg D))
    (coordinate_bound D)

def tableLinear : FlagMatrices →ₗ[ℝ] Table where
  toFun := table
  map_add' := table_add
  map_smul' := table_smul

def tableMap : FlagMatrices →L[ℝ] Table :=
  tableLinear.mkContinuous 4096 table_bound

theorem tableMap_coordinate (D : FlagMatrices) (x : Question) :
    tableMap D x =
      (bornFinal (TrustedLab.wordChoi x.P x.w) (TrustedLab.wordChoi x.Q x.v)
        (LocalFrame.finalEffect x.r x.o) (D x.flag)).re := rfl

theorem tableMap_norm_bound : ‖tableMap‖ ≤ 4096 :=
  tableLinear.mkContinuous_norm_le (by norm_num) table_bound

theorem tableMap_difference_bound (D E : FlagMatrices) :
    ‖tableMap D - tableMap E‖ ≤ 4096 * ‖D-E‖ := by
  have h := table_bound (D-E)
  change ‖tableMap (D-E)‖ ≤ _ at h
  rw [map_sub] at h
  exact h

def nominalTable (a : Experiments.Physical.Nominal.Carrier) : Table :=
  tableMap (Experiments.Physical.Nominal.quantumMatrix a)

theorem nominalTable_coordinate (a : Experiments.Physical.Nominal.Carrier) (x : Question) :
    nominalTable a x =
      Experiments.Physical.Nominal.quantum a x.flag x.P x.Q x.w x.v x.r x.o :=
  (Experiments.Physical.Nominal.quantum_return a x.flag x.P x.Q x.w x.v x.r x.o).symm

theorem nominalTable_return (a : Experiments.Physical.Nominal.Carrier) :
    (fun x : Question => nominalTable a x) =
      (fun x => Experiments.Physical.Nominal.quantum a
        x.flag x.P x.Q x.w x.v x.r x.o) :=
  funext (nominalTable_coordinate a)

theorem nominalTable_difference_bound (a b : Experiments.Physical.Nominal.Carrier) :
    ‖nominalTable a - nominalTable b‖ ≤
      4096 * ‖Experiments.Physical.Nominal.quantumMatrix a -
        Experiments.Physical.Nominal.quantumMatrix b‖ :=
  tableMap_difference_bound _ _

def branchTable (psi : Qubit → ℂ) : Table := tableMap (Process.branch psi)

/-- Equality of entire bounded tables after the original growing/source/native
return, not merely equality of a chosen finite list of coordinates. -/
theorem retainedNominalTable_return (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : ActualCorrelatedStages.SourceMatrices) (hA : A ∈ ActualCorrelatedStages.compatible)
    (eta : ℝ) (heta : 0 < eta)
    (hfloor : ∀ c : Qubit, eta ≤ (ActualCorrelatedStages.control n (A n) c c).re) :
    nominalTable (ActualCorrelatedStages.retainedNominal n psi hpsi A hA) =
      branchTable psi := by
  apply lp.ext
  funext x
  calc
    _ = Experiments.Physical.Nominal.quantum
        (ActualCorrelatedStages.retainedNominal n psi hpsi A hA)
        x.flag x.P x.Q x.w x.v x.r x.o := nominalTable_coordinate _ x
    _ = (bornFinal (TrustedLab.wordChoi x.P x.w) (TrustedLab.wordChoi x.Q x.v)
        (LocalFrame.finalEffect x.r x.o) (Process.branch psi x.flag)).re :=
      retained_quantum_branch n psi hpsi A hA x.flag eta heta (hfloor x.flag)
        x.P x.Q x.w x.v x.r x.o
    _ = _ := rfl

/-- Analytic transport into the true infinity-table norm uses ONE bounded
linear map; no coordinatewise infinite analytic promotion is used. -/
theorem analyticAt_tableMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → FlagMatrices) (x : E) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => tableMap (f y)) x :=
  (tableMap.analyticAt (f x)).comp (f := f) (x := x) hf

/-- Actual globally defined safe D3 weights, analytic locally on the original
open chart; the total safe extension is not asserted globally analytic. -/
theorem native_weight_contDiffAt {p : ℝ} (hp : 0 < p ∧ p < 1) (i : Qubit) :
    ContDiffAt ℝ ω (fun t : ℝ => D3CountingMatter.weight t i) p := by
  have hs : ContDiffAt ℝ ω D3CountingMatter.safe p :=
    (contDiffAt_id : ContDiffAt ℝ ω (fun t : ℝ => t) p).congr_of_eventuallyEq
      (D3CountingMatter.safe_eventually hp)
  fin_cases i
  · change ContDiffAt ℝ ω (fun t : ℝ => D3CountingMatter.safe t) p
    exact hs
  · change ContDiffAt ℝ ω (fun t : ℝ => 1-D3CountingMatter.safe t) p
    exact contDiffAt_const.sub hs

theorem native_target_entry_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) (i : Qubit) :
    AnalyticAt ℝ (fun t : ℝ => Stage2.NativeD3Bridge.target t i) p := by
  have hr : AnalyticAt ℝ (fun t : ℝ => Real.sqrt (D3CountingMatter.weight t i)) p :=
    ((native_weight_contDiffAt hp i).sqrt (D3CountingMatter.weight_positive hp i).ne').analyticAt
  exact (Complex.ofRealCLM.analyticAt (Real.sqrt (D3CountingMatter.weight p i))).comp
    (f := fun t : ℝ => Real.sqrt (D3CountingMatter.weight t i)) (x := p) hr

theorem native_gamma_entry_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1)
    (i : Wire) (c : Qubit) :
    AnalyticAt ℝ (fun t : ℝ => gamma (Stage2.NativeD3Bridge.target t) i c) p := by
  dsimp only [gamma]
  split_ifs
  all_goals first
    | exact native_target_entry_analyticAt hp i.1
    | exact native_target_entry_analyticAt hp i.2.2.1
    | exact analyticAt_const

theorem native_branch_entry_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1)
    (c : Qubit) (i j : Wire) :
    AnalyticAt ℝ (fun t : ℝ => Process.branch (Stage2.NativeD3Bridge.target t) c i j) p := by
  have he : (fun t : ℝ => Process.branch (Stage2.NativeD3Bridge.target t) c i j) =
      (fun t => gamma (Stage2.NativeD3Bridge.target t) i i.2.2.2.2.2 *
        (sectorDensity c).matrix i.2.2.2.2.2 j.2.2.2.2.2 *
        star (gamma (Stage2.NativeD3Bridge.target t) j j.2.2.2.2.2)) := by
    funext t
    exact switch_entry (Stage2.NativeD3Bridge.target t) (sectorDensity c).matrix i j
  rw [he]
  have hi := native_gamma_entry_analyticAt hp i i.2.2.2.2.2
  have hj := native_gamma_entry_analyticAt hp j j.2.2.2.2.2
  have hstar : AnalyticAt ℝ
      (fun t : ℝ => star (gamma (Stage2.NativeD3Bridge.target t) j j.2.2.2.2.2)) p :=
    (Complex.conjCLE.analyticAt (gamma (Stage2.NativeD3Bridge.target p) j j.2.2.2.2.2)).comp
      (f := fun t : ℝ => gamma (Stage2.NativeD3Bridge.target t) j j.2.2.2.2.2) (x := p) hj
  exact (hi.mul analyticAt_const).mul hstar

theorem native_branch_matrix_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) (c : Qubit) :
    AnalyticAt ℝ (fun t : ℝ => Process.branch (Stage2.NativeD3Bridge.target t) c) p := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact native_branch_entry_analyticAt hp c i j

theorem native_branch_family_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) :
    AnalyticAt ℝ (fun t : ℝ => Process.branch (Stage2.NativeD3Bridge.target t)) p :=
  AnalyticAt.pi (fun c => native_branch_matrix_analyticAt hp c)

def nativeD3Table (p : ℝ) : Table := branchTable (Stage2.NativeD3Bridge.target p)

/-- ACTUAL target-p analyticity in the full bounded all-question norm. -/
theorem nativeD3Table_analyticAt {p : ℝ} (hp : 0 < p ∧ p < 1) :
    AnalyticAt ℝ nativeD3Table p :=
  analyticAt_tableMap (fun t : ℝ => Process.branch (Stage2.NativeD3Bridge.target t)) p
    (native_branch_family_analyticAt hp)

/-- Chart order is (control q, target p). Control drops from this quantum table
only through the accepted original conditional-comb return, with both flags live. -/
theorem nativeD3_nominalTable_return (z : Stage2.NativeD3Bridge.Chart) :
    nominalTable (Stage2.NativeD3Bridge.nativeSource z).val = nativeD3Table z.val.2 :=
  congrArg tableMap (Stage2.NativeD3Bridge.original_quantum_matrix z)

theorem nativeD3_all_query_return (z : Stage2.NativeD3Bridge.Chart) (x : Question) :
    nativeD3Table z.val.2 x =
      Experiments.Physical.Nominal.quantum (Stage2.NativeD3Bridge.nativeSource z).val
        x.flag x.P x.Q x.w x.v x.r x.o := by
  rw [← nativeD3_nominalTable_return z]
  exact nominalTable_coordinate _ x

end SixBirdsQGGR.Continuum.NominalBoundedQueryTable

#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.table_mem
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.tableMap_norm_bound
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.nominalTable_return
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.retainedNominalTable_return
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.analyticAt_tableMap
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.nativeD3Table_analyticAt
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.nativeD3_nominalTable_return
#print axioms SixBirdsQGGR.Continuum.NominalBoundedQueryTable.nativeD3_all_query_return
