import SixBirdsQGGR.Operational.HistoryWiringReturn
import SixBirdsQGGR.Operational.TrustedFilterEvents

/-! Complete trusted local instruments and target POVMs for the scalar routing
candidate. Completeness hypotheses concern trusted labs, never the desired
geometry representation. No continuation-state or reset claim is made here. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

theorem reading_effect_positive (z : Reading) (o : Qubit) :
    (readingEffect z o).PosSemidef := by
  cases z
  · have he : readingEffect .sector o =
        Matrix.vecMulVec (fun c : Qubit => if c=o then (1 : ℂ) else 0)
          (star (fun c : Qubit => if c=o then (1 : ℂ) else 0)) := by
      ext c d
      simp [readingEffect,readingCoefficient,Matrix.vecMulVec]
      split_ifs <;> simp_all
    rw [he]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · let v : Qubit → ℂ := fun c => if c=0 ∨ o=0 then 1 else -1
    have he : readingEffect .interference o =
        (1/2 : ℝ) • Matrix.vecMulVec v (star v) := by
      ext c d
      fin_cases o <;> fin_cases c <;> fin_cases d <;>
        norm_num [v,readingEffect,readingCoefficient,Matrix.vecMulVec,Complex.real_smul]
    rw [he]
    exact (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num)

theorem reading_effect_complete (z : Reading) : ∑ o : Qubit, readingEffect z o = 1 := by
  ext c d
  simpa [Matrix.sum_apply,readingEffect,Matrix.one_apply] using reading_complete z c d

theorem response_nonnegative (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M N : Choi) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (T : CMatrix Qubit Qubit) (hT : T.PosSemidef) (z : Reading) (o : Qubit) :
    0 ≤ response s ψ M N T z o := by
  rw [response_born_return]
  exact trace_psd_pairing _ _
    ((TrustedFilter.lab_positive _ _ hM hN).kronecker
      (hT.kronecker (reading_effect_positive z o)))
    (((positive_iff_matrix s).mp hs).mul_mul_conjTranspose_same (gamma ψ) |>.submatrix _)

theorem response_real (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M N : Choi) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (T : CMatrix Qubit Qubit) (hT : T.PosSemidef) (z : Reading) (o : Qubit) :
    (response s ψ M N T z o).im = 0 :=
  (Complex.nonneg_iff.mp (response_nonnegative s hs ψ M N hM hN T hT z o)).2.symm

theorem probability_nonnegative (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (M N : Choi) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (T : CMatrix Qubit Qubit) (hT : T.PosSemidef) (z : Reading) (o : Qubit) :
    0 ≤ probability s ψ M N T z o :=
  (Complex.nonneg_iff.mp (response_nonnegative s hs ψ M N hM hN T hT z o)).1

theorem born_sum_right {A : Type*} [Fintype A] (M : Choi) (N : A → Choi)
    (E : Choi) (W : CMatrix Wire Wire) :
    bornFinal M (∑ a, N a) E W = ∑ a, bornFinal M (N a) E W := by
  have he : labTest M (∑ a, N a) ⊗ₖ E = ∑ a, labTest M (N a) ⊗ₖ E := by
    ext i j
    simp [Matrix.kroneckerMap_apply,labTest,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  rw [bornFinal,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem response_total {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]
    (s : Data) (ψ : Qubit → ℂ) (M : A → Choi) (N : B → Choi)
    (T : F → CMatrix Qubit Qubit) (z : Reading) :
    (∑ a, ∑ b, ∑ f, ∑ o : Qubit, response s ψ (M a) (N b) (T f) z o) =
      bornFinal (∑ a, M a) (∑ b, N b) ((∑ f, T f) ⊗ₖ 1) (switch ψ (matrix s)) := by
  have he (f : F) : (∑ o : Qubit, T f ⊗ₖ readingEffect z o) = T f ⊗ₖ 1 := by
    ext i j
    have hc := congrFun (congrFun (reading_effect_complete z) i.2) j.2
    simpa [Matrix.sum_apply,Matrix.kroneckerMap_apply,← Finset.mul_sum] using
      congrArg (fun x : ℂ => T f i.1 j.1 * x) hc
  have hf : (∑ f, T f ⊗ₖ (1 : CMatrix Qubit Qubit)) = (∑ f, T f) ⊗ₖ 1 := by
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  simp only [response_born_return,← TrustedFilter.born_sum_final,he,
    hf,← born_sum_right,← TrustedFilter.born_sum_left]

theorem response_normalized {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]
    (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (M : A → Choi) (N : B → Choi) (T : F → CMatrix Qubit Qubit)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (hT : ∑ f, T f = 1)
    (z : Reading) :
    (∑ a, ∑ b, ∑ f, ∑ o : Qubit, response s ψ (M a) (N b) (T f) z o) = 1 := by
  rw [response_total,hT,Matrix.one_kronecker_one]
  exact born_switch_normalized ψ hψ (recognizedDensity s hs hn) _ _ hM hN

theorem probability_normalized {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]
    (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (M : A → Choi) (N : B → Choi) (T : F → CMatrix Qubit Qubit)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (hT : ∑ f, T f = 1)
    (z : Reading) :
    (∑ a, ∑ b, ∑ f, ∑ o : Qubit, probability s ψ (M a) (N b) (T f) z o) = 1 := by
  have h := congrArg Complex.re (response_normalized s hs hn ψ hψ M N T hM hN hT z)
  simpa only [Complex.re_sum,Complex.one_re,probability] using h

theorem probability_at_most_one {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]
    (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (M : A → Choi) (N : B → Choi) (T : F → CMatrix Qubit Qubit)
    (hpM : ∀ a, (M a).PosSemidef) (hpN : ∀ b, (N b).PosSemidef)
    (hpT : ∀ f, (T f).PosSemidef)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (hT : ∑ f, T f = 1)
    (z : Reading) (a : A) (b : B) (f : F) (o : Qubit) :
    probability s ψ (M a) (N b) (T f) z o ≤ 1 := by
  have hp := fun a b f o => probability_nonnegative s hs ψ (M a) (N b)
    (hpM a) (hpN b) (T f) (hpT f) z o
  calc
    _ ≤ ∑ u : Qubit, probability s ψ (M a) (N b) (T f) z u :=
      Finset.single_le_sum (fun u _ => hp a b f u) (Finset.mem_univ o)
    _ ≤ ∑ k : F, ∑ u : Qubit, probability s ψ (M a) (N b) (T k) z u :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun u _ => hp a b k u))
        (Finset.mem_univ f)
    _ ≤ ∑ y : B, ∑ k : F, ∑ u : Qubit, probability s ψ (M a) (N y) (T k) z u :=
      Finset.single_le_sum (fun y _ => Finset.sum_nonneg (fun k _ =>
        Finset.sum_nonneg (fun u _ => hp a y k u))) (Finset.mem_univ b)
    _ ≤ ∑ x : A, ∑ y : B, ∑ k : F, ∑ u : Qubit,
        probability s ψ (M x) (N y) (T k) z u :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ =>
        Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun u _ => hp x y k u))))
          (Finset.mem_univ a)
    _ = 1 := probability_normalized s hs hn ψ hψ M N T hM hN hT z

end SixBirdsQGGR.Operational.History.Wiring
