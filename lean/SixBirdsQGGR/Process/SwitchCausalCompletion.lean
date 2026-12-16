import SixBirdsQGGR.Process.CausalCompletion
import SixBirdsQGGR.Process.MeasurementProbability
import SixBirdsQGGR.Process.CausalDecomposition

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion
open MeasurementReturn

/-- The last complete instrument disappears even when the first event is selective. -/
theorem bornLab_AB_last_tp (ψ : Qubit → ℂ) (M N : Choi) (hN : ChoiTP N) :
    bornLab M N (labAB ψ) =
      ∑ a : Qubit, ∑ b : Qubit, ∑ x : Qubit, M (a,x) (b,x) * (ψ b * star (ψ a)) := by
  rw [bornLab_AB_formula]
  have hy (a b x z : Qubit) :
      (∑ y : Qubit, M (a,x) (b,z) * N (x,y) (z,y) * (ψ b * star (ψ a))) =
        M (a,x) (b,z) * (if x = z then 1 else 0) * (ψ b * star (ψ a)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hN x z]
  simp_rw [hy]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite,ite_mul]

theorem bornLab_AB_last_independent (ψ : Qubit → ℂ) (M N K : Choi)
    (hN : ChoiTP N) (hK : ChoiTP K) :
    bornLab M N (labAB ψ) = bornLab M K (labAB ψ) := by
  rw [bornLab_AB_last_tp ψ M N hN,bornLab_AB_last_tp ψ M K hK]

theorem bornLab_AB_nonnegative (ψ : Qubit → ℂ) (M N : Choi)
    (hpM : M.PosSemidef) (hpN : N.PosSemidef) :
    0 ≤ (bornLab M N (labAB ψ)).re := by
  have h : 0 ≤ bornFinal M N 1 (branchAB ψ) := by
    rw [ProductFrame.born_return]
    exact trace_psd_pairing _ _ (test_positive _ _ _ hpM hpN Matrix.PosSemidef.one)
      (branchAB_positive ψ)
  change 0 ≤ born M N (branchAB ψ) at h
  rw [born_reduction,branchAB_reduction] at h
  exact (Complex.nonneg_iff.mp h).1

def orderAB (ψ : Qubit → ℂ) (M N : Choi) : ℝ := (bornLab M N (labAB ψ)).re

def orderBA (ψ : Qubit → ℂ) (M N : Choi) : ℝ := (bornLab M N (labBA ψ)).re

variable {X Y Z A B F : Type*}
  [Fintype A] [Fintype B] [Fintype F] [Nonempty A] [Nonempty B] [Nonempty F]

variable (ψ : Qubit → ℂ) (hψ : Normalized ψ)
  (M : X → A → Choi) (N : Y → B → Choi)
  (hpM : ∀ x a, (M x a).PosSemidef) (hpN : ∀ y b, (N y b).PosSemidef)
  (htM : ∀ x, ChoiTP (∑ a, M x a)) (htN : ∀ y, ChoiTP (∑ b, N y b))

def firstAB (x : X) (a : A) : ℝ := (bornLab (M x a) identityChoi (labAB ψ)).re

include htN in
theorem orderAB_marginal (x : X) (y : Y) (a : A) :
    ∑ b, orderAB ψ (M x a) (N y b) = firstAB ψ M x a := by
  simp only [orderAB,firstAB,← Complex.re_sum,← bornLab_sum_right]
  rw [bornLab_AB_last_independent ψ _ _ _ (htN y) identityChoi_tp]

include hpM in
theorem firstAB_nonnegative (x : X) (a : A) : 0 ≤ firstAB ψ M x a :=
  bornLab_AB_nonnegative _ _ _ (hpM x a) identityChoi_positive

include hψ htM in
theorem firstAB_normalized (x : X) : ∑ a, firstAB ψ M x a = 1 := by
  simp only [firstAB,← Complex.re_sum,← bornLab_sum_left,
    bornLab_AB_normalized ψ hψ _ _ (htM x) identityChoi_tp,Complex.one_re]

def switchAB : ABKernel X Y A B :=
  sequential (fun x y a b => orderAB ψ (M x a) (N y b)) (firstAB ψ M)
    (fun x y a b => bornLab_AB_nonnegative _ _ _ (hpM x a) (hpN y b))
    (firstAB_nonnegative ψ M hpM) (firstAB_normalized ψ hψ M htM)
    (orderAB_marginal ψ M N htN)

theorem switchAB_return (x y a b) :
    (switchAB ψ hψ M N hpM hpN htM htN).joint x y a b = orderAB ψ (M x a) (N y b) := by
  apply sequential_return

def switchBA : ABKernel Y X B A := switchAB ψ hψ N M hpN hpM htN htM

theorem switchBA_return (x y a b) :
    (switchBA ψ hψ M N hpM hpN htM htN).joint y x b a = orderBA ψ (M x a) (N y b) := by
  rw [switchBA,switchAB_return,orderAB,orderBA,bornLab_BA_swap]

variable (ρ : Density Qubit) (E : Z → F → Choi)
  (hpE : ∀ z f, (E z f).PosSemidef) (htE : ∀ z, ∑ f, E z f = 1)

def reference (x : X) (y : Y) (z : Z) (a : A) (b : B) (f : F) : ℝ :=
  (bornFinal (M x a) (N y b) (E z f) (switch ψ ρ.matrix)).re

include hpM hpN hpE in
theorem reference_nonnegative (x y z a b f) :
    0 ≤ reference ψ M N ρ E x y z a b f := by
  apply (Complex.nonneg_iff.mp ?_).1
  rw [ProductFrame.born_return]
  exact trace_psd_pairing _ _ (test_positive _ _ _ (hpM x a) (hpN y b) (hpE z f))
    (switch_positive ψ ρ)

include htE in
/-- Summing every final outcome kills all switch coherence. This identity holds
for arbitrary selective local CP elements, arbitrary final complete POVMs, and
every complex source/control state in the represented family. -/
theorem reference_marginal (x y z a b) :
    ∑ f, reference ψ M N ρ E x y z a b f =
      (ρ.matrix 0 0).re * orderAB ψ (M x a) (N y b) +
      (1-(ρ.matrix 0 0).re) * orderBA ψ (M x a) (N y b) := by
  simp only [reference,← Complex.re_sum,← born_sum_final,htE]
  change (born (M x a) (N y b) (switch ψ ρ.matrix)).re = _
  rw [born_reduction,discardFinal_switch,bornLab_linear]
  have h0 := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=0))).2.symm
  have h1 := (Complex.nonneg_iff.mp (ρ.positive.diag_nonneg (i:=1))).2.symm
  have hs := congrArg Complex.re (control_weights_sum_one ρ)
  simp only [Complex.add_re,Complex.one_re] at hs
  simp only [Complex.add_re,Complex.mul_re,h0,h1,zero_mul,sub_zero,orderAB,orderBA]
  rw [show (ρ.matrix 1 1).re = 1-(ρ.matrix 0 0).re by linarith]

def switchSampler : Sampler X Y Z A B F :=
  complete (reference ψ M N ρ E) (reference_nonnegative ψ M N hpM hpN ρ E hpE)
    (ρ.matrix 0 0).re (control_weight_interval ρ).1 (control_weight_interval ρ).2
    (switchAB ψ hψ M N hpM hpN htM htN) (switchBA ψ hψ M N hpM hpN htM htN)

include htE in
/-- Explicit classical per-run mixture, with F final, returns every labelled
probability of all the given complete instruments. No desired-return/RS field
is used to construct either ordered branch or the final conditional. -/
theorem switchSampler_return (x y z a b f) :
    (switchSampler ψ hψ M N hpM hpN htM htN ρ E hpE).joint x y z a b f =
      reference ψ M N ρ E x y z a b f := by
  apply complete_return
  intro x y z a b
  rw [switchAB_return,switchBA_return]
  exact reference_marginal ψ M N ρ E htE x y z a b

/-- The selector is one state-dependent number, with no setting argument. -/
theorem switchSampler_selector :
    (switchSampler ψ hψ M N hpM hpN htM htN ρ E hpE).weight = (ρ.matrix 0 0).re := rfl

end SixBirdsQGGR.Process.CausalCompletion
