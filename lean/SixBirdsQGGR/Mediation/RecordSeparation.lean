import SixBirdsQGGR.Mediation.Gershgorin
import SixBirdsQGGR.Mediation.UniformPhase
import SixBirdsQGGR.Records.XIVAdapter

/-!
P2545 ORIGINAL T9.RECORDSEP -- UNEXECUTED SOURCE ONLY.
Owner: SixBirdsQGGR.Mediation.RecordSeparation; namespace P2545.
Actual complex pure product initial mediator, heterogeneous finite fragments,
product conditional isometries and unit branch phases. The global Gram is
DEFINED by the actual ControlledSchur ordinary trace, not by an overlap bound.
Every observed effect acts on precisely the selected conditional product kets
for the SAME fixed pair, with actual equal-prior Born error.
One pair implies SEP only after identifying the full uniform scalar family;
arbitrary Grams require all SIX unordered tasks. Closed numerical boundaries
and delta=0 are retained. No mixed-mediator, unequal-prior, or LOCC extension.
-/

noncomputable section
open scoped BigOperators ComplexOrder Kronecker Classical
open Matrix

namespace SixBirdsQGGR.P2545
open P523 Mediation P751PureTensorBlocks

section PureAction
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem pure_sandwich (V W : CMatrix A A) (u : A → ℂ) :
    V * P579.pure u * Wᴴ = P579.cross (V *ᵥ u) (W *ᵥ u) := by
  delta P579.pure P579.cross
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem isometry_normalized (V : CMatrix A A) (hV : IsEncoding V)
    (u : A → ℂ) (hu : P579.Normalized u) : P579.Normalized (V *ᵥ u) := by
  have hc : P579.pure (V *ᵥ u) = V * P579.pure u * Vᴴ :=
    (pure_sandwich V V u).symm
  change Matrix.trace (P579.pure (V *ᵥ u)) = 1
  rw [hc, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  exact P579.trace_pure u hu

def pureDensity (u : A → ℂ) (hu : P579.Normalized u) : Density A where
  matrix := P579.pure u
  positive := P579.pure_positive u
  trace_one := P579.trace_pure u hu

theorem pure_gram_overlap {X : Type*} [Fintype X] [DecidableEq X]
    (u : A → ℂ) (U : X → CMatrix A A) (x y : X) :
    ControlledSchur.gram (P579.pure u) U x y =
      P579.pairing (U y *ᵥ u) (U x *ᵥ u) := by
  rw [← ControlledSchur.trace_dressed_eq_gram, pure_sandwich]
  exact P579.trace_cross _ _
end PureAction

section ProductOperators
variable {K : Type*} [Fintype K] [DecidableEq K]
variable {F : K → Type*} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

/-- Actual dependent product-basis operator, including an empty fragment set. -/
def tensorOperator (V : ∀ k, CMatrix (F k) (F k)) :
    CMatrix (∀ k, F k) (∀ k, F k) := fun p q => ∏ k, V k (p k) (q k)

theorem tensorOperator_mul (V W : ∀ k, CMatrix (F k) (F k)) :
    tensorOperator (fun k => V k * W k) = tensorOperator V * tensorOperator W := by
  ext p q
  change (∏ k, ∑ t, V k (p k) t * W k t (q k)) =
    ∑ t : ∀ k, F k, (∏ k, V k (p k) (t k)) * ∏ k, W k (t k) (q k)
  simp only [← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

theorem tensorOperator_adjoint (V : ∀ k, CMatrix (F k) (F k)) :
    tensorOperator (fun k => (V k)ᴴ) = (tensorOperator V)ᴴ := by
  ext p q
  change (∏ k, star (V k (q k) (p k))) = star (∏ k, V k (q k) (p k))
  exact (star_prod _ _).symm

theorem tensorOperator_one : tensorOperator (fun k => (1 : CMatrix (F k) (F k))) = 1 := by
  ext p q
  by_cases hpq : p = q
  · subst q
    simp only [tensorOperator, Matrix.one_apply, ite_true, Finset.prod_const_one]
  · obtain ⟨k, hk⟩ : ∃ k, p k ≠ q k := by
      by_contra! h
      exact hpq (funext h)
    rw [Matrix.one_apply_ne hpq]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

theorem tensorOperator_isometry (V : ∀ k, CMatrix (F k) (F k))
    (hV : ∀ k, IsEncoding (V k)) : IsEncoding (tensorOperator V) := by
  change (tensorOperator V)ᴴ * tensorOperator V = 1
  rw [← tensorOperator_adjoint, ← tensorOperator_mul]
  have hs : (fun k => (V k)ᴴ * V k) = fun k => (1 : CMatrix (F k) (F k)) :=
    funext hV
  rw [hs, tensorOperator_one]

theorem tensorOperator_mulVec (V : ∀ k, CMatrix (F k) (F k)) (u : ∀ k, F k → ℂ) :
    tensorOperator V *ᵥ tensorKet u = tensorKet (fun k => V k *ᵥ u k) := by
  ext p
  change (∑ q : ∀ k, F k, (∏ k, V k (p k) (q k)) * ∏ k, u k (q k)) =
    ∏ k, ∑ q, V k (p k) q * u k q
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (ι := K) (κ := F) (R := ℂ)
    (fun k q => V k (p k) q * u k q)).symm
end ProductOperators

section Fragments
variable {n : ℕ} {F : Fin n → Type*}
variable [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

def conditionalKet (u : ∀ k, F k → ℂ)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (k : Fin n) (x : Pair) : F k → ℂ :=
  U k x *ᵥ u k

def branch (z : Pair → ℂ) (U : ∀ k, Pair → CMatrix (F k) (F k)) :
    Pair → CMatrix (∀ k, F k) (∀ k, F k) :=
  ControlledSchur.phased z (fun x => tensorOperator (fun k => U k x))

/-- Actual global ordinary-trace Gram, before any record or error hypothesis. -/
def actualGram (u : ∀ k, F k → ℂ) (z : Pair → ℂ)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) : CMatrix Pair Pair :=
  ControlledSchur.gram (P579.pure (tensorKet u)) (branch z U)

def observedKet (u : ∀ k, F k → ℂ) (U : ∀ k, Pair → CMatrix (F k) (F k))
    (S : Finset (Fin n)) (x : Pair) : ((k : S) → F k.val) → ℂ :=
  selectedKet S (fun k => conditionalKet u U k x)

theorem conditional_normalized (u : ∀ k, F k → ℂ)
    (hu : ∀ k, P579.Normalized (u k)) (U : ∀ k, Pair → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) (k : Fin n) (x : Pair) :
    P579.Normalized (conditionalKet u U k x) :=
  isometry_normalized (U k x) (hU k x) (u k) (hu k)

theorem observed_normalized (u : ∀ k, F k → ℂ)
    (hu : ∀ k, P579.Normalized (u k)) (U : ∀ k, Pair → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) (S : Finset (Fin n)) (x : Pair) :
    P579.Normalized (observedKet u U S x) :=
  normalized_selected S _ (fun k _ => conditional_normalized u hu U hU k x)

theorem branch_isometry (z : Pair → ℂ) (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x)) :
    ∀ x, IsEncoding (branch z U x) :=
  ControlledSchur.phased_isometry z _ hz
    (fun x => tensorOperator_isometry _ (fun k => hU k x))

theorem actualGram_positive (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Pair → ℂ) (U : ∀ k, Pair → CMatrix (F k) (F k)) :
    (actualGram u z U).PosSemidef :=
  ControlledSchur.gram_positive (pureDensity (tensorKet u) (normalized_tensor u hu)) _

theorem actualGram_diagonal (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Pair → ℂ) (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (x : Pair) : actualGram u z U x x = 1 :=
  ControlledSchur.gram_diagonal (pureDensity (tensorKet u) (normalized_tensor u hu)) _
    (branch_isometry z hz U hU) x

/-- The global conditional ket is derived from the actual product operator;
this is the physical bridge, with no presumed Gram-entry bound. -/
theorem actualGram_overlap (u : ∀ k, F k → ℂ) (z : Pair → ℂ)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (x y : Pair) :
    actualGram u z U x y = z x * star (z y) *
      P579.pairing (tensorKet (fun k => conditionalKet u U k y))
        (tensorKet (fun k => conditionalKet u U k x)) := by
  delta actualGram branch
  rw [ControlledSchur.gram_phased, pure_gram_overlap,
    tensorOperator_mulVec, tensorOperator_mulVec]
  rfl

theorem unit_phase_norm (z : ℂ) (hz : star z * z = 1) : ‖z‖ = 1 := by
  have hn : ‖z‖ * ‖z‖ = 1 := by
    simpa only [norm_mul, norm_star, norm_one] using congrArg norm hz
  nlinarith [norm_nonneg z]

/-- Omitted normalized pure factors have overlap modulus at most one. -/
theorem product_overlap_contraction (a b : ∀ k, F k → ℂ)
    (ha : ∀ k, P579.Normalized (a k)) (hb : ∀ k, P579.Normalized (b k))
    (S : Finset (Fin n)) :
    ‖P579.pairing (tensorKet a) (tensorKet b)‖ ≤
      ‖P579.pairing (selectedKet S a) (selectedKet S b)‖ := by
  change ‖pairing (tensorKet a) (tensorKet b)‖ ≤
    ‖pairing (selectedKet S a) (selectedKet S b)‖
  delta P751PureTensorBlocks.selectedKet
  rw [pairing_tensor_norm, pairing_tensor_norm]
  rw [Finset.prod_coe_sort S (fun k => ‖pairing (a k) (b k)‖)]
  have hc : (∏ k ∈ Sᶜ, ‖pairing (a k) (b k)‖) ≤ 1 :=
    Finset.prod_le_one (fun k _ => norm_nonneg _)
      (fun k _ => P579.overlap_le_one (a k) (b k) (ha k) (hb k))
  rw [← Finset.prod_mul_prod_compl S (fun k => ‖pairing (a k) (b k)‖)]
  exact mul_le_of_le_one_right (Finset.prod_nonneg (fun k _ => norm_nonneg _)) hc

/-- The SAME actual Gram entry contracts to the SAME observed pure block. -/
theorem actualGram_observed_contraction (u : ∀ k, F k → ℂ)
    (hu : ∀ k, P579.Normalized (u k)) (z : Pair → ℂ)
    (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (S : Finset (Fin n)) (x y : Pair) :
    ‖actualGram u z U x y‖ ≤ ‖P579.pairing (observedKet u U S x) (observedKet u U S y)‖ := by
  rw [actualGram_overlap, norm_mul, norm_mul, norm_star,
    unit_phase_norm (z x) (hz x), unit_phase_norm (z y) (hz y), one_mul, one_mul,
    P579.pairing_swap, norm_star]
  exact product_overlap_contraction _ _ (fun k => conditional_normalized u hu U hU k x)
    (fun k => conditional_normalized u hu U hU k y) S

/-- Pure same-task equal-prior observed record -> its pair's Gram-entry bound.
The legal effect and Born error are on precisely the constructed observed kets. -/
theorem same_pair_record_bound (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Pair → ℂ) (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (S : Finset (Fin n)) (x y : Pair) (_hxy : x ≠ y)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val))
    (hE : P579.LegalEffect E)
    (he : Records.FragmentPOVMEligibility.effectError E
      (observedKet u U S x) (observedKet u U S y) ≤ δ) :
    ‖actualGram u z U x y‖ ≤ ‖P579.pairing (observedKet u U S x) (observedKet u U S y)‖ ∧
      ‖P579.pairing (observedKet u U S x) (observedKet u U S y)‖ ≤
        2 * Real.sqrt (δ * (1 - δ)) := by
  have hx := observed_normalized u hu U hU S x
  have hy := observed_normalized u hu U hU S y
  have herr := Records.FragmentPOVMEligibility.error_eq_one_sub_success E _ _ hx hy
  exact ⟨actualGram_observed_contraction u hu z hz U hU S x y,
    P579.inverted_overlap_bound _ _ hx hy δ hδ0 hδhalf.le E hE (by linarith)⟩

/-- Six UNORDERED pair tasks, each with its own selected block and legal effect.
No record of a different task is transferred across the quantifiers. -/
theorem six_pair_records_separable (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Pair → ℂ) (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hcap : 2 * Real.sqrt (δ * (1 - δ)) ≤ (1 / 3 : ℝ))
    (hrecords : ∀ x y : Pair,
      finProdFinEquiv (m := 2) (n := 2) x < finProdFinEquiv (m := 2) (n := 2) y →
      ∃ S : Finset (Fin n), Records.FragmentPOVMEligibility.povmEligible
        (observedKet u U S x) (observedKet u U S y) δ) :
    P598.SeparableOperation (actualGram u z U) ∧ P598.Nonentangling (actualGram u z U) := by
  have hp := actualGram_positive u hu z U
  have hd := actualGram_diagonal u hu z hz U hU
  have hordered (x y : Pair)
      (hxy : finProdFinEquiv (m := 2) (n := 2) x < finProdFinEquiv (m := 2) (n := 2) y) :
      ‖actualGram u z U x y‖ ≤ (1 / 3 : ℝ) := by
    obtain ⟨S, E, hE, he⟩ := hrecords x y hxy
    have hne : x ≠ y := fun h => (ne_of_lt hxy)
      (congrArg (finProdFinEquiv (m := 2) (n := 2)) h)
    have hb := same_pair_record_bound u hu z hz U hU S x y hne δ hδ0 hδhalf E hE he
    exact (hb.1.trans hb.2).trans hcap
  have hb (x y : Pair) (hne : x ≠ y) : ‖actualGram u z U x y‖ ≤ (1 / 3 : ℝ) := by
    have hidx : finProdFinEquiv (m := 2) (n := 2) x ≠
        finProdFinEquiv (m := 2) (n := 2) y :=
      fun h => hne ((finProdFinEquiv (m := 2) (n := 2)).injective h)
    rcases lt_or_gt_of_ne hidx with hxy | hyx
    · exact hordered x y hxy
    · rw [← hp.isHermitian.apply x y, norm_star]
      exact hordered y x hyx
  exact ⟨P2523.modulus_third_separableOperation _ hp hd hb,
    P2523.modulus_third_full_nonentangling _ hp hd hb⟩
end Fragments

namespace Uniform
open Mediation.UniformPhase

theorem diagonal (r φ : ℝ) (i : Fin 4) : gram r (phase φ) i i = 1 := by
  delta Mediation.UniformPhase.gram
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul]
  rw [phaseVector_unit _ (phase_unit φ) i]
  push_cast
  ring

theorem offDiagonal_modulus (r φ : ℝ) (hr0 : 0 ≤ r) (i j : Fin 4) (hij : i ≠ j) :
    ‖gram r (phase φ) i j‖ = r := by
  have hn (k : Fin 4) : ‖phaseVector (phase φ) k‖ = 1 :=
    unit_phase_norm _ (by
      rw [mul_comm]
      exact phaseVector_unit _ (phase_unit φ) k)
  delta Mediation.UniformPhase.gram
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_zero, zero_add, Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul,
    norm_mul, norm_star, hn i, hn j, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr0]

theorem native_modulus (r φ : ℝ) (hr0 : 0 ≤ r) (x y : Pair) (hxy : x ≠ y) :
    ‖P567.pairNative (gram r (phase φ)) x y‖ = r := by
  apply offDiagonal_modulus r φ hr0
  exact fun h => hxy ((finProdFinEquiv (m := 2) (n := 2)).injective h)

/-- All-real phase sufficient threshold, using absolute sine; follows directly
from the accepted complete eigenvalue criterion, without a phase-range premise. -/
theorem ppt_of_absolute_threshold (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht : r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|)) : (pt r (phase φ)).PosSemidef := by
  rw [← phase_half φ, psd_iff_values r _ _ (half_circle φ)]
  have hd : 0 < 1 + 2 * |Real.sin (φ / 2)| := by positivity
  have hb := (le_div_iff₀ hd).mp ht
  have hc0 := Real.neg_one_le_cos (φ / 2)
  have hc1 := Real.cos_le_one (φ / 2)
  have hs0 := neg_le_abs (Real.sin (φ / 2))
  have hs1 := le_abs_self (Real.sin (φ / 2))
  have hp0 := mul_nonneg hr0 (by linarith : 0 ≤ 1 + Real.cos (φ / 2))
  have hp1 := mul_nonneg hr0 (by linarith : 0 ≤ 1 - Real.cos (φ / 2))
  have hp2 := mul_le_mul_of_nonneg_left hs0 hr0
  have hp3 := mul_le_mul_of_nonneg_left hs1 hr0
  intro i
  fin_cases i
  · change 0 ≤ (1 - r) / 4 + r * ((1 + Real.cos (φ / 2)) / 2)
    nlinarith
  · change 0 ≤ (1 - r) / 4 + r * ((1 - Real.cos (φ / 2)) / 2)
    nlinarith
  · change 0 ≤ (1 - r) / 4 + r * (Real.sin (φ / 2) / 2)
    nlinarith
  · change 0 ≤ (1 - r) / 4 + r * (-Real.sin (φ / 2) / 2)
    nlinarith

theorem separable_of_absolute_threshold (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht : r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|)) :
    P598.SeparableOperation (P567.pairNative (gram r (phase φ))) := by
  have hp := ppt_of_absolute_threshold r φ hr0 hr1 ht
  change ((1 / 4 : ℝ) • TwoQubit.partialTranspose (gram r (phase φ))).PosSemidef at hp
  have hg := hp.smul (by norm_num : (0 : ℝ) ≤ 4)
  rw [smul_smul] at hg
  norm_num at hg
  apply (P598.separableOperation_iff_ppt _
    ((gram_positive r (phase φ) hr0 hr1).submatrix (finProdFinEquiv (m := 2) (n := 2)))
    (fun i => diagonal r φ (finProdFinEquiv (m := 2) (n := 2) i))).mpr
  change (ptRight (P567.pairNative (Mediation.UniformPhase.gram r (phase φ)))).PosSemidef
  rw [P567.pt_pairNative]
  exact hg.submatrix (finProdFinEquiv (m := 2) (n := 2))
end Uniform

section UniformRecord
variable {n : ℕ} {F : Fin n → Type*}
variable [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

theorem one_pair_uniform_record_separable
    (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Pair → ℂ) (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hfamily : actualGram u z U = P567.pairNative
      (Mediation.UniformPhase.gram r (Mediation.UniformPhase.phase φ)))
    (S : Finset (Fin n)) (x y : Pair) (hxy : x ≠ y)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val))
    (hE : P579.LegalEffect E)
    (he : Records.FragmentPOVMEligibility.effectError E
      (observedKet u U S x) (observedKet u U S y) ≤ δ)
    (hcap : 2 * Real.sqrt (δ * (1 - δ)) ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|)) :
    P598.SeparableOperation (actualGram u z U) ∧ P598.Nonentangling (actualGram u z U) := by
  have hb := same_pair_record_bound u hu z hz U hU S x y hxy δ hδ0 hδhalf E hE he
  have hm : ‖actualGram u z U x y‖ = r := by
    rw [hfamily]
    exact Uniform.native_modulus r φ hr0 x y hxy
  have hr : r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|) := by
    rw [← hm]
    exact (hb.1.trans hb.2).trans hcap
  have hs : P598.SeparableOperation (actualGram u z U) := by
    rw [hfamily]
    exact Uniform.separable_of_absolute_threshold r φ hr0 hr1 hr
  exact ⟨hs, (P598.separableOperation_iff_full_nonentangling _
    (actualGram_positive u hu z U) (actualGram_diagonal u hu z hz U hU)).mp hs⟩
end UniformRecord

/-- The original pi-family sufficient tolerance, including its equality endpoint. -/
theorem pi_tolerance_cap (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (1 - Real.sqrt (8 / 9 : ℝ)) / 2) :
    2 * Real.sqrt (δ * (1 - δ)) ≤ (1 / 3 : ℝ) := by
  have hs0 := Real.sqrt_nonneg (8 / 9 : ℝ)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 9)
  have hh : 0 ≤ 1 - 2 * δ := by linarith
  have hroot : Real.sqrt (8 / 9 : ℝ) ≤ 1 - 2 * δ := by linarith
  have hsq := (sq_le_sq₀ hs0 hh).mpr hroot
  have ht : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0 (by linarith)
  have hsδ := Real.sq_sqrt ht
  have hnδ := Real.sqrt_nonneg (δ * (1 - δ))
  nlinarith

section PiRecord
variable {n : ℕ} {F : Fin n → Type*}
variable [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

theorem one_pair_uniform_pi_record_separable
    (u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Pair → ℂ) (hz : ∀ x, star (z x) * z x = 1)
    (U : ∀ k, Pair → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hfamily : actualGram u z U = P567.pairNative
      (Mediation.UniformPhase.gram r (Mediation.UniformPhase.phase Real.pi)))
    (S : Finset (Fin n)) (x y : Pair) (hxy : x ≠ y)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val))
    (hE : P579.LegalEffect E)
    (he : Records.FragmentPOVMEligibility.effectError E
      (observedKet u U S x) (observedKet u U S y) ≤ δ)
    (hδ : δ ≤ (1 - Real.sqrt (8 / 9 : ℝ)) / 2) :
    P598.SeparableOperation (actualGram u z U) ∧ P598.Nonentangling (actualGram u z U) := by
  apply one_pair_uniform_record_separable u hu z hz U hU r Real.pi hr0 hr1 hfamily
    S x y hxy δ hδ0 hδhalf E hE he
  norm_num only [Real.sin_pi_div_two, abs_one]
  exact pi_tolerance_cap δ hδ0 hδ
end PiRecord

/-- Genuine accepted scope counter: a perfect single pair record and an actual
entangled output coexist. This does not satisfy the all-six record premise. -/
theorem single_pair_counterexample :
    Classification.HasBinaryRecord (Classification.onePairConditional (0,0))
      (Classification.onePairConditional (1,1)) 0 ∧
    ¬ Classification.SeparableMatrix Classification.onePairOutput.matrix ∧
    Classification.onePairNegativeEigenvalue < 0 ∧ Classification.onePairEigenvector ≠ 0 ∧
    Classification.partialTranspose Classification.onePairOutput.matrix *ᵥ Classification.onePairEigenvector =
      (Classification.onePairNegativeEigenvalue : ℂ) • Classification.onePairEigenvector :=
  Classification.perfect_one_pair_record_with_entanglement

end SixBirdsQGGR.P2545

#print axioms SixBirdsQGGR.P2545.actualGram_overlap
#print axioms SixBirdsQGGR.P2545.product_overlap_contraction
#print axioms SixBirdsQGGR.P2545.same_pair_record_bound
#print axioms SixBirdsQGGR.P2545.six_pair_records_separable
#print axioms SixBirdsQGGR.P2545.Uniform.ppt_of_absolute_threshold
#print axioms SixBirdsQGGR.P2545.one_pair_uniform_record_separable
#print axioms SixBirdsQGGR.P2545.pi_tolerance_cap
#print axioms SixBirdsQGGR.P2545.one_pair_uniform_pi_record_separable
#print axioms SixBirdsQGGR.P2545.single_pair_counterexample

end
