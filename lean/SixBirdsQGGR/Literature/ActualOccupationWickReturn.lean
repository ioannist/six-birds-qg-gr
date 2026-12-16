import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.QFTHilbertReturn
import SixBirdsQGGR.Literature.CompleteStationaryExchange
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.Perm

/-! P6251 SOURCE ONLY / UNCOMPILED / ZERO CREDIT.
Two orthogonal particle modes of ONE complex scalar field, with antiparticle
vacuum. The finite-particle core has no occupation cutoff. All words act on
this common invariant core; no bounded extension of the ladders is asserted.
The selected Wick remainder is normal ordered. See DERIVATION.md for the
actual AH Eq11/14/28/44/53/54 dictionary and its supplied stationary premise.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualOccupationWickReturn

abbrev Occupation := SixBirdsQGGR.Mediation.QFTHilbertReturn.Occupation
abbrev Core := Occupation →₀ ℂ
abbrev Hilbert := SixBirdsQGGR.Mediation.QFTHilbertReturn.H Unit

def ket (n m : ℕ) : Core := Finsupp.single (n,m) 1
def hket (n m : ℕ) : Hilbert := lp.single 2 ((),(n,m)) 1
def embed : Core →ₗ[ℂ] Hilbert :=
  Finsupp.linearCombination ℂ (fun q : Occupation => hket q.1 q.2)

theorem hket_inner (n m r s : ℕ) :
    inner ℂ (hket n m) (hket r s) = if (n,m) = (r,s) then 1 else 0 := by
  by_cases h : (n,m) = (r,s)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp (config := {congrConsts := false}) [hket,lp.inner_single_left,lp.single_apply]
  · have he : ((),(n,m)) ≠ ((),(r,s)) := fun hh => h (Prod.mk.inj hh).2
    simp (config := {congrConsts := false}) [hket,lp.inner_single_left,lp.single_apply,h,he,he.symm]

@[simp] theorem embed_ket (n m : ℕ) : embed (ket n m) = hket n m := by
  simp (config := {congrConsts := false}) [embed,ket]

def root (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)

theorem root_sq (n : ℕ) : root n ^ 2 = (n : ℂ) := by
  change (Real.sqrt (n : ℝ) : ℂ)^2 = (n : ℂ)
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

def annihilateA : Core →ₗ[ℂ] Core := Finsupp.linearCombination ℂ
  (fun q : Occupation => match q.1 with
    | 0 => 0
    | n+1 => root (n+1) • ket n q.2)
def annihilateB : Core →ₗ[ℂ] Core := Finsupp.linearCombination ℂ
  (fun q : Occupation => match q.2 with
    | 0 => 0
    | m+1 => root (m+1) • ket q.1 m)
def createA : Core →ₗ[ℂ] Core := Finsupp.linearCombination ℂ
  (fun q : Occupation => root (q.1+1) • ket (q.1+1) q.2)
def createB : Core →ₗ[ℂ] Core := Finsupp.linearCombination ℂ
  (fun q : Occupation => root (q.2+1) • ket q.1 (q.2+1))

@[simp] theorem annihilateA_zero (m : ℕ) : annihilateA (ket 0 m) = 0 := by
  simp (config := {congrConsts := false}) [annihilateA,ket]
@[simp] theorem annihilateB_zero (n : ℕ) : annihilateB (ket n 0) = 0 := by
  simp (config := {congrConsts := false}) [annihilateB,ket]
@[simp] theorem annihilateA_succ (n m : ℕ) :
    annihilateA (ket (n+1) m) = root (n+1) • ket n m := by
  simp (config := {congrConsts := false}) [annihilateA,ket]
@[simp] theorem annihilateB_succ (n m : ℕ) :
    annihilateB (ket n (m+1)) = root (m+1) • ket n m := by
  simp (config := {congrConsts := false}) [annihilateB,ket]
@[simp] theorem createA_ket (n m : ℕ) :
    createA (ket n m) = root (n+1) • ket (n+1) m := by
  simp (config := {congrConsts := false}) [createA,ket]
@[simp] theorem createB_ket (n m : ℕ) :
    createB (ket n m) = root (m+1) • ket n (m+1) := by
  simp (config := {congrConsts := false}) [createB,ket]

/-- The uncontracted external fields in the SELECTED balanced Wick term.
This is a normal-ordered remainder, not an arbitrary raw field ordering. -/
def balanced (v : Core) : Core := createA (createB (annihilateA (annihilateB v)))

theorem balanced_action (n m : ℕ) :
    balanced (ket n m) = ((n : ℂ) * (m : ℂ)) • ket n m := by
  cases n with
  | zero =>
    cases m with
    | zero => simp (config := {congrConsts := false}) [balanced]
    | succ m => simp (config := {congrConsts := false}) [balanced,map_smul]
  | succ n =>
    cases m with
    | zero => simp (config := {congrConsts := false}) [balanced]
    | succ m =>
      have hc : root (m+1) * (root (n+1) * (root (m+1) * root (n+1))) =
          ((n+1 : ℕ) : ℂ) * ((m+1 : ℕ) : ℂ) := by
        calc
          _ = root (n+1)^2 * root (m+1)^2 := by ring
          _ = _ := by rw [root_sq,root_sq]
      simpa (config := {congrConsts := false}) only [balanced,annihilateB_succ,map_smul,annihilateA_succ,
        createB_ket,createA_ket,smul_smul,mul_assoc,hc]

theorem balanced_hilbert_matrix_element (n m : ℕ) :
    inner ℂ (hket n m) (embed (balanced (ket n m))) = (n : ℂ) * (m : ℂ) := by
  rw [balanced_action,map_smul,embed_ket]
  simp (config := {congrConsts := false}) [hket,lp.inner_single_left,lp.single_apply]

/-- The literal external assignment of the PRINTED second Eq54 phase. -/
def printed (v : Core) : Core := createA (createA (annihilateB (annihilateB v)))

theorem printed_action_low (n : ℕ) : printed (ket n 0) = 0 ∧ printed (ket n 1) = 0 := by
  simp (config := {congrConsts := false}) [printed]

theorem printed_action_high (n m : ℕ) :
    printed (ket n (m+2)) =
      (root (m+2) * (root (m+1) * (root (n+1) * root (n+2)))) • ket (n+2) m := by
  simp (config := {congrConsts := false}) [printed,smul_smul,Nat.add_assoc,mul_assoc]

theorem printed_hilbert_matrix_element (n m : ℕ) :
    inner ℂ (hket n m) (embed (printed (ket n m))) = 0 := by
  cases m with
  | zero => simp (config := {congrConsts := false}) [printed]
  | succ m =>
    cases m with
    | zero => simp (config := {congrConsts := false}) [printed]
    | succ m =>
      have hne : ((),(n,m+2)) ≠ ((),(n+2,m)) := by
        intro h
        have hn := congrArg (fun q : Unit × Occupation => q.2.1) h
        change n = n+2 at hn
        omega
      rw [show m+1+1 = m+2 by omega, printed_action_high,map_smul,embed_ket]
      simp (config := {congrConsts := false}) [hket,lp.inner_single_left,lp.single_apply,hne,hne.symm]

theorem actual_NN_external_dictionary (N : ℕ) :
    inner ℂ (hket N N) (embed (balanced (ket N N))) = (N : ℂ)^2 ∧
    inner ℂ (hket N N) (embed (printed (ket N N))) = 0 := by
  exact ⟨by simpa (config := {congrConsts := false}) [pow_two] using balanced_hilbert_matrix_element N N,
    printed_hilbert_matrix_element N N⟩

/- Four distinct roles, in order: A-in, B-out, B-in, A-out. A permutation
assigns each role to a distinct labeled Dyson vertex. The semantic bijection
to precisely the selected two-chain Wick class is derived in DERIVATION.md. -/
abbrev LabeledBalancedAssignment := Equiv.Perm (Fin 4)

theorem labeled_balanced_count : Fintype.card LabeledBalancedAssignment = 24 := by
  norm_num [LabeledBalancedAssignment,Fintype.card_perm]

theorem selected_dyson_cancellation (C : ℂ) :
    (1 / (24 : ℂ)) * (∑ _ : LabeledBalancedAssignment, C) = C := by
  simp (config := {congrConsts := false}) [Finset.sum_const,labeled_balanced_count,nsmul_eq_mul]

/-- Four mass vertices, four external stationary leg normalizations,
and two internal covariance NORMALIZATION factors. The covariance phases
are carried in I, with the accepted physical/literal dictionary separate. -/
def dimensionalWeight (m hbar c : ℂ) : ℂ :=
  (16*m^8/(hbar^12*c^4)) * (hbar^4/(4*m^2)) * (c*hbar)^2

theorem dimensional_weight (m hbar c : ℂ) (hm : m ≠ 0)
    (hh : hbar ≠ 0) (hc : c ≠ 0) :
    dimensionalWeight m hbar c = 4*m^6/(hbar^6*c^2) := by
  unfold dimensionalWeight
  field_simp [hm,hh,hc]
  <;> ring

def selectedCoefficient (N : ℕ) (m hbar c I : ℂ) : ℂ :=
  dimensionalWeight m hbar c *
    inner ℂ (hket N N) (embed (balanced (ket N N))) * I^2

theorem selected_coefficient_return (N : ℕ) (m hbar c I : ℂ)
    (hm : m ≠ 0) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    selectedCoefficient N m hbar c I = 4*m^6*(N : ℂ)^2/(hbar^6*c^2)*I^2 := by
  rw [selectedCoefficient,dimensional_weight m hbar c hm hh hc,
    (actual_NN_external_dictionary N).1]
  ring

/-- SAME already accepted sourceMomentumLine, without reconstruction.
This is the repaired literal coefficient; physical covariance conversion
remains the accepted minus-conjugation dictionary, not a phase equality. -/
theorem actual_source_topology_return (N : ℕ) (m hbar c : ℂ)
    (hm : m ≠ 0) (hh : hbar ≠ 0) (hc : c ≠ 0)
    {G M R gamma L : ℝ}
    (centers : Fin 4 → SixBirdsQGGR.Literature.FiniteTimeScalarAdapter.Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hg : 0 < gamma) (hL : 0 ≤ L)
    (i j : Fin 4) :
    selectedCoefficient N m hbar c
      (CompleteStationaryExchange.Momentum.sourceMomentumLine centers hG hM hR hg hL i j) =
    4*m^6*(N : ℂ)^2/(hbar^6*c^2)*
      (CompleteStationaryExchange.Momentum.sourceMomentumLine centers hG hM hR hg hL i j)^2 :=
  selected_coefficient_return N m hbar c _ hm hh hc

end SixBirdsQGGR.Literature.ActualOccupationWickReturn

end
