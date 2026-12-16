import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Process.SectorReadouts
import SixBirdsQGGR.Operational.L0.ContinuationReadouts
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import SixBirdsQGGR.Dynamics.NativeDynamicsApplication
import Mathlib.Topology.MetricSpace.Cauchy

/-! Unexecuted construction. A genuinely growing correlated source family,
with ordinary partial traces and the ORIGINAL switch as its retained native
process. This does not identify every original Stage-2 embedding with this
family, or assert completion of C1.PAYLOAD/C1.RETURN. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Kronecker

namespace SixBirdsQGGR.Continuum.ActualCorrelatedStages

section FiniteStates
variable {I : Type*} [Fintype I] [DecidableEq I]

def states (I : Type*) [Fintype I] : Set (CMatrix I I) :=
  {A | A.PosSemidef ∧ Matrix.trace A = 1}

theorem positive_closed : IsClosed {A : CMatrix I I | A.PosSemidef} := by
  have hH : IsClosed {A : CMatrix I I | A.IsHermitian} := by
    simp only [Matrix.IsHermitian.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have hQ : IsClosed {A : CMatrix I I | ∀ x : I → ℂ,
      0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    simp only [Complex.nonneg_iff, Set.setOf_forall, Set.setOf_and]
    apply isClosed_iInter
    intro x
    apply IsClosed.inter
    · exact isClosed_le continuous_const (by
        dsimp only [dotProduct, Matrix.mulVec]
        fun_prop)
    · exact isClosed_eq continuous_const (by
        dsimp only [dotProduct, Matrix.mulVec]
        fun_prop)
  simpa only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.setOf_and] using hH.inter hQ

theorem states_closed : IsClosed (states I) :=
  positive_closed.inter (isClosed_eq (by
    change Continuous (fun A : CMatrix I I => ∑ i, A i i)
    fun_prop) continuous_const)

theorem diagonal_bounds (A : CMatrix I I) (hA : A ∈ states I) (i : I) :
    0 ≤ (A i i).re ∧ (A i i).im = 0 ∧ (A i i).re ≤ 1 := by
  have hd j := Complex.nonneg_iff.mp (hA.1.diag_nonneg (i := j))
  have ht : ∑ j, (A j j).re = 1 := by
    have h := congrArg Complex.re hA.2
    change (∑ j, A j j).re = (1 : ℂ).re at h
    simpa only [Complex.re_sum, Complex.one_re] using h
  refine ⟨(hd i).1, (hd i).2.symm, ?_⟩
  calc
    (A i i).re ≤ ∑ j, (A j j).re :=
      Finset.single_le_sum (fun j _ => (hd j).1) (Finset.mem_univ i)
    _ = 1 := ht

/-- A two-dimensional principal compression supplies the bound for EVERY
entry, including singular matrices and arbitrary finite ambient dimensions. -/
theorem entry_bound (A : CMatrix I I) (hA : A ∈ states I) (i j : I) :
    ‖A i j‖ ≤ 1 := by
  let f : Fin 2 → I := fun k => if k = 0 then i else j
  have hp := hA.1.submatrix f
  have hd := (Complex.nonneg_iff.mp hp.det_nonneg).1
  have hi := diagonal_bounds A hA i
  have hj := diagonal_bounds A hA j
  have hji : A j i = star (A i j) := (hA.1.isHermitian.apply j i).symm
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, f, if_pos rfl,
    show (1 : Fin 2) ≠ 0 by decide, if_true, if_false, hji, Complex.sub_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hi.2.1, hj.2.1] at hd
  have hprod : (A i i).re * (A j j).re ≤ 1 :=
    (mul_le_mul hi.2.2 hj.2.2 hj.1 (by norm_num)).trans (by norm_num)
  have hsq : ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hd]
  nlinarith [norm_nonneg (A i j)]

theorem states_compact : IsCompact (states I) := by
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset states_closed
  intro A hA i j
  simpa only [Metric.mem_closedBall, dist_zero_right] using entry_bound A hA i j

def asDensity (A : CMatrix I I) (hA : A ∈ states I) : Density I := ⟨A,hA.1,hA.2⟩

theorem density_mem (A : Density I) : A.matrix ∈ states I := ⟨A.positive,A.trace_one⟩

end FiniteStates

/-- The spectator grows by a genuine two-dimensional physical factor at every
stage. The original switch control is a DIFFERENT, retained factor. -/
def Spectator (n : ℕ) : Type := Nat.rec Unit (fun _ X => X × Fin 2) n

def spectatorFintype (n : ℕ) : Fintype (Spectator n) :=
  Nat.rec (inferInstanceAs (Fintype Unit))
    (fun _ ih => @instFintypeProd _ _ ih (inferInstanceAs (Fintype (Fin 2)))) n
attribute [instance] spectatorFintype

def spectatorDecidableEq (n : ℕ) : DecidableEq (Spectator n) :=
  Classical.decEq (Spectator n)
attribute [instance] spectatorDecidableEq

abbrev Source (n : ℕ) := Process.Qubit × Spectator n
abbrev SourceMatrices := (n : ℕ) → CMatrix (Source n) (Source n)

/-- Discard ONLY the newly appended spectator qubit, with the original control
and every previous spectator matrix coordinate retained. -/
def restrict (n : ℕ) (A : CMatrix (Source (n+1)) (Source (n+1))) :
    CMatrix (Source n) (Source n) := fun i j =>
  ∑ b : Fin 2, A (i.1,(i.2,b)) (j.1,(j.2,b))

theorem restrict_positive (n : ℕ)
    (A : CMatrix (Source (n+1)) (Source (n+1))) (hA : A.PosSemidef) :
    (restrict n A).PosSemidef := by
  have he : restrict n A = ∑ b : Fin 2,
      A.submatrix (fun i : Source n => (i.1,(i.2,b)))
        (fun i : Source n => (i.1,(i.2,b))) := by
    ext i j
    simp only [restrict, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => hA.submatrix _)

theorem restrict_trace (n : ℕ)
    (A : CMatrix (Source (n+1)) (Source (n+1))) :
    Matrix.trace (restrict n A) = Matrix.trace A := by
  change (∑ i : Source n, ∑ b : Fin 2,
      A (i.1,(i.2,b)) (i.1,(i.2,b))) =
    ∑ i : Process.Qubit × (Spectator n × Fin 2), A i i
  simp only [Fintype.sum_prod_type]

theorem restrict_states (n : ℕ)
    (A : CMatrix (Source (n+1)) (Source (n+1)))
    (hA : A ∈ states (Source (n+1))) : restrict n A ∈ states (Source n) :=
  ⟨restrict_positive n A hA.1,(restrict_trace n A).trans hA.2⟩

theorem restrict_add (n : ℕ) (A B : CMatrix (Source (n+1)) (Source (n+1))) :
    restrict n (A+B) = restrict n A + restrict n B := by
  ext i j
  simp only [restrict, Matrix.add_apply, Finset.sum_add_distrib]

theorem restrict_smul (n : ℕ) (r : ℝ)
    (A : CMatrix (Source (n+1)) (Source (n+1))) :
    restrict n (r • A) = r • restrict n A := by
  ext i j
  simp only [restrict, Matrix.smul_apply, Finset.smul_sum]

theorem restrict_continuous (n : ℕ) : Continuous (restrict n) := by
  change Continuous (fun A : CMatrix (Source (n+1)) (Source (n+1)) =>
    fun i j : Source n => ∑ b : Fin 2, A (i.1,(i.2,b)) (j.1,(j.2,b)))
  fun_prop

/-- Constitutive positivity/normalization and the ACTUAL physical marginal
equations. No compactness, parent return, analytic tail or target field. -/
def compatible : Set SourceMatrices :=
  {A | (∀ n, A n ∈ states (Source n)) ∧ ∀ n, restrict n (A (n+1)) = A n}

theorem compatible_closed : IsClosed compatible := by
  change IsClosed ({A : SourceMatrices | ∀ n : ℕ, A n ∈ states (Source n)} ∩
    {A : SourceMatrices | ∀ n : ℕ, restrict n (A (n+1)) = A n})
  apply IsClosed.inter
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun n : ℕ =>
      (states_closed (I := Source n)).preimage (continuous_apply n)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun n : ℕ => isClosed_eq
      ((restrict_continuous n).comp (continuous_apply (n+1))) (continuous_apply n)

/-- Compactness is proved on the entire correlated projective family, rather
than on a product-state subfamily or a necessary-only PSD relaxation. -/
theorem compatible_compact : IsCompact compatible := by
  apply (isCompact_pi_infinite fun n => states_compact (I := Source n)).of_isClosed_subset
    compatible_closed
  intro A hA
  exact hA.1

/-- Complete control marginal, including complex coherences. -/
def control (n : ℕ) (A : CMatrix (Source n) (Source n)) :
    CMatrix Process.Qubit Process.Qubit := partialTraceRight A

theorem control_restrict (n : ℕ)
    (A : CMatrix (Source (n+1)) (Source (n+1))) :
    control n (restrict n A) = control (n+1) A := by
  ext i j
  change (∑ r : Spectator n, ∑ b : Fin 2,
      A (i,(r,b)) (j,(r,b))) =
    ∑ p : Spectator n × Fin 2, A (i,p) (j,p)
  rw [Fintype.sum_prod_type]

theorem control_compatible (A : SourceMatrices) (hA : A ∈ compatible) (n : ℕ) :
    control (n+1) (A (n+1)) = control n (A n) := by
  rw [← control_restrict,hA.2 n]

theorem control_eq_initial (A : SourceMatrices) (hA : A ∈ compatible) (n : ℕ) :
    control n (A n) = control 0 (A 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (control_compatible A hA n).trans ih

/-- The gap is only on the ACTUAL retained flag mass. Joint-state spectral
faithfulness is NOT imposed: pure controls, singular spectators and identically
absent original flags remain available. Coverage of a proposed Stage-2 family
by this declared closed subfamily must still be proved separately. -/
def stratified (delta : ℝ) : Set SourceMatrices :=
  {A | A ∈ compatible ∧ ∀ c : Process.Qubit,
    control 0 (A 0) c c = 0 ∨ delta ≤ (control 0 (A 0) c c).re}

theorem stratified_closed (delta : ℝ) : IsClosed (stratified delta) := by
  change IsClosed (compatible ∩ {A : SourceMatrices | ∀ c : Process.Qubit,
    control 0 (A 0) c c = 0 ∨ delta ≤ (control 0 (A 0) c c).re})
  apply compatible_closed.inter
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro c
  change IsClosed ({A : SourceMatrices | control 0 (A 0) c c = 0} ∪
    {A : SourceMatrices | delta ≤ (control 0 (A 0) c c).re})
  apply IsClosed.union
  · exact isClosed_eq (by
      change Continuous (fun A : SourceMatrices => ∑ r : Spectator 0, A 0 (c,r) (c,r))
      fun_prop) continuous_const
  · exact isClosed_le continuous_const (by
      change Continuous (fun A : SourceMatrices =>
        (∑ r : Spectator 0, A 0 (c,r) (c,r)).re)
      fun_prop)

theorem stratified_compact (delta : ℝ) : IsCompact (stratified delta) :=
  compatible_compact.of_isClosed_subset (stratified_closed delta) (fun _ h => h.1)

theorem stratified_mass_all_stages (delta : ℝ) (A : SourceMatrices)
    (hA : A ∈ stratified delta) (n : ℕ) (c : Process.Qubit) :
    control n (A n) c c = 0 ∨ delta ≤ (control n (A n) c c).re := by
  rw [control_eq_initial A hA.1 n]
  exact hA.2 c

/-- Exact POINTWISE stratification coverage of the entire compatible physical
carrier. The bound may depend on A. It supplies NO common positive floor for
a sequence of DIFFERENT witnesses whose live masses approach zero. -/
theorem every_family_has_positive_stratum (A : SourceMatrices) (hA : A ∈ compatible) :
    ∃ delta : ℝ, 0 < delta ∧ A ∈ stratified delta := by
  let M := control 0 (A 0)
  have hm : M ∈ states Process.Qubit :=
    ⟨partialTraceRight_positive (A 0) (hA.1 0).1,
      (trace_partialTraceRight (A 0)).trans (hA.1 0).2⟩
  let b : Process.Qubit → ℝ := fun c => if M c c = 0 then 1 else (M c c).re
  have hb (c : Process.Qubit) : 0 < b c := by
    dsimp only [b]
    by_cases hc : M c c = 0
    · rw [if_pos hc]
      norm_num
    · rw [if_neg hc]
      have hd := diagonal_bounds M hm c
      have hn : (M c c).re ≠ 0 := by
        intro hr
        apply hc
        apply Complex.ext
        · simpa only [Complex.zero_re] using hr
        · simpa only [Complex.zero_im] using hd.2.1
      exact lt_of_le_of_ne hd.1 (Ne.symm hn)
  refine ⟨min (b 0) (b 1),lt_min (hb 0) (hb 1),hA,?_⟩
  intro c
  by_cases hc : M c c = 0
  · exact Or.inl hc
  · apply Or.inr
    have hl : min (b 0) (b 1) ≤ b c := by
      fin_cases c
      · exact min_le_left _ _
      · exact min_le_right _ _
    simpa only [b,if_neg hc] using hl

def supportStratum (delta : ℝ) (S : Finset Process.Qubit) : Set SourceMatrices :=
  {A | A ∈ compatible ∧ ∀ c : Process.Qubit,
    if c ∈ S then delta ≤ (control 0 (A 0) c c).re else control 0 (A 0) c c = 0}

theorem supportStratum_closed (delta : ℝ) (S : Finset Process.Qubit) :
    IsClosed (supportStratum delta S) := by
  change IsClosed (compatible ∩ {A : SourceMatrices | ∀ c : Process.Qubit,
    if c ∈ S then delta ≤ (control 0 (A 0) c c).re else control 0 (A 0) c c = 0})
  apply compatible_closed.inter
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro c
  by_cases hc : c ∈ S
  · simp only [if_pos hc]
    exact isClosed_le continuous_const (by
      change Continuous (fun A : SourceMatrices =>
        (∑ r : Spectator 0, A 0 (c,r) (c,r)).re)
      fun_prop)
  · simp only [if_neg hc]
    exact isClosed_eq (by
      change Continuous (fun A : SourceMatrices => ∑ r : Spectator 0, A 0 (c,r) (c,r))
      fun_prop) continuous_const

theorem supportStratum_compact (delta : ℝ) (S : Finset Process.Qubit) :
    IsCompact (supportStratum delta S) :=
  compatible_compact.of_isClosed_subset (supportStratum_closed delta S) (fun _ h => h.1)

def half : Density Process.Qubit where
  matrix := (1/2 : ℝ) • (1 : CMatrix Process.Qubit Process.Qubit)
  positive := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1/2)
  trace_one := by norm_num [Matrix.trace_smul, Matrix.trace_one]

def unitDensity : Density Unit where
  matrix := 1
  positive := Matrix.PosSemidef.one
  trace_one := by simp only [Matrix.trace_one, Fintype.card_unit, Nat.cast_one]

/-- The actual product tracial density, not an asserted PSD recognition table. -/
def noise (n : ℕ) : Density (Source n) :=
  Nat.rec (half.tensor unitDensity)
    (fun n d => (d.tensor half).reindex
      (Equiv.prodAssoc Process.Qubit (Spectator n) (Fin 2))) n

theorem noise_entry (n : ℕ) (i j : Source n) :
    (noise n).matrix i j =
      if i = j then ((1/2 : ℂ)^(n+1)) else 0 := by
  classical
  induction n with
  | zero =>
    rcases i with ⟨i,⟨⟩⟩
    rcases j with ⟨j,⟨⟩⟩
    change ((1/2 : ℝ) • (1 : CMatrix Process.Qubit Process.Qubit)) i j *
      (1 : CMatrix Unit Unit) () () = _
    by_cases hij : i = j <;>
      simp only [Matrix.kronecker_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Prod.mk.injEq, and_true, Nat.zero_add, pow_one, hij, if_true, if_false, mul_one, mul_zero]
  | succ n ih =>
    rcases i with ⟨i,r,b⟩
    rcases j with ⟨j,s,c⟩
    change (noise n).matrix (i,r) (j,s) *
      (((1/2 : ℝ) • (1 : CMatrix Process.Qubit Process.Qubit)) b c) = _
    rw [ih]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Prod.mk.injEq, pow_succ]
    by_cases h1 : i = j <;> by_cases h2 : r = s <;> by_cases h3 : b = c <;>
      simp only [Prod.mk.injEq,h1,h2,h3,true_and,false_and,and_true,and_false,
        if_true,if_false,mul_zero,zero_mul,mul_one]
    all_goals
      symm
      apply if_neg
      intro he
      have hfst := congrArg (fun x : Spectator n × Fin 2 => x.1) he
      have hsnd := congrArg (fun x : Spectator n × Fin 2 => x.2) he
      first
      | exact h2 hfst
      | exact h3 hsnd

theorem noise_restrict (n : ℕ) : restrict n (noise (n+1)).matrix = (noise n).matrix := by
  ext i j
  change (∑ b : Fin 2, (noise (n+1)).matrix (i.1,(i.2,b)) (j.1,(j.2,b))) =
    (noise n).matrix i j
  simp only [noise_entry, Fin.sum_univ_two]
  by_cases h : i = j
  · subst j
    simp only [eq_self_iff_true, if_true, pow_succ]
    ring
  · have hb (b : Fin 2) : (i.1,(i.2,b)) ≠ (j.1,(j.2,b)) := by
      intro he
      apply h
      exact Prod.ext (congrArg (fun x : Source (n+1) => x.1) he)
        (congrArg (fun x : Source (n+1) => x.2.1) he)
    rw [if_neg (hb 0), if_neg (hb 1), if_neg h, zero_add]

theorem noise_compatible : (fun n => (noise n).matrix) ∈ compatible :=
  ⟨fun n => density_mem (noise n),noise_restrict⟩

def appendNoise (n : ℕ) (rho : Density (Source n)) : Density (Source (n+1)) :=
  (rho.tensor half).reindex (Equiv.prodAssoc Process.Qubit (Spectator n) (Fin 2))

theorem appendNoise_restrict (n : ℕ) (rho : Density (Source n)) :
    restrict n (appendNoise n rho).matrix = rho.matrix := by
  ext i j
  change (∑ b : Fin 2, rho.matrix i j * half.matrix b b) = rho.matrix i j
  rw [← Finset.mul_sum]
  change rho.matrix i j * Matrix.trace half.matrix = rho.matrix i j
  rw [half.trace_one,mul_one]

/-- An arbitrary correlated physical two-qubit seed is retained, including
mixed, singular and entangled seeds. Only subsequent NEW spectator sites are
prepared tracially; this witness does not restrict the universal carrier. -/
def seededTail (rho : Density (Source 1)) (n : ℕ) : Density (Source (n+1)) :=
  Nat.rec rho (fun n d => appendNoise (n+1) d) n

def seeded (rho : Density (Source 1)) : SourceMatrices := fun n =>
  Nat.casesOn n (restrict 0 rho.matrix) (fun k => (seededTail rho k).matrix)

theorem seeded_compatible (rho : Density (Source 1)) : seeded rho ∈ compatible := by
  constructor
  · intro n
    cases n with
    | zero => exact restrict_states 0 rho.matrix (density_mem rho)
    | succ n => exact density_mem (seededTail rho n)
  · intro n
    cases n with
    | zero => rfl
    | succ n => exact appendNoise_restrict (n+1) (seededTail rho n)

theorem seeded_exact (rho : Density (Source 1)) : seeded rho 1 = rho.matrix := rfl

theorem every_correlated_seed_covered (rho : Density (Source 1)) :
    ∃ A ∈ compatible, A 1 = rho.matrix :=
  ⟨seeded rho,seeded_compatible rho,seeded_exact rho⟩

/-- Trace over every spectator, including the empty stage, returns the SAME
full control density. This is a derived normalization identity. -/
theorem noise_control (n : ℕ) : control n (noise n).matrix = half.matrix := by
  induction n with
  | zero =>
    ext i j
    change (∑ u : Unit, half.matrix i j * (1 : CMatrix Unit Unit) u u) = half.matrix i j
    simp only [Fintype.sum_unique, Matrix.one_apply, if_pos rfl, if_true, mul_one]
  | succ n ih => rw [← control_restrict,noise_restrict,ih]

def regularize (epsilon : ℝ) (A : SourceMatrices) : SourceMatrices :=
  fun n => (1-epsilon) • A n + epsilon • (noise n).matrix

theorem regularize_continuous (epsilon : ℝ) : Continuous (regularize epsilon) := by
  change Continuous (fun A : SourceMatrices =>
    fun n => (1-epsilon) • A n + epsilon • (noise n).matrix)
  fun_prop

theorem regularize_compatible (epsilon : ℝ) (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (A : SourceMatrices) (hA : A ∈ compatible) : regularize epsilon A ∈ compatible := by
  constructor
  · intro n
    refine ⟨((hA.1 n).1.smul (sub_nonneg.mpr he1)).add
      ((noise n).positive.smul he0), ?_⟩
    change Matrix.trace ((1-epsilon) • A n + epsilon • (noise n).matrix) = 1
    rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
      (hA.1 n).2,(noise n).trace_one,← add_smul]
    simp
  · intro n
    dsimp only [regularize]
    rw [restrict_add,restrict_smul,restrict_smul,hA.2 n,noise_restrict]

theorem regularized_floor (epsilon : ℝ) (he1 : epsilon ≤ 1)
    (A : SourceMatrices) (hA : A ∈ compatible) (n : ℕ) :
    (regularize epsilon A n - epsilon • (noise n).matrix).PosSemidef := by
  have h : regularize epsilon A n - epsilon • (noise n).matrix =
      (1-epsilon) • A n := by dsimp only [regularize]; abel
  rw [h]
  exact (hA.1 n).1.smul (sub_nonneg.mpr he1)

theorem regularized_control (epsilon : ℝ) (A : SourceMatrices) (n : ℕ) :
    control n (regularize epsilon A n) =
      (1-epsilon) • control n (A n) + epsilon • half.matrix := by
  ext i j
  change control n ((1-epsilon) • A n + epsilon • (noise n).matrix) i j =
    ((1-epsilon) • control n (A n) + epsilon • half.matrix) i j
  have h := congrArg (fun T : CMatrix Process.Qubit Process.Qubit =>
    ((1-epsilon) • control n (A n)) i j + (epsilon • T) i j) (noise_control n)
  change ((1-epsilon) • control n (A n)) i j +
      (epsilon • control n (noise n).matrix) i j =
    ((1-epsilon) • control n (A n)) i j + (epsilon • half.matrix) i j at h
  delta control at h ⊢
  delta partialTraceRight at h ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib,
    Finset.smul_sum] at h ⊢
  exact h

/-- The original flag floor is UNIFORM in the physical spectator size.
No branch is dropped and neither parent is replaced by its weighted version. -/
theorem original_flag_floor (epsilon : ℝ) (he1 : epsilon ≤ 1)
    (A : SourceMatrices) (hA : A ∈ compatible) (n : ℕ) (c : Process.Qubit) :
    epsilon/2 ≤ (control n (regularize epsilon A n) c c).re := by
  have hp := partialTraceRight_positive (A n) (hA.1 n).1
  have hn : 0 ≤ (control n (A n) c c).re :=
    (Complex.nonneg_iff.mp (hp.diag_nonneg (i := c))).1
  rw [regularized_control]
  dsimp only [half]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,if_true,
    Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr he1) hn]

def regularizedFamily (epsilon : ℝ) : Set SourceMatrices := regularize epsilon '' compatible

theorem regularizedFamily_compact (epsilon : ℝ) : IsCompact (regularizedFamily epsilon) :=
  compatible_compact.image (regularize_continuous epsilon)

theorem regularizedFamily_closed (epsilon : ℝ) : IsClosed (regularizedFamily epsilon) :=
  (regularizedFamily_compact epsilon).isClosed

theorem regularized_in_stratified (epsilon : ℝ) (he0 : 0 ≤ epsilon)
    (he1 : epsilon ≤ 1) (A : SourceMatrices) (hA : A ∈ compatible) :
    regularize epsilon A ∈ stratified (epsilon/2) :=
  ⟨regularize_compatible epsilon he0 he1 A hA,
    fun c => Or.inr (original_flag_floor epsilon he1 A hA 0 c)⟩

/-- This is the ORIGINAL native switch applied isometrically to the original
control, with the ACTUAL correlated spectator retained. -/
def encoded (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) :
    CMatrix (Process.Wire × Spectator n) (Process.Wire × Spectator n) :=
  (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))) * A *
    (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n)))ᴴ

theorem encoded_positive (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) (hA : A.PosSemidef) :
    (encoded n psi A).PosSemidef := hA.mul_mul_conjTranspose_same _

theorem encoded_isometry (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) :
    IsEncoding (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))) := by
  change (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n)))ᴴ *
    (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))) = 1
  have hE : (Process.encoding psi)ᴴ * Process.encoding psi = 1 :=
    Process.encoding_isometry psi hpsi
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hE]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

theorem encoded_trace (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : CMatrix (Source n) (Source n)) :
    Matrix.trace (encoded n psi A) = Matrix.trace A :=
  encoding_trace _ (encoded_isometry n psi hpsi) A

/-- Complete same-stage inverse on the encoded range, with the whole original
control and correlated spectator. No inaccessible purification is introduced. -/
theorem encoded_compression (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : CMatrix (Source n) (Source n)) :
    (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n)))ᴴ *
      encoded n psi A *
      (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))) = A := by
  let E := Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))
  have hE : Eᴴ * E = 1 := encoded_isometry n psi hpsi
  change Eᴴ * (E*A*Eᴴ) * E = A
  calc
    Eᴴ * (E*A*Eᴴ) * E = (Eᴴ*E) * A * (Eᴴ*E) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hE,Matrix.one_mul,Matrix.mul_one]

/-- ALL complex finite-stage physical operators, including operators coupling
the switch and spectator, return through the actual isometry. This is the
complete ordinary Born pairing, not a scalar-only chosen comparison. -/
theorem every_growing_operator_return (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n))
    (T : CMatrix (Process.Wire × Spectator n) (Process.Wire × Spectator n)) :
    Matrix.trace (T * encoded n psi A) =
      Matrix.trace (((Process.encoding psi ⊗ₖ
        (1 : CMatrix (Spectator n) (Spectator n)))ᴴ * T *
        (Process.encoding psi ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n)))) * A) :=
  trace_encoded_pairing _ A T

/-- Entrywise spectator discard: no product-state assumption on A. This is a
full complex matrix identity, not merely diagonal Born agreement. -/
theorem encoded_discard (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) :
    partialTraceRight (encoded n psi A) =
      Process.encoding psi * control n A * (Process.encoding psi)ᴴ := by
  ext i j
  delta encoded
  delta control
  delta partialTraceRight
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite, star_one, star_zero,
    star_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul]
  apply congrArg (fun z : ℂ => z * star (Process.encoding psi j c))
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The returned original process uses its actual trace-four convention. -/
theorem original_switch_return (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) :
    (4 : ℂ) • partialTraceRight (encoded n psi A) = Process.switch psi (control n A) := by
  rw [encoded_discard]
  dsimp only [Process.encoding, Process.switch]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num

/-- Both ORIGINAL matrix parents commute with spectator discard; this uses
the actual zero-at-absent convention and retains every complex entry. -/
theorem original_parent_return (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) :
    Process.sectorWeight ((4 : ℂ) • partialTraceRight (encoded n psi A)) =
        Process.sectorWeight (Process.switch psi (control n A)) ∧
    Process.conditionalComb ((4 : ℂ) • partialTraceRight (encoded n psi A)) =
        Process.conditionalComb (Process.switch psi (control n A)) := by
  rw [original_switch_return]
  exact ⟨rfl,rfl⟩

/-- Actual original normalized parent return: the lower bound removes the
division singularity by proof, while retaining the original definition. -/
theorem regularized_native_quantum (epsilon : ℝ) (he0 : 0 < epsilon)
    (he1 : epsilon ≤ 1) (A : SourceMatrices) (hA : A ∈ compatible)
    (n : ℕ) (psi : Process.Qubit → ℂ) (hpsi : Process.Normalized psi)
    (c : Process.Qubit) :
    Process.conditionalComb
      ((4 : ℂ) • partialTraceRight (encoded n psi (regularize epsilon A n))) c =
      Process.branch psi c := by
  rw [original_switch_return]
  apply Process.conditionalComb_switch_nonzero psi hpsi
  intro h
  have hl := original_flag_floor epsilon he1 A hA n c
  rw [h,Complex.zero_re] at hl
  linarith

theorem regularized_native_geometry (epsilon : ℝ)
    (A : SourceMatrices) (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (c : Process.Qubit) :
    Process.sectorWeight
      ((4 : ℂ) • partialTraceRight (encoded n psi (regularize epsilon A n))) c =
      control n (regularize epsilon A n) c c := by
  rw [original_switch_return,Process.sectorWeight_switch psi hpsi]

/-- Exact boundary rule for EVERY member of the growing family, including
pure control endpoints. A positive-gap family never silently substitutes the
retained nonzero branch for the original native zero convention. -/
theorem native_boundary_rule (A : SourceMatrices) (n : ℕ)
    (psi : Process.Qubit → ℂ) (hpsi : Process.Normalized psi) (c : Process.Qubit) :
    Process.conditionalComb ((4 : ℂ) • partialTraceRight (encoded n psi (A n))) c =
      if control n (A n) c c = 0 then 0 else Process.branch psi c := by
  rw [original_switch_return,Process.conditionalComb_switch psi hpsi]

theorem native_absence_all_stages (A : SourceMatrices) (hA : A ∈ compatible)
    (psi : Process.Qubit → ℂ) (hpsi : Process.Normalized psi)
    (c : Process.Qubit) (hc : control 0 (A 0) c c = 0) (n : ℕ) :
    Process.conditionalComb ((4 : ℂ) • partialTraceRight (encoded n psi (A n))) c = 0 := by
  rw [native_boundary_rule A n psi hpsi c,control_eq_initial A hA n,if_pos hc]

def supportedQuantum (psi : Process.Qubit → ℂ) (S : Finset Process.Qubit) :
    Process.Qubit → CMatrix Process.Wire Process.Wire :=
  fun c => if c ∈ S then Process.branch psi c else 0

theorem supported_quantum_return (delta : ℝ) (hd : 0 < delta)
    (S : Finset Process.Qubit) (A : SourceMatrices) (hA : A ∈ supportStratum delta S)
    (n : ℕ) (psi : Process.Qubit → ℂ) (hpsi : Process.Normalized psi) :
    Process.conditionalComb
      ((4 : ℂ) • partialTraceRight (encoded n psi (A n))) = supportedQuantum psi S := by
  funext c
  rw [native_boundary_rule A n psi hpsi c,control_eq_initial A hA.1 n]
  dsimp only [supportedQuantum]
  by_cases hc : c ∈ S
  · have hm := hA.2 c
    rw [if_pos hc] at hm
    have hn : control 0 (A 0) c c ≠ 0 := by
      intro hz
      rw [hz,Complex.zero_re] at hm
      linarith
    rw [if_neg hn,if_pos hc]
  · have hm := hA.2 c
    rw [if_neg hc] at hm
    rw [if_pos hm,if_neg hc]

/-- Full growing physical matrices plus BOTH native matrix parents, without
metadata/analytic claims. On a fixed support stratum the displayed quantum
coordinate is proved equal to the ORIGINAL conditionalComb. -/
def physicalGraphPoint (psi : Process.Qubit → ℂ) (S : Finset Process.Qubit)
    (A : SourceMatrices) :=
  (A, (fun n => encoded n psi (A n)), supportedQuantum psi S,
    fun c => control 0 (A 0) c c)

theorem physicalGraphPoint_continuous (psi : Process.Qubit → ℂ) (S : Finset Process.Qubit) :
    Continuous (physicalGraphPoint psi S) := by
  change Continuous (fun A : SourceMatrices =>
    (A, (fun n => encoded n psi (A n)), supportedQuantum psi S,
      fun c => control 0 (A 0) c c))
  delta encoded
  delta control
  delta partialTraceRight
  fun_prop

/-- An actual complete growing physical/matrix-parent compact graph for each
arbitrary original target psi and declared closed support stratum. This is
not a proof of original Stage-2/analytic/metadata coverage. -/
theorem physical_graph_compact (delta : ℝ) (S : Finset Process.Qubit)
    (psi : Process.Qubit → ℂ) :
    IsCompact (physicalGraphPoint psi S '' supportStratum delta S) :=
  (supportStratum_compact delta S).image (physicalGraphPoint_continuous psi S)

/-- Exact finite-stage quantum tomography, without positivity restrictions on
the test matrix. Every original finite operator expectation is retained. -/
theorem every_operator_return (n : ℕ) (psi : Process.Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) (T : CMatrix Process.Wire Process.Wire) :
    Matrix.trace (T * ((4 : ℂ) • partialTraceRight (encoded n psi A))) =
      Matrix.trace (T * Process.switch psi (control n A)) := by
  rw [original_switch_return]

/-- An ACTUAL original operational nominal preparation, reconstructed from
the retained marginal. The parent table is not a supplied target field. -/
def retainedNominal (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : SourceMatrices) (hA : A ∈ compatible) :
    Operational.Experiments.Physical.Nominal.Carrier :=
  Operational.Experiments.Physical.Nominal.realize psi hpsi
    ⟨control n (A n),partialTraceRight_positive (A n) (hA.1 n).1,
      (trace_partialTraceRight (A n)).trans (hA.1 n).2⟩

theorem retainedNominal_matrix (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : SourceMatrices) (hA : A ∈ compatible) :
    Operational.Experiments.Physical.matrix (retainedNominal n psi hpsi A hA).val =
      (4 : ℂ) • partialTraceRight (encoded n psi (A n)) := by
  exact (Operational.Experiments.Physical.Nominal.realize_matrix psi hpsi _).trans
    (original_switch_return n psi (A n)).symm

/-- All original trusted lab words, all their outcomes, and all sixteen
declared local-frame settings. This is a native operational return, not an
identification of an unrelated entry tester with the original QueryTable. -/
theorem retainedNominal_all_queries (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : SourceMatrices) (hA : A ∈ compatible)
    (c : Process.Qubit) (P Q : List Operational.TrustedLab.Symbol)
    (w : Operational.TrustedLab.Outcomes P) (v : Operational.TrustedLab.Outcomes Q)
    (r : Process.LocalFrame.Setting) (o : Process.Qubit) :
    Operational.Experiments.Physical.Nominal.quantum (retainedNominal n psi hpsi A hA)
      c P Q w v r o =
      (Process.bornFinal (Operational.TrustedLab.wordChoi P w)
        (Operational.TrustedLab.wordChoi Q v) (Process.LocalFrame.finalEffect r o)
        (Process.conditionalComb
          ((4 : ℂ) • partialTraceRight (encoded n psi (A n))) c)).re := by
  rw [Operational.Experiments.Physical.Nominal.quantum_return]
  dsimp only [Operational.Experiments.Physical.Nominal.quantumMatrix]
  rw [retainedNominal_matrix]

theorem retainedNominal_geometry (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : SourceMatrices) (hA : A ∈ compatible)
    (c : Process.Qubit) :
    (Operational.Experiments.Physical.Nominal.geometry
      (retainedNominal n psi hpsi A hA) c : ℂ) = control n (A n) c c :=
  Operational.Experiments.Physical.Nominal.geometry_realize psi hpsi _ c

/-- On this actual NOMINAL preparation, the normalizer is its SOURCE flag mass
for every complete native context, not one selected later event probability.
No protocol-independent flag-mass claim on every native State is made. -/
theorem retainedNominal_context_normalizer (n : ℕ) (psi : Process.Qubit → ℂ)
    (hpsi : Process.Normalized psi) (A : SourceMatrices) (hA : A ∈ compatible)
    (c : Process.Qubit) (P Q : List Operational.TrustedLab.Symbol)
    (r : Process.LocalFrame.Setting) :
    Operational.History.ContinuationReadouts.normalizer
      (retainedNominal n psi hpsi A hA).val c P Q r =
    Operational.Experiments.Physical.Nominal.geometry
      (retainedNominal n psi hpsi A hA) c :=
  Operational.History.ContinuationReadouts.nominal_normalizer _ c P Q r

end SixBirdsQGGR.Continuum.ActualCorrelatedStages

#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.entry_bound
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.states_compact
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.compatible_compact
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.every_correlated_seed_covered
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.stratified_compact
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.every_family_has_positive_stratum
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.original_flag_floor
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.original_switch_return
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.encoded_compression
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.every_growing_operator_return
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.regularized_native_quantum
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.supported_quantum_return
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.physical_graph_compact
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.retainedNominal_all_queries
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.retainedNominal_context_normalizer

/-! A strong norm on ALL growing physical matrix coordinates. This part does
not call the product topology an analytic/jet norm. In particular it does not
assert that the ORIGINAL C1 physical comparison norm equals this norm. -/
namespace SixBirdsQGGR.Continuum.ActualCorrelatedStages
open scoped Matrix.Norms.Elementwise

abbrev Witness := {A : SourceMatrices // A ∈ compatible}
abbrev StrongMatrices := lp (fun n => CMatrix (Source n) (Source n)) (1 : ENNReal)

instance oneExponent : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩

instance witnessCompactSpace : CompactSpace Witness :=
  isCompact_iff_compactSpace.mp compatible_compact

theorem witness_stage_norm (A : Witness) (n : ℕ) : ‖A.val n‖ ≤ 1 :=
  (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (entry_bound (A.val n) (A.property.1 n))

def strongBlock (n : ℕ) (A : Witness) : StrongMatrices :=
  lp.single 1 n (((1/2 : ℝ)^n) • A.val n)

theorem strongBlock_bound (n : ℕ) (A : Witness) :
    ‖strongBlock n A‖ ≤ (1/2 : ℝ)^n := by
  rw [strongBlock,lp.norm_single (by norm_num : (0 : ENNReal) < 1),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by norm_num) n)]
  exact (mul_le_mul_of_nonneg_left (witness_stage_norm A n)
    (pow_nonneg (by norm_num) n)).trans_eq (mul_one _)

theorem strongBlock_continuous (n : ℕ) : Continuous (strongBlock n) := by
  apply (lp.isometry_single (E := fun n => CMatrix (Source n) (Source n))
    (p := (1 : ENNReal)) n).continuous.comp
  exact continuous_const.smul ((continuous_apply n).comp continuous_subtype_val)

theorem geometric_summable : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
  summable_geometric_of_norm_lt_one (by norm_num)

theorem strongBlock_summable (A : Witness) : Summable (fun n => strongBlock n A) :=
  geometric_summable.of_norm_bounded (fun n => strongBlock_bound n A)

def strong (A : Witness) : StrongMatrices := ∑' n, strongBlock n A

theorem strong_continuous : Continuous strong :=
  continuous_tsum strongBlock_continuous geometric_summable strongBlock_bound

def strongCoordinate (n : ℕ) : StrongMatrices →L[ℂ] CMatrix (Source n) (Source n) where
  toFun A := A n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply n).comp
    (lp.uniformContinuous_coe (p := (1 : ENNReal))).continuous

/-- No finite coordinate, coherence or finite operator test is quotiented
away. The nonzero weight is explicitly inverted by each readout. -/
theorem strong_coordinate (A : Witness) (n : ℕ) :
    strong A n = ((1/2 : ℝ)^n) • A.val n := by
  change strongCoordinate n (strong A) = _
  dsimp only [strong]
  rw [(strongCoordinate n).map_tsum (strongBlock_summable A)]
  rw [tsum_eq_single n]
  · exact lp.single_apply_self (E := fun n => CMatrix (Source n) (Source n))
      (1 : ENNReal) n (((1/2 : ℝ)^n) • A.val n)
  · intro j hj
    exact lp.single_apply_ne (E := fun n => CMatrix (Source n) (Source n))
      (1 : ENNReal) j (((1/2 : ℝ)^j) • A.val j) (Ne.symm hj)

theorem strong_injective : Function.Injective strong := by
  intro A B h
  apply Subtype.ext
  funext n
  have hn := congrArg (fun x : StrongMatrices => x n) h
  change strong A n = strong B n at hn
  rw [strong_coordinate,strong_coordinate] at hn
  exact (smul_right_injective _ (pow_ne_zero n (by norm_num : (1/2 : ℝ) ≠ 0))) hn

theorem strong_range_compact : IsCompact (Set.range strong) :=
  isCompact_range strong_continuous

theorem strong_range_closed : IsClosed (Set.range strong) :=
  strong_range_compact.isClosed

/-- The physical prefix approximations converge UNIFORMLY on the entire
correlated carrier in the declared strong norm, by the proved geometric
majorant. These are actual vanishing physical matrix tails, not assumed
budgets and not an estimate on as-yet-unconstructed analytic jet coordinates. -/
theorem physical_prefix_uniform_return :
    TendstoUniformly
      (fun N A => ∑ n ∈ Finset.range N, strongBlock n A)
      strong Filter.atTop :=
  tendstoUniformly_tsum_nat geometric_summable strongBlock_bound

end SixBirdsQGGR.Continuum.ActualCorrelatedStages

#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.strong_coordinate
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.strong_injective
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.strong_range_compact
#print axioms SixBirdsQGGR.Continuum.ActualCorrelatedStages.physical_prefix_uniform_return

/-! Unexecuted SOURCE. Exact finite histories of the ACTUAL D1 dispatcher.
This does not assert compactness of the full current-state orbit, or identify
an infinite-history target with the ORIGINAL C1 endpoint. -/
noncomputable section
namespace SixBirdsQGGR.Continuum.ActualNativeHistory
open Dynamics.InternalFinalChannelDispatcher Dynamics.NativeDynamicsApplication

abbrev ParentPair := QuantumView × GeometryView
abbrev History (n : ℕ) := Fin (n+1) → ParentPair

def history (n : ℕ) (s : State) : History n := fun t =>
  (quantumView (run t.val s),geometryView (run t.val s))

def projection {m n : ℕ} (h : m ≤ n) (x : History n) : History m := fun t =>
  x ⟨t.val,lt_of_lt_of_le t.isLt (Nat.succ_le_succ h)⟩

theorem projection_history {m n : ℕ} (h : m ≤ n) (s : State) :
    projection h (history n s) = history m s := rfl

theorem projection_identity (n : ℕ) (x : History n) : projection le_rfl x = x := rfl

theorem projection_composition {l m n : ℕ} (h : l ≤ m) (k : m ≤ n) (x : History n) :
    projection h (projection k x) = projection (h.trans k) x := rfl

def readAt {n : ℕ} (t : ℕ) (ht : t ≤ n) (x : History n) : ParentPair :=
  x ⟨t,Nat.lt_succ_of_le ht⟩

/-- The genuine F43-style stage equation is for a FIXED covered question.
It is not equality of entire different-length history vectors. -/
theorem fixed_question_stage_equation {m n : ℕ} (h : m ≤ n)
    (t : ℕ) (ht : t ≤ m) (x : History n) :
    readAt t ht (projection h x) = readAt t (ht.trans h) x := rfl

theorem fixed_question_return (s : State) (n t : ℕ) (ht : t ≤ n) :
    readAt t ht (history n s) = (quantumView (run t s),geometryView (run t s)) := rfl

def reached (n : ℕ) : Set (History n) := Set.range (history n)

/-- Every reached finite history lifts through each later ACTUAL history.
The lift uses the SAME initial physical state and the SAME declared program. -/
theorem projection_surjective {m n : ℕ} (h : m ≤ n) :
    ∀ x ∈ reached m, ∃ y ∈ reached n, projection h y = x := by
  rintro x ⟨s,rfl⟩
  exact ⟨history n s,⟨s,rfl⟩,rfl⟩

theorem finite_questions_covered (T : Finset ℕ) :
    ∃ N : ℕ, ∀ t ∈ T, t ≤ N :=
  ⟨T.sup id,fun t ht => Finset.le_sup (f := (id : ℕ → ℕ)) ht⟩

/-- The readout is the WHOLE actual contextual quantum table plus geometry,
with program/terminal/phase/elapsed/schedule copied into BOTH coordinates. -/
theorem full_parent_history_return (s : State) (n : ℕ) (t : Fin (n+1)) :
    history n s t =
      ((metadata (run t.val s),
        Operational.History.ContinuationReadouts.quantum (run t.val s).point.val),
       (metadata (run t.val s),
        Operational.History.ContinuationReadouts.geometry (run t.val s).point.val)) := rfl

theorem both_elapsed_returns (s : State) (n : ℕ) (t : Fin (n+1)) :
    (history n s t).1.1.elapsed = s.elapsed+t.val ∧
    (history n s t).2.1.elapsed = s.elapsed+t.val :=
  ⟨run_elapsed t.val s,run_elapsed t.val s⟩

def elapsedReadout (s : State) (n : ℕ) : ℝ := ((run n s).elapsed : ℝ)

theorem elapsedReadout_formula (s : State) (n : ℕ) :
    elapsedReadout s n = (s.elapsed : ℝ)+(n : ℝ) := by
  dsimp only [elapsedReadout]
  rw [run_elapsed,Nat.cast_add]

/-- A concrete necessary norm/readout obstruction. A physical comparison
which uniformly retains the CURRENT clock cannot make this all-step orbit
Cauchy. This does not foreclose a covered finite-history embedding family. -/
theorem current_elapsed_not_cauchy (s : State) : ¬ CauchySeq (elapsedReadout s) := by
  intro h
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h (1/2) (by norm_num)
  have hh := hN N le_rfl (N+1) (by omega)
  rw [elapsedReadout_formula,elapsedReadout_formula] at hh
  have hd : dist ((s.elapsed : ℝ)+(N : ℝ))
      ((s.elapsed : ℝ)+((N+1 : ℕ) : ℝ)) = 1 := by
    rw [Real.dist_eq]
    have he : (s.elapsed : ℝ)+(N : ℝ)-
        ((s.elapsed : ℝ)+((N+1 : ℕ) : ℝ)) = -1 := by
      push_cast
      ring
    rw [he]
    norm_num
  rw [hd] at hh
  norm_num at hh

end SixBirdsQGGR.Continuum.ActualNativeHistory

#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.projection_history
#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.projection_composition
#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.fixed_question_stage_equation
#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.projection_surjective
#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.finite_questions_covered
#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.full_parent_history_return
#print axioms SixBirdsQGGR.Continuum.ActualNativeHistory.current_elapsed_not_cauchy

