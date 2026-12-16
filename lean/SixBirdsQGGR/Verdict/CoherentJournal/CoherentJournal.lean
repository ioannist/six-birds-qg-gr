import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Process.InstrumentEnvironment

/-! Exact effects and actual coherent population return for the sixteen-label
native journal. The physical circuit and observation attachment are separate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Process Mediation

abbrev Bit := Fin 2
abbrev Local := CMatrix Bit Bit
abbrev Matter := Classification.Path
abbrev Label := Fin 4 × Fin 4

def x : Local := !![0, 1; 1, 0]
def y : Local := !![0, -Complex.I; Complex.I, 0]
def z : Local := !![1, 0; 0, -1]

private theorem x_hermitian : x.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [x, Matrix.conjTranspose_apply]

private theorem y_hermitian : y.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [y, Matrix.conjTranspose_apply]

private theorem z_hermitian : z.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [z, Matrix.conjTranspose_apply]

private theorem x_sq : x * x = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [x, Matrix.mul_apply, Fin.sum_univ_two]

private theorem y_sq : y * y = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [y, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem z_sq : z * z = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [z, Matrix.mul_apply, Fin.sum_univ_two]

private theorem one_add_positive (P : Local) (hP : P.IsHermitian) (hsq : P * P = 1) :
    (1 + P).PosSemidef := by
  have hg := Matrix.posSemidef_conjTranspose_mul_self (1 + P)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hP.eq, add_mul,
    one_mul, mul_add, mul_one, hsq] at hg
  have h := hg.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  convert h using 1
  module

private theorem one_sub_positive (P : Local) (hP : P.IsHermitian) (hsq : P * P = 1) :
    (1 - P).PosSemidef := by
  simpa only [sub_eq_add_neg] using one_add_positive (-P) hP.neg (by simpa using hsq)

/-- The actual P7019 local effects at epsilon 1/32, an interior allowed value. -/
def effect (i : Fin 4) : Local :=
  ![(1 / 4 : ℝ) • (1 - (1 / 32 : ℝ) • (x + y + z)),
    (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • x),
    (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • y),
    (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • z)] i

private theorem perturbed_one_positive (P : Local) (hP : (1 + P).PosSemidef) :
    ((1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • P)).PosDef := by
  have hI : ((31 / 32 : ℝ) • (1 : Local)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  have h := (hI.add_posSemidef (hP.smul (show (0 : ℝ) ≤ 1 / 32 by norm_num))).smul
    (show (0 : ℝ) < 1 / 4 by norm_num)
  convert h using 1
  module

theorem effect_posDef (i : Fin 4) : (effect i).PosDef := by
  have hx := one_sub_positive x x_hermitian x_sq
  have hy := one_sub_positive y y_hermitian y_sq
  have hz := one_sub_positive z z_hermitian z_sq
  fin_cases i
  · change ((1 / 4 : ℝ) • (1 - (1 / 32 : ℝ) • (x + y + z))).PosDef
    have hI : ((29 / 32 : ℝ) • (1 : Local)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    have h := (hI.add_posSemidef
      (((hx.add hy).add hz).smul (show (0 : ℝ) ≤ 1 / 32 by norm_num))).smul
      (show (0 : ℝ) < 1 / 4 by norm_num)
    convert h using 1
    module
  · exact perturbed_one_positive x (one_add_positive x x_hermitian x_sq)
  · exact perturbed_one_positive y (one_add_positive y y_hermitian y_sq)
  · exact perturbed_one_positive z (one_add_positive z z_hermitian z_sq)

theorem effect_sum : ∑ i : Fin 4, effect i = 1 := by
  rw [Fin.sum_univ_four]
  change (1 / 4 : ℝ) • (1 - (1 / 32 : ℝ) • (x + y + z)) +
    (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • x) + (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • y) +
    (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • z) = 1
  module

private def coefficient (a b : Bit) (i : Fin 4) : ℂ :=
  if a = b then
    if a = 0 then -31 / 2 + (if i = 3 then 64 else 0)
    else 33 / 2 - (if i = 3 then 64 else 0)
  else
    let phase := if a = 0 then Complex.I else -Complex.I
    (-16 : ℂ) * (1 + phase) + (if i = 1 then 64 else 0) + (if i = 2 then 64 * phase else 0)

private theorem effect_single (a b : Bit) :
    ∑ i : Fin 4, coefficient a b i • effect i = Matrix.single a b 1 := by
  have h0 : effect 0 = (1 / 4 : ℝ) • (1 - (1 / 32 : ℝ) • (x + y + z)) := rfl
  have h1 : effect 1 = (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • x) := rfl
  have h2 : effect 2 = (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • y) := rfl
  have h3 : effect 3 = (1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • z) := rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3]
  ext r s
  fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;>
    norm_num [Fin.ext_iff, coefficient, x, y, z, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Complex.real_smul,
      smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

def jointEffect (j : Label) : CMatrix Matter Matter := effect j.1 ⊗ₖ effect j.2

theorem jointEffect_sum : ∑ j : Label, jointEffect j = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, jointEffect, Matrix.kronecker_apply]
  rw [← Finset.sum_mul_sum]
  have hh (u v : Bit) : ∑ i : Fin 4, effect i u v = (1 : Local) u v := by
    simpa only [Matrix.sum_apply] using congrArg (fun E : Local => E u v) effect_sum
  rw [hh, hh]
  by_cases h : a = c <;> by_cases k : b = d <;> simp [Matrix.one_apply, h, k]

private theorem tensor_single (a b : Matter) :
    Matrix.single a b (1 : ℂ) =
      ∑ j : Label, (coefficient a.1 b.1 j.1 * coefficient a.2 b.2 j.2) • jointEffect j := by
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  ext ⟨r,t⟩ ⟨s,u⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, jointEffect,
    Matrix.kronecker_apply]
  have hh (a b r s : Bit) :
      ∑ i : Fin 4, coefficient a b i * effect i r s = (Matrix.single a b (1 : ℂ)) r s := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun E : Local => E r s) (effect_single a b)
  have he : (∑ i : Fin 4, ∑ j : Fin 4,
      (coefficient a b i * coefficient c d j) * (effect i r s * effect j t u)) =
      (∑ i : Fin 4, coefficient a b i * effect i r s) *
        (∑ j : Fin 4, coefficient c d j * effect j t u) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, hh, hh]
  simpa using congrArg (fun E : CMatrix Matter Matter => E (r,t) (s,u))
    (Matrix.single_kronecker_single a b c d (1 : ℂ) 1).symm

def probabilities (R : CMatrix Matter Matter) (j : Label) : ℝ :=
  (Matrix.trace (jointEffect j * R)).re

private theorem trace_real (A B : CMatrix Matter Matter) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have h : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have hh := congrArg Complex.im h
  simp at hh
  linarith

theorem actual_probabilities_injective (R S : CMatrix Matter Matter)
    (hR : R.IsHermitian) (hS : S.IsHermitian) (h : probabilities R = probabilities S) : R = S := by
  have htrace (j : Label) : (jointEffect j * R).trace = (jointEffect j * S).trace := by
    have he : (jointEffect j).IsHermitian := by
      unfold jointEffect
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (effect_posDef j.1).isHermitian.eq, (effect_posDef j.2).isHermitian.eq]
    apply Complex.ext
    · exact congrFun h j
    · rw [trace_real _ _ he hR, trace_real _ _ he hS]
  ext a b
  have transfer (T : CMatrix Matter Matter) :
      (Matrix.single b a 1 * T).trace = ∑ j : Label,
        (coefficient b.1 a.1 j.1 * coefficient b.2 a.2 j.2) • (jointEffect j * T).trace := by
    rw [tensor_single]
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul]
  have ht : (Matrix.single b a 1 * R).trace = (Matrix.single b a 1 * S).trace := by
    rw [transfer, transfer]
    simp only [htrace]
  simpa [Matrix.trace_single_mul] using ht

def localRoot (i : Fin 4) : Local := CFC.sqrt (effect i)

private theorem localRoot_gram (i : Fin 4) : (localRoot i)ᴴ * localRoot i = effect i :=
  InstrumentEnvironment.root_gram _ (effect_posDef i).posSemidef

def branch (j : Label) : CMatrix Matter Matter := localRoot j.1 ⊗ₖ localRoot j.2

theorem branch_gram (j : Label) : (branch j)ᴴ * branch j = jointEffect j := by
  unfold branch jointEffect
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, localRoot_gram, localRoot_gram]

/-- The coherent journal in the original matter-first tensor layout. -/
def encoding : CMatrix (Matter × Label) Matter := fun p a => branch p.2 p.1 a

theorem encoding_gram : encodingᴴ * encoding = 1 := by
  calc
    encodingᴴ * encoding = ∑ j : Label, (branch j)ᴴ * branch j := by
      ext a b
      simp only [encoding, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = ∑ j : Label, jointEffect j := Finset.sum_congr rfl (fun j _ => branch_gram j)
    _ = 1 := jointEffect_sum

def journalOutput (R : CMatrix Matter Matter) : CMatrix (Matter × Label) (Matter × Label) :=
  encoding * R * encodingᴴ

theorem output_trace (R : CMatrix Matter Matter) : (journalOutput R).trace = R.trace := by
  unfold journalOutput
  rw [Matrix.trace_mul_cycle, encoding_gram, Matrix.one_mul]

def journalDensity (R : Density Matter) : Density (Matter × Label) where
  matrix := journalOutput R.matrix
  positive := R.positive.mul_mul_conjTranspose_same _
  trace_one := (output_trace R.matrix).trans R.trace_one

def population (X : CMatrix (Matter × Label) (Matter × Label)) (j : Label) : ℝ :=
  (∑ a : Matter, X (a,j) (a,j)).re

theorem native_block (R : CMatrix Matter Matter) (j k : Label) :
    (journalOutput R).submatrix (fun a => (a,j)) (fun a => (a,k)) = branch j * R * (branch k)ᴴ := by
  ext a b
  rfl

theorem native_population_return (R : CMatrix Matter Matter) :
    population (journalOutput R) = probabilities R := by
  funext j
  have h : (∑ a : Matter, journalOutput R (a,j) (a,j)) = (branch j * R * (branch j)ᴴ).trace := by
    rw [← native_block R j j]
    rfl
  unfold population probabilities
  rw [h, Matrix.trace_mul_cycle, branch_gram]

theorem reached_inputs_of_equal_populations (R S : Density Matter)
    (h : population (journalDensity R).matrix = population (journalDensity S).matrix) : R = S := by
  change population (journalOutput R.matrix) = population (journalOutput S.matrix) at h
  rw [native_population_return, native_population_return] at h
  have hm := actual_probabilities_injective R.matrix S.matrix R.positive.isHermitian S.positive.isHermitian h
  cases R
  cases S
  cases hm
  rfl

open ConcreteSemantics

def relabel (m : Model) (e : Fin m.core.mediatorSize ≃ Label)
    (X : CMatrix (Matter × Label) (Matter × Label)) :
    CMatrix (Matter × Fin m.core.mediatorSize) (Matter × Fin m.core.mediatorSize) :=
  X.submatrix (fun p => (p.1,e p.2)) (fun p => (p.1,e p.2))

/-- The literal geometry parent is injective once the native word has the
constructed journal output and the order process is fixed. This consumes
the actual cut equations and gives the whole reached state. -/
theorem represented_geometry_injective (m : Model) (e : Fin m.core.mediatorSize ≃ Label)
    (hbg : m.core.background = .quantum) (W : CMatrix Wire Wire)
    (hcut : ∀ j : State m, ∃ R : Density Matter,
      j.val.1 = relabel m e (journalDensity R).matrix ∧ j.val.2 = W) :
    Function.Injective (geometry m) := by
  intro j k h
  obtain ⟨R,hRj,hWj⟩ := hcut j
  obtain ⟨S,hSk,hWk⟩ := hcut k
  have hp (g : Fin m.core.mediatorSize) :
      population (journalDensity R).matrix (e g) = population (journalDensity S).matrix (e g) := by
    have h' := congrArg Prod.fst h
    simp only [geometry, geometryObject, hbg] at h'
    have he := congrFun (Sum.inl.inj h') g
    rw [hRj,hSk] at he
    exact he
  have hm : population (journalDensity R).matrix = population (journalDensity S).matrix := by
    funext g
    simpa only [e.apply_symm_apply] using hp (e.symm g)
  have he := reached_inputs_of_equal_populations R S hm
  apply Subtype.ext
  apply Prod.ext
  · rw [hRj,hSk,he]
  · exact hWj.trans hWk.symm

theorem original_dynamics_through_journal_geometry (m : Model) (e : Fin m.core.mediatorSize ≃ Label)
    (hbg : m.core.background = .quantum) (W : CMatrix Wire Wire)
    (hcut : ∀ j : State m, ∃ R : Density Matter,
      j.val.1 = relabel m e (journalDensity R).matrix ∧ j.val.2 = W) : DynamicsThroughG m := by
  intro u v
  have hinj := represented_geometry_injective m e hbg W hcut
  refine ⟨fun g => let j := Classical.choose g.property
      (futureQuantum m u v j, futureGeometry m u v j), ?_⟩
  intro j
  let g : Set.range (geometry m) := ⟨geometry m j,j,rfl⟩
  have he : Classical.choose g.property = j := hinj (Classical.choose_spec g.property)
  change (futureQuantum m u v (Classical.choose g.property),
    futureGeometry m u v (Classical.choose g.property)) = _
  rw [he]

#print axioms effect_posDef
#print axioms effect_sum
#print axioms jointEffect_sum
#print axioms actual_probabilities_injective
#print axioms encoding_gram
#print axioms native_population_return
#print axioms reached_inputs_of_equal_populations
#print axioms represented_geometry_injective
#print axioms original_dynamics_through_journal_geometry

end SixBirdsQGGR.Verdict.CoherentJournal
