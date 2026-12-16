import SixBirdsQGGR.Mediation.Tier3AdmissionAdapter
import SixBirdsQGGR.Mediation.NativeClassicalWire
import SixBirdsQGGR.Mediation.FiniteGPTMediation

/-! P4648 SOURCE ONLY: fixed-background Newtonian-chart finite-path branch.
The independent model law is the real time integral of the SUM of two
test-particle Lagrangians in one static external potential Phi_m. Its
eikonal phase-quantization rule is a model choice, not a theorem about exact
wavepacket dynamics, arbitrary curved NC spacetime, or scalar QFT.
arXiv:2511.19242v3 Eq.(1) and fn.3 only give zero connection-mismatch work;
they do NOT prove the total-action factorization proved below.
No extra information-carrying quantum field, AB interaction, backreaction,
branch-dependent potential, or coherent classical-background preparation is
included. M is a finite set of externally selected backgrounds, not spacetime.
Nothing identifies this named branch with undefined proposal kappa_NC. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Mediation.FixedBackgroundNewtonCartan
open FixedMediatorWords ProcessEmbedding Tier3AdmissionAdapter
open FullTier3RecordTransport NativeClassicalWire FiniteGPTMediation

abbrev Space := Fin 3 → ℝ
variable {M : Type} [Fintype M] [DecidableEq M]

/-- Independent chart/path data. The same Phi_m is used for all four arms.
No phase factorization, circuit return or entanglement law is a field. -/
structure Data (M : Type) where
  duration : ℝ
  duration_positive : 0 < duration
  massA : ℝ
  massB : ℝ
  hbar : ℝ
  massA_positive : 0 < massA
  massB_positive : 0 < massB
  hbar_positive : 0 < hbar
  potential : M → Space → ℝ
  positionA : Qubit → ℝ → Space
  positionB : Qubit → ℝ → Space
  velocityA : Qubit → ℝ → Space
  velocityB : Qubit → ℝ → Space
  velocityA_derivative : ∀ a t, t ∈ Set.Icc 0 duration →
    HasDerivAt (positionA a) (velocityA a t) t
  velocityB_derivative : ∀ b t, t ∈ Set.Icc 0 duration →
    HasDerivAt (positionB b) (velocityB b t) t

def lagrangianA (D : Data M) (a : Qubit) (m : M) (t : ℝ) : ℝ :=
  (D.massA / 2) * (∑ j, D.velocityA a t j ^ 2) -
    D.massA * D.potential m (D.positionA a t)

def lagrangianB (D : Data M) (b : Qubit) (m : M) (t : ℝ) : ℝ :=
  (D.massB / 2) * (∑ j, D.velocityB b t j ^ 2) -
    D.massB * D.potential m (D.positionB b t)

/-- Ordinary analytic integrability, separately for each local arm/background.
These are physical regularity hypotheses, not an action-additivity premise. -/
structure Regular (D : Data M) : Prop where
  integrableA : ∀ a m, IntegrableOn (lagrangianA D a m) (Set.Icc 0 D.duration)
  integrableB : ∀ b m, IntegrableOn (lagrangianB D b m) (Set.Icc 0 D.duration)

def actionA (D : Data M) (a : Qubit) (m : M) : ℝ :=
  ∫ t in Set.Icc 0 D.duration, lagrangianA D a m t

def actionB (D : Data M) (b : Qubit) (m : M) : ℝ :=
  ∫ t in Set.Icc 0 D.duration, lagrangianB D b m t

/-- The classical two-test-particle action law, before quantization.
The integral is over real time, not a rational/sample surrogate. -/
def totalAction (D : Data M) (x : Path) (m : M) : ℝ :=
  ∫ t in Set.Icc 0 D.duration,
    lagrangianA D x.1 m t + lagrangianB D x.2 m t

theorem totalAction_eq_add (D : Data M) (hD : Regular D) (x : Path) (m : M) :
    totalAction D x m = actionA D x.1 m + actionB D x.2 m := by
  exact integral_add (hD.integrableA x.1 m) (hD.integrableB x.2 m)

/-- Explicit eikonal/finite-path phase-quantization model rule. -/
def phase (h s : ℝ) : ℂ := Complex.exp (((s / h : ℝ) : ℂ) * Complex.I)

theorem phase_add (h s t : ℝ) : phase h (s + t) = phase h t * phase h s := by
  unfold phase
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [add_div, Complex.ofReal_add]
  ring

theorem phase_star (h s : ℝ) : star (phase h s) = phase h (-s) := by
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  apply congrArg Complex.exp
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_div,
    Complex.ofReal_neg]
  ring

theorem phase_unit (h s : ℝ) : star (phase h s) * phase h s = 1 := by
  rw [phase_star, ← phase_add]
  simp [phase]

def diagonalPhase (h : ℝ) (s : M → ℝ) : CMatrix M M :=
  Matrix.diagonal (fun m => phase h (s m))

theorem diagonalPhase_valid (h : ℝ) (s : M → ℝ) :
    IsEncoding (diagonalPhase h s) := by
  change (Matrix.diagonal _)ᴴ * Matrix.diagonal _ = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal (fun m : M => star (phase h (s m)) * phase h (s m)) = 1
  have hp : (fun m : M => star (phase h (s m)) * phase h (s m)) =
      fun _ => (1 : ℂ) := by
    funext m
    exact phase_unit h (s m)
  rw [hp, Matrix.diagonal_one]

def localA (D : Data M) (a : Qubit) : CMatrix M M :=
  diagonalPhase D.hbar (actionA D a)
def localB (D : Data M) (b : Qubit) : CMatrix M M :=
  diagonalPhase D.hbar (actionB D b)
def totalTable (D : Data M) (x : Path) : CMatrix M M :=
  diagonalPhase D.hbar (totalAction D x)

theorem totalTable_valid (D : Data M) (x : Path) : IsEncoding (totalTable D x) :=
  diagonalPhase_valid _ _

/-- The four-branch factorization is derived from the integral law. -/
theorem action_phase_factorization (D : Data M) (hD : Regular D) (a b : Qubit) :
    totalTable D (a,b) = localB D b * localA D a := by
  change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext m
  rw [totalAction_eq_add D hD]
  exact phase_add _ _ _

/-- Exactly two physically declared local controlled-phase opcodes.
Code 0 acts on A/background, code 1 on B/background. -/
def alphabet (D : Data M) : NativeAlphabet Qubit M where
  lab := fun c => if c = 0 then .a else .b
  operation := fun c => if c = 0 then ControlledSchur.controlled (localA D)
    else ControlledSchur.controlled (localB D)
  unitary := by
    intro c
    by_cases hc : c = 0
    · simp only [if_pos hc]
      exact ControlledSchur.controlled_isometry _ (fun _ => diagonalPhase_valid _ _)
    · simp only [if_neg hc]
      exact ControlledSchur.controlled_isometry _ (fun _ => diagonalPhase_valid _ _)

def schedule : List Qubit := [0, 1]

/-- No return-law premise: the native circuit is computed on the same M. -/
theorem circuit_dictionary (D : Data M) (hD : Regular D) :
    circuit (alphabet D) schedule = ControlledSchur.controlled (totalTable D) := by
  have ha : globalOperation (alphabet D) 0 = agGate (localA D) := by
    rfl
  have hb : globalOperation (alphabet D) 1 = bgGate (localB D) := by
    rfl
  change (1 * globalOperation (alphabet D) 1) * globalOperation (alphabet D) 0 = _
  rw [Matrix.one_mul, ha, hb, ag_dictionary, bg_dictionary,
    ControlledSchur.controlled_mul]
  apply congrArg ControlledSchur.controlled
  funext x
  exact (action_phase_factorization D hD x.1 x.2).symm

theorem physical_opcodes_local (D : Data M) (c : Qubit) :
    IsEncoding (globalOperation (alphabet D) c) ∧
    (globalOperation (alphabet D) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (alphabet D).operation c).submatrix agLayout agLayout ∨
     globalOperation (alphabet D) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (alphabet D).operation c).submatrix bgLayout bgLayout) :=
  ⟨globalOperation_valid _ _, globalOperation_local _ _⟩

/-- Exact local-process/Stage0 dictionary for supplied fragment, access,
effect, task, future, domain and time conventions. General Hilbert inputs in
this algebraic identity do not expand the physical NC preparation set below. -/
theorem returns {K : Type} [Fintype K] [DecidableEq K] {F : K → Type}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)] {O : Type} [Fintype O]
    (D : Data M) (hD : Regular D) (C : Convention M F O) :
    Returns (alphabet D) schedule (totalTable D) (totalTable_valid D) C :=
  returns_of_circuit _ _ _ _ C (circuit_dictionary D hD)

/-- Physical background preparations are exactly classical probability
weights embedded diagonally, with no coherent background superpositions. -/
def backgroundDensity (p : ClassicalState M) : Density M where
  matrix := effectMatrix p.weight
  positive := (effectMatrix_positive_iff _).mpr p.nonnegative
  trace_one := by
    change Matrix.trace (Matrix.diagonal (fun m => (p.weight m : ℂ))) = 1
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, p.normalized, Complex.ofReal_one]

theorem physical_effects (q : M → ℝ) :
    (effectMatrix q).PosSemidef ∧ (1 - effectMatrix q).PosSemidef ↔
      ∀ m, 0 ≤ q m ∧ q m ≤ 1 := effectMatrix_hypercube_iff q

theorem background_born (p : ClassicalState M) (e : ClassicalEffect M) :
    Classification.born (backgroundDensity p) (effectMatrix e.value) =
      effectEvaluation e p := by
  unfold Classification.born backgroundDensity effectMatrix effectEvaluation
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem diagonalPhase_preserves_background (h : ℝ) (s : M → ℝ) (p : ClassicalState M) :
    diagonalPhase h s * (backgroundDensity p).matrix * (diagonalPhase h s)ᴴ =
      (backgroundDensity p).matrix := by
  change Matrix.diagonal _ * Matrix.diagonal _ * (Matrix.diagonal _)ᴴ = Matrix.diagonal _
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext m
  change phase h (s m) * (p.weight m : ℂ) * star (phase h (s m)) = (p.weight m : ℂ)
  calc
    _ = (star (phase h (s m)) * phase h (s m)) * (p.weight m : ℂ) := by ring
    _ = _ := by rw [phase_unit, one_mul]

/-- Conditional background is unchanged for every actual classical initial
background. This is a computed property of the action phases, not a field. -/
theorem conditional_background_unchanged (D : Data M) (p : ClassicalState M) (x : Path) :
    (stage0Conditional (totalTable D) (totalTable_valid D) (backgroundDensity p) x).matrix =
      (backgroundDensity p).matrix :=
  diagonalPhase_preserves_background _ _ p

theorem native_background_unchanged (D : Data M) (hD : Regular D)
    (p : ClassicalState M) (x : Path) :
    nativeBlocks (alphabet D) schedule (backgroundDensity p) x = (backgroundDensity p).matrix := by
  change pathBlock (circuit (alphabet D) schedule *
    ((pathDensity x).matrix ⊗ₖ (backgroundDensity p).matrix) *
    (circuit (alphabet D) schedule)ᴴ) x = _
  rw [circuit_dictionary D hD]
  ext m n
  change (ControlledSchur.controlled (totalTable D) *
    ((pathDensity x).matrix ⊗ₖ (backgroundDensity p).matrix) *
    (ControlledSchur.controlled (totalTable D))ᴴ) (x,m) (x,n) = _
  rw [ControlledSchur.controlled_conjugation_entry]
  change ((if x = x then (1 : ℂ) else 0) * star (if x = x then (1 : ℂ) else 0)) *
    (totalTable D x * (backgroundDensity p).matrix * (totalTable D x)ᴴ) m n = _
  simp only [ite_true, star_one, one_mul]
  exact congrFun (congrFun (diagonalPhase_preserves_background D.hbar (totalAction D x) p) m) n

/-- AB separability and G independence belong to the actual initial data;
all subsequent observations retain the supplied Convention through returns. -/
theorem physical_initial_product (alpha beta : Density Qubit) (p : ClassicalState M) :
    Classification.SeparableMatrix (alpha.tensor beta).matrix ∧
      ((alpha.tensor beta).tensor (backgroundDensity p)).matrix =
        (alpha.tensor beta).matrix ⊗ₖ (backgroundDensity p).matrix :=
  initial_product alpha beta (backgroundDensity p)

/-- An actual inhabited analytic family: two backgrounds with nonconstant
quadratic potentials, static distinct arms at x_0=1,2 for A and 3,4 for B.
Duration, both masses and hbar are 1; all transverse coordinates vanish. -/
def quadraticExample : Data Qubit where
  duration := 1
  duration_positive := by norm_num
  massA := 1
  massB := 1
  hbar := 1
  massA_positive := by norm_num
  massB_positive := by norm_num
  hbar_positive := by norm_num
  potential := fun m x => (if m = 0 then 1 else 2) * x 0 ^ 2
  positionA := fun a _ j => if j = 0 then (if a = 0 then 1 else 2) else 0
  positionB := fun b _ j => if j = 0 then (if b = 0 then 3 else 4) else 0
  velocityA := fun _ _ => 0
  velocityB := fun _ _ => 0
  velocityA_derivative := by
    intro a t _
    exact hasDerivAt_const t _
  velocityB_derivative := by
    intro b t _
    exact hasDerivAt_const t _

theorem quadraticExample_regular : Regular quadraticExample where
  integrableA := by
    intro a m
    have he : lagrangianA quadraticExample a m =
        fun _ => lagrangianA quadraticExample a m 0 := rfl
    rw [he]
    exact integrableOn_const measure_Icc_lt_top.ne
  integrableB := by
    intro b m
    have he : lagrangianB quadraticExample b m =
        fun _ => lagrangianB quadraticExample b m 0 := rfl
    rw [he]
    exact integrableOn_const measure_Icc_lt_top.ne

theorem quadraticExample_nonconstant :
    ∃ x y, quadraticExample.potential 0 x ≠ quadraticExample.potential 0 y := by
  refine ⟨0, (fun j => if j = 0 then 1 else 0), ?_⟩
  norm_num [quadraticExample]

theorem quadraticExample_distinct_arms :
    quadraticExample.positionA 0 0 ≠ quadraticExample.positionA 1 0 ∧
    quadraticExample.positionB 0 0 ≠ quadraticExample.positionB 1 0 := by
  constructor <;> intro he
  · have h := congrFun he 0
    norm_num [quadraticExample] at h
  · have h := congrFun he 0
    norm_num [quadraticExample] at h

end SixBirdsQGGR.Mediation.FixedBackgroundNewtonCartan
end
