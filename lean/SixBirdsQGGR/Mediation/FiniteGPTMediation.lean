import Mathlib

/-! P2874 UNEXECUTED SOURCE. Finite classical-mediator exclusion for
arbitrary real pointed state cones A/B and the algebraic standard tensor
composite. Actual primitive maps act on the classical tagged direct sums;
only positivity and discard preservation are primitive fields. Positive
atomic branch maps and product-cone preservation are derived. No Hilbert,
SEP-preservation field, direct AB opcode, infinite-word or full-D2 claim.
The arbitrary nonlocally-tomographic composite return is recorded separately.
-/
noncomputable section
open scoped BigOperators TensorProduct

namespace SixBirdsQGGR.Mediation.FiniteGPTMediation

universe u v w t
variable {A : Type u} {B : Type v} {M : Type w}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [Fintype M] [DecidableEq M]

/-- Exactly the finite simplex, including all probability distributions. -/
structure ClassicalState (M : Type w) [Fintype M] where
  weight : M → ℝ
  nonnegative : ∀ m, 0 ≤ weight m
  normalized : ∑ m, weight m = 1

/-- Exactly the full finite hypercube of classical effects. -/
structure ClassicalEffect (M : Type w) where
  value : M → ℝ
  bounds : ∀ m, 0 ≤ value m ∧ value m ≤ 1

def atomState (i : M) : ClassicalState M where
  weight := Pi.single i 1
  nonnegative := by intro j; by_cases h : j=i <;> simp [Pi.single_apply, h, eq_comm]
  normalized := by simp [Pi.single_apply]

def atomEffect (i : M) : ClassicalEffect M where
  value := fun j => if j=i then 1 else 0
  bounds := by intro j; split_ifs <;> norm_num

def effectEvaluation (e : ClassicalEffect M) (p : ClassicalState M) : ℝ :=
  ∑ m, e.value m*p.weight m

theorem atom_effect_reads (i : M) (p : ClassicalState M) :
    effectEvaluation (atomEffect i) p = p.weight i := by
  simp [effectEvaluation, atomEffect]

theorem atoms_distinguished (i j : M) :
    effectEvaluation (atomEffect j) (atomState i) = if i=j then 1 else 0 := by
  rw [atom_effect_reads]
  simp [atomState, Pi.single_apply, eq_comm]

/-- Vector-valued resolution of the classical identity, not an input field. -/
theorem atomic_identity {E : Type*} [AddCommMonoid E] (f : M → E) :
    (∑ i, Pi.single i (f i)) = f := by
  ext j
  simp [Pi.single_apply]

def SeparableCone (CA : PointedCone ℝ A) (CB : PointedCone ℝ B) :
    PointedCone ℝ (A ⊗[ℝ] B) := PointedCone.minTensorProduct CA CB

def Entangled (CA : PointedCone ℝ A) (CB : PointedCone ℝ B) (z : A ⊗[ℝ] B) : Prop :=
  z ∉ SeparableCone CA CB

theorem product_separable (CA : PointedCone ℝ A) (CB : PointedCone ℝ B)
    {a : A} {b : B} (ha : a ∈ CA) (hb : b ∈ CB) : a ⊗ₜ[ℝ] b ∈ SeparableCone CA CB :=
  PointedCone.tmul_mem_minTensorProduct ha hb

/-- Derived preservation for a product of positive local maps. The only
inputs about f,g are their independent one-system positivity rules. -/
theorem positive_product_map (CA : PointedCone ℝ A) (CB : PointedCone ℝ B)
    (f : A →ₗ[ℝ] A) (g : B →ₗ[ℝ] B)
    (hf : ∀ a ∈ CA, f a ∈ CA) (hg : ∀ b ∈ CB, g b ∈ CB)
    {z : A ⊗[ℝ] B} (hz : z ∈ SeparableCone CA CB) :
    TensorProduct.map f g z ∈ SeparableCone CA CB := by
  have hh : SeparableCone CA CB ≤
      PointedCone.comap (TensorProduct.map f g) (SeparableCone CA CB) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change TensorProduct.map f g (a ⊗ₜ[ℝ] b) ∈ SeparableCone CA CB
    rw [TensorProduct.map_tmul]
    exact product_separable CA CB (hf a ha) (hg b hb)
  exact hh hz

/-- Lawful deterministic local interaction on A×classical M. There is no
field concerning the joint AB cone or entanglement preservation. -/
structure Interaction (C : PointedCone ℝ A) (discard : A →ₗ[ℝ] ℝ)
    (M : Type w) [Fintype M] where
  operation : (M → A) →ₗ[ℝ] (M → A)
  positive : ∀ f, (∀ i, f i ∈ C) → ∀ o, operation f o ∈ C
  discard_preserving : ∀ f, (∑ o, discard (operation f o)) = ∑ i, discard (f i)

namespace Interaction
variable {C : PointedCone ℝ A} {uA : A →ₗ[ℝ] ℝ}

def branch (L : Interaction C uA M) (o i : M) : A →ₗ[ℝ] A :=
  (LinearMap.proj o).comp (L.operation.comp (LinearMap.single ℝ (fun _ : M => A) i))

theorem branch_apply (L : Interaction C uA M) (o i : M) (a : A) :
    L.branch o i a = L.operation (Pi.single i a) o := rfl

theorem single_positive (i : M) (a : A) (ha : a ∈ C) :
    ∀ j, (Pi.single i a : M → A) j ∈ C := by
  intro j
  by_cases h : j=i
  · subst j
    simpa only [Pi.single_eq_same] using ha
  · simpa [Pi.single_apply, h, eq_comm] using C.zero_mem

theorem branch_positive (L : Interaction C uA M) (o i : M) (a : A) (ha : a ∈ C) :
    L.branch o i a ∈ C :=
  L.positive (Pi.single i a) (single_positive i a ha) o

theorem atomic_expansion (L : Interaction C uA M) (f : M → A) (o : M) :
    L.operation f o = ∑ i, L.branch o i (f i) := by
  calc
    _ = L.operation (∑ i, Pi.single i (f i)) o := by rw [atomic_identity]
    _ = _ := by simp only [map_sum, Finset.sum_apply, branch_apply]

theorem branch_discard_sum (L : Interaction C uA M) (i : M) (a : A) :
    (∑ o, uA (L.branch o i a)) = uA a := by
  change (∑ o, uA (L.operation (Pi.single i a) o)) = uA a
  rw [L.discard_preserving, ← map_sum, Fintype.sum_pi_single']

/-- Each derived atomic branch is discard-nonincreasing on positive
states, paid by primitive positivity and total discard preservation. -/
theorem branch_discard_le (L : Interaction C uA M)
    (hu : ∀ a ∈ C, 0 ≤ uA a) (o i : M) (a : A) (ha : a ∈ C) :
    uA (L.branch o i a) ≤ uA a := by
  have hh : uA (L.branch o i a) ≤ ∑ j, uA (L.branch j i a) :=
    Finset.single_le_sum (fun j _ => hu _ (L.branch_positive j i a ha)) (Finset.mem_univ o)
  rw [L.branch_discard_sum] at hh
  exact hh
end Interaction

variable (CA : PointedCone ℝ A) (CB : PointedCone ℝ B)
variable (uA : A →ₗ[ℝ] ℝ) (uB : B →ₗ[ℝ] ℝ)

def leftLift (L : Interaction CA uA M) : (M → A ⊗[ℝ] B) →ₗ[ℝ] (M → A ⊗[ℝ] B) where
  toFun z o := ∑ i, TensorProduct.map (L.branch o i) (LinearMap.id : B →ₗ[ℝ] B) (z i)
  map_add' z t := by
    funext o
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r z := by
    funext o
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

def rightLift (L : Interaction CB uB M) : (M → A ⊗[ℝ] B) →ₗ[ℝ] (M → A ⊗[ℝ] B) where
  toFun z o := ∑ i, TensorProduct.map (LinearMap.id : A →ₗ[ℝ] A) (L.branch o i) (z i)
  map_add' z t := by
    funext o
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r z := by
    funext o
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Tensor composition with the spectator, derived from the atomic identity. -/
theorem left_composition (L : Interaction CA uA M) (f : M → A) (b : B) (o : M) :
    leftLift CA uA L (fun i => f i ⊗ₜ[ℝ] b) o = L.operation f o ⊗ₜ[ℝ] b := by
  change (∑ i, TensorProduct.map (L.branch o i) (LinearMap.id : B →ₗ[ℝ] B)
    (f i ⊗ₜ[ℝ] b)) = _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [← TensorProduct.sum_tmul, ← L.atomic_expansion]

theorem right_composition (L : Interaction CB uB M) (a : A) (f : M → B) (o : M) :
    rightLift CB uB L (fun i => a ⊗ₜ[ℝ] f i) o = a ⊗ₜ[ℝ] L.operation f o := by
  change (∑ i, TensorProduct.map (LinearMap.id : A →ₗ[ℝ] A) (L.branch o i)
    (a ⊗ₜ[ℝ] f i)) = _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [← TensorProduct.tmul_sum, ← L.atomic_expansion]

theorem left_atomic_product (L : Interaction CA uA M) (i o : M) (a : A) (b : B) :
    leftLift CA uA L (Pi.single i (a ⊗ₜ[ℝ] b)) o = L.branch o i a ⊗ₜ[ℝ] b := by
  change (∑ j, TensorProduct.map (L.branch o j) (LinearMap.id : B →ₗ[ℝ] B)
    ((Pi.single i (a ⊗ₜ[ℝ] b) : M → A ⊗[ℝ] B) j)) = _
  simp [Pi.single_apply, apply_ite, TensorProduct.map_tmul]

theorem right_atomic_product (L : Interaction CB uB M) (i o : M) (a : A) (b : B) :
    rightLift CB uB L (Pi.single i (a ⊗ₜ[ℝ] b)) o = a ⊗ₜ[ℝ] L.branch o i b := by
  change (∑ j, TensorProduct.map (LinearMap.id : A →ₗ[ℝ] A) (L.branch o j)
    ((Pi.single i (a ⊗ₜ[ℝ] b) : M → A ⊗[ℝ] B) j)) = _
  simp [Pi.single_apply, apply_ite, TensorProduct.map_tmul]

theorem left_separable (L : Interaction CA uA M) (z : M → A ⊗[ℝ] B)
    (hz : ∀ i, z i ∈ SeparableCone CA CB) :
    ∀ o, leftLift CA uA L z o ∈ SeparableCone CA CB := by
  intro o
  apply (SeparableCone CA CB).sum_mem
  intro i _hi
  exact positive_product_map CA CB _ _ (fun a ha => L.branch_positive o i a ha)
    (fun b hb => hb) (hz i)

theorem right_separable (L : Interaction CB uB M) (z : M → A ⊗[ℝ] B)
    (hz : ∀ i, z i ∈ SeparableCone CA CB) :
    ∀ o, rightLift CB uB L z o ∈ SeparableCone CA CB := by
  intro o
  apply (SeparableCone CA CB).sum_mem
  intro i _hi
  exact positive_product_map CA CB _ _ (fun a ha => ha)
    (fun b hb => L.branch_positive o i b hb) (hz i)

/-- Only primitive AG or BG interactions; no direct AB instruction. -/
inductive Letter (CA : PointedCone ℝ A) (CB : PointedCone ℝ B)
    (uA : A →ₗ[ℝ] ℝ) (uB : B →ₗ[ℝ] ℝ) (M : Type w) [Fintype M] where
  | ag : Interaction CA uA M → Letter CA CB uA uB M
  | bg : Interaction CB uB M → Letter CA CB uA uB M

def step : Letter CA CB uA uB M → (M → A ⊗[ℝ] B) →ₗ[ℝ] (M → A ⊗[ℝ] B)
  | .ag L => leftLift CA uA L
  | .bg L => rightLift CB uB L

/-- Chronological fold, using library recursion rather than a custom worker. -/
def run (word : List (Letter CA CB uA uB M)) (z : M → A ⊗[ℝ] B) : M → A ⊗[ℝ] B :=
  word.foldl (fun state letter => step CA CB uA uB letter state) z

theorem step_separable (letter : Letter CA CB uA uB M) (z : M → A ⊗[ℝ] B)
    (hz : ∀ i, z i ∈ SeparableCone CA CB) :
    ∀ i, step CA CB uA uB letter z i ∈ SeparableCone CA CB := by
  cases letter with
  | ag L => exact left_separable CA CB uA L z hz
  | bg L => exact right_separable CA CB uB L z hz

theorem run_separable (word : List (Letter CA CB uA uB M)) :
    ∀ z : M → A ⊗[ℝ] B, (∀ i, z i ∈ SeparableCone CA CB) →
      ∀ i, run CA CB uA uB word z i ∈ SeparableCone CA CB := by
  induction word with
  | nil => intro z hz; exact hz
  | cons letter word ih =>
    intro z hz
    exact ih (step CA CB uA uB letter z) (step_separable CA CB uA uB letter z hz)

def independentInput (rho : A ⊗[ℝ] B) (p : ClassicalState M) : M → A ⊗[ℝ] B :=
  fun i => p.weight i • rho

theorem independent_input_separable (rho : A ⊗[ℝ] B) (hr : rho ∈ SeparableCone CA CB)
    (p : ClassicalState M) : ∀ i, independentInput rho p i ∈ SeparableCone CA CB :=
  fun i => PointedCone.smul_mem _ (p.nonnegative i) hr

def applyEffect (e : M → ℝ) (z : M → A ⊗[ℝ] B) : A ⊗[ℝ] B := ∑ i, e i • z i
def discardMediator (z : M → A ⊗[ℝ] B) : A ⊗[ℝ] B := ∑ i, z i

theorem effect_separable (e : M → ℝ) (he : ∀ i, 0 ≤ e i) (z : M → A ⊗[ℝ] B)
    (hz : ∀ i, z i ∈ SeparableCone CA CB) : applyEffect e z ∈ SeparableCone CA CB :=
  (SeparableCone CA CB).sum_mem (fun i _ => PointedCone.smul_mem _ (he i) (hz i))

theorem finite_word_final_effect (word : List (Letter CA CB uA uB M))
    (rho : A ⊗[ℝ] B) (hr : rho ∈ SeparableCone CA CB) (p : ClassicalState M)
    (e : ClassicalEffect M) :
    applyEffect e.value (run CA CB uA uB word (independentInput rho p)) ∈ SeparableCone CA CB :=
  effect_separable CA CB e.value (fun i => (e.bounds i).1) _
    (run_separable CA CB uA uB word _ (independent_input_separable CA CB rho hr p))

theorem finite_word_discard (word : List (Letter CA CB uA uB M))
    (rho : A ⊗[ℝ] B) (hr : rho ∈ SeparableCone CA CB) (p : ClassicalState M) :
    discardMediator (run CA CB uA uB word (independentInput rho p)) ∈ SeparableCone CA CB :=
  (SeparableCone CA CB).sum_mem (fun i _ =>
    run_separable CA CB uA uB word _ (independent_input_separable CA CB rho hr p) i)

theorem finite_classical_exclusion [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (word : List (Letter CA CB uA uB M)) (rho : A ⊗[ℝ] B)
    (hr : rho ∈ SeparableCone CA CB) (p : ClassicalState M) :
    ¬ Entangled CA CB (discardMediator (run CA CB uA uB word (independentInput rho p))) := by
  intro hent
  exact hent (finite_word_discard CA CB uA uB word rho hr p)

/-- The mass functional is a declared physical discard, not a desired
return or entanglement conclusion. Normalize only at strictly positive mass. -/
theorem normalize_selected (mass : (A ⊗[ℝ] B) →ₗ[ℝ] ℝ) (z : A ⊗[ℝ] B)
    (hz : z ∈ SeparableCone CA CB) (hm : 0 < mass z) :
    (mass z)⁻¹ • z ∈ SeparableCone CA CB ∧ mass ((mass z)⁻¹ • z) = 1 := by
  refine ⟨PointedCone.smul_mem _ (inv_nonneg.mpr hm.le) hz,?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']

theorem postselection_safe (word : List (Letter CA CB uA uB M))
    (rho : A ⊗[ℝ] B) (hr : rho ∈ SeparableCone CA CB) (p : ClassicalState M)
    (e : ClassicalEffect M) (mass : (A ⊗[ℝ] B) →ₗ[ℝ] ℝ) :
    let selected := applyEffect e.value (run CA CB uA uB word (independentInput rho p))
    selected ∈ SeparableCone CA CB ∧
      (0 < mass selected → (mass selected)⁻¹ • selected ∈ SeparableCone CA CB ∧
        mass ((mass selected)⁻¹ • selected) = 1) := by
  dsimp only
  have hs := finite_word_final_effect CA CB uA uB word rho hr p e
  exact ⟨hs,fun hm => normalize_selected CA CB mass _ hs hm⟩

/-- A concrete finite convex input is admitted by the actual product cone. -/
theorem convex_product_input {I : Type*} [Fintype I]
    (weight : I → ℝ) (hw : ∀ i, 0 ≤ weight i) (a : I → A) (b : I → B)
    (ha : ∀ i, a i ∈ CA) (hb : ∀ i, b i ∈ CB) :
    (∑ i, weight i • (a i ⊗ₜ[ℝ] b i)) ∈ SeparableCone CA CB :=
  (SeparableCone CA CB).sum_mem (fun i _ =>
    PointedCone.smul_mem _ (hw i) (product_separable CA CB (ha i) (hb i)))

/-- Return of the derived product-cone state through ANY bilinear physical
product. Matching a separate nonlocally-tomographic process is not assumed. -/
theorem bilinear_product_return {V : Type t} [AddCommGroup V] [Module ℝ V]
    (product : A →ₗ[ℝ] B →ₗ[ℝ] V) {z : A ⊗[ℝ] B} (hz : z ∈ SeparableCone CA CB) :
    TensorProduct.lift product z ∈ PointedCone.span ℝ (Set.image2 (fun a b => product a b) CA CB) := by
  let target : PointedCone ℝ V := PointedCone.span ℝ (Set.image2 (fun a b => product a b) CA CB)
  have hh : SeparableCone CA CB ≤ PointedCone.comap (TensorProduct.lift product) target := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change product a b ∈ target
    exact PointedCone.subset_span ⟨a,ha,b,hb,rfl⟩
  exact hh hz

theorem finite_word_bilinear_return {V : Type t} [AddCommGroup V] [Module ℝ V]
    (product : A →ₗ[ℝ] B →ₗ[ℝ] V) (word : List (Letter CA CB uA uB M))
    (rho : A ⊗[ℝ] B) (hr : rho ∈ SeparableCone CA CB) (p : ClassicalState M)
    (e : ClassicalEffect M) :
    TensorProduct.lift product (applyEffect e.value (run CA CB uA uB word (independentInput rho p))) ∈
      PointedCone.span ℝ (Set.image2 (fun a b => product a b) CA CB) :=
  bilinear_product_return CA CB product (finite_word_final_effect CA CB uA uB word rho hr p e)

/-! General GPT composite: extra ambient directions are unrestricted.
The primitive spectator rules below are the independent bilinear composition
axiom on product inputs, not a SEP-preservation or desired process return. -/
section GeneralComposite
variable {V : Type t} [AddCommGroup V] [Module ℝ V]

def CompositeSeparableCone (product : A →ₗ[ℝ] B →ₗ[ℝ] V) : PointedCone ℝ V :=
  PointedCone.span ℝ (Set.image2 (fun a b => product a b) CA CB)

structure GPTInteractionA (CA : PointedCone ℝ A) (uA : A →ₗ[ℝ] ℝ)
    (product : A →ₗ[ℝ] B →ₗ[ℝ] V) (M : Type w) [Fintype M] where
  primitive : Interaction CA uA M
  jointOperation : (M → V) →ₗ[ℝ] (M → V)
  spectator_rule : ∀ (f : M → A) (b : B) (o : M),
    jointOperation (fun i => product (f i) b) o = product (primitive.operation f o) b

structure GPTInteractionB (CB : PointedCone ℝ B) (uB : B →ₗ[ℝ] ℝ)
    (product : A →ₗ[ℝ] B →ₗ[ℝ] V) (M : Type w) [Fintype M] where
  primitive : Interaction CB uB M
  jointOperation : (M → V) →ₗ[ℝ] (M → V)
  spectator_rule : ∀ (a : A) (f : M → B) (o : M),
    jointOperation (fun i => product a (f i)) o = product a (primitive.operation f o)

def standardInteractionA (L : Interaction CA uA M) :
    GPTInteractionA CA uA (TensorProduct.mk ℝ A B) M :=
  ⟨L,leftLift CA uA L,left_composition CA uA L⟩

def standardInteractionB (L : Interaction CB uB M) :
    GPTInteractionB CB uB (TensorProduct.mk ℝ A B) M :=
  ⟨L,rightLift CB uB L,right_composition CB uB L⟩

variable (product : A →ₗ[ℝ] B →ₗ[ℝ] V)

theorem product_single_left (i : M) (a : A) (b : B) :
    (Pi.single i (product a b) : M → V) =
      fun j => product ((Pi.single i a : M → A) j) b := by
  funext j
  by_cases h : j=i <;> simp [Pi.single_apply, h, eq_comm]

theorem product_single_right (i : M) (a : A) (b : B) :
    (Pi.single i (product a b) : M → V) =
      fun j => product a ((Pi.single i b : M → B) j) := by
  funext j
  by_cases h : j=i <;> simp [Pi.single_apply, h, eq_comm]

/-- Actual product-branch identities derived from primitive composition. -/
theorem actual_left_atomic (L : GPTInteractionA CA uA product M) (i o : M) (a : A) (b : B) :
    L.jointOperation (Pi.single i (product a b)) o = product (L.primitive.branch o i a) b := by
  rw [product_single_left product]
  exact L.spectator_rule _ b o

theorem actual_right_atomic (L : GPTInteractionB CB uB product M) (i o : M) (a : A) (b : B) :
    L.jointOperation (Pi.single i (product a b)) o = product a (L.primitive.branch o i b) := by
  rw [product_single_right product]
  exact L.spectator_rule a _ o

theorem actual_left_tag_separable (L : GPTInteractionA CA uA product M) (i o : M)
    {z : V} (hz : z ∈ CompositeSeparableCone CA CB product) :
    L.jointOperation (Pi.single i z) o ∈ CompositeSeparableCone CA CB product := by
  have hh : CompositeSeparableCone CA CB product ≤ PointedCone.comap
      ((LinearMap.proj o).comp (L.jointOperation.comp (LinearMap.single ℝ (fun _ : M => V) i)))
      (CompositeSeparableCone CA CB product) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change L.jointOperation (Pi.single i (product a b)) o ∈ CompositeSeparableCone CA CB product
    rw [actual_left_atomic CA uA product L]
    exact PointedCone.subset_span ⟨L.primitive.branch o i a,L.primitive.branch_positive o i a ha,b,hb,rfl⟩
  exact hh hz

theorem actual_right_tag_separable (L : GPTInteractionB CB uB product M) (i o : M)
    {z : V} (hz : z ∈ CompositeSeparableCone CA CB product) :
    L.jointOperation (Pi.single i z) o ∈ CompositeSeparableCone CA CB product := by
  have hh : CompositeSeparableCone CA CB product ≤ PointedCone.comap
      ((LinearMap.proj o).comp (L.jointOperation.comp (LinearMap.single ℝ (fun _ : M => V) i)))
      (CompositeSeparableCone CA CB product) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change L.jointOperation (Pi.single i (product a b)) o ∈ CompositeSeparableCone CA CB product
    rw [actual_right_atomic CB uB product L]
    exact PointedCone.subset_span ⟨a,ha,L.primitive.branch o i b,L.primitive.branch_positive o i b hb,rfl⟩
  exact hh hz

theorem joint_atomic_expansion (T : (M → V) →ₗ[ℝ] (M → V)) (z : M → V) (o : M) :
    T z o = ∑ i, T (Pi.single i (z i)) o := by
  calc
    _ = T (∑ i, Pi.single i (z i)) o := by rw [atomic_identity]
    _ = _ := by simp only [map_sum, Finset.sum_apply]

theorem actual_left_separable (L : GPTInteractionA CA uA product M) (z : M → V)
    (hz : ∀ i, z i ∈ CompositeSeparableCone CA CB product) :
    ∀ o, L.jointOperation z o ∈ CompositeSeparableCone CA CB product := by
  intro o
  rw [joint_atomic_expansion L.jointOperation z o]
  exact (CompositeSeparableCone CA CB product).sum_mem (fun i _ =>
    actual_left_tag_separable CA CB uA product L i o (hz i))

theorem actual_right_separable (L : GPTInteractionB CB uB product M) (z : M → V)
    (hz : ∀ i, z i ∈ CompositeSeparableCone CA CB product) :
    ∀ o, L.jointOperation z o ∈ CompositeSeparableCone CA CB product := by
  intro o
  rw [joint_atomic_expansion L.jointOperation z o]
  exact (CompositeSeparableCone CA CB product).sum_mem (fun i _ =>
    actual_right_tag_separable CA CB uB product L i o (hz i))

inductive GPTLetter (CA : PointedCone ℝ A) (CB : PointedCone ℝ B)
    (uA : A →ₗ[ℝ] ℝ) (uB : B →ₗ[ℝ] ℝ)
    (product : A →ₗ[ℝ] B →ₗ[ℝ] V) (M : Type w) [Fintype M] where
  | ag : GPTInteractionA CA uA product M → GPTLetter CA CB uA uB product M
  | bg : GPTInteractionB CB uB product M → GPTLetter CA CB uA uB product M

def actualStep : GPTLetter CA CB uA uB product M → (M → V) →ₗ[ℝ] (M → V)
  | .ag L => L.jointOperation
  | .bg L => L.jointOperation

def actualRun (word : List (GPTLetter CA CB uA uB product M)) (z : M → V) : M → V :=
  word.foldl (fun state letter => actualStep CA CB uA uB product letter state) z

theorem actual_step_separable (letter : GPTLetter CA CB uA uB product M) (z : M → V)
    (hz : ∀ i, z i ∈ CompositeSeparableCone CA CB product) :
    ∀ i, actualStep CA CB uA uB product letter z i ∈ CompositeSeparableCone CA CB product := by
  cases letter with
  | ag L => exact actual_left_separable CA CB uA product L z hz
  | bg L => exact actual_right_separable CA CB uB product L z hz

theorem actual_run_separable (word : List (GPTLetter CA CB uA uB product M)) :
    ∀ z : M → V, (∀ i, z i ∈ CompositeSeparableCone CA CB product) →
      ∀ i, actualRun CA CB uA uB product word z i ∈ CompositeSeparableCone CA CB product := by
  induction word with
  | nil => intro z hz; exact hz
  | cons letter word ih =>
    intro z hz
    exact ih _ (actual_step_separable CA CB uA uB product letter z hz)

def classicalReadout (e : M → ℝ) (z : M → V) : V := ∑ i, e i • z i

/-- General finite GPT composite, with its ACTUAL local primitive actions:
arbitrary positive final M-effect, independent M and separable AB input. -/
theorem actual_finite_gpt_final_effect [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ CompositeSeparableCone CA CB product) (p : ClassicalState M)
    (e : ClassicalEffect M) :
    classicalReadout e.value (actualRun CA CB uA uB product word (fun i => p.weight i • rho)) ∈
      CompositeSeparableCone CA CB product := by
  apply (CompositeSeparableCone CA CB product).sum_mem
  intro i _hi
  apply PointedCone.smul_mem _ (e.bounds i).1
  apply actual_run_separable CA CB uA uB product word
  exact fun j => PointedCone.smul_mem _ (p.nonnegative j) hr

theorem actual_finite_gpt_discard [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ CompositeSeparableCone CA CB product) (p : ClassicalState M) :
    (∑ i, actualRun CA CB uA uB product word (fun j => p.weight j • rho) i) ∈
      CompositeSeparableCone CA CB product :=
  (CompositeSeparableCone CA CB product).sum_mem (fun i _ =>
    actual_run_separable CA CB uA uB product word _
      (fun j => PointedCone.smul_mem _ (p.nonnegative j) hr) i)

/-- An actual finite nonnegative product decomposition, extracted from
the independently defined conical span, rather than assumed as a field. -/
theorem actual_finite_product_decomposition [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ CompositeSeparableCone CA CB product) (p : ClassicalState M)
    (e : ClassicalEffect M) :
    ∃ c : V →₀ ℝ, (↑c.support : Set V) ⊆ Set.image2 (fun a b => product a b) CA CB ∧
      (∀ v, 0 ≤ c v) ∧ c.sum (fun v r => r • v) =
        classicalReadout e.value (actualRun CA CB uA uB product word (fun j => p.weight j • rho)) := by
  have hs := actual_finite_gpt_final_effect CA CB uA uB product word rho hr p e
  exact PointedCone.mem_span_set.mp hs

theorem actual_finite_gpt_no_entanglement [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ CompositeSeparableCone CA CB product) (p : ClassicalState M) :
    ¬ ((∑ i, actualRun CA CB uA uB product word (fun j => p.weight j • rho) i) ∉
      CompositeSeparableCone CA CB product) := by
  intro hent
  exact hent (actual_finite_gpt_discard CA CB uA uB product word rho hr p)

theorem actual_postselection_safe [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ CompositeSeparableCone CA CB product) (p : ClassicalState M)
    (e : ClassicalEffect M) (mass : V →ₗ[ℝ] ℝ) :
    let selected := classicalReadout e.value
      (actualRun CA CB uA uB product word (fun j => p.weight j • rho))
    selected ∈ CompositeSeparableCone CA CB product ∧
      (0 < mass selected → (mass selected)⁻¹ • selected ∈ CompositeSeparableCone CA CB product ∧
        mass ((mass selected)⁻¹ • selected) = 1) := by
  dsimp only
  have hs := actual_finite_gpt_final_effect CA CB uA uB product word rho hr p e
  refine ⟨hs,?_⟩
  intro hm
  refine ⟨PointedCone.smul_mem _ (inv_nonneg.mpr hm.le) hs,?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']
end GeneralComposite

end SixBirdsQGGR.Mediation.FiniteGPTMediation

#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.atom_effect_reads
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.atoms_distinguished
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.atomic_identity
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.positive_product_map
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.Interaction.branch_positive
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.Interaction.atomic_expansion
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.Interaction.branch_discard_sum
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.Interaction.branch_discard_le
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.left_composition
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.right_composition
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.left_atomic_product
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.right_atomic_product
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.run_separable
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.finite_word_final_effect
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.finite_word_discard
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.finite_classical_exclusion
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.normalize_selected
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.postselection_safe
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.convex_product_input
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.bilinear_product_return
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.finite_word_bilinear_return
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_left_atomic
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_right_atomic
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_left_tag_separable
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_right_tag_separable
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_run_separable
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_finite_gpt_final_effect
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_finite_gpt_discard
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_finite_product_decomposition
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_finite_gpt_no_entanglement
#print axioms SixBirdsQGGR.Mediation.FiniteGPTMediation.actual_postselection_safe
end
