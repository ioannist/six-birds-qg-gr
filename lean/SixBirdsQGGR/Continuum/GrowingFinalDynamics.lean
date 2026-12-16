import SixBirdsQGGR.Continuum.ActualCorrelatedPayload
import SixBirdsQGGR.Dynamics.NativeDynamicsApplication
import SixBirdsQGGR.Foundation.RectangularKraus

/-! SOURCE ONLY. Actual complete Final-channel action on every original
Wire x growing spectator matrix, including correlated and singular inputs.
All discard, composition, native word and metadata laws below are derived.
The original encoded preparation range need not be invariant under this action.
No analytic norm/tail, continuation-query continuity or original C1 closure.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Continuum.GrowingFinalDynamics
open Process ActualCorrelatedStages
open Operational.Experiments
open Operational.History.ContinuationDomains

attribute [local instance] spectatorFintype spectatorDecidableEq

section FiniteAlgebra
variable {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem kraus_sum (L : R → CMatrix J I) {B : Type*} [Fintype B]
    (A : B → CMatrix I I) :
    krausMap L (∑ b, A b) = ∑ b, krausMap L (A b) := by
  dsimp only [krausMap]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem kraus_smul (L : R → CMatrix J I) (a : ℂ) (A : CMatrix I I) :
    krausMap L (a • A) = a • krausMap L A := by
  dsimp only [krausMap]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Whole blocks, with both ancillary indices retained. -/
theorem tensor_conjugate_block (V : CMatrix J I)
    (A : CMatrix (I × K) (I × K)) (i j : J) (r s : K) :
    ((V ⊗ₖ (1 : CMatrix K K)) * A * (V ⊗ₖ (1 : CMatrix K K))ᴴ) (i,r) (j,s) =
      (V * Matrix.of (fun a b => A (a,r) (b,s)) * Vᴴ) i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, apply_ite, star_mul, star_one, star_zero,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem tensor_kraus_block (L : R → CMatrix I I)
    (A : CMatrix (I × K) (I × K)) (i j : I) (r s : K) :
    krausMap (fun a => L a ⊗ₖ (1 : CMatrix K K)) A (i,r) (j,s) =
      krausMap L (fun a b => A (a,r) (b,s)) i j :=
  congrArg (fun M => M (i,r) (j,s)) (matrixAmplification_kraus L A).symm

theorem tensor_kraus_discard (L : R → CMatrix I I)
    (A : CMatrix (I × K) (I × K)) :
    partialTraceRight (krausMap (fun a => L a ⊗ₖ (1 : CMatrix K K)) A) =
      krausMap L (partialTraceRight A) := by
  have hs : partialTraceRight A = ∑ r : K, (fun i j => A (i,r) (j,r)) := by
    funext i j
    exact (Matrix.sum_apply i j Finset.univ
      (fun r : K => (fun x y => A (x,r) (y,r) : CMatrix I I))).symm
  ext i j
  change (∑ r : K, krausMap (fun a => L a ⊗ₖ (1 : CMatrix K K)) A (i,r) (j,r)) = _
  simp only [tensor_kraus_block]
  rw [hs, kraus_sum]
  simp only [Matrix.sum_apply]

end FiniteAlgebra

/-- Trace only the last spectator factor, retaining every earlier coordinate. -/
def discardLast {I K B : Type*} [Fintype B]
    (A : CMatrix (I × (K × B)) (I × (K × B))) : CMatrix (I × K) (I × K) :=
  fun i j => ∑ b : B, A (i.1,(i.2,b)) (j.1,(j.2,b))

theorem discardLast_kraus {I K B R : Type*}
    [Fintype I] [Fintype K] [Fintype B] [Fintype (K × B)] [Fintype R]
    [DecidableEq I] [DecidableEq K] [DecidableEq (K × B)]
    (L : R → CMatrix I I) (A : CMatrix (I × (K × B)) (I × (K × B))) :
    discardLast (krausMap (fun a => L a ⊗ₖ (1 : CMatrix (K × B) (K × B))) A) =
      krausMap (fun a => L a ⊗ₖ (1 : CMatrix K K)) (discardLast A) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change (∑ b : B, krausMap (fun a => L a ⊗ₖ (1 : CMatrix (K × B) (K × B))) A
    (i,(r,b)) (j,(s,b))) = _
  simp only [tensor_kraus_block]
  change (∑ b : B, krausMap L (fun x y => A (x,(r,b)) (y,(s,b))) i j) =
    krausMap L (fun x y => ∑ b : B, A (x,(r,b)) (y,(s,b))) i j
  have hs : (fun x y => ∑ b : B, A (x,(r,b)) (y,(s,b))) =
      ∑ b : B, (fun x y => A (x,(r,b)) (y,(s,b))) := by
    funext x y
    exact (Matrix.sum_apply x y Finset.univ
      (fun b : B => (fun a c => A (a,(r,b)) (c,(s,b)) : CMatrix I I))).symm
  rw [hs, kraus_sum]
  simp only [Matrix.sum_apply]

abbrev Opcode := Dynamics.NativeDynamicsApplication.DeclaredOpcode
abbrev Stage (n : ℕ) := Wire × Spectator n

/-- The exact original finite product dictionary, with its spectator made explicit. -/
def stageFintype (n : ℕ) : Fintype (Stage n) :=
  @instFintypeProd Wire (Spectator n) (inferInstanceAs (Fintype Wire)) (spectatorFintype n)

/-- Original factorwise equality; no new physical carrier or quotient. -/
def stageDecidableEq (n : ℕ) : DecidableEq (Stage n) :=
  fun (a,b) (a',b') =>
    match (inferInstanceAs (DecidableEq Wire)) a a' with
    | isTrue hW =>
      match spectatorDecidableEq n b b' with
      | isTrue hS => isTrue (hW ▸ hS ▸ rfl)
      | isFalse hS => isFalse (fun h => hS (congrArg Prod.snd h))
    | isFalse hW => isFalse (fun h => hW (congrArg Prod.fst h))

attribute [local instance] stageFintype stageDecidableEq

def liftedOperator (n : ℕ) (C : Opcode) (r : Fin C.count) : CMatrix (Stage n) (Stage n) :=
  FinalOperations.lift (C.operator r) ⊗ₖ (1 : CMatrix (Spectator n) (Spectator n))

theorem lifted_complete (n : ℕ) (C : Opcode) :
    ∑ r, (liftedOperator n C r)ᴴ * liftedOperator n C r = 1 := by
  dsimp only [liftedOperator]
  calc
    _ = (∑ r, (FinalOperations.lift (C.operator r))ᴴ *
        FinalOperations.lift (C.operator r)) ⊗ₖ
        (1 : CMatrix (Spectator n) (Spectator n)) := by
      ext ⟨i,a⟩ ⟨j,b⟩
      simp only [Matrix.sum_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kroneckerMap_apply,
        Finset.sum_mul]
    _ = 1 := by
      rw [FinalOperations.lift_complete C.operator C.complete]
      ext ⟨i,a⟩ ⟨j,b⟩
      by_cases hij : i = j <;> by_cases hab : a = b <;>
        simp [Matrix.kroneckerMap_apply,Matrix.one_apply,hij,hab]

def liftedChannel (n : ℕ) (C : Opcode) : KrausChannel (Stage n) where
  count := C.count
  operator := liftedOperator n C
  complete := lifted_complete n C

def step (n : ℕ) (C : Opcode) (A : CMatrix (Stage n) (Stage n)) :
    CMatrix (Stage n) (Stage n) := krausMap (liftedOperator n C) A

theorem step_block (n : ℕ) (C : Opcode) (A : CMatrix (Stage n) (Stage n))
    (i j : Wire) (r s : Spectator n) :
    step n C A (i,r) (j,s) = FinalOperations.apply C.operator
      (fun x y => A (x,r) (y,s)) i j := by
  change krausMap (fun a => FinalOperations.lift (C.operator a) ⊗ₖ
    (1 : CMatrix (Spectator n) (Spectator n))) A (i,r) (j,s) = _
  rw [tensor_kraus_block]
  exact congrArg (fun M => M i j) (FinalOperations.apply_lift C.operator _).symm

theorem step_positive (n : ℕ) (C : Opcode) (A : CMatrix (Stage n) (Stage n))
    (hA : A.PosSemidef) : (step n C A).PosSemidef := krausMap_positive _ _ hA

theorem step_trace (n : ℕ) (C : Opcode) (A : CMatrix (Stage n) (Stage n)) :
    Matrix.trace (step n C A) = Matrix.trace A :=
  trace_krausMap _ (lifted_complete n C) A

theorem native_apply_smul (C : Opcode) (a : ℂ) (W : CMatrix Wire Wire) :
    FinalOperations.apply C.operator (a • W) = a • FinalOperations.apply C.operator W := by
  rw [FinalOperations.apply_lift, FinalOperations.apply_lift]
  exact kraus_smul _ a W

theorem discard_step (n : ℕ) (C : Opcode) (A : CMatrix (Stage n) (Stage n)) :
    partialTraceRight (step n C A) = FinalOperations.apply C.operator (partialTraceRight A) := by
  change partialTraceRight (krausMap (fun a => FinalOperations.lift (C.operator a) ⊗ₖ
    (1 : CMatrix (Spectator n) (Spectator n))) A) = _
  rw [tensor_kraus_discard, ← FinalOperations.apply_lift]

def restrictPhysical (n : ℕ) (A : CMatrix (Stage (n+1)) (Stage (n+1))) :
    CMatrix (Stage n) (Stage n) :=
  fun i j => ∑ b : Qubit, A (i.1,(i.2,b)) (j.1,(j.2,b))

theorem restrict_step (n : ℕ) (C : Opcode)
    (A : CMatrix (Stage (n+1)) (Stage (n+1))) :
    restrictPhysical n (step (n+1) C A) = step n C (restrictPhysical n A) := by
  exact @discardLast_kraus Wire (Spectator n) Qubit (Fin C.count)
    (inferInstanceAs (Fintype Wire)) (spectatorFintype n)
    (inferInstanceAs (Fintype Qubit)) (spectatorFintype (n+1))
    (inferInstanceAs (Fintype (Fin C.count)))
    (inferInstanceAs (DecidableEq Wire)) (spectatorDecidableEq n)
    (spectatorDecidableEq (n+1))
    (fun r : Fin C.count => FinalOperations.lift (C.operator r)) A

/-- The actual chronological composite remains in the original opcode type. -/
def compose (C D : Opcode) : Opcode :=
  KrausChannel.ofFamily (RectangularKraus.compose C.operator D.operator)
    (RectangularKraus.compose_complete C.operator D.operator C.complete D.complete)

theorem native_compose (C D : Opcode) (W : CMatrix Wire Wire) :
    FinalOperations.apply (compose C D).operator W =
      FinalOperations.apply D.operator (FinalOperations.apply C.operator W) := by
  ext i j
  change krausMap (compose C D).operator (FinalOperations.block W (labIndex i) (labIndex j))
    (finalIndex i) (finalIndex j) =
    krausMap D.operator (krausMap C.operator (FinalOperations.block W (labIndex i) (labIndex j)))
      (finalIndex i) (finalIndex j)
  change krausMap (KrausChannel.ofFamily (RectangularKraus.compose C.operator D.operator)
    (RectangularKraus.compose_complete C.operator D.operator C.complete D.complete)).operator _ _ _ = _
  rw [KrausChannel.ofFamily_krausMap, RectangularKraus.compose_map]

theorem step_compose (n : ℕ) (C D : Opcode) (A : CMatrix (Stage n) (Stage n)) :
    step n (compose C D) A = step n D (step n C A) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  have hb : (fun x y => step n C A (x,r) (y,s)) =
      FinalOperations.apply C.operator (fun x y => A (x,r) (y,s)) := by
    ext x y
    exact step_block n C A x y r s
  calc
    _ = FinalOperations.apply (compose C D).operator (fun x y => A (x,r) (y,s)) i j :=
      step_block n (compose C D) A i j r s
    _ = FinalOperations.apply D.operator
        (FinalOperations.apply C.operator (fun x y => A (x,r) (y,s))) i j :=
      congrArg (fun M => M i j) (native_compose C D _)
    _ = FinalOperations.apply D.operator (fun x y => step n C A (x,r) (y,s)) i j := by rw [hb]
    _ = _ := (step_block n D (step n C A) i j r s).symm

theorem native_identity (W : CMatrix Wire Wire) :
    FinalOperations.apply identityChannel.operator W = W := by
  ext i j
  change krausMap (fun _ : Fin 1 => (1 : CMatrix Final Final))
    (FinalOperations.block W (labIndex i) (labIndex j)) (finalIndex i) (finalIndex j) = W i j
  have h (X : CMatrix Final Final) : krausMap (fun _ : Fin 1 => (1 : CMatrix Final Final)) X = X := by
    dsimp only [krausMap]
    simp only [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = FinalOperations.block W (labIndex i) (labIndex j) (finalIndex i) (finalIndex j) :=
      congrArg (fun M => M (finalIndex i) (finalIndex j))
        (h (FinalOperations.block W (labIndex i) (labIndex j)))
    _ = W i j := congrArg₂ W (splitWire.symm_apply_apply i) (splitWire.symm_apply_apply j)

theorem step_identity (n : ℕ) (A : CMatrix (Stage n) (Stage n)) :
    step n identityChannel A = A := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [step_block, native_identity]

def run (n : ℕ) (A : CMatrix (Stage n) (Stage n)) : List Opcode → CMatrix (Stage n) (Stage n) :=
  List.foldl (fun X C => step n C X) A

theorem run_nil (n : ℕ) (A : CMatrix (Stage n) (Stage n)) : run n A [] = A := rfl

theorem run_append (n : ℕ) (A : CMatrix (Stage n) (Stage n)) (u v : List Opcode) :
    run n A (u ++ v) = run n (run n A u) v := by
  induction u generalizing A with
  | nil => rfl
  | cons C u ih => exact ih (step n C A)

theorem run_positive (n : ℕ) (A : CMatrix (Stage n) (Stage n))
    (hA : A.PosSemidef) (u : List Opcode) : (run n A u).PosSemidef := by
  induction u generalizing A with
  | nil => exact hA
  | cons C u ih => exact ih _ (step_positive n C A hA)

theorem run_trace (n : ℕ) (A : CMatrix (Stage n) (Stage n)) (u : List Opcode) :
    Matrix.trace (run n A u) = Matrix.trace A := by
  induction u generalizing A with
  | nil => rfl
  | cons C u ih => exact (ih (step n C A)).trans (step_trace n C A)

theorem discard_run (n : ℕ) (A : CMatrix (Stage n) (Stage n)) (u : List Opcode) :
    partialTraceRight (run n A u) = Continuation.run (partialTraceRight A) u := by
  induction u generalizing A with
  | nil => rfl
  | cons C u ih =>
    change partialTraceRight (run n (step n C A) u) =
      Continuation.run (FinalOperations.apply C.operator (partialTraceRight A)) u
    rw [ih, discard_step]

theorem restrict_run (n : ℕ) (A : CMatrix (Stage (n+1)) (Stage (n+1))) (u : List Opcode) :
    restrictPhysical n (run (n+1) A u) = run n (restrictPhysical n A) u := by
  induction u generalizing A with
  | nil => rfl
  | cons C u ih =>
    change restrictPhysical n (run (n+1) (step (n+1) C A) u) =
      run n (step n C (restrictPhysical n A)) u
    rw [ih, restrict_step]

def nativeReturn (n : ℕ) (A : CMatrix (Stage n) (Stage n)) : CMatrix Wire Wire :=
  (4 : ℂ) • partialTraceRight A

theorem nativeReturn_step (n : ℕ) (C : Opcode) (A : CMatrix (Stage n) (Stage n)) :
    nativeReturn n (step n C A) = FinalOperations.apply C.operator (nativeReturn n A) := by
  change (4 : ℂ) • partialTraceRight (step n C A) =
    FinalOperations.apply C.operator ((4 : ℂ) • partialTraceRight A)
  rw [discard_step, native_apply_smul]

theorem nativeReturn_run (n : ℕ) (A : CMatrix (Stage n) (Stage n)) (u : List Opcode) :
    nativeReturn n (run n A u) = Continuation.run (nativeReturn n A) u := by
  induction u generalizing A with
  | nil => rfl
  | cons C u ih =>
    change nativeReturn n (run n (step n C A) u) =
      Continuation.run (FinalOperations.apply C.operator (nativeReturn n A)) u
    rw [ih, nativeReturn_step]

theorem encoded_restrict (n : ℕ) (psi : Qubit → ℂ)
    (A : CMatrix (Source (n+1)) (Source (n+1))) :
    restrictPhysical n (encoded (n+1) psi A) = encoded n psi (restrict n A) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change (∑ b : Qubit, encoded (n+1) psi A (i,(r,b)) (j,(s,b))) = _
  dsimp only [encoded]
  simp only [tensor_conjugate_block]
  change (∑ b : Qubit, (Process.encoding psi *
    Matrix.of (fun x y => A (x,(r,b)) (y,(s,b))) * (Process.encoding psi)ᴴ) i j) =
      (Process.encoding psi * Matrix.of (fun x y => ∑ b : Qubit, A (x,(r,b)) (y,(s,b))) *
        (Process.encoding psi)ᴴ) i j
  have hs : Matrix.of (fun x y => ∑ b : Qubit, A (x,(r,b)) (y,(s,b))) =
      ∑ b : Qubit, Matrix.of (fun x y => A (x,(r,b)) (y,(s,b))) := by
    funext x y
    exact (Matrix.sum_apply x y Finset.univ
      (fun b : Qubit => Matrix.of (fun a c => A (a,(r,b)) (c,(s,b))))).symm
  rw [hs, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.sum_apply]

theorem encoded_run_return (n : ℕ) (psi : Qubit → ℂ)
    (A : CMatrix (Source n) (Source n)) (u : List Opcode) :
    nativeReturn n (run n (encoded n psi A) u) =
      Continuation.run (switch psi (control n A)) u := by
  rw [nativeReturn_run]
  exact congrArg (fun W => Continuation.run W u) (original_switch_return n psi A)

/-- The SAME original word acts coherently at every growing stage. -/
theorem compatible_run_restrict (A : SourceMatrices) (hA : A ∈ compatible)
    (psi : Qubit → ℂ) (u : List Opcode) (n : ℕ) :
    restrictPhysical n (run (n+1) (encoded (n+1) psi (A (n+1))) u) =
      run n (encoded n psi (A n)) u := by
  rw [restrict_run, encoded_restrict, hA.2 n]

theorem compatible_native_return (A : SourceMatrices) (hA : A ∈ compatible)
    (psi : Qubit → ℂ) (u : List Opcode) (n : ℕ) :
    nativeReturn n (run n (encoded n psi (A n)) u) =
      Continuation.run (switch psi (control 0 (A 0))) u := by
  rw [encoded_run_return, control_eq_initial A hA n]

def stageDensity (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) : Density (Stage n) where
  matrix := run n (encoded n psi (A n)) u
  positive := run_positive n _ (encoded_positive n psi (A n) (hA.1 n).1) u
  trace_one := (run_trace n _ u).trans ((encoded_trace n psi hpsi (A n)).trans (hA.1 n).2)

theorem returned_trace_four (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) :
    Matrix.trace (nativeReturn n (run n (encoded n psi (A n)) u)) = 4 := by
  change Matrix.trace ((4 : ℂ) • partialTraceRight (stageDensity n psi hpsi A hA u).matrix) = 4
  rw [Matrix.trace_smul, trace_partialTraceRight, (stageDensity n psi hpsi A hA u).trace_one]
  norm_num

def controlDensity (n : ℕ) (A : SourceMatrices) (hA : A ∈ compatible) : Density Qubit where
  matrix := control n (A n)
  positive := partialTraceRight_positive _ (hA.1 n).1
  trace_one := (trace_partialTraceRight (A n)).trans (hA.1 n).2

/-- Actual native preparation, including singular controls/absent flags. -/
def initialNative (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) : TotalCarrier :=
  let p := Preparation.ofDensity (controlDensity n A hA) psi hpsi
  ⟨Physical.state (preparedTotal p []),p,[],rfl⟩

theorem initialNative_matrix (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) :
    Physical.matrix (initialNative n psi hpsi A hA).val = switch psi (control n (A n)) := by
  let rho : Density Qubit := controlDensity n A hA
  let p : Preparation := Preparation.ofDensity rho psi hpsi
  have hc : p.control = rho := Preparation.of_density_control rho psi hpsi
  have hs : p.seed = switch psi rho.matrix :=
    congrArg (fun sigma : Density Qubit => switch psi sigma.matrix) hc
  change (preparedTotal p []).raw = switch psi rho.matrix
  exact (prepared_total_raw p []).trans hs

def nativeWord (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) : TotalCarrier :=
  wordUpdate (initialNative n psi hpsi A hA) u

theorem nativeWord_matrix (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) :
    Physical.matrix (nativeWord n psi hpsi A hA u).val =
      nativeReturn n (run n (encoded n psi (A n)) u) := by
  have h := complete_word_square (initialNative n psi hpsi A hA) u
  change Physical.matrix (nativeWord n psi hpsi A hA u).val =
    Continuation.run (Physical.matrix (initialNative n psi hpsi A hA).val) u at h
  rw [initialNative_matrix] at h
  exact h.trans (encoded_run_return n psi (A n) u).symm

theorem returned_projector_valid (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) :
    ProjectorValid (nativeReturn n (run n (encoded n psi (A n)) u)) := by
  rw [← nativeWord_matrix n psi hpsi A hA u]
  exact Continuation.reachable_projector_valid _ (total_reachable (nativeWord n psi hpsi A hA u))

theorem returned_test_normalized (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode)
    (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) :
    born M N (nativeReturn n (run n (encoded n psi (A n)) u)) = 1 := by
  rw [← nativeWord_matrix n psi hpsi A hA u]
  exact total_test_normalized (nativeWord n psi hpsi A hA u) M N hM hN

/-- Full contextual native tables, with all original words/settings/events
and the original zero-denominator convention, return by actual matrix equality. -/
theorem nativeWord_queries (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) :
    Operational.History.ContinuationReadouts.quantum (nativeWord n psi hpsi A hA u).val =
      Operational.History.ContinuationReadouts.processQuantum
        (nativeReturn n (run n (encoded n psi (A n)) u)) ∧
    Operational.History.ContinuationReadouts.geometry (nativeWord n psi hpsi A hA u).val =
      Operational.History.ContinuationReadouts.processGeometry
        (nativeReturn n (run n (encoded n psi (A n)) u)) := by
  constructor
  · rw [Operational.History.ContinuationReadouts.quantum_return, nativeWord_matrix]
  · rw [Operational.History.ContinuationReadouts.geometry_return, nativeWord_matrix]

/-- Exact existing dispatcher, SAME program/terminal/clock, all finite words.
Only this finite-word metadata statement is asserted, not a limit of clocks. -/
theorem dispatched_word_return (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) (terminal : Opcode) (t : ℕ) :
    (Dynamics.NativeDynamicsApplication.joinView
      (Dynamics.InternalFinalChannelDispatcher.run u.length
        (Dynamics.InternalFinalChannelDispatcher.«initialize»
          (initialNative n psi hpsi A hA) u terminal t))).2.val =
        nativeReturn n (run n (encoded n psi (A n)) u) ∧
    Dynamics.NativeDynamicsApplication.metadata
      (Dynamics.InternalFinalChannelDispatcher.run u.length
        (Dynamics.InternalFinalChannelDispatcher.«initialize»
          (initialNative n psi hpsi A hA) u terminal t)) =
            ⟨u,terminal,u.length,t+u.length,u⟩ := by
  obtain ⟨_,hm,hmeta⟩ := Dynamics.NativeDynamicsApplication.every_declared_word_return
    (initialNative n psi hpsi A hA) u terminal t
  change (Dynamics.NativeDynamicsApplication.joinView
      (Dynamics.InternalFinalChannelDispatcher.run u.length
        (Dynamics.InternalFinalChannelDispatcher.«initialize»
          (initialNative n psi hpsi A hA) u terminal t))).2.val =
      Continuation.run (Physical.matrix (initialNative n psi hpsi A hA).val) u at hm
  rw [initialNative_matrix] at hm
  exact ⟨hm.trans (encoded_run_return n psi (A n) u).symm,hmeta⟩

theorem dispatched_parent_views (n : ℕ) (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (A : SourceMatrices) (hA : A ∈ compatible) (u : List Opcode) (terminal : Opcode) (t : ℕ) :
    Dynamics.NativeDynamicsApplication.quantumView
      (Dynamics.InternalFinalChannelDispatcher.run u.length
        (Dynamics.InternalFinalChannelDispatcher.«initialize»
          (initialNative n psi hpsi A hA) u terminal t)) =
      (⟨u,terminal,u.length,t+u.length,u⟩,
        Operational.History.ContinuationReadouts.processQuantum
          (nativeReturn n (run n (encoded n psi (A n)) u))) ∧
    Dynamics.NativeDynamicsApplication.geometryView
      (Dynamics.InternalFinalChannelDispatcher.run u.length
        (Dynamics.InternalFinalChannelDispatcher.«initialize»
          (initialNative n psi hpsi A hA) u terminal t)) =
      (⟨u,terminal,u.length,t+u.length,u⟩,
        Operational.History.ContinuationReadouts.processGeometry
          (nativeReturn n (run n (encoded n psi (A n)) u))) := by
  let s := Dynamics.InternalFinalChannelDispatcher.run u.length
    (Dynamics.InternalFinalChannelDispatcher.«initialize»
      (initialNative n psi hpsi A hA) u terminal t)
  have h := dispatched_word_return n psi hpsi A hA u terminal t
  have hm : Physical.matrix s.point.val = nativeReturn n (run n (encoded n psi (A n)) u) := h.1
  have ht : Dynamics.NativeDynamicsApplication.metadata s = ⟨u,terminal,u.length,t+u.length,u⟩ := h.2
  constructor
  · change (Dynamics.NativeDynamicsApplication.metadata s,
      Operational.History.ContinuationReadouts.quantum s.point.val) = _
    rw [ht, Operational.History.ContinuationReadouts.quantum_return, hm]
  · change (Dynamics.NativeDynamicsApplication.metadata s,
      Operational.History.ContinuationReadouts.geometry s.point.val) = _
    rw [ht, Operational.History.ContinuationReadouts.geometry_return, hm]

end SixBirdsQGGR.Continuum.GrowingFinalDynamics
