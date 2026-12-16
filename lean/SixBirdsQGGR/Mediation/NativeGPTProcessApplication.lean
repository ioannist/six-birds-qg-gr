import SixBirdsQGGR.Mediation.HermitianGPTSeparability
import SixBirdsQGGR.Mediation.NativeClassicalWire
import SixBirdsQGGR.Mediation.ProcessEmbedding

/-! P2966 UNEXECUTED SOURCE. Actual NativeAlphabet AG/BG spectator identities,
derived Core letters and chronological native/block return. Classical support
preservation is an explicit law of the actual declared primitives, not a SEP,
locality or whole-word return field. All original finite M and all native
alphabets remain quantified; no extra register or favorable subalphabet.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.NativeGPTProcessApplication
open FixedMediatorWords ProcessEmbedding HermitianGPTSeparability
open NativeClassicalWire hiding Hermitian matrix unit

universe u v
variable {M : Type u} [Fintype M] [DecidableEq M]
variable {Code : Type v}

/-- Actual spectator-first layout of the original Path times M carrier. -/
def lift (e : Whole M ≃ Qubit × (Qubit × M))
    (T : CMatrix (Qubit × M) (Qubit × M)) : CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix e e

def attach (e : Whole M ≃ Qubit × (Qubit × M)) (S : CMatrix Qubit Qubit)
    (X : CMatrix (Qubit × M) (Qubit × M)) : CMatrix (Whole M) (Whole M) :=
  (S ⊗ₖ X).submatrix e e

/-- Pure matrix locality: no positivity, CQ, isometry or desired return
assumption is used. Reindex the actual Kronecker multiplication twice. -/
theorem lift_conjugation (e : Whole M ≃ Qubit × (Qubit × M))
    (T X : CMatrix (Qubit × M) (Qubit × M)) (S : CMatrix Qubit Qubit) :
    lift e T * attach e S X * (lift e T)ᴴ = attach e S (T * X * Tᴴ) := by
  delta lift attach
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem embed_product_A (f : M → Hermitian Qubit) (b : Hermitian Qubit) :
    matrix (embed (fun m => product Qubit Qubit (f m) b)) =
      attach agLayout (matrix b) (matrix (embed f)) := by
  change embedMatrix (fun m => matrix (f m) ⊗ₖ matrix b)=
    attach agLayout (matrix b) (embedMatrix (fun m => matrix (f m)))
  ext ⟨⟨a,b'⟩,m⟩ ⟨⟨c,d⟩,n⟩
  change (if m=n then matrix (f m) a c*matrix b b' d else 0)=
    matrix b b' d*(if m=n then matrix (f m) a c else 0)
  by_cases h : m=n
  · simpa only [if_pos h] using mul_comm (matrix (f m) a c) (matrix b b' d)
  · simp only [if_neg h,mul_zero]

theorem embed_product_B (a : Hermitian Qubit) (f : M → Hermitian Qubit) :
    matrix (embed (fun m => product Qubit Qubit a (f m))) =
      attach bgLayout (matrix a) (matrix (embed f)) := by
  change embedMatrix (fun m => matrix a ⊗ₖ matrix (f m))=
    attach bgLayout (matrix a) (embedMatrix (fun m => matrix (f m)))
  ext ⟨⟨a',b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  change (if m=n then matrix a a' c*matrix (f m) b d else 0)=
    matrix a a' c*(if m=n then matrix (f m) b d else 0)
  by_cases h : m=n
  · simp only [if_pos h]
  · simp only [if_neg h,mul_zero]

theorem block_attach_A (S : CMatrix Qubit Qubit)
    (X : CMatrix (Qubit × M) (Qubit × M)) (m : M) :
    block (attach agLayout S X) m=block X m ⊗ₖ S := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change S b d*X (a,m) (c,m)=X (a,m) (c,m)*S b d
  exact mul_comm _ _

theorem block_attach_B (S : CMatrix Qubit Qubit)
    (X : CMatrix (Qubit × M) (Qubit × M)) (m : M) :
    block (attach bgLayout S X) m=S ⊗ₖ block X m := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

/-- Full A-spectator identity on ALL Hermitian inputs, not only states. -/
theorem translated_spectator_A (T : CMatrix (Qubit × M) (Qubit × M))
    (f : M → Hermitian Qubit) (b : Hermitian Qubit) (i : M) :
    translate (conjugation (lift agLayout T)) (fun m => product Qubit Qubit (f m) b) i=
      product Qubit Qubit (translate (conjugation T) f i) b := by
  apply Subtype.ext
  change block (lift agLayout T * matrix (embed (fun m => product Qubit Qubit (f m) b)) *
    (lift agLayout T)ᴴ) i =
      block (T * matrix (embed f) * Tᴴ) i ⊗ₖ matrix b
  rw [embed_product_A,lift_conjugation,block_attach_A]

theorem translated_spectator_B (T : CMatrix (Qubit × M) (Qubit × M))
    (a : Hermitian Qubit) (f : M → Hermitian Qubit) (i : M) :
    translate (conjugation (lift bgLayout T)) (fun m => product Qubit Qubit a (f m)) i=
      product Qubit Qubit a (translate (conjugation T) f i) := by
  apply Subtype.ext
  change block (lift bgLayout T * matrix (embed (fun m => product Qubit Qubit a (f m))) *
    (lift bgLayout T)ᴴ) i =
      matrix a ⊗ₖ block (T * matrix (embed f) * Tᴴ) i
  rw [embed_product_B,lift_conjugation,block_attach_B]

def localPhi (A : NativeAlphabet Code M) (c : Code) := conjugation (A.operation c)
def jointPhi (A : NativeAlphabet Code M) (c : Code) := conjugation (globalOperation A c)
def localTranslate (A : NativeAlphabet Code M) (c : Code) := NativeClassicalWire.translate (localPhi A c)
def jointTranslate (A : NativeAlphabet Code M) (c : Code) := NativeClassicalWire.translate (jointPhi A c)

theorem globalOperation_A (A : NativeAlphabet Code M) (c : Code) (hc : A.lab c=Lab.a) :
    globalOperation A c=lift agLayout (A.operation c) := by
  delta ProcessEmbedding.globalOperation
  rw [hc]
  rfl

theorem globalOperation_B (A : NativeAlphabet Code M) (c : Code) (hc : A.lab c=Lab.b) :
    globalOperation A c=lift bgLayout (A.operation c) := by
  delta ProcessEmbedding.globalOperation
  rw [hc]
  rfl

theorem native_spectator_A (A : NativeAlphabet Code M) (c : Code) (hc : A.lab c=Lab.a)
    (f : M → Hermitian Qubit) (b : Hermitian Qubit) (i : M) :
    jointTranslate A c (fun m => product Qubit Qubit (f m) b) i=
      product Qubit Qubit (localTranslate A c f i) b := by
  change translate (conjugation (globalOperation A c)) _ i=
    product Qubit Qubit (translate (conjugation (A.operation c)) f i) b
  rw [globalOperation_A A c hc]
  exact translated_spectator_A (A.operation c) f b i

theorem native_spectator_B (A : NativeAlphabet Code M) (c : Code) (hc : A.lab c=Lab.b)
    (a : Hermitian Qubit) (f : M → Hermitian Qubit) (i : M) :
    jointTranslate A c (fun m => product Qubit Qubit a (f m)) i=
      product Qubit Qubit a (localTranslate A c f i) := by
  change translate (conjugation (globalOperation A c)) _ i=
    product Qubit Qubit a (translate (conjugation (A.operation c)) f i)
  rw [globalOperation_B A c hc]
  exact translated_spectator_B (A.operation c) a f i

/-- This Core primitive is CONSTRUCTED from actual native positivity and
unitarity. Actual-native equality additionally uses its explicit CQ law. -/
def localInteraction (A : NativeAlphabet Code M) (c : Code) :
    FiniteGPTMediation.Interaction (system Qubit).cone (unit Qubit) M where
  operation := localTranslate A c
  positive := by
    intro f hf i
    apply (cone_iff_positive _).mpr
    exact translated_positive (localPhi A c) (conjugation_positive (A.operation c)) f
      (fun m => (cone_iff_positive (f m)).mp (hf m)) i
  discard_preserving := by
    intro f
    exact translated_discard (localPhi A c) (conjugation_discard (A.operation c) (A.unitary c)) f

theorem localInteraction_return (A : NativeAlphabet Code M) (c : Code)
    (hcq : PreservesClassical (localPhi A c)) (f : M → Hermitian Qubit)
    (hf : ∀ m, f m ∈ (system Qubit).cone) :
    embed ((localInteraction A c).operation f)=localPhi A c (embed f) :=
  translated_return (localPhi A c) hcq f (fun m => (cone_iff_positive (f m)).mp (hf m))

def coreA (A : NativeAlphabet Code M) (c : Code) (hc : A.lab c=Lab.a) :
    FiniteGPTMediation.GPTInteractionA (system Qubit).cone (unit Qubit)
      (product Qubit Qubit) M where
  primitive := localInteraction A c
  jointOperation := jointTranslate A c
  spectator_rule := native_spectator_A A c hc

def coreB (A : NativeAlphabet Code M) (c : Code) (hc : A.lab c=Lab.b) :
    FiniteGPTMediation.GPTInteractionB (system Qubit).cone (unit Qubit)
      (product Qubit Qubit) M where
  primitive := localInteraction A c
  jointOperation := jointTranslate A c
  spectator_rule := native_spectator_B A c hc

def coreLetter (A : NativeAlphabet Code M) (c : Code) :
    FiniteGPTMediation.GPTLetter (system Qubit).cone (system Qubit).cone
      (unit Qubit) (unit Qubit) (product Qubit Qubit) M :=
  match hc : A.lab c with
  | .a => .ag (coreA A c hc)
  | .b => .bg (coreB A c hc)

theorem coreLetter_step (A : NativeAlphabet Code M) (c : Code) (p : M → Hermitian Path) :
    FiniteGPTMediation.actualStep (system Qubit).cone (system Qubit).cone
      (unit Qubit) (unit Qubit) (product Qubit Qubit) (coreLetter A c) p=jointTranslate A c p := by
  unfold coreLetter
  split <;> rfl

theorem core_run_dictionary (A : NativeAlphabet Code M) (s : List Code) (p : M → Hermitian Path) :
    FiniteGPTMediation.actualRun (system Qubit).cone (system Qubit).cone
      (unit Qubit) (unit Qubit) (product Qubit Qubit) (s.map (coreLetter A)) p=
        blockRun (jointPhi A) s p := by
  induction s generalizing p with
  | nil => rfl
  | cons c s ih =>
    change FiniteGPTMediation.actualRun (system Qubit).cone (system Qubit).cone
      (unit Qubit) (unit Qubit) (product Qubit Qubit) (s.map (coreLetter A))
      (FiniteGPTMediation.actualStep (system Qubit).cone (system Qubit).cone
        (unit Qubit) (unit Qubit) (product Qubit Qubit) (coreLetter A c) p)=
          blockRun (jointPhi A) s (translate (jointPhi A c) p)
    rw [coreLetter_step]
    exact ih (jointTranslate A c p)

/-- Actual native chronological conjugation, for every Hermitian input. -/
theorem nativeRun_circuit (A : NativeAlphabet Code M) (s : List Code) (h : Hermitian (Whole M)) :
    matrix (nativeRun (jointPhi A) s h)=circuit A s * matrix h * (circuit A s)ᴴ := by
  induction s generalizing h with
  | nil =>
    change matrix h=1 * matrix h * (1 : CMatrix (Whole M) (Whole M))ᴴ
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  | cons c s ih =>
    change matrix (nativeRun (jointPhi A) s (jointPhi A c h))=
      (circuit A s * globalOperation A c) * matrix h * (circuit A s * globalOperation A c)ᴴ
    rw [ih]
    change circuit A s * (globalOperation A c * matrix h * (globalOperation A c)ᴴ) * (circuit A s)ᴴ=_
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem nativeRun_nativeState (A : NativeAlphabet Code M) (s : List Code) (τ : Density (Whole M)) :
    matrix (nativeRun (jointPhi A) s (ofDensity τ))=(nativeState A s τ).matrix :=
  nativeRun_circuit A s (ofDensity τ)

def classicalDensity (p : FiniteGPTMediation.ClassicalState M) : Density M where
  matrix := effectMatrix p.weight
  positive := (effectMatrix_positive_iff p.weight).mpr p.nonnegative
  trace_one := by
    change Matrix.trace (Matrix.diagonal (fun m => (p.weight m : ℂ)))=1
    rw [Matrix.trace_diagonal,← Complex.ofReal_sum,p.normalized,Complex.ofReal_one]

def DiagonalMediator (σ : Density M) : Prop := ∀ m n, m ≠ n → σ.matrix m n=0

theorem density_matrix_ext {K : Type*} [Fintype K] (ρ σ : Density K)
    (h : ρ.matrix=σ.matrix) : ρ=σ := by
  cases ρ
  cases σ
  cases h
  rfl

/-- Every ORIGINAL diagonal native density is covered by the full simplex.
The coordinates come from its actual PSD diagonal and ordinary trace. -/
theorem diagonal_density_coverage (σ : Density M) (hσ : DiagonalMediator σ) :
    ∃ p : FiniteGPTMediation.ClassicalState M, classicalDensity p=σ := by
  let p : FiniteGPTMediation.ClassicalState M := {
    weight := fun m => (σ.matrix m m).re
    nonnegative := fun m => (Complex.nonneg_iff.mp (σ.positive.diag_nonneg (i := m))).1
    normalized := by
      have ht := congrArg Complex.re σ.trace_one
      change (∑ m, (σ.matrix m m).re)=1
      simpa only [Matrix.trace,Complex.re_sum,Complex.one_re] using ht }
  refine ⟨p,density_matrix_ext _ _ ?_⟩
  ext m n
  change (Matrix.diagonal (fun m => ((σ.matrix m m).re : ℂ))) m n=σ.matrix m n
  by_cases h : m=n
  · subst n
    rw [Matrix.diagonal_apply_eq]
    exact σ.positive.isHermitian.coe_re_apply_self m
  · rw [Matrix.diagonal_apply_ne _ h,hσ m n h]

theorem initial_embed (ρ : Density Path) (p : FiniteGPTMediation.ClassicalState M) :
    ofDensity (ρ.tensor (classicalDensity p))=embed (fun m => p.weight m • ofDensity ρ) := by
  apply Subtype.ext
  change ρ.matrix ⊗ₖ Matrix.diagonal (fun m => (p.weight m : ℂ))=
    Matrix.blockDiagonal (fun m => p.weight m • ρ.matrix)
  ext ⟨x,m⟩ ⟨y,n⟩
  by_cases h : m=n
  · simp only [Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
      Matrix.blockDiagonal_apply,if_pos h,Matrix.smul_apply,Complex.real_smul]
    exact mul_comm _ _
  · simp only [Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
      Matrix.blockDiagonal_apply,if_neg h,Matrix.smul_apply,Complex.real_smul,mul_zero]

/-- Actual native reduced state for every admitted schedule. Joint CQ
preservation is an INDEPENDENT primitive operation-typing premise, not derived
from locality or hidden in a whole-word output field. -/
theorem actual_reduced_dictionary (A : NativeAlphabet Code M) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (p : FiniteGPTMediation.ClassicalState M) :
    ((nativeState A s (ρ.tensor (classicalDensity p))).marginalRight).matrix=
      matrix (∑ m, blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m) := by
  have hp : BlockPositive (fun m => p.weight m • ofDensity ρ) :=
    fun m => ρ.positive.smul (p.nonnegative m)
  have h := native_word_readout (jointPhi A) declared
    (fun c _ => conjugation_positive (globalOperation A c)) hcq s hs
    (fun m => p.weight m • ofDensity ρ) hp (fun _ => 1)
  rw [nativeReadout_one] at h
  have hr : readout (fun _ : M => 1)
      (blockRun (jointPhi A) s (fun m => p.weight m • ofDensity ρ))=
        ∑ m, blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m := by
    change (∑ m, (1 : ℝ) • blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m)=_
    exact Finset.sum_congr rfl (fun m _ =>
      one_smul ℝ (blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m))
  rw [hr] at h
  have hn : matrix (nativeRun (jointPhi A) s (embed (fun m => p.weight m • ofDensity ρ)))=
      (nativeState A s (ρ.tensor (classicalDensity p))).matrix := by
    rw [← initial_embed ρ p]
    exact nativeRun_nativeState A s (ρ.tensor (classicalDensity p))
  change partialTraceRight
    (matrix (nativeRun (jointPhi A) s (embed (fun m => p.weight m • ofDensity ρ))))=
      matrix (∑ m, blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m) at h
  rw [hn] at h
  exact h

/-- Original native mixed-state output is separable under the full declared
classical primitive condition. All local spectator/word returns are proved
above; initial AB separability and independent diagonal G are explicit. -/
theorem actual_native_separable (A : NativeAlphabet Code M) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix)
    (p : FiniteGPTMediation.ClassicalState M) :
    Classification.SeparableMatrix
      ((nativeState A s (ρ.tensor (classicalDensity p))).marginalRight).matrix := by
  have hconv : ofDensity ρ ∈ convexHull ℝ
      (NormalizedGPTBridge.NormalizedProducts (system Qubit).cone (system Qubit).cone
        (unit Qubit) (unit Qubit) (product Qubit Qubit)) := by
    change ofDensity ρ ∈ convexHull ℝ
      (NormalizedGPTBridge.NormalizedProducts (system Qubit).cone (system Qubit).cone
        (system Qubit).unit (system Qubit).unit (product Qubit Qubit))
    rw [← FiniteGPTOperationalDictionary.separability_dictionary
      (system Qubit) (system Qubit) (product Qubit Qubit)]
    exact (framework_separable_iff (ofDensity ρ)).mpr hρ
  have hnorm := NormalizedGPTBridge.normalized_actual_word
    (system Qubit).cone (system Qubit).cone (unit Qubit) (unit Qubit)
    (product Qubit Qubit) (unit Path) (system Qubit).faithful (system Qubit).faithful
    (fun a b => product_mass a b) (s.map (coreLetter A)) (ofDensity ρ) hconv p
  have hsep : Classification.SeparableMatrix
      (matrix (∑ m, blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m)) := by
    apply (framework_separable_iff _).mp
    rw [FiniteGPTOperationalDictionary.separability_dictionary
      (system Qubit) (system Qubit) (product Qubit Qubit)]
    have hsum := congrArg (fun q : M → Hermitian Path => ∑ m, q m)
      (core_run_dictionary A s (fun n => p.weight n • ofDensity ρ))
    change (∑ m, FiniteGPTMediation.actualRun
      (system Qubit).cone (system Qubit).cone (unit Qubit) (unit Qubit)
      (product Qubit Qubit) (s.map (coreLetter A)) (fun n => p.weight n • ofDensity ρ) m)=
        ∑ m, blockRun (jointPhi A) s (fun n => p.weight n • ofDensity ρ) m at hsum
    have hout := hnorm.2
    rw [hsum] at hout
    exact hout
  rw [actual_reduced_dictionary A declared hcq s hs ρ p]
  exact hsep

theorem entanglement_rejects_classicality (A : NativeAlphabet Code M) (declared : Set Code)
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix)
    (p : FiniteGPTMediation.ClassicalState M)
    (he : ¬ Classification.SeparableMatrix
      ((nativeState A s (ρ.tensor (classicalDensity p))).marginalRight).matrix) :
    ¬ (∀ c ∈ declared, PreservesClassical (jointPhi A c)) := by
  intro hcq
  exact he (actual_native_separable A declared hcq s hs ρ hρ p)

theorem actual_diagonal_native_separable (A : NativeAlphabet Code M) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix)
    (σ : Density M) (hσ : DiagonalMediator σ) :
    Classification.SeparableMatrix ((nativeState A s (ρ.tensor σ)).marginalRight).matrix := by
  obtain ⟨p,hp⟩ := diagonal_density_coverage σ hσ
  rw [← hp]
  exact actual_native_separable A declared hcq s hs ρ hρ p

/-- Framework-matched Ent readout of this SAME original native process. -/
theorem native_gpt_exclusion (A : NativeAlphabet Code M) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi A c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix)
    (σ : Density M) (hσ : DiagonalMediator σ) :
    ¬ FiniteGPTOperationalDictionary.FrameworkEntangled (system Qubit) (system Qubit)
      (system Path) (product Qubit Qubit) (ofDensity ((nativeState A s (ρ.tensor σ)).marginalRight)) := by
  intro he
  exact ((two_qubit_density_entangled_iff _).mp he)
    (actual_diagonal_native_separable A declared hcq s hs ρ hρ σ hσ)

/-- Exact Stage-0 Schur readout on the existing full controlled native family.
The primitive classicality hypothesis is retained, not inferred from Gram. -/
theorem controlled_schur_separable
    (declared : Set Opcode) (hcq : ∀ c ∈ declared, PreservesClassical (jointPhi qubitAlphabet c))
    (s : List Opcode) (hs : ∀ c ∈ s, c ∈ declared)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix)
    (p : FiniteGPTMediation.ClassicalState Qubit) :
    Classification.SeparableMatrix
      (ControlledSchur.schur (processGram s (classicalDensity p)) ρ.matrix) := by
  rw [← native_reduced_return s ρ (classicalDensity p)]
  exact actual_native_separable qubitAlphabet declared hcq s hs ρ hρ p

/-- Accepted entangling phase process is an actual rejection control for the
full diagonal-classical primitive premise, never a proof of quantumness. -/
theorem phase_rejects_classicality (p : FiniteGPTMediation.ClassicalState Qubit) :
    ¬ (∀ c : Opcode, PreservesClassical (jointPhi qubitAlphabet c)) := by
  intro hcq
  have hsep := actual_native_separable qubitAlphabet Set.univ (fun c _ => hcq c)
    phaseSchedule (fun _ _ => Set.mem_univ _) Classification.productInput
    Classification.productInput_separable p
  exact phase_native_entangles (classicalDensity p) hsep

end SixBirdsQGGR.Mediation.NativeGPTProcessApplication

#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.lift_conjugation
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.embed_product_A
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.embed_product_B
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.block_attach_A
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.block_attach_B
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.translated_spectator_A
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.translated_spectator_B
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.globalOperation_A
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.globalOperation_B
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.native_spectator_A
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.native_spectator_B
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.localInteraction_return
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.coreLetter_step
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.core_run_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.nativeRun_circuit
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.nativeRun_nativeState
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.density_matrix_ext
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.diagonal_density_coverage
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.initial_embed
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.actual_reduced_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.actual_native_separable
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.entanglement_rejects_classicality
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.actual_diagonal_native_separable
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.native_gpt_exclusion
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.controlled_schur_separable
#print axioms SixBirdsQGGR.Mediation.NativeGPTProcessApplication.phase_rejects_classicality
end
