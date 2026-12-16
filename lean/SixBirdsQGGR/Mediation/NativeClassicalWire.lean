import Lean.Util.CollectAxioms
import SixBirdsQGGR.Foundation.PartialTrace

/-! P2955 SOURCE ONLY. Actual classical diagonal restriction of a native
complex matrix wire. All finite matter/mediator indices are retained.
Native operations are identified with their classical restriction ONLY when
those very operations preserve CQ support on positive block inputs.
The full Hilbert mediator is not asserted to be a simplex. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker Matrix

namespace SixBirdsQGGR.Mediation.NativeClassicalWire

universe u v w
variable {N : Type u} {M : Type v} [Fintype N] [Fintype M]
  [DecidableEq N] [DecidableEq M]

/-- Off-diagonal mediator blocks vanish, independently of positivity. -/
def CQ (A : CMatrix (N × M) (N × M)) : Prop :=
  ∀ (i j : N) (m n : M), m ≠ n → A (i,m) (j,n)=0

def block (A : CMatrix (N × M) (N × M)) (m : M) : CMatrix N N :=
  A.submatrix (fun i => (i,m)) (fun i => (i,m))

def embedMatrix (p : M → CMatrix N N) : CMatrix (N × M) (N × M) :=
  Matrix.blockDiagonal p

theorem block_embedMatrix (p : M → CMatrix N N) (m : M) :
    block (embedMatrix p) m=p m := by
  ext i j
  exact Matrix.blockDiagonal_apply_eq p i j m

theorem embedMatrix_CQ (p : M → CMatrix N N) : CQ (embedMatrix p) := by
  intro i j m n hmn
  exact Matrix.blockDiagonal_apply_ne p i j hmn

theorem embedMatrix_block (A : CMatrix (N × M) (N × M)) (hA : CQ A) :
    embedMatrix (block A)=A := by
  ext ⟨i,m⟩ ⟨j,n⟩
  by_cases hmn : m=n
  · subst n
    exact Matrix.blockDiagonal_apply_eq (block A) i j m
  · rw [embedMatrix, Matrix.blockDiagonal_apply_ne _ _ _ hmn, hA i j m n hmn]

theorem embedMatrix_injective : Function.Injective (embedMatrix (N := N) (M := M)) := by
  intro p q hpq
  funext m
  exact (block_embedMatrix p m).symm.trans
    ((congrArg (fun A => block A m) hpq).trans (block_embedMatrix q m))

def atomicMatrix (m : M) : CMatrix M M :=
  Matrix.diagonal (fun n => if n=m then 1 else 0)

theorem atomicMatrix_positive (m : M) : (atomicMatrix m).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro n
  by_cases h : n=m
  · simp only [h, if_true, Pi.zero_apply, zero_le_one]
  · simp only [h, if_false, Pi.zero_apply, le_refl]

theorem embedMatrix_atomic_sum (p : M → CMatrix N N) :
    embedMatrix p=∑ m, p m ⊗ₖ atomicMatrix m := by
  ext ⟨i,m⟩ ⟨j,n⟩
  by_cases hmn : m=n
  · subst n
    simp [embedMatrix, Matrix.blockDiagonal_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, atomicMatrix, Matrix.diagonal_apply, mul_ite]
  · simp [embedMatrix, Matrix.blockDiagonal_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, atomicMatrix, Matrix.diagonal_apply, hmn, mul_ite]

theorem embedMatrix_positive_iff (p : M → CMatrix N N) :
    (embedMatrix p).PosSemidef ↔ ∀ m, (p m).PosSemidef := by
  constructor
  · intro hp m
    have h := hp.submatrix (fun i => (i,m))
    change (block (embedMatrix p) m).PosSemidef at h
    rw [block_embedMatrix] at h
    exact h
  · intro hp
    rw [embedMatrix_atomic_sum]
    exact Matrix.posSemidef_sum _ (fun m _ => (hp m).kronecker (atomicMatrix_positive m))

theorem trace_embedMatrix (p : M → CMatrix N N) :
    Matrix.trace (embedMatrix p)=∑ m, Matrix.trace (p m) := by
  change (∑ z : N × M, embedMatrix p z z)=∑ m, ∑ i, p m i i
  simp only [Fintype.sum_prod_type, embedMatrix, Matrix.blockDiagonal_apply_eq]
  exact Finset.sum_comm

theorem partialTraceRight_blocks (A : CMatrix (N × M) (N × M)) :
    partialTraceRight A=∑ m, block A m := by
  ext i j
  simp only [partialTraceRight, Matrix.sum_apply, block, Matrix.submatrix_apply]

theorem partialTraceRight_embedMatrix (p : M → CMatrix N N) :
    partialTraceRight (embedMatrix p)=∑ m, p m := by
  rw [partialTraceRight_blocks]
  apply Finset.sum_congr rfl
  intro m _
  exact block_embedMatrix p m

/-- Physical matrix implementing the original classical effect q. -/
def effectMatrix (q : M → ℝ) : CMatrix M M := Matrix.diagonal (fun m => (q m : ℂ))

theorem effectMatrix_positive_iff (q : M → ℝ) :
    (effectMatrix q).PosSemidef ↔ ∀ m, 0 ≤ q m := by
  rw [effectMatrix, Matrix.posSemidef_diagonal_iff]
  exact forall_congr' (fun _ => Complex.zero_le_real)

theorem effectMatrix_one_sub (q : M → ℝ) :
    effectMatrix (fun m => 1-q m)=1-effectMatrix q := by
  ext m n
  by_cases h : m=n
  · subst n
    simp [effectMatrix, Matrix.diagonal_apply, Matrix.one_apply]
  · simp [effectMatrix, Matrix.diagonal_apply, Matrix.one_apply, h]

theorem effectMatrix_hypercube_iff (q : M → ℝ) :
    (effectMatrix q).PosSemidef ∧ (1-effectMatrix q).PosSemidef ↔
      ∀ m, 0 ≤ q m ∧ q m ≤ 1 := by
  rw [← effectMatrix_one_sub, effectMatrix_positive_iff, effectMatrix_positive_iff]
  constructor
  · rintro ⟨hq,hqc⟩ m
    exact ⟨hq m,sub_nonneg.mp (hqc m)⟩
  · intro hq
    exact ⟨fun m => (hq m).1, fun m => sub_nonneg.mpr (hq m).2⟩

/-- Actual id-tensor-q effect evaluation through matrix multiplication and
ordinary partial trace. This is not a chosen block-coordinate return field. -/
def nativeReadout (q : M → ℝ) (A : CMatrix (N × M) (N × M)) : CMatrix N N :=
  partialTraceRight (((1 : CMatrix N N) ⊗ₖ effectMatrix q) * A)

theorem nativeReadout_blocks (q : M → ℝ) (A : CMatrix (N × M) (N × M)) :
    nativeReadout q A=∑ m, q m • block A m := by
  ext i j
  simp [nativeReadout, partialTraceRight, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, effectMatrix, Matrix.diagonal_apply,
    Matrix.sum_apply, block, Matrix.submatrix_apply, Complex.real_smul, ite_mul, mul_ite]

theorem nativeReadout_embedMatrix (q : M → ℝ) (p : M → CMatrix N N) :
    nativeReadout q (embedMatrix p)=∑ m, q m • p m := by
  rw [nativeReadout_blocks]
  apply Finset.sum_congr rfl
  intro m _
  rw [block_embedMatrix]

theorem nativeReadout_positive (q : M → ℝ) (hq : ∀ m, 0 ≤ q m)
    (A : CMatrix (N × M) (N × M)) (hA : A.PosSemidef) :
    (nativeReadout q A).PosSemidef := by
  rw [nativeReadout_blocks]
  exact Matrix.posSemidef_sum _ (fun m _ =>
    (hA.submatrix (fun i => (i,m))).smul (hq m))

theorem nativeReadout_one (A : CMatrix (N × M) (N × M)) :
    nativeReadout (fun _ => 1) A=partialTraceRight A := by
  rw [nativeReadout_blocks,partialTraceRight_blocks]
  simp only [one_smul]

theorem nativeReadout_zero (A : CMatrix (N × M) (N × M)) :
    nativeReadout (fun _ => 0) A=0 := by
  rw [nativeReadout_blocks]
  simp only [zero_smul,Finset.sum_const_zero]

theorem nativeReadout_trace (q : M → ℝ) (A : CMatrix (N × M) (N × M)) :
    Matrix.trace (nativeReadout q A)=∑ m, q m • Matrix.trace (block A m) := by
  rw [nativeReadout_blocks,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m _
  exact Matrix.trace_smul (q m) (block A m)

/-- Scalar Born evaluation of the actual I tensor diagonal effect returns
the classical functional applied to the actual block masses. -/
theorem native_effect_probability (q : M → ℝ) (A : CMatrix (N × M) (N × M)) :
    (Matrix.trace (((1 : CMatrix N N) ⊗ₖ effectMatrix q) * A)).re=
      ∑ m, q m * (Matrix.trace (block A m)).re := by
  have ht := trace_partialTraceRight (((1 : CMatrix N N) ⊗ₖ effectMatrix q) * A)
  rw [← ht]
  change (Matrix.trace (nativeReadout q A)).re=_
  rw [nativeReadout_trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Complex.smul_re,smul_eq_mul]

/-- Same real Hermitian carrier as P2954, without importing a candidate Source. -/
abbrev Hermitian (K : Type*) := ↥(selfAdjoint.submodule ℝ (CMatrix K K))
def matrix {K : Type*} (h : Hermitian K) : CMatrix K K := h.val

theorem matrix_hermitian {K : Type*} (h : Hermitian K) : (matrix h).IsHermitian :=
  h.property

def embed : (M → Hermitian N) →ₗ[ℝ] Hermitian (N × M) where
  toFun p := ⟨embedMatrix (fun m => matrix (p m)), by
    change (Matrix.blockDiagonal (fun m => matrix (p m)))ᴴ=
      Matrix.blockDiagonal (fun m => matrix (p m))
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext m
    exact matrix_hermitian (p m)⟩
  map_add' p q := by
    apply Subtype.ext
    exact Matrix.blockDiagonal_add (fun m => matrix (p m)) (fun m => matrix (q m))
  map_smul' r p := by
    apply Subtype.ext
    exact Matrix.blockDiagonal_smul r (fun m => matrix (p m))

def extract : Hermitian (N × M) →ₗ[ℝ] (M → Hermitian N) where
  toFun h m := ⟨block (matrix h) m, (matrix_hermitian h).submatrix (fun i => (i,m))⟩
  map_add' h k := by
    funext m
    apply Subtype.ext
    rfl
  map_smul' r h := by
    funext m
    apply Subtype.ext
    rfl

theorem matrix_embed (p : M → Hermitian N) :
    matrix (embed p)=embedMatrix (fun m => matrix (p m)) := rfl

theorem matrix_extract (h : Hermitian (N × M)) (m : M) :
    matrix (extract h m)=block (matrix h) m := rfl

theorem extract_embed (p : M → Hermitian N) : extract (embed p)=p := by
  funext m
  apply Subtype.ext
  exact block_embedMatrix (fun k => matrix (p k)) m

theorem embed_extract (h : Hermitian (N × M)) (hc : CQ (matrix h)) :
    embed (extract h)=h := by
  apply Subtype.ext
  exact embedMatrix_block (matrix h) hc

def BlockPositive (p : M → Hermitian N) : Prop := ∀ m, (matrix (p m)).PosSemidef

theorem embed_positive_iff (p : M → Hermitian N) :
    (matrix (embed p)).PosSemidef ↔ BlockPositive p :=
  embedMatrix_positive_iff (fun m => matrix (p m))

theorem extract_positive (h : Hermitian (N × M)) (hh : (matrix h).PosSemidef) :
    BlockPositive (extract h) := by
  intro m
  exact hh.submatrix (fun i => (i,m))

/-- Ordinary real trace, definitionally the trace unit used by P2954. -/
def unit (K : Type*) [Fintype K] : Hermitian K →ₗ[ℝ] ℝ where
  toFun h := (Matrix.trace (matrix h)).re
  map_add' h k := by
    change (Matrix.trace (matrix h+matrix k)).re=_
    rw [Matrix.trace_add,Complex.add_re]
  map_smul' r h := by
    change (Matrix.trace (r • matrix h)).re=_
    simp only [Matrix.trace_smul,Complex.smul_re,RingHom.id_apply]

theorem unit_embed (p : M → Hermitian N) : unit (N × M) (embed p)=∑ m, unit N (p m) := by
  change (Matrix.trace (embedMatrix (fun m => matrix (p m)))).re=_
  rw [trace_embedMatrix,Complex.re_sum]
  rfl

theorem sum_unit_extract (h : Hermitian (N × M)) :
    (∑ m, unit N (extract h m))=unit (N × M) h := by
  change (∑ m, (Matrix.trace (block (matrix h) m)).re)=(Matrix.trace (matrix h)).re
  have ht := trace_partialTraceRight (matrix h)
  rw [partialTraceRight_blocks,Matrix.trace_sum] at ht
  exact (Complex.re_sum _ _).symm.trans (congrArg Complex.re ht)

def readout (q : M → ℝ) : (M → Hermitian N) →ₗ[ℝ] Hermitian N where
  toFun p := ∑ m, q m • p m
  map_add' p r := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    change (∑ m, q m • (r • p m))=r • ∑ m, q m • p m
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact smul_comm (q m) r (p m)

theorem matrix_readout (q : M → ℝ) (p : M → Hermitian N) :
    matrix (readout q p)=∑ m, q m • matrix (p m) := by
  change (selfAdjoint.submodule ℝ (CMatrix N N)).subtype (∑ m, q m • p m)=_
  simp only [map_sum,map_smul,RingHom.id_apply]
  rfl

theorem readout_native_dictionary (q : M → ℝ) (p : M → Hermitian N) :
    matrix (readout q p)=nativeReadout q (matrix (embed p)) := by
  rw [matrix_readout,matrix_embed,nativeReadout_embedMatrix]

theorem readout_positive (q : M → ℝ) (hq : ∀ m, 0 ≤ q m)
    (p : M → Hermitian N) (hp : BlockPositive p) :
    (matrix (readout q p)).PosSemidef := by
  rw [matrix_readout]
  exact Matrix.posSemidef_sum _ (fun m _ => (hp m).smul (hq m))

/-- Coordinate action is derived by actual embed/native operation/extract.
Without CQ preservation it is a dephased surrogate, NOT that native operation. -/
def translate (Phi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M)) :
    (M → Hermitian N) →ₗ[ℝ] (M → Hermitian N) := extract.comp (Phi.comp embed)

def PreservesPositive (Phi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M)) : Prop :=
  ∀ h, (matrix h).PosSemidef → (matrix (Phi h)).PosSemidef

/-- Constitutive classical-operation condition on ALL physical CQ inputs.
This is a local primitive support law, not SEP/word preservation. -/
def PreservesClassical (Phi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M)) : Prop :=
  ∀ p, BlockPositive p → CQ (matrix (Phi (embed p)))

theorem translated_positive (Phi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (hp : PreservesPositive Phi) (p : M → Hermitian N) (h : BlockPositive p) :
    BlockPositive (translate Phi p) :=
  extract_positive (Phi (embed p)) (hp (embed p) ((embed_positive_iff p).mpr h))

theorem translated_return (Phi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (hc : PreservesClassical Phi) (p : M → Hermitian N) (hp : BlockPositive p) :
    embed (translate Phi p)=Phi (embed p) :=
  embed_extract (Phi (embed p)) (hc p hp)

theorem translated_discard (Phi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (ht : ∀ h, unit (N × M) (Phi h)=unit (N × M) h) (p : M → Hermitian N) :
    (∑ m, unit N (translate Phi p m))=∑ m, unit N (p m) := by
  change (∑ m, unit N (extract (Phi (embed p)) m))=_
  rw [sum_unit_extract,ht,unit_embed]

def conjugation (U : CMatrix (N × M) (N × M)) :
    Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M) where
  toFun h := ⟨U * matrix h * Uᴴ, Matrix.isHermitian_mul_mul_conjTranspose U (matrix_hermitian h)⟩
  map_add' h k := by
    apply Subtype.ext
    change U * (matrix h+matrix k) * Uᴴ=_
    rw [Matrix.mul_add,Matrix.add_mul]
    rfl
  map_smul' r h := by
    apply Subtype.ext
    change U * (r • matrix h) * Uᴴ=_
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl

theorem conjugation_positive (U : CMatrix (N × M) (N × M)) :
    PreservesPositive (conjugation U) := by
  intro h hh
  exact hh.mul_mul_conjTranspose_same U

theorem conjugation_discard (U : CMatrix (N × M) (N × M)) (hU : IsEncoding U)
    (h : Hermitian (N × M)) : unit (N × M) (conjugation U h)=unit (N × M) h :=
  congrArg Complex.re (encoding_trace U hU (matrix h))

def nativeRun {Code : Type w}
    (Phi : Code → Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (word : List Code) (h : Hermitian (N × M)) : Hermitian (N × M) :=
  word.foldl (fun h c => Phi c h) h

def blockRun {Code : Type w}
    (Phi : Code → Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (word : List Code) (p : M → Hermitian N) : M → Hermitian N :=
  word.foldl (fun p c => translate (Phi c) p) p

/-- All declared alphabets and all admitted finite schedules; eligibility is
proved for each ACTUAL scheduled primitive, never inferred from a Gram. -/
theorem native_word_dictionary {Code : Type w}
    (Phi : Code → Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (declared : Set Code)
    (hpos : ∀ c ∈ declared, PreservesPositive (Phi c))
    (hcq : ∀ c ∈ declared, PreservesClassical (Phi c)) :
    ∀ (word : List Code), (∀ c ∈ word, c ∈ declared) →
      ∀ p, BlockPositive p →
        nativeRun Phi word (embed p)=embed (blockRun Phi word p) ∧
        BlockPositive (blockRun Phi word p) := by
  intro word
  induction word with
  | nil => intro _ p hp; exact ⟨rfl,hp⟩
  | cons c word ih =>
    intro hav p hp
    have hc : c ∈ declared := hav c (List.mem_cons_self ..)
    have hw : ∀ d ∈ word, d ∈ declared := fun d hd => hav d (List.mem_cons_of_mem c hd)
    have hp' := translated_positive (Phi c) (hpos c hc) p hp
    have hret := translated_return (Phi c) (hcq c hc) p hp
    change nativeRun Phi word (Phi c (embed p))=
      embed (blockRun Phi word (translate (Phi c) p)) ∧ _
    rw [← hret]
    exact ih hw (translate (Phi c) p) hp'

theorem native_word_readout {Code : Type w}
    (Phi : Code → Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (declared : Set Code)
    (hpos : ∀ c ∈ declared, PreservesPositive (Phi c))
    (hcq : ∀ c ∈ declared, PreservesClassical (Phi c))
    (word : List Code) (hav : ∀ c ∈ word, c ∈ declared)
    (p : M → Hermitian N) (hp : BlockPositive p) (q : M → ℝ) :
    nativeReadout q (matrix (nativeRun Phi word (embed p)))=
      matrix (readout q (blockRun Phi word p)) := by
  rw [(native_word_dictionary Phi declared hpos hcq word hav p hp).1]
  exact (readout_native_dictionary q (blockRun Phi word p)).symm

theorem identity_preservesClassical :
    PreservesClassical (LinearMap.id : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M)) := by
  intro p _
  exact embedMatrix_CQ (fun m => matrix (p m))

/-- No alphabet is replaced: every declared native matrix is quantified,
and classical support preservation is an explicit per-primitive model premise. -/
theorem native_conjugation_word_dictionary {Code : Type w}
    (U : Code → CMatrix (N × M) (N × M)) (declared : Set Code)
    (hcq : ∀ c ∈ declared, PreservesClassical (conjugation (U c)))
    (word : List Code) (hav : ∀ c ∈ word, c ∈ declared)
    (p : M → Hermitian N) (hp : BlockPositive p) :
    nativeRun (fun c => conjugation (U c)) word (embed p)=
      embed (blockRun (fun c => conjugation (U c)) word p) ∧
      BlockPositive (blockRun (fun c => conjugation (U c)) word p) :=
  native_word_dictionary (fun c => conjugation (U c)) declared
    (fun c _ => conjugation_positive (U c)) hcq word hav p hp

theorem native_unitary_translated_discard {Code : Type w}
    (U : Code → CMatrix (N × M) (N × M)) (declared : Set Code)
    (hU : ∀ c ∈ declared, IsEncoding (U c)) (c : Code) (hc : c ∈ declared)
    (p : M → Hermitian N) :
    (∑ m, unit N (translate (conjugation (U c)) p m))=∑ m, unit N (p m) :=
  translated_discard (conjugation (U c)) (conjugation_discard (U c) (hU c hc)) p

end SixBirdsQGGR.Mediation.NativeClassicalWire
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.block_embedMatrix
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embedMatrix_CQ
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embedMatrix_block
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embedMatrix_injective
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.atomicMatrix_positive
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embedMatrix_atomic_sum
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embedMatrix_positive_iff
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.trace_embedMatrix
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.partialTraceRight_blocks
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.partialTraceRight_embedMatrix
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.effectMatrix_positive_iff
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.effectMatrix_one_sub
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.effectMatrix_hypercube_iff
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.nativeReadout_blocks
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.nativeReadout_embedMatrix
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.nativeReadout_positive
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.nativeReadout_one
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.nativeReadout_zero
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.nativeReadout_trace
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.native_effect_probability
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.matrix_hermitian
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.matrix_embed
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.matrix_extract
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.extract_embed
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embed_extract
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.embed_positive_iff
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.extract_positive
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.unit_embed
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.sum_unit_extract
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.matrix_readout
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.readout_native_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.readout_positive
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.translated_positive
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.translated_return
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.translated_discard
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.conjugation_positive
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.conjugation_discard
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.native_word_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.native_word_readout
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.identity_preservesClassical
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.native_conjugation_word_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeClassicalWire.native_unitary_translated_discard
