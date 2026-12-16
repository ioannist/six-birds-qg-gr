import SixBirdsQGGR.Codes.RecoveryGram
import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! Construct the physical left sector embedding from arbitrary strong
left recovery. The support and its dimension come from the actual encoder. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, Nonempty (A a)]

abbrev RecoverySupport (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :=
  PositiveGramFactor.Support (sectorGram W a) (sectorGram_positive W a)

abbrev RecoveryLeft (W : CMatrix (P × Q) (OAQEC.Logical A B)) := Σ a, A a × RecoverySupport W a

def recoveryFactor (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :
    CMatrix (RecoverySupport W a) (B a × Q) :=
  PositiveGramFactor.factor (sectorGram W a) (sectorGram_positive W a)

def recoveryModel (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (RecoveryLeft W) (Reference A B Q) :=
  Matrix.blockDiagonal' (fun a => (1 : CMatrix (A a) (A a)) ⊗ₖ recoveryFactor W a)

def recoveryRightInverse (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (Reference A B Q) (RecoveryLeft W) :=
  Matrix.blockDiagonal' (fun a => (1 : CMatrix (A a) (A a)) ⊗ₖ
    PositiveGramFactor.rightInverse (sectorGram W a) (sectorGram_positive W a))

theorem recoveryModel_gram (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    (recoveryModel W)ᴴ*recoveryModel W=(referenceMap W)ᴴ*referenceMap W := by
  rw [← referenceGram,referenceGram_normal W h]
  simp only [recoveryModel,Matrix.blockDiagonal'_conjTranspose,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.blockDiagonal'_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    recoveryFactor,PositiveGramFactor.factor_gram]

theorem recoveryModel_rightInverse (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    recoveryModel W * recoveryRightInverse W=1 := by
  simp only [recoveryModel,recoveryRightInverse,← Matrix.blockDiagonal'_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,recoveryFactor,
    PositiveGramFactor.factor_rightInverse,Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

/-- Explicit physical embedding; no isometry or sector allocation is supplied. -/
def recoveryEmbedding (W : CMatrix (P × Q) (OAQEC.Logical A B)) : CMatrix P (RecoveryLeft W) :=
  referenceMap W * recoveryRightInverse W

theorem recoveryEmbedding_isometry (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (h : LeftAlgebra W) : IsEncoding (recoveryEmbedding W) :=
  (GramExtraction.isometry_of_sameGram (referenceMap W) (recoveryModel W)
    (recoveryRightInverse W) (recoveryModel_gram W h).symm (recoveryModel_rightInverse W)).1

theorem recoveryEmbedding_reconstruct (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (h : LeftAlgebra W) : referenceMap W=recoveryEmbedding W * recoveryModel W :=
  (GramExtraction.isometry_of_sameGram (referenceMap W) (recoveryModel W)
    (recoveryRightInverse W) (recoveryModel_gram W h).symm (recoveryModel_rightInverse W)).2

/-- Quantitative allocation in the original physical left carrier, including
unused ambient dimensions. Empty support sectors contribute zero. -/
theorem recovery_capacity (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    ∑ a, Fintype.card (A a)*Fintype.card (RecoverySupport W a) ≤ Fintype.card P := by
  simpa only [RecoveryLeft,Fintype.card_sigma,Fintype.card_prod] using
    encoding_card_le (recoveryEmbedding W) (recoveryEmbedding_isometry W h)

theorem recovery_capacity_rank (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    ∑ a, Fintype.card (A a)*(sectorGram W a).rank ≤ Fintype.card P := by
  have hc := recovery_capacity W h
  simpa only [RecoverySupport,PositiveGramFactor.support_card_eq_rank] using hc

/-- Encoder entries, with the logical left index copied into the derived
physical sector and the opposite logical index retained in the factor. -/
theorem recovery_entry (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (p : P) (q : Q) (a : S) (i : A a) (j : B a) :
    W (p,q) ⟨a,(i,j)⟩=∑ e, recoveryEmbedding W p ⟨a,(i,e)⟩*recoveryFactor W a e (j,q) := by
  have he := congrArg (fun M : CMatrix P (Reference A B Q) => M p ⟨a,(i,(j,q))⟩)
    (recoveryEmbedding_reconstruct W h)
  simpa [referenceMap,recoveryModel,Matrix.mul_apply,Fintype.sum_sigma,
    Fintype.sum_prod_type,Matrix.blockDiagonal'_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,mul_ite,ite_mul,eq_comm] using he

/-- The reshaped factor is an actual isometry from each opposite logical
factor into positive support times the original opposite physical carrier. -/
theorem recoveryFactor_normalized (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hW : IsEncoding W) (a : S) :
    IsEncoding (fun z : RecoverySupport W a × Q => fun j : B a => recoveryFactor W a z.1 (j,z.2)) := by
  ext j l
  have he := congrArg (fun M : CMatrix (B a) (B a) => M j l) (sectorGram_marginal W hW a)
  have hg := PositiveGramFactor.factor_gram (sectorGram W a) (sectorGram_positive W a)
  change partialTraceRight (sectorGram W a) j l=_ at he
  rw [← hg] at he
  change (∑ z : RecoverySupport W a × Q,
    star (recoveryFactor W a z.1 (j,z.2))*recoveryFactor W a z.1 (l,z.2))=_
  simp only [partialTraceRight,Matrix.mul_apply,Matrix.conjTranspose_apply] at he
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact he

end SixBirdsQGGR.AbstractRecovery
