import SixBirdsQGGR.Join.Strictness

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.BlockCenter

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

/-- The full algebra of matrices preserving the supplied orthogonal sectors. -/
def blockAlgebra (labels : ι → X) : Subalgebra ℂ (CMatrix ι ι) where
  carrier := {M | Strictness.BlockDiagonal labels M}
  zero_mem' := by intro i j _; rfl
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne (fun e => h (congrArg labels e))
  add_mem' := by
    intro A B hA hB i j h
    change A i j+B i j=0
    rw [hA i j h, hB i j h, add_zero]
  mul_mem' := by
    intro A B hA hB i j h
    change ∑ k, A i k*B k j=0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : labels i=labels k
    · rw [hB k j (fun hkj => h (hik.trans hkj)), mul_zero]
    · rw [hA i k hik, zero_mul]
  algebraMap_mem' := by
    intro z i j h
    have hij : i ≠ j := fun e => h (congrArg labels e)
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, hij]

theorem single_mem (labels : ι → X) (i j : ι) (hij : labels i=labels j) :
    Matrix.single i j (1 : ℂ) ∈ blockAlgebra labels := by
  intro p q hpq
  by_cases hp : p=i <;> by_cases hq : q=j <;> simp_all [Matrix.single_apply, eq_comm]

/-- Actual center membership, tested against every element of the block algebra. -/
theorem mem_center_iff (labels : ι → X) (M : blockAlgebra labels) :
    M ∈ Subalgebra.center ℂ (blockAlgebra labels) ↔
      (∀ i j, i ≠ j → (M : CMatrix ι ι) i j=0) ∧
        (∀ i j, labels i=labels j → (M : CMatrix ι ι) i i=(M : CMatrix ι ι) j j) := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hc
    constructor
    · intro i j hij
      have he := congrArg (fun B : blockAlgebra labels => (B : CMatrix ι ι) i j)
        (hc ⟨Matrix.single i i 1, single_mem labels i i rfl⟩)
      simpa [Matrix.mul_apply, Matrix.single_apply, hij, Ne.symm hij] using he
    · intro i j hl
      have he := congrArg (fun B : blockAlgebra labels => (B : CMatrix ι ι) i j)
        (hc ⟨Matrix.single i j 1, single_mem labels i j hl⟩)
      simpa [Matrix.mul_apply, Matrix.single_apply] using he.symm
  · rintro ⟨hd, hs⟩ B
    have hm : (M : CMatrix ι ι)=Matrix.diagonal (fun i => (M : CMatrix ι ι) i i) := by
      ext i j
      by_cases h : i=j
      · subst j; simp
      · simp [Matrix.diagonal_apply, h, hd i j h]
    apply Subtype.ext
    change (B : CMatrix ι ι)*(M : CMatrix ι ι)=(M : CMatrix ι ι)*(B : CMatrix ι ι)
    rw [hm]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : labels i=labels j
    · rw [hs i j h, mul_comm]
    · rw [B.property i j h]; simp

abbrev Center (labels : ι → X) := Subalgebra.center ℂ (blockAlgebra labels)

def scalarMatrix (labels : ι → X) (f : Set.range labels → ℂ) : CMatrix ι ι :=
  Matrix.diagonal (fun i => f ⟨labels i, ⟨i,rfl⟩⟩)

theorem scalarMatrix_mem (labels : ι → X) (f : Set.range labels → ℂ) :
    scalarMatrix labels f ∈ blockAlgebra labels := by
  intro i j h
  exact Matrix.diagonal_apply_ne _ (fun e => h (congrArg labels e))

theorem scalarMatrix_central (labels : ι → X) (f : Set.range labels → ℂ) :
    (⟨scalarMatrix labels f, scalarMatrix_mem labels f⟩ : blockAlgebra labels) ∈ Center labels := by
  apply (mem_center_iff labels _).mpr
  constructor
  · intro i j h
    exact Matrix.diagonal_apply_ne _ h
  · intro i j h
    simp only [scalarMatrix, Matrix.diagonal_apply_eq]
    exact congrArg f (Subtype.ext h)

def scalarMap (labels : ι → X) : (Set.range labels → ℂ) →ₗ[ℂ] Center labels where
  toFun f := ⟨⟨scalarMatrix labels f, scalarMatrix_mem labels f⟩, scalarMatrix_central labels f⟩
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    simp [scalarMatrix, Matrix.diagonal_apply, Pi.add_apply]
  map_smul' z f := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    simp [scalarMatrix, Matrix.diagonal_apply, Pi.smul_apply]

theorem scalarMap_injective (labels : ι → X) : Function.Injective (scalarMap labels) := by
  intro f g h
  funext a
  rcases a.property with ⟨i, hi⟩
  have he := congrArg (fun M : Center labels => ((M : blockAlgebra labels) : CMatrix ι ι) i i) h
  simpa [scalarMap, scalarMatrix, hi] using he

def representative (labels : ι → X) (a : Set.range labels) : ι := Classical.choose a.property

theorem representative_label (labels : ι → X) (a : Set.range labels) :
    labels (representative labels a)=a.val := Classical.choose_spec a.property

theorem scalarMap_surjective (labels : ι → X) : Function.Surjective (scalarMap labels) := by
  intro M
  let A : CMatrix ι ι := ((M : blockAlgebra labels) : CMatrix ι ι)
  let f : Set.range labels → ℂ := fun a => A (representative labels a) (representative labels a)
  refine ⟨f, ?_⟩
  have hc := (mem_center_iff labels (M : blockAlgebra labels)).mp M.property
  apply Subtype.ext; apply Subtype.ext
  ext i j
  change scalarMatrix labels f i j=A i j
  by_cases h : i=j
  · subst j
    simp only [scalarMatrix, Matrix.diagonal_apply_eq]
    exact hc.2 _ i (representative_label labels _)
  · rw [scalarMatrix, Matrix.diagonal_apply_ne _ h]
    exact (hc.1 i j h).symm

/-- The number of occupied sectors, including the empty-carrier case. -/
theorem finrank_center (labels : ι → X) :
    Module.finrank ℂ (Center labels)=Nat.card (Set.range labels) := by
  classical
  letI : Fintype (Set.range labels) := Fintype.ofFinite _
  let e := LinearEquiv.ofBijective (scalarMap labels)
    ⟨scalarMap_injective labels, scalarMap_surjective labels⟩
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem nontrivial_center_iff_two_sectors (labels : ι → X) :
    1 < Module.finrank ℂ (Center labels) ↔ ∃ i j, labels i ≠ labels j := by
  classical
  letI : Fintype (Set.range labels) := Fintype.ofFinite _
  rw [finrank_center, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
  constructor
  · rintro ⟨⟨_,i, rfl⟩, ⟨_,j,rfl⟩, h⟩
    exact ⟨i,j, fun e => h (Subtype.ext e)⟩
  · rintro ⟨i,j,h⟩
    exact ⟨⟨labels i,⟨i,rfl⟩⟩, ⟨labels j,⟨j,rfl⟩⟩, fun e => h (congrArg Subtype.val e)⟩

theorem nontrivial_center_iff_strict_observable (labels : ι → X) :
    1 < Module.finrank ℂ (Center labels) ↔
      ∃ H : CMatrix ι ι, H.IsHermitian ∧ ¬ Strictness.Factors labels H := by
  rw [nontrivial_center_iff_two_sectors, Strictness.strict_expectation_exists_iff_two_sectors]

end SixBirdsQGGR.BlockCenter
