import SixBirdsQGGR.OperatorAlgebra.BlockCenter

noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.NormalForm

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

abbrev Carrier := Σ a, A a × B a
abbrev Blocks := ∀ a, CMatrix (A a × B a) (A a × B a)

/-- The represented dependent direct sum, with the ordinary complex matrix algebra. -/
def nativeHom : Blocks A B →ₐ[ℂ] CMatrix (Carrier A B) (Carrier A B) where
  toRingHom := Matrix.blockDiagonal'RingHom (fun a => A a × B a) ℂ
  commutes' z := by
    change Matrix.blockDiagonal' ((algebraMap ℂ (Blocks A B)) z)=
      (algebraMap ℂ (CMatrix (Carrier A B) (Carrier A B))) z
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one]

theorem nativeHom_apply (M : Blocks A B) : nativeHom A B M=Matrix.blockDiagonal' M := rfl

theorem nativeHom_injective : Function.Injective (nativeHom A B) :=
  Matrix.blockDiagonal'_injective

theorem mem_native_range (M : CMatrix (Carrier A B) (Carrier A B)) :
    M ∈ (nativeHom A B).range ↔ Strictness.BlockDiagonal Sigma.fst M := by
  constructor
  · rintro ⟨N,rfl⟩ ⟨a,i⟩ ⟨b,j⟩ h
    exact Matrix.blockDiagonal'_apply_ne N i j h
  · intro hM
    refine ⟨fun a => M.submatrix (fun i : A a × B a => ⟨a,i⟩) (fun i : A a × B a => ⟨a,i⟩), ?_⟩
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : a=b
    · subst b
      simp [nativeHom_apply]
    · change Matrix.blockDiagonal' (fun c => M.submatrix (fun k : A c × B c => ⟨c,k⟩) (fun k : A c × B c => ⟨c,k⟩)) (⟨a,i⟩ : Carrier A B) ⟨b,j⟩=M ⟨a,i⟩ ⟨b,j⟩
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact (hM _ _ h).symm

theorem native_range_eq_blockAlgebra :
    (nativeHom A B).range=BlockCenter.blockAlgebra (Sigma.fst : Carrier A B → α) := by
  ext M
  exact mem_native_range A B M

def leftBlocks : (∀ a, CMatrix (A a) (A a)) →ₐ[ℂ] Blocks A B where
  toFun O a := O a ⊗ₖ (1 : CMatrix (B a) (B a))
  map_zero' := by funext a; exact Matrix.zero_kronecker _
  map_one' := by funext a; exact Matrix.one_kronecker_one
  map_add' O P := by funext a; exact Matrix.add_kronecker _ _ _
  map_mul' O P := by
    funext a
    change (O a*P a) ⊗ₖ (1 : CMatrix (B a) (B a))=(O a ⊗ₖ 1)*(P a ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' z := by
    funext a
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]

def rightBlocks : (∀ a, CMatrix (B a) (B a)) →ₐ[ℂ] Blocks A B where
  toFun O a := (1 : CMatrix (A a) (A a)) ⊗ₖ O a
  map_zero' := by funext a; exact Matrix.kronecker_zero _
  map_one' := by funext a; exact Matrix.one_kronecker_one
  map_add' O P := by funext a; exact Matrix.kronecker_add _ _ _
  map_mul' O P := by
    funext a
    change (1 : CMatrix (A a) (A a)) ⊗ₖ (O a*P a)=(1 ⊗ₖ O a)*(1 ⊗ₖ P a)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' z := by
    funext a
    simp [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul]

def leftHom := (nativeHom A B).comp (leftBlocks A B)
def rightHom := (nativeHom A B).comp (rightBlocks A B)
def leftAlgebra := (leftHom A B).range
def rightAlgebra := (rightHom A B).range

theorem leftHom_apply (O : ∀ a, CMatrix (A a) (A a)) :
    leftHom A B O=Matrix.blockDiagonal' (fun a => O a ⊗ₖ (1 : CMatrix (B a) (B a))) := rfl

theorem rightHom_apply (O : ∀ a, CMatrix (B a) (B a)) :
    rightHom A B O=Matrix.blockDiagonal' (fun a => (1 : CMatrix (A a) (A a)) ⊗ₖ O a) := rfl

theorem left_mem_native : leftAlgebra A B ≤ (nativeHom A B).range := by
  rintro M ⟨O,rfl⟩
  exact ⟨leftBlocks A B O,rfl⟩

theorem right_mem_native : rightAlgebra A B ≤ (nativeHom A B).range := by
  rintro M ⟨O,rfl⟩
  exact ⟨rightBlocks A B O,rfl⟩

theorem leftHom_entry (O : ∀ a, CMatrix (A a) (A a)) (a : α) (x x' : A a) (y y' : B a) :
    leftHom A B O ⟨a,(x,y)⟩ ⟨a,(x',y')⟩=if y=y' then O a x x' else 0 := by
  rw [leftHom_apply, Matrix.blockDiagonal'_apply_eq]
  by_cases h : y=y' <;> simp [h]

theorem rightHom_entry (O : ∀ a, CMatrix (B a) (B a)) (a : α) (x x' : A a) (y y' : B a) :
    rightHom A B O ⟨a,(x,y)⟩ ⟨a,(x',y')⟩=if x=x' then O a y y' else 0 := by
  rw [rightHom_apply, Matrix.blockDiagonal'_apply_eq]
  by_cases h : x=x' <;> simp [h]

theorem leftHom_injective [∀ a, Nonempty (B a)] : Function.Injective (leftHom A B) := by
  intro O P h
  funext a x x'
  let y : B a := Classical.choice inferInstance
  have he := congrArg (fun M : CMatrix (Carrier A B) (Carrier A B) => M ⟨a,(x,y)⟩ ⟨a,(x',y)⟩) h
  simpa only [leftHom_entry, if_true] using he

theorem rightHom_injective [∀ a, Nonempty (A a)] : Function.Injective (rightHom A B) := by
  intro O P h
  funext a y y'
  let x : A a := Classical.choice inferInstance
  have he := congrArg (fun M : CMatrix (Carrier A B) (Carrier A B) => M ⟨a,(x,y)⟩ ⟨a,(x,y')⟩) h
  simpa only [rightHom_entry, if_true] using he

theorem left_right_commute (O : ∀ a, CMatrix (A a) (A a)) (P : ∀ a, CMatrix (B a) (B a)) :
    leftHom A B O*rightHom A B P=rightHom A B P*leftHom A B O := by
  rw [leftHom_apply, rightHom_apply, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext a
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end SixBirdsQGGR.NormalForm
