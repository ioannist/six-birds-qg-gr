import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Mediation.Classification

/-! P2290 UNEXECUTED SOURCE. Original fixed M, no extra quantum register.
Finite four paths; local nondemolition AG/BG branch words. Every gate has an
intrinsic spectator-identity tensor expression. General return certificates
are finite matrix factorizations; the accompanying examples construct them.
No Tier3, comparator, valid-dilation or desired output is a record field.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.FixedMediatorWords

universe u
abbrev Qubit := Fin 2
abbrev Path := Qubit × Qubit
abbrev Whole (M : Type u) := Path × M
variable {M : Type u} [Fintype M] [DecidableEq M]

def agLayout : Whole M ≃ Qubit × (Qubit × M) where
  toFun i := (i.1.2,(i.1.1,i.2))
  invFun i := ((i.2.1,i.1),i.2.2)
  left_inv := by rintro ⟨⟨a,b⟩,m⟩; rfl
  right_inv := by rintro ⟨b,a,m⟩; rfl

def bgLayout : Whole M ≃ Qubit × (Qubit × M) where
  toFun i := (i.1.1,(i.1.2,i.2))
  invFun i := ((i.1,i.2.1),i.2.2)
  left_inv := by rintro ⟨⟨a,b⟩,m⟩; rfl
  right_inv := by rintro ⟨a,b,m⟩; rfl

def agGate (W : Qubit → CMatrix M M) : CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ ControlledSchur.controlled W).submatrix agLayout agLayout

def bgGate (V : Qubit → CMatrix M M) : CMatrix (Whole M) (Whole M) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ ControlledSchur.controlled V).submatrix bgLayout bgLayout

theorem ag_dictionary (W : Qubit → CMatrix M M) :
    agGate W = ControlledSchur.controlled (fun x : Path => W x.1) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [agGate, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ControlledSchur.controlled, Prod.mk.injEq, hac, hbd]

theorem bg_dictionary (V : Qubit → CMatrix M M) :
    bgGate V = ControlledSchur.controlled (fun x : Path => V x.2) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [bgGate, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ControlledSchur.controlled, Prod.mk.injEq, hac, hbd]

theorem encoding_mul (V W : CMatrix M M) (hV : IsEncoding V) (hW : IsEncoding W) :
    IsEncoding (V*W) := by
  change (V*W)ᴴ*(V*W)=1
  rw [Matrix.conjTranspose_mul]
  calc
    Wᴴ*Vᴴ*(V*W) = Wᴴ*(Vᴴ*V)*W := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [show Vᴴ*V=1 from hV, Matrix.mul_one]; exact hW

theorem encoding_adjoint (V : CMatrix M M) (hV : IsEncoding V) : IsEncoding Vᴴ := by
  change Vᴴᴴ*Vᴴ=1
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp hV

/-- Primitive local controls; no proof of a desired composite is included. -/
inductive Letter (M : Type u) where
  | ag (W : Qubit → CMatrix M M)
  | bg (V : Qubit → CMatrix M M)

def branch : Letter M → Path → CMatrix M M
  | .ag W, x => W x.1
  | .bg V, x => V x.2

def gate : Letter M → CMatrix (Whole M) (Whole M)
  | .ag W => agGate W
  | .bg V => bgGate V

def LegalLetter : Letter M → Prop
  | .ag W => ∀ a, IsEncoding (W a)
  | .bg V => ∀ b, IsEncoding (V b)

def LegalWord (w : List (Letter M)) : Prop := ∀ l ∈ w, LegalLetter l

theorem gate_dictionary (l : Letter M) : gate l = ControlledSchur.controlled (branch l) := by
  cases l with
  | ag W => exact ag_dictionary W
  | bg V => exact bg_dictionary V

theorem gate_local (l : Letter M) :
    (∃ T : CMatrix (Qubit × M) (Qubit × M),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ∨
    (∃ T : CMatrix (Qubit × M) (Qubit × M),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) := by
  cases l with
  | ag W => exact Or.inl ⟨ControlledSchur.controlled W,rfl⟩
  | bg V => exact Or.inr ⟨ControlledSchur.controlled V,rfl⟩

theorem branch_valid (l : Letter M) (h : LegalLetter l) (x : Path) :
    IsEncoding (branch l x) := by
  cases l with
  | ag W => exact h x.1
  | bg V => exact h x.2

theorem gate_valid (l : Letter M) (h : LegalLetter l) : IsEncoding (gate l) := by
  rw [gate_dictionary]
  exact ControlledSchur.controlled_isometry _ (branch_valid l h)

/-- Lists are chronological: the first gate is the rightmost matrix factor. -/
noncomputable def wordBranch : List (Letter M) → Path → CMatrix M M
  | [], _ => 1
  | l::ls, x => wordBranch ls x * branch l x

noncomputable def wordMatrix : List (Letter M) → CMatrix (Whole M) (Whole M)
  | [] => 1
  | l::ls => wordMatrix ls * gate l

theorem word_dictionary (w : List (Letter M)) :
    wordMatrix w = ControlledSchur.controlled (wordBranch w) := by
  induction w with
  | nil => exact ControlledSchur.controlled_one.symm
  | cons l ls ih =>
    rw [wordMatrix, ih, gate_dictionary, ControlledSchur.controlled_mul]
    rfl

theorem word_branch_valid : ∀ (w : List (Letter M)), LegalWord w →
    ∀ x, IsEncoding (wordBranch w x) := by
  intro w
  induction w with
  | nil =>
    intro _ x
    change (1 : CMatrix M M)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  | cons l ls ih =>
    intro hw x
    exact encoding_mul _ _ (ih (fun q hq => hw q (List.mem_cons_of_mem l hq)) x)
      (branch_valid l (hw l (List.mem_cons_self)) x)

/-- Actual successive physical encodings, including the empty word. -/
noncomputable def runDensity : (w : List (Letter M)) → LegalWord w → Density (Whole M) → Density (Whole M)
  | [], _, ρ => ρ
  | l::ls, hw, ρ =>
    runDensity ls (fun q hq => hw q (List.mem_cons_of_mem l hq))
      (ρ.encode (gate l) (gate_valid l (hw l List.mem_cons_self)))

theorem run_matrix : ∀ (w : List (Letter M)) (hw : LegalWord w) (ρ : Density (Whole M)),
    (runDensity w hw ρ).matrix = wordMatrix w * ρ.matrix * (wordMatrix w)ᴴ := by
  intro w
  induction w with
  | nil =>
    intro hw ρ
    change ρ.matrix = (1 : CMatrix (Whole M) (Whole M)) * ρ.matrix *
      (1 : CMatrix (Whole M) (Whole M))ᴴ
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | cons l ls ih =>
    intro hw ρ
    change (runDensity ls (fun q hq => hw q (List.mem_cons_of_mem l hq))
      (ρ.encode (gate l) (gate_valid l (hw l List.mem_cons_self)))).matrix =
        (wordMatrix ls * gate l) * ρ.matrix * (wordMatrix ls * gate l)ᴴ
    rw [ih]
    change wordMatrix ls * (gate l * ρ.matrix * (gate l)ᴴ) * (wordMatrix ls)ᴴ =
      (wordMatrix ls * gate l) * ρ.matrix * (wordMatrix ls * gate l)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

def evolved (w : List (Letter M)) (R : CMatrix Path Path) (S : CMatrix M M) :=
  wordMatrix w * (R ⊗ₖ S) * (wordMatrix w)ᴴ

theorem full_return (w : List (Letter M)) (R : CMatrix Path Path) (S : CMatrix M M) :
    evolved w R S = ControlledSchur.controlled (wordBranch w) * (R ⊗ₖ S) *
      (ControlledSchur.controlled (wordBranch w))ᴴ := by rw [evolved,word_dictionary]

theorem schur_return (w : List (Letter M)) (R : CMatrix Path Path) (S : CMatrix M M) :
    partialTraceRight (evolved w R S) =
      ControlledSchur.schur (ControlledSchur.gram S (wordBranch w)) R := by
  rw [full_return]
  exact ControlledSchur.partial_trace_schur _ _ _

theorem native_return (w : List (Letter M)) (hw : LegalWord w)
    (ρ : Density Path) (σ : Density M) :
    ((runDensity w hw (ρ.tensor σ)).marginalRight).matrix =
      (ControlledSchur.dilationDensity σ (wordBranch w) (word_branch_valid w hw) ρ).matrix := by
  change partialTraceRight (runDensity w hw (ρ.tensor σ)).matrix = _
  rw [run_matrix,word_dictionary]
  rfl

def pathBlock (T : CMatrix (Whole M) (Whole M)) (x : Path) : CMatrix M M :=
  T.submatrix (fun m => (x,m)) (fun m => (x,m))

theorem path_block_return (w : List (Letter M)) (R : CMatrix Path Path)
    (S : CMatrix M M) (x : Path) :
    pathBlock (evolved w R S) x = R x x •
      (wordBranch w x * S * (wordBranch w x)ᴴ) := by
  ext m n
  change evolved w R S (x,m) (x,n) = _
  rw [full_return,ControlledSchur.controlled_conjugation_entry]
  rfl

def pathDensity (x : Path) : Density Path :=
  Density.pure (fun y => if y=x then 1 else 0) (by simp [ite_mul,mul_ite])

def conditional (w : List (Letter M)) (hw : LegalWord w) (σ : Density M) (x : Path) :
    Density M := σ.encode (wordBranch w x) (word_branch_valid w hw x)

theorem conditional_return (w : List (Letter M)) (hw : LegalWord w)
    (σ : Density M) (x : Path) :
    pathBlock (runDensity w hw ((pathDensity x).tensor σ)).matrix x =
      (conditional w hw σ x).matrix := by
  rw [run_matrix]
  change pathBlock (evolved w (pathDensity x).matrix σ.matrix) x = _
  rw [path_block_return]
  change ((if x = x then (1 : ℂ) else 0) * star (if x = x then (1 : ℂ) else 0)) •
    (wordBranch w x * σ.matrix * (wordBranch w x)ᴴ) =
      wordBranch w x * σ.matrix * (wordBranch w x)ᴴ
  simp only [if_pos rfl, ite_true, star_one, one_mul, one_smul]

theorem same_table_conditional (w : List (Letter M)) (hw : LegalWord w)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hword : wordBranch w = U) (σ : Density M) (x : Path) :
    (conditional w hw σ x).matrix = (σ.encode (U x) (hU x)).matrix := by
  change wordBranch w x * σ.matrix * (wordBranch w x)ᴴ = _
  rw [hword]
  rfl

/-- Same original effects, with no lifting, compression or access enlargement. -/
theorem same_table_born (w : List (Letter M)) (hw : LegalWord w)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hword : wordBranch w = U) (σ : Density M) (x : Path) (E : CMatrix M M) :
    Classification.born (conditional w hw σ x) E =
      Classification.born (σ.encode (U x) (hU x)) E := by
  exact congrArg (fun S : CMatrix M M => (Matrix.trace (E*S)).re)
    (same_table_conditional w hw U hU hword σ x)

theorem same_original_POVM {O : Type*} [Fintype O]
    (w : List (Letter M)) (hw : LegalWord w)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hword : wordBranch w = U) (σ : Density M)
    (E : O → CMatrix M M) (hE : Classification.LegalPOVM E) :
    Classification.LegalPOVM E ∧ ∀ x o,
      Classification.born (conditional w hw σ x) (E o) =
      Classification.born (σ.encode (U x) (hU x)) (E o) :=
  ⟨hE,fun x o => same_table_born w hw U hU hword σ x (E o)⟩

theorem original_product_preparation (α β : Density Qubit) (σ : Density M) :
    Classification.SeparableMatrix (α.tensor β).matrix ∧
    ((α.tensor β).tensor σ).matrix = (α.tensor β).matrix ⊗ₖ σ.matrix :=
  ⟨Classification.product_density_separable α β,rfl⟩

/-- Exact criterion for TWO nondemolition letters, not for all local words. -/
def RectangleCriterion (U : Path → CMatrix M M) : Prop :=
  ∀ a b, U (a,b) = U (0,b) * (U (0,0))ᴴ * U (a,0)

def TwoStepFactors (U : Path → CMatrix M M) : Prop :=
  ∃ (W V : Qubit → CMatrix M M), (∀ a, IsEncoding (W a)) ∧
    (∀ b, IsEncoding (V b)) ∧ ∀ a b, U (a,b) = V b * W a

theorem two_step_iff_rectangle (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : TwoStepFactors U ↔ RectangleCriterion U := by
  constructor
  · rintro ⟨W,V,hW,hV,hfactor⟩ a b
    rw [hfactor a b,hfactor 0 b,hfactor 0 0,hfactor a 0,Matrix.conjTranspose_mul]
    have hWr : W 0 * (W 0)ᴴ = 1 := mul_eq_one_comm.mp (hW 0)
    have hVl : (V 0)ᴴ * V 0 = 1 := hV 0
    calc
      V b * W a = V b * (W 0 * (W 0)ᴴ) * ((V 0)ᴴ * V 0) * W a := by
        rw [hWr,hVl]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro hrect
    refine ⟨(fun a => U (a,0)),(fun b => U (0,b)*(U (0,0))ᴴ),
      (fun a => hU (a,0)),?_,?_⟩
    · intro b
      exact encoding_mul _ _ (hU (0,b)) (encoding_adjoint _ (hU (0,0)))
    · exact hrect

theorem factors_give_fixed_M (U : Path → CMatrix M M)
    (W V : Qubit → CMatrix M M) (hf : ∀ a b, U (a,b)=V b*W a) :
    wordBranch [Letter.ag W,Letter.bg V] = U := by
  funext x
  rcases x with ⟨a,b⟩
  simpa [wordBranch,branch] using (hf a b).symm

end SixBirdsQGGR.Mediation.FixedMediatorWords
end

#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.gate_local
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.word_dictionary
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.word_branch_valid
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.run_matrix
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.full_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.schur_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.native_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.same_original_POVM
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.two_step_iff_rectangle
