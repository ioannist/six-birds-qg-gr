import SixBirdsQGGR.Verdict.Positive.Blind

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis
open FixedMediatorWords hiding Qubit

variable {ι : Type}

def orderLab (b : Bool) : Whole ι ≃ Bit × (Bit × ι) :=
  if b then bgLayout else agLayout

/-- Site b acts on only its matter bit and the mediator. -/
def site (b : Bool) (U : Mat (Bit × ι)) : Mat (Whole ι) :=
  ((1 : Mat Bit) ⊗ₖ U).submatrix (orderLab b) (orderLab b)

theorem site_inj (b : Bool) : Function.Injective (site (ι := ι) b) := by
  intro U V h
  ext i j
  have he := congrFun (congrFun h ((orderLab b).symm (0,i))) ((orderLab b).symm (0,j))
  simpa [site] using he

theorem site_add (b : Bool) (U V : Mat (Bit × ι)) :
    site b (U+V) = site b U + site b V := by
  ext i j; simp [site, mul_add]

theorem site_zero (b : Bool) : site b (0 : Mat (Bit × ι)) = 0 := by
  ext i j; simp [site]

theorem site_smul (b : Bool) (z : ℂ) (U : Mat (Bit × ι)) :
    site b (z • U) = z • site b U := by
  ext i j; simp [site]; ring

theorem site_adj (b : Bool) (U : Mat (Bit × ι)) :
    site b Uᴴ = (site b U)ᴴ := by
  rw [site, site, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem site_one [DecidableEq ι] (b : Bool) : site b (1 : Mat (Bit × ι)) = 1 := by
  rw [site, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem site_mul [Fintype ι] (b : Bool) (U V : Mat (Bit × ι)) :
    site b (U*V) = site b U * site b V := by
  rw [site, site, site, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem site_pa (b : Bool) (k : Spin) (h : (if b then k.a else k.b) = e) :
    ∃ U, site b U = pa k := by
  refine ⟨axis (if b then k.b else k.a) ⊗ₖ pair k.c k.d,?_⟩
  ext ⟨⟨a,c⟩,i⟩ ⟨⟨a',c'⟩,j⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
  · change (1 : Mat Bit) c c' * (axis k.a a a' * pair k.c k.d i j) = axis k.a a a' * axis k.b c c' * pair k.c k.d i j
    rw [h,show axis e = 1 from rfl]; ring
  · change (1 : Mat Bit) a a' * (axis k.b c c' * pair k.c k.d i j) = axis k.a a a' * axis k.b c c' * pair k.c k.d i j
    rw [h,show axis e = 1 from rfl]; ring

def localTurns (b : Bool) (l : List Turn) : Bool :=
  l.all fun t => (if b then t.k.a else t.k.b) == e

theorem site_run (b : Bool) (l : List Turn) (h : localTurns b l = true) :
    ∃ U, site b U = run l := by
  induction l with
  | nil => exact ⟨1,site_one _⟩
  | cons t ts ih =>
    rw [localTurns, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨V,hV⟩ := ih h.2
    obtain ⟨U,hU⟩ := site_pa b t.k h.1
    refine ⟨V * (t.u • 1 + t.v • U), ?_⟩
    rw [site_mul, site_add, site_smul, site_smul, site_one, hV, hU]
    rfl

