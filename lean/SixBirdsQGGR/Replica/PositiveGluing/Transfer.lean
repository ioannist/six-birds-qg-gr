import SixBirdsQGGR.Replica.PositiveGluing.Glue

/-! Finite typed transfer expressions, with arbitrary heterogeneous interface
carriers and arbitrary finite parenthesization. These are raw tables and syntax,
not records containing a desired gluing theorem. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.PositiveGluing
universe u

inductive Transfer : Type u → Type u → Type (u+1)
  | atom {A B : Type u} (M : Matrix A B ℝ) : Transfer A B
  | serial {A I B : Type u} (finiteI : Fintype I) (p : Transfer A I) (q : Transfer I B) : Transfer A B

namespace Transfer

def denote {A B : Type u} : Transfer A B→Matrix A B ℝ
  | .atom M => M
  | .serial hI p q => letI := hI; denote p*denote q

/-- Structural right-association, irrespective of the finite number or types
of the interfaces. -/
def append {A I B : Type u} [Fintype I] (p : Transfer A I) (q : Transfer I B) : Transfer A B :=
  match p with
  | .atom M => .serial inferInstance (.atom M) q
  | .serial hJ p r => letI := hJ; append p (append r q)

theorem denote_append {A I : Type u} (p : Transfer A I) :
    ∀ {B : Type u} [Fintype I] (q : Transfer I B),denote (append p q)=denote p*denote q := by
  induction p with
  | atom M => intros; rfl
  | serial hJ p r ihp ihr =>
    letI := hJ
    intro B hI q
    simp only [append,ihp,ihr,denote,Matrix.mul_assoc]

def normalize {A B : Type u} : Transfer A B→Transfer A B
  | .atom M => .atom M
  | .serial hI p q => letI := hI; append (normalize p) (normalize q)

/-- Exact semantics for arbitrary finite repeated heterogeneous contraction. -/
theorem normalize_return {A B : Type u} (p : Transfer A B) : denote (normalize p)=denote p := by
  induction p with
  | atom M => rfl
  | serial hI p q ihp ihq =>
    letI := hI
    simp only [normalize,denote_append,ihp,ihq,denote]

def Nonnegative {A B : Type u} : Transfer A B→Prop
  | .atom M => ∀ a b,0≤M a b
  | .serial _ p q => Nonnegative p ∧ Nonnegative q

theorem denote_nonnegative {A B : Type u} (p : Transfer A B) (hp : Nonnegative p) :
    ∀ a b,0≤denote p a b := by
  induction p with
  | atom M => exact hp
  | serial hI p q ihp ihq =>
    letI := hI
    exact contract_nonnegative _ _ (ihp hp.1) (ihq hp.2)
end Transfer
end SixBirdsQGGR.Replica.PositiveGluing
