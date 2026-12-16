import SixBirdsQGGR.Foundation.RectangularKraus
import SixBirdsQGGR.Process.Ancillary

/-! A separately declared finite typed local alphabet. Each symbol is a
 complete trusted quantum instrument on memory × qubit and may change the
 memory carrier. Programs branch on public reports, never hidden Kraus labels.
 Terminal memory is discarded incoherently. Completeness is derived for every
 program, not an assumed compiler output. No geometry state space is a field. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.LocalMemory
open Process RectangularKraus

structure Alphabet where
  states : ℕ
  memory : Fin states → Type
  memoryFinite : ∀ s, Fintype (memory s)
  symbols : ℕ
  input : Fin symbols → Fin states
  output : Fin symbols → Fin states
  reports : Fin symbols → ℕ
  noise : Fin symbols → ℕ
  operator : (a : Fin symbols) → Fin (reports a) → Fin (noise a) →
    CMatrix (memory (output a) × Qubit) (memory (input a) × Qubit)
  complete : ∀ a, by
    classical
    letI : Fintype (memory (output a)) := memoryFinite (output a)
    exact (∑ o, ∑ h, (operator a o h).conjTranspose * operator a o h) = 1

instance (A : Alphabet) (s : Fin A.states) : Fintype (A.memory s) := A.memoryFinite s

instance (A : Alphabet) (s : Fin A.states) : DecidableEq (A.memory s) := Classical.decEq _

abbrev Space (A : Alphabet) (s : Fin A.states) := A.memory s × Qubit

inductive Program (A : Alphabet) : Fin A.states → Type where
  | stop (s : Fin A.states) : Program A s
  | step (a : Fin A.symbols) (next : Fin (A.reports a) → Program A (A.output a)) :
      Program A (A.input a)

variable {A : Alphabet}

def Leaves : {s : Fin A.states} → Program A s → Type
  | _, .stop _ => Unit
  | _, .step a next => (o : Fin (A.reports a)) × Leaves (next o)

instance leavesFintype {s : Fin A.states} (T : Program A s) : Fintype (Leaves T) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step a next ih =>
    letI (o : Fin (A.reports a)) : Fintype (Leaves (next o)) := ih o
    exact inferInstanceAs (Fintype ((o : Fin (A.reports a)) × Leaves (next o)))

instance leavesDecidableEq {s : Fin A.states} (T : Program A s) : DecidableEq (Leaves T) := Classical.decEq _

def Hidden : {s : Fin A.states} → (T : Program A s) → Leaves T → Type
  | s, .stop _, _ => A.memory s
  | _, .step a next, ⟨o,l⟩ => Fin (A.noise a) × Hidden (next o) l

instance hiddenFintype {s : Fin A.states} (T : Program A s) (l : Leaves T) :
    Fintype (Hidden T l) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype (A.memory _))
  | step a next ih =>
    rcases l with ⟨o,l⟩
    letI : Fintype (Hidden (next o) l) := ih o l
    exact inferInstanceAs (Fintype (Fin (A.noise a) × Hidden (next o) l))

/-- Later operators on the left; the terminal hidden index is discarded memory. -/
def operator : {s : Fin A.states} → (T : Program A s) → (l : Leaves T) →
    Hidden T l → CMatrix Qubit (Space A s)
  | _, .stop _, _, m => discard m
  | _, .step a next, ⟨o,l⟩, (h,k) => operator (next o) l k * A.operator a o h

theorem operator_stop (s : Fin A.states) (m : A.memory s) :
    operator (.stop s : Program A s) () m = discard m := rfl

theorem operator_step (a : Fin A.symbols)
    (next : Fin (A.reports a) → Program A (A.output a))
    (o : Fin (A.reports a)) (l : Leaves (next o)) (h : Fin (A.noise a))
    (k : Hidden (next o) l) :
    operator (.step a next) ⟨o,l⟩ (h,k) = operator (next o) l k * A.operator a o h := rfl

theorem complete {s : Fin A.states} (T : Program A s) :
    (∑ l : Leaves T, ∑ h : Hidden T l,
      (operator T l h).conjTranspose * operator T l h) = 1 := by
  classical
  induction T with
  | stop s => simpa [Leaves,Hidden,operator] using (discard_complete (μ := A.memory s))
  | step a next ih =>
    change (∑ l : (o : Fin (A.reports a)) × Leaves (next o),
      ∑ h : Fin (A.noise a) × Hidden (next l.1) l.2,
      (operator (next l.1) l.2 h.2 * A.operator a l.1 h.1).conjTranspose *
      (operator (next l.1) l.2 h.2 * A.operator a l.1 h.1)) = 1
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    calc
      _ = ∑ o : Fin (A.reports a), ∑ h : Fin (A.noise a),
          (A.operator a o h).conjTranspose *
          (∑ l : Leaves (next o), ∑ k : Hidden (next o) l,
            (operator (next o) l k).conjTranspose * operator (next o) l k) *
          A.operator a o h := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_comm]
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp_rw [ih,Matrix.mul_one]; exact A.complete a

abbrev Events {s : Fin A.states} (T : Program A s) := (l : Leaves T) × Hidden T l

def family {s : Fin A.states} (T : Program A s) (e : Events T) : CMatrix Qubit (Space A s) :=
  operator T e.1 e.2

theorem family_complete {s : Fin A.states} (T : Program A s) :
    (∑ e, (family T e).conjTranspose * family T e) = 1 := by
  simpa only [family,Fintype.sum_sigma] using complete T

def choi {s : Fin A.states} (T : Program A s) (l : Leaves T) : AncChoi (A.memory s) :=
  sourceChoi (operator T l)

theorem choi_positive {s : Fin A.states} (T : Program A s) (l : Leaves T) :
    (choi T l).PosSemidef := sourceChoi_positive _

theorem choi_forget {s : Fin A.states} (T : Program A s) :
    (∑ l, choi T l) = sourceChoi (family T) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [choi,Matrix.sum_apply,sourceChoi_entry,family,Fintype.sum_sigma]

theorem total_tp {s : Fin A.states} (T : Program A s) : AncTP (∑ l, choi T l) := by
  classical
  rw [choi_forget]
  exact sourceChoi_tp _ (family_complete T)

def branch {s : Fin A.states} (T : Program A s) (l : Leaves T)
    (X : CMatrix (Space A s) (Space A s)) := krausMap (operator T l) X

def total {s : Fin A.states} (T : Program A s)
    (X : CMatrix (Space A s) (Space A s)) := krausMap (family T) X

theorem forget {s : Fin A.states} (T : Program A s) (X : CMatrix (Space A s) (Space A s)) :
    (∑ l, branch T l X) = total T X := by
  simp only [branch,total,krausMap,family,Fintype.sum_sigma]

theorem total_trace {s : Fin A.states} (T : Program A s) (X : CMatrix (Space A s) (Space A s)) :
    Matrix.trace (total T X) = Matrix.trace X := by
  classical
  exact trace_krausMap _ (family_complete T) X

theorem branch_positive {s : Fin A.states} (T : Program A s) (l : Leaves T)
    (X : CMatrix (Space A s) (Space A s)) (hX : X.PosSemidef) :
    (branch T l X).PosSemidef := krausMap_positive _ X hX

end SixBirdsQGGR.Operational.LocalMemory
