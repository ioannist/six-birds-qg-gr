import SixBirdsQGGR.Operational.LocalMemoryPrograms

/-! Explicit memory-retaining path operators and their return after terminal
 discard. The type of each leaf's memory follows its public history. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.LocalMemory
open Process RectangularKraus
variable {A : Alphabet}

def terminal : {s : Fin A.states} → (T : Program A s) → Leaves T → Fin A.states
  | _, .stop s, _ => s
  | _, .step a next, ⟨o,l⟩ => terminal (next o) l

def RawHidden : {s : Fin A.states} → (T : Program A s) → Leaves T → Type
  | _, .stop _, _ => Unit
  | _, .step a next, ⟨o,l⟩ => Fin (A.noise a) × RawHidden (next o) l

instance rawHiddenFintype {s : Fin A.states} (T : Program A s) (l : Leaves T) :
    Fintype (RawHidden T l) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step a next ih =>
    rcases l with ⟨o,l⟩
    letI : Fintype (RawHidden (next o) l) := ih o l
    exact inferInstanceAs (Fintype (Fin (A.noise a) × RawHidden (next o) l))

def rawOperator : {s : Fin A.states} → (T : Program A s) → (l : Leaves T) →
    RawHidden T l → CMatrix (Space A (terminal T l)) (Space A s)
  | _, .stop s, _, _ => by
      change CMatrix (Space A s) (Space A s)
      exact 1
  | _, .step a next, ⟨o,l⟩, (h,k) => rawOperator (next o) l k * A.operator a o h

/-- Separates discarded memory from all earlier hidden laboratory labels. -/
def hiddenEquiv : {s : Fin A.states} → (T : Program A s) → (l : Leaves T) →
    RawHidden T l × A.memory (terminal T l) ≃ Hidden T l
  | _, .stop _, _ =>
    { toFun := fun p => p.2
      invFun := fun m => ((),m)
      left_inv := by rintro ⟨⟨⟩,m⟩; rfl
      right_inv := fun _ => rfl }
  | _, .step a next, ⟨o,l⟩ =>
    (Equiv.prodAssoc (Fin (A.noise a)) (RawHidden (next o) l)
      (A.memory (terminal (next o) l))).trans
        (Equiv.prodCongr (Equiv.refl _) (hiddenEquiv (next o) l))

theorem operator_discard {s : Fin A.states} (T : Program A s) (l : Leaves T)
    (h : RawHidden T l) (m : A.memory (terminal T l)) :
    operator T l (hiddenEquiv T l (h,m)) = discard m * rawOperator T l h := by
  induction T with
  | stop => simp [operator,rawOperator,hiddenEquiv]
  | step a next ih =>
    rcases l with ⟨o,l⟩
    rcases h with ⟨r,h⟩
    change operator (next o) l (hiddenEquiv (next o) l (h,m)) * A.operator a o r = _
    rw [ih]
    exact Matrix.mul_assoc _ _ _

theorem raw_complete {s : Fin A.states} (T : Program A s) :
    (∑ l : Leaves T, ∑ h : RawHidden T l,
      (rawOperator T l h).conjTranspose * rawOperator T l h) = 1 := by
  induction T with
  | stop => simp [Leaves,RawHidden,rawOperator]
  | step a next ih =>
    change (∑ l : (o : Fin (A.reports a)) × Leaves (next o),
      ∑ h : Fin (A.noise a) × RawHidden (next l.1) l.2,
      (rawOperator (next l.1) l.2 h.2 * A.operator a l.1 h.1).conjTranspose *
      (rawOperator (next l.1) l.2 h.2 * A.operator a l.1 h.1)) = 1
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    calc
      _ = ∑ o : Fin (A.reports a), ∑ h : Fin (A.noise a),
          (A.operator a o h).conjTranspose *
          (∑ l : Leaves (next o), ∑ k : RawHidden (next o) l,
            (rawOperator (next o) l k).conjTranspose * rawOperator (next o) l k) *
          A.operator a o h := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_comm]
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by simp_rw [ih,Matrix.mul_one]; exact A.complete a

theorem branch_discard {s : Fin A.states} (T : Program A s) (l : Leaves T)
    (X : CMatrix (Space A s) (Space A s)) :
    branch T l X = krausMap (discard (μ := A.memory (terminal T l)))
      (krausMap (rawOperator T l) X) := by
  rw [branch,← RectangularKraus.compose_map]
  unfold krausMap
  rw [← (hiddenEquiv T l).sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨h,m⟩ _
  rw [operator_discard]
  rfl

theorem discard_readout {s : Fin A.states} (T : Program A s) (l : Leaves T)
    (X : CMatrix (Space A s) (Space A s)) (x y : Qubit) :
    branch T l X x y =
      ∑ m : A.memory (terminal T l), krausMap (rawOperator T l) X (m,x) (m,y) := by
  rw [branch_discard,discard_map]

end SixBirdsQGGR.Operational.LocalMemory
