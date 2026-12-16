import SixBirdsQGGR.Operational.TrustedFilterAlphabet

/-! All finite words and every reported outcome of the fixed trusted filter
alphabet. The word syntax and completeness theorem use only trusted lab data,
with no geometry state carrier. Geometry event return is a separate adapter. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

def Outcomes : List Symbol → Type
  | [] => Unit
  | _ :: P => Qubit × Outcomes P

instance outcomesFintype (P : List Symbol) : Fintype (Outcomes P) := by
  induction P with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons s P ih =>
    letI : Fintype (Outcomes P) := ih
    exact inferInstanceAs (Fintype (Qubit × Outcomes P))

instance outcomesDecidableEq (P : List Symbol) : DecidableEq (Outcomes P) := by
  induction P with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons s P ih =>
    letI : DecidableEq (Outcomes P) := ih
    exact inferInstanceAs (DecidableEq (Qubit × Outcomes P))

def wordKraus : (P : List Symbol) → Outcomes P → CMatrix Qubit Qubit
  | [], _ => 1
  | s :: P, (o,w) => wordKraus P w * kraus s o

def wordAmplitude : (P : List Symbol) → Outcomes P → Amplitudes
  | [], _ => fun _ => 1
  | s :: P, (o,w) => fun i => wordAmplitude P w i * branchAmplitude s o i

def selected : (P : List Symbol) → Outcomes P
  | [] => ()
  | _ :: P => (0,selected P)

theorem outcomes_card (P : List Symbol) : Fintype.card (Outcomes P) = 2 ^ P.length := by
  induction P with
  | nil => simp [Outcomes]
  | cons s P ih =>
    change Fintype.card (Qubit × Outcomes P) = _
    simp [Fintype.card_prod,ih,pow_succ,Nat.mul_comm]

def appendOutcome : {P Q : List Symbol} → Outcomes P → Outcomes Q → Outcomes (P ++ Q)
  | [], _, _, y => y
  | _ :: _, _, (o,x), y => (o,appendOutcome x y)

theorem word_diagonal (P : List Symbol) (w : Outcomes P) :
    wordKraus P w = Matrix.diagonal (wordAmplitude P w) := by
  induction P with
  | nil => simp [wordKraus,wordAmplitude]
  | cons s P ih =>
    rcases w with ⟨o,w⟩
    rw [wordKraus,ih w,kraus_diagonal,Matrix.diagonal_mul_diagonal]
    rfl

theorem word_admissible (P : List Symbol) (w : Outcomes P) : Admissible (wordAmplitude P w) := by
  induction P with
  | nil => intro i; norm_num [wordAmplitude,Complex.normSq]
  | cons s P ih =>
    rcases w with ⟨o,w⟩
    intro i
    change Complex.normSq (wordAmplitude P w i * branchAmplitude s o i) ≤ 1
    rw [Complex.normSq_mul]
    have h1 := ih w i
    have h2 := branch_admissible s o i
    nlinarith [mul_nonneg (Complex.normSq_nonneg (wordAmplitude P w i)) (sub_nonneg.mpr h2)]

theorem word_gram_cons (s : Symbol) (P : List Symbol) (o : Qubit) (w : Outcomes P) :
    (wordKraus (s :: P) (o,w)).conjTranspose * wordKraus (s :: P) (o,w) =
      (kraus s o).conjTranspose * ((wordKraus P w).conjTranspose * wordKraus P w) * kraus s o := by
  simp [wordKraus,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem word_complete (P : List Symbol) :
    ∑ w : Outcomes P, (wordKraus P w).conjTranspose * wordKraus P w = 1 := by
  induction P with
  | nil => simp [wordKraus,Outcomes]
  | cons s P ih =>
    change (∑ w : Qubit × Outcomes P,
      (wordKraus (s :: P) w).conjTranspose * wordKraus (s :: P) w) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [word_gram_cons,← Matrix.sum_mul,← Matrix.mul_sum,ih,Matrix.mul_one]
    exact primitive_complete s

theorem word_concat (P Q : List Symbol) (x : Outcomes P) (y : Outcomes Q) :
    wordKraus (P ++ Q) (appendOutcome x y) = wordKraus Q y * wordKraus P x := by
  induction P with
  | nil => simp [appendOutcome,wordKraus]
  | cons s P ih =>
    rcases x with ⟨o,x⟩
    simpa [appendOutcome,wordKraus,Matrix.mul_assoc] using
      congrArg (fun Z => Z * kraus s o) (ih x)

/-- Forgetting a complete trusted continuation preserves the prefix Gram
effect. This does not assert that a later selected geometry readout is fixed. -/
theorem prefix_gram (P Q : List Symbol) (x : Outcomes P) :
    (∑ y : Outcomes Q, (wordKraus (P ++ Q) (appendOutcome x y)).conjTranspose *
      wordKraus (P ++ Q) (appendOutcome x y)) = (wordKraus P x).conjTranspose * wordKraus P x := by
  have he (y : Outcomes Q) :
      (wordKraus (P ++ Q) (appendOutcome x y)).conjTranspose * wordKraus (P ++ Q) (appendOutcome x y) =
        (wordKraus P x).conjTranspose * ((wordKraus Q y).conjTranspose * wordKraus Q y) * wordKraus P x := by
    simp [word_concat,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [he,← Matrix.sum_mul,← Matrix.mul_sum,word_complete,Matrix.mul_one]

def wordChoi (P : List Symbol) (w : Outcomes P) : Choi := sourceChoi (fun _ : Unit => wordKraus P w)

theorem word_choi_positive (P : List Symbol) (w : Outcomes P) : (wordChoi P w).PosSemidef :=
  sourceChoi_positive _

theorem word_total_tp (P : List Symbol) : ChoiTP (∑ w : Outcomes P, wordChoi P w) := by
  have he : (∑ w : Outcomes P, wordChoi P w) = sourceChoi (wordKraus P) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [wordChoi,sourceChoi_entry,Matrix.sum_apply]
  rw [he]
  exact sourceChoi_qubit_tp _ (word_complete P)

def wordOperation (P : List Symbol) (w : Outcomes P) := krausMap (fun _ : Unit => wordKraus P w)

theorem word_operation_concat (P Q : List Symbol) (x : Outcomes P) (y : Outcomes Q)
    (M : CMatrix Qubit Qubit) :
    wordOperation (P ++ Q) (appendOutcome x y) M = wordOperation Q y (wordOperation P x M) := by
  simp [wordOperation,krausMap,word_concat,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem word_operation_choi (P : List Symbol) (w : Outcomes P) :
    choiFromMap (wordOperation P w) = wordChoi P w :=
  (sourceChoi_krausMap _).symm

theorem word_completely_positive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : List Symbol) (w : Outcomes P) (M : CMatrix (Qubit × κ) (Qubit × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (wordOperation P w) M).PosSemidef :=
  matrixAmplification_kraus_positive _ M hM

end SixBirdsQGGR.Operational.TrustedFilter
