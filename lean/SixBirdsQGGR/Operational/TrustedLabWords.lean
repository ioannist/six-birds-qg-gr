import SixBirdsQGGR.Operational.TrustedLabAlphabet
import SixBirdsQGGR.Operational.TrustedFilterWords

/-! Chronological words over the complete finite trusted alphabet. Reported
outcomes and hidden environment labels have separate types; the latter are
summed within each outcome Choi matrix. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.TrustedLab
open Process History.Wiring

def Outcomes : List Symbol → Type
  | [] => Unit
  | _ :: P => Qubit × Outcomes P

def Hidden : List Symbol → Type
  | [] => Unit
  | _ :: P => Noise × Hidden P

instance outcomesFintype (P : List Symbol) : Fintype (Outcomes P) := by
  induction P with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons s P ih => letI := ih; exact inferInstanceAs (Fintype (Qubit × Outcomes P))

instance hiddenFintype (P : List Symbol) : Fintype (Hidden P) := by
  induction P with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons s P ih => letI := ih; exact inferInstanceAs (Fintype (Noise × Hidden P))

instance outcomesDecidableEq (P : List Symbol) : DecidableEq (Outcomes P) := by
  induction P with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons s P ih => letI := ih; exact inferInstanceAs (DecidableEq (Qubit × Outcomes P))

instance hiddenDecidableEq (P : List Symbol) : DecidableEq (Hidden P) := by
  induction P with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons s P ih => letI := ih; exact inferInstanceAs (DecidableEq (Noise × Hidden P))

def wordKraus : (P : List Symbol) → Outcomes P → Hidden P → CMatrix Qubit Qubit
  | [], _, _ => 1
  | s :: P, (o,w), (k,v) => wordKraus P w v * kraus s o k

theorem sum_outcomes_cons (s : Symbol) (P : List Symbol)
    (f : Outcomes (s::P) → CMatrix Qubit Qubit) :
    (∑ w, f w) = ∑ o : Qubit, ∑ w : Outcomes P, f (o,w) := Fintype.sum_prod_type f

theorem sum_hidden_cons (s : Symbol) (P : List Symbol)
    (f : Hidden (s::P) → CMatrix Qubit Qubit) :
    (∑ v, f v) = ∑ k : Noise, ∑ v : Hidden P, f (k,v) := Fintype.sum_prod_type f

theorem word_gram_cons (s : Symbol) (P : List Symbol)
    (o : Qubit) (w : Outcomes P) (k : Noise) (v : Hidden P) :
    (wordKraus (s::P) (o,w) (k,v)).conjTranspose * wordKraus (s::P) (o,w) (k,v) =
      (kraus s o k).conjTranspose * ((wordKraus P w v).conjTranspose * wordKraus P w v) *
        kraus s o k := by
  simp [wordKraus,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem word_complete (P : List Symbol) :
    (∑ w : Outcomes P, ∑ v : Hidden P,
      (wordKraus P w v).conjTranspose * wordKraus P w v) = 1 := by
  induction P with
  | nil => simp [wordKraus,Outcomes,Hidden]
  | cons s P ih =>
    rw [sum_outcomes_cons]
    simp_rw [sum_hidden_cons,word_gram_cons]
    calc
      _ = ∑ o : Qubit, ∑ k : Noise,
          (kraus s o k).conjTranspose * (∑ w : Outcomes P, ∑ v : Hidden P,
            (wordKraus P w v).conjTranspose * wordKraus P w v) * kraus s o k := by
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_comm]
        simp only [← Matrix.sum_mul,← Matrix.mul_sum]
      _ = 1 := by simp_rw [ih,Matrix.mul_one]; exact primitive_complete s

def wordChoi (P : List Symbol) (w : Outcomes P) : Choi := sourceChoi (wordKraus P w)

theorem word_choi_positive (P : List Symbol) (w : Outcomes P) : (wordChoi P w).PosSemidef :=
  sourceChoi_positive _

theorem word_total_tp (P : List Symbol) : ChoiTP (∑ w : Outcomes P, wordChoi P w) := by
  have he : (∑ w : Outcomes P, wordChoi P w) =
      sourceChoi (fun p : Outcomes P × Hidden P => wordKraus P p.1 p.2) := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [wordChoi,sourceChoi_entry,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [he]
  exact sourceChoi_qubit_tp _ (by rw [Fintype.sum_prod_type]; exact word_complete P)

def appendOutcome : {P Q : List Symbol} → Outcomes P → Outcomes Q → Outcomes (P++Q)
  | [], _, _, y => y
  | _ :: _, _, (o,x), y => (o,appendOutcome x y)

def appendHidden : {P Q : List Symbol} → Hidden P → Hidden Q → Hidden (P++Q)
  | [], _, _, y => y
  | _ :: _, _, (k,x), y => (k,appendHidden x y)

theorem word_concat (P Q : List Symbol) (x : Outcomes P) (y : Outcomes Q)
    (v : Hidden P) (u : Hidden Q) :
    wordKraus (P++Q) (appendOutcome x y) (appendHidden v u) = wordKraus Q y u * wordKraus P x v := by
  induction P with
  | nil => simp [wordKraus,appendOutcome,appendHidden]
  | cons s P ih =>
    rcases x with ⟨o,x⟩
    rcases v with ⟨k,v⟩
    simpa [wordKraus,appendOutcome,appendHidden,Matrix.mul_assoc] using
      congrArg (fun Z => Z * kraus s o k) (ih x v)

theorem empty_choi : wordChoi [] () = singleChoi 1 := rfl

theorem singleton_choi (s : Symbol) (o : Qubit) : wordChoi [s] (o,()) = choi s o := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [wordChoi,choi,sourceChoi_entry]
  change (∑ v : Noise × Unit, star (wordKraus [s] (o,()) v x a) *
    wordKraus [s] (o,()) v y b) = _
  rw [Fintype.sum_prod_type]
  simp [wordKraus]

def embedOutcome : (P : List TrustedFilter.Symbol) → TrustedFilter.Outcomes P →
    Outcomes (P.map Symbol.filter)
  | [], _ => ()
  | _ :: P, (o,w) => (o,embedOutcome P w)

def zeroHidden : (P : List TrustedFilter.Symbol) → Hidden (P.map Symbol.filter)
  | [] => ()
  | _ :: P => (zeroNoise,zeroHidden P)

theorem filter_word_kraus (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P)
    (v : Hidden (P.map Symbol.filter)) :
    wordKraus (P.map Symbol.filter) (embedOutcome P w) v =
      if v=zeroHidden P then TrustedFilter.wordKraus P w else 0 := by
  induction P with
  | nil => cases v; simp [wordKraus,TrustedFilter.wordKraus,zeroHidden]
  | cons s P ih =>
    rcases w with ⟨o,w⟩
    rcases v with ⟨k,v⟩
    by_cases hk : k=zeroNoise <;> by_cases hv : v=zeroHidden P <;>
      simp [wordKraus,embedOutcome,kraus,padded,zeroHidden,TrustedFilter.wordKraus,ih,
        Prod.mk.injEq,hk,hv]
    all_goals
      intro hp
      have hk' := congrArg Prod.fst hp
      have hv' := congrArg Prod.snd hp
      simp_all

theorem filter_word_choi (P : List TrustedFilter.Symbol) (w : TrustedFilter.Outcomes P) :
    wordChoi (P.map Symbol.filter) (embedOutcome P w) = TrustedFilter.wordChoi P w := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have he (v : Hidden (P.map Symbol.filter)) :
      star (wordKraus (P.map Symbol.filter) (embedOutcome P w) v x a) *
        wordKraus (P.map Symbol.filter) (embedOutcome P w) v y b =
      if v=zeroHidden P then star (TrustedFilter.wordKraus P w x a)*
        TrustedFilter.wordKraus P w y b else 0 := by
    by_cases hv : v=zeroHidden P <;> simp [filter_word_kraus,hv]
  simp only [wordChoi,TrustedFilter.wordChoi,sourceChoi_entry,he]
  simp

end SixBirdsQGGR.Operational.TrustedLab
