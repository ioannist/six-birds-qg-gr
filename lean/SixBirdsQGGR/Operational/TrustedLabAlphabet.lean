import SixBirdsQGGR.Operational.HistoryCanonical
import SixBirdsQGGR.Process.LocalInstrument
import SixBirdsQGGR.Operational.TrustedFilterAlphabet

/-! A fixed finite trusted laboratory alphabet containing the dense filter
generators, identity, both canonical unitaries, X and all sixteen complex
tomographic instruments. Hidden Kraus labels are summed, never coherently
erased or reported as preparation outcomes. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.TrustedLab
open Process History.Wiring

inductive Symbol
  | filter (s : TrustedFilter.Symbol)
  | tomography (r : LocalFrame.Setting)
  | identity | canonicalA | canonicalB | flip
  deriving DecidableEq, Fintype

abbrev Noise := LocalFrame.Local × Qubit
def zeroNoise : Noise := ((0,0),0)

def padded (K : CMatrix Qubit Qubit) (k : Noise) : CMatrix Qubit Qubit :=
  if k=zeroNoise then K else 0

theorem padded_gram (K : CMatrix Qubit Qubit) :
    (∑ k : Noise, (padded K k).conjTranspose * padded K k) = K.conjTranspose*K := by
  simp [padded,apply_ite,ite_mul]

theorem padded_choi (K : CMatrix Qubit Qubit) : sourceChoi (padded K) = singleChoi K := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have he (k : Noise) : star (padded K k x a) * padded K k y b =
      if k=zeroNoise then star (K x a)*K y b else 0 := by
    by_cases hk : k=zeroNoise <;> simp [padded,hk]
  simp only [singleChoi,sourceChoi_entry,he]
  simp

def kraus (s : Symbol) (o : Qubit) (k : Noise) : CMatrix Qubit Qubit :=
  match s with
  | .filter s => padded (TrustedFilter.kraus s o) k
  | .tomography r => LocalFrame.instrumentKraus r o k
  | .identity => padded (if o=0 then 1 else 0) k
  | .canonicalA => padded (if o=0 then unitaryA else 0) k
  | .canonicalB => padded (if o=0 then unitaryB else 0) k
  | .flip => padded (if o=0 then FilterControl.flip else 0) k

theorem primitive_complete (s : Symbol) :
    (∑ o : Qubit, ∑ k : Noise, (kraus s o k).conjTranspose * kraus s o k) = 1 := by
  cases s with
  | filter s => simpa only [kraus,padded_gram] using TrustedFilter.primitive_complete s
  | tomography r => exact LocalFrame.instrument_kraus_complete r
  | identity => simp [kraus,padded_gram,Fin.sum_univ_two]
  | canonicalA => simpa [kraus,padded_gram,Fin.sum_univ_two] using unitary_a_complete
  | canonicalB => simpa [kraus,padded_gram,Fin.sum_univ_two] using unitary_b_complete
  | flip => simpa [kraus,padded_gram,Fin.sum_univ_two] using FilterControl.flip_complete

def choi (s : Symbol) (o : Qubit) : Choi := sourceChoi (kraus s o)

theorem choi_positive (s : Symbol) (o : Qubit) : (choi s o).PosSemidef := sourceChoi_positive _

theorem primitive_total_tp (s : Symbol) : ChoiTP (∑ o : Qubit, choi s o) := by
  have he : (∑ o : Qubit, choi s o) = sourceChoi (fun p : Qubit × Noise => kraus s p.1 p.2) := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [choi,sourceChoi_entry,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [he]
  exact sourceChoi_qubit_tp _ (by rw [Fintype.sum_prod_type]; exact primitive_complete s)

theorem filter_choi (s : TrustedFilter.Symbol) (o : Qubit) :
    choi (.filter s) o = singleChoi (TrustedFilter.kraus s o) := padded_choi _

theorem tomography_choi (r : LocalFrame.Setting) (o : Qubit) :
    choi (.tomography r) o = LocalFrame.instrument r o := LocalFrame.instrument_kraus_return r o

theorem identity_choi : choi .identity 0 = singleChoi 1 := padded_choi _
theorem canonical_a_choi : choi .canonicalA 0 = singleChoi unitaryA := padded_choi _
theorem canonical_b_choi : choi .canonicalB 0 = singleChoi unitaryB := padded_choi _
theorem flip_choi : choi .flip 0 = singleChoi FilterControl.flip := padded_choi _

theorem alphabet_card : Fintype.card Symbol = 26 := by decide +kernel

end SixBirdsQGGR.Operational.TrustedLab
