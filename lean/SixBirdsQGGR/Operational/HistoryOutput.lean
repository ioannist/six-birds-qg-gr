import SixBirdsQGGR.Operational.HistoryLabProtocols
import SixBirdsQGGR.Process.FinalOperations

/-! Actual joint target/order output coefficients, specified by scalar routed
amplitudes before their positive-matrix representation. Hidden lab Kraus labels
are summed incoherently, while target/order correlations remain available. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.Output
open Process Wiring TrustedLab

abbrev Raw := CMatrix Final Final

def single (s : Data) (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) : Raw :=
  fun p q => weight s p.2 q.2 * pathAmplitude ψ K L p.2 p.1 *
    star (pathAmplitude ψ K L q.2 q.1)

def family {α β : Type*} [Fintype α] [Fintype β] (s : Data) (ψ : Qubit → ℂ)
    (K : α → CMatrix Qubit Qubit) (L : β → CMatrix Qubit Qubit) : Raw :=
  fun p q => ∑ a, ∑ b, single s ψ (K a) (L b) p q

def word (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) : Raw :=
  family s ψ (wordKraus P w) (wordKraus Q v)

/-- Scalar continuation rule on all retained output coefficients. -/
def evolve {α : Type*} [Fintype α] (K : α → CMatrix Final Final) (x : Raw) : Raw :=
  fun p q => ∑ r, ∑ f, ∑ g, K r p f * x f g * star (K r q g)

def encoding (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) : CMatrix Final Qubit :=
  fun p c => if p.2=c then pathAmplitude ψ K L c p.1 else 0

theorem single_representation (s : Data) (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) :
    single s ψ K L = encoding ψ K L * matrix s * (encoding ψ K L).conjTranspose := by
  ext ⟨t,c⟩ ⟨u,d⟩
  fin_cases c <;> fin_cases d <;>
    simp [single,encoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,matrix,weight] <;> ring <;> simp_all

theorem single_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (K L : CMatrix Qubit Qubit) : (single s ψ K L).PosSemidef := by
  rw [single_representation]
  exact ((positive_iff_matrix s).mp hs).mul_mul_conjTranspose_same _

theorem family_positive {α β : Type*} [Fintype α] [Fintype β]
    (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (K : α → CMatrix Qubit Qubit) (L : β → CMatrix Qubit Qubit) :
    (family s ψ K L).PosSemidef := by
  have he : family s ψ K L = ∑ a, ∑ b, single s ψ (K a) (L b) := by
    ext p q
    simp [family,Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun a _ => Matrix.posSemidef_sum _
    (fun b _ => single_positive s hs ψ (K a) (L b)))

theorem word_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    (word s ψ P Q w v).PosSemidef := family_positive s hs ψ _ _

theorem evolve_return {α : Type*} [Fintype α] (K : α → CMatrix Final Final) (x : Raw) :
    evolve K x = krausMap K x := by
  ext p q
  simp only [evolve,krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_comm

theorem evolve_positive {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (x : Raw) (hx : x.PosSemidef) : (evolve K x).PosSemidef := by
  rw [evolve_return]
  exact krausMap_positive K x hx

theorem evolve_trace {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) (x : Raw) :
    Matrix.trace (evolve K x) = Matrix.trace x := by
  rw [evolve_return]
  exact trace_krausMap K hK x

end SixBirdsQGGR.Operational.History.Output
