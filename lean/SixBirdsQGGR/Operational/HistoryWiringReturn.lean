import SixBirdsQGGR.Operational.HistoryWiring
import SixBirdsQGGR.Operational.HistoryRecognition

/-! Return of the independently specified scalar routing to the source-Choi
process pairing. The geometry matrix is introduced only in this bridge. -/
noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

def readingEffect (z : Reading) (o : Qubit) : CMatrix Qubit Qubit :=
  fun c d => readingCoefficient z o c d

def tester (M N : Choi) (E : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : CMatrix Wire Wire :=
  (labTest M N ⊗ₖ E).submatrix splitWire splitWire

theorem born_tester (M N : Choi) (E : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (W : CMatrix Wire Wire) : bornFinal M N E W = Matrix.trace (tester M N E * W) :=
  (trace_pullback_pair splitWire _ W).symm

theorem gamma_route (ψ : Qubit → ℂ) (l : Lab) (t g c : Qubit) :
    gamma ψ (attach l (t,g)) c = if g=c then route ψ c l t else 0 := by
  rcases l with ⟨ai,ao,bi,bo⟩
  fin_cases g <;> fin_cases c <;> simp [gamma,attach,route]

theorem tester_entry (M N : Choi) (T : CMatrix Qubit Qubit) (z : Reading) (o : Qubit)
    (p q : TargetWire) (c d : Qubit) :
    tester M N (T ⊗ₖ readingEffect z o) (attach p.1 (p.2,c)) (attach q.1 (q.2,d)) =
      labTest M N p.1 q.1 * T p.2 q.2 * readingCoefficient z o c d := by
  simp [tester,Matrix.submatrix_apply,splitWire,attach,readingEffect,Matrix.kroneckerMap_apply]
  ring

theorem reading_symmetric (z : Reading) (o c d : Qubit) :
    readingCoefficient z o c d = readingCoefficient z o d c := by
  cases z <;> simp [readingCoefficient,and_comm,eq_comm]

def historyWire : Wire ≃ TargetWire × Qubit where
  toFun i := ((labIndex i,i.2.2.2.2.1),i.2.2.2.2.2)
  invFun p := attach p.1.1 (p.1.2,p.2)
  left_inv := by rintro ⟨a,b,c,d,t,g⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b,c,d⟩,t⟩,g⟩; rfl

theorem sum_history_wire (f : Wire → ℂ) :
    (∑ i : Wire, f i) = ∑ p : TargetWire, ∑ c : Qubit, f (attach p.1 (p.2,c)) := by
  calc
    _ = ∑ p : TargetWire × Qubit, f (historyWire.symm p) :=
      (Equiv.sum_comp historyWire.symm f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem gamma_sum_left (ψ : Qubit → ℂ) (d : Qubit) (f : Wire → ℂ) :
    (∑ i : Wire, star (gamma ψ i d)*f i) =
      ∑ p : TargetWire, star (route ψ d p.1 p.2)*f (attach p.1 (p.2,d)) := by
  rw [sum_history_wire]
  simp [gamma_route,apply_ite,ite_mul]

theorem gamma_sum_right (ψ : Qubit → ℂ) (c : Qubit) (f : Wire → ℂ) :
    (∑ j : Wire, f j*gamma ψ j c) =
      ∑ q : TargetWire, f (attach q.1 (q.2,c))*route ψ c q.1 q.2 := by
  rw [sum_history_wire]
  simp [gamma_route,mul_ite]

theorem compressed_entry (ψ : Qubit → ℂ) (M N : Choi) (T : CMatrix Qubit Qubit)
    (z : Reading) (o c d : Qubit) :
    ((gamma ψ).conjTranspose * tester M N (T ⊗ₖ readingEffect z o) * gamma ψ) d c =
      readingCoefficient z o c d * kernel ψ M N T c d := by
  change (∑ j : Wire, ((gamma ψ).conjTranspose * tester M N (T ⊗ₖ readingEffect z o)) d j *
    gamma ψ j c) = _
  rw [gamma_sum_right]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  simp_rw [gamma_sum_left,Finset.sum_mul,tester_entry]
  rw [Finset.sum_comm]
  simp only [kernel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [reading_symmetric z o d c]
  ring

theorem response_born_return (s : Data) (ψ : Qubit → ℂ) (M N : Choi)
    (T : CMatrix Qubit Qubit) (z : Reading) (o : Qubit) :
    response s ψ M N T z o =
      bornFinal M N (T ⊗ₖ readingEffect z o) (switch ψ (matrix s)) := by
  rw [born_tester]
  change _ = Matrix.trace (tester M N (T ⊗ₖ readingEffect z o) *
    (gamma ψ * matrix s * (gamma ψ).conjTranspose))
  rw [trace_encoded_pairing]
  change _ = ∑ d : Qubit, ∑ c : Qubit,
    ((gamma ψ).conjTranspose * tester M N (T ⊗ₖ readingEffect z o) * gamma ψ) d c *
      matrix s c d
  simp_rw [compressed_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  change readingCoefficient z o c d * weight s c d * kernel ψ M N T c d =
    (readingCoefficient z o c d * kernel ψ M N T c d) * matrix s c d
  have hw : weight s c d = matrix s c d := rfl
  rw [hw]
  ring

end SixBirdsQGGR.Operational.History.Wiring
