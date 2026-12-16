import SixBirdsQGGR.Operational.HistoryWiring

/-! Scalar routing for individual trusted Kraus outcomes. The two chronological
products are derived from the route constraints, before geometry recognition. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

def singleChoi (K : CMatrix Qubit Qubit) : Choi := sourceChoi (fun _ : Unit => K)

def localAmplitude (K L : CMatrix Qubit Qubit) (l : Lab) : ℂ :=
  K l.2.1 l.1 * L l.2.2.2 l.2.2.1

def pathAmplitude (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) (c t : Qubit) : ℂ :=
  ∑ l : Lab, localAmplitude K L l * route ψ c l t

theorem lab_single_entry (K L : CMatrix Qubit Qubit) (p q : Lab) :
    labTest (singleChoi K) (singleChoi L) p q =
      star (localAmplitude K L p) * localAmplitude K L q := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨e,f,g,h⟩
  simp [labTest,singleChoi,sourceChoi_entry,localAmplitude,star_mul]
  ring

theorem path_zero (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) (t : Qubit) :
    pathAmplitude ψ K L 0 t = (L *ᵥ (K *ᵥ ψ)) t := by
  fin_cases t <;>
    simp [pathAmplitude,localAmplitude,route,Fintype.sum_prod_type,
      Fin.sum_univ_two,Matrix.mulVec,dotProduct] <;> ring

theorem path_one (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) (t : Qubit) :
    pathAmplitude ψ K L 1 t = (K *ᵥ (L *ᵥ ψ)) t := by
  fin_cases t <;>
    simp [pathAmplitude,localAmplitude,route,Fintype.sum_prod_type,
      Fin.sum_univ_two,Matrix.mulVec,dotProduct] <;> ring

theorem sum_target_wire (f : TargetWire → ℂ) :
    (∑ p : TargetWire, f p) = ∑ t : Qubit, ∑ l : Lab, f (l,t) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]

theorem kernel_single (ψ : Qubit → ℂ) (K L T : CMatrix Qubit Qubit) (c d : Qubit) :
    kernel ψ (singleChoi K) (singleChoi L) T c d =
      ∑ t : Qubit, ∑ u : Qubit, T t u * pathAmplitude ψ K L c u *
        star (pathAmplitude ψ K L d t) := by
  unfold kernel
  rw [sum_target_wire]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [sum_target_wire]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [lab_single_entry,pathAmplitude,star_sum,Finset.mul_sum,Finset.sum_mul,star_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem kernel_identity_target (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit)
    (c d : Qubit) :
    kernel ψ (singleChoi K) (singleChoi L) 1 c d =
      ∑ t : Qubit, pathAmplitude ψ K L c t * star (pathAmplitude ψ K L d t) := by
  rw [kernel_single]
  simp [Matrix.one_apply,ite_mul]

end SixBirdsQGGR.Operational.History.Wiring
