import SixBirdsQGGR.Operational.HistoryRules
import SixBirdsQGGR.Process.Choi

/-! Scalar two-history plugging rules. Quantum matrices belong only to the
trusted A/B laboratories and final target. The two history labels specify
A→B or B→A routing. Geometry data enter as native real masses/interference;
no geometry density, represented image, gamma or switch defines this event. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.History.Wiring
open Process

abbrev TargetWire := Lab × Qubit

def route (ψ : Qubit → ℂ) (c : Qubit) (l : Lab) (t : Qubit) : ℂ :=
  if c=0 then
    if l.2.1=l.2.2.1 ∧ l.2.2.2=t then ψ l.1 else 0
  else
    if l.2.2.2=l.1 ∧ l.2.1=t then ψ l.2.2.1 else 0

def kernel (ψ : Qubit → ℂ) (M N : Choi) (T : CMatrix Qubit Qubit) (c d : Qubit) : ℂ :=
  ∑ p : TargetWire, ∑ q : TargetWire,
    labTest M N p.1 q.1 * T p.2 q.2 * route ψ c q.1 q.2 * star (route ψ d p.1 p.2)

inductive Reading | sector | interference deriving DecidableEq, Fintype

def readingCoefficient (z : Reading) (o c d : Qubit) : ℂ :=
  match z with
  | .sector => if c=o ∧ d=o then 1 else 0
  | .interference => if o=0 ∨ c=d then 1/2 else -1/2

def weight (s : Data) (c d : Qubit) : ℂ :=
  if c=0 then if d=0 then (s.1 0 : ℂ) else s.2
  else if d=0 then star s.2 else (s.1 1 : ℂ)

def response (s : Data) (ψ : Qubit → ℂ) (M N : Choi) (T : CMatrix Qubit Qubit)
    (z : Reading) (o : Qubit) : ℂ :=
  ∑ c : Qubit, ∑ d : Qubit, readingCoefficient z o c d * weight s c d * kernel ψ M N T c d

def probability (s : Data) (ψ : Qubit → ℂ) (M N : Choi) (T : CMatrix Qubit Qubit)
    (z : Reading) (o : Qubit) : ℝ := (response s ψ M N T z o).re

theorem response_sector (s : Data) (ψ : Qubit → ℂ) (M N : Choi) (T : CMatrix Qubit Qubit)
    (o : Qubit) : response s ψ M N T .sector o = weight s o o * kernel ψ M N T o o := by
  fin_cases o <;> simp [response,readingCoefficient,Fin.sum_univ_two]

theorem response_interference (s : Data) (ψ : Qubit → ℂ) (M N : Choi)
    (T : CMatrix Qubit Qubit) (o : Qubit) :
    response s ψ M N T .interference o =
      ((s.1 0 : ℂ)*kernel ψ M N T 0 0 + (s.1 1 : ℂ)*kernel ψ M N T 1 1)/2 +
      (if o=0 then 1 else -1) *
        (s.2*kernel ψ M N T 0 1 + star s.2*kernel ψ M N T 1 0)/2 := by
  fin_cases o <;> simp [response,readingCoefficient,weight,Fin.sum_univ_two] <;> ring

theorem reading_complete (z : Reading) (c d : Qubit) :
    (∑ o : Qubit, readingCoefficient z o c d) = if c=d then 1 else 0 := by
  cases z <;> fin_cases c <;> fin_cases d <;>
    norm_num [readingCoefficient,Fin.sum_univ_two]

theorem response_final_sum (s : Data) (ψ : Qubit → ℂ) (M N : Choi)
    (T : CMatrix Qubit Qubit) (z : Reading) :
    (∑ o : Qubit, response s ψ M N T z o) =
      (s.1 0 : ℂ)*kernel ψ M N T 0 0 + (s.1 1 : ℂ)*kernel ψ M N T 1 1 := by
  cases z <;> simp [response,readingCoefficient,weight,Fin.sum_univ_two] <;> ring

end SixBirdsQGGR.Operational.History.Wiring
