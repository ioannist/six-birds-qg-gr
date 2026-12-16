import SixBirdsQGGR.Completion.CheckedPotentialPulse
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The effective schedule is fixed once per instruction and used unchanged
in all words. The pair Hamiltonian reads only arm geometry and potential.
An overall energy shift has exactly zero effect on the density operator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process
open Mediation.ProcessEmbedding
open scoped Matrix.Norms.Operator

variable {ι Code : Type} [Fintype ι] [DecidableEq ι]

theorem skew_exp (M : Matrix ι ι ℂ) (h : Mᴴ = -M) :
    (NormedSpace.exp M)ᴴ * NormedSpace.exp M = 1 ∧
    NormedSpace.exp M * (NormedSpace.exp M)ᴴ = 1 := by
  have hc : Commute M (-M) := by show M * -M = -M * M; simp
  rw [← Matrix.exp_conjTranspose,h,← Matrix.exp_add_of_commute _ _ hc.symm,
      ← Matrix.exp_add_of_commute _ _ hc]
  simp

def bare (s : ForceSource) (b : ℝ) (p : Pulse ι) :=
  NormedSpace.exp ((-Complex.I * (b : ℂ) * (p.duration : ℂ)) • rawH s p)

theorem shift_invisible (s : ForceSource) (b : ℝ) (p : Pulse ι)
    (ρ : Matrix (Pair ι) (Pair ι) ℂ) :
    bare s b p * ρ * (bare s b p)ᴴ = runPulse s b p * ρ * (runPulse s b p)ᴴ := by
  let c := -Complex.I * (b : ℂ) * (p.duration : ℂ)
  let K := (c * energy s false false) • (1 : Matrix (Pair ι) (Pair ι) ℂ)
  have hc (X : Matrix (Pair ι) (Pair ι) ℂ) : Commute K X := by
    show K * X = X * K
    rw [show K = (c * energy s false false) • (1 : Matrix (Pair ι) (Pair ι) ℂ) from rfl,
      smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have hk : Kᴴ = -K := by
    simp [K,c,energy,conjTranspose_smul]
  have add : c • rawH s p = K + c • centeredH s p := by
    rw [centeredH,smul_sub,smul_smul]
    exact (add_sub_cancel _ _).symm
  have e : bare s b p = NormedSpace.exp K * runPulse s b p := by
    change NormedSpace.exp (c • rawH s p) = _
    rw [add,Matrix.exp_add_of_commute _ _ (hc _)]
    rfl
  let Y := runPulse s b p * ρ * (runPulse s b p)ᴴ
  calc
    _ = NormedSpace.exp K * Y * (NormedSpace.exp K)ᴴ := by
      rw [e,conjTranspose_mul]
      simp only [Y,mul_assoc]
    _ = Y := by rw [(hc Y).exp_left.eq,mul_assoc,(skew_exp K hk).2,mul_one]

theorem pulse_valid {s : ForceSource} (hs : UnitSource s) (b : ℝ) (p : Pulse ι) :
    IsEncoding (runPulse s b p) := by
  apply (skew_exp _ ?_).1
  rw [centering hs,smul_smul,conjTranspose_smul,proj_adj]
  simp

def blockOp (s : ForceSource) (b : ℝ) (l : List (Pulse ι)) :=
  (l.map (runPulse s b)).prod

theorem block_valid {s : ForceSource} (hs : UnitSource s) (b : ℝ) (l : List (Pulse ι)) :
    IsEncoding (blockOp s b l) := by
  induction l with
  | nil => simp [blockOp,IsEncoding]
  | cons p l ih =>
    rw [blockOp,List.map_cons,List.prod_cons]
    exact FixedMediatorWords.encoding_mul _ _ (pulse_valid hs b p) ih

theorem block_off (s : ForceSource) (l : List (Pulse ι)) : blockOp s 0 l = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [blockOp,List.map_cons,List.prod_cons,source_off,one_mul]; exact ih

theorem site_schedule {s : ForceSource} (hs : UnitSource s)
    (U : Matrix (Pair ι) (Pair ι) ℂ) (hU : IsEncoding U) :
    ∃ l : List (Pulse ι), l.length ≤ 3 * Fintype.card (Pair ι) ∧ blockOp s 1 l = U := by
  obtain ⟨shots,hcount,he⟩ := all_sites U hU
  choose select hit using calibrate (ι := ι) hs
  refine ⟨shots.map select,by simpa only [List.length_map] using hcount,?_⟩
  have e : (runPulse s 1) ∘ select = Shot.op := funext hit
  rw [blockOp,List.map_map,e,he]

/-- At every scale the only two-body operations are the prescribed pair
pulses. The new alphabet inherits the site labels alone. -/
def implemented {s : ForceSource} (hs : UnitSource s) (A : NativeAlphabet Code ι)
    (l : Code → List (Pulse ι)) (b : ℝ) : NativeAlphabet Code ι where
  lab := A.lab
  operation c := blockOp s b (l c)
  unitary c := block_valid hs b (l c)

def pulseCost (l : Code → List (Pulse ι)) (w : List Code) : ℕ :=
  (w.map fun c => (l c).length).sum

def elapsed (l : Code → List (Pulse ι)) (w : List Code) : ℝ :=
  (w.map fun c => ((l c).map Pulse.duration).sum).sum

omit [Fintype ι] [DecidableEq ι] in
theorem elapsed_bound (l : Code → List (Pulse ι)) (w : List Code) :
    0 ≤ elapsed l w ∧ elapsed l w ≤ pulseCost l w * (300 * Real.pi) := by
  have each (r : List (Pulse ι)) :
      0 ≤ (r.map Pulse.duration).sum ∧
        (r.map Pulse.duration).sum ≤ r.length * (300 * Real.pi) := by
    induction r with
    | nil => simp
    | cons p r ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor
      · exact add_nonneg p.bounds.1 ih.1
      · linarith [p.bounds.2,ih.2]
  induction w with
  | nil => simp [elapsed,pulseCost]
  | cons c w ih =>
    simp only [elapsed,pulseCost,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at *
    exact ⟨add_nonneg (each (l c)).1 ih.1,add_le_add (each (l c)).2 ih.2⟩

def Installed {s : ForceSource} (hs : UnitSource s) (A : NativeAlphabet Code ι)
    (l : Code → List (Pulse ι)) : Prop :=
  (∀ c, (l c).length ≤ 3 * Fintype.card (Pair ι) ∧ blockOp s 1 (l c) = A.operation c) ∧
  ∀ w : List Code, circuit (implemented hs A l 1) w = circuit A w ∧
    circuit (implemented hs A l 0) w = 1 ∧
    pulseCost l w ≤ w.length * (3 * Fintype.card (Pair ι)) ∧
    0 ≤ elapsed l w ∧ elapsed l w ≤ pulseCost l w * (300 * Real.pi)

theorem install {s : ForceSource} (hs : UnitSource s) (A : NativeAlphabet Code ι) :
    ∃ l, Installed hs A l := by
  choose l hl using fun c => site_schedule hs (A.operation c) (A.unitary c)
  refine ⟨l,hl,fun w => ?_⟩
  have e : implemented hs A l 1 = A := by
    have q : (fun c => blockOp s 1 (l c)) = A.operation := funext fun c => (hl c).2
    unfold implemented
    simp only [q]
  refine ⟨by rw [e],?_,?_,elapsed_bound l w⟩
  · induction w with
    | nil => rfl
    | cons c w ih =>
      rw [circuit,ih,one_mul,globalOperation]
      cases h : (implemented hs A l 0).lab c <;>
        simp only [implemented,block_off,one_kronecker_one,submatrix_one_equiv]
  · induction w with
    | nil => simp [pulseCost]
    | cons c w ih =>
      rw [List.length_cons,add_mul,one_mul,Nat.add_comm]
      exact Nat.add_le_add (hl c).1 ih

end SixBirdsQGGR.Completion.Gravity
