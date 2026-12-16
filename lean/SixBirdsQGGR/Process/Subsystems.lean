import SixBirdsQGGR.Process.AssignedPorts
import SixBirdsQGGR.Process.OperationLocality
import SixBirdsQGGR.Process.AssignedCalibration

/-! Explicit Oreshkov (14)--(16) subsystem coordinates, lifted to arbitrary
finite complex Kraus histories. False/true are the source's control 0/1.
This is a fragment/subsystem theorem, not a definite-order comb theorem. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.TimeDelocalized
open LocalOperation AssignedPorts

variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Physical (D : Type) := Bool × D × D
abbrev Complement (D : Type) := Bool × D

def cSwap : Physical D ≃ Physical D where
  toFun p := if p.1 then (p.1,p.2.2,p.2.1) else p
  invFun p := if p.1 then (p.1,p.2.2,p.2.1) else p
  left_inv := by rintro ⟨c,s,b⟩; cases c <;> rfl
  right_inv := by rintro ⟨c,s,b⟩; cases c <;> rfl

def inputPort : Physical D ≃ D × Complement D where
  toFun p := if p.1 then (p.2.2,(p.1,p.2.1)) else (p.2.1,(p.1,p.2.2))
  invFun p := if p.2.1 then (p.2.1,p.2.2,p.1) else (p.2.1,p.1,p.2.2)
  left_inv := by rintro ⟨c,s,b⟩; cases c <;> rfl
  right_inv := by rintro ⟨a,c,e⟩; cases c <;> rfl

def outputPort : Physical D ≃ D × Complement D where
  toFun p := if p.1 then (p.2.1,(p.1,p.2.2)) else (p.2.2,(p.1,p.2.1))
  invFun p := if p.2.1 then (p.2.1,p.1,p.2.2) else (p.2.1,p.2.2,p.1)
  left_inv := by rintro ⟨c,s,b⟩; cases c <;> rfl
  right_inv := by rintro ⟨a,c,e⟩; cases c <;> rfl

def inputLocal : Physical D ≃ D × Complement D where
  toFun p := (p.2.1,(p.1,p.2.2))
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv := by rintro ⟨c,s,b⟩; rfl
  right_inv := by rintro ⟨a,c,e⟩; rfl

def outputLocal : Physical D ≃ D × Complement D where
  toFun p := (p.2.2,(p.1,p.2.1))
  invFun p := (p.2.1,p.2.2,p.1)
  left_inv := by rintro ⟨c,s,b⟩; rfl
  right_inv := by rintro ⟨a,c,e⟩; rfl

theorem input_controlled_swap : (cSwap (D:=D)).trans inputLocal = inputPort := by
  apply Equiv.ext
  rintro ⟨c,s,b⟩
  cases c <;> rfl

theorem output_controlled_swap : (cSwap (D:=D)).trans outputLocal = outputPort := by
  apply Equiv.ext
  rintro ⟨c,s,b⟩
  cases c <;> rfl

/-- One matrix factor with actual complement identity; source Eq16 Kraus lift. -/
def fragment (K : CMatrix D D) : CMatrix (Physical D) (Physical D) :=
  (K ⊗ₖ (1 : CMatrix (Complement D) (Complement D))).submatrix outputPort inputPort

/-- Matrix form of the middle operation S→BI with BO→Sprime unchanged. -/
def middle (K : CMatrix D D) : CMatrix (Physical D) (Physical D) :=
  (K ⊗ₖ (1 : CMatrix (Complement D) (Complement D))).submatrix outputLocal inputLocal

theorem fragment_controlled_swap (K : CMatrix D D) :
    fragment K = (middle K).submatrix cSwap cSwap := by
  ext ⟨c,t,b⟩ ⟨d,s,o⟩
  cases c <;> cases d <;> rfl

theorem fragment_entry (K : CMatrix D D) (c d : Bool) (t b s o : D) :
    fragment K (c,t,b) (d,s,o) =
      if c=d then if c then K t o * (if b=s then 1 else 0)
        else K b s * (if t=o then 1 else 0) else 0 := by
  cases c <;> cases d <;> simp [fragment,inputPort,outputPort,Matrix.kroneckerMap_apply,Matrix.one_apply]

/-- Eq14 algebra inclusion in actual physical coordinates. -/
def inputAlgebra (K : CMatrix D D) : CMatrix (Physical D) (Physical D) :=
  (K ⊗ₖ (1 : CMatrix (Complement D) (Complement D))).submatrix inputPort inputPort

/-- Eq15 algebra inclusion in actual physical coordinates. -/
def outputAlgebra (K : CMatrix D D) : CMatrix (Physical D) (Physical D) :=
  (K ⊗ₖ (1 : CMatrix (Complement D) (Complement D))).submatrix outputPort outputPort

theorem input_algebra_entry (K : CMatrix D D) (c d : Bool) (s b t o : D) :
    inputAlgebra K (c,s,b) (d,t,o) =
      if c=d then if c then K b o * (if s=t then 1 else 0)
        else K s t * (if b=o then 1 else 0) else 0 := by
  cases c <;> cases d <;> simp [inputAlgebra,inputPort,Matrix.kroneckerMap_apply,Matrix.one_apply]

theorem output_algebra_entry (K : CMatrix D D) (c d : Bool) (s b t o : D) :
    outputAlgebra K (c,s,b) (d,t,o) =
      if c=d then if c then K s t * (if b=o then 1 else 0)
        else K b o * (if s=t then 1 else 0) else 0 := by
  cases c <;> cases d <;> simp [outputAlgebra,outputPort,Matrix.kroneckerMap_apply,Matrix.one_apply]

def lift (h : History D D) : History (Physical D) (Physical D) :=
  physicalLift inputPort outputPort h

theorem lift_output (h : History D D) (X : CMatrix (Physical D) (Physical D)) :
    (lift h).output X = ((withMemory (E:=Complement D) h).output
      (X.submatrix inputPort.symm inputPort.symm)).submatrix outputPort outputPort := by
  have hh := change_basis_output (withMemory (E:=Complement D) h)
    inputPort.symm outputPort.symm (X.submatrix inputPort.symm inputPort.symm)
  simpa only [Equiv.symm_symm,basis_inverse,lift,physicalLift] using hh

/-- All complex matrix blocks, including different control/complement indices. -/
theorem lift_full_block (h : History D D) (X : CMatrix (Physical D) (Physical D))
    (a b : D) (e f : Complement D) :
    (lift h).output X (outputPort.symm (a,e)) (outputPort.symm (b,f)) =
      h.output (fun i j => X (inputPort.symm (i,e)) (inputPort.symm (j,f))) a b := by
  rw [lift_output]
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  exact memory_output_entry h _ a b e f

theorem lift_kraus_sum (h : History D D) (X : CMatrix (Physical D) (Physical D)) :
    (lift h).output X = ∑ r, fragment (h.operator r) * X * (fragment (h.operator r)).conjTranspose := by
  rw [lift_output,withMemory,ofFamily_output]
  ext i j
  simp only [krausMap,Matrix.sum_apply,Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro r _
  let K := h.operator r ⊗ₖ (1 : CMatrix (Complement D) (Complement D))
  have he : (fragment (h.operator r) * X * (fragment (h.operator r)).conjTranspose) =
      (K * (X.submatrix inputPort.symm inputPort.symm) * K.conjTranspose).submatrix outputPort outputPort := by
    rw [show X = (X.submatrix inputPort.symm inputPort.symm).submatrix inputPort inputPort from
      (basis_inverse X inputPort).symm]
    simp only [fragment,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [basis_inverse]
    rfl
  exact (congrArg (fun M => M i j) he).symm

theorem lift_complete (h : History D D) (hc : h.complete) : (lift h).complete :=
  physical_complete inputPort outputPort h hc

theorem lift_signature_congr (h k : History D D) (hk : h.signature=k.signature) :
    (lift h).signature=(lift k).signature := physical_signature_congr inputPort outputPort h k hk

/-- Coordinate-free entry form, without restricting to diagonal memories. -/
theorem lift_entry (h : History D D) (X : CMatrix (Physical D) (Physical D))
    (p q : Physical D) :
    (lift h).output X p q =
      h.output (fun i j => X (inputPort.symm (i,(outputPort p).2))
        (inputPort.symm (j,(outputPort q).2))) (outputPort p).1 (outputPort q).1 := by
  have he := lift_full_block h X (outputPort p).1 (outputPort q).1 (outputPort p).2 (outputPort q).2
  simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using he

/-- Original public outcomes are indexed verbatim; no success predicate occurs. -/
def liftReports {A : Type} (h : Reported D D A) : Reported (Physical D) (Physical D) A :=
  fun a => lift (h a)

theorem reports_return {A : Type} (h : Reported D D A)
    (a : A) (X : CMatrix (Physical D) (Physical D)) :
    (liftReports h a).output X = ((withMemory (E:=Complement D) (h a)).output
      (X.submatrix inputPort.symm inputPort.symm)).submatrix outputPort outputPort := lift_output _ _


theorem reports_forget_return {A : Type} [Fintype A] (h : Reported D D A)
    (X : CMatrix (Physical D) (Physical D)) :
    (forget (liftReports h)).output X = (lift (forget h)).output X := by
  rw [forget_output]
  ext i j
  simp only [Matrix.sum_apply,liftReports,lift_entry,forget_output]

theorem reports_complete {A : Type} [Fintype A] (h : Reported D D A)
    (hh : (forget h).complete) : (forget (liftReports h)).complete := by
  have hs := (signature_eq_iff_output (forget (liftReports h)) (lift (forget h))).mpr
    (reports_forget_return h)
  apply (complete_iff_tp _).mpr
  rw [hs]
  exact (complete_iff_tp _).mp (lift_complete _ hh)

/-- Zero outcomes remain represented and have zero output on every input. -/
theorem zero_report_retained (h : History D D) (hh : ∀ X, h.output X=0)
    (X : CMatrix (Physical D) (Physical D)) : (lift h).output X=0 := by
  ext i j
  rw [lift_entry,hh]
  rfl

open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality in
theorem lift_f45_locality : LocalToDomain (History.signature (I:=D) (O:=D))
    (fun h => (lift h).output) :=
  trusted_f45_locality inputPort outputPort lift (fun _ => rfl)

open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality in
theorem trusted_iff_f45_calibrated (device : History D D → History (Physical D) (Physical D)) :
    LabLocalTrusted inputPort outputPort device ↔
      LocalToDomain (History.signature (I:=D) (O:=D)) (fun h => (device h).output) ∧
        CalibratedRealizers inputPort outputPort device :=
  trusted_iff_local_and_calibrated inputPort outputPort device

/-- A concrete off-sector matrix entry separates the delocalized input algebra
from an operation acting only on time-local S. -/
def bitFlip : CMatrix Qubit Qubit := fun i j => if i=j then 0 else 1

theorem input_not_time_local : inputAlgebra bitFlip ≠
    (bitFlip ⊗ₖ (1:CMatrix (Complement Qubit) (Complement Qubit))).submatrix inputLocal inputLocal := by
  intro he
  have h := congrArg (fun M => M (true,0,0) (true,0,1)) he
  norm_num [inputAlgebra,inputPort,inputLocal,bitFlip,Matrix.kroneckerMap_apply,Matrix.one_apply] at h

/-- The output algebra is also different from the fixed BI tensor factor. -/
theorem output_not_time_local : outputAlgebra bitFlip ≠
    (bitFlip ⊗ₖ (1:CMatrix (Complement Qubit) (Complement Qubit))).submatrix outputLocal outputLocal := by
  intro he
  have h := congrArg (fun M => M (true,0,0) (true,1,0)) he
  norm_num [outputAlgebra,outputPort,outputLocal,bitFlip,Matrix.kroneckerMap_apply,Matrix.one_apply] at h

end SixBirdsQGGR.Process.TimeDelocalized
