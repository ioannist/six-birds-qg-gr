import SixBirdsQGGR.Literature.ActualJointSourceContraction
import SixBirdsQGGR.Literature.ActualPairOrbit.FieldHilbertJoin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! P6314 SOURCE CANDIDATE / ROOT SOLE COMPILER.
An actual algebraic tensor domain for the finite sum of literal printed local
Hamiltonians, its single-valued image graph in the SAME P6309 completed Joint,
and the joint/source strong equation. All pair occupations remain infinite.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualJointGeneratorReturn
open ActualPairOrbit ActualPairOrbit.FieldHilbertJoin
open ActualJointSourceContraction
open ActualCellSourceReturn
open FiniteTimeScalarAdapter

private theorem numberDomain_add {f g : Fock}
    (hf : NumberDomain f) (hg : NumberDomain g) : NumberDomain (f+g) := by
  rcases hf with ⟨u,hu⟩
  rcases hg with ⟨v,hv⟩
  refine ⟨u+v,?_⟩
  intro j
  change u j+v j=((1+j.1+j.2:ℕ):ℂ)*(f j+g j)
  rw [hu,hv,mul_add]

private theorem printedRaw_add (s : Cell) (f g : Fock) (j : ℕ×ℕ) :
    printedGeneratorRaw s (f+g) j=
      printedGeneratorRaw s f j+printedGeneratorRaw s g j := by
  simp (config := {congrConsts := false}) only [printedGeneratorRaw,lp.coeFn_add,Pi.add_apply]
  ring

private theorem printedRaw_smul (s : Cell) (a : ℂ) (f : Fock) (j : ℕ×ℕ) :
    printedGeneratorRaw s (a • f) j=a*printedGeneratorRaw s f j := by
  simp (config := {congrConsts := false}) only [printedGeneratorRaw,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  ring

/-- The actual local printed graph as a vector space. Its fields are proved
graph membership, never an assumed ODE/evolution or intertwining. -/
def localGraph (s : Cell) : Submodule ℂ (Fock×Fock) where
  carrier := {v | PrintedGeneratorGraph s v.1 v.2}
  zero_mem' := by
    refine ⟨⟨0,?_⟩,?_⟩
    · intro j; simp (config := {congrConsts := false})
    · intro j; simp (config := {congrConsts := false}) [printedGeneratorRaw]
  add_mem' := by
    intro v w hv hw
    refine ⟨numberDomain_add hv.1 hw.1,?_⟩
    intro j
    change v.2 j+w.2 j=printedGeneratorRaw s (v.1+w.1) j
    rw [printedRaw_add,hv.2,hw.2]
  smul_mem' := by
    intro a v hv
    refine ⟨numberDomain_smul a hv.1,?_⟩
    intro j
    change a*v.2 j=printedGeneratorRaw s (a • v.1) j
    rw [printedRaw_smul,hv.2]

def localInput (s : Cell) : localGraph s →ₗ[ℂ] Fock :=
  (LinearMap.fst ℂ Fock Fock).comp (localGraph s).subtype
def localOutput (s : Cell) : localGraph s →ₗ[ℂ] Fock :=
  (LinearMap.snd ℂ Fock Fock).comp (localGraph s).subtype

theorem localInput_injective (s : Cell) : Function.Injective (localInput s) := by
  intro v w h
  apply Subtype.ext
  apply Prod.ext h
  apply lp.ext
  funext j
  have hv := v.2.2 j
  have hw := w.2.2 j
  change v.1.1=w.1.1 at h
  exact hv.trans ((congrArg (fun f => printedGeneratorRaw s f j) h).trans hw.symm)

/-- A small private bundle fixes dependent tensor domain instances. -/
structure LinearCarrier where
  carrier : Type
  addGroup : AddCommGroup carrier
  mod : letI := addGroup; Module ℂ carrier
instance linearCarrierCoe : CoeSort LinearCarrier Type := ⟨LinearCarrier.carrier⟩
instance linearCarrierAdd (E : LinearCarrier) : AddCommGroup E := E.addGroup
instance linearCarrierModule (E : LinearCarrier) : Module ℂ E := E.mod

def graphCarrier : (d : ℕ)→(Fin d→Cell)→LinearCarrier :=
  @Nat.rec (fun d => (Fin d→Cell)→LinearCarrier)
    (fun _ => ⟨ℂ,inferInstance,inferInstance⟩)
    (fun d previous cells =>
      ⟨localGraph (cells 0) ⊗[ℂ] previous (fun i => cells i.succ),
        inferInstance,inferInstance⟩)

/-- Algebraic tensor of actual local graph domains, including every local
number-domain vector that has its actual printed Hamiltonian image. -/
abbrev GraphTensor (d : ℕ) (cells : Fin d→Cell) := (graphCarrier d cells).carrier
instance graphTensorAdd (d : ℕ) (cells : Fin d→Cell) : AddCommGroup (GraphTensor d cells) :=
  (graphCarrier d cells).addGroup
instance graphTensorModule (d : ℕ) (cells : Fin d→Cell) : Module ℂ (GraphTensor d cells) :=
  (graphCarrier d cells).mod

/-- Actual input inclusion of the algebraic domain in P6309's tensor carrier. -/
def tensorInput : (d : ℕ)→(cells : Fin d→Cell)→GraphTensor d cells→ₗ[ℂ] JointPower d :=
  @Nat.rec (fun d => (cells : Fin d→Cell)→GraphTensor d cells→ₗ[ℂ] JointPower d)
    (fun _ => LinearMap.id)
    (fun _ previous cells => TensorProduct.map (localInput (cells 0))
      (previous (fun i => cells i.succ)))

/-- Independently specified finite sum of the local printed Hamiltonians:
H_(d+1)=H_0 tensor I + I tensor H_tail. -/
def tensorHamiltonian : (d : ℕ)→(cells : Fin d→Cell)→GraphTensor d cells→ₗ[ℂ] JointPower d :=
  @Nat.rec (fun d => (cells : Fin d→Cell)→GraphTensor d cells→ₗ[ℂ] JointPower d)
    (fun _ => 0)
    (fun d previous cells =>
      TensorProduct.map (localOutput (cells 0)) (tensorInput d (fun i => cells i.succ))+
      TensorProduct.map (localInput (cells 0)) (previous (fun i => cells i.succ)))

private theorem tensor_map_injective
    {E F E' F' : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup E'] [Module ℂ E']
    [AddCommGroup F'] [Module ℂ F']
    (f : E→ₗ[ℂ] E') (g : F→ₗ[ℂ] F')
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f',hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g',hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have hcomp : (TensorProduct.map f' g').comp (TensorProduct.map f g)=LinearMap.id := by
    rw [← TensorProduct.map_comp,hf',hg',TensorProduct.map_id]
  intro x y h
  have hh := congrArg (TensorProduct.map f' g') h
  simpa (config := {congrConsts := false}) only [← LinearMap.comp_apply,hcomp,LinearMap.id_apply] using hh

theorem tensorInput_injective : ∀ d (cells : Fin d→Cell),
    Function.Injective (tensorInput d cells)
  | 0,_ => Function.injective_id
  | d+1,s => tensor_map_injective _ _ (localInput_injective (s 0))
      (tensorInput_injective d (fun i => s i.succ))

def jointInput (d : ℕ) (cells : Fin d→Cell) : GraphTensor d cells→ₗ[ℂ] Joint d :=
  (UniformSpace.Completion.toComplₗᵢ : JointPower d→ₗᵢ[ℂ] Joint d).toLinearMap.comp
    (tensorInput d cells)
def jointHamiltonian (d : ℕ) (cells : Fin d→Cell) : GraphTensor d cells→ₗ[ℂ] Joint d :=
  (UniformSpace.Completion.toComplₗᵢ : JointPower d→ₗᵢ[ℂ] Joint d).toLinearMap.comp
    (tensorHamiltonian d cells)

theorem jointInput_injective (d : ℕ) (cells : Fin d→Cell) :
    Function.Injective (jointInput d cells) :=
  (UniformSpace.Completion.toComplₗᵢ : JointPower d→ₗᵢ[ℂ] Joint d).injective.comp
    (tensorInput_injective d cells)

/-- The honest image graph on the included algebraic tensor domain. It is
independent of the curve and is proved single-valued below. -/
def JointGeneratorGraph {d : ℕ} (cells : Fin d→Cell) (f g : Joint d) : Prop :=
  ∃ v : GraphTensor d cells,jointInput d cells v=f ∧ jointHamiltonian d cells v=g

theorem joint_graph_single_valued {d : ℕ} (cells : Fin d→Cell) {f g h : Joint d}
    (hfg : JointGeneratorGraph cells f g) (hfh : JointGeneratorGraph cells f h) : g=h := by
  rcases hfg with ⟨v,hv,hvg⟩
  rcases hfh with ⟨w,hw,hwh⟩
  have h : v=w := jointInput_injective d cells (hv.trans hw.symm)
  exact hvg.symm.trans ((congrArg (jointHamiltonian d cells) h).trans hwh)

theorem joint_graph_add {d : ℕ} (cells : Fin d→Cell) {f g u v : Joint d}
    (hfg : JointGeneratorGraph cells f g) (huv : JointGeneratorGraph cells u v) :
    JointGeneratorGraph cells (f+u) (g+v) := by
  rcases hfg with ⟨x,hx,hx'⟩
  rcases huv with ⟨y,hy,hy'⟩
  exact ⟨x+y,by rw [map_add,hx,hy],by rw [map_add,hx',hy']⟩

theorem joint_graph_smul {d : ℕ} (cells : Fin d→Cell) (a : ℂ) {f g : Joint d}
    (hfg : JointGeneratorGraph cells f g) : JointGeneratorGraph cells (a • f) (a • g) := by
  rcases hfg with ⟨x,hx,hx'⟩
  exact ⟨a • x,by rw [map_smul,hx],by rw [map_smul,hx']⟩

def graphPure : (d : ℕ)→(cells : Fin d→Cell)→
    (∀ c,localGraph (cells c))→GraphTensor d cells :=
  @Nat.rec (fun d => (cells : Fin d→Cell)→(∀ c,localGraph (cells c))→GraphTensor d cells)
    (fun _ _ => (1:ℂ))
    (fun _ previous cells v => v 0 ⊗ₜ[ℂ]
      previous (fun i => cells i.succ) (fun i => v i.succ))

/-- The actual sum of single-leg insertions, in the algebraic tensor carrier. -/
def insertion : (d : ℕ)→(Fin d→Fock)→(Fin d→Fock)→JointPower d :=
  @Nat.rec (fun d => (Fin d→Fock)→(Fin d→Fock)→JointPower d)
    (fun _ _ => (0:ℂ))
    (fun d previous f g =>
      g 0 ⊗ₜ[ℂ] jointPure d (fun i => f i.succ)+
      f 0 ⊗ₜ[ℂ] previous (fun i => f i.succ) (fun i => g i.succ))

theorem tensorInput_graphPure : ∀ d (s : Fin d→Cell) (v : ∀ c,localGraph (s c)),
    tensorInput d s (graphPure d s v)=jointPure d (fun c => localInput (s c) (v c))
  | 0,_,_ => rfl
  | d+1,s,v => by
    change TensorProduct.map _ _ (_ ⊗ₜ[ℂ] _)=_
    rw [TensorProduct.map_tmul]
    exact congrArg (fun w : JointPower d => localInput (s 0) (v 0) ⊗ₜ[ℂ] w)
      (tensorInput_graphPure d (fun i => s i.succ) (fun i => v i.succ))

theorem tensorHamiltonian_graphPure : ∀ d (s : Fin d→Cell) (v : ∀ c,localGraph (s c)),
    tensorHamiltonian d s (graphPure d s v)=
      insertion d (fun c => localInput (s c) (v c))
        (fun c => localOutput (s c) (v c))
  | 0,_,_ => rfl
  | d+1,s,v => by
    change TensorProduct.map _ _ (_ ⊗ₜ[ℂ] _)+TensorProduct.map _ _ (_ ⊗ₜ[ℂ] _)=_
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul]
    exact congrArg₂ (fun a b : JointPower (d+1) => a+b)
      (congrArg (fun w : JointPower d => localOutput (s 0) (v 0) ⊗ₜ[ℂ] w)
        (tensorInput_graphPure d (fun i => s i.succ) (fun i => v i.succ)))
      (congrArg (fun w : JointPower d => localInput (s 0) (v 0) ⊗ₜ[ℂ] w)
        (tensorHamiltonian_graphPure d (fun i => s i.succ) (fun i => v i.succ)))

theorem insertion_smul (a : ℂ) : ∀ d (f g : Fin d→Fock),
    insertion d f (fun c => a • g c)=a • insertion d f g
  | 0,_,_ => by simp (config := {congrConsts := false}) [insertion]
  | d+1,f,g => by
    change (a • g 0) ⊗ₜ[ℂ] jointPure d (fun i => f i.succ)+
      f 0 ⊗ₜ[ℂ] insertion d (fun i => f i.succ) (fun i => a • g i.succ)=_
    rw [insertion_smul]
    simp (config := {congrConsts := false}) only [insertion,TensorProduct.smul_tmul,TensorProduct.tmul_smul,smul_add]

instance jointPowerReal (d : ℕ) : NormedSpace ℝ (JointPower d) :=
  NormedSpace.restrictScalars ℝ ℂ (JointPower d)
instance jointReal (d : ℕ) : NormedSpace ℝ (Joint d) :=
  NormedSpace.restrictScalars ℝ ℂ (Joint d)

private def tmulContinuous (d : ℕ) :
    Fock→L[ℂ] JointPower d→L[ℂ] JointPower (d+1) :=
  LinearMap.mkContinuous₂ (TensorProduct.mk ℂ Fock (JointPower d)) 1
    (fun x y => by
      change ‖x ⊗ₜ[ℂ] y‖ ≤ 1*‖x‖*‖y‖
      simp (config := {congrConsts := false}) only [TensorProduct.norm_tmul,one_mul,le_refl])

/-- Independent finite tensor product derivative, before any source dynamics. -/
theorem jointPure_hasDerivAt : ∀ d (f df : Fin d→ℝ→Fock) (t : ℝ)
    (hf : ∀ c,HasDerivAt (f c) (df c t) t),
    HasDerivAt (fun u => jointPure d (fun c => f c u))
      (insertion d (fun c => f c t) (fun c => df c t)) t
  | 0,_,_,t,_ => by
    change HasDerivAt (fun _ : ℝ => (1:ℂ)) 0 t
    exact hasDerivAt_const t (1:ℂ)
  | d+1,f,df,t,hf => by
    have htail := jointPure_hasDerivAt d (fun i => f i.succ) (fun i => df i.succ) t
      (fun i => hf i.succ)
    have hh := ((tmulContinuous d).bilinearRestrictScalars ℝ).hasDerivAt_of_bilinear
      (hf 0) htail
    change HasDerivAt
      (fun u => f 0 u ⊗ₜ[ℂ] jointPure d (fun i => f i.succ u))
      (f 0 t ⊗ₜ[ℂ] insertion d (fun i => f i.succ t) (fun i => df i.succ t)+
        df 0 t ⊗ₜ[ℂ] jointPure d (fun i => f i.succ t)) t at hh
    change HasDerivAt
      (fun u => f 0 u ⊗ₜ[ℂ] jointPure d (fun i => f i.succ u))
      (df 0 t ⊗ₜ[ℂ] jointPure d (fun i => f i.succ t)+
        f 0 t ⊗ₜ[ℂ] insertion d (fun i => f i.succ t) (fun i => df i.succ t)) t
    simpa (config := {congrConsts := false}) only [add_comm] using hh

def completedInsertion {d : ℕ} (f g : Fin d→Fock) : Joint d := insertion d f g

theorem completeJoint_hasDerivAt {d : ℕ} (f df : Fin d→ℝ→Fock) (t : ℝ)
    (hf : ∀ c,HasDerivAt (f c) (df c t) t) :
    HasDerivAt (fun u => completeJoint (fun c => f c u))
      (completedInsertion (fun c => f c t) (fun c => df c t)) t := by
  have hh := (UniformSpace.Completion.toComplL : JointPower d→L[ℝ] Joint d).hasFDerivAt.comp_hasDerivAt t (jointPure_hasDerivAt d f df t hf)
  exact hh

theorem cellPhase_eq_scalarPhase (s : Cell) (t : ℝ) :
    cellPhase s t=scalarPhase s t := by
  change Complex.exp (((-s.m*s.Phi*t/s.hbar:ℝ):ℂ)*Complex.I)=
    Complex.exp (((-(s.m*s.Phi)*t/s.hbar:ℝ):ℂ)*Complex.I)
  congr 2
  push_cast
  ring

theorem cellVector_eq_printedOrbit (s : Cell) (n : ℕ) (t : ℝ) :
    cellVector s n t=printedOrbit s n t := by
  change cellPhase s t • orbit s n t=scalarPhase s t • orbit s n t
  rw [cellPhase_eq_scalarPhase]

def cellDerivative (s : Cell) (n : ℕ) (t : ℝ) : Fock := printedOrbitDerivative s n t

theorem cellVector_hasDerivAt (s : Cell) (n : ℕ) (t : ℝ) :
    HasDerivAt (cellVector s n) (cellDerivative s n t) t := by
  convert printedOrbit_hasDerivAt s n t using 1
  funext u
  exact cellVector_eq_printedOrbit s n u

def cellGraphVector (s : Cell) (n : ℕ) (t : ℝ) : localGraph s :=
  ⟨(cellVector s n t,((s.hbar:ℂ)*Complex.I) • cellDerivative s n t),by
    simpa (config := {congrConsts := false}) only [cellVector_eq_printedOrbit] using printedOrbit_schrodinger s n t⟩

def jointDerivative {d : ℕ} (cells : Fin d→Cell) (n : Fin d→ℕ) (t : ℝ) : Joint d :=
  completedInsertion (fun c => cellVector (cells c) (n c) t)
    (fun c => cellDerivative (cells c) (n c) t)

theorem jointOrbit_hasDerivAt {d : ℕ} (cells : Fin d→Cell) (n : Fin d→ℕ) (t : ℝ) :
    HasDerivAt (jointOrbit cells n) (jointDerivative cells n t) t := by
  exact completeJoint_hasDerivAt _ _ t (fun c => cellVector_hasDerivAt (cells c) (n c) t)

theorem jointOrbit_initial {d : ℕ} (cells : Fin d→Cell) (n : Fin d→ℕ) :
    jointOrbit cells n 0=completeJoint (fun c => lp.single 2 (n c,0) 1) := by
  change completeJoint (fun c => cellVector (cells c) (n c) 0)=_
  congr 1
  funext c
  rw [cellVector_eq_printedOrbit,printedOrbit_initial]

def orbitGraphTensor {d : ℕ} (cells : Fin d→Cell) (n : Fin d→ℕ) (t : ℝ) :
    GraphTensor d cells := graphPure d cells (fun c => cellGraphVector (cells c) (n c) t)

theorem orbitGraphTensor_input {d : ℕ} (cells : Fin d→Cell) (n : Fin d→ℕ) (t : ℝ) :
    jointInput d cells (orbitGraphTensor cells n t)=jointOrbit cells n t := by
  change (↑(tensorInput d cells (graphPure d cells _)) : Joint d)=_
  rw [tensorInput_graphPure]
  rfl

/-- The physical source has a single hbar. Arbitrary cell coefficients are
allowed; only that common unit is needed to turn local derivatives into sum H. -/
theorem orbitGraphTensor_energy {d : ℕ} (cells : Fin d→Cell) (hbar : ℝ)
    (hhbar : ∀ c,(cells c).hbar=hbar) (n : Fin d→ℕ) (t : ℝ) :
    jointHamiltonian d cells (orbitGraphTensor cells n t)=
      ((hbar:ℂ)*Complex.I) • jointDerivative cells n t := by
  change (↑(tensorHamiltonian d cells (graphPure d cells _)) : Joint d)=_
  rw [tensorHamiltonian_graphPure]
  have ho : (fun c => localOutput (cells c) (cellGraphVector (cells c) (n c) t))=
      (fun c => ((hbar:ℂ)*Complex.I) • cellDerivative (cells c) (n c) t) := by
    funext c
    change (((cells c).hbar:ℂ)*Complex.I) • cellDerivative (cells c) (n c) t=_
    rw [hhbar]
  rw [ho,insertion_smul]
  exact (UniformSpace.Completion.toComplₗᵢ : JointPower d→ₗᵢ[ℂ] Joint d).map_smul _ _

theorem jointOrbit_strong_equation {d : ℕ} (cells : Fin d→Cell) (hbar : ℝ)
    (hhbar : ∀ c,(cells c).hbar=hbar) (n : Fin d→ℕ) (t : ℝ) :
    JointGeneratorGraph cells (jointOrbit cells n t)
      (((hbar:ℂ)*Complex.I) • jointDerivative cells n t) :=
  ⟨orbitGraphTensor cells n t,orbitGraphTensor_input cells n t,
    orbitGraphTensor_energy cells hbar hhbar n t⟩

variable {d k : ℕ} {R : ℝ} {centers : Fin 4→Source.Space}
variable (p : BallPartition R centers (Fin d))

def sectorDerivative (cells : Fin d→Cell) (f : InitialSector p (k:=k)) (t : ℝ) : Joint d :=
  ∑ n : CountIndex d k,inner ℂ (sourceBasis p n) f.1 • jointDerivative cells n.1 t

def sectorGraphTensor (cells : Fin d→Cell) (f : InitialSector p (k:=k)) (t : ℝ) :
    GraphTensor d cells :=
  ∑ n : CountIndex d k,inner ℂ (sourceBasis p n) f.1 • orbitGraphTensor cells n.1 t

theorem sector_initial (cells : Fin d→Cell) (f : InitialSector p (k:=k)) :
    sourceJointIsometry p cells 0 f=
      ∑ n : CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
        completeJoint (fun c => lp.single 2 (n.1 c,0) 1) := by
  change (∑ n : CountIndex d k,inner ℂ (sourceBasis p n) f.1 • jointOrbit cells n.1 0)=_
  simp (config := {congrConsts := false}) only [jointOrbit_initial]

theorem sector_hasDerivAt (cells : Fin d→Cell) (f : InitialSector p (k:=k)) (t : ℝ) :
    HasDerivAt (fun u => sourceJointIsometry p cells u f) (sectorDerivative p cells f t) t := by
  change HasDerivAt
    (fun u => ∑ n : CountIndex d k,inner ℂ (sourceBasis p n) f.1 • jointOrbit cells n.1 u)
    (∑ n : CountIndex d k,inner ℂ (sourceBasis p n) f.1 • jointDerivative cells n.1 t) t
  exact HasDerivAt.fun_sum (fun n _ =>
    (jointOrbit_hasDerivAt cells n.1 t).const_smul (inner ℂ (sourceBasis p n) f.1))

theorem sectorGraphTensor_input (cells : Fin d→Cell) (f : InitialSector p (k:=k)) (t : ℝ) :
    jointInput d cells (sectorGraphTensor p cells f t)=sourceJointIsometry p cells t f := by
  change jointInput d cells (∑ n : CountIndex d k,
    inner ℂ (sourceBasis p n) f.1 • orbitGraphTensor cells n.1 t)=_
  simp (config := {congrConsts := false}) only [map_sum,map_smul,orbitGraphTensor_input]
  rfl

theorem sectorGraphTensor_energy (cells : Fin d→Cell) (hbar : ℝ)
    (hhbar : ∀ c,(cells c).hbar=hbar) (f : InitialSector p (k:=k)) (t : ℝ) :
    jointHamiltonian d cells (sectorGraphTensor p cells f t)=
      ((hbar:ℂ)*Complex.I) • sectorDerivative p cells f t := by
  change jointHamiltonian d cells (∑ n : CountIndex d k,
    inner ℂ (sourceBasis p n) f.1 • orbitGraphTensor cells n.1 t)=_
  simp (config := {congrConsts := false}) only [map_sum,map_smul,orbitGraphTensor_energy cells hbar hhbar]
  rw [sectorDerivative,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact smul_comm _ _ _

/-- The actual P6309 source-input isometry now has an earned strong equation
for the independent sum of printed Hamiltonians, not merely a time label. -/
theorem sector_strong_equation (cells : Fin d→Cell) (hbar : ℝ)
    (hhbar : ∀ c,(cells c).hbar=hbar) (f : InitialSector p (k:=k)) (t : ℝ) :
    JointGeneratorGraph cells (sourceJointIsometry p cells t f)
      (((hbar:ℂ)*Complex.I) • sectorDerivative p cells f t) :=
  ⟨sectorGraphTensor p cells f t,sectorGraphTensor_input p cells f t,
    sectorGraphTensor_energy p cells hbar hhbar f t⟩

def sourceDerivative (hR : 0 < R) (cells : Fin d→Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) : Joint d :=
  sectorDerivative p cells (preparedSource p hR a b N) t

theorem original_source_hasDerivAt (hR : 0 < R) (cells : Fin d→Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    HasDerivAt (jointSource p hR cells a b N) (sourceDerivative p hR cells a b N t) t :=
  sector_hasDerivAt p cells (preparedSource p hR a b N) t

theorem original_source_strong_equation (hR : 0 < R) (cells : Fin d→Cell) (hbar : ℝ)
    (hhbar : ∀ c,(cells c).hbar=hbar) (a b : Fin 4) (N : ℕ) (t : ℝ) :
    JointGeneratorGraph cells (jointSource p hR cells a b N t)
      (((hbar:ℂ)*Complex.I) • sourceDerivative p hR cells a b N t) :=
  sector_strong_equation p cells hbar hhbar (preparedSource p hR a b N) t

/-- Actual source-derived potentials share the given physical hbar, so the
common-unit hypothesis is proved by the existing Cell construction. -/
theorem actual_source_strong_equation {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    let cells := actualSourceCells p hG hM hR hm hc hhbar hweak
    JointGeneratorGraph cells (jointSource p hR cells a b N t)
      (((hbar:ℂ)*Complex.I) • sourceDerivative p hR cells a b N t) := by
  dsimp only
  apply original_source_strong_equation p hR _ hbar (fun _ => rfl)

/-- Exact finite-joint source-input dynamical return, all finite cell counts,
all initial N/N degrees and all real times, retaining infinite pair outputs. -/
theorem actual_finite_joint_source_dynamics {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    let cells := actualSourceCells p hG hM hR hm hc hhbar hweak
    HasDerivAt (jointSource p hR cells a b N)
      (sourceDerivative p hR cells a b N t) t ∧
    JointGeneratorGraph cells (jointSource p hR cells a b N t)
      (((hbar:ℂ)*Complex.I) • sourceDerivative p hR cells a b N t) := by
  dsimp only
  exact ⟨original_source_hasDerivAt p hR _ a b N t,
    actual_source_strong_equation p hG hM hR hm hc hhbar hweak a b N t⟩

end SixBirdsQGGR.Literature.ActualJointGeneratorReturn
end


/-! P6314 SOURCE: actual disjoint normalized indicators turn the literal
printed spatial field polynomial, on every pure finite tensor core input,
into the same finite tensor Hamiltonian. Integration is Bochner integration
after applying the polynomial to a core vector, not integration of unbounded
operators in an invented operator norm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators TensorProduct InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualJointGeneratorReturn.Spatial
open ActualPairOrbit ActualPairOrbit.FieldHilbertJoin
open ActualJointSourceContraction ActualCellSourceReturn
open FiniteTimeScalarAdapter

abbrev Core := SourceField.Core
abbrev End := Module.End ℂ Core

/-- Replacing one tensor leg is linear, with all other legs held fixed. -/
def legPower : (d : ℕ)→(Fin d→Fock)→Fin d→(Fock→ₗ[ℂ] JointPower d) :=
  @Nat.rec (fun d => (Fin d→Fock)→Fin d→(Fock→ₗ[ℂ] JointPower d))
    (fun _ j => Fin.elim0 j)
    (fun d previous f j => Fin.cases
      ((TensorProduct.mk ℂ Fock (JointPower d)).flip (jointPure d (fun i => f i.succ)))
      (fun i => (TensorProduct.mk ℂ Fock (JointPower d) (f 0)).comp
        (previous (fun i => f i.succ) i)) j)

def legJoint {d : ℕ} (f : Fin d→Fock) (j : Fin d) : Fock→ₗ[ℂ] Joint d :=
  (UniformSpace.Completion.toComplₗᵢ : JointPower d→ₗᵢ[ℂ] Joint d).toLinearMap.comp
    (legPower d f j)

theorem insertion_eq_sumLeg : ∀ d (f g : Fin d→Fock),
    insertion d f g=∑ j,legPower d f j (g j)
  | 0,_,_ => by simp (config := {congrConsts := false}) [insertion]
  | d+1,f,g => by
    rw [Fin.sum_univ_succ]
    change g 0 ⊗ₜ[ℂ] jointPure d (fun i => f i.succ)+
      f 0 ⊗ₜ[ℂ] insertion d (fun i => f i.succ) (fun i => g i.succ)=
      g 0 ⊗ₜ[ℂ] jointPure d (fun i => f i.succ)+
        ∑ i,f 0 ⊗ₜ[ℂ] legPower d (fun i => f i.succ) i (g i.succ)
    rw [insertion_eq_sumLeg,TensorProduct.tmul_sum]

theorem completedInsertion_eq_sumLeg {d : ℕ} (f g : Fin d→Fock) :
    completedInsertion f g=∑ j,legJoint f j (g j) := by
  change (UniformSpace.Completion.toComplₗᵢ : JointPower d→ₗᵢ[ℂ] Joint d)
    (insertion d f g)=_
  rw [insertion_eq_sumLeg,map_sum]
  rfl

def legOperator {d : ℕ} (f : Fin d→ Core) (j : Fin d) : End→ₗ[ℂ] Joint d where
  toFun O := legJoint (fun c => inclusion (f c)) j (inclusion (O (f j)))
  map_add' O P := by simp (config := {congrConsts := false}) only [LinearMap.add_apply,map_add]
  map_smul' a O := by simp (config := {congrConsts := false}) only [LinearMap.smul_apply,map_smul,RingHom.id_apply]

private theorem legOperator_sub {d : ℕ} (f : Fin d → Core) (j : Fin d) (O P : End) :
    legOperator f j (O-P)=legOperator f j O-legOperator f j P := by
  calc
    _=legOperator f j (O+(-1:ℂ) • P) := congrArg (legOperator f j) (by module)
    _=legOperator f j O+(-1:ℂ) • legOperator f j P := by rw [map_add,map_smul]
    _=_ := by module

/-- Exact sequential two-leg action of O_j P_k on a pure core tensor.
At equal legs the actual operator composition is retained. -/
def twoLeg {d : ℕ} (f : Fin d→ Core) (j k : Fin d) (O P : End) : Joint d :=
  if j=k then legOperator f j (O*P) else
    completeJoint (fun c => inclusion
      (if c=j then O (f j) else if c=k then P (f k) else f c))

def coreGraph (s : Cell) (f : Core) : localGraph s :=
  ⟨(inclusion f,inclusion (SourceField.fullHamiltonian s.m s.c s.hbar s.Phi f)),
    source_full_graph s f⟩

def coreGraphPure {d : ℕ} (cells : Fin d→Cell) (f : Fin d→ Core) : GraphTensor d cells :=
  graphPure d cells (fun j => coreGraph (cells j) (f j))

theorem coreGraphPure_input {d : ℕ} (cells : Fin d→Cell) (f : Fin d→ Core) :
    jointInput d cells (coreGraphPure cells f)=completeJoint (fun j => inclusion (f j)) := by
  change (↑(tensorInput d cells (graphPure d cells _)) : Joint d)=_
  rw [tensorInput_graphPure]
  rfl

theorem coreGraphPure_energy {d : ℕ} (cells : Fin d→Cell) (f : Fin d→ Core) :
    jointHamiltonian d cells (coreGraphPure cells f)=
      ∑ j,legOperator f j
        (SourceField.fullHamiltonian (cells j).m (cells j).c (cells j).hbar (cells j).Phi) := by
  change (↑(tensorHamiltonian d cells (graphPure d cells _)) : Joint d)=_
  rw [tensorHamiltonian_graphPure]
  exact completedInsertion_eq_sumLeg _ _

variable {d : ℕ} {R : ℝ} {centers : Fin 4→Source.Space}
variable (p : BallPartition R centers (Fin d))

/-- Squared normalized real indicator, independently specified in physical space. -/
def weight (j : Fin d) (x : Source.Space) : ℝ :=
  (p.cell j).indicator (fun _ => 1/cellMass p j) x
def potentialWeight (G M : ℝ) (j : Fin d) (x : Source.Space) : ℝ :=
  (p.cell j).indicator (fun x => Source.potential G M R centers x/cellMass p j) x

theorem cellRaw_square (j : Fin d) (x : Source.Space) :
    cellRaw p j x*cellRaw p j x=(weight p j x:ℂ) := by
  change ((p.cell j).indicator (fun _ => 1/(Real.sqrt (cellMass p j):ℂ)) x)*
    ((p.cell j).indicator (fun _ => 1/(Real.sqrt (cellMass p j):ℂ)) x)=_
  by_cases hx : x∈p.cell j
  · simp (config := {congrConsts := false}) only [weight,Set.indicator_of_mem hx]
    have hs : (Real.sqrt (cellMass p j):ℂ)^2=(cellMass p j:ℂ) := by
      exact_mod_cast Real.sq_sqrt (cell_mass_pos p j).le
    rw [one_div_mul_one_div,← pow_two,hs]
    simp (config := {congrConsts := false}) only [Complex.ofReal_div,Complex.ofReal_one]
  · simp (config := {congrConsts := false}) [weight,hx]

theorem cellRaw_cross_zero (j k : Fin d) (hjk : j≠k) (x : Source.Space) :
    cellRaw p j x*cellRaw p k x=0 := by
  change ((p.cell j).indicator (fun _ => 1/(Real.sqrt (cellMass p j):ℂ)) x)*
    ((p.cell k).indicator (fun _ => 1/(Real.sqrt (cellMass p k):ℂ)) x)=0
  by_cases hx : x∈p.cell j
  · have hk : x∉p.cell k := fun hk => Set.disjoint_left.mp (p.disjoint j k hjk) hx hk
    simp (config := {congrConsts := false}) [hk]
  · simp (config := {congrConsts := false}) [hx]

theorem double_field_diagonal (V : Fin d→Fin d→Joint d) (x : Source.Space) :
    (∑ j,∑ k,(cellRaw p j x*cellRaw p k x) • V j k)=
      ∑ j,(weight p j x:ℂ) • V j j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [cellRaw_square]
  · intro k _ hkj
    rw [cellRaw_cross_zero p j k hkj.symm,zero_smul]
  · simp (config := {congrConsts := false})

theorem weight_integral (j : Fin d) : (∫ x,weight p j x)=1 := by
  change (∫ x,(p.cell j).indicator (fun _ => 1/cellMass p j) x)=1
  rw [integral_indicator_const _ (p.measurable j)]
  change cellMass p j*(1/cellMass p j)=1
  exact mul_one_div_cancel (cell_mass_pos p j).ne'

theorem potentialWeight_integral (G M : ℝ) (j : Fin d) :
    (∫ x,potentialWeight p G M j x)=cellPotential p G M j := by
  change (∫ x,(p.cell j).indicator (fun x => Source.potential G M R centers x/cellMass p j) x)=_
  rw [integral_indicator (p.measurable j),integral_div]
  rfl

theorem weight_integrable (j : Fin d) : Integrable (weight p j) := by
  apply IntegrableOn.integrable_indicator _ (p.measurable j)
  exact integrableOn_const (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono (p.inBall j)))

theorem potentialWeight_integrable {G M : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (j : Fin d) : Integrable (potentialWeight p G M j) :=
  IntegrableOn.integrable_indicator
    ((actual_potential_integrable p hG hM hR j).div_const (cellMass p j)) (p.measurable j)

/-- Literal rest-frequency spatial field polynomial applied to a pure core
tensor. Products use their ordered two-leg actions; no sum-Hamiltonian field
is supplied. All cell mode factors are the actual normalized indicators. -/
def spatialDensity (f : Fin d→ Core) (G M m c hbar : ℝ) (x : Source.Space) : Joint d :=
  ((m*c^2:ℝ):ℂ) •
    (∑ j,(cellRaw p j x*cellRaw p j x) • legOperator f j SourceField.number)+
  ((4*Source.potential G M R centers x/c^2:ℝ):ℂ) •
    (∑ j,∑ k,(cellRaw p j x*cellRaw p k x) •
      (twoLeg f j k (SourceField.pi m c) (SourceField.piDagger m c)-
        ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
          twoLeg f j k (SourceField.phiDagger m hbar) (SourceField.phi m hbar)))

def freeLeg (f : Fin d→ Core) (m c : ℝ) (j : Fin d) : Joint d :=
  ((m*c^2:ℝ):ℂ) • legOperator f j SourceField.number
def gravityLeg (f : Fin d→ Core) (m : ℝ) (j : Fin d) : Joint d :=
  (m:ℂ) • legOperator f j (SourceField.number+1-(3:ℂ) • SourceField.pair)

/-- The literal field products diagonalize because the ACTUAL spatial
indicators are disjoint; then accepted local normal ordering is applicable. -/
theorem spatialDensity_diagonal (f : Fin d→ Core) {G M m c hbar : ℝ}
    (hm : 0 < m) (hc : c≠0) (hhbar : hbar≠0) (x : Source.Space) :
    spatialDensity p f G M m c hbar x=
      ∑ j,((weight p j x:ℂ) • freeLeg f m c j+ (potentialWeight p G M j x:ℂ) • gravityLeg f m j) := by
  have hn (j : Fin d) := congrArg (legOperator f j)
    (SourceField.source_interaction_normal_order hm hc hhbar
      (Source.potential G M R centers x))
  have hlocal (j : Fin d) :
      ((4*Source.potential G M R centers x/c^2:ℝ):ℂ) •
        (legOperator f j (SourceField.pi m c*SourceField.piDagger m c)-
          ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
            legOperator f j (SourceField.phiDagger m hbar*SourceField.phi m hbar))=
      ((Source.potential G M R centers x:ℝ):ℂ) • gravityLeg f m j := by
    have hh := hn j
    change legOperator f j
      (((4*Source.potential G M R centers x/c^2:ℝ):ℂ) •
        (SourceField.pi m c*SourceField.piDagger m c-
          ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
            (SourceField.phiDagger m hbar*SourceField.phi m hbar)))=_ at hh
    rw [map_smul,legOperator_sub,map_smul] at hh
    simpa (config := {congrConsts := false}) only [map_smul,gravityLeg,Complex.ofReal_mul,smul_smul,mul_comm]
      using hh
  rw [spatialDensity,double_field_diagonal]
  simp (config := {congrConsts := false}) only [cellRaw_square,twoLeg,if_pos rfl,ite_true]
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm _ _ (_-_),hlocal]
  have hw : (weight p j x:ℂ)*(Source.potential G M R centers x:ℂ)=
      (potentialWeight p G M j x:ℂ) := by
    by_cases hx : x∈p.cell j
    · simp (config := {congrConsts := false}) only [weight,potentialWeight,Set.indicator_of_mem hx]
      push_cast
      ring
    · simp (config := {congrConsts := false}) [weight,potentialWeight,hx]
  simp (config := {congrConsts := false}) only [freeLeg,smul_smul,hw]
  module

/-- Actual Bochner spatial integral -> sum of the literal local full fields,
proved on every pure finite tensor core. No unbounded operator integral norm
or physical Hamiltonian=sum premise is introduced. -/
theorem spatial_integral_eq_local_sum (f : Fin d→ Core) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : c≠0) (hhbar : hbar≠0) :
    (∫ x,spatialDensity p f G M m c hbar x)=
      ∑ j,legOperator f j (SourceField.fullHamiltonian m c hbar (cellPotential p G M j)) := by
  simp_rw (config := {congrConsts := false}) [spatialDensity_diagonal p f hm hc hhbar]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have hw : Integrable (fun x => (weight p j x:ℂ) • freeLeg f m c j) :=
      (weight_integrable p j).ofReal.smul_const _
    have hp : Integrable (fun x => (potentialWeight p G M j x:ℂ) • gravityLeg f m j) :=
      (potentialWeight_integrable p hG hM hR j).ofReal.smul_const _
    rw [integral_add hw hp,integral_smul_const,integral_smul_const,
      integral_complex_ofReal (f:=weight p j),
      integral_complex_ofReal (f:=potentialWeight p G M j),weight_integral,potentialWeight_integral,
      Complex.ofReal_one,one_smul]
    rw [SourceField.source_full_hamiltonian hm hc hhbar]
    simp (config := {congrConsts := false}) only [freeLeg,gravityLeg,legOperator_sub,map_add,map_smul,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_neg]
    module
  · intro j _
    exact ((weight_integrable p j).ofReal.smul_const _).add
      ((potentialWeight_integrable p hG hM hR j).ofReal.smul_const _)

/-- The SAME joint Hamiltonian graph extends the independently integrated
spatial polynomial on its actual finite pure core. -/
theorem actual_spatial_integral_graph (f : Fin d→ Core) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) :
    let cells := actualSourceCells p hG hM hR hm hc hhbar hweak
    JointGeneratorGraph cells (completeJoint (fun j => inclusion (f j)))
      (∫ x,spatialDensity p f G M m c hbar x) := by
  dsimp only
  refine ⟨coreGraphPure _ f,coreGraphPure_input _ f,?_⟩
  rw [coreGraphPure_energy,spatial_integral_eq_local_sum p f hG hM hR hm hc.ne' hhbar.ne']
  rfl

/-- Compatibility with EVERY finite pure-tensor relation: the integrated
printed polynomial is well-defined on the actual included tensor core, not
merely on a choice of source expansion. -/
theorem spatial_integral_respects_tensor_relations
    {ι : Type} [Fintype ι] (a : ι→ℂ) (f : ι→Fin d→ Core) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (hz : (∑ i,a i • completeJoint (fun j => inclusion (f i j)))=0) :
    (∑ i,a i • (∫ x,spatialDensity p (f i) G M m c hbar x))=0 := by
  let cells := actualSourceCells p hG hM hR hm hc hhbar hweak
  let v : GraphTensor d cells := ∑ i,a i • coreGraphPure cells (f i)
  have hv : jointInput d cells v=0 := by
    simpa (config := {congrConsts := false}) only [v,map_sum,map_smul,coreGraphPure_input] using hz
  have hv0 : v=0 := jointInput_injective d cells (hv.trans (map_zero _).symm)
  have hH (i : ι) : jointHamiltonian d cells (coreGraphPure cells (f i))=
      ∫ x,spatialDensity p (f i) G M m c hbar x := by
    rw [coreGraphPure_energy,spatial_integral_eq_local_sum p (f i)
      hG hM hR hm hc.ne' hhbar.ne']
    rfl
  calc
    _ = jointHamiltonian d cells v := by simp (config := {congrConsts := false}) only [v,map_sum,map_smul,hH]
    _ = 0 := by rw [hv0,map_zero]

end SixBirdsQGGR.Literature.ActualJointGeneratorReturn.Spatial
end
