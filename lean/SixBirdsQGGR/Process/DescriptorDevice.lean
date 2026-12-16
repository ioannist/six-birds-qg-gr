import SixBirdsQGGR.Process.QuantumFinalCompletion
import SixBirdsQGGR.Process.OperationReports

/-! A finite-dimensional real-coordinate device-description model. The nominal
CP labels are classical descriptors; actual devices update this whole memory.
No calibrated subsystem meaning, affine GPT realization, or unknown-oracle
implementation is asserted. Each lab receives one instrument input, emits its
original report, and stores only its selected finite Choi descriptor. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
open LocalOperation Operational.History.Output

structure Source where
  target : Qubit → ℂ
  normalized : Normalized target
  control : Density Qubit

abbrev Descriptor := {M : Choi // M.PosSemidef}

def zeroDescriptor : Descriptor := ⟨0,Matrix.PosSemidef.zero⟩
def fallback : Density Final := Density.tensor (sectorDensity 0) (sectorDensity 0)

inductive Phase | fresh | afterA | afterB | final deriving DecidableEq, Fintype

def phaseCode : Phase → ℝ
  | .fresh => 0 | .afterA => 1 | .afterB => 2 | .final => 3

def orderCode (ab : Bool) : ℝ := if ab then 1 else 0

@[ext] structure Memory where
  source : Source
  phase : Phase
  order : Bool
  left : Descriptor
  right : Descriptor
  finalState : Density Final

abbrev Ambient := (Qubit → ℂ) × CMatrix Qubit Qubit × ℝ × ℝ × Choi × Choi × CMatrix Final Final

def coordinates (s : Memory) : Ambient :=
  (s.source.target,s.source.control.matrix,phaseCode s.phase,orderCode s.order,
    s.left.val,s.right.val,s.finalState.matrix)

theorem ambient_finite_dimensional : FiniteDimensional ℝ Ambient := inferInstance

private theorem density_injective {I : Type} [Fintype I] :
    Function.Injective (Density.matrix (ι:=I)) := by
  rintro ⟨x,hx,tx⟩ ⟨y,hy,ty⟩ h
  cases h
  rfl

private theorem source_ext (s t : Source) (h : s.target=t.target)
    (hρ : s.control.matrix=t.control.matrix) : s=t := by
  obtain ⟨ψ,hψ,ρ⟩ := s
  obtain ⟨φ,hφ,τ⟩ := t
  dsimp at h hρ
  have hc := density_injective hρ
  cases h
  cases hc
  rfl

theorem coordinates_injective : Function.Injective coordinates := by
  intro s t h
  simp only [coordinates,Prod.mk.injEq] at h
  rcases h with ⟨hψ,hρ,hp,ho,hM,hN,hF⟩
  have hphase : s.phase=t.phase := by
    cases hs:s.phase <;> cases ht:t.phase <;> simp_all [phaseCode]
  have horder : s.order=t.order := by
    cases hs:s.order <;> cases ht:t.order <;> simp_all [orderCode]
  exact Memory.ext (source_ext _ _ hψ hρ) hphase horder
    (Subtype.ext hM) (Subtype.ext hN) (density_injective hF)

/-- The source chooses the order before either instrument input exists. -/
def orderWeight (p : Source) (ab : Bool) : ℝ :=
  if ab then (p.control.matrix 0 0).re else 1-(p.control.matrix 0 0).re

theorem orderWeight_nonnegative (p : Source) (ab : Bool) : 0≤orderWeight p ab := by
  cases ab
  · exact sub_nonneg.mpr (control_weight_interval p.control).2
  · exact (control_weight_interval p.control).1

theorem orderWeight_normalized (p : Source) : (∑ ab:Bool,orderWeight p ab)=1 := by
  simp [orderWeight]

def prepare (p : Source) (ab : Bool) : Memory :=
  ⟨p,.fresh,ab,zeroDescriptor,zeroDescriptor,fallback⟩

def reset (_s : Memory) (p : Source) (ab : Bool) : Memory := prepare p ab

theorem reset_independent (s t : Memory) (p : Source) (ab : Bool) :
    reset s p ab=reset t p ab := rfl

theorem reset_composition (s : Memory) (p q : Source) (ab cd : Bool) :
    reset (reset s p ab) q cd=reset s q cd := rfl

structure Instrument (A : Type) [Fintype A] where
  operation : A → Descriptor
  complete : ChoiTP (∑ a,(operation a).val)

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def first (p : Source) (M : Descriptor) : ℝ :=
  (bornLab M.val identityChoi (labAB p.target)).re

def second (p : Source) (M : Descriptor) (J : Instrument B) (b : B) : ℝ :=
  conditional (fun b => orderAB p.target M.val (J.operation b).val) b

theorem first_nonnegative (p : Source) (M : Descriptor) : 0≤first p M :=
  bornLab_AB_nonnegative _ _ _ M.property identityChoi_positive

theorem first_normalized (p : Source) (I : Instrument A) :
    (∑ a,first p (I.operation a))=1 := by
  simpa only [first,firstAB] using firstAB_normalized p.target p.normalized
    (fun _ : Unit => fun a => (I.operation a).val) (fun _ => I.complete) ()

theorem second_nonnegative (p : Source) (M : Descriptor) (J : Instrument B) (b : B) :
    0≤second p M J b :=
  conditional_nonnegative _ (fun b => bornLab_AB_nonnegative _ _ _ M.property (J.operation b).property) b

theorem second_normalized (p : Source) (M : Descriptor) (J : Instrument B) :
    (∑ b,second p M J b)=1 := conditional_normalized _

theorem sequential_return (p : Source) (M : Descriptor) (J : Instrument B) (b : B) :
    first p M*second p M J b=orderAB p.target M.val (J.operation b).val := by
  have hm := orderAB_marginal p.target
    (fun _ : Unit => fun _ : Unit => M.val)
    (fun _ : Unit => fun b => (J.operation b).val) (fun _ => J.complete) () () ()
  change (∑ b,orderAB p.target M.val (J.operation b).val)=first p M at hm
  rw [← hm]
  exact conditional_return _
    (fun b => bornLab_AB_nonnegative _ _ _ M.property (J.operation b).property) b

/-- Final state is a function only of the two stored finite descriptors and source;
it contains no chosen F setting or future protocol. -/
def finish (p : Source) (ab : Bool) (M N : Descriptor) : Memory :=
  ⟨p,.final,ab,M,N,normalizedOutput (processOutput M.val N.val (switch p.target p.control.matrix))
    (processOutput_positive _ _ _ M.property N.property (switch_positive p.target p.control)) fallback⟩

def afterA (p : Source) (ab : Bool) (M : Descriptor) : Memory :=
  ⟨p,.afterA,ab,M,zeroDescriptor,fallback⟩

def afterB (p : Source) (ab : Bool) (N : Descriptor) : Memory :=
  ⟨p,.afterB,ab,zeroDescriptor,N,fallback⟩

/-- A single instrument input produces its actual original report a. -/
def callA (s : Memory) (I : Instrument A) (a : A) : Option (ℝ × Memory) :=
  match s.phase with
  | .fresh => if s.order then some (first s.source (I.operation a),afterA s.source s.order (I.operation a)) else none
  | .afterB => some (second s.source s.right I a,finish s.source s.order (I.operation a) s.right)
  | _ => none

def callB (s : Memory) (J : Instrument B) (b : B) : Option (ℝ × Memory) :=
  match s.phase with
  | .fresh => if s.order then none else some (first s.source (J.operation b),afterB s.source s.order (J.operation b))
  | .afterA => some (second s.source s.left J b,finish s.source s.order s.left (J.operation b))
  | _ => none

theorem callA_once (s : Memory) (I : Instrument A) (a : A) (q : ℝ) (t : Memory)
    (h : callA s I a=some (q,t)) (K : Instrument B) (b : B) : callA t K b=none := by
  cases hp:s.phase <;> cases ho:s.order <;> simp [callA,hp,ho] at h <;>
    obtain ⟨_,rfl⟩ := h <;> rfl

theorem callB_once (s : Memory) (J : Instrument B) (b : B) (q : ℝ) (t : Memory)
    (h : callB s J b=some (q,t)) (K : Instrument A) (a : A) : callB t K a=none := by
  cases hp:s.phase <;> cases ho:s.order <;> simp [callB,hp,ho] at h <;>
    obtain ⟨_,rfl⟩ := h <;> rfl

/-- Erase only the internally chosen order bit; both public reports remain arguments. -/
def twoCallOutput (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) : CMatrix Final Final :=
  (orderWeight p true * (first p (I.operation a)*second p (I.operation a) J b) +
    orderWeight p false * (first p (J.operation b)*second p (J.operation b) I a)) •
      (finish p true (I.operation a) (J.operation b)).finalState.matrix

theorem twoCallOutput_return (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    twoCallOutput p I J a b=processOutput (I.operation a).val (J.operation b).val
      (switch p.target p.control.matrix) := by
  simp only [twoCallOutput,sequential_return,orderWeight,if_true,Bool.false_eq_true,if_false]
  have hm := finalOutput_mass p.target p.control
    (fun _ : Unit => fun a => (I.operation a).val)
    (fun _ : Unit => fun b => (J.operation b).val) () () a b
  have hswap : orderAB p.target (J.operation b).val (I.operation a).val=
      orderBA p.target (I.operation a).val (J.operation b).val := by
    exact congrArg Complex.re (bornLab_BA_swap p.target (I.operation a).val (J.operation b).val).symm
  rw [hswap,← hm]
  simpa only [finish,finalOutput] using normalizedOutput_return
    (processOutput (I.operation a).val (J.operation b).val (switch p.target p.control.matrix))
    (processOutput_positive _ _ _ (I.operation a).property (J.operation b).property
      (switch_positive p.target p.control)) fallback

end SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
