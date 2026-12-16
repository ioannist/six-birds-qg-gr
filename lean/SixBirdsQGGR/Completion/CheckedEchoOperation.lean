import SixBirdsQGGR.Completion.CheckedDilationClocks

/-! The two triggers are sorted separately at each lab without reading the
branch label. Only the timings depend on that label. A reversible imprint
of the final clocks uses one orthogonal state per distinct record among
the two possible histories. The order qubit itself is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process
open scoped Classical
open Mediation.Classification

def fired (s : ForceSource) (b : ℝ) (c i : Qubit) (a d : LocalPrimitive) :=
  if trigger s b c i 0 ≤ trigger s b c i 1 then d.matrix * a.matrix
  else a.matrix * d.matrix

def byTime (s : ForceSource) (b : ℝ) (u : TemporalSource) (c : Qubit) :=
  fired s b c 0 u.a1 u.b1 ⊗ₖ fired s b c 1 u.a2 u.b2

theorem on_order {s : ForceSource} (hs : UnitSource s) (u : TemporalSource) :
    byTime s 1 u = orderBranch u := by
  funext c
  fin_cases c <;> norm_num [byTime,fired,reversal hs,orderBranch]

theorem off_order (s : ForceSource) (u : TemporalSource) (c : Qubit) :
    byTime s 0 u c = orderBranch u 0 := by
  simp [byTime,fired,no_delay,orderBranch]

def clockOp (s : ForceSource) (u : TemporalSource) :=
  ControlledSchur.controlled (byTime s 1 u)

theorem at_power {s : ForceSource} (hs : UnitSource s)
    {u : TemporalSource} (hu : ZychPrimitiveLaw u) : clockOp s u = u.operation := by
  rw [clockOp,on_order hs,← hu.1]

abbrev Joint := Qubit × Path

def tag (R : Qubit → Record) (c : Qubit) : Qubit := if R c = R 0 then 0 else 1

theorem faithful (R : Qubit → Record) (c d : Qubit) :
    tag R c = tag R d ↔ R c = R d := by
  fin_cases c <;> fin_cases d <;> simp [tag]
  grind

def imprint (R : Qubit → Record) : CMatrix (Joint × Qubit) Joint :=
  fun i j => if i.1 = j then (if i.2 = tag R j.1 then 1 else 0) else 0

theorem imprint_valid (R : Qubit → Record) : IsEncoding (imprint R) := by
  unfold IsEncoding
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,imprint,mul_ite,
      apply_ite (star : ℂ → ℂ)]
  · simp [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,imprint,mul_ite,
      apply_ite (star : ℂ → ℂ),h,Ne.symm h]

def discard (R : Qubit → Record) (X : CMatrix Joint Joint) :=
  partialTraceRight (imprint R * X * (imprint R)ᴴ)

theorem discard_entry (R : Qubit → Record) (X : CMatrix Joint Joint) (i j : Joint) :
    discard R X i j = if R i.1 = R j.1 then X i j else 0 := by
  simp only [← faithful R]
  simp [discard,partialTraceRight,Matrix.mul_apply,imprint,conjTranspose_apply,
    apply_ite (star : ℂ → ℂ),ite_mul,mul_ite]
  split_ifs <;> grind

theorem without_echo {s : ForceSource} (hs : UnitSource s) (X : CMatrix Joint Joint)
    (i j : Joint) : discard (initialRecord s) X i j = if i.1 = j.1 then X i j else 0 := by
  simp only [discard_entry,(exposed hs).eq_iff]

theorem exact_echo (s : ForceSource) (X : CMatrix Joint Joint) :
    discard (echoRecord s) X = X := by
  ext i j
  rw [discard_entry,erased,erased,if_pos rfl]

/-- On the full operator space, including every off-diagonal block. -/
theorem echo_action {s : ForceSource} (hs : UnitSource s)
    {u : TemporalSource} (hu : ZychPrimitiveLaw u) (X : CMatrix Joint Joint) :
    discard (echoRecord s) (clockOp s u * X * (clockOp s u)ᴴ) =
      u.operation * X * u.operationᴴ := by
  rw [exact_echo,at_power hs hu]

def SharedImplementation (m : Model) {hs : UnitSource m.force}
    (l : Fin m.core.primitiveCount → List (Pulse (Fin m.core.mediatorSize))) : Prop :=
  ∃ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
    m.core.order = .shared rest e ∧
    ProcessEmbedding.circuit (implemented hs m.core.alphabet l 1) m.temporalWord =
      (clockOp m.force m.temporal ⊗ₖ (1 : CMatrix (Fin rest) (Fin rest))).submatrix
        (sharedLayout m e) (sharedLayout m e)

theorem shared_return (m : Model) (hs : UnitSource m.force)
    (hu : ZychPrimitiveLaw m.temporal) (hw : SharedWordLaw m) :
    ∃ l, Installed hs m.core.alphabet l ∧ SharedImplementation m (hs := hs) l := by
  obtain ⟨l,hl⟩ := install hs m.core.alphabet
  obtain ⟨r,e,hg,he⟩ := hw
  refine ⟨l,hl,r,e,hg,?_⟩
  rw [(hl.2 _).1,at_power hs hu,he]

end SixBirdsQGGR.Completion.Gravity
