import SixBirdsQGGR.Process.DescriptorDevice
import SixBirdsQGGR.Process.OriginalCombReportedSelectors

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
open LocalOperation Operational.History.Output
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem AB_first_input (p : Source) (I : Instrument A) (a : A) :
    callA (prepare p true) I a=some (first p (I.operation a),afterA p true (I.operation a)) := rfl

theorem AB_second_input (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    callB (afterA p true (I.operation a)) J b=
      some (second p (I.operation a) J b,finish p true (I.operation a) (J.operation b)) := rfl

theorem BA_first_input (p : Source) (J : Instrument B) (b : B) :
    callB (prepare p false) J b=some (first p (J.operation b),afterB p false (J.operation b)) := rfl

theorem BA_second_input (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    callA (afterB p false (J.operation b)) I a=
      some (second p (J.operation b) I a,finish p false (I.operation a) (J.operation b)) := rfl

/-- Evaluate the two actual input transitions. Original report labels a/b are
outputs of their respective single input, never hidden Kraus indices. -/
def runAB (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) : CMatrix Final Final :=
  match callA (prepare p true) I a with
  | none => 0
  | some (qa,s) => match callB s J b with
    | none => 0
    | some (qb,t) => (qa*qb) • t.finalState.matrix

def runBA (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) : CMatrix Final Final :=
  match callB (prepare p false) J b with
  | none => 0
  | some (qb,s) => match callA s I a with
    | none => 0
    | some (qa,t) => (qb*qa) • t.finalState.matrix

theorem runAB_formula (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    runAB p I J a b=(first p (I.operation a)*second p (I.operation a) J b) •
      (finish p true (I.operation a) (J.operation b)).finalState.matrix := rfl

theorem runBA_formula (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    runBA p I J a b=(first p (J.operation b)*second p (J.operation b) I a) •
      (finish p false (I.operation a) (J.operation b)).finalState.matrix := rfl

theorem final_state_order_independent (p : Source) (ab cd : Bool) (M N : Descriptor) :
    (finish p ab M N).finalState=(finish p cd M N).finalState := rfl

def execute (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) : CMatrix Final Final :=
  orderWeight p true • runAB p I J a b + orderWeight p false • runBA p I J a b

theorem execute_two_calls (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    execute p I J a b=twoCallOutput p I J a b := by
  simp only [execute,runAB_formula,runBA_formula]
  rw [final_state_order_independent p false true]
  simp only [smul_smul,← add_smul]
  rfl

theorem execute_return (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    execute p I J a b=processOutput (I.operation a).val (J.operation b).val
      (switch p.target p.control.matrix) := by
  rw [execute_two_calls,twoCallOutput_return]

/-- A final-party CP outcome updates the one prepared quantum F density.
Its public mass is emitted; a complete fallback keeps zero histories declared. -/
def finalMass (s : Memory) (g : History Final Final) : ℝ :=
  CausalCompletion.mass (g.output s.finalState.matrix)

def conditionFinal (s : Memory) (g : History Final Final) : Memory :=
  {s with finalState := (normalizedOutput (g.output s.finalState.matrix)
    (krausMap_positive g.operator _ s.finalState.positive) fallback)}

def callFinal (s : Memory) (g : History Final Final) : Option (ℝ×Memory) :=
  if s.phase=.final then some (finalMass s g,conditionFinal s g) else none

theorem finalMass_nonnegative (s : Memory) (g : History Final Final) : 0≤finalMass s g :=
  psd_real_trace_nonneg _ (krausMap_positive g.operator _ s.finalState.positive)

theorem final_branch_return (s : Memory) (g : History Final Final) :
    finalMass s g • (conditionFinal s g).finalState.matrix=g.output s.finalState.matrix :=
  by
    simpa only [finalMass,conditionFinal] using normalizedOutput_return
      (g.output s.finalState.matrix)
      (krausMap_positive g.operator _ s.finalState.positive) fallback

theorem final_complete_sum (s : Memory) (G : A → History Final Final) (hc : (forget G).complete) :
    (∑ a,finalMass s (G a))=1 := by
  simp only [finalMass,CausalCompletion.mass,← Complex.re_sum,← Matrix.trace_sum,← forget_output]
  change (Matrix.trace (krausMap (forget G).operator s.finalState.matrix)).re=1
  rw [trace_krausMap _ hc,s.finalState.trace_one]
  rfl

theorem final_preserves_phase (s : Memory) (g : History Final Final) :
    (conditionFinal s g).phase=s.phase := rfl

theorem final_forbids_labs (s : Memory) (hp : s.phase=.final) (g : History Final Final)
    (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    callA (conditionFinal s g) I a=none ∧ callB (conditionFinal s g) J b=none := by
  simp [callA,callB,conditionFinal,hp]

def wordLinear : List (History Final Final) → CMatrix Final Final →ₗ[ℝ] CMatrix Final Final
  | [] => LinearMap.id
  | g::u => (wordLinear u).comp ((OriginalClosedComb.historyLinear g).restrictScalars ℝ)

def finalWord (s : Memory) : List (History Final Final) → ℝ × Memory
  | [] => (1,s)
  | g::u => let t:=conditionFinal s g
            let r:=finalWord t u
            (finalMass s g*r.1,r.2)

theorem finalWord_return (s : Memory) (u : List (History Final Final)) :
    (finalWord s u).1 • (finalWord s u).2.finalState.matrix=wordLinear u s.finalState.matrix := by
  induction u generalizing s with
  | nil => simp [finalWord,wordLinear]
  | cons g u ih =>
    change (finalMass s g * (finalWord (conditionFinal s g) u).1) •
      (finalWord (conditionFinal s g) u).2.finalState.matrix=
        wordLinear u (g.output s.finalState.matrix)
    rw [mul_smul,ih]
    have he := (wordLinear u).map_smul (finalMass s g) (conditionFinal s g).finalState.matrix
    rw [← he,final_branch_return]

theorem wordLinear_append (u v : List (History Final Final)) :
    wordLinear (u++v)=(wordLinear v).comp (wordLinear u) := by
  induction u with
  | nil => simp [wordLinear]
  | cons g u ih => simp [wordLinear,ih,LinearMap.comp_assoc]

end SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
