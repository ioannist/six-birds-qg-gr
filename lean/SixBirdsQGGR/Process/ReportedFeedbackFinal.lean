import SixBirdsQGGR.Process.ReportedFeedbackLocality

/-! Complete tripartite extension with the actual sixteen trusted final POVMs.
Every public A/B/F outcome is retained. The impossible bare-wire reduction is
not caused by omitting a final instrument or by postselecting its outcome. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.ReportedFeedback
open LocalOperation

def finishOperator (i : Qubit) : CMatrix Final Qubit := Matrix.single (0,0) i 1
def finish : History Qubit Final := ofFamily finishOperator

theorem finish_complete : finish.complete := by
  change finish.effect=1
  rw [finish,ofFamily_effect]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finishOperator,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.single_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]

theorem finish_trace (X : CMatrix Qubit Qubit) : Matrix.trace (finish.output X)=Matrix.trace X := by
  rw [finish,ofFamily_output]
  exact trace_krausMap _ ((ofFamily_effect _).symm.trans finish_complete) X

def finalOutput (r s : LocalFrame.Setting) (a b : Qubit) (X : CMatrix Qubit Qubit) : CMatrix Final Final :=
  finish.output (output r s a b X)

def finalProbability (r s t : LocalFrame.Setting) (a b f : Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect t f*finalOutput r s a b LocalOperation.Controls.zeroState)

theorem final_positive (r s : LocalFrame.Setting) (a b : Qubit)
    (X : CMatrix Qubit Qubit) (hX : X.PosSemidef) : (finalOutput r s a b X).PosSemidef :=
  krausMap_positive _ _ (output_positive r s a b X hX)

theorem final_nonnegative (r s t : LocalFrame.Setting) (a b f : Qubit) :
    0≤finalProbability r s t a b f :=
  trace_psd_pairing _ _ (LocalFrame.final_positive t f)
    (final_positive r s a b _ LocalOperation.Controls.zero_positive)

theorem final_forget (r s t : LocalFrame.Setting) (a b : Qubit) :
    (∑ f:Qubit,finalProbability r s t a b f)=probability r s a b := by
  simp only [finalProbability,← Matrix.trace_sum,← Matrix.sum_mul]
  rw [LocalFrame.final_complete,Matrix.one_mul,finalOutput,finish_trace]
  rfl

theorem final_normalized (r s t : LocalFrame.Setting) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,finalProbability r s t a b f)=1 := by
  simp_rw [final_forget]
  exact probability_normalized r s

theorem final_bound (r s t : LocalFrame.Setting) (a b f : Qubit) :
    finalProbability r s t a b f≤1 := by
  have hp (p:Qubit×Qubit×Qubit) : 0≤finalProbability r s t p.1 p.2.1 p.2.2 := final_nonnegative r s t _ _ _
  have h := Finset.single_le_sum (s:=Finset.univ) (fun p _ => hp p) (Finset.mem_univ (a,b,f))
  simpa only [Fintype.sum_prod_type,final_normalized] using h

theorem final_marginal_zero (t : LocalFrame.Setting) :
    (∑ a:Qubit,∑ f:Qubit,finalProbability 0 0 t a 0 f)=1/4 := by
  simp_rw [final_forget]
  exact marginal_zero

theorem final_marginal_two (t : LocalFrame.Setting) :
    (∑ a:Qubit,∑ f:Qubit,finalProbability 2 0 t a 0 f)=0 := by
  simp_rw [final_forget]
  exact marginal_two

theorem no_bare_tripartite_process : ¬∃ W : CMatrix Wire Wire,
    ∀ r s t a b f,MeasurementReturn.probability (r,s,t) a b f W=finalProbability r s t a b f := by
  rintro ⟨W,hW⟩
  apply no_bare_process
  refine ⟨W,?_⟩
  intro r a b
  calc
    _ = ∑ f:Qubit,MeasurementReturn.probability (r,0,0) a b f W := by
      simp only [MeasurementReturn.probability]
      rw [← MeasurementReturn.born_sum_final,LocalFrame.final_complete]
    _ = ∑ f:Qubit,finalProbability r 0 0 a b f := Finset.sum_congr rfl (fun f _ => hW r 0 0 a b f)
    _ = _ := final_forget r 0 0 a b

end SixBirdsQGGR.Process.ReportedFeedback
