import SixBirdsQGGR.Operational.HistoryOutput
import SixBirdsQGGR.Process.FinalInstruments

/-! Full output-state return, rather than equality of present probabilities.
The represented final state contracts the actual source-convention laboratory
Choi matrices against the full six-wire process. -/
noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.Operational.History.Output
open Process Wiring TrustedLab

def processOutput (M N : Choi) (W : CMatrix Wire Wire) : CMatrix Final Final :=
  fun f g => ∑ i : Lab, ∑ j : Lab,
    labTest M N i j * W (attach j f) (attach i g)

theorem sum_lab_final (f : Lab × Final → ℂ) :
    (∑ p, f p) = ∑ i : Lab, ∑ g : Final, f (i,g) := Fintype.sum_prod_type f

theorem sum_move_last {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (f : ι → κ → α → ℂ) :
    (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
  have h := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (p : ι × κ) (a : α) => f p.1 p.2 a)
  simpa only [Fintype.sum_prod_type] using h

theorem sum_move_three {ι κ α β γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [Fintype γ]
    (f : ι → κ → α → β → γ → ℂ) :
    (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, f i j a b c) =
      ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, f i j a b c := by
  have h := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (p : ι × κ) (q : α × β × γ) => f p.1 p.2 q.1 q.2.1 q.2.2)
  simpa only [Fintype.sum_prod_type] using h

theorem process_output_pairing (M N : Choi) (W : CMatrix Wire Wire)
    (E : CMatrix Final Final) :
    bornFinal M N E W = Matrix.trace (E * processOutput M N W) := by
  simp only [bornFinal,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    sum_lab_final,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,
    splitWire,Equiv.coe_fn_symm_mk,processOutput,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  calc
    _ = ∑ i : Lab, ∑ g : Final, ∑ j : Lab,
        (labTest M N i j * E f g) * W (attach j g) (attach i f) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem amplitude_route (ψ : Qubit → ℂ) (l : Lab) (t c : Qubit) :
    amplitude ψ (attach l (t,c)) = route ψ c l t := by
  simpa only [amplitude,attach,ite_true] using gamma_route ψ l t c c

theorem switch_route_entry (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit)
    (i j : Lab) (f g : Final) :
    switch ψ ρ (attach j f) (attach i g) =
      route ψ f.2 j f.1 * ρ f.2 g.2 * star (route ψ g.2 i g.1) := by
  rw [switch_entry]
  change amplitude ψ (attach j (f.1,f.2)) * ρ f.2 g.2 *
    star (amplitude ψ (attach i (g.1,g.2))) = _
  rw [amplitude_route,amplitude_route]

theorem process_output_single (s : Data) (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit) :
    processOutput (singleChoi K) (singleChoi L) (switch ψ (matrix s)) = single s ψ K L := by
  ext ⟨t,c⟩ ⟨u,d⟩
  simp only [processOutput,lab_single_entry,switch_route_entry,
    single,pathAmplitude,star_sum,star_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hw : weight s c d = matrix s c d := rfl
  rw [hw]
  ring

theorem single_pairing (s : Data) (ψ : Qubit → ℂ) (K L : CMatrix Qubit Qubit)
    (E : CMatrix Final Final) :
    Matrix.trace (E * single s ψ K L) =
      bornFinal (singleChoi K) (singleChoi L) E (switch ψ (matrix s)) := by
  rw [process_output_pairing,process_output_single]

theorem source_choi_sum {α : Type*} [Fintype α] (K : α → CMatrix Qubit Qubit) :
    sourceChoi K = ∑ a, singleChoi (K a) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [singleChoi,sourceChoi_entry,Matrix.sum_apply]

theorem process_output_sum_left {α : Type*} [Fintype α] (M : α → Choi) (N : Choi)
    (W : CMatrix Wire Wire) : processOutput (∑ a, M a) N W = ∑ a, processOutput (M a) N W := by
  ext f g
  simp only [processOutput,labTest,Matrix.sum_apply,Finset.sum_mul]
  exact sum_move_last _

theorem process_output_sum_right {α : Type*} [Fintype α] (M : Choi) (N : α → Choi)
    (W : CMatrix Wire Wire) : processOutput M (∑ a, N a) W = ∑ a, processOutput M (N a) W := by
  ext f g
  simp only [processOutput,labTest,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  exact sum_move_last _

theorem process_output_family {α β : Type*} [Fintype α] [Fintype β]
    (s : Data) (ψ : Qubit → ℂ) (K : α → CMatrix Qubit Qubit) (L : β → CMatrix Qubit Qubit) :
    processOutput (sourceChoi K) (sourceChoi L) (switch ψ (matrix s)) = family s ψ K L := by
  rw [source_choi_sum,source_choi_sum,process_output_sum_left]
  simp_rw [process_output_sum_right,process_output_single]
  ext f g
  simp [family,Matrix.sum_apply]

theorem process_output_word (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) :
    processOutput (wordChoi P w) (wordChoi Q v) (switch ψ (matrix s)) = word s ψ P Q w v :=
  process_output_family s ψ _ _

theorem word_pairing (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (E : CMatrix Final Final) :
    Matrix.trace (E * word s ψ P Q w v) =
      bornFinal (wordChoi P w) (wordChoi Q v) E (switch ψ (matrix s)) := by
  rw [process_output_pairing,process_output_word]

/-- The full output/update square for arbitrary, even indefinite processes and
arbitrary finite final Kraus maps. No normalization or probability equality is
used as a substitute for equality of the actual output coefficients. -/
theorem process_output_update {α : Type*} [Fintype α]
    (M N : Choi) (W : CMatrix Wire Wire) (K : α → CMatrix Final Final) :
    processOutput M N (FinalOperations.apply K W) = evolve K (processOutput M N W) := by
  ext f g
  simp only [processOutput,FinalOperations.apply_entry,← evolve_return,
    evolve,FinalOperations.block,Finset.mul_sum,Finset.sum_mul]
  rw [sum_move_three]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_update_return {α : Type*} [Fintype α]
    (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (K : α → CMatrix Final Final) :
    processOutput (wordChoi P w) (wordChoi Q v)
      (FinalOperations.apply K (switch ψ (matrix s))) = evolve K (word s ψ P Q w v) := by
  rw [process_output_update,process_output_word]

theorem process_output_sum_process {α : Type*} [Fintype α]
    (M N : Choi) (W : α → CMatrix Wire Wire) :
    processOutput M N (∑ a, W a) = ∑ a, processOutput M N (W a) := by
  ext f g
  simp only [processOutput,Matrix.sum_apply,Finset.mul_sum]
  exact sum_move_last _

theorem output_branch_return (I : FinalOperations.Instrument) (o : Fin I.reports)
    (M N : Choi) (W : CMatrix Wire Wire) :
    processOutput M N (I.branch o W) = evolve (I.operator o) (processOutput M N W) :=
  process_output_update M N W (I.operator o)

theorem output_forget_return (I : FinalOperations.Instrument) (M N : Choi)
    (W : CMatrix Wire Wire) :
    processOutput M N (I.total W) = ∑ o, evolve (I.operator o) (processOutput M N W) := by
  rw [← I.forget,process_output_sum_process]
  simp_rw [output_branch_return]

theorem word_trace_return (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) :
    Matrix.trace (word s ψ P Q w v) =
      born (wordChoi P w) (wordChoi Q v) (switch ψ (matrix s)) := by
  simpa only [Matrix.one_mul] using word_pairing s ψ P Q w v (1 : CMatrix Final Final)

/-- All reported laboratory branches have total trace one. Individual selected
branches keep their own trace and are not declared normalized states. -/
theorem word_total_trace (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (P Q : List Symbol) :
    (∑ w : Outcomes P, ∑ v : Outcomes Q, Matrix.trace (word s ψ P Q w v)) = 1 := by
  simp_rw [word_trace_return]
  simp_rw [← Process.born_sum_right]
  rw [← Process.born_sum_left]
  exact born_switch_normalized ψ hψ (recognizedDensity s hs hn) _ _
    (word_total_tp P) (word_total_tp Q)

end SixBirdsQGGR.Operational.History.Output
