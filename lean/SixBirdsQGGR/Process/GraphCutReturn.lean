import SixBirdsQGGR.Process.GraphCut

/-! Graph evaluation returns the actual extracted physical comb on every
complex input and arbitrary CP slots. Each schedule's cuts are derived from
the graph order; internal operations are never moved past a slot by fiat. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.GraphCut
open LocalOperation Operational.Graph
variable {V H E D:Type} [Fintype V] [PartialOrder V]
  [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  (N:Data V H E D)

theorem chunk_return (T:Schedule V) (l:List V)
    (hl:∀ v∈l,v∈(cut N T).pre ∨ v∈(cut N T).middle ∨ v∈(cut N T).post)
    (h k:History Qubit Qubit) (X:CMatrix H H) :
    execute (plug N h k) l X=execute N.ordinary l X := by
  apply execute_congr
  intro v hv
  have hm := (cut N T).ordinary (hl v hv)
  exact plug_ordinary N h k v hm.1 hm.2

theorem output_return (T:Schedule V) (h k:History Qubit Qubit) (X:CMatrix H H) :
    compiledOutput N T h k X=output N T h k X := by
  have hp := chunk_return N T (cut N T).pre (fun v hv => Or.inl hv) h k
  have hm := chunk_return N T (cut N T).middle (fun v hv => Or.inr (Or.inl hv)) h k
  have ht := chunk_return N T (cut N T).post (fun v hv => Or.inr (Or.inr hv)) h k
  rw [output,(cut N T).word_eq,execute_append]
  simp only [execute,plug_a,execute_append,plug_b,hp,hm,ht]
  simp only [compiledOutput,last,compose_output,prefixChannel,link,channel_output]

theorem context_output_return (T:Schedule V) (a b:Qubit) (h k:History Qubit Qubit) :
    Feedback.output (context N T) a b (UnitaryPorts.physicalLift N.aFrame N.aFrame h)
      (UnitaryPorts.physicalLift N.bFrame N.bFrame k)=output N T h k N.initial.matrix :=
  output_return N T h k _

theorem future_return {O:Type} [Fintype O] [DecidableEq O] (T:Schedule V)
    (g:History Final O) (h k:History Qubit Qubit) (X:CMatrix H H) :
    g.output (compiledOutput N T h k X)=g.output (output N T h k X) := by rw [output_return]

theorem schedule_return (T U:Schedule V) (h k:History Qubit Qubit)
    (hc:∀ a b,Independent a b → ∀ X,(plug N h k b).output ((plug N h k a).output X)=
      (plug N h k a).output ((plug N h k b).output X)) (X:CMatrix H H) :
    output N T h k X=output N U h k X := by
  rw [output,output,T.execute_return U (plug N h k) hc]

theorem compiled_schedule_return (T U:Schedule V) (h k:History Qubit Qubit)
    (hc:∀ a b,Independent a b → ∀ X,(plug N h k b).output ((plug N h k a).output X)=
      (plug N h k a).output ((plug N h k b).output X)) (X:CMatrix H H) :
    compiledOutput N T h k X=compiledOutput N U h k X := by
  rw [output_return,output_return,schedule_return N T U h k hc]

end SixBirdsQGGR.Process.GraphCut
