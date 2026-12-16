import SixBirdsQGGR.Operational.GraphSwaps

/-! The lab cuts are extracted from the graph's legal schedule and proved
single-use marker order. They are not supplied by the source experiment. -/
noncomputable section
namespace SixBirdsQGGR.Operational.Graph
variable {V:Type} [Fintype V] [PartialOrder V]

structure Cuts (T:Schedule V) (a b:V) where
  pre : List V
  middle : List V
  post : List V
  word_eq : T.word=pre++a::(middle++b::post)

theorem exists_cuts (T:Schedule V) (a b:V) (hab:a<b) : Nonempty (Cuts T a b) := by
  obtain ⟨pre,tail,he⟩ := List.append_of_mem (T.mem a)
  have hf:Forward (pre++a::tail) := he ▸ T.forward
  have hb:b∈tail := by
    have hm := T.mem b
    rw [he,List.mem_append,List.mem_cons] at hm
    rcases hm with hb|heq|hb
    · exact ((List.pairwise_append.mp hf).2.2 b hb a (by simp) hab).elim
    · exact (hab.ne heq.symm).elim
    · exact hb
  obtain ⟨middle,post,he'⟩ := List.append_of_mem hb
  exact ⟨⟨pre,middle,post,by rw [he,he']⟩⟩

def extract (T:Schedule V) (a b:V) (hab:a<b) : Cuts T a b :=
  Classical.choice (exists_cuts T a b hab)

theorem Cuts.markers_absent {T:Schedule V} {a b:V} (C:Cuts T a b) :
    a∉C.pre++C.middle++C.post ∧ b∉C.pre++C.middle++C.post := by
  have hp : T.word.Perm (a::b::(C.pre++C.middle++C.post)) := by
    rw [C.word_eq]
    apply List.perm_middle.trans
    apply List.Perm.cons a
    simpa only [List.append_assoc] using
      (List.perm_middle : ((C.pre++C.middle)++b::C.post).Perm (b::((C.pre++C.middle)++C.post)))
  have hd := hp.nodup_iff.mp T.nodup
  have ha := (List.nodup_cons.mp hd).1
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
  exact ⟨fun hm => ha (List.mem_cons_of_mem b hm),hb⟩

theorem Cuts.ordinary {T:Schedule V} {a b:V} (C:Cuts T a b) {v:V}
    (hv:v∈C.pre ∨ v∈C.middle ∨ v∈C.post) : v≠a ∧ v≠b := by
  have hm:v∈C.pre++C.middle++C.post := by simpa only [List.mem_append,or_assoc] using hv
  exact ⟨fun he => C.markers_absent.1 (he ▸ hm),fun he => C.markers_absent.2 (he ▸ hm)⟩

end SixBirdsQGGR.Operational.Graph
