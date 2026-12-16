import SixBirdsQGGR.Operational.GraphSchedules

/-! Legal schedules of the same finite dependency order are connected by
adjacent incomparable swaps. Every intermediate schedule remains legal.
This is order theory only; quantum interchange is a separate theorem. -/
noncomputable section
namespace SixBirdsQGGR.Operational.Graph
variable {V:Type} [PartialOrder V]

def Independent (a b:V) : Prop := ¬a<b ∧ ¬b<a

inductive Swaps : List V → List V → Prop where
  | refl (l) : Swaps l l
  | swap (a b) (l) (hi:Independent a b) : Swaps (a::b::l) (b::a::l)
  | cons (a) {l m} : Swaps l m → Swaps (a::l) (a::m)
  | trans {l m n} : Swaps l m → Swaps m n → Swaps l n

theorem Swaps.perm {l m:List V} (h:Swaps l m) : l.Perm m := by
  induction h with
  | refl => exact .refl _
  | swap a b l => exact .swap _ _ _
  | cons a h ih => exact ih.cons a
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Swaps.symm {l m:List V} (h:Swaps l m) : Swaps m l := by
  induction h with
  | refl => exact .refl _
  | swap a b l hi => exact .swap b a l ⟨hi.2,hi.1⟩
  | cons a h ih => exact .cons a ih
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂.trans ih₁

theorem Swaps.forward {l m:List V} (h:Swaps l m) (hf:Forward l) : Forward m := by
  induction h with
  | refl => exact hf
  | swap a b l hi =>
    simp only [Forward,List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at hf ⊢
    exact ⟨⟨hi.1,hf.2.1⟩,hf.1.2,hf.2.2⟩
  | cons a h ih =>
    simp only [Forward,List.pairwise_cons] at hf ⊢
    exact ⟨fun b hb => hf.1 b (h.perm.mem_iff.mpr hb),ih hf.2⟩
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hf)

theorem move_head (a:V) (pre post:List V) (hi:∀ b∈pre,Independent a b) :
    Swaps (pre++a::post) (a::(pre++post)) := by
  induction pre with
  | nil => exact .refl _
  | cons b pre ih =>
    have hb := hi b (by simp)
    exact (Swaps.cons b (ih (fun c hc => hi c (by simp [hc])))).trans
      (.swap b a (pre++post) ⟨hb.2,hb.1⟩)

theorem extensions_connected {l m:List V} (hp:l.Perm m) (hl:Forward l) (hm:Forward m) :
    Swaps l m := by
  induction l generalizing m with
  | nil =>
    have he : m=[] := (List.Perm.nil_eq hp).symm
    subst m
    exact .refl _
  | cons a l ih =>
    have ha:a∈m := hp.mem_iff.mp (by simp)
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
    have hi : ∀ b∈pre,Independent a b := by
      intro b hb
      have hnotab := (List.pairwise_append.mp hm).2.2 b hb a (by simp)
      have hnotba : ¬b<a := by
        have hb' : b∈a::l := hp.mem_iff.mpr (by simp [hb])
        rcases List.mem_cons.mp hb' with he|hb'
        · subst b; exact lt_irrefl a
        · exact (List.pairwise_cons.mp hl).1 b hb'
      exact ⟨hnotab,hnotba⟩
    have ht : Forward (pre++post) := by
      rcases List.pairwise_append.mp hm with ⟨hpre,hrest,hcross⟩
      exact List.pairwise_append.mpr ⟨hpre,(List.pairwise_cons.mp hrest).2,
        fun x hx y hy => hcross x hx y (List.mem_cons_of_mem a hy)⟩
    have hp' : l.Perm (pre++post) := (hp.trans List.perm_middle).cons_inv
    exact (Swaps.cons a (ih hp' (List.pairwise_cons.mp hl).2 ht)).trans (move_head a pre post hi).symm

theorem Schedule.connected [Fintype V] (T U:Schedule V) : Swaps T.word U.word :=
  extensions_connected (T.nodes.trans U.nodes.symm) T.forward U.forward

end SixBirdsQGGR.Operational.Graph
