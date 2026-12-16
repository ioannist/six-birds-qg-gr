import SixBirdsQGGR.Cuts.Graph

/-! The actual fourteen-edge Q5 graph and every terminal-compatible cut.
Terminal order is L0..L3,R0..R3; interior order is L,R,M0,M1,M2. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Q5.Graph

abbrev Vertex := Fin 8 ⊕ Fin 5
abbrev Edge := Fin 14
def graph : CutGraph.Graph Vertex Edge where
  source := ![Sum.inr 0,Sum.inr 0,Sum.inr 0,Sum.inr 0,
    Sum.inr 0,Sum.inr 0,Sum.inr 0,Sum.inr 2,Sum.inr 3,Sum.inr 4,
    Sum.inr 1,Sum.inr 1,Sum.inr 1,Sum.inr 1]
  target := ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,
    Sum.inr 2,Sum.inr 3,Sum.inr 4,Sum.inr 1,Sum.inr 1,Sum.inr 1,
    Sum.inl 4,Sum.inl 5,Sum.inl 6,Sum.inl 7]

def terminals : Finset Vertex := Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩
def region (A : Finset (Fin 8)) : Finset Vertex := A.map ⟨Sum.inl,Sum.inl_injective⟩

@[simp] theorem mem_terminals (i : Fin 8) : Sum.inl i∈terminals := by simp [terminals]
@[simp] theorem mem_region (A : Finset (Fin 8)) (i : Fin 8) : Sum.inl i∈region A ↔ i∈A := by
  simp [region]

def cutOfBits (A : Finset (Fin 8)) (b : Fin 5 → Bool) : CutGraph.Cut terminals (region A) :=
  ⟨Sum.elim (fun i => decide (i∈A)) b, by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    simp⟩

def cutEquiv (A : Finset (Fin 8)) : CutGraph.Cut terminals (region A) ≃ (Fin 5 → Bool) where
  toFun s := fun j => s.val (Sum.inr j)
  invFun := cutOfBits A
  left_inv s := by
    apply Subtype.ext
    funext v
    cases v with
    | inl i =>
      change decide (i∈A)=s.val (Sum.inl i)
      rw [s.property (Sum.inl i) (mem_terminals i)]
      simp
    | inr j => rfl
  right_inv b := rfl

theorem all_cuts_covered (A : Finset (Fin 8)) (s : CutGraph.Cut terminals (region A)) :
    ∃ b : Fin 5 → Bool, cutOfBits A b=s := ⟨cutEquiv A s,(cutEquiv A).symm_apply_apply s⟩

theorem cut_card (A : Finset (Fin 8)) : Fintype.card (CutGraph.Cut terminals (region A))=32 := by
  rw [Fintype.card_congr (cutEquiv A)]
  decide

theorem proper_region_count :
    (Finset.univ.filter (fun A : Finset (Fin 8) => A≠∅ ∧ A≠Finset.univ)).card=254 := by
  have he : Finset.univ.filter (fun A : Finset (Fin 8) => A≠∅ ∧ A≠Finset.univ)=
      (Finset.univ.erase ∅).erase Finset.univ := by
    ext A
    simp [and_comm]
  have hn : (Finset.univ : Finset (Fin 8))≠∅ := by decide
  rw [he,Finset.card_erase_of_mem (by simp [hn]),Finset.card_erase_of_mem (by simp),Finset.card_univ]
  norm_num [Fintype.card_finset]

def capacity (h : Fin 3 → ℝ) (flat : ℝ) : Edge → ℝ :=
  ![flat,flat,flat,flat,h 0,h 1,h 2,flat,flat,flat,flat,flat,flat,flat]

def pathCost (h flat : ℝ) (l r m : Bool) : ℝ :=
  (if l≠m then h else 0)+(if m≠r then flat else 0)

theorem path_canonical (h flat : ℝ) (l r : Bool) :
    pathCost h flat l r r=if l≠r then h else 0 := by simp [pathCost]

theorem path_wrong_strict (h flat : ℝ) (hp : 0<h) (hf : h<flat)
    (l r m : Bool) (hm : m≠r) :
    (if l≠r then h else 0)<pathCost h flat l r m := by
  cases l <;> cases r <;> cases m <;> simp_all [pathCost] <;> linarith

theorem path_lower (h flat : ℝ) (hp : 0<h) (hf : h<flat) (l r m : Bool) :
    (if l≠r then h else 0)≤pathCost h flat l r m := by
  by_cases hm : m=r
  · subst m; rw [path_canonical]
  · exact le_of_lt (path_wrong_strict h flat hp hf l r m hm)

def actualCost (A : Finset (Fin 8)) (b : Fin 5 → Bool) (h : Fin 3 → ℝ) (flat : ℝ) : ℝ :=
  ∑ e, if (cutOfBits A b).val (graph.source e)≠(cutOfBits A b).val (graph.target e)
    then capacity h flat e else 0

def terminalCost (A : Finset (Fin 8)) (b : Fin 5 → Bool) (flat : ℝ) : ℝ :=
  (if b 0≠decide (0∈A) then flat else 0)+(if b 0≠decide (1∈A) then flat else 0)+
  (if b 0≠decide (2∈A) then flat else 0)+(if b 0≠decide (3∈A) then flat else 0)+
  (if b 1≠decide (4∈A) then flat else 0)+(if b 1≠decide (5∈A) then flat else 0)+
  (if b 1≠decide (6∈A) then flat else 0)+(if b 1≠decide (7∈A) then flat else 0)

theorem actualCost_decomposition (A : Finset (Fin 8)) (b : Fin 5 → Bool) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost A b h flat=terminalCost A b flat+
      pathCost (h 0) flat (b 0) (b 1) (b 2)+
      pathCost (h 1) flat (b 0) (b 1) (b 3)+
      pathCost (h 2) flat (b 0) (b 1) (b 4) := by
  simp [actualCost,terminalCost,pathCost,capacity,graph,cutOfBits,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  ring

theorem terminalCost_le_actualCost (A : Finset (Fin 8)) (b : Fin 5 → Bool) (h : Fin 3 → ℝ)
    (flat : ℝ) (hp : ∀ e, 0≤h e) (hf : 0≤flat) :
    terminalCost A b flat≤actualCost A b h flat := by
  have hn (e : Fin 3) (m : Bool) : 0≤pathCost (h e) flat (b 0) (b 1) m := by
    unfold pathCost
    split_ifs <;> linarith [hp e]
  rw [actualCost_decomposition]
  linarith [hn 0 (b 2),hn 1 (b 3),hn 2 (b 4)]

def namedRegion : Fin 3 → Finset (Fin 8) := ![{0},{0,1},{0,4}]
def namedSize : Fin 3 → ℝ := ![1,2,2]

theorem named_terminal_lower (j : Fin 3) (b : Fin 5 → Bool) (flat : ℝ) (hf : 0≤flat) :
    namedSize j*flat≤terminalCost (namedRegion j) b flat := by
  fin_cases j <;> cases h0 : b 0 <;> cases h1 : b 1 <;>
    norm_num [namedSize,namedRegion,terminalCost,h0,h1,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Fin.ext_iff] <;>
    linarith

theorem named_active_cost (j : Fin 3) (h : Fin 3 → ℝ) (flat : ℝ) :
    actualCost (namedRegion j) (fun _ => false) h flat=namedSize j*flat := by
  rw [actualCost_decomposition]
  fin_cases j <;> simp [terminalCost,namedRegion,namedSize,pathCost,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] <;> ring

theorem named_minCut (j : Fin 3) (h : Fin 3 → ℝ) (flat : ℝ)
    (hp : ∀ e, 0≤h e) (hf : 0≤flat) :
    CutGraph.minCut graph terminals (region (namedRegion j)) (capacity h flat)=namedSize j*flat := by
  apply le_antisymm
  · have hu := CutGraph.minCut_le graph terminals (region (namedRegion j)) (capacity h flat)
      (cutOfBits (namedRegion j) (fun _ => false))
    change CutGraph.minCut graph terminals (region (namedRegion j)) (capacity h flat)≤
      actualCost (namedRegion j) (fun _ => false) h flat at hu
    rwa [named_active_cost] at hu
  · apply (CutGraph.le_minCut_iff graph terminals (region (namedRegion j)) (capacity h flat) _).mpr
    intro s
    obtain ⟨b,rfl⟩ := all_cuts_covered (namedRegion j) s
    exact (named_terminal_lower j b flat hf).trans (terminalCost_le_actualCost _ b h flat hp hf)

end SixBirdsQGGR.Q5.Graph
