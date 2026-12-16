import SixBirdsQGGR.Cuts.Graph

/-! The literal two-edge series graph used by the P13 controls. All legal
vertex cuts are retained. Its balanced capacity path has a genuine kink. -/
noncomputable section
open scoped BigOperators
open Filter Topology Set
namespace SixBirdsQGGR.CutControl
open CutGraph

/-- Complement every vertex side, retaining every original edge. -/
def complementCut {V : Type*} [DecidableEq V] (T A : Finset V) (s : Cut T A) : Cut T (T\A) :=
  ⟨fun v => !(s.val v),by
    intro v hv
    simp [s.property v hv,hv]⟩

theorem minCut_complement {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (T A : Finset V) (hA : A⊆T) (c : E → ℝ) :
    minCut G T (T\A) c=minCut G T A c := by
  have he : T\(T\A)=A := by ext v; simp only [Finset.mem_sdiff]; tauto
  apply le_antisymm
  · apply (le_minCut_iff G T A c _).mpr
    intro s
    simpa [complementCut] using minCut_le G T (T\A) c (complementCut T A s)
  · apply (le_minCut_iff G T (T\A) c _).mpr
    intro s
    have h := minCut_le G T (T\(T\A)) c (complementCut T (T\A) s)
    simpa [he,complementCut] using h

def path : CutGraph.Graph (Fin 3) (Fin 2) := ⟨![0,1],![1,2]⟩
def terminals : Finset (Fin 3) := {0,2}
def leftRegion : Finset (Fin 3) := {0}
def rightRegion : Finset (Fin 3) := {2}
def pathCut (b : Bool) : Cut terminals leftRegion :=
  ⟨![true,b,false],by intro v hv; fin_cases v <;> simp_all [terminals,leftRegion]⟩

theorem path_cuts_exhaust (s : Cut terminals leftRegion) :
    s=pathCut false ∨ s=pathCut true := by
  have h0 : s.val 0=true := by simpa [terminals,leftRegion] using s.property 0 (by simp [terminals])
  have h2 : s.val 2=false := by simpa [terminals,leftRegion] using s.property 2 (by simp [terminals])
  have he : s=pathCut (s.val 1) := by
    apply Subtype.ext
    funext v
    fin_cases v <;> simp [pathCut,h0,h2]
  cases hb : s.val 1
  · exact Or.inl (he.trans (by rw [hb]))
  · exact Or.inr (he.trans (by rw [hb]))

theorem pathCut_cost_false (c : Fin 2 → ℝ) :
    (∑ e,if (pathCut false).val (path.source e)≠(pathCut false).val (path.target e)
      then c e else 0)=c 0 := by
  simp [path,pathCut,Fin.sum_univ_succ]

theorem pathCut_cost_true (c : Fin 2 → ℝ) :
    (∑ e,if (pathCut true).val (path.source e)≠(pathCut true).val (path.target e)
      then c e else 0)=c 1 := by
  simp [path,pathCut,Fin.sum_univ_succ]

def pathMinimum (c : Fin 2 → ℝ) : ℝ := minCut path terminals leftRegion c

theorem pathMinimum_eq (c : Fin 2 → ℝ) : pathMinimum c=min (c 0) (c 1) := by
  apply le_antisymm
  · apply le_min
    · simpa only [pathCut_cost_false] using minCut_le path terminals leftRegion c (pathCut false)
    · simpa only [pathCut_cost_true] using minCut_le path terminals leftRegion c (pathCut true)
  · apply (le_minCut_iff path terminals leftRegion c _).mpr
    intro s
    rcases path_cuts_exhaust s with rfl | rfl
    · rw [pathCut_cost_false]; exact min_le_left _ _
    · rw [pathCut_cost_true]; exact min_le_right _ _

theorem path_complementary_region_minimum (c : Fin 2 → ℝ) :
    minCut path terminals rightRegion c=pathMinimum c := by
  have he : rightRegion=terminals\leftRegion := by decide
  rw [he,minCut_complement path terminals leftRegion (by decide)]
  rfl

def kinkCapacity (t : ℝ) : Fin 2 → ℝ := ![1+t,1-t]
def kinkValue (t : ℝ) : ℝ := pathMinimum (kinkCapacity t)

theorem kinkCapacity_positive (t : ℝ) (ht : |t|<1) (e : Fin 2) : 0<kinkCapacity t e := by
  have h := abs_lt.mp ht
  fin_cases e <;> simp [kinkCapacity] <;> linarith [h.1,h.2]

theorem kinkValue_eq (t : ℝ) : kinkValue t=1-|t| := by
  rw [kinkValue,pathMinimum_eq]
  simp only [kinkCapacity,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht,min_eq_right (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge ht),min_eq_left (by linarith)]
    ring

theorem kink_right_derivative : HasDerivWithinAt kinkValue (-1) (Ioi 0) 0 := by
  have h : HasDerivWithinAt (fun t : ℝ => 1-t) (-1) (Ioi 0) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_sub 1).hasDerivWithinAt
  apply h.congr
  · intro t ht
    rw [kinkValue_eq,abs_of_pos ht]
  · simp [kinkValue_eq]

theorem kink_left_derivative : HasDerivWithinAt kinkValue 1 (Iio 0) 0 := by
  have h : HasDerivWithinAt (fun t : ℝ => 1+t) 1 (Iio 0) 0 :=
    ((hasDerivAt_id (0:ℝ)).const_add 1).hasDerivWithinAt
  apply h.congr
  · intro t ht
    rw [kinkValue_eq,abs_of_neg ht]
    ring
  · simp [kinkValue_eq]

theorem kink_not_differentiableAt : ¬ DifferentiableAt ℝ kinkValue 0 := by
  intro h
  have hd : DifferentiableAt ℝ (fun t => 1-kinkValue t) 0 := (differentiableAt_const (1:ℝ)).sub h
  apply not_differentiableAt_abs_zero
  have he : (fun t => 1-kinkValue t)=(abs : ℝ → ℝ) := by
    funext t
    rw [kinkValue_eq]
    ring
  rwa [he] at hd

theorem kink_actual_one_sided_slopes :
    derivWithin kinkValue (Iio 0) 0=1 ∧ derivWithin kinkValue (Ioi 0) 0=-1 :=
  ⟨kink_left_derivative.derivWithin (uniqueDiffWithinAt_Iio 0),
    kink_right_derivative.derivWithin (uniqueDiffWithinAt_Ioi 0)⟩

end SixBirdsQGGR.CutControl
