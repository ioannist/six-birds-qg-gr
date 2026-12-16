import SixBirdsQGGR.Replica.SoftMin.GraphCuts
import SixBirdsQGGR.Replica.SoftMin.TemperatureLimit

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.PositiveGluing
open Real
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Scalar primitive declared before partitioning: equal spins cost one,
different spins cost the edge's supplied weight. Every edge label is retained. -/
def edge (w : ℝ) (a b : Bool) : ℝ := if a=b then 1 else w

def weight (G : CutGraph.Graph V E) (w : E→ℝ) (s : V→Bool) : ℝ :=
  ∏ e, edge (w e) (s (G.source e)) (s (G.target e))

def energy (G : CutGraph.Graph V E) (c : E→ℝ) (s : V→Bool) : ℝ :=
  ∑ e, if s (G.source e)=s (G.target e) then 0 else c e

theorem edge_matrix (w : ℝ) : (fun a b : Fin 2 => edge w (decide (a=1)) (decide (b=1)))=!![1,w;w,1] := by
  funext a b
  fin_cases a <;> fin_cases b <;> rfl

theorem weight_pos (G : CutGraph.Graph V E) (w : E→ℝ) (hw : ∀ e,0<w e) (s : V→Bool) :
    0<weight G w s := by
  apply Finset.prod_pos
  intro e _
  unfold edge
  split_ifs
  · norm_num
  · exact hw e

theorem weight_exponential (G : CutGraph.Graph V E) (c : E→ℝ) (ε : ℝ) (s : V→Bool) :
    weight G (fun e => exp (-c e/ε)) s=exp (-energy G c s/ε) := by
  rw [weight,energy,← Finset.sum_neg_distrib,Finset.sum_div,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  dsimp [edge]
  split_ifs <;> simp

def Interior (T : Finset V) := {v : V // v∉T}
instance (T : Finset V) : Fintype (Interior T) := inferInstanceAs (Fintype {v : V // v∉T})
instance (T : Finset V) : DecidableEq (Interior T) := inferInstanceAs (DecidableEq {v : V // v∉T})

/-- Every boundary mask is supplied as data and has a canonical extension for
each assignment of the complementary vertices. -/
def assemble (T : Finset V) (b : T→Bool) (h : Interior T→Bool) (v : V) : Bool :=
  if hv : v∈T then b ⟨v,hv⟩ else h ⟨v,hv⟩

def Fiber (T : Finset V) (b : T→Bool) :=
  {s : V→Bool // ∀ v (hv : v∈T),s v=b ⟨v,hv⟩}
instance (T : Finset V) (b : T→Bool) : Fintype (Fiber T b) := by
  classical
  unfold Fiber
  infer_instance

def fiberEquiv (T : Finset V) (b : T→Bool) : (Interior T→Bool) ≃ Fiber T b where
  toFun h := ⟨assemble T b h,by intro v hv; simp [assemble,hv]⟩
  invFun s := fun v => s.val v.val
  left_inv h := by funext v; simp [assemble,v.property]
  right_inv s := by
    apply Subtype.ext
    funext v
    by_cases hv : v∈T
    · simpa [assemble,hv] using (s.property v hv).symm
    · simp [assemble,hv]

def boundary (G : CutGraph.Graph V E) (T : Finset V) (w : E→ℝ) (b : T→Bool) : ℝ :=
  ∑ h : Interior T→Bool,weight G w (assemble T b h)

theorem boundary_pos (G : CutGraph.Graph V E) (T : Finset V) (w : E→ℝ)
    (hw : ∀ e,0<w e) (b : T→Bool) : 0<boundary G T w b := by
  exact Finset.sum_pos (fun h _ => weight_pos G w hw _) Finset.univ_nonempty

theorem boundary_fiber_return (G : CutGraph.Graph V E) (T : Finset V) (w : E→ℝ) (b : T→Bool) :
    boundary G T w b=∑ s : Fiber T b,weight G w s.val :=
  (fiberEquiv T b).sum_comp (fun s => weight G w s.val)

theorem boundary_full_assignment (G : CutGraph.Graph V E) (T : Finset V) (w : E→ℝ) (b : T→Bool) :
    boundary G T w b=∑ s : V→Bool,if (∀ v (hv : v∈T),s v=b ⟨v,hv⟩) then weight G w s else 0 := by
  classical
  rw [boundary_fiber_return]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter _) (by simp) _).symm

def nativeEquiv (T A : Finset V) : (Interior T→Bool) ≃ CutGraph.Cut T A where
  toFun h := ⟨assemble T (fun v => decide (v.val∈A)) h,by intro v hv; simp [assemble,hv]⟩
  invFun s := fun v => s.val v.val
  left_inv h := by funext v; simp [assemble,v.property]
  right_inv s := by
    apply Subtype.ext
    funext v
    by_cases hv : v∈T
    · simpa [assemble,hv] using (s.property v hv).symm
    · simp [assemble,hv]

theorem energy_native (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ)
    (s : CutGraph.Cut T A) : energy G c s.val=GraphSoftMin.cost G T A c s := by
  rw [GraphSoftMin.cost_incidence_return]
  simp only [energy,FiniteCuts.cost_apply,CutGraph.incidence]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp_all

theorem boundary_native_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (ε : ℝ) :
    boundary G T (fun e => exp (-c e/ε)) (fun v => decide (v.val∈A))=
      GraphSoftMin.partition G T A c ε := by
  unfold boundary GraphSoftMin.partition
  simp_rw [weight_exponential]
  have h := (nativeEquiv T A).sum_comp (fun s => exp (-GraphSoftMin.cost G T A c s/ε))
  convert h using 1
  apply Finset.sum_congr rfl
  intro h _
  rw [← energy_native]
  rfl
end SixBirdsQGGR.Replica.PositiveGluing
