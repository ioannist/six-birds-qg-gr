import SixBirdsQGGR.Replica.Gradient.Bounds

/-! Original incidence/capacity and full graph-cut returns. The derivative is
ambient, so nonnegative capacity boundary points need no artificial positivity.
Multiplicity remains that of the full labelled family, including equal rows. -/
noncomputable section
open scoped BigOperators symmDiff
namespace SixBirdsQGGR.Replica.SoftMinGradient
open Real FiniteSoftMin
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]
local instance : DecidableEq E := Classical.decEq E

theorem identical_incidence_gradient (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (i : J)
    (hY : ∀ j,Y j=Y i) : gibbsVector Y c ε=Y i := by
  ext e
  simp only [gibbsVector,hY,← Finset.sum_mul,weight_sum,one_mul]

theorem singleton_gradient (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ)
    (hN : Fintype.card J=1) (i : J) : gibbsVector Y c ε=Y i := by
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp hN
  apply identical_incidence_gradient Y c ε i
  intro k
  rw [hj k,hj i]

theorem all_tied_gradient (Y : J → E → ℝ) (c : E → ℝ) (ε a : ℝ)
    (ht : ∀ j,IncidenceSoftMin.costs Y c j=a) (e : E) :
    gibbsVector Y c ε e=(∑ j,Y j e)/(Fintype.card J : ℝ) := by
  simp only [gibbsVector,all_tied_weights _ ε a ht,← Finset.mul_sum]
  ring

theorem empty_edge_errors (Y : J → Fin 0 → ℝ) (c : Fin 0 → ℝ) (ε : ℝ) (i : J) :
    gibbsVector Y c ε-Y i=0 ∧ ‖gibbsVector Y c ε-Y i‖=0 ∧
    l1 (gibbsVector Y c ε-Y i)=0 ∧ radius Y i=0 := by
  have he : gibbsVector Y c ε-Y i=0 := by ext e;exact Fin.elim0 e
  refine ⟨he,by rw [he,norm_zero],by simp [l1],?_⟩
  apply le_antisymm
  · simpa using radius_le_edge_count Y (by intro j e;exact Fin.elim0 e) i
  · exact radius_nonnegative Y i

/-- Full original T6.GRAD incidence model; ε>0, arbitrary finite binary rows,
nonnegative capacities and ambient derivatives, including all capacity faces. -/
theorem original_T6_GRAD (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ)
    (hY : ∀ j e,Y j e=0 ∨ Y j e=1) (_hc : ∀ e,0 ≤ c e) (hε : 0 < ε) :
    HasFDerivAt (fun d => IncidenceSoftMin.freeEnergy Y d ε) (FiniteCuts.cost (gibbsVector Y c ε)) c ∧
    (∀ e,deriv (fun t : ℝ => IncidenceSoftMin.freeEnergy Y (c+t • coordinateVector e) ε) 0=gibbsVector Y c ε e) ∧
    (∀ i,radius Y i ≤ Fintype.card E ∧ radius Y i=Finset.univ.sup' Finset.univ_nonempty
      (fun j => ((support (Y j) ∆ support (Y i)).card : ℝ))) ∧
    (Fintype.card J=1 → ∀ i,gibbsVector Y c ε=Y i) ∧
    (∀ (i : J) (hN : 1 < Fintype.card J),c ∈ FiniteCuts.chamber Y i →
      0 < gap (IncidenceSoftMin.costs Y c) i hN ∧
      ‖gibbsVector Y c ε-Y i‖ ≤ ((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε) ∧
      l1 (gibbsVector Y c ε-Y i) ≤ radius Y i*((Fintype.card J-1 : ℕ) : ℝ)*exp (-gap (IncidenceSoftMin.costs Y c) i hN/ε)) := by
  classical
  refine ⟨freeEnergy_hasFDerivAt Y c ε hε,coordinate_derivative Y c ε hε,
    fun i => ⟨radius_le_edge_count Y hY i,radius_is_max_symmDiff Y hY i⟩,
    fun h i => singleton_gradient Y c ε h i,?_⟩
  intro i hN hu
  exact ⟨gap_positive _ i hN hu,(gradient_gap_bounds Y c ε hε hY i hN).1,
    (gradient_gap_bounds Y c ε hε hY i hN).2⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem graph_freeEnergy_return (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ) (ε : ℝ) :
    GraphSoftMin.freeEnergy G T A c ε=IncidenceSoftMin.freeEnergy (CutGraph.incidence G T A) c ε := by
  unfold GraphSoftMin.freeEnergy IncidenceSoftMin.freeEnergy
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  rw [GraphSoftMin.cost_incidence_return]
  rfl

theorem actual_graph_gradient (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    HasFDerivAt (fun d => GraphSoftMin.freeEnergy G T A d ε)
      (FiniteCuts.cost (gibbsVector (CutGraph.incidence G T A) c ε)) c := by
  simpa only [graph_freeEnergy_return] using
    freeEnergy_hasFDerivAt (CutGraph.incidence G T A) c ε hε

theorem actual_graph_gap_bounds (G : CutGraph.Graph V E) (T A : Finset V) (c : E → ℝ)
    (ε : ℝ) (hε : 0 < ε) (s : CutGraph.Cut T A)
    (hN : 1 < Fintype.card (CutGraph.Cut T A)) :
    ‖gibbsVector (CutGraph.incidence G T A) c ε-CutGraph.incidence G T A s‖ ≤
      ((Fintype.card (CutGraph.Cut T A)-1 : ℕ) : ℝ)*
        exp (-gap (IncidenceSoftMin.costs (CutGraph.incidence G T A) c) s hN/ε) ∧
    l1 (gibbsVector (CutGraph.incidence G T A) c ε-CutGraph.incidence G T A s) ≤
      radius (CutGraph.incidence G T A) s*((Fintype.card (CutGraph.Cut T A)-1 : ℕ) : ℝ)*
        exp (-gap (IncidenceSoftMin.costs (CutGraph.incidence G T A) c) s hN/ε) :=
  gradient_gap_bounds _ c ε hε (CutGraph.incidence_binary G T A) s hN

end SixBirdsQGGR.Replica.SoftMinGradient
