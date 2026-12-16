import SixBirdsQGGR.Cuts.Graph

noncomputable section
open scoped BigOperators
open Filter Topology

namespace SixBirdsQGGR.FiniteCuts

variable {E J : Type*} [Fintype E] [Fintype J] [Nonempty J]

theorem value_hasFDerivAt (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ chamber Y j) : HasFDerivAt (value Y) (cost (Y j)) c :=
  (cost (Y j)).hasFDerivAt.congr_of_eventuallyEq (value_eventually_eq Y j c hc)

theorem value_hasDerivAt (Y : J → E → ℝ) (j : J) (c h : E → ℝ)
    (hc : c ∈ chamber Y j) :
    HasDerivAt (fun t : ℝ => value Y (c+t • h)) (cost (Y j) h) 0 := by
  have hf : HasDerivAt (fun t : ℝ => c+t • h) h 0 := by
    simpa only [Pi.add_apply,zero_add,one_smul] using
      (hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  have hd := (value_hasFDerivAt Y j c hc).comp_hasDerivAt_of_eq 0 hf (by simp)
  simpa using hd

theorem value_capacity_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : J → E → ℝ) (j : J) (c : E → ℝ) (hc : c ∈ chamber Y j)
    (B : X →L[ℝ] (E → ℝ)) (v : X) :
    HasDerivAt (fun t : ℝ => value Y (c+t • B v)) (∑ e, Y j e*(B v) e) 0 :=
  value_hasDerivAt Y j c (B v) hc

theorem value_hasFDerivAt_row (Y : J → E → ℝ) (j : J) (c : E → ℝ)
    (hc : c ∈ rowChamber Y j) : HasFDerivAt (value Y) (cost (Y j)) c :=
  (cost (Y j)).hasFDerivAt.congr_of_eventuallyEq (value_eventually_eq_rowChamber Y j c hc)

theorem value_hasDerivAt_row (Y : J → E → ℝ) (j : J) (c h : E → ℝ)
    (hc : c ∈ rowChamber Y j) :
    HasDerivAt (fun t : ℝ => value Y (c+t • h)) (cost (Y j) h) 0 := by
  have hf : HasDerivAt (fun t : ℝ => c+t • h) h 0 := by
    simpa only [Pi.add_apply,zero_add,one_smul] using
      (hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  have hd := (value_hasFDerivAt_row Y j c hc).comp_hasDerivAt_of_eq 0 hf (by simp)
  simpa using hd

theorem value_capacity_derivative_row {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : J → E → ℝ) (j : J) (c : E → ℝ) (hc : c ∈ rowChamber Y j)
    (B : X →L[ℝ] (E → ℝ)) (v : X) :
    HasDerivAt (fun t : ℝ => value Y (c+t • B v)) (∑ e, Y j e*(B v) e) 0 :=
  value_hasDerivAt_row Y j c (B v) hc

end SixBirdsQGGR.FiniteCuts

namespace SixBirdsQGGR.CutGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem minCut_hasFDerivAt (G : Graph V E) (T A : Finset V) (s : Cut T A)
    (c : E → ℝ) (hc : c ∈ FiniteCuts.rowChamber (incidence G T A) s) :
    HasFDerivAt (minCut G T A) (FiniteCuts.cost (incidence G T A s)) c :=
  FiniteCuts.value_hasFDerivAt_row _ _ _ hc

theorem minCut_capacity_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : Graph V E) (T A : Finset V) (s : Cut T A) (c : E → ℝ)
    (hc : c ∈ FiniteCuts.rowChamber (incidence G T A) s)
    (B : X →L[ℝ] (E → ℝ)) (v : X) :
    HasDerivAt (fun t : ℝ => minCut G T A (c+t • B v))
      (∑ e, incidence G T A s e*(B v) e) 0 :=
  FiniteCuts.value_capacity_derivative_row _ _ _ hc B v

end SixBirdsQGGR.CutGraph
