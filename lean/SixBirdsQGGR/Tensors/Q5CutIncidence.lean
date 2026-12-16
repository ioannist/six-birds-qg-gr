import SixBirdsQGGR.Tensors.Q5BridgeCuts

/-! Different original Q5 interior assignments have different full fourteen-
edge incidence vectors, including the tied constant assignments. Equality of
grouped capacity signatures is a separate, weaker comparison. -/
noncomputable section
namespace SixBirdsQGGR.Q5.Graph

theorem bool_probe_injective (t : Bool) :
    Function.Injective (fun x : Bool => if t≠x then (1 : ℝ) else 0) := by
  intro x y he
  cases t <;> cases x <;> cases y <;> norm_num at *

theorem cut_incidence_injective (A : Finset (Fin 8)) :
    Function.Injective (fun b : Fin 5 → Bool => CutGraph.incidence graph terminals (region A) (cutOfBits A b)) := by
  intro b c he
  have h0 := congrFun he 0
  change (if b 0≠decide (0∈A) then (1 : ℝ) else 0)=(if c 0≠decide (0∈A) then 1 else 0) at h0
  have hb0 : b 0=c 0 := bool_probe_injective (decide (0∈A)) (by simpa only [ne_comm] using h0)
  have h1 := congrFun he 10
  change (if b 1≠decide (4∈A) then (1 : ℝ) else 0)=(if c 1≠decide (4∈A) then 1 else 0) at h1
  have hb1 : b 1=c 1 := bool_probe_injective (decide (4∈A)) (by simpa only [ne_comm] using h1)
  have h2 := congrFun he 4
  change (if b 0≠b 2 then (1 : ℝ) else 0)=(if c 0≠c 2 then 1 else 0) at h2
  rw [hb0] at h2
  have hb2 : b 2=c 2 := bool_probe_injective (c 0) h2
  have h3 := congrFun he 5
  change (if b 0≠b 3 then (1 : ℝ) else 0)=(if c 0≠c 3 then 1 else 0) at h3
  rw [hb0] at h3
  have hb3 : b 3=c 3 := bool_probe_injective (c 0) h3
  have h4 := congrFun he 6
  change (if b 0≠b 4 then (1 : ℝ) else 0)=(if c 0≠c 4 then 1 else 0) at h4
  rw [hb0] at h4
  have hb4 : b 4=c 4 := bool_probe_injective (c 0) h4
  funext i
  fin_cases i <;> assumption

theorem tied_constants_incidence_ne (A : Finset (Fin 8)) :
    CutGraph.incidence graph terminals (region A) (cutOfBits A (canonicalBits false false))≠
      CutGraph.incidence graph terminals (region A) (cutOfBits A (canonicalBits true true)) :=
  fun he => canonical_constants_ne (cut_incidence_injective A he)

end SixBirdsQGGR.Q5.Graph
