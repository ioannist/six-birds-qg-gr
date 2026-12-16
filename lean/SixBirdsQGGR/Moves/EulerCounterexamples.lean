import SixBirdsQGGR.Moves.GraphCounterexamples

/-! A direct rank-one trivial-local-system realization of Verified XII's
graph Euler argument. The differential is the actual rational incidence
coboundary on the very same triangle/star endpoints used for min-cuts.
`H0` is its kernel and `H1` its cokernel; dimensions are derived, not fields
supplied by a target-assuming record. No statement about arbitrary Cech
covers or higher-dimensional nerves is made. -/

noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.Moves.Counterexamples
open CutGraph

def trivialDelta {V E : Type*} (G : CutGraph.Graph V E) : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x e := x (G.target e) - x (G.source e)
  map_add' x y := by
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

abbrev graphH0 {V E : Type*} (G : CutGraph.Graph V E) := (trivialDelta G).ker
abbrev graphH1 {V E : Type*} (G : CutGraph.Graph V E) := (E → ℚ) ⧸ (trivialDelta G).range

/-- Verified XII `thm:euler`, specialized to rank one and identity transports,
proved here by its actual rank-nullity/cokernel argument. The hypotheses are
finite vertex and edge carriers; connectedness is unnecessary for this law. -/
theorem trivial_graph_euler {V E : Type*} [Fintype V] [Fintype E]
    (G : CutGraph.Graph V E) :
    Module.finrank ℚ (graphH0 G) + Fintype.card E =
      Module.finrank ℚ (graphH1 G) + Fintype.card V := by
  have h0 := LinearMap.finrank_range_add_finrank_ker (trivialDelta G)
  have h1 := Submodule.finrank_quotient_add_finrank (trivialDelta G).range
  have hv : Module.finrank ℚ (V → ℚ) = Fintype.card V :=
    Module.finrank_fintype_fun_eq_card ℚ
  have he : Module.finrank ℚ (E → ℚ) = Fintype.card E :=
    Module.finrank_fintype_fun_eq_card ℚ
  change Module.finrank ℚ (graphH1 G) +
    Module.finrank ℚ (trivialDelta G).range = Module.finrank ℚ (E → ℚ) at h1
  change Module.finrank ℚ (trivialDelta G).range +
    Module.finrank ℚ (graphH0 G) = Module.finrank ℚ (V → ℚ) at h0
  omega

theorem triangle_parallel_constant (x : graphH0 triangleGraph) (v : Fin 3) :
    x.val v = x.val 0 := by
  have h : trivialDelta triangleGraph x.val = 0 := x.property
  have h01 := congrFun h 0
  have h02 := congrFun h 1
  change x.val 1 - x.val 0 = 0 at h01
  change x.val 2 - x.val 0 = 0 at h02
  fin_cases v
  · rfl
  · exact sub_eq_zero.mp h01
  · exact sub_eq_zero.mp h02
theorem star_parallel_constant (x : graphH0 starGraph) (v : Fin 4) :
    x.val v = x.val 0 := by
  have h : trivialDelta starGraph x.val = 0 := x.property
  have h03 := congrFun h 0
  have h13 := congrFun h 1
  have h23 := congrFun h 2
  change x.val 3 - x.val 0 = 0 at h03
  change x.val 3 - x.val 1 = 0 at h13
  change x.val 3 - x.val 2 = 0 at h23
  fin_cases v
  · rfl
  · change x.val 1 = x.val 0
    exact (sub_eq_zero.mp h13).symm.trans (sub_eq_zero.mp h03)
  · change x.val 2 = x.val 0
    exact (sub_eq_zero.mp h23).symm.trans (sub_eq_zero.mp h03)
  · exact sub_eq_zero.mp h03

/-- Explicit construction of all parallel sections from a single scalar. -/
def constantSectionEquiv {V E : Type*} (G : CutGraph.Graph V E) (base : V)
    (hconst : ∀ x : graphH0 G, ∀ v, x.val v = x.val base) :
    ℚ ≃ₗ[ℚ] graphH0 G where
  toFun a := ⟨fun _ => a, by
    change trivialDelta G (fun _ => a) = 0
    ext e
    simp [trivialDelta]⟩
  invFun x := x.val base
  left_inv a := rfl
  right_inv x := by
    apply Subtype.ext
    funext v
    exact (hconst x v).symm
  map_add' a b := by
    apply Subtype.ext
    rfl
  map_smul' c a := by
    apply Subtype.ext
    rfl

def triangleH0Equiv : ℚ ≃ₗ[ℚ] graphH0 triangleGraph :=
  constantSectionEquiv triangleGraph 0 triangle_parallel_constant
def starH0Equiv : ℚ ≃ₗ[ℚ] graphH0 starGraph :=
  constantSectionEquiv starGraph 0 star_parallel_constant

theorem triangle_H0_dimension : Module.finrank ℚ (graphH0 triangleGraph) = 1 := by
  simpa using triangleH0Equiv.finrank_eq.symm
theorem star_H0_dimension : Module.finrank ℚ (graphH0 starGraph) = 1 := by
  simpa using starH0Equiv.finrank_eq.symm
theorem triangle_H1_dimension : Module.finrank ℚ (graphH1 triangleGraph) = 1 := by
  have h := trivial_graph_euler triangleGraph
  rw [triangle_H0_dimension] at h
  norm_num at h
  omega
theorem star_H1_dimension : Module.finrank ℚ (graphH1 starGraph) = 0 := by
  have h := trivial_graph_euler starGraph
  rw [star_H0_dimension] at h
  norm_num at h
  omega

/-- Ordinary first graph Betti number in its rational graph-cochain model. -/
def firstBetti {V E : Type*} [Fintype V] [Fintype E] (G : CutGraph.Graph V E) : ℕ :=
  Module.finrank ℚ (graphH1 G)
def cohomologicalEuler {V E : Type*} [Fintype V] [Fintype E] (G : CutGraph.Graph V E) : ℤ :=
  (Module.finrank ℚ (graphH0 G) : ℤ) - Module.finrank ℚ (graphH1 G)
def vertexEdgeEuler {V E : Type*} [Fintype V] [Fintype E] (_G : CutGraph.Graph V E) : ℤ :=
  (Fintype.card V : ℤ) - Fintype.card E

theorem euler_return {V E : Type*} [Fintype V] [Fintype E] (G : CutGraph.Graph V E) :
    cohomologicalEuler G = vertexEdgeEuler G := by
  have h := trivial_graph_euler G
  have hz := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hz
  dsimp [cohomologicalEuler, vertexEdgeEuler]
  omega

inductive GraphWalk {V E : Type*} (G : CutGraph.Graph V E) : V → V → Prop
  | refl (u : V) : GraphWalk G u u
  | edge (e : E) : GraphWalk G (G.source e) (G.target e)
  | reverse {u v : V} : GraphWalk G u v → GraphWalk G v u
  | trans {u v w : V} : GraphWalk G u v → GraphWalk G v w → GraphWalk G u w
def GraphConnected {V E : Type*} (G : CutGraph.Graph V E) : Prop :=
  ∀ u v, GraphWalk G u v

theorem triangle_connected : GraphConnected triangleGraph := by
  have rooted : ∀ v, GraphWalk triangleGraph 0 v := by
    intro v
    fin_cases v
    · exact .refl 0
    · exact .edge 0
    · exact .edge 1
  intro u v
  exact .trans (.reverse (rooted u)) (rooted v)
theorem star_connected : GraphConnected starGraph := by
  have rooted : ∀ v, GraphWalk starGraph 0 v := by
    intro v
    fin_cases v
    · exact .refl 0
    · exact .trans (.edge 0) (.reverse (.edge 1))
    · exact .trans (.edge 0) (.reverse (.edge 2))
    · exact .edge 0
  intro u v
  exact .trans (.reverse (rooted u)) (rooted v)

theorem deltaY_vertex_edge_counts :
    Fintype.card (Fin 3) = 3 ∧ Fintype.card (Fin 3) = 3 ∧
    Fintype.card (Fin 4) = 4 ∧ Fintype.card (Fin 3) = 3 := by norm_num
theorem deltaY_betti_change : firstBetti triangleGraph = 1 ∧ firstBetti starGraph = 0 := by
  exact ⟨triangle_H1_dimension, star_H1_dimension⟩
theorem deltaY_cohomological_euler_change :
    cohomologicalEuler triangleGraph = 0 ∧ cohomologicalEuler starGraph = 1 := by
  norm_num [cohomologicalEuler, triangle_H0_dimension, triangle_H1_dimension,
    star_H0_dimension, star_H1_dimension]
theorem deltaY_betti_ne : firstBetti triangleGraph ≠ firstBetti starGraph := by
  rw [deltaY_betti_change.1, deltaY_betti_change.2]
  norm_num
theorem deltaY_cohomological_euler_ne :
    cohomologicalEuler triangleGraph ≠ cohomologicalEuler starGraph := by
  rw [deltaY_cohomological_euler_change.1, deltaY_cohomological_euler_change.2]
  norm_num

end SixBirdsQGGR.Moves.Counterexamples
