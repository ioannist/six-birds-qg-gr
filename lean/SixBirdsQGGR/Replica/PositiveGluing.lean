import SixBirdsQGGR.Replica.PositiveGluing.Bridge

/-! Original T6.GLUING: the full unnormalized positive vector and its actual
interface contraction precede normalization, followed by coordinatewise
min-plus valuation at a fixed finite graph. No quantum moment claim. -/
noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.PositiveGluing
open Real FiniteSoftMin

variable {X H I K Y E F : Type*}
variable [Fintype X] [Fintype H] [Fintype I] [Fintype K] [Fintype Y] [Fintype E] [Fintype F]
variable [DecidableEq X] [DecidableEq H] [DecidableEq I] [DecidableEq K] [DecidableEq Y]

theorem original_positive_transfer (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (w : E→ℝ) (v : F→ℝ)
    (hw : ∀ e,0<w e) (hv : ∀ f,0<v f) :
    ∀ (x : X→Bool) (y : Y→Bool),
      (∀ i : I→Bool,0<table G w x i ∧ 0<table Q v i y) ∧
      0<table (glue G Q) (Sum.elim w v) x y ∧
      table (glue G Q) (Sum.elim w v) x y=∑ i : I→Bool,table G w x i*table Q v i y := by
  intro x y
  exact ⟨fun i => ⟨table_positive G w hw x i,table_positive Q v hv i y⟩,
    table_positive (glue G Q) (Sum.elim w v) (by intro e; cases e <;> simp_all) x y,
    table_glue G Q w v x y⟩

theorem original_tropical_transfer (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (c : E→ℝ) (d : F→ℝ)
    (x : X→Bool) (y : Y→Bool) :
    hardTable (glue G Q) (Sum.elim c d) x y=
      minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y) ∧
    Tendsto (fun q : ℝ => -log (∑ i : I→Bool,
      table G (fun e => exp (-c e*log q)) x i*
      table Q (fun f => exp (-d f*log q)) i y)/log q)
      atTop (𝓝 (minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y))) :=
  ⟨hard_table_glue G Q c d x y,glued_valuation_limit G Q c d x y⟩

theorem original_full_graph_vector {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T : Finset V) (c : E→ℝ) :
    ∀ b : T→Bool,
    (∀ q : ℝ,0<boundary G T (fun e => exp (-c e*log q)) b) ∧
    Tendsto (fun q : ℝ => -log (boundary G T (fun e => exp (-c e*log q)) b)/log q)
      atTop (𝓝 (CutGraph.minCut G T (regionOfMask T b) c)) := by
  intro b
  exact ⟨fun q => boundary_pos G T _ (fun _ => exp_pos _) b,all_mask_limit G T b c⟩
end SixBirdsQGGR.Replica.PositiveGluing
