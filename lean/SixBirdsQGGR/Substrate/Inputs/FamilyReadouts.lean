import SixBirdsQGGR.Substrate.Inputs.RetainedAction
import SixBirdsQGGR.Substrate.Inputs.PlotMetric
import SixBirdsQGGR.Substrate.Inputs.PlotCosts
import SixBirdsQGGR.Substrate.Inputs.PlotQuotient
import BornCalculus.Census.FullWitness

/-! Actual 2122 input-family maps on one and the same whole preparation simplex.
Born frame/labels are the inspected retained source constants; raw native K is
literal dyadic data. The Plot micro kernel is explicitly a distinct proxy.
No coherence, sibling result or autonomous parent dynamics is assumed. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.InputFamily
open Matrix Retained
abbrev Preparation := BornCalculus.Simplex32
variable (K : Fin 2122 → Retained.Kernel)
variable (hK : ∀ a i j,0 ≤ K a i j) (hrow : ∀ a i,0 < rows (K a) i)

def frame (a : Fin 2122) := BornCalculus.Census.censusFrame a
def retainedLabels (a : Fin 2122) := BornCalculus.Census.censusLabels a
def qQ (a : Fin 2122) (p : Preparation) := BornCalculus.frameEncoding (frame a) p

def primaryLens (i : Fin 32) : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by norm_num)⟩
def prototype : Matrix (Fin 4) (Fin 32) ℝ := fun x i => if primaryLens i=x then 1/8 else 0

theorem prototype_stochastic : GeoSBT.IsStochastic prototype := by
  intro x
  constructor
  · intro i
    unfold prototype
    split_ifs <;> norm_num
  · fin_cases x <;> norm_num [prototype,primaryLens,Fin.sum_univ_succ]

theorem prototype_supported : GeoSBT.FiberSupported primaryLens prototype := by
  intro x i h
  simp [prototype,h]

theorem prototype_repackage_identity : prototype*GeoSBT.coarseMatrix primaryLens=1 :=
  GeoSBT.lift_coarse_identity _ _ prototype_stochastic prototype_supported

def micro (a : Fin 2122) : Retained.Kernel := proxy (K a)
def macroKernel (a : Fin 2122) : Matrix (Fin 4) (Fin 4) ℝ :=
  prototype*micro K a*GeoSBT.coarseMatrix primaryLens

include hK hrow in
theorem micro_stochastic (a : Fin 2122) : GeoSBT.IsStochastic (micro K a) :=
  Retained.proxy_stochastic (K a) (hK a) (hrow a)

include hK hrow in
theorem macro_stochastic (a : Fin 2122) : GeoSBT.IsStochastic (macroKernel K a) := by
  simpa only [macroKernel,pow_one] using (GeoSBT.closure_and_macro_stochastic
    (micro K a) primaryLens prototype (micro_stochastic K hK hrow a) prototype_stochastic 1).2

include hK hrow in
theorem macro_entry_bounds (a : Fin 2122) (x y : Fin 4) : 0 ≤ macroKernel K a x y ∧ macroKernel K a x y ≤ 1 := by
  have h := macro_stochastic K hK hrow a x
  refine ⟨h.1 y,?_⟩
  have he := Finset.single_le_sum (fun z (_ : z ∈ Finset.univ) => h.1 z) (Finset.mem_univ y)
  simpa only [h.2] using he

def symmetrized (a : Fin 2122) (x y : Fin 4) : ℝ := (macroKernel K a x y+macroKernel K a y x)/2

theorem symmetrized_symmetric (a : Fin 2122) (x y : Fin 4) : symmetrized K a x y=symmetrized K a y x := by
  unfold symmetrized
  ring

include hK hrow in
theorem symmetrized_bounds (a : Fin 2122) (x y : Fin 4) :
    0 ≤ symmetrized K a x y ∧ symmetrized K a x y ≤ 1 := by
  obtain ⟨hxy,hxy'⟩ := macro_entry_bounds K hK hrow a x y
  obtain ⟨hyx,hyx'⟩ := macro_entry_bounds K hK hrow a y x
  unfold symmetrized
  constructor <;> linarith

def floor : ℝ := 1/1048576

def edgeCost (a : Fin 2122) (x y : Fin 4) : ℝ≥0∞ :=
  if x=y then 0 else if 0 < symmetrized K a x y then
    ENNReal.ofReal (GeoSBT.flooredLikelihoodCost (symmetrized K a x y) floor) else ⊤

include hK hrow in
theorem literal_cost_nonnegative (a : Fin 2122) (x y : Fin 4) :
    0 ≤ GeoSBT.flooredLikelihoodCost (symmetrized K a x y) floor :=
  GeoSBT.flooredLikelihoodCost_nonneg (symmetrized_bounds K hK hrow a x y).2 (by norm_num [floor]) (by norm_num [floor])

theorem edge_cost_symmetric (a : Fin 2122) (x y : Fin 4) : edgeCost K a x y=edgeCost K a y x := by
  unfold edgeCost
  rw [symmetrized_symmetric K a x y]
  by_cases h : x=y
  · subst y;simp
  · rw [if_neg h,if_neg (Ne.symm h)]

def distance (a : Fin 2122) : Fin 4 → Fin 4 → ℝ≥0∞ := GeoSBT.weightedEdist (edgeCost K a)

def metricStructure (a : Fin 2122) : PseudoEMetricSpace (Fin 4) :=
  GeoSBT.weightedPseudoEMetricSpace (edgeCost K a) (edge_cost_symmetric K a)

theorem distance_laws (a : Fin 2122) (x y z : Fin 4) :
    distance K a x x=0 ∧ distance K a x y=distance K a y x ∧
    distance K a x z ≤ distance K a x y+distance K a y z :=
  ⟨GeoSBT.weightedEdist_self _ _,GeoSBT.weightedEdist_symm _ (edge_cost_symmetric K a) _ _,
    GeoSBT.weightedEdist_triangle _ _ _ _⟩

def measure (p : Preparation) (x : Fin 4) : ℝ := ∑ i,if primaryLens i=x then p.val i else 0

theorem measure_distribution (p : Preparation) : GeoSBT.IsDistribution (measure p) := by
  classical
  constructor
  · intro x
    exact Finset.sum_nonneg (fun i _ => by split_ifs;exact p.property.1 i;exact le_rfl)
  · unfold measure
    rw [Finset.sum_comm]
    simpa using p.property.2

def qG (a : Fin 2122) (p : Preparation) := (distance K a,measure p)
def join (_a : Fin 2122) (p : Preparation) := p

theorem common_domain_readouts (a : Fin 2122) (p : Preparation) :
    GeoSBT.IsDistribution (qG K a p).2 ∧ join a p=p := ⟨measure_distribution p,rfl⟩

theorem retained_frame_domain (a : Fin 2122) (p : Preparation) :
    BornCalculus.GIsDensity 32 (frame a).s (qQ a p) := BornCalculus.frame_encoding_domain _ _

theorem kernel_only_metric_factors_any_parent {Y : Type*} (a : Fin 2122) (parent : Preparation → Y) :
    ∃ f : Set.range parent → (Fin 4 → Fin 4 → ℝ≥0∞),
      ∀ p : Preparation,distance K a=f ⟨parent p,⟨p,rfl⟩⟩ := ⟨fun _ => distance K a,fun _ => rfl⟩

end SixBirdsQGGR.Substrate.InputFamily
