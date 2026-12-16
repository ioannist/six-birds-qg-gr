import SixBirdsQGGR.Substrate.SiblingCensus.CensusRelations
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.SiblingCensus.DependentControl
open InputFamily InputCode

/-- Separately pinned shared-spectrum dependence; primaryLens is unchanged. -/
def shift (a : Fin 2122) : Fin 32 :=
  ⟨((BornCalculus.Census.censusCase a).raw.z 0).natAbs %32,Nat.mod_lt _ (by norm_num)⟩
def lensEquiv (a : Fin 2122) : Fin 32 ≃ Fin 32 := Equiv.addRight (shift a)
def lens (a : Fin 2122) : Fin 32 → Fin 32 := lensEquiv a

def prototype (a : Fin 2122) : Matrix (Fin 32) (Fin 32) ℝ :=
  fun x i => if i=(lensEquiv a).symm x then 1 else 0

theorem prototype_stochastic (a : Fin 2122) : GeoSBT.IsStochastic (prototype a) := by
  intro x
  constructor
  · intro i;unfold prototype;split_ifs <;> norm_num
  · simp [prototype]

theorem prototype_supported (a : Fin 2122) : GeoSBT.FiberSupported (lens a) (prototype a) := by
  intro x i h
  unfold prototype
  have hn : i ≠ (lensEquiv a).symm x := by
    intro he;apply h
    rw [he]
    exact (lensEquiv a).apply_symm_apply x
  exact if_neg hn

def macroKernel (a : Fin 2122) : Matrix (Fin 32) (Fin 32) ℝ :=
  prototype a*micro retainedK a*GeoSBT.coarseMatrix (lens a)

theorem macro_stochastic (a : Fin 2122) : GeoSBT.IsStochastic (macroKernel a) := by
  simpa only [macroKernel,pow_one] using (GeoSBT.closure_and_macro_stochastic
    (micro retainedK a) (lens a) (prototype a)
    (micro_stochastic retainedK retained_nonnegative retained_rows_positive a)
    (prototype_stochastic a) 1).2

theorem macro_entry_bounds (a : Fin 2122) (x y : Fin 32) :
    0 ≤ macroKernel a x y ∧ macroKernel a x y ≤ 1 := by
  have h := macro_stochastic a x
  refine ⟨h.1 y,?_⟩
  have he := Finset.single_le_sum (fun z (_ : z ∈ Finset.univ) => h.1 z) (Finset.mem_univ y)
  simpa only [h.2] using he

def symmetrized (a : Fin 2122) (x y : Fin 32) : ℝ :=
  (macroKernel a x y+macroKernel a y x)/2

theorem symmetrized_symmetric (a : Fin 2122) (x y : Fin 32) :
    symmetrized a x y=symmetrized a y x := by unfold symmetrized;ring

theorem symmetrized_bounds (a : Fin 2122) (x y : Fin 32) :
    0 ≤ symmetrized a x y ∧ symmetrized a x y ≤ 1 := by
  obtain ⟨hxy,hxy'⟩ := macro_entry_bounds a x y
  obtain ⟨hyx,hyx'⟩ := macro_entry_bounds a y x
  unfold symmetrized
  constructor <;> linarith

theorem literal_cost_nonnegative (a : Fin 2122) (x y : Fin 32) :
    0 ≤ GeoSBT.flooredLikelihoodCost (symmetrized a x y) InputFamily.floor :=
  GeoSBT.flooredLikelihoodCost_nonneg (symmetrized_bounds a x y).2
    (by norm_num [InputFamily.floor]) (by norm_num [InputFamily.floor])

def edgeCost (a : Fin 2122) (x y : Fin 32) : ℝ≥0∞ :=
  if x=y then 0 else if 0<symmetrized a x y then
    ENNReal.ofReal (GeoSBT.flooredLikelihoodCost (symmetrized a x y) InputFamily.floor) else ⊤

theorem edge_symmetric (a : Fin 2122) (x y : Fin 32) : edgeCost a x y=edgeCost a y x := by
  unfold edgeCost
  rw [symmetrized_symmetric a x y]
  by_cases h : x=y
  · subst y;simp
  · rw [if_neg h,if_neg (Ne.symm h)]

def distance (a : Fin 2122) := GeoSBT.weightedEdist (edgeCost a)
def metric (a : Fin 2122) := GeoSBT.weightedPseudoEMetricSpace (edgeCost a) (edge_symmetric a)

def law (a : Fin 2122) (p : Preparation) (x : Fin 32) : ℝ :=
  ∑ i,if lens a i=x then p.val i else 0

theorem law_decoder (a : Fin 2122) (p : Preparation) (i : Fin 32) :
    law a p (lens a i)=p.val i := by
  unfold law
  have he (j : Fin 32) : lens a j=lens a i ↔ j=i :=
    (lensEquiv a).injective.eq_iff
  simp only [he]
  simp

theorem law_distribution (a : Fin 2122) (p : Preparation) : GeoSBT.IsDistribution (law a p) := by
  constructor
  · intro x
    exact Finset.sum_nonneg (fun i _ => by split_ifs;exact p.property.1 i;exact le_rfl)
  · unfold law
    rw [Finset.sum_comm]
    simpa using p.property.2

def qG (a : Fin 2122) (p : Preparation) := (distance a,law a p)

theorem actual_dependent_geometry_injective (a : Fin 2122) : Function.Injective (qG a) := by
  intro p q he
  apply Subtype.ext
  funext i
  have h := congrFun (congrArg Prod.snd he) (lens a i)
  change law a p (lens a i)=law a q (lens a i) at h
  simpa only [law_decoder] using h

/-- Genuine full-domain factorization on realized image. This control catches
an incorrect pipeline that calls every shared-spectrum/dependent case sibling. -/
theorem actual_quantum_factors_dependent_geometry (a : Fin 2122) :
    ∃ f : Set.range (qG a) → BornCalculus.M2,
      ∀ p,InputFamily.qQ a p=f ⟨qG a p,⟨p,rfl⟩⟩ := by
  apply (BornCalculus.factor_on_image_iff _ _).mpr
  intro p q he
  exact congrArg (InputFamily.qQ a) (actual_dependent_geometry_injective a he)

theorem actual_join_factors_dependent_geometry (a : Fin 2122) :
    ∃ f : Set.range (qG a) → Preparation,
      ∀ p,InputFamily.join a p=f ⟨qG a p,⟨p,rfl⟩⟩ := by
  apply (BornCalculus.factor_on_image_iff _ _).mpr
  intro p q he
  exact actual_dependent_geometry_injective a he

end SixBirdsQGGR.Substrate.SiblingCensus.DependentControl

namespace SixBirdsQGGR.Substrate.SiblingCensus.DependentControl
open InputFamily

theorem dependent_control_has_no_quantum_split (a : Fin 2122) :
    ¬ ∃ p q : Preparation,qG a p=qG a q ∧ InputFamily.qQ a p ≠ InputFamily.qQ a q := by
  rintro ⟨p,q,hG,hQ⟩
  exact hQ (congrArg (InputFamily.qQ a) (actual_dependent_geometry_injective a hG))

/-- All constructor and full-domain factorization obligations are proved for
this deliberately lossless shared-spectrum-dependent control. -/
theorem all_retained_dependent_nonsibling_controls (a : Fin 2122) :
    GeoSBT.IsStochastic (macroKernel a) ∧
    (∀ p : Preparation,GeoSBT.IsDistribution (law a p)) ∧
    Function.Injective (qG a) ∧
    (∃ f : Set.range (qG a) → BornCalculus.M2,
      ∀ p,InputFamily.qQ a p=f ⟨qG a p,⟨p,rfl⟩⟩) ∧
    (¬ ∃ p q : Preparation,qG a p=qG a q ∧ InputFamily.qQ a p ≠ InputFamily.qQ a q) :=
  ⟨macro_stochastic a,law_distribution a,actual_dependent_geometry_injective a,
    actual_quantum_factors_dependent_geometry a,dependent_control_has_no_quantum_split a⟩

end SixBirdsQGGR.Substrate.SiblingCensus.DependentControl
