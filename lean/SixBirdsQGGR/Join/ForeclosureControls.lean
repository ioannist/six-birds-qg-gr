import SixBirdsQGGR.Join.Foreclosure
import SixBirdsQGGR.Join.PackageInstance

/-! Full-family obstruction controls using the actual package/cost/source model.
The frozen horizon bounds candidate payment indices; no physical family or global
refinement search is certified. Exact full list covers and omitted-prefix controls
separate genuine negatives from failed/sampled searches. -/
namespace SixBirdsQGGR.Packages.ForeclosureExample
open PackageExample
open RefinementFamily

def family (H : Nat) : RefinementFamily Nat := ⟨Set.univ,id,H⟩
def lawful (n : Nat) : Prop := (candidate n).package.PackageJoin
def strict (n : Nat) : Prop := (candidate n).Certificate
def anti (n : Nat) : Prop := (candidate n).AntiProduct

theorem complete_cover (H : Nat) : (family H).Covers (List.range (H+1)) := by
  intro i
  simp [Covers,Within,family,List.mem_range,Nat.lt_succ_iff]

theorem lawful_every_candidate (n : Nat) : lawful n := full_package_join

theorem strict_implies_anti (n : Nat) (h : strict n) : anti n := h.2.1

theorem zero_is_within (H : Nat) : (family H).Within 0 :=
  ⟨Set.mem_univ _,Nat.zero_le _⟩

theorem no_lawful_obstruction_refuted (H : Nat) : ¬ (family H).NoLawfulRefinement lawful :=
  (family H).lawful_witness_refutes_obstruction 0 (zero_is_within H) full_package_join

theorem positive_certificate_refutes_noStrict (H : Nat) (h : 3 ≤ H) :
    ¬ (family H).NoStrictJoin lawful strict :=
  (family H).strict_witness_refutes_obstruction 3 ⟨Set.mem_univ _,h⟩
    full_package_join fully_paid_strict_package

theorem noStrict_iff_small_horizon (H : Nat) :
    (family H).NoStrictJoin lawful strict ↔ H < 3 := by
  constructor
  · intro hn
    by_contra h
    exact positive_certificate_refutes_noStrict H (by omega) hn
  · intro h ⟨i,hi,_,hs⟩
    have hc : 3 ≤ i := (certificate_iff_budget i).mp hs
    have hb : i ≤ H := hi.2
    omega

theorem noStrict_does_not_imply_noLawful :
    (family 0).NoStrictJoin lawful strict ∧ ¬ (family 0).NoLawfulRefinement lawful :=
  ⟨(noStrict_iff_small_horizon 0).mpr (by decide),no_lawful_obstruction_refuted 0⟩

theorem anti_obstruction_refuted (H : Nat) : ¬ (family H).AntiProductObstruction anti :=
  fun h => h 0 (zero_is_within H) (anti_product 0)

theorem noStrict_does_not_imply_anti_obstruction :
    (family 0).NoStrictJoin lawful strict ∧ ¬ (family 0).AntiProductObstruction anti :=
  ⟨(noStrict_iff_small_horizon 0).mpr (by decide),anti_obstruction_refuted 0⟩

theorem positive_witness_outside_horizon :
    strict 3 ∧ (family 0).NoStrictJoin lawful strict ∧ ¬ (family 0).Within 3 := by
  refine ⟨fully_paid_strict_package,(noStrict_iff_small_horizon 0).mpr (by decide),?_⟩
  intro h
  have : 3 ≤ 0 := h.2
  omega

def emptyFamily : RefinementFamily Nat := ⟨∅,id,3⟩

theorem empty_scope_with_outside_witness :
    emptyFamily.NoLawfulRefinement lawful ∧ emptyFamily.NoStrictJoin lawful strict ∧ strict 3 :=
  ⟨(emptyFamily.empty_family_vacuity rfl lawful strict anti).1,
    (emptyFamily.empty_family_vacuity rfl lawful strict anti).2.1,fully_paid_strict_package⟩

/-- Executable cost test, transported to actual full strict-package semantics. -/
theorem covered_cost_checker_iff_noStrict (H : Nat) :
    rejectionCheck (List.range (H+1)) (fun n => 3 ≤ n) = true ↔
      (family H).NoStrictJoin lawful strict := by
  rw [rejectionCheck_iff,(family H).noStrict_iff_covered_failures
    (List.range (H+1)) (complete_cover H) lawful strict]
  constructor
  · rintro h i hi ⟨_,hs⟩
    exact h i hi ((certificate_iff_budget i).mp hs)
  · intro h i hi hn
    exact h i hi ⟨full_package_join,(certificate_iff_budget i).mpr hn⟩

theorem exhaustive_cost_zero_accepts :
    rejectionCheck (List.range (0+1)) (fun n => 3 ≤ n) = true := by decide

theorem exhaustive_cost_three_rejects :
    rejectionCheck (List.range (3+1)) (fun n => 3 ≤ n) = false := by decide

theorem omitted_prefix_cannot_foreclose :
    rejectionCheck [0] (fun n => 3 ≤ n) = true ∧
      ¬ (family 3).NoStrictJoin lawful strict ∧ ¬ (family 3).Covers [0] := by
  refine ⟨by decide,positive_certificate_refutes_noStrict 3 (Nat.le_refl _),?_⟩
  intro h
  have hm := (h 3).mp (show (family 3).Within 3 from ⟨Set.mem_univ _,Nat.le_refl _⟩)
  simp at hm

/-- Nonempty admitted family excluded by a specific failed section equation. -/
theorem nonempty_unlawful_family_excluded :
    (∃ i, (family 0).Within i) ∧
      (family 0).NoLawfulRefinement (fun n => (brokenCandidate n).package.PackageJoin) := by
  refine ⟨⟨0,zero_is_within 0⟩,?_⟩
  rintro ⟨i,_,hi⟩
  exact broken_section_not_package hi

theorem fixed_comparison_return (n : Nat) :
    (candidate n).atComparison (pair Controls.left Controls.right) (fun _ => ()) = candidate n := rfl

theorem typed_noStrict_package_iff (H : Nat) :
    (family H).NoStrictPackage candidate (pair Controls.left Controls.right) (fun _ => ()) ↔ H < 3 :=
  noStrict_iff_small_horizon H

theorem typed_anti_obstruction_is_stronger :
    (family 0).NoStrictPackage candidate (pair Controls.left Controls.right) (fun _ => ()) ∧
      ¬ (family 0).PackageAntiProductObstruction candidate
        (pair Controls.left Controls.right) (fun _ => ()) :=
  noStrict_does_not_imply_anti_obstruction

theorem nonempty_anti_obstruction_returns_noStrict :
    (family 3).PackageAntiProductObstruction flatProbeCandidate
      (pair Controls.left Controls.right) (fun _ => ()) ∧
    (family 3).NoStrictPackage flatProbeCandidate
      (pair Controls.left Controls.right) (fun _ => ()) := by
  have ha : (family 3).PackageAntiProductObstruction flatProbeCandidate
      (pair Controls.left Controls.right) (fun _ => ()) :=
    fun i _ => flat_probe_has_no_anti_product i
  exact ⟨ha,(family 3).package_anti_obstruction_implies_noStrict _ _ _ ha⟩

end SixBirdsQGGR.Packages.ForeclosureExample
