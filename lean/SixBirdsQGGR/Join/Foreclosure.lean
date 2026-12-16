import SixBirdsQGGR.Join.PackageSemantics

/-! Frozen-family obstruction semantics. Family membership, size and horizon stay
visible. Coverage is a theorem about the complete admitted family, never inferred
from a sampled/prefix search. No physical verdict is exported by these predicates. -/
namespace SixBirdsQGGR.Packages

structure RefinementFamily (I : Type*) where
  admitted : Set I
  size : I → Nat
  horizon : Nat

namespace RefinementFamily
variable {I : Type*} (F : RefinementFamily I)

def Within (i : I) : Prop := i ∈ F.admitted ∧ F.size i ≤ F.horizon

def NoLawfulRefinement (lawful : I → Prop) : Prop := ¬ ∃ i, F.Within i ∧ lawful i

def NoStrictJoin (lawful strict : I → Prop) : Prop :=
  ¬ ∃ i, F.Within i ∧ lawful i ∧ strict i

def AntiProductObstruction (anti : I → Prop) : Prop := ∀ i, F.Within i → ¬ anti i

def Covers (all : List I) : Prop := ∀ i, F.Within i ↔ i ∈ all

theorem noLawful_implies_noStrict (lawful strict : I → Prop)
    (h : F.NoLawfulRefinement lawful) : F.NoStrictJoin lawful strict := by
  rintro ⟨i,hi,hl,_⟩
  exact h ⟨i,hi,hl⟩

theorem anti_obstruction_implies_noStrict (lawful strict anti : I → Prop)
    (hanti : ∀ i, strict i → anti i) (h : F.AntiProductObstruction anti) :
    F.NoStrictJoin lawful strict := by
  rintro ⟨i,hi,_,hs⟩
  exact h i hi (hanti i hs)

theorem lawful_witness_refutes_obstruction {lawful : I → Prop} (i : I)
    (hi : F.Within i) (hl : lawful i) : ¬ F.NoLawfulRefinement lawful :=
  fun h => h ⟨i,hi,hl⟩

theorem strict_witness_refutes_obstruction {lawful strict : I → Prop} (i : I)
    (hi : F.Within i) (hl : lawful i) (hs : strict i) : ¬ F.NoStrictJoin lawful strict :=
  fun h => h ⟨i,hi,hl,hs⟩

theorem noLawful_iff_covered_failures (all : List I) (covers : F.Covers all) (lawful : I → Prop) :
    F.NoLawfulRefinement lawful ↔ ∀ i ∈ all, ¬ lawful i := by
  constructor
  · intro h i hi hl
    exact h ⟨i,(covers i).mpr hi,hl⟩
  · rintro h ⟨i,hi,hl⟩
    exact h i ((covers i).mp hi) hl

theorem noStrict_iff_covered_failures (all : List I) (covers : F.Covers all)
    (lawful strict : I → Prop) :
    F.NoStrictJoin lawful strict ↔ ∀ i ∈ all, ¬ (lawful i ∧ strict i) := by
  constructor
  · intro h i hi ⟨hl,hs⟩
    exact h ⟨i,(covers i).mpr hi,hl,hs⟩
  · rintro h ⟨i,hi,hl,hs⟩
    exact h i ((covers i).mp hi) ⟨hl,hs⟩

/-- This executable test is sound/complete only with its complete-family cover. -/
def rejectionCheck (all : List I) (P : I → Prop) [DecidablePred P] : Bool :=
  all.all (fun i => decide (¬ P i))

theorem rejectionCheck_iff (all : List I) (P : I → Prop) [DecidablePred P] :
    rejectionCheck all P = true ↔ ∀ i ∈ all, ¬ P i := by
  simp only [rejectionCheck,List.all_eq_true,decide_eq_true_eq]

theorem check_noLawful_iff (all : List I) (covers : F.Covers all)
    (lawful : I → Prop) [DecidablePred lawful] :
    rejectionCheck all lawful = true ↔ F.NoLawfulRefinement lawful := by
  rw [rejectionCheck_iff,F.noLawful_iff_covered_failures all covers lawful]

theorem empty_family_vacuity (h : F.admitted = ∅) (lawful strict anti : I → Prop) :
    F.NoLawfulRefinement lawful ∧ F.NoStrictJoin lawful strict ∧ F.AntiProductObstruction anti := by
  have hn : ∀ i, ¬ F.Within i := by simp [Within,h]
  exact ⟨by rintro ⟨i,hi,_⟩; exact hn i hi,
    by rintro ⟨i,hi,_⟩; exact hn i hi,fun i hi => False.elim (hn i hi)⟩

/-- A larger covered horizon's obstruction restricts to a smaller one. -/
theorem noLawful_restrict_horizon (lawful : I → Prop) (H : Nat) (hH : H ≤ F.horizon)
    (h : F.NoLawfulRefinement lawful) :
    ({F with horizon := H} : RefinementFamily I).NoLawfulRefinement lawful := by
  rintro ⟨i,⟨hi,hs⟩,hl⟩
  exact h ⟨i,⟨hi,hs.trans hH⟩,hl⟩

section PackageComparison
variable {J R A B O S X Y P Q Z KA KB KU SA SB SU C : Type*}
variable (models : I → StrictPackageData J R A B O S X Y P Q Z KA KB KU SA SB SU C)
variable (q : J → Y) (s : J → S)

/-- Common-carrier adapter: F/H, actual full package and the named q/s persist. -/
def NoStrictPackage : Prop := F.NoStrictJoin (fun i => (models i).package.PackageJoin)
  (fun i => ((models i).atComparison q s).Certificate)

def PackageAntiProductObstruction : Prop :=
  F.AntiProductObstruction (fun i => ((models i).atComparison q s).AntiProduct)

theorem package_anti_obstruction_implies_noStrict
    (h : F.PackageAntiProductObstruction models q s) : F.NoStrictPackage models q s :=
  F.anti_obstruction_implies_noStrict _ _ _
    (fun i hc => ((models i).atComparison q s).certificate_has_antiProduct hc) h

theorem package_witness_refutes_noStrict (i : I) (hi : F.Within i)
    (hc : ((models i).atComparison q s).Certificate) : ¬ F.NoStrictPackage models q s :=
  F.strict_witness_refutes_obstruction i hi hc.1 hc

end PackageComparison

end RefinementFamily
end SixBirdsQGGR.Packages
