import SixBirdsQGGR.Routes.TaylorControls

noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval
namespace SixBirdsQGGR.Routes.TaylorRemainder
open Jensen

def asymmetricLaw : Law (Fin 2) where
 mass a := if a=0 then 2/3 else 1/3
 nonneg a := by split_ifs <;> norm_num
 total := by norm_num [Fin.sum_univ_two]
def asymmetricSource (a : Fin 2) : ℝ := if a=0 then -1 else 2

theorem weighted_cubic_values : mean asymmetricLaw asymmetricSource=0 ∧
 variance asymmetricLaw asymmetricSource=2 ∧ thirdMoment asymmetricLaw asymmetricSource=10/3 ∧
 defect asymmetricLaw asymmetricSource cubicExample=1/3 := by
 norm_num [mean,variance,thirdMoment,defect,asymmetricLaw,asymmetricSource,cubicExample,Fin.sum_univ_two]

theorem weighted_wrong_twelfth_rejected :
 ¬ (|defect asymmetricLaw asymmetricSource cubicExample-(0/2)*variance asymmetricLaw asymmetricSource|≤
 (1/12:ℝ)*thirdMoment asymmetricLaw asymmetricSource) := by
 obtain ⟨hm,hv,ht,hd⟩:=weighted_cubic_values
 rw [hd,ht]
 norm_num

theorem weighted_cubic_original_bound :
 |defect asymmetricLaw asymmetricSource cubicExample-(0/2)*variance asymmetricLaw asymmetricSource|≤
 (1/6:ℝ)*thirdMoment asymmetricLaw asymmetricSource := by
 have h := c2_neighborhood_remainder asymmetricLaw asymmetricSource cubicExample 0 1
  (by norm_num) Set.univ isOpen_univ (by intro _ _; trivial)
  (cubic_radial_hypothesis.1.contDiffOn)
  (fun t _=>by rw [cubicExample_second,weighted_cubic_values.1]; simp)
 simpa using h

end SixBirdsQGGR.Routes.TaylorRemainder
