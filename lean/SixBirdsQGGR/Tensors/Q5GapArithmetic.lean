import SixBirdsQGGR.Tensors.Q5GapCoordinates

/-! Exact endpoint arithmetic. Decimal capacity bounds are used only to prove
ordering between linear forms after their coefficients have been subtracted.
The gap values themselves retain the original unrounded series boxes. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.LogCertificate
namespace SixBirdsQGGR.Q5.Gap
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def coarseLo : Fin 8 → ℤ :=
  ![1007694111219,774903344885,1086897858229,1098612288668,
    1007694111219,774903344885,1086897858229,1098612288668]
def coarseHi : Fin 8 → ℤ :=
  ![1009440537710,776216336179,1088289832106,1098612288669,
    1009440537710,776216336179,1088289832106,1098612288669]

def coarseLower (c : Fin 8 → ℤ) : ℤ :=
  ∑ j,c j*(if 0 ≤ c j then coarseLo j else coarseHi j)

theorem exact_endpoints_coarse_box (j : Fin 8) :
    (coarseLo j : ℚ) ≤ boxEndpoints j*(10^12 : ℚ) ∧
      boxEndpoints j*(10^12 : ℚ) ≤ (coarseHi j : ℚ) := by
  have hc : ∀ j : Fin 8,
    (coarseLo j : ℚ) ≤ boxEndpoints j*(10^12 : ℚ) ∧
      boxEndpoints j*(10^12 : ℚ) ≤ (coarseHi j : ℚ) := by decide +kernel
  exact hc j

theorem coarseLower_cast (c : Fin 8 → ℤ) :
    (coarseLower c : ℚ)=
      ∑ j,signedLower (c j : ℚ) (coarseLo j : ℚ) (coarseHi j : ℚ) := by
  simp [coarseLower,signedLower]

theorem evaluate_nonneg_of_coarse (c : Fin 8 → ℤ) (hc : 0 ≤ coarseLower c) :
    0 ≤ evaluate c := by
  have hh := (signed_sum_bounds Finset.univ (fun j => (c j : ℚ))
    (fun j => (coarseLo j : ℚ)) (fun j => (coarseHi j : ℚ))
    (fun j => boxEndpoints j*(10^12 : ℚ)) (fun j _ => exact_endpoints_coarse_box j)).1
  rw [← coarseLower_cast] at hh
  have he : (coarseLower c : ℚ) ≤ evaluate c*(10^12 : ℚ) := by
    simpa [evaluate,Finset.sum_mul,mul_assoc] using hh
  have hnn : (0:ℚ) ≤ coarseLower c := by exact_mod_cast hc
  nlinarith

theorem evaluate_sub (a b : Fin 8 → ℤ) : evaluate (a-b)=evaluate a-evaluate b := by
  simp [evaluate,sub_mul,Finset.sum_sub_distrib]

theorem evaluate_le_of_coarse (a b : Fin 8 → ℤ) (h : 0 ≤ coarseLower (b-a)) :
    evaluate a ≤ evaluate b := by
  have hh := evaluate_nonneg_of_coarse (b-a) h
  rwa [evaluate_sub,sub_nonneg] at hh

def classLowerCoefficients : Fin 3 → Fin 8 → ℤ :=
  ![![0,0,0,1,0,0,-1,0],![0,1,0,1,0,0,0,0],![1,1,1,0,0,0,0,-2]]
def classUpperCoefficients : Fin 3 → Fin 8 → ℤ :=
  ![![0,0,-1,0,0,0,0,1],![0,0,0,0,0,1,0,1],![0,0,0,-2,1,1,1,0]]

def classLower (c : Fin 3) : ℚ := evaluate (classLowerCoefficients c)
def classUpper (c : Fin 3) : ℚ := evaluate (classUpperCoefficients c)

def classDecimalLower : Fin 3 → ℚ :=
  ![5161228281/500000000000,1873515633553/1000000000000,336135368499/500000000000]
def classDecimalUpper : Fin 3 → ℚ :=
  ![11714430439/1000000000000,1874828624847/1000000000000,338361064329/500000000000]

theorem class_decimal_return (c : Fin 3) :
    outwardLower (classLower c) (10^12)=classDecimalLower c ∧
      outwardUpper (classUpper c) (10^12)=classDecimalUpper c := by
  have hc : ∀ c : Fin 3,
    outwardLower (classLower c) (10^12)=classDecimalLower c ∧
      outwardUpper (classUpper c) (10^12)=classDecimalUpper c := by decide +kernel
  exact hc c

theorem class_decimal_positive (c : Fin 3) : 0 < classDecimalLower c := by
  have hc : ∀ c : Fin 3,0 < classDecimalLower c := by decide +kernel
  exact hc c

theorem classLower_positive (c : Fin 3) : 0 < classLower c := by
  have hh := outwardLower_le (classLower c) (10^12) (by norm_num)
  rw [(class_decimal_return c).1] at hh
  exact (class_decimal_positive c).trans_le hh

end SixBirdsQGGR.Q5.Gap
