import SixBirdsQGGR.Substrate.SiblingCensus.CausalCensus
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily

/-- Four declared anchors, one in every frozen primary mod-four fibre. -/
def quad (v : Fin 4 → ℝ) (i : Fin 32) : ℝ :=
  (if i=0 then v 0 else 0)+(if i=1 then v 1 else 0)+
  (if i=2 then v 2 else 0)+(if i=3 then v 3 else 0)

theorem quad_sum (v : Fin 4 → ℝ) : (∑ i,quad v i)=∑ j,v j := by
  simp [quad,Finset.sum_add_distrib,Fin.sum_univ_succ] <;> ring

theorem quad_nonnegative (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j) (i : Fin 32) :
    0 ≤ quad v i := by
  have h0 : 0 ≤ if i=0 then v 0 else 0 := by split_ifs;exact hv 0;exact le_rfl
  have h1 : 0 ≤ if i=1 then v 1 else 0 := by split_ifs;exact hv 1;exact le_rfl
  have h2 : 0 ≤ if i=2 then v 2 else 0 := by split_ifs;exact hv 2;exact le_rfl
  have h3 : 0 ≤ if i=3 then v 3 else 0 := by split_ifs;exact hv 3;exact le_rfl
  exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3

theorem quad_weighted (w : Fin 32 → ℝ) (v : Fin 4 → ℝ) :
    (∑ i,w i*quad v i)=w 0*v 0+w 1*v 1+w 2*v 2+w 3*v 3 := by
  simp [quad,mul_add,mul_ite,Finset.sum_add_distrib]

def quadAmplitude (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j) (hs : (∑ j,v j)=1) :
    BornCalculus.General.Simplex 32 :=
  ⟨quad v,fun i => quad_nonnegative v hv i,by rw [quad_sum];exact hs⟩

/-- Every legal amplitude simplex gives the actual source preparation and matrix. -/
theorem actual_square_encoding (a : Fin 2122) (b : BornCalculus.General.Simplex 32) :
    qQ a (BornCalculus.General.squarePreparation b) =
      BornCalculus.chartDensity (frame a).s
        ((32/(frame a).s)*(∑ i,(frame a).w i*b.val i)) := by
  change BornCalculus.General.encoding (BornCalculus.General.of32 (frame a))
    (BornCalculus.General.squarePreparation b) = _
  rw [BornCalculus.General.encoding,BornCalculus.General.square_preparation_chart]
  rfl

def anchorLambda (z : Fin 4 → ℤ) : Fin 4 → ℤ :=
  if z 0 ≠ z 1 then ![z 1-z 2,z 2-z 0,z 0-z 1,0] else ![1,-1,0,0]

theorem anchor_lambda_sum (z : Fin 4 → ℤ) : (∑ j,anchorLambda z j)=0 := by
  unfold anchorLambda
  split_ifs <;> simp [Fin.sum_univ_succ] <;> ring

theorem anchor_lambda_weighted (z : Fin 4 → ℤ) :
    (∑ j,z j*anchorLambda z j)=0 := by
  unfold anchorLambda
  split_ifs with h
  · simp [Fin.sum_univ_succ];ring
  · simp only [ne_eq,not_not] at h
    simp [Fin.sum_univ_succ,h]

theorem anchor_lambda_nonzero (z : Fin 4 → ℤ) : ∃ j,anchorLambda z j ≠ 0 := by
  unfold anchorLambda
  split_ifs with h
  · exact ⟨2,by simpa using sub_ne_zero.mpr h⟩
  · exact ⟨0,by norm_num⟩

def anchorScale (z : Fin 4 → ℤ) : ℤ := 1+∑ j,|anchorLambda z j|
def anchorAmplitude (z : Fin 4 → ℤ) (j : Fin 4) : ℤ := anchorScale z+anchorLambda z j

theorem anchor_scale_positive (z : Fin 4 → ℤ) : 0 < anchorScale z := by
  have h : 0 ≤ ∑ j,|anchorLambda z j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  unfold anchorScale;omega

theorem anchor_amplitude_positive (z : Fin 4 → ℤ) (j : Fin 4) : 0 < anchorAmplitude z j := by
  have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => abs_nonneg (anchorLambda z k)) (Finset.mem_univ j)
  have hl := neg_abs_le (anchorLambda z j)
  unfold anchorAmplitude anchorScale
  omega

theorem anchor_amplitude_sum (z : Fin 4 → ℤ) :
    (∑ j,anchorAmplitude z j)=4*anchorScale z := by
  simp [anchorAmplitude,Finset.sum_add_distrib,anchor_lambda_sum]

theorem anchor_amplitude_nonconstant (z : Fin 4 → ℤ) :
    ¬ ∀ i j,anchorAmplitude z i=anchorAmplitude z j := by
  intro h
  have he : ∀ j,anchorLambda z j=anchorLambda z 0 := by
    intro j; have hj := h j 0; unfold anchorAmplitude at hj;omega
  have hs := anchor_lambda_sum z
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  obtain ⟨j,hj⟩ := anchor_lambda_nonzero z
  have hz : anchorLambda z 0=0 := by omega
  exact hj (by rw [he,hz])

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily

/-- A normalized positive integer four-anchor amplitude, in the full source simplex. -/
def normalizedAnchors (z : Fin 4 → ℤ) : BornCalculus.General.Simplex 32 :=
  quadAmplitude (fun j => (anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ)))
    (fun j => div_nonneg (by exact_mod_cast (anchor_amplitude_positive z j).le)
      (by have := anchor_scale_positive z; positivity))
    (by
      rw [← Finset.sum_div]
      have hs : (∑ j,(anchorAmplitude z j:ℝ))=4*(anchorScale z:ℝ) := by
        exact_mod_cast anchor_amplitude_sum z
      rw [hs]
      exact div_self (by have := anchor_scale_positive z; positivity))

def uniformAnchors : BornCalculus.General.Simplex 32 :=
  quadAmplitude (fun _ => 1/4) (fun _ => by norm_num) (by norm_num)

def perturbedPreparation (z : Fin 4 → ℤ) : Preparation :=
  BornCalculus.General.squarePreparation (normalizedAnchors z)
def uniformPreparation : Preparation :=
  BornCalculus.General.squarePreparation uniformAnchors

theorem quad_square_measure (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j)
    (hs : (∑ j,v j)=1) (x : Fin 4) :
    measure (BornCalculus.General.squarePreparation (quadAmplitude v hv hs)) x =
      (v x)^2/(∑ i : Fin 32,(quad v i)^2) := by
  let a : Fin 32 := ⟨x.val,by omega⟩
  have hla : primaryLens a=x := by
    apply Fin.ext
    simp [primaryLens,a,Nat.mod_eq_of_lt x.isLt]
  have hsupport (i : Fin 32) (hl : primaryLens i=x) (hne : i≠a) : quad v i=0 := by
    by_cases h0 : i=0
    · subst i
      have hx : x=0 := hl.symm
      exact False.elim (hne (Fin.ext (by simpa [a] using congrArg Fin.val hx.symm)))
    by_cases h1 : i=1
    · subst i
      have hx : x=1 := hl.symm
      exact False.elim (hne (Fin.ext (by simpa [a] using congrArg Fin.val hx.symm)))
    by_cases h2 : i=2
    · subst i
      have hx : x=2 := hl.symm
      exact False.elim (hne (Fin.ext (by simpa [a] using congrArg Fin.val hx.symm)))
    by_cases h3 : i=3
    · subst i
      have hx : x=3 := hl.symm
      exact False.elim (hne (Fin.ext (by simpa [a] using congrArg Fin.val hx.symm)))
    simp [quad,h0,h1,h2,h3]
  change (∑ i,if primaryLens i=x then (quad v i)^2/(∑ k,(quad v k)^2) else 0)=_
  rw [Finset.sum_eq_single a]
  · rw [if_pos hla]
    congr 2
    fin_cases x <;> norm_num [a,quad,Fin.ext_iff] <;>
      apply congrArg v <;> apply Fin.ext <;> norm_num
  · intro i _ hi
    split_ifs with hl
    · rw [hsupport i hl hi]
      simp
    · rfl
  · simp

theorem quad_square_sum (v : Fin 4 → ℝ) :
    (∑ i : Fin 32,(quad v i)^2)=∑ j : Fin 4,(v j)^2 := by
  have he (i : Fin 32) : (quad v i)^2=quad (fun j => (v j)^2) i := by
    by_cases h0 : i=0
    · subst i;norm_num [quad,Fin.ext_iff]
    by_cases h1 : i=1
    · subst i;norm_num [quad,Fin.ext_iff]
    by_cases h2 : i=2
    · subst i;norm_num [quad,Fin.ext_iff]
    by_cases h3 : i=3
    · subst i;norm_num [quad,Fin.ext_iff]
    simp [quad,h0,h1,h2,h3]
  simp_rw [he]
  exact quad_sum _

theorem uniform_preparation_measure (x : Fin 4) : measure uniformPreparation x=1/4 := by
  rw [uniformPreparation,uniformAnchors,quad_square_measure,quad_square_sum]
  norm_num

/-- The perturbed macro law cannot equal the uniform macro law: all four strictly
positive amplitudes would have equal squares, hence be constant. -/
theorem perturbed_measure_ne (z : Fin 4 → ℤ) :
    measure (perturbedPreparation z) ≠ measure uniformPreparation := by
  intro he
  have hv (j : Fin 4) : 0 < (anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ)) := by
    apply div_pos
    · exact_mod_cast anchor_amplitude_positive z j
    · have := anchor_scale_positive z;positivity
  have hs := BornCalculus.General.simplex_square_sum_positive (normalizedAnchors z)
  have eqsq (i j : Fin 4) :
      ((anchorAmplitude z i:ℝ)/(4*(anchorScale z:ℝ)))^2 =
      ((anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ)))^2 := by
    have hi := congrFun he i
    have hj := congrFun he j
    rw [uniform_preparation_measure] at hi hj
    unfold perturbedPreparation normalizedAnchors at hi hj
    rw [quad_square_measure] at hi hj
    exact (div_left_inj' hs.ne').mp (hi.trans hj.symm)
  apply anchor_amplitude_nonconstant z
  intro i j
  have hij := eqsq i j
  have hai := hv i
  have haj := hv j
  have heq : (anchorAmplitude z i:ℝ)/(4*(anchorScale z:ℝ)) =
      (anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ)) := by nlinarith
  have ht : 4*(anchorScale z:ℝ) ≠ 0 := by have := anchor_scale_positive z;positivity
  have hc := (div_left_inj' ht).mp heq
  exact_mod_cast hc

/-- Exact integer cancellation returns to the genuine root chart, not p-moments. -/
theorem amplitude_weighted_return (w : Fin 32 → ℝ) (z : Fin 4 → ℤ)
    (D : ℝ) (hD : D ≠ 0)
    (hw : ∀ j : Fin 4,w ⟨j.val,by omega⟩=(z j:ℝ)/D) :
    (∑ i,w i*(normalizedAnchors z).val i)=
      ∑ i,w i*uniformAnchors.val i := by
  rw [normalizedAnchors,uniformAnchors]
  simp only [quadAmplitude,quad_weighted]
  have hs : (∑ j : Fin 4,(z j:ℝ)*(anchorLambda z j:ℝ))=0 := by
    exact_mod_cast anchor_lambda_weighted z
  have ht : (anchorScale z:ℝ) ≠ 0 := by
    exact_mod_cast (anchor_scale_positive z).ne'
  have h0 : w 0=(z 0:ℝ)/D := hw 0
  have h1 : w 1=(z 1:ℝ)/D := hw 1
  have h2 : w 2=(z 2:ℝ)/D := hw 2
  have h3 : w 3=(z 3:ℝ)/D := hw 3
  rw [h0,h1,h2,h3]
  norm_num [Fin.sum_univ_four] at hs
  simp only [anchorAmplitude,Int.cast_add]
  field_simp
  nlinarith

theorem retained_anchor_weight (a : Fin 2122) (j : Fin 4) :
    (frame a).w ⟨j.val,by omega⟩ =
      ((BornCalculus.Census.censusCase a).raw.z ⟨j.val,by omega⟩:ℝ)/
        ((BornCalculus.Census.censusCase a).raw.D:ℝ) := rfl

def retainedAnchors (a : Fin 2122) : Fin 4 → ℤ :=
  fun j => (BornCalculus.Census.censusCase a).raw.z ⟨j.val,by omega⟩

theorem actual_quantum_amplitude_pair (a : Fin 2122) :
    qQ a (perturbedPreparation (retainedAnchors a)) = qQ a uniformPreparation := by
  rw [perturbedPreparation,uniformPreparation,actual_square_encoding,actual_square_encoding]
  congr 1
  congr 1
  apply amplitude_weighted_return (frame a).w (retainedAnchors a)
    ((BornCalculus.Census.censusCase a).raw.D:ℝ)
  · exact_mod_cast (BornCalculus.Census.census_frame_checks a).1.ne'
  · exact retained_anchor_weight a

theorem actual_geometry_amplitude_pair (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) :
    qG K a (perturbedPreparation (retainedAnchors a)) ≠ qG K a uniformPreparation := by
  intro h
  exact perturbed_measure_ne _ (congrArg Prod.snd h)

theorem actual_geometry_not_through_quantum (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) :
    ¬ ∃ f : Set.range (qQ a) → (Fin 4 → Fin 4 → ℝ≥0∞) × (Fin 4 → ℝ),
      ∀ p, qG K a p=f ⟨qQ a p,⟨p,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  exact actual_geometry_amplitude_pair K a
    (h _ _ (actual_quantum_amplitude_pair a))

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus

def rationalQuad (v : Fin 4 → ℚ) (i : Fin 32) : ℚ :=
  (if i=0 then v 0 else 0)+(if i=1 then v 1 else 0)+
  (if i=2 then v 2 else 0)+(if i=3 then v 3 else 0)

theorem rational_quad_cast (v : Fin 4 → ℚ) (i : Fin 32) :
    (rationalQuad v i:ℝ)=quad (fun j => (v j:ℝ)) i := by
  unfold rationalQuad quad
  split_ifs <;> simp

theorem uniform_preparation_rational (i : Fin 32) :
    ∃ r : ℚ,uniformPreparation.val i=(r:ℝ) := by
  refine ⟨(rationalQuad (fun _ => 1/4) i)^2/
    (∑ k,(rationalQuad (fun _ => 1/4) k)^2),?_⟩
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_sum,rational_quad_cast]
  norm_num [uniformPreparation,BornCalculus.General.squarePreparation,uniformAnchors,quadAmplitude]

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus
open InputFamily

/-- The uniform four-point law is invariant under every finite relabeling.
Consequently even an isometric relabeling cannot identify these two laws. -/
theorem amplitude_pair_survives_relabeling (z : Fin 4 → ℤ) (e : Fin 4 ≃ Fin 4) :
    ¬ ∀ x,measure (perturbedPreparation z) x=measure uniformPreparation (e x) := by
  intro h
  apply perturbed_measure_ne z
  funext x
  rw [h x,uniform_preparation_measure,uniform_preparation_measure]

/-- The actual root-chart coefficient is positive for every retained frame. -/
theorem actual_chart_coefficient_positive (a : Fin 2122) : 0 < 32/(frame a).s :=
  div_pos (by norm_num) (frame a).positive

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus

theorem quad_div (v : Fin 4 → ℝ) (C : ℝ) (i : Fin 32) :
    quad (fun j => v j/C) i=quad v i/C := by
  unfold quad
  split_ifs <;> ring

/-- Exact coordinate return connecting the rational certificate directly to
its actual source squarePreparation inhabitant. -/
theorem perturbed_preparation_coordinate (z : Fin 4 → ℤ) (i : Fin 32) :
    (perturbedPreparation z).val i =
      (quad (fun j => (anchorAmplitude z j:ℝ)) i)^2 /
        (∑ k : Fin 32,(quad (fun j => (anchorAmplitude z j:ℝ)) k)^2) := by
  change (quad (fun j => (anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ))) i)^2 /
    (∑ k,(quad (fun j => (anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ))) k)^2) = _
  simp_rw [quad_div,div_pow]
  rw [← Finset.sum_div]
  have ht : 4*(anchorScale z:ℝ) ≠ 0 := by
    have hp : (0:ℝ)<(anchorScale z:ℝ) := by exact_mod_cast anchor_scale_positive z
    positivity
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 ht) _ _

end SixBirdsQGGR.Substrate.SiblingCensus

namespace SixBirdsQGGR.Substrate.SiblingCensus

/-- Actual source-simplex witnesses have exact rational coordinates despite
real square roots in the encoder; this is a coordinate return, not a surrogate. -/
theorem perturbed_preparation_rational (z : Fin 4 → ℤ) (i : Fin 32) :
    ∃ r : ℚ,(perturbedPreparation z).val i=(r:ℝ) := by
  rw [perturbed_preparation_coordinate]
  refine ⟨(rationalQuad (fun j => (anchorAmplitude z j:ℚ)) i)^2 /
    (∑ k,(rationalQuad (fun j => (anchorAmplitude z j:ℚ)) k)^2),?_⟩
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_sum,rational_quad_cast,Rat.cast_intCast]

end SixBirdsQGGR.Substrate.SiblingCensus
