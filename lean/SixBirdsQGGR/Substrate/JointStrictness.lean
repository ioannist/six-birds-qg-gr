import SixBirdsQGGR.Substrate.MetricBorel.MetricLanding
import BornCalculus.General.Image
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 0
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.JointStrictness
open InputFamily

/-- Four declared anchors, all in frozen primary mod-four fibre zero. -/
def quad (v : Fin 4 → ℝ) (i : Fin 32) : ℝ :=
  (if i=0 then v 0 else 0)+(if i=4 then v 1 else 0)+
  (if i=8 then v 2 else 0)+(if i=12 then v 3 else 0)

theorem quad_sum (v : Fin 4 → ℝ) : (∑ i,quad v i)=∑ j,v j := by
  simp [quad,Finset.sum_add_distrib,Fin.sum_univ_succ] <;> ring

theorem quad_nonnegative (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j) (i : Fin 32) :
    0 ≤ quad v i := by
  have h0 : 0 ≤ if i=0 then v 0 else 0 := by split_ifs;exact hv 0;exact le_rfl
  have h1 : 0 ≤ if i=4 then v 1 else 0 := by split_ifs;exact hv 1;exact le_rfl
  have h2 : 0 ≤ if i=8 then v 2 else 0 := by split_ifs;exact hv 2;exact le_rfl
  have h3 : 0 ≤ if i=12 then v 3 else 0 := by split_ifs;exact hv 3;exact le_rfl
  exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3

theorem quad_weighted (w : Fin 32 → ℝ) (v : Fin 4 → ℝ) :
    (∑ i,w i*quad v i)=w 0*v 0+w 4*v 1+w 8*v 2+w 12*v 3 := by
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


end SixBirdsQGGR.Substrate.JointStrictness

namespace SixBirdsQGGR.Substrate.JointStrictness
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

/-- Exact integer cancellation returns to the genuine root chart, not p-moments. -/
theorem amplitude_weighted_return (w : Fin 32 → ℝ) (z : Fin 4 → ℤ)
    (D : ℝ) (hD : D ≠ 0)
    (hw : ∀ j : Fin 4,w ⟨4*j.val,by omega⟩=(z j:ℝ)/D) :
    (∑ i,w i*(normalizedAnchors z).val i)=
      ∑ i,w i*uniformAnchors.val i := by
  rw [normalizedAnchors,uniformAnchors]
  simp only [quadAmplitude,quad_weighted]
  have hs : (∑ j : Fin 4,(z j:ℝ)*(anchorLambda z j:ℝ))=0 := by
    exact_mod_cast anchor_lambda_weighted z
  have ht : (anchorScale z:ℝ) ≠ 0 := by
    exact_mod_cast (anchor_scale_positive z).ne'
  have h0 : w 0=(z 0:ℝ)/D := hw 0
  have h1 : w 4=(z 1:ℝ)/D := hw 1
  have h2 : w 8=(z 2:ℝ)/D := hw 2
  have h3 : w 12=(z 3:ℝ)/D := hw 3
  rw [h0,h1,h2,h3]
  norm_num [Fin.sum_univ_four] at hs
  simp only [anchorAmplitude,Int.cast_add]
  field_simp
  nlinarith

theorem retained_anchor_weight (a : Fin 2122) (j : Fin 4) :
    (frame a).w ⟨4*j.val,by omega⟩ =
      ((BornCalculus.Census.censusCase a).raw.z ⟨4*j.val,by omega⟩:ℝ)/
        ((BornCalculus.Census.censusCase a).raw.D:ℝ) := rfl

def retainedAnchors (a : Fin 2122) : Fin 4 → ℤ :=
  fun j => (BornCalculus.Census.censusCase a).raw.z ⟨4*j.val,by omega⟩

theorem actual_quantum_amplitude_pair (a : Fin 2122) :
    qQ a (perturbedPreparation (retainedAnchors a)) = qQ a uniformPreparation := by
  rw [perturbedPreparation,uniformPreparation,actual_square_encoding,actual_square_encoding]
  congr 1
  congr 1
  apply amplitude_weighted_return (frame a).w (retainedAnchors a)
    ((BornCalculus.Census.censusCase a).raw.D:ℝ)
  · exact_mod_cast (BornCalculus.Census.census_frame_checks a).1.ne'
  · exact retained_anchor_weight a


end SixBirdsQGGR.Substrate.JointStrictness

namespace SixBirdsQGGR.Substrate.JointStrictness
open InputFamily InputCode

def anchor (j : Fin 4) : Fin 32 := ⟨4*j.val,by omega⟩

theorem quad_anchor (v : Fin 4 → ℝ) (j : Fin 4) : quad v (anchor j)=v j := by
  fin_cases j <;> norm_num [quad,anchor,Fin.ext_iff] <;>
    apply congrArg v <;> apply Fin.ext <;> norm_num

theorem quad_square_sum (v : Fin 4 → ℝ) :
    (∑ i : Fin 32,(quad v i)^2)=∑ j : Fin 4,(v j)^2 := by
  have he (i : Fin 32) : (quad v i)^2=quad (fun j => (v j)^2) i := by
    by_cases h0 : i=0
    · subst i;norm_num [quad,Fin.ext_iff]
    by_cases h1 : i=4
    · subst i;norm_num [quad,Fin.ext_iff]
    by_cases h2 : i=8
    · subst i;norm_num [quad,Fin.ext_iff]
    by_cases h3 : i=12
    · subst i;norm_num [quad,Fin.ext_iff]
    simp [quad,h0,h1,h2,h3]
  simp_rw [he]
  exact quad_sum _

theorem square_anchor_coordinate (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j)
    (hs : (∑ j,v j)=1) (j : Fin 4) :
    (BornCalculus.General.squarePreparation (quadAmplitude v hv hs)).val (anchor j) =
      (v j)^2/(∑ i : Fin 32,(quad v i)^2) := by
  change (quad v (anchor j))^2/(∑ k : Fin 32,(quad v k)^2)=_
  rw [quad_anchor]

theorem uniform_preparation_coordinate (j : Fin 4) :
    uniformPreparation.val (anchor j)=1/4 := by
  rw [uniformPreparation,uniformAnchors,square_anchor_coordinate,quad_square_sum]
  norm_num

/-- Positivity makes equality of all normalized squares force constant amplitudes. -/
theorem perturbed_preparation_ne (z : Fin 4 → ℤ) :
    perturbedPreparation z ≠ uniformPreparation := by
  intro he
  have hv (j : Fin 4) : 0 < (anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ)) := by
    apply div_pos
    · exact_mod_cast anchor_amplitude_positive z j
    · have := anchor_scale_positive z;positivity
  have hs := BornCalculus.General.simplex_square_sum_positive (normalizedAnchors z)
  have eqsq (i j : Fin 4) :
      ((anchorAmplitude z i:ℝ)/(4*(anchorScale z:ℝ)))^2 =
      ((anchorAmplitude z j:ℝ)/(4*(anchorScale z:ℝ)))^2 := by
    have hi := congrArg (fun p : Preparation => p.val (anchor i)) he
    have hj := congrArg (fun p : Preparation => p.val (anchor j)) he
    dsimp only at hi hj
    rw [uniform_preparation_coordinate] at hi hj
    unfold perturbedPreparation normalizedAnchors at hi hj
    rw [square_anchor_coordinate] at hi hj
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

theorem quad_off_fibre_zero (v : Fin 4 → ℝ) (i : Fin 32)
    (hi : primaryLens i ≠ 0) : quad v i=0 := by
  have h0 : i≠0 := by intro h;subst i;exact hi rfl
  have h1 : i≠4 := by intro h;subst i;exact hi rfl
  have h2 : i≠8 := by intro h;subst i;exact hi rfl
  have h3 : i≠12 := by intro h;subst i;exact hi rfl
  simp [quad,h0,h1,h2,h3]

theorem square_quad_off_fibre_zero (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j)
    (hs : (∑ j,v j)=1) (i : Fin 32) (hi : primaryLens i ≠ 0) :
    (BornCalculus.General.squarePreparation (quadAmplitude v hv hs)).val i=0 := by
  change (quad v i)^2/_=0
  rw [quad_off_fibre_zero v i hi]
  simp

/-- Every preparation supported in primary fibre zero has the same delta law. -/
theorem supported_measure_delta (p : Preparation)
    (hp : ∀ i,primaryLens i ≠ 0 → p.val i=0) (x : Fin 4) :
    measure p x=if x=0 then 1 else 0 := by
  classical
  unfold InputFamily.measure
  by_cases hx : x=0
  · subst x
    rw [if_pos rfl]
    calc
      (∑ i,if primaryLens i=0 then p.val i else 0)=∑ i,p.val i := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with hi
        · rfl
        · exact (hp i hi).symm
      _=1 := p.property.2
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · apply hp i
      intro hi0
      exact hx (hi.symm.trans hi0)
    · rfl

theorem square_quad_measure_delta (v : Fin 4 → ℝ) (hv : ∀ j,0 ≤ v j)
    (hs : (∑ j,v j)=1) (x : Fin 4) :
    measure (BornCalculus.General.squarePreparation (quadAmplitude v hv hs)) x=
      if x=0 then 1 else 0 :=
  supported_measure_delta _ (square_quad_off_fibre_zero v hv hs) x

theorem actual_geometry_amplitude_pair (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) :
    qG K a (perturbedPreparation (retainedAnchors a)) = qG K a uniformPreparation := by
  apply Prod.ext
  · rfl
  · change InputFamily.measure _=InputFamily.measure _
    funext x
    unfold perturbedPreparation normalizedAnchors uniformPreparation uniformAnchors
    rw [square_quad_measure_delta,square_quad_measure_delta]

def metricMeasureReadout (a : Fin 2122) (p : Preparation) :=
  (distance retainedK a,macroMeasure p)

theorem law_recovers_macro_measure {p q : Preparation} (he : measure p=measure q) :
    macroMeasure p=macroMeasure q := by
  have hp : macroPMF p=macroPMF q := by
    ext x
    simp only [macro_pmf_return]
    rw [he]
  exact congrArg PMF.toMeasure hp

theorem actual_borel_amplitude_pair (a : Fin 2122) :
    metricMeasureReadout a (perturbedPreparation (retainedAnchors a)) =
      metricMeasureReadout a uniformPreparation := by
  apply Prod.ext
  · rfl
  · exact law_recovers_macro_measure (congrArg Prod.snd (actual_geometry_amplitude_pair retainedK a))

/-- The complete one-step window returns every source preparation by row marginal. -/
theorem complete_window_row_return (a : Fin 2122) (p : Preparation) (i : Fin 32) :
    (∑ j,window retainedK a p (i,j))=p.val i := by
  simp only [window,← Finset.mul_sum,
    (micro_stochastic retainedK retained_nonnegative retained_rows_positive a i).2,mul_one]

theorem actual_causal_injective (a : Fin 2122) : Function.Injective (RetainedNotch.qC a) := by
  intro p q he
  apply Subtype.ext
  funext i
  have hw := congrArg (fun v => v.2.2) he
  have hm := congrArg (fun law => ∑ j : Fin 32,law (i,j)) hw
  change (∑ j : Fin 32,window retainedK a p (i,j))=(∑ j : Fin 32,window retainedK a q (i,j)) at hm
  simpa only [complete_window_row_return] using hm

/-- Constructed split of the paired actual parents for every original case. -/
theorem all_original_joint_parent_split (a : Fin 2122) :
    ∃ p r : Preparation,p≠r ∧ qQ a p=qQ a r ∧
      qG retainedK a p=qG retainedK a r ∧
      metricMeasureReadout a p=metricMeasureReadout a r ∧
      join a p≠join a r ∧ RetainedNotch.qC a p≠RetainedNotch.qC a r := by
  refine ⟨perturbedPreparation (retainedAnchors a),uniformPreparation,
    perturbed_preparation_ne _,actual_quantum_amplitude_pair a,
    actual_geometry_amplitude_pair retainedK a,actual_borel_amplitude_pair a,?_,?_⟩
  · exact perturbed_preparation_ne _
  · intro h
    exact perturbed_preparation_ne _ (actual_causal_injective a h)

def pairedParent (a : Fin 2122) (p : Preparation) := (qQ a p,qG retainedK a p)
def pairedBorelParent (a : Fin 2122) (p : Preparation) := (qQ a p,metricMeasureReadout a p)

/-- A witness with equal paired-parent value obstructs every image factorization. -/
theorem pair_split_obstructs_factor {X Y Z : Type*} (parent : X → Y) (read : X → Z)
    (p r : X) (hp : parent p=parent r) (hr : read p≠read r) :
    ¬ ∃ f : Set.range parent → Z,∀ x,read x=f ⟨parent x,⟨x,rfl⟩⟩ := by
  rw [BornCalculus.factor_on_image_iff]
  intro h
  exact hr (h p r hp)

theorem actual_join_not_through_paired_parent (a : Fin 2122) :
    ¬ ∃ f : Set.range (pairedParent a) → Preparation,
      ∀ p,join a p=f ⟨pairedParent a p,⟨p,rfl⟩⟩ := by
  obtain ⟨p,r,hpr,hQ,hG,hB,hJ,hC⟩ := all_original_joint_parent_split a
  exact pair_split_obstructs_factor _ _ p r (Prod.ext hQ hG) hJ

theorem actual_causal_not_through_paired_parent (a : Fin 2122) :
    ¬ ∃ f : Set.range (pairedParent a) → _,
      ∀ p,RetainedNotch.qC a p=f ⟨pairedParent a p,⟨p,rfl⟩⟩ := by
  obtain ⟨p,r,hpr,hQ,hG,hB,hJ,hC⟩ := all_original_joint_parent_split a
  exact pair_split_obstructs_factor _ _ p r (Prod.ext hQ hG) hC

theorem actual_join_not_through_paired_borel_parent (a : Fin 2122) :
    ¬ ∃ f : Set.range (pairedBorelParent a) → Preparation,
      ∀ p,join a p=f ⟨pairedBorelParent a p,⟨p,rfl⟩⟩ := by
  obtain ⟨p,r,hpr,hQ,hG,hB,hJ,hC⟩ := all_original_joint_parent_split a
  exact pair_split_obstructs_factor _ _ p r (Prod.ext hQ hB) hJ

theorem actual_causal_not_through_paired_borel_parent (a : Fin 2122) :
    ¬ ∃ f : Set.range (pairedBorelParent a) → _,
      ∀ p,RetainedNotch.qC a p=f ⟨pairedBorelParent a p,⟨p,rfl⟩⟩ := by
  obtain ⟨p,r,hpr,hQ,hG,hB,hJ,hC⟩ := all_original_joint_parent_split a
  exact pair_split_obstructs_factor _ _ p r (Prod.ext hQ hB) hC

/-- The Borel pair uses the same frozen metric and actual probability measure. -/
theorem actual_metric_borel_domain (a : Fin 2122) (p : Preparation) :
    letI := MetricBorel.actualMetric a
    BorelSpace (Fin 4) ∧ MeasureTheory.IsProbabilityMeasure (metricMeasureReadout a p).2 ∧
      (∀ x y,edist x y=(metricMeasureReadout a p).1 x y) ∧
      (∀ x,(metricMeasureReadout a p).2 {x}=ENNReal.ofReal (measure p x)) := by
  letI := MetricBorel.actualMetric a
  exact ⟨MetricBorel.actual_borel_space a,macro_measure_probability p,
    MetricBorel.actual_metric_distance a,macro_measure_singleton p⟩

end SixBirdsQGGR.Substrate.JointStrictness
