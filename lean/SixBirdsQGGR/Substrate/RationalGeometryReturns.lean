import SixBirdsQGGR.Substrate.RationalGeometryClassifier

/-! P3253 UNEXECUTED Source. Whole-real-simplex returns for the actual computed
rational classifier. The finite producer is imported unchanged. Only real
factor maps, real preparations and proof-carrying OUTPUTS are noncomputable.
No legacy GeometryCriterion/GeometryReturn graph is imported.
-/
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.RationalGeometryReturns
open SixBirdsQGGR.Substrate
open RationalGeometryClassifier

abbrev Preparation := BornCalculus.Simplex32
abbrev Parent := (Fin 4 → Fin 4 → ENNReal) × (Fin 4 → ℝ)

def actualTable (a : Fin 2122) (m : ℕ) : Table := groupedQ (rawQ a ^ m)

noncomputable section

def weighted (B : Table) (p : Preparation) (b : Fin 4) : ℝ :=
  ∑ i,p.val i*(B i b : ℝ)
def weightedTotal (B : Table) (p : Preparation) : ℝ :=
  ∑ i,p.val i*(mass B i : ℝ)
def tableFuture (B : Table) (p : Preparation) (b : Fin 4) : ℝ :=
  weighted B p b/weightedTotal B p

theorem weightedTotal_positive (B : Table) (hpos : ∀ i,0 < mass B i)
    (p : Preparation) : 0<weightedTotal B p := by
  have hi : ∃ i,0<p.val i := by
    by_contra h
    push_neg at h
    have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    rw [p.property.2] at hz
    norm_num at hz
  obtain ⟨i,hi⟩ := hi
  have ht (j : Fin 32) : (0 : ℝ)<(mass B j : ℝ) := by exact_mod_cast hpos j
  exact Finset.sum_pos' (fun j _ => mul_nonneg (p.property.1 j) (ht j).le)
    ⟨i,Finset.mem_univ i,mul_pos hi (ht i)⟩

/-- All real preparations, with actual raw grouping and no row proxy. -/
theorem grouped_raw_return (K : Retained.Kernel) (p : Preparation) (b : Fin 4) :
    (∑ j,if InputFamily.primaryLens j=b then Retained.raw K p.val j else 0)=
      ∑ i,p.val i*CanonicalGeometrySupport.grouped K i b := by
  unfold Retained.raw CanonicalGeometrySupport.grouped
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem weighted_actual_return (a : Fin 2122) (m : ℕ) (p : Preparation) (b : Fin 4) :
    weighted (actualTable a m) p b=
      ∑ i,p.val i*CanonicalGeometrySupport.grouped (InputCode.retainedK a ^ m) i b := by
  unfold weighted actualTable
  simp_rw [groupedQ_power_cast]

theorem weightedTotal_actual_return (a : Fin 2122) (m : ℕ) (p : Preparation) :
    weightedTotal (actualTable a m) p=
      Retained.total (InputCode.retainedK a ^ m) p.val := by
  unfold weightedTotal actualTable
  simp_rw [mass_actual_cast]
  exact (Retained.total_row_formula _ _).symm

theorem actual_future_return (a : Fin 2122) (m : ℕ) (p : Preparation) :
    InputFamily.measure (CanonicalGeometrySupport.advance a m p)=
      tableFuture (actualTable a m) p := by
  funext b
  let K := InputCode.retainedK a ^ m
  change (∑ j,if InputFamily.primaryLens j=b then
      Retained.normalized K p.val j else 0)=
    weighted (actualTable a m) p b/weightedTotal (actualTable a m) p
  have he (j : Fin 32) :
      (if InputFamily.primaryLens j=b then Retained.normalized K p.val j else 0)=
        (if InputFamily.primaryLens j=b then Retained.raw K p.val j else 0)/
          Retained.total K p.val := by
    by_cases h : InputFamily.primaryLens j=b
    · rw [if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h,zero_div]
  simp_rw [he]
  rw [←Finset.sum_div,grouped_raw_return,weighted_actual_return,weightedTotal_actual_return]

theorem actual_total_positive (a : Fin 2122) (m : ℕ) (p : Preparation) :
    0<weightedTotal (actualTable a m) p :=
  weightedTotal_positive _ (actual_mass_positive a m) p

/-! Explicit constant factor on the whole real domain. -/
theorem reset_table_return (B : Table) (hpos : ∀ i,0 < mass B i)
    (hreset : ResetQ B) (p : Preparation) : tableFuture B p=resetFactor B := by
  funext b
  have he (i : Fin 32) : (B i b : ℝ)=(mass B i : ℝ)*resetFactor B b := by
    have hq : B i b=mass B i*unit B 0 b := by
      rw [raw_eq_mass_unit B hpos i b,hreset i 0 b]
    change (B i b : ℝ)=(mass B i : ℝ)*(unit B 0 b : ℝ)
    exact_mod_cast hq
  change (∑ i,p.val i*(B i b : ℝ))/weightedTotal B p=resetFactor B b
  simp_rw [he,←mul_assoc]
  rw [←Finset.sum_mul]
  exact mul_div_cancel_left₀ _ (weightedTotal_positive B hpos p).ne'

/-! Explicit macro factor, using original representatives rather than choice. -/
theorem representative_label (b : Fin 4) :
    InputFamily.primaryLens (representative b)=b := by
  apply Fin.ext
  change b.val%4=b.val
  exact Nat.mod_eq_of_lt b.isLt

theorem weighted_by_labels (c : Fin 32 → ℝ)
    (hc : ∀ i,c i=c (representative (InputFamily.primaryLens i))) (p : Preparation) :
    (∑ i,p.val i*c i)=
      ∑ s,InputFamily.measure p s*c (representative s) := by
  symm
  unfold InputFamily.measure
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul]
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using
    congrArg (fun z => p.val i*z) (hc i).symm

theorem raw_table_return (B : Table) (hraw : RawQ B) (p : Preparation) :
    tableFuture B p=macroFactor B (InputFamily.measure p) := by
  have hcoef (i : Fin 32) (b : Fin 4) :
      (B i b : ℝ)=(B (representative (InputFamily.primaryLens i)) b : ℝ) := by
    exact_mod_cast hraw i (representative (InputFamily.primaryLens i))
      (representative_label (InputFamily.primaryLens i)).symm b
  have hmass (i : Fin 32) :
      (mass B i : ℝ)=(mass B (representative (InputFamily.primaryLens i)) : ℝ) := by
    have hq : mass B i=mass B (representative (InputFamily.primaryLens i)) := by
      exact Finset.sum_congr rfl (fun b _ => hraw i
        (representative (InputFamily.primaryLens i))
        (representative_label (InputFamily.primaryLens i)).symm b)
    exact_mod_cast hq
  funext b
  change (∑ i,p.val i*(B i b : ℝ))/(∑ i,p.val i*(mass B i : ℝ))=
    (∑ s,InputFamily.measure p s*(B (representative s) b : ℝ))/
      (∑ s,InputFamily.measure p s*(mass B (representative s) : ℝ))
  rw [weighted_by_labels (fun i => (B i b : ℝ)) (fun i => hcoef i b) p,
    weighted_by_labels (fun i => (mass B i : ℝ)) hmass p]

theorem macro_denominator_positive (B : Table) (hpos : ∀ i,0 < mass B i)
    (hraw : RawQ B) (p : Preparation) :
    0<∑ s,InputFamily.measure p s*(mass B (representative s) : ℝ) := by
  have hmass (i : Fin 32) :
      (mass B i : ℝ)=(mass B (representative (InputFamily.primaryLens i)) : ℝ) := by
    have hq : mass B i=mass B (representative (InputFamily.primaryLens i)) := by
      exact Finset.sum_congr rfl (fun b _ => hraw i
        (representative (InputFamily.primaryLens i))
        (representative_label (InputFamily.primaryLens i)).symm b)
    exact_mod_cast hq
  rw [←weighted_by_labels (fun i => (mass B i : ℝ)) hmass p]
  exact weightedTotal_positive B hpos p

/-! Exact real half-preparations and their original normalized return. -/
def halfPrep (i k : Fin 32) : Preparation :=
  ⟨fun z => ((CanonicalGeometrySupport.point i).val z+
      (CanonicalGeometrySupport.point k).val z)/2,
    ⟨fun z => div_nonneg
      (add_nonneg ((CanonicalGeometrySupport.point i).property.1 z)
        ((CanonicalGeometrySupport.point k).property.1 z)) (by norm_num),by
      rw [←Finset.sum_div,Finset.sum_add_distrib,
        (CanonicalGeometrySupport.point i).property.2,
        (CanonicalGeometrySupport.point k).property.2]
      norm_num⟩⟩

theorem half_measure (i k : Fin 32) (b : Fin 4) :
    InputFamily.measure (halfPrep i k) b=
      (InputFamily.measure (CanonicalGeometrySupport.point i) b+
        InputFamily.measure (CanonicalGeometrySupport.point k) b)/2 := by
  change (∑ z,if InputFamily.primaryLens z=b then
      ((CanonicalGeometrySupport.point i).val z+
        (CanonicalGeometrySupport.point k).val z)/2 else 0)=_
  have he (z : Fin 32) :
      (if InputFamily.primaryLens z=b then
        ((CanonicalGeometrySupport.point i).val z+
          (CanonicalGeometrySupport.point k).val z)/2 else 0)=
      ((if InputFamily.primaryLens z=b then (CanonicalGeometrySupport.point i).val z else 0)+
        (if InputFamily.primaryLens z=b then (CanonicalGeometrySupport.point k).val z else 0))/2 := by
    split_ifs <;> ring
  simp_rw [he]
  rw [←Finset.sum_div,Finset.sum_add_distrib]
  rfl

theorem weighted_point (c : Fin 32 → ℝ) (i : Fin 32) :
    (∑ z,(CanonicalGeometrySupport.point i).val z*c z)=c i := by
  change (∑ z,(if z=i then (1 : ℝ) else 0)*c z)=c i
  simp

theorem weighted_half (c : Fin 32 → ℝ) (i k : Fin 32) :
    (∑ z,(halfPrep i k).val z*c z)=(c i+c k)/2 := by
  change (∑ z,((CanonicalGeometrySupport.point i).val z+
      (CanonicalGeometrySupport.point k).val z)/2*c z)=_
  simp_rw [add_div,add_mul,div_mul_eq_mul_div]
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div,
    weighted_point,weighted_point]

theorem half_table_return (B : Table) (i k : Fin 32) (b : Fin 4) :
    tableFuture B (halfPrep i k) b=(mixed B i k b : ℝ) := by
  change (∑ z,(halfPrep i k).val z*(B z b : ℝ))/
    (∑ z,(halfPrep i k).val z*(mass B z : ℝ))=(mixed B i k b : ℝ)
  rw [weighted_half,weighted_half]
  unfold mixed
  push_cast
  exact div_div_div_cancel_right₀ (by norm_num : (2 : ℝ)≠0) _ _

theorem actual_half_return (a : Fin 2122) (m : ℕ) (i k : Fin 32) (b : Fin 4) :
    InputFamily.measure (CanonicalGeometrySupport.advance a m (halfPrep i k)) b=
      (mixed (actualTable a m) i k b : ℝ) := by
  rw [actual_future_return]
  exact half_table_return _ i k b

theorem half_current_equal (i j k : Fin 32)
    (hlabel : InputFamily.primaryLens i=InputFamily.primaryLens j) :
    InputFamily.measure (halfPrep i k)=InputFamily.measure (halfPrep j k) := by
  funext b
  simp only [half_measure,CanonicalGeometrySupport.point_measure,hlabel]

theorem actual_half_full_parent_split (a : Fin 2122) (m : ℕ)
    (i j k : Fin 32) (b : Fin 4)
    (h : classifyInput a m=some (.half i j k b)) :
    InputFamily.qG InputCode.retainedK a (halfPrep i k)=
      InputFamily.qG InputCode.retainedK a (halfPrep j k) ∧
    InputFamily.qG InputCode.retainedK a
        (CanonicalGeometrySupport.advance a m (halfPrep i k)) ≠
      InputFamily.qG InputCode.retainedK a
        (CanonicalGeometrySupport.advance a m (halfPrep j k)) := by
  have hd := classifyInput_valid a m (.half i j k b) h
  constructor
  · exact Prod.ext rfl (half_current_equal i j k hd.1)
  · have hne : (mixed (actualTable a m) i k b : ℝ)≠
        (mixed (actualTable a m) j k b : ℝ) := by exact_mod_cast hd.2
    intro he
    have hb := congrFun (congrArg Prod.snd he) b
    change InputFamily.measure (CanonicalGeometrySupport.advance a m (halfPrep i k)) b=
      InputFamily.measure (CanonicalGeometrySupport.advance a m (halfPrep j k)) b at hb
    rw [actual_half_return,actual_half_return] at hb
    exact hne hb

/-! Constructed full-parent factor maps on the ACTUAL reached image. -/
abbrev Current (a : Fin 2122) : Preparation → Parent :=
  InputFamily.qG InputCode.retainedK a
def Future (a : Fin 2122) (m : ℕ) (p : Preparation) : Parent :=
  Current a (CanonicalGeometrySupport.advance a m p)

def resetFullFactor (a : Fin 2122) (m : ℕ) (_ : Set.range (Current a)) : Parent :=
  (InputFamily.distance InputCode.retainedK a,resetFactor (actualTable a m))
def macroFullFactor (a : Fin 2122) (m : ℕ) (y : Set.range (Current a)) : Parent :=
  (InputFamily.distance InputCode.retainedK a,macroFactor (actualTable a m) y.val.2)

theorem reset_full_return (a : Fin 2122) (m : ℕ)
    (hr : ResetQ (actualTable a m)) (p : Preparation) :
    Future a m p=resetFullFactor a m ⟨Current a p,p,rfl⟩ := by
  apply Prod.ext
  · rfl
  · change InputFamily.measure (CanonicalGeometrySupport.advance a m p)=
      resetFactor (actualTable a m)
    rw [actual_future_return]
    exact reset_table_return _ (actual_mass_positive a m) hr p

theorem macro_full_return (a : Fin 2122) (m : ℕ)
    (hr : RawQ (actualTable a m)) (p : Preparation) :
    Future a m p=macroFullFactor a m ⟨Current a p,p,rfl⟩ := by
  apply Prod.ext
  · rfl
  · change InputFamily.measure (CanonicalGeometrySupport.advance a m p)=
      macroFactor (actualTable a m) (InputFamily.measure p)
    rw [actual_future_return]
    exact raw_table_return _ hr p

theorem reset_image_factors (a : Fin 2122) (m : ℕ)
    (hr : ResetQ (actualTable a m)) : CanonicalGeometrySupport.QGImageFactors a m :=
  ⟨resetFullFactor a m,reset_full_return a m hr⟩

theorem macro_image_factors (a : Fin 2122) (m : ℕ)
    (hr : RawQ (actualTable a m)) : CanonicalGeometrySupport.QGImageFactors a m :=
  ⟨macroFullFactor a m,macro_full_return a m hr⟩

/-- Exact semantic return by tag, independent of any supplied factor/split. -/
def CertificateReturn (a : Fin 2122) (m : ℕ) : Certificate → Prop
  | .reset => ∀ p : Preparation,Future a m p=resetFullFactor a m ⟨Current a p,p,rfl⟩
  | .compatible => ∀ p : Preparation,Future a m p=macroFullFactor a m ⟨Current a p,p,rfl⟩
  | .point i j _ =>
      Current a (CanonicalGeometrySupport.point i)=Current a (CanonicalGeometrySupport.point j) ∧
      Future a m (CanonicalGeometrySupport.point i)≠Future a m (CanonicalGeometrySupport.point j)
  | .half i j k _ => Current a (halfPrep i k)=Current a (halfPrep j k) ∧
      Future a m (halfPrep i k)≠Future a m (halfPrep j k)

theorem computed_certificate_sound (a : Fin 2122) (m : ℕ) (d : Certificate)
    (h : classifyInput a m=some d) : CertificateReturn a m d := by
  cases d with
  | reset => exact reset_full_return a m (classifyInput_valid a m .reset h)
  | compatible => exact macro_full_return a m (classifyInput_valid a m .compatible h)
  | point i j b => exact actual_point_full_parent_split a m i j b h
  | half i j k b => exact actual_half_full_parent_split a m i j k b h

theorem every_computed_certificate_has_exact_return (a : Fin 2122) (m : ℕ) :
    ∃ d,classifyInput a m=some d ∧ CertificateReturn a m d := by
  have ht := classifyInput_total a m
  cases h : classifyInput a m with
  | none => simp [h] at ht
  | some d => exact ⟨d,rfl,computed_certificate_sound a m d h⟩

/-! Proof-carrying DELIVERY is constructed after finite classification;
no result field is assumed as an input to the classifier or this constructor. -/
inductive DeliveryFor (current future : Preparation → Parent) where
  | factor (g : Set.range current → Parent)
      (returns : ∀ p : Preparation,future p=g ⟨current p,p,rfl⟩)
  | split (p q : Preparation) (current_equal : current p=current q)
      (future_unequal : future p≠future q)

abbrev Delivery (a : Fin 2122) (m : ℕ) := DeliveryFor (Current a) (Future a m)

def deliverOutput (a : Fin 2122) (m : ℕ) (d : Certificate)
    (h : classifyInput a m=some d) : Delivery a m := by
  cases d with
  | reset =>
    exact .factor (resetFullFactor a m)
      (reset_full_return a m (classifyInput_valid a m .reset h))
  | compatible =>
    exact .factor (macroFullFactor a m)
      (macro_full_return a m (classifyInput_valid a m .compatible h))
  | point i j b =>
    obtain ⟨he,hn⟩ := actual_point_full_parent_split a m i j b h
    exact .split (CanonicalGeometrySupport.point i) (CanonicalGeometrySupport.point j) he hn
  | half i j k b =>
    obtain ⟨he,hn⟩ := actual_half_full_parent_split a m i j k b h
    exact .split (halfPrep i k) (halfPrep j k) he hn

/-- Case analysis is on the actual finite computation, not target EM. -/
def computedDelivery (a : Fin 2122) (m : ℕ) : Delivery a m := by
  have ht := classifyInput_total a m
  cases h : classifyInput a m with
  | none => simp [h] at ht
  | some d => exact deliverOutput a m d h

theorem every_computed_certificate_has_delivery (a : Fin 2122) (m : ℕ) :
    ∃ d,classifyInput a m=some d ∧ Nonempty (Delivery a m) := by
  have ht := classifyInput_total a m
  cases h : classifyInput a m with
  | none => simp [h] at ht
  | some d => exact ⟨d,rfl,⟨deliverOutput a m d h⟩⟩

theorem all_actual_inputs_factor_or_exact_split (a : Fin 2122) (m : ℕ) :
    CanonicalGeometrySupport.QGImageFactors a m ∨
      ∃ p q : Preparation,Current a p=Current a q ∧ Future a m p≠Future a m q := by
  cases computedDelivery a m with
  | factor g returns => exact Or.inl ⟨g,returns⟩
  | split p q he hn => exact Or.inr ⟨p,q,he,hn⟩

theorem split_excludes_image_factor (a : Fin 2122) (m : ℕ)
    (p q : Preparation) (he : Current a p=Current a q)
    (hn : Future a m p≠Future a m q) :
    ¬CanonicalGeometrySupport.QGImageFactors a m := by
  rintro ⟨g,hg⟩
  apply hn
  change InputFamily.qG InputCode.retainedK a (CanonicalGeometrySupport.advance a m p)=
    InputFamily.qG InputCode.retainedK a (CanonicalGeometrySupport.advance a m q)
  rw [hg p,hg q]
  exact congrArg g (Subtype.ext he)

theorem zero_power_control (a : Fin 2122) : CanonicalGeometrySupport.QGImageFactors a 0 :=
  CanonicalGeometrySupport.zero_power_full_parent_factors a

theorem fine_identity_refinement (a : Fin 2122) (m : ℕ) :
    ∃ g : Set.range (id : Preparation → Preparation) → Preparation,
      ∀ p : Preparation,CanonicalGeometrySupport.advance a m p=g ⟨p,p,rfl⟩ :=
  ⟨fun y => CanonicalGeometrySupport.advance a m y.val,fun _ => rfl⟩

end
end SixBirdsQGGR.Substrate.RationalGeometryReturns

#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.weightedTotal_positive
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.grouped_raw_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.weighted_actual_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.weightedTotal_actual_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.actual_future_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.actual_total_positive
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.reset_table_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.representative_label
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.weighted_by_labels
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.raw_table_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.macro_denominator_positive
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.half_measure
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.weighted_point
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.weighted_half
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.half_table_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.actual_half_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.half_current_equal
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.actual_half_full_parent_split
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.reset_full_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.macro_full_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.reset_image_factors
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.macro_image_factors
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.computed_certificate_sound
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.every_computed_certificate_has_exact_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.every_computed_certificate_has_delivery
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.all_actual_inputs_factor_or_exact_split
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.split_excludes_image_factor
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.zero_power_control
#print axioms SixBirdsQGGR.Substrate.RationalGeometryReturns.fine_identity_refinement
