import SixBirdsQGGR.Substrate.CanonicalGeometrySupport

/-! P3242 UNEXECUTED Source: exact rational finite decision/certificate producer.
All executable predicates inspect finite rational tables. No real equality,
factor map, descent proposition or target witness existence is decided by the
producer. Proofs below certify finite-data soundness and termination; the
whole-real-simplex factor/witness returns are proved on paper in CONTRACT.md
and still require a checked canonical real-return consumer.
-/
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.RationalGeometryClassifier
open SixBirdsQGGR.Substrate

abbrev Table := Fin 32 → Fin 4 → ℚ

def mass (B : Table) (i : Fin 32) : ℚ := ∑ b,B i b
def unit (B : Table) (i : Fin 32) (b : Fin 4) : ℚ := B i b/mass B i
def mixed (B : Table) (i k : Fin 32) (b : Fin 4) : ℚ :=
  (B i b+B k b)/(mass B i+mass B k)

def ResetQ (B : Table) : Prop := ∀ i j b,unit B i b=unit B j b
def RawQ (B : Table) : Prop := ∀ i j,
  InputFamily.primaryLens i=InputFamily.primaryLens j → ∀ b,B i b=B j b

inductive Certificate where
  | reset
  | compatible
  | point (i j : Fin 32) (b : Fin 4)
  | half (i j k : Fin 32) (b : Fin 4)
  deriving DecidableEq, Repr

def ValidData (B : Table) : Certificate → Prop
  | .reset => ResetQ B
  | .compatible => RawQ B
  | .point i j b => InputFamily.primaryLens i=InputFamily.primaryLens j ∧
      unit B i b≠unit B j b
  | .half i j k b => InputFamily.primaryLens i=InputFamily.primaryLens j ∧
      mixed B i k b≠mixed B j k b

instance validDataDecidable (B : Table) (d : Certificate) : Decidable (ValidData B d) := by
  cases d <;> simp only [ValidData,ResetQ,RawQ] <;> infer_instance

/-- Deterministic finite enumeration, reset and compatible tags first. -/
def candidates : List Certificate :=
  [.reset,.compatible] ++
    (List.finRange 32).flatMap (fun i => (List.finRange 32).flatMap (fun j =>
      (List.finRange 4).map (fun b => .point i j b))) ++
    (List.finRange 32).flatMap (fun i => (List.finRange 32).flatMap (fun j =>
      (List.finRange 32).flatMap (fun k =>
        (List.finRange 4).map (fun b => .half i j k b))))

def classify (B : Table) : Option Certificate :=
  candidates.find? (fun d => decide (ValidData B d))

theorem candidate_mem (d : Certificate) : d ∈ candidates := by
  cases d <;> simp [candidates,List.mem_flatMap,List.mem_map]

theorem classify_valid (B : Table) (d : Certificate) (h : classify B=some d) :
    ValidData B d := by
  change candidates.find? (fun x : Certificate => decide (ValidData B x))=some d at h
  have hp := List.find?_some (p := fun x : Certificate => decide (ValidData B x))
    (a := d) (l := candidates) h
  exact of_decide_eq_true hp

theorem raw_eq_mass_unit (B : Table) (hpos : ∀ i,0 < mass B i)
    (i : Fin 32) (b : Fin 4) : B i b=mass B i*unit B i b := by
  unfold unit
  field_simp [(hpos i).ne']

/-- The finite rational half-mixture hinge; no analytic target is assumed. -/
theorem fractional_mix_injective (x y z u v : ℚ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (huv : u≠v)
    (he : (x*u+z*v)/(x+z)=(y*u+z*v)/(y+z)) : x=y := by
  have hc := (div_eq_div_iff (add_pos hx hz).ne' (add_pos hy hz).ne').mp he
  have hzero : z*((x-y)*(u-v))=0 := by linear_combination hc
  have hm := (mul_eq_zero.mp hzero).resolve_left hz.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr huv))

/-- Finite exhaustive completeness: at least one DATA tag validates.
The proof may reason classically; the producer uses only finite rational
decisions/search and never calls Classical.choose or decides a target. -/
theorem valid_candidate_exists (B : Table) (hpos : ∀ i,0 < mass B i) :
    ∃ d,ValidData B d := by
  classical
  by_cases hr : ResetQ B
  · exact ⟨.reset,hr⟩
  by_cases hc : RawQ B
  · exact ⟨.compatible,hc⟩
  by_cases hp : ∃ i j b,InputFamily.primaryLens i=InputFamily.primaryLens j ∧
      unit B i b≠unit B j b
  · obtain ⟨i,j,b,hij,hb⟩ := hp
    exact ⟨.point i j b,hij,hb⟩
  have hunit (i j : Fin 32) (hij : InputFamily.primaryLens i=InputFamily.primaryLens j)
      (b : Fin 4) : unit B i b=unit B j b := by
    by_contra h
    exact hp ⟨i,j,b,hij,h⟩
  by_contra noData
  have hhalf (i j k : Fin 32) (hij : InputFamily.primaryLens i=InputFamily.primaryLens j)
      (b : Fin 4) : mixed B i k b=mixed B j k b := by
    by_contra h
    exact noData ⟨.half i j k b,hij,h⟩
  apply hc
  intro i j hij b
  have hk : ∃ k d,unit B i d≠unit B k d := by
    by_contra h
    push_neg at h
    apply hr
    intro x y d
    exact (h x d).symm.trans (h y d)
  obtain ⟨k,d,hd⟩ := hk
  have hf := hhalf i j k hij d
  unfold mixed at hf
  rw [raw_eq_mass_unit B hpos i d,raw_eq_mass_unit B hpos j d,
    raw_eq_mass_unit B hpos k d,←hunit i j hij d] at hf
  have hm := fractional_mix_injective (mass B i) (mass B j) (mass B k)
    (unit B i d) (unit B k d) (hpos i) (hpos j) (hpos k) hd hf
  rw [raw_eq_mass_unit B hpos i b,raw_eq_mass_unit B hpos j b,hm,hunit i j hij b]

theorem classify_total (B : Table) (hpos : ∀ i,0 < mass B i) : (classify B).isSome := by
  obtain ⟨d,hd⟩ := valid_candidate_exists B hpos
  apply List.find?_isSome.mpr
  exact ⟨d,candidate_mem d,by simpa using hd⟩

/-- Cross-numerator versions avoid any witness ambiguity at extraction. -/
def pointCross (B : Table) (i j : Fin 32) (b : Fin 4) : ℚ :=
  B i b*mass B j-B j b*mass B i
def halfCross (B : Table) (i j k : Fin 32) (b : Fin 4) : ℚ :=
  (B i b+B k b)*(mass B j+mass B k)-
    (B j b+B k b)*(mass B i+mass B k)

theorem point_valid_cross (B : Table) (hpos : ∀ i,0 < mass B i)
    (i j : Fin 32) (b : Fin 4) (h : ValidData B (.point i j b)) :
    pointCross B i j b≠0 := by
  intro hz
  apply h.2
  apply (div_eq_div_iff (hpos i).ne' (hpos j).ne').mpr
  exact sub_eq_zero.mp hz

theorem half_valid_cross (B : Table) (hpos : ∀ i,0 < mass B i)
    (i j k : Fin 32) (b : Fin 4) (h : ValidData B (.half i j k b)) :
    halfCross B i j k b≠0 := by
  intro hz
  apply h.2
  apply (div_eq_div_iff (add_pos (hpos i) (hpos k)).ne'
    (add_pos (hpos j) (hpos k)).ne').mpr
  exact sub_eq_zero.mp hz

/- The raw rational input decoder uses the existing finite DATA, not real
comparisons. Source/compiler computability and cast bridges need actual audit. -/
def termQ (t : InputCode.Term) : ℚ :=
  ((t.predecessor+1 : ℕ) : ℚ)/(2 : ℚ)^t.exponent
def tailQ (ts : List InputCode.Term) (j : Fin 32) : ℚ :=
  (ts.map (fun t => if t.column=j then termQ t else 0)).sum
def coefficientQ (r : InputCode.Row) (j : Fin 32) : ℚ :=
  (if r.head.column=j then termQ r.head else 0)+tailQ r.tail j
def rawQ (a : Fin 2122) : Matrix (Fin 32) (Fin 32) ℚ :=
  fun i j => coefficientQ (InputCode.caseCode a i) j
def groupedQ (M : Matrix (Fin 32) (Fin 32) ℚ) : Table :=
  fun i b => ∑ j,if InputFamily.primaryLens j=b then M i j else 0
def classifyInput (a : Fin 2122) (m : ℕ) : Option Certificate :=
  classify (groupedQ (rawQ a ^ m))

theorem termQ_cast (t : InputCode.Term) : (termQ t : ℝ)=t.value := by
  change (((((t.predecessor+1 : ℕ) : ℚ)/(2 : ℚ)^t.exponent) : ℚ) : ℝ)=
    ((t.predecessor+1 : ℕ) : ℝ)/(2 : ℝ)^t.exponent
  push_cast
  rfl

theorem tailQ_cast (ts : List InputCode.Term) (j : Fin 32) :
    (tailQ ts j : ℝ)=InputCode.tailCoefficient ts j := by
  induction ts with
  | nil => simp [tailQ,InputCode.tailCoefficient]
  | cons t ts ih =>
    change (((if t.column=j then termQ t else 0)+tailQ ts j : ℚ) : ℝ)=
      (if t.column=j then t.value else 0)+InputCode.tailCoefficient ts j
    push_cast
    rw [ih]
    by_cases h : t.column=j <;> simp [h,termQ_cast]

theorem coefficientQ_cast (r : InputCode.Row) (j : Fin 32) :
    (coefficientQ r j : ℝ)=InputCode.coefficient r j := by
  unfold coefficientQ InputCode.coefficient
  push_cast
  rw [tailQ_cast]
  by_cases h : r.head.column=j <;> simp [h,termQ_cast]

theorem rawQ_cast (a : Fin 2122) (i j : Fin 32) :
    (rawQ a i j : ℝ)=InputCode.retainedK a i j :=
  coefficientQ_cast (InputCode.caseCode a i) j

theorem rawQ_power_cast (a : Fin 2122) (m : ℕ) (i j : Fin 32) :
    ((rawQ a ^ m) i j : ℝ)=(InputCode.retainedK a ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    by_cases hij : i=j
    · simp only [pow_zero,Matrix.one_apply,if_pos hij,Rat.cast_one]
    · simp only [pow_zero,Matrix.one_apply,if_neg hij,Rat.cast_zero]
  | succ m ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [ih,rawQ_cast]

theorem mass_groupedQ (M : Matrix (Fin 32) (Fin 32) ℚ) (i : Fin 32) :
    mass (groupedQ M) i=∑ j,M i j := by
  unfold mass groupedQ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem groupedQ_power_cast (a : Fin 2122) (m : ℕ) (i : Fin 32) (b : Fin 4) :
    (groupedQ (rawQ a ^ m) i b : ℝ)=
      CanonicalGeometrySupport.grouped (InputCode.retainedK a ^ m) i b := by
  unfold groupedQ CanonicalGeometrySupport.grouped
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : InputFamily.primaryLens j=b <;> simp [h,rawQ_power_cast]

theorem mass_actual_cast (a : Fin 2122) (m : ℕ) (i : Fin 32) :
    (mass (groupedQ (rawQ a ^ m)) i : ℝ)=
      Retained.rows (InputCode.retainedK a ^ m) i := by
  rw [mass_groupedQ]
  push_cast
  exact Finset.sum_congr rfl (fun j _ => rawQ_power_cast a m i j)

theorem actual_mass_positive (a : Fin 2122) (m : ℕ) (i : Fin 32) :
    0 < mass (groupedQ (rawQ a ^ m)) i := by
  rw [mass_groupedQ]
  have hp : (0 : ℝ)<((∑ j,(rawQ a ^ m) i j : ℚ) : ℝ) := by
    push_cast
    simp_rw [rawQ_power_cast]
    exact (Retained.powers_admissible (InputCode.retainedK a)
      (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m).2 i
  exact_mod_cast hp

theorem classifyInput_total (a : Fin 2122) (m : ℕ) : (classifyInput a m).isSome :=
  classify_total _ (actual_mass_positive a m)

theorem classifyInput_valid (a : Fin 2122) (m : ℕ) (d : Certificate)
    (h : classifyInput a m=some d) : ValidData (groupedQ (rawQ a ^ m)) d :=
  classify_valid _ d h

theorem actual_unit_return (a : Fin 2122) (m : ℕ) (i : Fin 32) (b : Fin 4) :
    (unit (groupedQ (rawQ a ^ m)) i b : ℝ)=
      InputFamily.measure (CanonicalGeometrySupport.advance a m
        (CanonicalGeometrySupport.point i)) b := by
  rw [CanonicalGeometrySupport.original_point_measure]
  unfold unit
  push_cast
  rw [groupedQ_power_cast,mass_actual_cast]

theorem actual_point_full_parent_split (a : Fin 2122) (m : ℕ)
    (i j : Fin 32) (b : Fin 4) (h : classifyInput a m=some (.point i j b)) :
    InputFamily.qG InputCode.retainedK a (CanonicalGeometrySupport.point i)=
      InputFamily.qG InputCode.retainedK a (CanonicalGeometrySupport.point j) ∧
    InputFamily.qG InputCode.retainedK a
        (CanonicalGeometrySupport.advance a m (CanonicalGeometrySupport.point i)) ≠
      InputFamily.qG InputCode.retainedK a
        (CanonicalGeometrySupport.advance a m (CanonicalGeometrySupport.point j)) := by
  have hd := classifyInput_valid a m (.point i j b) h
  constructor
  · apply Prod.ext
    · rfl
    · change InputFamily.measure (CanonicalGeometrySupport.point i)=
        InputFamily.measure (CanonicalGeometrySupport.point j)
      funext d
      rw [CanonicalGeometrySupport.point_measure,CanonicalGeometrySupport.point_measure,hd.1]
  · have hne : (unit (groupedQ (rawQ a ^ m)) i b : ℝ)≠
        (unit (groupedQ (rawQ a ^ m)) j b : ℝ) := by exact_mod_cast hd.2
    rw [actual_unit_return,actual_unit_return] at hne
    intro he
    exact hne (congrFun (congrArg Prod.snd he) b)

/-- Explicit representative b is the original vertex b, no choice on fibres. -/
def representative (b : Fin 4) : Fin 32 := ⟨b.val,by omega⟩

noncomputable def resetFactor (B : Table) : Fin 4 → ℝ :=
  fun b => (unit B 0 b : ℝ)

noncomputable def macroFactor (B : Table) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun b => (∑ s,y s*(B (representative s) b : ℝ)) /
    (∑ s,y s*(mass B (representative s) : ℝ))

end SixBirdsQGGR.Substrate.RationalGeometryClassifier

#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.candidate_mem
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.classify_valid
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.raw_eq_mass_unit
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.fractional_mix_injective
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.valid_candidate_exists
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.classify_total
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.point_valid_cross
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.half_valid_cross
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.termQ_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.tailQ_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.coefficientQ_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.rawQ_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.rawQ_power_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.mass_groupedQ
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.groupedQ_power_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.mass_actual_cast
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.actual_mass_positive
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.classifyInput_total
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.classifyInput_valid
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.actual_unit_return
#print axioms SixBirdsQGGR.Substrate.RationalGeometryClassifier.actual_point_full_parent_split
