import SixBirdsQGGR.Mediation.FiniteGPTMediation

/-! P2896 UNEXECUTED SOURCE. Physical normalized bases, faithful discards,
finite convex product decompositions, actual primitive-law word mass and
zero-event handling. The ambient GPT composite V need not be locally
tomographic. Normalized SEP and final word returns are derived, not fields.
-/
noncomputable section
open scoped BigOperators TensorProduct

namespace SixBirdsQGGR.Mediation.NormalizedGPTBridge
open FiniteGPTMediation

universe u v w t
variable {A : Type u} {B : Type v} {V : Type t} {M : Type w}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℝ V] [Fintype M] [DecidableEq M]

/-- Independent physical local-discard properties, with no joint-state or
separability conclusion. -/
structure FaithfulDiscard (C : PointedCone ℝ A) (discard : A →ₗ[ℝ] ℝ) : Prop where
  nonnegative : ∀ a ∈ C, 0 ≤ discard a
  zero_only : ∀ a ∈ C, discard a=0 → a=0

def Base (C : PointedCone ℝ A) (discard : A →ₗ[ℝ] ℝ) : Set A :=
  {a | a ∈ C ∧ discard a=1}

theorem base_convex (C : PointedCone ℝ A) (discard : A →ₗ[ℝ] ℝ) :
    Convex ℝ (Base C discard) := by
  intro a ha b hb r s hr hs hrs
  refine ⟨C.add_mem (PointedCone.smul_mem C hr ha.1) (PointedCone.smul_mem C hs hb.1),?_⟩
  rw [map_add, map_smul, map_smul, ha.2, hb.2]
  simpa only [smul_eq_mul, mul_one] using hrs

theorem normalize_base (C : PointedCone ℝ A) (discard : A →ₗ[ℝ] ℝ)
    (a : A) (ha : a ∈ C) (hm : 0 < discard a) :
    (discard a)⁻¹ • a ∈ Base C discard := by
  refine ⟨PointedCone.smul_mem C (inv_nonneg.mpr hm.le) ha,?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']

section GeneralBridge
variable (CA : PointedCone ℝ A) (CB : PointedCone ℝ B)
variable (uA : A →ₗ[ℝ] ℝ) (uB : B →ₗ[ℝ] ℝ)
variable (product : A →ₗ[ℝ] B →ₗ[ℝ] V) (mass : V →ₗ[ℝ] ℝ)
variable (hA : FaithfulDiscard CA uA) (hB : FaithfulDiscard CB uB)
variable (factor : ∀ a b, mass (product a b)=uA a*uB b)

def NormalizedProducts : Set V := Set.image2 (fun a b => product a b) (Base CA uA) (Base CB uB)

theorem product_smul (r s : ℝ) (a : A) (b : B) :
    product (r • a) (s • b) = (r*s) • product a b := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

include hA hB factor in
theorem product_zero_of_zero_mass (a : A) (b : B) (ha : a ∈ CA) (hb : b ∈ CB)
    (hm : mass (product a b)=0) : product a b=0 := by
  rw [factor] at hm
  rcases mul_eq_zero.mp hm with hua | hub
  · rw [hA.zero_only a ha hua]
    simp only [map_zero, LinearMap.zero_apply]
  · rw [hB.zero_only b hb hub, map_zero]

include hA hB factor in
/-- Positivity and faithfulness on the generated joint cone are consequences
of the local discards and physical product-mass factorization. -/
theorem composite_mass_properties {z : V} (hz : z ∈ CompositeSeparableCone CA CB product) :
    0 ≤ mass z ∧ (mass z=0 → z=0) := by
  delta CompositeSeparableCone at hz
  refine Submodule.span_induction
    (p := fun z _ => 0 ≤ mass z ∧ (mass z=0 → z=0)) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    refine ⟨?_,fun hm => product_zero_of_zero_mass CA CB uA uB product mass hA hB factor a b ha hb hm⟩
    rw [factor]
    exact mul_nonneg (hA.nonnegative a ha) (hB.nonnegative b hb)
  · exact ⟨by simpa only [map_zero] using (le_refl (0 : ℝ)),fun _ => rfl⟩
  · intro x y _hx _hy ihx ihy
    refine ⟨by rw [map_add]; exact add_nonneg ihx.1 ihy.1,?_⟩
    intro hm
    have hs : mass x+mass y=0 := by simpa only [map_add] using hm
    have hx : mass x=0 := by linarith [ihx.1,ihy.1]
    have hy : mass y=0 := by linarith [ihx.1,ihy.1]
    rw [ihx.2 hx, ihy.2 hy, add_zero]
  · intro r x _hx ih
    change 0 ≤ mass (r.val • x) ∧ (mass (r.val • x)=0 → r.val • x=0)
    refine ⟨?_,?_⟩
    · rw [map_smul, smul_eq_mul]
      exact mul_nonneg r.property ih.1
    · intro hm
      have hs : r.val*mass x=0 := by simpa only [map_smul, smul_eq_mul] using hm
      rcases mul_eq_zero.mp hs with hr | hx
      · rw [hr, zero_smul]
      · rw [ih.2 hx, smul_zero]

include hA hB factor in
theorem composite_faithful : FaithfulDiscard (CompositeSeparableCone CA CB product) mass :=
  ⟨fun z hz => (composite_mass_properties CA CB uA uB product mass hA hB factor hz).1,
    fun z hz => (composite_mass_properties CA CB uA uB product mass hA hB factor hz).2⟩

theorem positive_factors {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 < r*s) :
    0 < r ∧ 0 < s := by
  constructor
  · apply lt_of_le_of_ne hr
    intro h
    rw [← h, zero_mul] at hp
    exact (lt_irrefl 0) hp
  · apply lt_of_le_of_ne hs
    intro h
    rw [← h, mul_zero] at hp
    exact (lt_irrefl 0) hp

include hA hB factor in
theorem normalized_positive_product (a : A) (b : B) (ha : a ∈ CA) (hb : b ∈ CB)
    (hm : 0 < mass (product a b)) :
    (mass (product a b))⁻¹ • product a b ∈ NormalizedProducts CA CB uA uB product := by
  have hp : 0 < uA a*uB b := by simpa only [factor] using hm
  obtain ⟨hua,hub⟩ := positive_factors (hA.nonnegative a ha) (hB.nonnegative b hb) hp
  refine ⟨(uA a)⁻¹ • a,normalize_base CA uA a ha hua,
    (uB b)⁻¹ • b,normalize_base CB uB b hb hub,?_⟩
  change product ((uA a)⁻¹ • a) ((uB b)⁻¹ • b) =
    (mass (product a b))⁻¹ • product a b
  rw [product_smul]
  congr 1
  rw [factor]
  field_simp [hua.ne',hub.ne'] <;> ring

include hA hB factor in
theorem generator_normalize {z : V}
    (hz : z ∈ Set.image2 (fun a b => product a b) CA CB) (hm : 0 < mass z) :
    (mass z)⁻¹ • z ∈ NormalizedProducts CA CB uA uB product := by
  rcases hz with ⟨a,ha,b,hb,rfl⟩
  exact normalized_positive_product CA CB uA uB product mass hA hB factor a b ha hb hm

include hA hB factor in
/-- Explicit finite convex weights and points. A valid fallback product is
DERIVED from total mass1, and zero-mass terms contribute zero by faithfulness. -/
theorem finite_normalized_witness {I : Type*} [Fintype I]
    (weight : I → ℝ) (point : I → V) (hw : ∀ i, 0 ≤ weight i)
    (hp : ∀ i, point i ∈ Set.image2 (fun a b => product a b) CA CB)
    (hm : (∑ i, weight i*mass (point i))=1) :
    ∃ (mu : I → ℝ) (normalized : I → V), (∀ i, 0 ≤ mu i) ∧ (∑ i, mu i)=1 ∧
      (∀ i, normalized i ∈ NormalizedProducts CA CB uA uB product) ∧
      (∑ i, mu i • normalized i) = ∑ i, weight i • point i := by
  let mu : I → ℝ := fun i => weight i*mass (point i)
  have hcone (i : I) : point i ∈ CompositeSeparableCone CA CB product := PointedCone.subset_span (hp i)
  have hmass (i : I) : 0 ≤ mass (point i) :=
    (composite_faithful CA CB uA uB product mass hA hB factor).nonnegative _ (hcone i)
  have hmu (i : I) : 0 ≤ mu i := mul_nonneg (hw i) (hmass i)
  have hsum : (∑ i, mu i)=1 := hm
  have hex : ∃ i, 0 < mu i := by
    by_contra! hn
    have hs : (∑ i, mu i) ≤ 0 := Finset.sum_nonpos (fun i _ => hn i)
    rw [hsum] at hs
    norm_num at hs
  obtain ⟨i0,hi0⟩ := hex
  have positive_mass (i : I) (hi : 0 < mu i) : 0 < mass (point i) := by
    by_contra hn
    have hs : mu i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw i) (le_of_not_gt hn)
    exact (not_lt_of_ge hs) hi
  let normalized : I → V := fun i => if 0 < mu i then (mass (point i))⁻¹ • point i
    else (mass (point i0))⁻¹ • point i0
  have hnorm (i : I) : normalized i ∈ NormalizedProducts CA CB uA uB product := by
    by_cases hi : 0 < mu i
    · simp only [normalized, if_pos hi]
      exact generator_normalize CA CB uA uB product mass hA hB factor (hp i) (positive_mass i hi)
    · simp only [normalized, if_neg hi]
      exact generator_normalize CA CB uA uB product mass hA hB factor (hp i0) (positive_mass i0 hi0)
  have hterm (i : I) : mu i • normalized i = weight i • point i := by
    by_cases hi : 0 < mu i
    · simp only [normalized, if_pos hi, smul_smul]
      have hc : mu i*(mass (point i))⁻¹=weight i := by
        change (weight i*mass (point i))*(mass (point i))⁻¹=weight i
        rw [mul_assoc, mul_inv_cancel₀ (positive_mass i hi).ne', mul_one]
      rw [hc]
    · have hz : mu i=0 := le_antisymm (le_of_not_gt hi) (hmu i)
      rw [hz, zero_smul]
      have hh : weight i*mass (point i)=0 := hz
      rcases mul_eq_zero.mp hh with hw0 | hp0
      · rw [hw0, zero_smul]
      · rw [(composite_faithful CA CB uA uB product mass hA hB factor).zero_only _ (hcone i) hp0,
          smul_zero]
  exact ⟨mu,normalized,hmu,hsum,hnorm,Finset.sum_congr rfl (fun i _ => hterm i)⟩

include hA hB factor in
theorem unit_cone_mem_convex {z : V} (hz : z ∈ CompositeSeparableCone CA CB product)
    (hm : mass z=1) : z ∈ convexHull ℝ (NormalizedProducts CA CB uA uB product) := by
  obtain ⟨c,hc,hc0,hs⟩ := PointedCone.mem_span_set.mp hz
  change (∑ v ∈ c.support, c v • v)=z at hs
  have hsum : (∑ i : c.support, c i.val • i.val)=z := by
    rw [Finset.sum_coe_sort c.support (fun v : V => c v • v)]
    exact hs
  have hmass : (∑ i : c.support, c i.val*mass i.val)=1 := by
    calc
      _ = mass (∑ i : c.support, c i.val • i.val) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = 1 := by rw [hsum,hm]
  obtain ⟨mu,normalized,hmu,hmusum,hnorm,he⟩ :=
    finite_normalized_witness CA CB uA uB product mass hA hB factor
      (fun i : c.support => c i.val) (fun i : c.support => i.val)
      (fun i => hc0 i.val) (fun i => hc i.property) hmass
  exact mem_convexHull_of_exists_fintype mu normalized hmu hmusum hnorm (he.trans hsum)

include factor in
theorem normalized_products_in_unit_slice : NormalizedProducts CA CB uA uB product ⊆
    Base (CompositeSeparableCone CA CB product) mass := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  refine ⟨PointedCone.subset_span ⟨a,ha.1,b,hb.1,rfl⟩,?_⟩
  rw [factor,ha.2,hb.2,mul_one]

include hA hB factor in
theorem normalized_slice_eq_convex :
    Base (CompositeSeparableCone CA CB product) mass =
      convexHull ℝ (NormalizedProducts CA CB uA uB product) := by
  apply Set.Subset.antisymm
  · intro z hz
    exact unit_cone_mem_convex CA CB uA uB product mass hA hB factor hz.1 hz.2
  · exact convexHull_min (normalized_products_in_unit_slice CA CB uA uB product mass factor)
      (base_convex _ mass)

/-- A linear identity on positive product generators extends to their actual
conical span. It is used for mass, not supplied as a word-return premise. -/
theorem linear_agree_on_cone (F G : V →ₗ[ℝ] ℝ)
    (hgen : ∀ a ∈ CA, ∀ b ∈ CB, F (product a b)=G (product a b))
    {z : V} (hz : z ∈ CompositeSeparableCone CA CB product) : F z=G z := by
  delta CompositeSeparableCone at hz
  refine Submodule.span_induction (p := fun z _ => F z=G z) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact hgen a ha b hb
  · simp only [map_zero]
  · intro x y _hx _hy ihx ihy
    rw [map_add, map_add, ihx, ihy]
  · intro r x _hx ih
    change F (r.val • x)=G (r.val • x)
    rw [map_smul, map_smul, ih]

def tagOutputMass (T : (M → V) →ₗ[ℝ] (M → V)) (i : M) : V →ₗ[ℝ] ℝ where
  toFun z := ∑ o, (mass.comp ((LinearMap.proj o).comp
    (T.comp (LinearMap.single ℝ (fun _ : M => V) i)))) z
  map_add' z t := by simp only [map_add, Finset.sum_add_distrib]
  map_smul' r z := by simp only [map_smul, Finset.smul_sum, RingHom.id_apply]

theorem tagOutputMass_apply (T : (M → V) →ₗ[ℝ] (M → V)) (i : M) (z : V) :
    tagOutputMass mass T i z = ∑ o, mass (T (Pi.single i z) o) := rfl

include factor in
theorem tag_mass_left (L : GPTInteractionA CA uA product M) (i : M)
    {z : V} (hz : z ∈ CompositeSeparableCone CA CB product) :
    tagOutputMass mass L.jointOperation i z=mass z := by
  apply linear_agree_on_cone CA CB product _ _ ?_ hz
  intro a _ha b _hb
  rw [tagOutputMass_apply]
  simp_rw [actual_left_atomic CA uA product L, factor]
  rw [← Finset.sum_mul, L.primitive.branch_discard_sum]

include factor in
theorem tag_mass_right (L : GPTInteractionB CB uB product M) (i : M)
    {z : V} (hz : z ∈ CompositeSeparableCone CA CB product) :
    tagOutputMass mass L.jointOperation i z=mass z := by
  apply linear_agree_on_cone CA CB product _ _ ?_ hz
  intro a _ha b _hb
  rw [tagOutputMass_apply]
  simp_rw [actual_right_atomic CB uB product L, factor]
  rw [← Finset.mul_sum, L.primitive.branch_discard_sum]

def totalMass (states : M → V) : ℝ := ∑ i, mass (states i)

include factor in
theorem total_mass_left (L : GPTInteractionA CA uA product M) (states : M → V)
    (hs : ∀ i, states i ∈ CompositeSeparableCone CA CB product) :
    totalMass mass (L.jointOperation states)=totalMass mass states := by
  have he (o : M) : mass (L.jointOperation states o)=
      ∑ i, mass (L.jointOperation (Pi.single i (states i)) o) := by
    rw [joint_atomic_expansion L.jointOperation states o, map_sum]
  calc
    _ = ∑ o, ∑ i, mass (L.jointOperation (Pi.single i (states i)) o) :=
      Finset.sum_congr rfl (fun o _ => he o)
    _ = ∑ i, ∑ o, mass (L.jointOperation (Pi.single i (states i)) o) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact tag_mass_left CA CB uA uB product mass factor L i (hs i)

include factor in
theorem total_mass_right (L : GPTInteractionB CB uB product M) (states : M → V)
    (hs : ∀ i, states i ∈ CompositeSeparableCone CA CB product) :
    totalMass mass (L.jointOperation states)=totalMass mass states := by
  have he (o : M) : mass (L.jointOperation states o)=
      ∑ i, mass (L.jointOperation (Pi.single i (states i)) o) := by
    rw [joint_atomic_expansion L.jointOperation states o, map_sum]
  calc
    _ = ∑ o, ∑ i, mass (L.jointOperation (Pi.single i (states i)) o) :=
      Finset.sum_congr rfl (fun o _ => he o)
    _ = ∑ i, ∑ o, mass (L.jointOperation (Pi.single i (states i)) o) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact tag_mass_right CA CB uA uB product mass factor L i (hs i)

include factor in
theorem actual_step_mass (letter : GPTLetter CA CB uA uB product M) (states : M → V)
    (hs : ∀ i, states i ∈ CompositeSeparableCone CA CB product) :
    totalMass mass (actualStep CA CB uA uB product letter states)=totalMass mass states := by
  cases letter with
  | ag L => exact total_mass_left CA CB uA uB product mass factor L states hs
  | bg L => exact total_mass_right CA CB uA uB product mass factor L states hs

include factor in
/-- Global mass is DERIVED from primitive discard preservation, the actual
spectator rule and physical product discard. No final-word mass field. -/
theorem actual_word_mass (word : List (GPTLetter CA CB uA uB product M)) :
    ∀ states : M → V, (∀ i, states i ∈ CompositeSeparableCone CA CB product) →
      totalMass mass (actualRun CA CB uA uB product word states)=totalMass mass states := by
  induction word with
  | nil => intro states _hs; rfl
  | cons letter word ih =>
    intro states hs
    calc
      _ = totalMass mass (actualRun CA CB uA uB product word
          (actualStep CA CB uA uB product letter states)) := rfl
      _ = totalMass mass (actualStep CA CB uA uB product letter states) :=
        ih _ (actual_step_separable CA CB uA uB product letter states hs)
      _ = totalMass mass states := actual_step_mass CA CB uA uB product mass factor letter states hs

theorem independent_mass (rho : V) (hm : mass rho=1) (p : ClassicalState M) :
    totalMass mass (fun i => p.weight i • rho)=1 := by
  change (∑ i, mass (p.weight i • rho))=1
  simp only [map_smul, smul_eq_mul, hm, mul_one]
  exact p.normalized

include hA hB factor in
theorem normalized_actual_word [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ convexHull ℝ (NormalizedProducts CA CB uA uB product))
    (p : ClassicalState M) :
    let output := ∑ i, actualRun CA CB uA uB product word (fun j => p.weight j • rho) i
    mass output=1 ∧ output ∈ convexHull ℝ (NormalizedProducts CA CB uA uB product) := by
  have hbase : rho ∈ Base (CompositeSeparableCone CA CB product) mass := by
    rw [normalized_slice_eq_convex CA CB uA uB product mass hA hB factor]
    exact hr
  have hinit : ∀ i, p.weight i • rho ∈ CompositeSeparableCone CA CB product :=
    fun i => PointedCone.smul_mem _ (p.nonnegative i) hbase.1
  have hmass : mass (∑ i, actualRun CA CB uA uB product word (fun j => p.weight j • rho) i)=1 := by
    rw [map_sum]
    change totalMass mass (actualRun CA CB uA uB product word (fun j => p.weight j • rho))=1
    rw [actual_word_mass CA CB uA uB product mass factor word _ hinit]
    exact independent_mass mass rho hbase.2 p
  exact ⟨hmass,unit_cone_mem_convex CA CB uA uB product mass hA hB factor
    (actual_finite_gpt_discard CA CB uA uB product word rho hbase.1 p) hmass⟩

include hA hB factor in
theorem normalized_actual_postselection [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] (word : List (GPTLetter CA CB uA uB product M))
    (rho : V) (hr : rho ∈ convexHull ℝ (NormalizedProducts CA CB uA uB product))
    (p : ClassicalState M) (e : ClassicalEffect M) :
    let selected := classicalReadout e.value
      (actualRun CA CB uA uB product word (fun j => p.weight j • rho))
    0 ≤ mass selected ∧ mass selected ≤ 1 ∧ (mass selected=0 → selected=0) ∧
      (0 < mass selected → mass ((mass selected)⁻¹ • selected)=1 ∧
        (mass selected)⁻¹ • selected ∈ convexHull ℝ (NormalizedProducts CA CB uA uB product)) := by
  have hbase : rho ∈ Base (CompositeSeparableCone CA CB product) mass := by
    rw [normalized_slice_eq_convex CA CB uA uB product mass hA hB factor]
    exact hr
  let states : M → V := actualRun CA CB uA uB product word (fun j => p.weight j • rho)
  have hs : ∀ i, states i ∈ CompositeSeparableCone CA CB product :=
    actual_run_separable CA CB uA uB product word _
      (fun i => PointedCone.smul_mem _ (p.nonnegative i) hbase.1)
  have htotal : totalMass mass states=1 := by
    change totalMass mass (actualRun CA CB uA uB product word (fun j => p.weight j • rho))=1
    rw [actual_word_mass CA CB uA uB product mass factor word _
      (fun i => PointedCone.smul_mem _ (p.nonnegative i) hbase.1)]
    exact independent_mass mass rho hbase.2 p
  have hselected : classicalReadout e.value states ∈ CompositeSeparableCone CA CB product :=
    actual_finite_gpt_final_effect CA CB uA uB product word rho hbase.1 p e
  have hf := composite_faithful CA CB uA uB product mass hA hB factor
  have hupper : mass (classicalReadout e.value states) ≤ 1 := by
    change mass (∑ i, e.value i • states i) ≤ 1
    simp only [map_sum, map_smul, smul_eq_mul]
    calc
      _ ≤ ∑ i, mass (states i) := by
        apply Finset.sum_le_sum
        intro i _hi
        calc
          _ ≤ 1*mass (states i) := mul_le_mul_of_nonneg_right (e.bounds i).2 (hf.nonnegative _ (hs i))
          _ = mass (states i) := one_mul _
      _ = 1 := htotal
  refine ⟨hf.nonnegative _ hselected,hupper,hf.zero_only _ hselected,?_⟩
  intro hm
  have hn := normalize_base (CompositeSeparableCone CA CB product) mass _ hselected hm
  exact ⟨hn.2,unit_cone_mem_convex CA CB uA uB product mass hA hB factor hn.1 hn.2⟩

end GeneralBridge

/-! A concrete lawful finite classical instance. Both matter systems are
classical bits with their actual nonnegative cones and sum discards. The
initial AB state is correlated and separable, rather than a single product.
-/
namespace ClassicalControl
abbrev BitSpace := Fin 2 → ℝ
abbrev Joint := BitSpace ⊗[ℝ] BitSpace

def cone : PointedCone ℝ BitSpace where
  carrier := {a | ∀ i, 0 ≤ a i}
  zero_mem' := by intro i; exact le_refl 0
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
  smul_mem' := fun r a ha i => mul_nonneg r.property (ha i)

def discard : BitSpace →ₗ[ℝ] ℝ where
  toFun a := a 0+a 1
  map_add' a b := by
    change (a 0+b 0)+(a 1+b 1)=(a 0+a 1)+(b 0+b 1)
    ring
  map_smul' r a := by
    change r*a 0+r*a 1=r*(a 0+a 1)
    ring

theorem discard_faithful : FaithfulDiscard cone discard := by
  constructor
  · intro a ha
    exact add_nonneg (ha 0) (ha 1)
  · intro a ha hm
    change a 0+a 1=0 at hm
    funext i
    fin_cases i
    · change a 0=0
      linarith [ha 0,ha 1]
    · change a 1=0
      linarith [ha 0,ha 1]

def atom (i : Fin 2) : BitSpace := Pi.single i 1

theorem atom_base (i : Fin 2) : atom i ∈ Base cone discard := by
  refine ⟨?_,?_⟩
  · intro j
    by_cases h : j=i <;> simp [atom, Pi.single_apply, h, eq_comm]
  · fin_cases i <;> norm_num [atom, discard, Pi.single_apply]

def product : BitSpace →ₗ[ℝ] BitSpace →ₗ[ℝ] Joint := TensorProduct.mk ℝ BitSpace BitSpace
def mass : Joint →ₗ[ℝ] ℝ := TensorProduct.lift (discard.smulRight discard)

theorem product_mass (a b : BitSpace) : mass (product a b)=discard a*discard b := by
  change (TensorProduct.lift (discard.smulRight discard)) (a ⊗ₜ[ℝ] b)=_
  rw [TensorProduct.lift.tmul, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]

def localIdentity : Interaction cone discard (Fin 2) where
  operation := LinearMap.id
  positive := fun _ hf => hf
  discard_preserving := fun _ => rfl

def localA : GPTInteractionA cone discard product (Fin 2) where
  primitive := localIdentity
  jointOperation := LinearMap.id
  spectator_rule := by intro f b o; rfl

def localB : GPTInteractionB cone discard product (Fin 2) where
  primitive := localIdentity
  jointOperation := LinearMap.id
  spectator_rule := by intro a f o; rfl

def word : List (GPTLetter cone cone discard discard product (Fin 2)) := [.ag localA,.bg localB]

theorem word_identity (states : Fin 2 → Joint) :
    actualRun cone cone discard discard product word states=states := rfl

def correlated : Joint := (1/2 : ℝ) • product (atom 0) (atom 0)+
  (1/2 : ℝ) • product (atom 1) (atom 1)

theorem correlated_convex_sep :
    correlated ∈ convexHull ℝ (NormalizedProducts cone cone discard discard product) := by
  have h0 : product (atom 0) (atom 0) ∈ NormalizedProducts cone cone discard discard product :=
    ⟨atom 0,atom_base 0,atom 0,atom_base 0,rfl⟩
  have h1 : product (atom 1) (atom 1) ∈ NormalizedProducts cone cone discard discard product :=
    ⟨atom 1,atom_base 1,atom 1,atom_base 1,rfl⟩
  apply mem_convexHull_of_exists_fintype (fun _ : Fin 2 => (1/2 : ℝ))
    (fun i : Fin 2 => if i=0 then product (atom 0) (atom 0) else product (atom 1) (atom 1))
  · intro i; norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i
    by_cases h : i=0
    · simpa only [if_pos h] using h0
    · simpa only [if_neg h] using h1
  · norm_num [Fin.sum_univ_two, correlated]

def coordinate (i j : Fin 2) : Joint →ₗ[ℝ] ℝ :=
  TensorProduct.lift ((LinearMap.proj i : BitSpace →ₗ[ℝ] ℝ).smulRight
    (LinearMap.proj j : BitSpace →ₗ[ℝ] ℝ))

theorem coordinate_product (i j : Fin 2) (a b : BitSpace) :
    coordinate i j (product a b)=a i*b j := by
  change (TensorProduct.lift ((LinearMap.proj i : BitSpace →ₗ[ℝ] ℝ).smulRight
    (LinearMap.proj j : BitSpace →ₗ[ℝ] ℝ))) (a ⊗ₜ[ℝ] b)=_
  rw [TensorProduct.lift.tmul, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, LinearMap.proj_apply, smul_eq_mul]

theorem correlated_coordinates :
    coordinate 0 0 correlated=1/2 ∧ coordinate 0 1 correlated=0 ∧
      coordinate 1 0 correlated=0 ∧ coordinate 1 1 correlated=1/2 := by
  norm_num [correlated, map_add, map_smul, coordinate_product, atom, Pi.single_apply, smul_eq_mul]

/-- The separable initial control really has correlations: it cannot be a
single product, even if arbitrary real local factors were permitted. -/
theorem correlated_not_product : ¬ ∃ a b : BitSpace, correlated=product a b := by
  rintro ⟨a,b,h⟩
  have hc := correlated_coordinates
  have h00 : a 0*b 0=1/2 := (coordinate_product 0 0 a b).symm.trans
    ((congrArg (coordinate 0 0) h.symm).trans hc.1)
  have h01 : a 0*b 1=0 := (coordinate_product 0 1 a b).symm.trans
    ((congrArg (coordinate 0 1) h.symm).trans hc.2.1)
  have h10 : a 1*b 0=0 := (coordinate_product 1 0 a b).symm.trans
    ((congrArg (coordinate 1 0) h.symm).trans hc.2.2.1)
  have h11 : a 1*b 1=1/2 := (coordinate_product 1 1 a b).symm.trans
    ((congrArg (coordinate 1 1) h.symm).trans hc.2.2.2)
  have hh : (a 0*b 0)*(a 1*b 1)=(a 0*b 1)*(a 1*b 0) := by ring
  rw [h00,h11,h01,h10] at hh
  norm_num at hh

theorem correlated_mass_one : mass correlated=1 := by
  have h : correlated ∈ Base (CompositeSeparableCone cone cone product) mass := by
    rw [normalized_slice_eq_convex cone cone discard discard product mass
      discard_faithful discard_faithful product_mass]
    exact correlated_convex_sep
  exact h.2

theorem zero_event :
    classicalReadout (atomEffect (1 : Fin 2)).value
      (actualRun cone cone discard discard product word
        (fun i => (atomState (0 : Fin 2)).weight i • correlated))=0 := by
  rw [word_identity]
  change (∑ i : Fin 2, (atomEffect (1 : Fin 2)).value i •
    ((atomState (0 : Fin 2)).weight i • correlated))=0
  rw [Fin.sum_univ_two]
  change (0 : ℝ) • ((1 : ℝ) • correlated)+(1 : ℝ) • ((0 : ℝ) • correlated)=0
  simp only [zero_smul, one_smul, add_zero]

theorem certain_event :
    classicalReadout (atomEffect (0 : Fin 2)).value
      (actualRun cone cone discard discard product word
        (fun i => (atomState (0 : Fin 2)).weight i • correlated))=correlated := by
  rw [word_identity]
  change (∑ i : Fin 2, (atomEffect (0 : Fin 2)).value i •
    ((atomState (0 : Fin 2)).weight i • correlated))=correlated
  rw [Fin.sum_univ_two]
  change (1 : ℝ) • ((1 : ℝ) • correlated)+(0 : ℝ) • ((0 : ℝ) • correlated)=correlated
  simp only [zero_smul, one_smul, add_zero]

theorem lawful_classical_instance :
    mass (∑ i : Fin 2, actualRun cone cone discard discard product word
      (fun j => (atomState (0 : Fin 2)).weight j • correlated) i)=1 ∧
    (∑ i : Fin 2, actualRun cone cone discard discard product word
      (fun j => (atomState (0 : Fin 2)).weight j • correlated) i) ∈
        convexHull ℝ (NormalizedProducts cone cone discard discard product) :=
  normalized_actual_word cone cone discard discard product mass discard_faithful discard_faithful
    product_mass word correlated correlated_convex_sep (atomState (0 : Fin 2))
end ClassicalControl

end SixBirdsQGGR.Mediation.NormalizedGPTBridge

#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.base_convex
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.normalize_base
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.product_zero_of_zero_mass
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.composite_mass_properties
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.composite_faithful
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.normalized_positive_product
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.finite_normalized_witness
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.unit_cone_mem_convex
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.normalized_slice_eq_convex
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.tag_mass_left
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.tag_mass_right
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.actual_word_mass
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.normalized_actual_word
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.normalized_actual_postselection
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.discard_faithful
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.atom_base
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.product_mass
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.word_identity
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.correlated_convex_sep
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.correlated_not_product
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.correlated_mass_one
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.zero_event
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.certain_event
#print axioms SixBirdsQGGR.Mediation.NormalizedGPTBridge.ClassicalControl.lawful_classical_instance
end
