import Mathlib
import SixBirdsQGGR.Continuum.NativeMassRefinement
import SixBirdsQGGR.Continuum.NativeAntichainQuantum

/-!
Actual local common-Hilbert construction. Original milestone V2.C2.JOINT.
Actual common L2 witness for the local one-particle sampling family only.
No endpoint, convergence, positive-bucket, or compactness field is assumed.
This file deliberately does not claim original C2 completion. See HANDOFF.md.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace SixBirdsQGGR.Continuum.C2CommonHilbert
open C2MassRefinement

abbrev Four := C2BorelVolume.Four
abbrev Coord := C2EFVolumeCells.Coord
abbrev ambientFour : Measure Four := C2BorelVolume.ambientLebesgue
abbrev Bulk := Lp ℂ 2 ambientFour
/-- Countable, stage/label-specific auxiliary coordinates, independent of z. -/
abbrev Tag := Σ n : ℕ,Fine n
abbrev Aux := lp (fun _ : Tag => ℂ) 2
/-- The L2 direct sum, rather than the sup-norm product. -/
abbrev H := WithLp 2 (Bulk × Aux)

instance tag_countable : Countable Tag := by infer_instance

def bulkIn (v : Bulk) : H := WithLp.toLp 2 (v,0)
def auxIn (v : Aux) : H := WithLp.toLp 2 (0,v)
def auxiliary (n : ℕ) (e : Fine n) : H := auxIn (lp.single 2 ⟨n,e⟩ 1)

theorem bulk_inner (u v : Bulk) : inner ℂ (bulkIn u) (bulkIn v)=inner ℂ u v := by
  simp [bulkIn,WithLp.prod_inner_apply]
theorem bulk_aux_inner (u : Bulk) (v : Aux) : inner ℂ (bulkIn u) (auxIn v)=0 := by
  simp [bulkIn,auxIn,WithLp.prod_inner_apply]
theorem aux_bulk_inner (v : Aux) (u : Bulk) : inner ℂ (auxIn v) (bulkIn u)=0 := by
  simp [bulkIn,auxIn,WithLp.prod_inner_apply]
theorem auxiliary_inner (n : ℕ) (e f : Fine n) :
    inner ℂ (auxiliary n e) (auxiliary n f)=if e=f then 1 else 0 := by
  classical
  by_cases h : e=f <;>
    simp [auxiliary,auxIn,WithLp.prod_inner_apply,lp.inner_single_left,lp.single_apply,Pi.single_apply,h]

theorem bulkIn_zero : bulkIn 0=0 := rfl

theorem bulkIn_add (u v : Bulk) : bulkIn (u+v)=bulkIn u+bulkIn v := by
  change WithLp.toLp 2 (u+v,(0:Aux))=WithLp.toLp 2 (u+v,(0:Aux)+0)
  rw [zero_add]

theorem bulkIn_smul (c : ℂ) (u : Bulk) : bulkIn (c • u)=c • bulkIn u := by
  change WithLp.toLp 2 (c • u,(0:Aux))=WithLp.toLp 2 (c • u,c • (0:Aux))
  rw [smul_zero]

theorem bulkIn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Bulk) :
    bulkIn (∑ i∈s,f i)=∑ i∈s,bulkIn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,bulkIn_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,bulkIn_add,ih]

def d (y : Four) : ℝ := C2BorelVolume.densityReal y
theorem d_nonnegative (y : Four) : 0≤ d y := C2BorelVolume.densityReal_nonnegative y
theorem d_measurable : Measurable d := by unfold d C2BorelVolume.densityReal; fun_prop

/-- Unnormalized actual square-root determinant-density amplitude. -/
def ampFun (s : Set Four) : Four → ℂ := s.indicator (fun y => (Real.sqrt (d y):ℂ))
def mass (s : Set Four) : ℝ := ∫ y,s.indicator d y ∂ambientFour

theorem ampFun_measurable (s : Set Four) (hs : MeasurableSet s) : Measurable (ampFun s) := by
  exact (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp d_measurable)).indicator hs

theorem ampFun_norm_sq (s : Set Four) (y : Four) :
    ‖ampFun s y‖^2=s.indicator d y := by
  classical
  by_cases hy : y∈s
  · simp [ampFun,hy,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (d_nonnegative y),Real.mul_self_sqrt (d_nonnegative y)]
  · simp [ampFun,hy]

theorem ampFun_memLp (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) : MemLp (ampFun s) 2 ambientFour := by
  apply (memLp_two_iff_integrable_sq_norm (ampFun_measurable s hs).aestronglyMeasurable).2
  simpa only [ampFun_norm_sq] using hi

def amplitude (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) : Bulk := (ampFun_memLp s hs hi).toLp (ampFun s)

theorem amplitude_ae (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) : amplitude s hs hi=ᵐ[ambientFour]ampFun s :=
  (ampFun_memLp s hs hi).coeFn_toLp

theorem ampFun_inner (s t : Set Four) (y : Four) :
    inner ℂ (ampFun s y) (ampFun t y)=(((s∩t).indicator d y : ℝ) : ℂ) := by
  classical
  by_cases hs : y∈s <;> by_cases ht : y∈t <;>
    simp [ampFun,hs,ht,RCLike.inner_apply,←Complex.ofReal_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),←Complex.ofReal_pow,
      Real.sq_sqrt (d_nonnegative y)]

theorem amplitude_inner (s t : Set Four) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (his : Integrable (s.indicator d) ambientFour) (hit : Integrable (t.indicator d) ambientFour) :
    inner ℂ (amplitude s hs his) (amplitude t ht hit)=(mass (s∩t):ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    (∫ y,inner ℂ (amplitude s hs his y) (amplitude t ht hit y) ∂ambientFour)=
        ∫ y,(((s∩t).indicator d y : ℝ) : ℂ) ∂ambientFour := by
      apply integral_congr_ae
      filter_upwards [amplitude_ae s hs his,amplitude_ae t ht hit] with y hys hyt
      rw [hys,hyt,ampFun_inner]
    _ = (mass (s∩t):ℂ) := by rw [integral_complex_ofReal]; rfl

theorem amplitude_norm_sq (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) : ‖amplitude s hs hi‖^2=mass s := by
  rw [@norm_sq_eq_re_inner ℂ,amplitude_inner]
  simp

theorem mass_nonnegative (s : Set Four) : 0≤ mass s :=
  integral_nonneg (fun y => Set.indicator_nonneg (fun _ _ => d_nonnegative _) y)

theorem amplitude_zero_of_mass_zero (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) (h0 : mass s=0) : amplitude s hs hi=0 := by
  apply norm_eq_zero.1
  have h := amplitude_norm_sq s hs hi
  rw [h0] at h
  nlinarith [norm_nonneg (amplitude s hs hi)]

/-- Relates an actual ambient withDensity measure to the same L2 mass. -/
theorem density_measure_mass (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) (m : ℝ → ℝ) :
    (ambientBorel m).real s=mass s := by
  have hOn : IntegrableOn d s ambientFour := (integrable_indicator_iff hs).1 hi
  rw [measureReal_def,ambientBorel,MeasureTheory.withDensity_apply _ hs,
    C2BorelVolume.density_formula]
  change (∫⁻ y in s, ENNReal.ofReal (d y) ∂ambientFour).toReal=mass s
  rw [←ofReal_integral_eq_lintegral_ofReal hOn
    (ae_of_all _ d_nonnegative),ENNReal.toReal_ofReal]
  · rw [mass,integral_indicator hs]
  · exact integral_nonneg (fun _ => d_nonnegative _)

/-! Generic finite orthonormal synthesis. The source is genuinely Euclidean,
not the sup-norm function space. -/
section Synthesis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def synthesis (u : ι → K) : EuclideanSpace ℂ ι →ₗ[ℂ] K where
  toFun c := ∑ i,c i • u i
  map_add' c e := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul,Finset.smul_sum]

def synthesisIsometry (u : ι → K) (hu : Orthonormal ℂ u) : EuclideanSpace ℂ ι →ₗᵢ[ℂ] K :=
  (synthesis u).isometryOfInner (by
    intro c e
    change inner ℂ (∑ i,c i • u i) (∑ i,e i • u i)=inner ℂ c e
    rw [hu.inner_sum (fun i => c i) (fun i => e i) Finset.univ]
    simp only [PiLp.inner_apply,RCLike.inner_apply,mul_comm])

theorem synthesis_norm_sq (u : ι → K) (hu : Orthonormal ℂ u) (c : ι → ℂ) :
    ‖∑ i,c i • u i‖^2=∑ i,‖c i‖^2 := by
  have h := (synthesisIsometry u hu).norm_map (WithLp.toLp 2 c)
  change ‖∑ i,c i • u i‖=‖WithLp.toLp 2 c‖ at h
  rw [h,PiLp.norm_sq_eq_of_L2]

theorem sqrt_difference_sq_le (a b : ℝ) (ha : 0≤ a) (hb : 0≤ b) :
    (Real.sqrt a-Real.sqrt b)^2≤|a-b| := by
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  have hpa := Real.sqrt_nonneg a
  have hpb := Real.sqrt_nonneg b
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.2 hab)]
    have hroot := Real.sqrt_le_sqrt hab
    have hp := mul_nonneg hpa (sub_nonneg.2 hroot)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.2 hba)]
    have hroot := Real.sqrt_le_sqrt hba
    have hp := mul_nonneg hpb (sub_nonneg.2 hroot)
    nlinarith

theorem normalized_synthesis_norm (u : ι → K) (hu : Orthonormal ℂ u)
    (a : ι → ℝ) (ha : ∀ i,0≤ a i) (V : ℝ) (hV : 0< V) (hs : ∑ i,a i=V) :
    ‖∑ i,(Real.sqrt (a i/V):ℂ) • u i‖=1 := by
  have h := synthesis_norm_sq u hu (fun i => (Real.sqrt (a i/V):ℂ))
  have he : ∑ i,‖(Real.sqrt (a i/V):ℂ)‖^2=1 := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (ha _) hV.le)]
    rw [←Finset.sum_div,hs,div_self hV.ne']
  rw [he] at h
  nlinarith [norm_nonneg (∑ i,(Real.sqrt (a i/V):ℂ) • u i)]

theorem normalized_synthesis_distance_sq (u : ι → K) (hu : Orthonormal ℂ u)
    (a b : ι → ℝ) (ha : ∀ i,0≤ a i) (hb : ∀ i,0≤ b i)
    (V : ℝ) (hV : 0< V) :
    ‖(∑ i,(Real.sqrt (b i/V):ℂ) • u i)-
      (∑ i,(Real.sqrt (a i/V):ℂ) • u i)‖^2≤(∑ i,|b i-a i|)/V := by
  rw [←Finset.sum_sub_distrib]
  simp_rw [←sub_smul]
  rw [synthesis_norm_sq u hu]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have h := sqrt_difference_sq_le (b i/V) (a i/V)
    (div_nonneg (hb i) hV.le) (div_nonneg (ha i) hV.le)
  simpa [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ←sub_div,abs_div,abs_of_pos hV] using h
end Synthesis

/-! The actual canonical quantizer buckets, including empty anchor buckets. -/

def sectorCell (z : D3CountingMatter.Parameter) (i : Fin 2) : Set Four :=
  productCell (D3CountingMatter.atomMass z i) (labelOffset i)
def support (z : D3CountingMatter.Parameter) : Set Four := sectorCell z 0∪sectorCell z 1
def bucket (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : Set Four :=
  match e.2 with
  | none => ∅
  | some g => sectorCell z e.1∩
      (fun y => quantize (D3CountingMatter.atomMass z e.1) (labelOffset e.1) n
        (C2BorelVolume.pack y)) ⁻¹' {g}

theorem sectorCell_measurable (z : D3CountingMatter.Parameter) (i : Fin 2) :
    MeasurableSet (sectorCell z i) := by unfold sectorCell productCell; measurability
theorem bucket_measurable (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) :
    MeasurableSet (bucket z n e) := by
  rcases e with ⟨i,_|g⟩
  · exact MeasurableSet.empty
  · exact (sectorCell_measurable z i).inter
      (((quantize_measurable _ _ n).comp C2BorelVolume.pack_measurable)
        (measurableSet_singleton g))

theorem sectorCell_integrable (z : D3CountingMatter.Parameter) (i : Fin 2) :
    IntegrableOn d (sectorCell z i) ambientFour := by
  simpa only [d,sectorCell,IntegrableOn,raw_is_open_cell_restriction] using
    cell_density_integrable (D3CountingMatter.atomMass z i) (labelOffset i)

theorem bucket_subset_sector (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) :
    bucket z n e⊆sectorCell z e.1 := by
  rcases e with ⟨i,t⟩
  cases t <;> simp [bucket]

theorem bucket_integrable (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) :
    Integrable ((bucket z n e).indicator d) ambientFour :=
  (integrable_indicator_iff (bucket_measurable z n e)).2
    ((sectorCell_integrable z e.1).mono_set (bucket_subset_sector z n e))

theorem sectorCell_disjoint (z : D3CountingMatter.Parameter) :
    Disjoint (sectorCell z 0) (sectorCell z 1) := by
  apply Set.disjoint_left.2
  intro y h0 h1
  have hp0 := h0.2.2.2.2
  have hp1 := h1.2.2.2.1
  norm_num [sectorCell,productCell,labelOffset] at hp0 hp1
  linarith

theorem bucket_disjoint (z : D3CountingMatter.Parameter) (n : ℕ) :
    Pairwise (fun e f => Disjoint (bucket z n e) (bucket z n f)) := by
  intro ⟨i,e⟩ ⟨j,f⟩ hne
  cases e with
  | none => simp [bucket]
  | some g =>
    cases f with
    | none => simp [bucket]
    | some h =>
      apply Set.disjoint_left.2
      intro y hy hz
      by_cases hij : i=j
      · subst j
        have hgh : g=h := hy.2.symm.trans hz.2
        exact hne (by simpa [hgh])
      · have hsector : Disjoint (sectorCell z i) (sectorCell z j) := by
          fin_cases i <;> fin_cases j <;> simp_all [sectorCell_disjoint,disjoint_comm]
        exact Set.disjoint_left.1 hsector hy.1 hz.1

theorem bucket_cover (z : D3CountingMatter.Parameter) (n : ℕ) :
    (⋃ e : Fine n,bucket z n e)=support z := by
  ext y
  constructor
  · intro hy
    rcases Set.mem_iUnion.1 hy with ⟨⟨i,e⟩,he⟩
    have hc := bucket_subset_sector z n (i,e) he
    fin_cases i
    · exact Or.inl hc
    · exact Or.inr hc
  · intro hy
    rcases hy with hy|hy
    · refine Set.mem_iUnion.2 ⟨(0,some (quantize (D3CountingMatter.atomMass z 0)
        (labelOffset 0) n (C2BorelVolume.pack y))),?_⟩
      exact ⟨hy,rfl⟩
    · refine Set.mem_iUnion.2 ⟨(1,some (quantize (D3CountingMatter.atomMass z 1)
        (labelOffset 1) n (C2BorelVolume.pack y))),?_⟩
      exact ⟨hy,rfl⟩

def A (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : ℝ := mass (bucket z n e)
def bucketAmplitude (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : Bulk :=
  amplitude (bucket z n e) (bucket_measurable z n e) (bucket_integrable z n e)

theorem A_nonnegative (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : 0≤ A z n e :=
  mass_nonnegative _
theorem A_anchor (z : D3CountingMatter.Parameter) (n : ℕ) (i : Fin 2) : A z n (i,none)=0 := by
  simp [A,bucket,mass]

theorem A_actual_bucket_mass (m : ℝ → ℝ) (z : D3CountingMatter.Parameter)
    (n : ℕ) (i : Fin 2) (g : Grid n) :
    A z n (i,some g)=
      (cellMeasure m (D3CountingMatter.atomMass z i) (labelOffset i)).real
        ((quantize (D3CountingMatter.atomMass z i) (labelOffset i) n) ⁻¹' {g}) := by
  have hQ := (quantize_measurable (D3CountingMatter.atomMass z i) (labelOffset i) n)
    (measurableSet_singleton g)
  rw [measureReal_def,cellMeasure,Measure.map_apply C2BorelVolume.pack_measurable hQ,
    cellBorel_is_restriction,Measure.restrict_apply
      (C2BorelVolume.pack_measurable hQ)]
  rw [show (C2BorelVolume.pack ⁻¹' (quantize (D3CountingMatter.atomMass z i)
      (labelOffset i) n ⁻¹' {g}))∩productCell (D3CountingMatter.atomMass z i) (labelOffset i)=
      bucket z n (i,some g) by ext y; simp [bucket,sectorCell,and_comm]]
  exact (density_measure_mass _ (bucket_measurable z n (i,some g))
    (bucket_integrable z n (i,some g)) m).symm

theorem A_sector_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) :
    ∑ g : Grid n,A z n (i,some g)=D3CountingMatter.atomMass z i := by
  let μ := (cellMeasure m (D3CountingMatter.atomMass z i) (labelOffset i)).map
    (quantize (D3CountingMatter.atomMass z i) (labelOffset i) n)
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have he (g : Grid n) : A z n (i,some g)=μ.real {g} := by
    rw [A_actual_bucket_mass m]
    simp [μ,measureReal_def,Measure.map_apply (quantize_measurable _ _ n)]
  simp_rw [he]
  have hs := sum_measureReal_singleton (μ:=μ) (Finset.univ : Finset (Grid n))
  simpa [μ,measureReal_def,Measure.map_apply (quantize_measurable _ _ n),
    cellMeasure_total m (chart_mass hz i),ENNReal.toReal_ofReal (chart_mass hz i).1.le] using hs

theorem A_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : ∑ e : Fine n,A z n e=D3CountingMatter.volume z := by
  simp only [Fintype.sum_prod_type,Fintype.sum_option,A_anchor,zero_add]
  simp_rw [A_sector_sum m hz n]
  simp [Fin.sum_univ_two,D3CountingMatter.atomMass,D3CountingMatter.volume_eq]

/-! An actual hybrid orthonormal family, including zero buckets and anchors. -/

def basis (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : H :=
  if 0< A z n e then bulkIn (((Real.sqrt (A z n e):ℂ))⁻¹ • bucketAmplitude z n e)
  else auxiliary n e

theorem bucketAmplitude_norm_sq (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) :
    ‖bucketAmplitude z n e‖^2=A z n e := amplitude_norm_sq _ _ _

theorem bucketAmplitude_inner_ne (z : D3CountingMatter.Parameter) (n : ℕ)
    (e f : Fine n) (hef : e≠f) : inner ℂ (bucketAmplitude z n e) (bucketAmplitude z n f)=0 := by
  rw [bucketAmplitude,bucketAmplitude,amplitude_inner,
    Set.disjoint_iff_inter_eq_empty.1 (bucket_disjoint z n hef)]
  simp [mass]

theorem basis_orthonormal (z : D3CountingMatter.Parameter) (n : ℕ) :
    Orthonormal ℂ (basis z n) := by
  classical
  rw [orthonormal_iff_ite]
  intro e f
  by_cases hef : e=f
  · subst f
    by_cases he : 0< A z n e
    · have hinner : inner ℂ (bucketAmplitude z n e) (bucketAmplitude z n e)=(A z n e:ℂ) := by
        simp only [bucketAmplitude,amplitude_inner,Set.inter_self,A]
      rw [basis,if_pos he,bulk_inner,inner_smul_left,inner_smul_right,hinner]
      have hs := Real.sq_sqrt he.le
      have hne : (Real.sqrt (A z n e):ℂ)≠0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.2 he)
      have hconj : (starRingEnd ℂ) (Real.sqrt (A z n e):ℂ)=(Real.sqrt (A z n e):ℂ) := by
        exact Complex.conj_ofReal _
      simp only [map_inv₀,hconj,if_pos rfl,ite_true]
      rw [show (A z n e:ℂ)=(Real.sqrt (A z n e):ℂ)^2 by exact_mod_cast hs.symm]
      rw [pow_two,←mul_assoc ((Real.sqrt (A z n e):ℂ)⁻¹)
        (Real.sqrt (A z n e):ℂ) (Real.sqrt (A z n e):ℂ),
        inv_mul_cancel₀ hne,one_mul,inv_mul_cancel₀ hne]
      all_goals simp only [ite_true]
    · simp only [basis,if_neg he,auxiliary_inner,if_pos rfl]
  · by_cases he : 0< A z n e <;> by_cases hf : 0< A z n f
    · simp only [basis,if_pos he,if_pos hf,if_neg hef,bulk_inner,
        inner_smul_left,inner_smul_right,bucketAmplitude_inner_ne z n e f hef,mul_zero]
    · simp only [basis,if_pos he,if_neg hf,if_neg hef,auxiliary,bulk_aux_inner]
    · simp only [basis,if_neg he,if_pos hf,if_neg hef,auxiliary,aux_bulk_inner]
    · simp only [basis,if_neg he,if_neg hf,auxiliary_inner,if_neg hef]

def stageIsometry (z : D3CountingMatter.Parameter) (n : ℕ) :
    EuclideanSpace ℂ (Fine n) →ₗᵢ[ℂ] H := synthesisIsometry (basis z n) (basis_orthonormal z n)

/-- This is exactly the canonical refinedKet, passed through the earned isometry. -/
def embeddedPsi (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) : H :=
  stageIsometry z n (WithLp.toLp 2 (refinedKet m z n))

theorem embeddedPsi_expansion (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) :
    embeddedPsi m z n=∑ e,(Real.sqrt (rawWeight m z n e/D3CountingMatter.volume z):ℂ) • basis z n e := rfl

theorem embeddedPsi_normalized (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : ‖embeddedPsi m z n‖=1 := by
  rw [embeddedPsi_expansion]
  exact normalized_synthesis_norm _ (basis_orthonormal z n) _
    (fun e => measureReal_nonneg) _ (volume_positive hz) (rawWeight_sum m hz n)

def supportMeasurable (z : D3CountingMatter.Parameter) : MeasurableSet (support z) :=
  (sectorCell_measurable z 0).union (sectorCell_measurable z 1)
def supportIntegrable (z : D3CountingMatter.Parameter) : Integrable ((support z).indicator d) ambientFour :=
  (integrable_indicator_iff (supportMeasurable z)).2
    ((sectorCell_integrable z 0).union (sectorCell_integrable z 1))
def rawTarget (z : D3CountingMatter.Parameter) : Bulk :=
  amplitude (support z) (supportMeasurable z) (supportIntegrable z)
/-- The target is an actual, stage-independent ambient L2 vector. -/
def Xi (z : D3CountingMatter.Parameter) : H :=
  bulkIn ((Real.sqrt (D3CountingMatter.volume z):ℂ)⁻¹ • rawTarget z)

theorem Xi_actual_function (z : D3CountingMatter.Parameter) :
    rawTarget z=ᵐ[ambientFour](support z).indicator (fun y => (Real.sqrt (d y):ℂ)) :=
  amplitude_ae _ _ _

/-- Finite sums commute with the actual Lp realization; proof by finite addition. -/
theorem amplitude_finite_sum_ae (z : D3CountingMatter.Parameter) (n : ℕ) :
    ((∑ e : Fine n,bucketAmplitude z n e : Bulk) : Four → ℂ)=ᵐ[ambientFour]
      (fun y => ∑ e : Fine n,ampFun (bucket z n e) y) := by
  classical
  have h (s : Finset (Fine n)) : ((∑ e∈s,bucketAmplitude z n e : Bulk) : Four → ℂ)=ᵐ[ambientFour]
      (fun y => ∑ e∈s,ampFun (bucket z n e) y) := by
    induction s using Finset.induction_on with
    | empty => exact Lp.coeFn_zero ℂ 2 ambientFour
    | @insert e s hes ih =>
      have hl : (∑ a∈insert e s,bucketAmplitude z n a : Bulk) =
          bucketAmplitude z n e + ∑ a∈s,bucketAmplitude z n a :=
        Finset.sum_insert hes
      have hr : (fun y => ∑ a∈insert e s,ampFun (bucket z n a) y) =
          (fun y => ampFun (bucket z n e) y + ∑ a∈s,ampFun (bucket z n a) y) := by
        funext y
        exact Finset.sum_insert hes
      rw [hl,hr]
      exact (Lp.coeFn_add _ _).trans
        ((amplitude_ae _ _ _).add ih)
  exact h Finset.univ

theorem amplitude_partition_pointwise (z : D3CountingMatter.Parameter) (n : ℕ) (y : Four) :
    (∑ e : Fine n,ampFun (bucket z n e) y)=ampFun (support z) y := by
  classical
  by_cases hy : y∈support z
  · have hmem : y∈⋃ e : Fine n,bucket z n e := by rw [bucket_cover]; exact hy
    rcases Set.mem_iUnion.1 hmem with ⟨e,he⟩
    rw [Finset.sum_eq_single e]
    · simp [ampFun,he,hy]
    · intro f _ hfe
      have hf : y∉bucket z n f := by
        intro hf
        exact Set.disjoint_left.1 (bucket_disjoint z n hfe) hf he
      simp [ampFun,hf]
    · simp
  · have hn (e : Fine n) : y∉bucket z n e := by
      intro he
      apply hy
      rw [←bucket_cover z n]
      exact Set.mem_iUnion.2 ⟨e,he⟩
    simp [ampFun,hy,hn]

theorem rawTarget_partition (z : D3CountingMatter.Parameter) (n : ℕ) :
    rawTarget z=∑ e : Fine n,bucketAmplitude z n e := by
  apply Lp.ext
  exact (Xi_actual_function z).trans
    (((amplitude_finite_sum_ae z n).trans
      (ae_of_all _ (amplitude_partition_pointwise z n))).symm)

theorem target_basis_coefficient (z : D3CountingMatter.Parameter) (n : ℕ)
    (e : Fine n) :
    (Real.sqrt (A z n e):ℂ) • basis z n e=bulkIn (bucketAmplitude z n e) := by
  by_cases he : 0 < A z n e
  · have hne : (Real.sqrt (A z n e):ℂ)≠0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.2 he)
    rw [basis,if_pos he,←bulkIn_smul,smul_smul,mul_inv_cancel₀ hne,one_smul]
  · have h0 : A z n e=0 := le_antisymm (le_of_not_gt he) (A_nonnegative z n e)
    have hf : bucketAmplitude z n e=0 := amplitude_zero_of_mass_zero _ _ _ h0
    simp only [basis,if_neg he,h0,Real.sqrt_zero,Complex.ofReal_zero,
      zero_smul,hf,bulkIn_zero]

theorem Xi_expansion {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (n : ℕ) : Xi z=∑ e : Fine n,(Real.sqrt (A z n e/D3CountingMatter.volume z):ℂ) • basis z n e := by
  have hV := volume_positive hz
  have hs (e : Fine n) : Real.sqrt (A z n e/D3CountingMatter.volume z)=
      Real.sqrt (A z n e)/Real.sqrt (D3CountingMatter.volume z) :=
    Real.sqrt_div (A_nonnegative z n e) _
  simp_rw [hs,Complex.ofReal_div,div_eq_mul_inv]
  rw [Xi,rawTarget_partition z n]
  simp_rw [mul_comm _ ((Real.sqrt (D3CountingMatter.volume z):ℂ)⁻¹),mul_smul,
    target_basis_coefficient]
  simp only [←bulkIn_smul,←bulkIn_finset_sum,Finset.smul_sum]

theorem Xi_normalized_at_stage (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : ‖Xi z‖=1 := by
  rw [Xi_expansion hz n]
  exact normalized_synthesis_norm _ (basis_orthonormal z n) _
    (A_nonnegative z n) _ (volume_positive hz) (A_sum m hz n)

theorem Xi_normalized (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) : ‖Xi z‖=1 :=
  Xi_normalized_at_stage m hz 0

/-! The exact canonical mixture, and its fully charged Hellinger estimate. -/

theorem rawWeight_local (m : ℝ → ℝ) (z : D3CountingMatter.Parameter)
    (n : ℕ) (i : Fin 2) (t : Local n) :
    rawWeight m z n (i,t)=
      (localMeasure m (D3CountingMatter.atomMass z i) (labelOffset i) n).real {t} := by
  have hp (i j : Fin 2) (t : Local n) :
      (fun e : Local n => (i,e)) ⁻¹' ({(j,t)} : Set (Fine n))=
        if i=j then {t} else ∅ := by ext e; simp
  unfold rawWeight fineMeasure
  rw [measureReal_add_apply,
    map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _),
    map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  rw [hp,hp]
  have h01 : (0:Fin 2)≠1 := by decide
  have h10 := Ne.symm h01
  fin_cases i <;> simp [h01,h10,D3CountingMatter.atomMass,labelOffset]

theorem uniformGrid_singleton_real (n : ℕ) (g : Grid n) :
    (uniformGrid n).real {g}=1/(N n:ℝ)^4 := by
  rw [measureReal_def,uniformGrid,
    (PMF.uniformOfFintype (Grid n)).toMeasure_apply_singleton g (measurableSet_singleton g)]
  simp [PMF.uniformOfFintype_apply,grid_card,ENNReal.toReal_inv]

theorem rawWeight_anchor (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) :
    rawWeight m z n (i,none)=D3CountingMatter.atomMass z i/(N n:ℝ) := by
  rw [rawWeight_local,measureReal_def,local_anchor_mass,
    ENNReal.toReal_ofReal (div_nonneg (chart_mass hz i).1.le (N_real_positive n).le)]

theorem rawWeight_grid (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) (g : Grid n) :
    rawWeight m z n (i,some g)=
      (1-2/(N n:ℝ))*A z n (i,some g)+D3CountingMatter.atomMass z i/(N n:ℝ)^5 := by
  have hN := N_real_positive n
  have hN4 : (4:ℝ)≤(N n:ℝ) := by exact_mod_cast N_bound n
  have hc : 0≤1-2/(N n:ℝ) := by
    apply sub_nonneg.2
    apply (div_le_one hN).2
    linarith
  have hd := div_nonneg (chart_mass hz i).1.le hN.le
  have hp : (some : Grid n → Local n) ⁻¹' {some g}={g} := by ext j; simp
  have hq : (fun x => some (quantize (D3CountingMatter.atomMass z i)
      (labelOffset i) n x)) ⁻¹' {some g}=
      quantize (D3CountingMatter.atomMass z i) (labelOffset i) n ⁻¹' {g} := by
    ext x; simp
  haveI := (quantizedLocal m (D3CountingMatter.atomMass z i) (labelOffset i) n).smul_finite
    (c:=ENNReal.ofReal (1-2/(N n:ℝ))) ENNReal.ofReal_ne_top
  haveI := (Measure.dirac (none:Local n)).smul_finite
    (c:=ENNReal.ofReal (D3CountingMatter.atomMass z i/(N n:ℝ))) ENNReal.ofReal_ne_top
  haveI := (uniformLocal n).smul_finite
    (c:=ENNReal.ofReal (D3CountingMatter.atomMass z i/(N n:ℝ))) ENNReal.ofReal_ne_top
  have hdir : (Measure.dirac (none:Local n)).real ({some g}:Set (Local n))=0 := by
    simp [measureReal_def]
  rw [rawWeight_local]
  unfold localMeasure
  rw [measureReal_add_apply,measureReal_add_apply]
  simp only [measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hd]
  simp only [quantizedLocal,uniformLocal,
    map_measureReal_apply (option_quantizer_measurable _ _ n) (measurableSet_singleton _),
    map_measureReal_apply (measurable_of_finite some) (measurableSet_singleton _),hp,hq,hdir,
    mul_zero,add_zero]
  rw [←A_actual_bucket_mass m z n i g,uniformGrid_singleton_real]
  field_simp [hN.ne']
  <;> ring

theorem grid_weight_difference (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) (g : Grid n) :
    |rawWeight m z n (i,some g)-A z n (i,some g)|≤
      2/(N n:ℝ)*A z n (i,some g)+D3CountingMatter.atomMass z i/(N n:ℝ)^5 := by
  rw [rawWeight_grid m hz]
  have hA := A_nonnegative z n (i,some g)
  have hN := N_real_positive n
  have hw := (chart_mass hz i).1
  calc
    |(1-2/(N n:ℝ))*A z n (i,some g)+D3CountingMatter.atomMass z i/(N n:ℝ)^5-
        A z n (i,some g)|=
      |-(2/(N n:ℝ)*A z n (i,some g))+D3CountingMatter.atomMass z i/(N n:ℝ)^5| := by ring_nf
    _ ≤ |-(2/(N n:ℝ)*A z n (i,some g))|+
        |D3CountingMatter.atomMass z i/(N n:ℝ)^5| := abs_add_le _ _
    _ = _ := by rw [abs_neg,abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) hN.le) hA),
      abs_of_nonneg (div_nonneg hw.le (pow_nonneg hN.le 5))]

theorem grid_weight_difference_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    (∑ i : Fin 2,∑ g : Grid n,|rawWeight m z n (i,some g)-A z n (i,some g)|)≤
      3*D3CountingMatter.volume z/(N n:ℝ) := by
  calc
    _ ≤ ∑ i : Fin 2,∑ g : Grid n,
        (2/(N n:ℝ)*A z n (i,some g)+D3CountingMatter.atomMass z i/(N n:ℝ)^5) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun g _ => grid_weight_difference m hz n i g)
    _ = 3*D3CountingMatter.volume z/(N n:ℝ) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,grid_card,nsmul_eq_mul]
      simp_rw [A_sector_sum m hz n]
      simp [Fin.sum_univ_two,D3CountingMatter.atomMass,D3CountingMatter.volume_eq]
      push_cast
      field_simp [(N_real_positive n).ne']
      <;> ring

theorem anchor_weight_difference_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    (∑ i : Fin 2,|rawWeight m z n (i,none)-A z n (i,none)|)=
      D3CountingMatter.volume z/(N n:ℝ) := by
  simp only [A_anchor,sub_zero]
  simp_rw [rawWeight_anchor m hz n]
  simp_rw [abs_of_nonneg (div_nonneg (chart_mass hz _).1.le (N_real_positive n).le)]
  simp [Fin.sum_univ_two,D3CountingMatter.atomMass,D3CountingMatter.volume_eq,add_div]

theorem full_weight_difference_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    (∑ e : Fine n,|rawWeight m z n e-A z n e|)≤4*D3CountingMatter.volume z/(N n:ℝ) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_option]
  rw [Finset.sum_add_distrib,anchor_weight_difference_sum m hz n]
  calc
    _ ≤ D3CountingMatter.volume z/(N n:ℝ)+3*D3CountingMatter.volume z/(N n:ℝ) :=
      add_le_add le_rfl (grid_weight_difference_sum m hz n)
    _ = _ := by ring

/-- The positive common-witness estimate, uniformly over the entire old chart.
The volume cancels algebraically; no lower-volume cutoff is used. -/
theorem common_witness_distance_sq (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    ‖embeddedPsi m z n-Xi z‖^2≤4/(N n:ℝ) := by
  rw [embeddedPsi_expansion,Xi_expansion hz n]
  have he := normalized_synthesis_distance_sq (basis z n) (basis_orthonormal z n)
    (A z n) (rawWeight m z n) (A_nonnegative z n)
    (fun _ => measureReal_nonneg) (D3CountingMatter.volume z) (volume_positive hz)
  refine he.trans ?_
  calc
    (∑ e,|rawWeight m z n e-A z n e|)/D3CountingMatter.volume z≤
        (4*D3CountingMatter.volume z/(N n:ℝ))/D3CountingMatter.volume z :=
      div_le_div_of_nonneg_right (full_weight_difference_sum m hz n) (volume_positive hz).le
    _ = 4/(N n:ℝ) := by field_simp [(volume_positive hz).ne'] <;> ring

theorem common_witness_distance (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    ‖embeddedPsi m z n-Xi z‖≤2/Real.sqrt (N n:ℝ) := by
  have h := common_witness_distance_sq m hz n
  have hs := Real.sq_sqrt (N_real_positive n).le
  have hpos := Real.sqrt_pos.2 (N_real_positive n)
  have he : (2/Real.sqrt (N n:ℝ))^2=4/(N n:ℝ) := by
    rw [div_pow,hs]
    norm_num
  have hnonneg : 0≤2/Real.sqrt (N n:ℝ) := by positivity
  nlinarith [norm_nonneg (embeddedPsi m z n-Xi z)]

section OperatorReadouts
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Valid for every bounded operator, without a selfadjointness restriction. -/
theorem operator_expectation_difference (T : K →L[ℂ] K) (u v : K)
    (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖inner ℂ u (T u)-inner ℂ v (T v)‖≤2*‖T‖*‖u-v‖ := by
  have he : inner ℂ u (T u)-inner ℂ v (T v)=
      inner ℂ (u-v) (T u)+inner ℂ v (T (u-v)) := by
    simp only [inner_sub_left,inner_sub_right,map_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℂ (u-v) (T u)‖+‖inner ℂ v (T (u-v))‖ := norm_add_le _ _
    _ ≤ ‖u-v‖*‖T u‖+‖v‖*‖T (u-v)‖ := add_le_add
      (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖u-v‖*(‖T‖*‖u‖)+‖v‖*(‖T‖*‖u-v‖) := add_le_add
      (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (T.le_opNorm (u-v)) (norm_nonneg _))
    _ = 2*‖T‖*‖u-v‖ := by rw [hu,hv] <;> ring

end OperatorReadouts

theorem all_bounded_operator_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (T : H →L[ℂ] H) :
    ‖inner ℂ (embeddedPsi m z n) (T (embeddedPsi m z n))-
      inner ℂ (Xi z) (T (Xi z))‖≤4*‖T‖/Real.sqrt (N n:ℝ) := by
  calc
    _ ≤ 2*‖T‖*‖embeddedPsi m z n-Xi z‖ :=
      operator_expectation_difference T _ _ (embeddedPsi_normalized m hz n) (Xi_normalized m hz)
    _ ≤ 2*‖T‖*(2/Real.sqrt (N n:ℝ)) :=
      mul_le_mul_of_nonneg_left (common_witness_distance m hz n) (by positivity)
    _ = _ := by ring

theorem uniform_common_witness_return (m : ℝ → ℝ) :
    ∀ ε>0,∃ n₀ : ℕ,∀ n≥ n₀,∀ z : D3CountingMatter.Parameter,
      D3CountingMatter.chart z → ‖embeddedPsi m z n-Xi z‖<ε := by
  intro ε hε
  have hlim : Tendsto (fun n => 4/(N n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 2).2
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
    convert h using 1
    ext n
    simp only [N,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have hn2 : (n:ℝ)+2≠0 := by positivity
    field_simp [hn2] <;> ring
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨n₀,?_⟩
  intro n hnn z hz
  have hsq := (common_witness_distance_sq m hz n).trans_lt (hn n hnn)
  nlinarith [norm_nonneg (embeddedPsi m z n-Xi z)]

/-! Concrete bounded bulk multiplication, with zero action on the auxiliary
summand. This operator is independent of stage. Auxiliary mass is fully charged
by the common-witness norm estimate; it is not silently identified with bulk. -/
section Multiplication
variable (f : Four → ℂ) (hf : Measurable f) (hbound : ∀ y,‖f y‖≤1)
include hf hbound

theorem mul_memLp (u : Bulk) : MemLp (fun y => f y*u y) 2 ambientFour := by
  apply (Lp.memLp u).of_le_mul (c:=1)
    (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
  exact ae_of_all _ (fun y => by
    change ‖f y*u y‖≤1*‖u y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _))

def bulkMulValue (u : Bulk) : Bulk := (mul_memLp f hf hbound u).toLp (fun y => f y*u y)
theorem bulkMulValue_ae (u : Bulk) : bulkMulValue f hf hbound u=ᵐ[ambientFour](fun y => f y*u y) :=
  (mul_memLp f hf hbound u).coeFn_toLp

def bulkMulLinear : Bulk →ₗ[ℂ] Bulk where
  toFun := bulkMulValue f hf hbound
  map_add' u v := by
    apply Lp.ext
    filter_upwards [bulkMulValue_ae f hf hbound (u+v),
      Lp.coeFn_add u v,Lp.coeFn_add (bulkMulValue f hf hbound u) (bulkMulValue f hf hbound v),
      bulkMulValue_ae f hf hbound u,bulkMulValue_ae f hf hbound v] with y h1 h2 h3 h4 h5
    simp only [h1,h2,h3,Pi.add_apply,h4,h5]
    ring
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [bulkMulValue_ae f hf hbound (c•u),Lp.coeFn_smul c u,
      Lp.coeFn_smul c (bulkMulValue f hf hbound u),bulkMulValue_ae f hf hbound u]
      with y h1 h2 h3 h4
    change (bulkMulValue f hf hbound (c • u) : Bulk) y=
      (c • bulkMulValue f hf hbound u : Bulk) y
    simp only [h1,h2,h3,h4,Pi.smul_apply,smul_eq_mul]
    ring

theorem bulkMulValue_norm (u : Bulk) : ‖bulkMulValue f hf hbound u‖≤‖u‖ := by
  apply (show ‖bulkMulValue f hf hbound u‖≤1*‖u‖ from ?_).trans_eq (one_mul _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bulkMulValue_ae f hf hbound u] with y hy
  rw [hy,norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _)

def bulkMul : Bulk →L[ℂ] Bulk :=
  (bulkMulLinear f hf hbound).mkContinuous 1 (by
    intro u
    simpa using bulkMulValue_norm f hf hbound u)

def multiplicationLinear : H →ₗ[ℂ] H where
  toFun u := bulkIn (bulkMul f hf hbound u.fst)
  map_add' u v := by
    change bulkIn (bulkMul f hf hbound (u.fst+v.fst))=
      bulkIn (bulkMul f hf hbound u.fst)+bulkIn (bulkMul f hf hbound v.fst)
    rw [map_add,bulkIn_add]
  map_smul' c u := by
    change bulkIn (bulkMul f hf hbound (c • u.fst))=
      c • bulkIn (bulkMul f hf hbound u.fst)
    rw [map_smul,bulkIn_smul]

theorem multiplication_norm (u : H) : ‖multiplicationLinear f hf hbound u‖≤‖u‖ := by
  change ‖bulkIn (bulkMul f hf hbound u.fst)‖≤‖u‖
  rw [bulkIn,WithLp.norm_toLp_fst]
  exact (bulkMulValue_norm f hf hbound u.fst).trans (WithLp.norm_fst_le (α:=Bulk) (β:=Aux) (p:=2) u)

def multiplication : H →L[ℂ] H :=
  (multiplicationLinear f hf hbound).mkContinuous 1 (by
    intro u
    simpa using multiplication_norm f hf hbound u)

theorem multiplication_opNorm : ‖multiplication f hf hbound‖≤1 :=
  (multiplication f hf hbound).opNorm_le_bound (by norm_num)
    (fun u => by simpa using multiplication_norm f hf hbound u)

theorem amplitude_multiplication (s : Set Four) (hs : MeasurableSet s)
    (hi : Integrable (s.indicator d) ambientFour) :
    inner ℂ (amplitude s hs hi) (bulkMul f hf hbound (amplitude s hs hi))=
      ∫ y,s.indicator (fun y => (d y:ℂ)*f y) y ∂ambientFour := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [amplitude_ae s hs hi,bulkMulValue_ae f hf hbound (amplitude s hs hi)]
    with y h1 h2
  change inner ℂ (amplitude s hs hi y) (bulkMulValue f hf hbound (amplitude s hs hi) y)=_
  rw [h2,h1]
  by_cases hy : y∈s
  · simp [ampFun,hy,RCLike.inner_apply,←Complex.ofReal_mul,
      Real.mul_self_sqrt (d_nonnegative y),mul_comm,mul_left_comm,mul_assoc]
  · simp [ampFun,hy]

end Multiplication

def positionFunction (f : Coord → ℝ) (y : Four) : ℂ := (f (C2BorelVolume.pack y):ℂ)
theorem position_measurable {f : Coord → ℝ} (hf : Continuous f) :
    Measurable (positionFunction f) :=
  Complex.measurable_ofReal.comp (hf.measurable.comp C2BorelVolume.pack_measurable)
theorem position_bounded {L : ℝ} {f : Coord → ℝ} (hf : Test L f) :
    ∀ y,‖positionFunction f y‖≤1 := by
  intro y
  simpa [positionFunction,Complex.norm_real,Real.norm_eq_abs] using hf.2.1 (C2BorelVolume.pack y)

def positionOperator {L : ℝ} {f : Coord → ℝ} (hf : Test L f) : H →L[ℂ] H :=
  multiplication (positionFunction f) (position_measurable hf.1) (position_bounded hf)

theorem target_position_density {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) {L : ℝ} {f : Coord → ℝ} (hf : Test L f) :
    inner ℂ (Xi z) (positionOperator hf (Xi z))=
      (((∫ y,(support z).indicator (fun y => d y*f (C2BorelVolume.pack y)) y ∂ambientFour)/
        D3CountingMatter.volume z : ℝ) : ℂ) := by
  have hV := volume_positive hz
  have hq := Real.sq_sqrt hV.le
  have hqne : (Real.sqrt (D3CountingMatter.volume z):ℂ)≠0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 hV)
  change inner ℂ (bulkIn ((Real.sqrt (D3CountingMatter.volume z):ℂ)⁻¹ • rawTarget z))
    (bulkIn (bulkMul (positionFunction f) (position_measurable hf.1) (position_bounded hf)
      ((Real.sqrt (D3CountingMatter.volume z):ℂ)⁻¹ • rawTarget z)))=_
  rw [bulk_inner,map_smul,inner_smul_left,inner_smul_right]
  rw [rawTarget,amplitude_multiplication]
  have he : (fun y => (support z).indicator (fun y => (d y:ℂ)*positionFunction f y) y)=
      (fun y => (((support z).indicator (fun y => d y*f (C2BorelVolume.pack y)) y : ℝ) : ℂ)) := by
    funext y
    by_cases hy : y∈support z <;> simp [hy,positionFunction]
  rw [he,integral_complex_ofReal]
  simp only [map_inv₀,Complex.conj_ofReal,Complex.ofReal_div]
  have hqc : (Real.sqrt (D3CountingMatter.volume z):ℂ)^2=(D3CountingMatter.volume z:ℂ) := by
    exact_mod_cast hq
  rw [←hqc]
  field_simp
  <;> ring

theorem cell_position_density (m : ℝ → ℝ) (w a : ℝ)
    {f : Coord → ℝ} (hf : Continuous f) :
    (∫ x,f x ∂cellMeasure m w a)=
      ∫ y in productCell w a,d y*f (C2BorelVolume.pack y) ∂ambientFour := by
  rw [cellMeasure,integral_map_of_stronglyMeasurable C2BorelVolume.pack_measurable
    hf.stronglyMeasurable]
  rw [cellBorel,integral_withDensity_eq_integral_toReal_smul
    (C2BorelVolume.density_measurable m)
      (ae_of_all _ (fun y => by rw [C2BorelVolume.density_formula]; exact ENNReal.ofReal_lt_top))]
  simp only [C2BorelVolume.density_toReal,smul_eq_mul,raw_is_open_cell_restriction,d]

theorem target_position_actual_measure (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) {L : ℝ} {f : Coord → ℝ} (hf : Test L f) :
    inner ℂ (Xi z) (positionOperator hf (Xi z))=
      (((∫ x,f x ∂targetMeasure m z)/D3CountingMatter.volume z : ℝ) : ℂ) := by
  rw [target_position_density hz hf]
  congr 1
  congr 1
  rw [targetMeasure,integral_add_measure
    (test_integrable hf _) (test_integrable hf _)]
  rw [cell_position_density m z.1 (-1) hf.1,cell_position_density m (2*z.2) 0 hf.1]
  rw [integral_indicator (supportMeasurable z)]
  have hcell0 : sectorCell z 0=productCell z.1 (-1) := by
    simp [sectorCell,D3CountingMatter.atomMass,labelOffset]
  have hcell1 : sectorCell z 1=productCell (2*z.2) 0 := by
    simp [sectorCell,D3CountingMatter.atomMass,labelOffset]
  have hi0 : IntegrableOn (fun y => d y*f (C2BorelVolume.pack y)) (sectorCell z 0) ambientFour :=
    (sectorCell_integrable z 0).mul_bdd
      (hf.1.comp C2BorelVolume.pack_continuous).aestronglyMeasurable
      (ae_of_all _ (fun y => by simpa [Real.norm_eq_abs] using hf.2.1 (C2BorelVolume.pack y)))
  have hi1 : IntegrableOn (fun y => d y*f (C2BorelVolume.pack y)) (sectorCell z 1) ambientFour :=
    (sectorCell_integrable z 1).mul_bdd
      (hf.1.comp C2BorelVolume.pack_continuous).aestronglyMeasurable
      (ae_of_all _ (fun y => by simpa [Real.norm_eq_abs] using hf.2.1 (C2BorelVolume.pack y)))
  simpa only [support,hcell0,hcell1] using
    (setIntegral_union (sectorCell_disjoint z) (sectorCell_measurable z 1) hi0 hi1)

def pointMoment (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ)
    (f : Coord → ℝ) : ℝ := ∑ e,probabilityWeight m z n e*f (fineEmbedding z n e)

theorem pointMoment_actual (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {f : Coord → ℝ} (hf : Continuous f) :
    pointMoment m z n f=(∫ x,f x ∂embeddedMeasure m z n)/D3CountingMatter.volume z := by
  rw [embeddedMeasure,integral_map_of_stronglyMeasurable (measurable_of_finite _)
    hf.stronglyMeasurable,integral_fintype _ Integrable.of_finite]
  simp only [pointMoment,probabilityWeight,rawWeight,smul_eq_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Exact canonical Born diagonal readout, before comparison with bulk position. -/
theorem pointMoment_sampling_Born (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (f : Coord → ℝ) :
    pointMoment m z n f=
      ∑ e,((samplingDensity m hz n).matrix e e).re*f (fineEmbedding z n e) := by
  unfold pointMoment
  apply Finset.sum_congr rfl
  intro e _
  change probabilityWeight m z n e*f (fineEmbedding z n e)=
    (refinedKet m z n e*star (refinedKet m z n e)).re*f (fineEmbedding z n e)
  rw [refinedKet_Born m hz n]
  rfl

theorem pointMoment_target_error (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {L : ℝ} (hL : 0≤ L)
    {f : Coord → ℝ} (hf : Test L f) :
    |pointMoment m z n f-(∫ x,f x ∂targetMeasure m z)/D3CountingMatter.volume z|≤
      (2*L+4)/(N n:ℝ) := by
  rw [pointMoment_actual m hz n hf.1,←sub_div,abs_div,abs_of_pos (volume_positive hz)]
  calc
    _ ≤ (D3CountingMatter.volume z*(2*L+4)/(N n:ℝ))/D3CountingMatter.volume z :=
      div_le_div_of_nonneg_right
        (by simpa only [D3CountingMatter.volume_eq] using raw_refinement_error m hz n hL hf)
        (volume_positive hz).le
    _ = _ := by field_simp [(volume_positive hz).ne'] <;> ring

/-- Two independently constructed position protocols agree quantitatively:
the finite event-point Born moment and the common-space bulk multiplication.
This bound charges auxiliary regularization and the geometric quantizer error. -/
theorem point_bulk_protocol_compatibility (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {L : ℝ} (hL : 0≤ L)
    {f : Coord → ℝ} (hf : Test L f) :
    ‖(pointMoment m z n f:ℂ)-
      inner ℂ (embeddedPsi m z n) (positionOperator hf (embeddedPsi m z n))‖≤
      (2*L+4)/(N n:ℝ)+4/Real.sqrt (N n:ℝ) := by
  let t : ℂ := (((∫ x,f x ∂targetMeasure m z)/D3CountingMatter.volume z : ℝ) : ℂ)
  calc
    _ ≤ ‖(pointMoment m z n f:ℂ)-t‖+
        ‖t-inner ℂ (embeddedPsi m z n) (positionOperator hf (embeddedPsi m z n))‖ := by
      convert norm_add_le ((pointMoment m z n f:ℂ)-t)
        (t-inner ℂ (embeddedPsi m z n) (positionOperator hf (embeddedPsi m z n))) using 1 <;>
        congr 1 <;> ring
    _ ≤ (2*L+4)/(N n:ℝ)+4/Real.sqrt (N n:ℝ) := by
      apply add_le_add
      · dsimp only [t]
        rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact pointMoment_target_error m hz n hL hf
      · dsimp only [t]
        rw [←target_position_actual_measure m hz hf,norm_sub_rev]
        exact (all_bounded_operator_return m hz n (positionOperator hf)).trans (by
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
          exact mul_le_of_le_one_right (by norm_num)
            (multiplication_opNorm (positionFunction f) (position_measurable hf.1) (position_bounded hf)))

/-! A concrete fixed-Hilbert purification retains the full original mixed
material state. Its square-root matrix is constructed by functional calculus;
no purification, normalization, or marginal endpoint is a supplied field. -/
section MaterialPurification
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {B : Type*} [Fintype B] [DecidableEq B]

abbrev PurifiedSpace (B : Type*) [Fintype B] := PiLp 2 (fun _ : B×B => H)

def materialSquareRoot (ρ : Density B) : Matrix B B ℂ := CFC.sqrt ρ.matrix

theorem materialSquareRoot_mul_adjoint (ρ : Density B) :
    materialSquareRoot ρ*(materialSquareRoot ρ).conjTranspose=ρ.matrix := by
  have hs : (materialSquareRoot ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)
  rw [hs.1.eq]
  exact CFC.sqrt_mul_sqrt_self ρ.matrix (Matrix.PosSemidef.nonneg ρ.positive)

theorem materialSquareRoot_weight (ρ : Density B) :
    (∑ a : B,∑ b : B,‖materialSquareRoot ρ a b‖^2)=1 := by
  have ht := congrArg Matrix.trace (materialSquareRoot_mul_adjoint ρ)
  rw [ρ.trace_one] at ht
  have hr := congrArg Complex.re ht
  have hentry (a b : B) :
      (materialSquareRoot ρ a b*star (materialSquareRoot ρ a b)).re=‖materialSquareRoot ρ a b‖^2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,hentry,Complex.one_re] using hr

def purificationLinear (ρ : Density B) : H →ₗ[ℂ] PurifiedSpace B where
  toFun ψ := WithLp.toLp 2 (fun ab => materialSquareRoot ρ ab.1 ab.2 • ψ)
  map_add' ψ ξ := by ext ab; simp [smul_add]
  map_smul' c ψ := by ext ab; simp [smul_smul,mul_comm]

theorem purification_norm_sq (ρ : Density B) (ψ : H) :
    ‖purificationLinear ρ ψ‖^2=‖ψ‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [purificationLinear,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,
    norm_smul,mul_pow,Fintype.sum_prod_type,←Finset.sum_mul,materialSquareRoot_weight,one_mul]

def purificationIsometry (ρ : Density B) : H →ₗᵢ[ℂ] PurifiedSpace B where
  toLinearMap := purificationLinear ρ
  norm_map' ψ := by
    have h := purification_norm_sq ρ ψ
    nlinarith [norm_nonneg (purificationLinear ρ ψ),norm_nonneg ψ]

/-- The Gram partial trace actually sums over the finite purifying material
register and takes the Hilbert inner product over the common sampling space. -/
def materialMarginal (v : PurifiedSpace B) : Matrix B B ℂ :=
  fun a c => ∑ b : B,inner ℂ (v (c,b)) (v (a,b))

theorem purification_material_return (ρ : Density B) (ψ : H) (hψ : ‖ψ‖=1) :
    materialMarginal (purificationIsometry ρ ψ)=ρ.matrix := by
  ext a c
  have h := congrFun (congrFun (materialSquareRoot_mul_adjoint ρ) a) c
  simpa [materialMarginal,purificationIsometry,purificationLinear,
    inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,hψ,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,mul_comm] using h

theorem purified_distance_sq (ρ : Density B) (ψ ξ : H) :
    ‖purificationIsometry ρ ψ-purificationIsometry ρ ξ‖^2=‖ψ-ξ‖^2 := by
  rw [←map_sub,(purificationIsometry ρ).norm_map]

end MaterialPurification

abbrev OriginalMaterial := D3CountingMatter.Physical × D3CountingMatter.Physical
abbrev OriginalWitness := PurifiedSpace OriginalMaterial

def originalPurified (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) : OriginalWitness :=
  purificationIsometry (D3CountingMatter.fullState z.1 z.2) (embeddedPsi m z n)
def originalLimit (z : D3CountingMatter.Parameter) : OriginalWitness :=
  purificationIsometry (D3CountingMatter.fullState z.1 z.2) (Xi z)

theorem full_original_material_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    materialMarginal (originalPurified m z n)=(D3CountingMatter.fullState z.1 z.2).matrix :=
  purification_material_return _ _ (embeddedPsi_normalized m hz n)

theorem full_original_limit_material_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) :
    materialMarginal (originalLimit z)=(D3CountingMatter.fullState z.1 z.2).matrix :=
  purification_material_return _ _ (Xi_normalized m hz)

theorem purified_common_witness_distance_sq (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    ‖originalPurified m z n-originalLimit z‖^2≤4/(N n:ℝ) := by
  rw [originalPurified,originalLimit,purified_distance_sq]
  exact common_witness_distance_sq m hz n

theorem purified_common_witness_normalized (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    ‖originalPurified m z n‖=1 ∧ ‖originalLimit z‖=1 := by
  simp only [originalPurified,originalLimit,LinearIsometry.norm_map]
  exact ⟨embeddedPsi_normalized m hz n,Xi_normalized m hz⟩

theorem purified_all_bounded_operator_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (T : OriginalWitness →L[ℂ] OriginalWitness) :
    ‖inner ℂ (originalPurified m z n) (T (originalPurified m z n))-
      inner ℂ (originalLimit z) (T (originalLimit z))‖≤4*‖T‖/Real.sqrt (N n:ℝ) := by
  rcases purified_common_witness_normalized m hz n with ⟨hψ,hξ⟩
  have hd : ‖originalPurified m z n-originalLimit z‖≤2/Real.sqrt (N n:ℝ) := by
    rw [originalPurified,originalLimit,←map_sub,LinearIsometry.norm_map]
    exact common_witness_distance m hz n
  calc
    _ ≤ 2*‖T‖*‖originalPurified m z n-originalLimit z‖ :=
      operator_expectation_difference T _ _ hψ hξ
    _ ≤ 2*‖T‖*(2/Real.sqrt (N n:ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-! Exact source returns for the actual canonical site state. This does not
declare all common-H bounded operators to be native physical protocols. -/

theorem embeddedPsi_basis_coefficient (m : ℝ → ℝ) (z : D3CountingMatter.Parameter)
    (n : ℕ) (e : Fine n) :
    inner ℂ (basis z n e) (embeddedPsi m z n)=refinedKet m z n e := by
  change inner ℂ (basis z n e) (∑ f,refinedKet m z n f • basis z n f)=_
  exact (basis_orthonormal z n).inner_right_fintype _ e

/-- Actual finite source density readout from the fixed purified witness:
extract Hilbert coefficients along the earned basis and trace the constructed
finite purifying material register. -/
def sourceDensityKernel (z : D3CountingMatter.Parameter) (n : ℕ)
    (v : OriginalWitness) : Matrix (OriginalMaterial×Fine n) (OriginalMaterial×Fine n) ℂ :=
  fun ae cf => ∑ b : OriginalMaterial,
    inner ℂ (basis z n ae.2) (v (ae.1,b))*
      star (inner ℂ (basis z n cf.2) (v (cf.1,b)))

theorem full_source_density_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    sourceDensityKernel z n (originalPurified m z n)=(jointState m hz n).matrix := by
  ext ⟨a,e⟩ ⟨c,f⟩
  change (∑ b : OriginalMaterial,
    inner ℂ (basis z n e) (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) a b • embeddedPsi m z n)*
      star (inner ℂ (basis z n f) (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) c b •
        embeddedPsi m z n)))=
    (D3CountingMatter.fullState z.1 z.2).matrix a c*
      (refinedKet m z n e*star (refinedKet m z n f))
  simp only [inner_smul_right,embeddedPsi_basis_coefficient,star_mul]
  have he (b : OriginalMaterial) :
      (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) a b*refinedKet m z n e)*
        (star (refinedKet m z n f)*star (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) c b))=
      (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) a b*
        star (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) c b))*
        (refinedKet m z n e*star (refinedKet m z n f)) := by ring
  simp_rw [he]
  rw [←Finset.sum_mul]
  have hs := congrFun (congrFun
    (materialSquareRoot_mul_adjoint (D3CountingMatter.fullState z.1 z.2)) a) c
  rw [show (∑ b,materialSquareRoot (D3CountingMatter.fullState z.1 z.2) a b*
      star (materialSquareRoot (D3CountingMatter.fullState z.1 z.2) c b))=
      (D3CountingMatter.fullState z.1 z.2).matrix a c by
        simpa [Matrix.mul_apply,Matrix.conjTranspose_apply] using hs]

def actualSiteEncoder (n : ℕ) := C2SiteTensor.siteEncoder
  (C2FineTensorApplication.leftAnchor n) (C2FineTensorApplication.rightAnchor n)
    C2FineTensorApplication.matterVacuum

/-- Reconstructs the actual complete local-site density, including its full
complex coherences. This is the explicit stage-dependent source return map. -/
def siteDensityReturn (z : D3CountingMatter.Parameter) (n : ℕ) (v : OriginalWitness) :=
  actualSiteEncoder n*sourceDensityKernel z n v*(actualSiteEncoder n).conjTranspose

theorem actual_site_density_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    siteDensityReturn z n (originalPurified m z n)=
      (C2FineTensorApplication.siteState m hz n).matrix := by
  rw [siteDensityReturn,full_source_density_return m hz n]
  rfl

/-- The actual native anchor-region readout and the common-space material
Gram marginal return the same full old D3 density, without diagonalization. -/
theorem actual_anchor_readout_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    materialMarginal (originalPurified m z n)=
      (C2SiteTensor.anchorRegionReadout (C2FineTensorApplication.leftAnchor n)
        (C2FineTensorApplication.rightAnchor n) (C2FineTensorApplication.anchors_distinct n)
        (C2FineTensorApplication.regionState m hz n (C2FineTensorApplication.anchors n))).matrix := by
  rw [full_original_material_return m hz n,
    C2FineTensorApplication.original_D3_from_anchor_antichain m hz n]

theorem actual_site_pointMoment_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (f : Coord → ℝ) :
    pointMoment m z n f=∑ e : Fine n,
      C2SiteTensor.occupationBorn (C2FineTensorApplication.siteState m hz n) e*f (fineEmbedding z n e) := by
  simp only [pointMoment,probabilityWeight]
  simp_rw [C2FineTensorApplication.site_occupation_probability m hz n]

end SixBirdsQGGR.Continuum.C2CommonHilbert
