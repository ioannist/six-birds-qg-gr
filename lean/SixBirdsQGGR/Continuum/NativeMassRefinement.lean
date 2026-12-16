import SixBirdsQGGR.Continuum.AnalyticBorelVolume
import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.LorentzianTargets
import SixBirdsQGGR.Continuum.NativeCausalFamily
import SixBirdsQGGR.Foundation.States


/-! P3999 SOURCE ONLY. New parameterized cell measures; the already checked
metric, determinant, angular integral and fixed-box facts are imported intact.
No cell mass is assumed as a structure field. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace SixBirdsQGGR.Continuum.C2MassRefinement
open C2EFVolumeCells

theorem radial_geometry {w : ℝ} (hw : 0<w ∧ w<2) :
    1<lower w ∧ lower w<2 ∧ 2<upper w ∧ upper w<3 := by
  have hl := lower_cube hw
  have hu := upper_cube hw
  have hL := (lower_positive hw).le
  have hU := (upper_positive hw).le
  refine ⟨lt_of_pow_lt_pow_left₀ 3 hL ?_,lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_,
    lt_of_pow_lt_pow_left₀ 3 hU ?_,lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_⟩ <;>
    norm_num at * <;> linarith [hw.1,hw.2]

def μr (w : ℝ) : Measure ℝ := volume.restrict (Ioc (lower w) (upper w))
def μφ (a : ℝ) : Measure ℝ := volume.restrict (Ioc a (a+1))
instance rFinite (w : ℝ) : IsFiniteMeasure (μr w) := by dsimp [μr]; infer_instance
instance φFinite (a : ℝ) : IsFiniteMeasure (μφ a) := by dsimp [μφ]; infer_instance

def cellRaw (w a : ℝ) : Measure C2BorelVolume.Four :=
  C2BorelVolume.μv.prod ((μr w).prod (C2BorelVolume.μθ.prod (μφ a)))
instance rawFinite (w a : ℝ) : IsFiniteMeasure (cellRaw w a) := by dsimp [cellRaw]; infer_instance

def productCell (w a : ℝ) : Set C2BorelVolume.Four :=
  Ioo (0:ℝ) 1 ×ˢ (Ioo (lower w) (upper w) ×ˢ
    (Ioo (Real.pi/3) (2*Real.pi/3) ×ˢ Ioo a (a+1)))

/-- The new measure is the actual product-Lebesgue restriction to the exact
open cell from C2EFVolumeCells.cell, up to its null boundaries. -/
theorem raw_is_open_cell_restriction (w a : ℝ) :
    cellRaw w a=C2BorelVolume.ambientLebesgue.restrict (productCell w a) := by
  calc
    cellRaw w a=(volume.restrict (Ioo (0:ℝ) 1)).prod
        ((volume.restrict (Ioo (lower w) (upper w))).prod
          ((volume.restrict (Ioo (Real.pi/3) (2*Real.pi/3))).prod
            (volume.restrict (Ioo a (a+1))))) := by
      simp only [cellRaw,C2BorelVolume.μv,C2BorelVolume.μθ,μr,μφ,restrict_Ioo_eq_restrict_Ioc]
    _ = C2BorelVolume.ambientLebesgue.restrict (productCell w a) := by
      simp only [productCell,C2BorelVolume.ambientLebesgue,Measure.prod_restrict]

def cellBorel (m : ℝ → ℝ) (w a : ℝ) : Measure C2BorelVolume.Four :=
  (cellRaw w a).withDensity (C2BorelVolume.density m)
def cellMeasure (m : ℝ → ℝ) (w a : ℝ) : Measure Coord :=
  (cellBorel m w a).map C2BorelVolume.pack

def ambientBorel (m : ℝ → ℝ) : Measure C2BorelVolume.Four :=
  C2BorelVolume.ambientLebesgue.withDensity (C2BorelVolume.density m)
def ambientVolume (m : ℝ → ℝ) : Measure Coord := (ambientBorel m).map C2BorelVolume.pack

theorem cellBorel_is_restriction (m : ℝ → ℝ) (w a : ℝ) :
    cellBorel m w a=(ambientBorel m).restrict (productCell w a) := by
  rw [cellBorel,raw_is_open_cell_restriction,ambientBorel,
    restrict_withDensity (by unfold productCell; measurability)]

theorem pack_preimage_cell (w a : ℝ) :
    C2BorelVolume.pack ⁻¹' cell w a=productCell w a := by ext y; rfl

/-- Literal restriction of the same determinant-density ambient coordinate
Borel measure to the actual canonical parameterized cell. -/
theorem cellMeasure_is_restriction (m : ℝ → ℝ) (w a : ℝ) :
    cellMeasure m w a=(ambientVolume m).restrict (cell w a) := by
  rw [ambientVolume,Measure.restrict_map C2BorelVolume.pack_measurable
    (by delta C2EFVolumeCells.cell; measurability),pack_preimage_cell,cellMeasure,cellBorel_is_restriction]

theorem actual_cell_density (m : ℝ → ℝ) (y : C2BorelVolume.Four) :
    C2BorelVolume.density m y=ENNReal.ofReal
      (Real.sqrt |Matrix.det (C2LorentzTargets.metricCoefficients m (C2BorelVolume.pack y))|) :=
  C2LorentzTargets.borel_density_is_actual_metric m y

theorem cell_density_integrable (w a : ℝ) :
    Integrable C2BorelVolume.densityReal (cellRaw w a) := by
  have hv : Integrable (fun _ : ℝ => (1:ℝ)) C2BorelVolume.μv := integrable_const _
  have hr : Integrable (fun r : ℝ => r^2) (μr w) :=
    ((continuous_id.pow 2).intervalIntegrable (lower w) (upper w)).1
  have hθ : Integrable (fun θ : ℝ => |Real.sin θ|) C2BorelVolume.μθ :=
    (Real.continuous_sin.abs.intervalIntegrable (Real.pi/3) (2*Real.pi/3)).1
  have hφ : Integrable (fun _ : ℝ => (1:ℝ)) (μφ a) := integrable_const _
  simpa only [cellRaw,C2BorelVolume.densityReal,mul_one,one_mul] using
    hv.mul_prod (hr.mul_prod (hθ.mul_prod hφ))

instance borelFinite (m : ℝ → ℝ) (w a : ℝ) : IsFiniteMeasure (cellBorel m w a) := by
  apply isFiniteMeasure_withDensity
  rw [C2BorelVolume.density_formula,
    ←ofReal_integral_eq_lintegral_ofReal (cell_density_integrable w a)
      (ae_of_all _ C2BorelVolume.densityReal_nonnegative)]
  exact ENNReal.ofReal_ne_top
instance cellFinite (m : ℝ → ℝ) (w a : ℝ) : IsFiniteMeasure (cellMeasure m w a) := by
  dsimp [cellMeasure]
  infer_instance

theorem cell_product_integral (w a : ℝ) (f g h k : ℝ → ℝ) :
    (∫ y : C2BorelVolume.Four,f y.1*(g y.2.1*(h y.2.2.1*k y.2.2.2)) ∂cellRaw w a)=
      (∫ v,f v ∂C2BorelVolume.μv)*((∫ r,g r ∂μr w)*
        ((∫ θ,h θ ∂C2BorelVolume.μθ)*(∫ φ,k φ ∂μφ a))) := by
  rw [cellRaw,integral_prod_mul (μ:=C2BorelVolume.μv)
    (ν:=(μr w).prod (C2BorelVolume.μθ.prod (μφ a))) f
      (fun z : ℝ × (ℝ × ℝ) => g z.1*(h z.2.1*k z.2.2)),
    integral_prod_mul (μ:=μr w) (ν:=C2BorelVolume.μθ.prod (μφ a)) g
      (fun z : ℝ × ℝ => h z.1*k z.2),
    integral_prod_mul (μ:=C2BorelVolume.μθ) (ν:=μφ a) h k]

theorem cell_radial_integral {w : ℝ} (hw : 0<w ∧ w<2) :
    (∫ r,r^2 ∂μr w)=((upper w)^3-(lower w)^3)/3 := by
  change (∫ r in Ioc (lower w) (upper w),r^2)=_
  rw [←intervalIntegral.integral_of_le (by linarith [(radial_geometry hw).2.1,
    (radial_geometry hw).2.2.1])]
  simp only [integral_pow]
  norm_num

/-- This is the new analytic-to-Borel mass bridge. It uses the actual
determinant density and the checked real integral, not a supplied mass field. -/
theorem cell_density_integral_eq_cellIntegral {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) :
    (∫ y,C2BorelVolume.densityReal y ∂cellRaw w a)=cellIntegral w a := by
  have h := cell_product_integral w a (fun _ => 1) (fun r => r^2)
    (fun θ => |Real.sin θ|) (fun _ => 1)
  simp only [one_mul,mul_one] at h
  rw [C2BorelVolume.v_integral,cell_radial_integral hw,C2BorelVolume.angular_abs_integral] at h
  have hφ : (∫ _φ : ℝ,(1:ℝ) ∂μφ a)=1 := by
    change (∫ _φ in Ioc a (a+1),(1:ℝ))=1
    rw [←intervalIntegral.integral_of_le (by linarith : a≤a+1)]
    simp
  rw [hφ] at h
  calc
    _ = ((upper w)^3-(lower w)^3)/3 := by simpa [C2BorelVolume.densityReal] using h
    _ = w := by rw [upper_cube hw,lower_cube hw]; ring
    _ = cellIntegral w a := (actual_cellIntegral hw a).symm

theorem cellBorel_total (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) :
    cellBorel m w a univ=ENNReal.ofReal w := by
  rw [cellBorel,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    C2BorelVolume.density_formula,
    ←ofReal_integral_eq_lintegral_ofReal (cell_density_integrable w a)
      (ae_of_all _ C2BorelVolume.densityReal_nonnegative),
    cell_density_integral_eq_cellIntegral hw,actual_cellIntegral hw]

theorem cellMeasure_total (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) :
    cellMeasure m w a univ=ENNReal.ofReal w := by
  rw [cellMeasure,Measure.map_apply C2BorelVolume.pack_measurable MeasurableSet.univ]
  simpa using cellBorel_total m hw a

theorem cellMeasure_supported (m : ℝ → ℝ) (w a : ℝ) :
    ∀ᵐ x ∂cellMeasure m w a,x∈cell w a := by
  have hs : MeasurableSet (cell w a) := by delta C2EFVolumeCells.cell; measurability
  have hr : ∀ᵐ y ∂cellRaw w a,C2BorelVolume.pack y∈cell w a := by
    rw [raw_is_open_cell_restriction]
    filter_upwards [ae_restrict_mem (by unfold productCell; measurability)] with y hy
    exact hy
  have hb := (withDensity_absolutelyContinuous (cellRaw w a) (C2BorelVolume.density m)).ae_le hr
  exact (ae_map_iff C2BorelVolume.pack_measurable.aemeasurable hs).mpr hb

end SixBirdsQGGR.Continuum.C2MassRefinement


noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal Topology
namespace SixBirdsQGGR.Continuum.C2MassRefinement
open C2EFVolumeCells

def N (n : ℕ) : ℕ := 2*(n+2)
abbrev Grid (n : ℕ) := Fin 4 → Fin (N n)
instance gridNonempty (n : ℕ) : Nonempty (Grid n) := ⟨fun _ => ⟨0,by simp [N]⟩⟩
def low (w a : ℝ) : Coord := ![0,lower w,Real.pi/3,a]
def width (w : ℝ) : Coord := ![1,upper w-lower w,Real.pi/3,1]
def closureCell (w a : ℝ) : Set Coord := {x | ∀ d,low w a d≤x d ∧ x d≤low w a d+width w d}
def anchor (a : ℝ) : Coord := ![1/2,2,Real.pi/2,a+1/2]
def gridPoint (w a : ℝ) (n : ℕ) (i : Grid n) : Coord :=
  fun d => low w a d+width w d*((i d:ℝ)+1/2)/(N n:ℝ)

theorem N_bound (n : ℕ) : 4≤N n := by dsimp [N]; omega
theorem N_positive (n : ℕ) : 0<N n := lt_of_lt_of_le (by decide) (N_bound n)
theorem N_real_positive (n : ℕ) : 0<(N n:ℝ) := by exact_mod_cast N_positive n
theorem grid_card (n : ℕ) : Fintype.card (Grid n)=(N n)^4 := by simp [Grid,Fintype.card_fun]

theorem width_bounds {w : ℝ} (hw : 0<w ∧ w<2) (d : Fin 4) : 0<width w d ∧ width w d≤4 := by
  have h := radial_geometry hw
  fin_cases d <;> simp [width] <;> constructor <;> linarith [Real.pi_pos,Real.pi_lt_four]

theorem cell_subset_closure (w a : ℝ) : cell w a⊆closureCell w a := by
  intro x hx d
  fin_cases d <;> simp [low,width] <;>
    constructor <;> linarith [hx.1.1,hx.1.2,hx.2.1.1,hx.2.1.2,
      hx.2.2.1.1,hx.2.2.1.2,hx.2.2.2.1,hx.2.2.2.2]

theorem anchor_in_cell {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) : anchor a∈cell w a := by
  have h := radial_geometry hw
  change ((1/2:ℝ)∈Ioo 0 1) ∧ ((2:ℝ)∈Ioo (lower w) (upper w)) ∧
    (Real.pi/2∈Ioo (Real.pi/3) (2*Real.pi/3)) ∧ (a+1/2∈Ioo a (a+1))
  refine ⟨by norm_num,⟨h.2.1,h.2.2.1⟩,?_,?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> simp [anchor] <;> linarith

theorem gridPoint_bounds {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) (i : Grid n) (d : Fin 4) :
    low w a d<gridPoint w a n i d ∧ gridPoint w a n i d<low w a d+width w d := by
  have hN := N_real_positive n
  have hi0 : 0≤(i d:ℝ) := Nat.cast_nonneg _
  have hi1 : (i d:ℝ)+1≤(N n:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr (i d).isLt
  have hW := (width_bounds hw d).1
  constructor
  · dsimp [gridPoint]
    exact lt_add_of_pos_right _ (div_pos (mul_pos hW (by linarith)) hN)
  · have hq : ((i d:ℝ)+1/2)/(N n:ℝ)<1 := (div_lt_one hN).mpr (by linarith)
    have hh := mul_lt_mul_of_pos_left hq hW
    dsimp [gridPoint]
    convert add_lt_add_left hh (low w a d) using 1 <;> ring

theorem gridPoint_in_cell {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) (i : Grid n) :
    gridPoint w a n i∈cell w a := by
  have h0 := gridPoint_bounds hw a n i 0
  have h1 := gridPoint_bounds hw a n i 1
  have h2 := gridPoint_bounds hw a n i 2
  have h3 := gridPoint_bounds hw a n i 3
  have hθ : Real.pi/3+Real.pi/3=2*Real.pi/3 := by ring
  delta C2EFVolumeCells.cell
  simpa [low,width,hθ] using And.intro h0 (And.intro h1 (And.intro h2 h3))

theorem gridPoint_injective {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) :
    Function.Injective (gridPoint w a n) := by
  intro i j hij
  funext d
  apply Fin.ext
  have he := congrFun hij d
  have hW := (width_bounds hw d).1
  have hN := N_real_positive n
  have he' : (i d:ℝ)=(j d:ℝ) := by
    have hh := congrArg (fun t : ℝ => (t-low w a d)*(N n:ℝ)/width w d) he
    dsimp [gridPoint] at hh
    field_simp [ne_of_gt hW,ne_of_gt hN] at hh
    nlinarith
  exact_mod_cast he'

/-- N is even, hence no v midpoint equals the anchors' advanced time 1/2. -/
theorem grid_avoids_anchor_time (w a : ℝ) (n : ℕ) (i : Grid n) : gridPoint w a n i 0≠1/2 := by
  intro he
  have hN := N_real_positive n
  have hh : (2:ℝ)*(i 0:ℝ)+1=(N n:ℝ) := by
    dsimp [gridPoint,low,width] at he
    field_simp [ne_of_gt hN] at he
    linarith
  have hn : 2*(i 0).val+1=N n := by exact_mod_cast hh
  dsimp [N] at hn
  omega

def quantize (w a : ℝ) (n : ℕ) (x : Coord) : Grid n := fun d =>
  ⟨min (Nat.floor ((N n:ℝ)*(x d-low w a d)/width w d)) (N n-1),by
    have h := min_le_right (Nat.floor ((N n:ℝ)*(x d-low w a d)/width w d)) (N n-1)
    have hn := N_positive n
    omega⟩

theorem quantize_measurable (w a : ℝ) (n : ℕ) : Measurable (quantize w a n) := by
  apply measurable_pi_lambda
  intro d
  let cap : ℕ → Fin (N n) := fun k => ⟨min k (N n-1),by
    have h := min_le_right k (N n-1)
    have hn := N_positive n
    omega⟩
  have hc : Measurable cap := measurable_of_countable _
  change Measurable (cap ∘ fun x : Coord => Nat.floor ((N n:ℝ)*(x d-low w a d)/width w d))
  exact hc.comp (Nat.measurable_floor.comp (by fun_prop))

theorem clamped_midpoint_error {K : ℕ} (hK : 0<K) (s : ℝ) (hs : 0≤s ∧ s≤K) :
    |((min (Nat.floor s) (K-1):ℕ):ℝ)+1/2-s|≤1/2 := by
  have hfloor := Nat.floor_le hs.1
  have hnext := Nat.lt_floor_add_one s
  have hk1 : ((K-1:ℕ):ℝ)+1=(K:ℝ) := by exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_iff.mpr hK)
  by_cases hk : Nat.floor s≤K-1
  · rw [min_eq_left hk,abs_le]
    constructor <;> linarith
  · have hk' : K≤Nat.floor s := by omega
    have hcast : (K:ℝ)≤(Nat.floor s:ℝ) := by exact_mod_cast hk'
    have hse : s=K := by linarith
    rw [min_eq_right (by omega),hse,abs_le]
    constructor <;> linarith

theorem quantization_error {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ)
    {x : Coord} (hx : x∈closureCell w a) : dist (gridPoint w a n (quantize w a n x)) x≤2/(N n:ℝ) := by
  apply (dist_pi_le_iff (by positivity : 0≤2/(N n:ℝ))).mpr
  intro d
  rw [Real.dist_eq]
  have hW := width_bounds hw d
  have hN := N_real_positive n
  let s : ℝ := (N n:ℝ)*(x d-low w a d)/width w d
  have hs : 0≤s ∧ s≤(N n:ℝ) := by
    constructor
    · exact div_nonneg (mul_nonneg hN.le (sub_nonneg.mpr (hx d).1)) hW.1.le
    · apply (div_le_iff₀ hW.1).mpr
      exact mul_le_mul_of_nonneg_left (by linarith [(hx d).2]) hN.le
  have h := clamped_midpoint_error (N_positive n) s hs
  have he : gridPoint w a n (quantize w a n x) d-x d=
      (width w d/(N n:ℝ))*((((min (Nat.floor s) (N n-1):ℕ):ℝ)+1/2)-s) := by
    dsimp [gridPoint,quantize,s]
    field_simp [ne_of_gt hW.1,ne_of_gt hN]
    <;> ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hW.1.le hN.le)]
  have hh := mul_le_mul_of_nonneg_left h (div_nonneg hW.1.le hN.le)
  have hb : width w d/(N n:ℝ)*(1/2)≤2/(N n:ℝ) := by
    convert div_le_div_of_nonneg_right (show width w d/2≤2 by linarith [hW.2]) hN.le using 1 <;> ring
  exact hh.trans hb

end SixBirdsQGGR.Continuum.C2MassRefinement


/- P3999 SOURCE ONLY. NativeCausalFamily is Root's planned provider; it is not
claimed checked by this packet. Its exact coordinate-arc scope is retained. -/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace SixBirdsQGGR.Continuum.C2MassRefinement
open C2EFVolumeCells

abbrev Local (n : ℕ) := Option (Grid n)
abbrev Fine (n : ℕ) := Fin 2 × Local n
instance localMeasurable (n : ℕ) : MeasurableSpace (Local n) := ⊤
instance localMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (Local n) := ⟨fun _ => trivial⟩
def labelOffset (i : Fin 2) : ℝ := (i.val:ℝ)-1
def localEmbedding (w a : ℝ) (n : ℕ) : Local n → Coord
  | none => anchor a
  | some i => gridPoint w a n i
def fineEmbedding (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : Coord :=
  localEmbedding (D3CountingMatter.atomMass z e.1) (labelOffset e.1) n e.2

theorem chart_mass {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z) (i : Fin 2) :
    0<D3CountingMatter.atomMass z i ∧ D3CountingMatter.atomMass z i<2 := by
  fin_cases i <;> simp [D3CountingMatter.atomMass] <;>
    constructor <;> linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]

theorem localEmbedding_in_cell {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) (e : Local n) :
    localEmbedding w a n e∈cell w a := by
  cases e with
  | none => exact anchor_in_cell hw a
  | some i => exact gridPoint_in_cell hw a n i

theorem cell_is_regular {w a : ℝ} (hw : 0<w ∧ w<2) {x : Coord} (hx : x∈cell w a) :
    x∈C2LorentzTargets.regularSet := by
  constructor
  · linarith [hx.2.1.1,(radial_geometry hw).1]
  · apply Real.sin_pos_of_pos_of_lt_pi <;>
      linarith [hx.2.2.1.1,hx.2.2.1.2,Real.pi_pos]

theorem fineEmbedding_regular {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (n : ℕ) (e : Fine n) : fineEmbedding z n e∈C2LorentzTargets.regularSet :=
  cell_is_regular (chart_mass hz e.1)
    (localEmbedding_in_cell (chart_mass hz e.1) (labelOffset e.1) n e.2)

theorem localEmbedding_injective {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) :
    Function.Injective (localEmbedding w a n) := by
  intro e f hef
  cases e with
  | none =>
    cases f with
    | none => rfl
    | some j =>
      have he := congrFun hef 0
      exact False.elim (grid_avoids_anchor_time w a n j (by simpa [localEmbedding,anchor] using he.symm))
  | some i =>
    cases f with
    | none =>
      have he := congrFun hef 0
      exact False.elim (grid_avoids_anchor_time w a n i (by simpa [localEmbedding,anchor] using he))
    | some j => exact congrArg some (gridPoint_injective hw a n hef)

theorem fineEmbedding_injective {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (n : ℕ) : Function.Injective (fineEmbedding z n) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ he
  have hi := localEmbedding_in_cell (chart_mass hz i) (labelOffset i) n e
  have hj := localEmbedding_in_cell (chart_mass hz j) (labelOffset j) n f
  have hij : i=j := by
    have hφ := congrFun he 3
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp [labelOffset] at hi hj
      have h0 := hi.2.2.2
      have h1 := hj.2.2.2
      simp [fineEmbedding,labelOffset] at hφ
      exfalso
      linarith [h0.1,h0.2,h1.1,h1.2]
  subst j
  have hef := localEmbedding_injective (chart_mass hz i) (labelOffset i) n he
  exact Prod.ext rfl hef

def fineOrder (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : PartialOrder (Fine n) where
  le := fun e f => C2NativeEF.causal m (fineEmbedding z n e) (fineEmbedding z n f)
  lt := fun e f => C2NativeEF.causal m (fineEmbedding z n e) (fineEmbedding z n f) ∧
    ¬C2NativeEF.causal m (fineEmbedding z n f) (fineEmbedding z n e)
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hef hfg => hef.trans hfg
  le_antisymm := fun _ _ hef hfe => fineEmbedding_injective hz n (C2NativeEF.causal_antisymmetric m _ _ hef hfe)
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

def fineOrderEmbedding (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    @OrderEmbedding (Fine n) Coord (fineOrder m hz n).toPreorder.toLE (C2NativeEF.targetOrder m).toPreorder.toLE where
  toFun := fineEmbedding z n
  inj' := fineEmbedding_injective hz n
  map_rel_iff' := fun {e f} => Iff.rfl

theorem fine_anchor_exact (z : D3CountingMatter.Parameter) (n : ℕ) (i : Fin 2) :
    fineEmbedding z n (i,none)=C2NativeEF.event (1/2) 2 i := by
  ext d
  fin_cases d <;> simp [fineEmbedding,localEmbedding,anchor,labelOffset,C2NativeEF.event] <;> ring

/-- The old antichain returns by induced restriction to anchors, NOT by
assuming that the coarse label map is an order homomorphism. -/
theorem anchor_induced_order (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (i j : Fin 2) :
    (fineOrder m hz n).le (i,none) (j,none) ↔ D3CountingMatter.causalOrder.le i j := by
  change C2NativeEF.causal m (fineEmbedding z n (i,none)) (fineEmbedding z n (j,none)) ↔ _
  rw [fine_anchor_exact,fine_anchor_exact]
  exact C2NativeEF.native_order_return m (1/2) 2 i j

def uniformGrid (n : ℕ) : Measure (Grid n) := (PMF.uniformOfFintype (Grid n)).toMeasure
def quantizedLocal (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) : Measure (Local n) :=
  (cellMeasure m w a).map (fun x => some (quantize w a n x))
def uniformLocal (n : ℕ) : Measure (Local n) := (uniformGrid n).map some
def localMeasure (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) : Measure (Local n) :=
  ENNReal.ofReal (1-2/(N n:ℝ)) • quantizedLocal m w a n+
    ENNReal.ofReal (w/(N n:ℝ)) • Measure.dirac none+
    ENNReal.ofReal (w/(N n:ℝ)) • uniformLocal n

theorem option_quantizer_measurable (w a : ℝ) (n : ℕ) :
    Measurable (fun x => some (quantize w a n x)) :=
  (measurable_of_finite some).comp (quantize_measurable w a n)
instance uniformGridFinite (n : ℕ) : IsFiniteMeasure (uniformGrid n) := by
  unfold uniformGrid
  infer_instance
instance quantizedFinite (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) : IsFiniteMeasure (quantizedLocal m w a n) := by
  unfold quantizedLocal
  infer_instance
instance uniformLocalFinite (n : ℕ) : IsFiniteMeasure (uniformLocal n) := by
  unfold uniformLocal
  infer_instance
instance localFinite (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) : IsFiniteMeasure (localMeasure m w a n) := by
  haveI := (quantizedLocal m w a n).smul_finite
    (c:=ENNReal.ofReal (1-2/(N n:ℝ))) ENNReal.ofReal_ne_top
  haveI := (Measure.dirac (none : Local n)).smul_finite
    (c:=ENNReal.ofReal (w/(N n:ℝ))) ENNReal.ofReal_ne_top
  haveI := (uniformLocal n).smul_finite
    (c:=ENNReal.ofReal (w/(N n:ℝ))) ENNReal.ofReal_ne_top
  unfold localMeasure
  infer_instance

theorem local_total (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) :
    localMeasure m w a n univ=ENNReal.ofReal w := by
  have hN := N_real_positive n
  have hN4 : (4:ℝ)≤(N n:ℝ) := by exact_mod_cast N_bound n
  have hc : 0≤1-2/(N n:ℝ) := by apply sub_nonneg.mpr; apply (div_le_one hN).mpr; linarith
  have hd : 0≤w/(N n:ℝ) := div_nonneg hw.1.le hN.le
  simp only [localMeasure,Measure.add_apply,MeasurableSet.univ,Measure.smul_apply,
    quantizedLocal,Measure.map_apply (option_quantizer_measurable w a n),Set.preimage_univ,
    cellMeasure_total m hw a,uniformLocal,Measure.map_apply (measurable_of_finite some),
    uniformGrid,measure_univ,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_mul hc,←ENNReal.ofReal_add (mul_nonneg hc hw.1.le) hd,
    ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hc hw.1.le) hd) hd]
  congr 1
  field_simp [ne_of_gt hN]
  <;> ring

/-- The anchor inclusion carries w/N at the fine level, not the entire old
coarse mass w. Its role is induced-order recovery; the label projection is
the exact mass-recovery arrow. -/
theorem local_anchor_mass (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) :
    localMeasure m w a n {none}=ENNReal.ofReal (w/(N n:ℝ)) := by
  have hq : (fun x => some (quantize w a n x)) ⁻¹' ({none} : Set (Local n))=∅ := by
    ext x; simp
  have hu : (some : Grid n → Local n) ⁻¹' {none}=∅ := by ext x; simp
  simp [localMeasure,quantizedLocal,Measure.map_apply (option_quantizer_measurable w a n),
    uniformLocal,Measure.map_apply (measurable_of_finite some),hq,hu]

theorem local_atom_positive (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ) (e : Local n) :
    0<localMeasure m w a n {e} := by
  have hd : 0<ENNReal.ofReal (w/(N n:ℝ)) := ENNReal.ofReal_pos.mpr (div_pos hw.1 (N_real_positive n))
  cases e with
  | none =>
    rw [local_anchor_mass]
    exact hd
  | some i =>
    have hu : 0<uniformLocal n {some i} := by
      have hp : (some : Grid n → Local n) ⁻¹' {some i}={i} := by ext j; simp
      rw [uniformLocal,Measure.map_apply (measurable_of_finite some) (measurableSet_singleton _),hp,
        uniformGrid,(PMF.uniformOfFintype (Grid n)).toMeasure_apply_singleton i (measurableSet_singleton i)]
      simp [PMF.uniformOfFintype_apply]
    exact (ENNReal.mul_pos (ne_of_gt hd) (ne_of_gt hu)).trans_le (by
      simp only [localMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
      exact le_add_of_nonneg_left bot_le)

def fineMeasure (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) : Measure (Fine n) :=
  (localMeasure m z.1 (-1) n).map (fun e => ((0:Fin 2),e))+
    (localMeasure m (2*z.2) 0 n).map (fun e => ((1:Fin 2),e))
def targetMeasure (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) : Measure Coord :=
  cellMeasure m z.1 (-1)+cellMeasure m (2*z.2) 0
def embeddedMeasure (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) : Measure Coord :=
  (fineMeasure m z n).map (fineEmbedding z n)
instance fineFinite (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) : IsFiniteMeasure (fineMeasure m z n) := by
  dsimp [fineMeasure]
  infer_instance
instance targetFinite (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) : IsFiniteMeasure (targetMeasure m z) := by
  dsimp [targetMeasure]
  infer_instance

/-- Exact raw D3 masses, with no posterior scaling of the refined volume. -/
theorem exact_coarse_pushforward (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    (fineMeasure m z n).map Prod.fst=D3CountingMatter.countingMeasure z := by
  have h0 := local_total m (w:=z.1) (by simpa [D3CountingMatter.atomMass] using chart_mass hz 0) (-1) n
  have h1 := local_total m (w:=2*z.2) (by simpa [D3CountingMatter.atomMass] using chart_mass hz 1) 0 n
  rw [fineMeasure,Measure.map_add _ _ (measurable_of_finite Prod.fst),
    Measure.map_map (measurable_of_finite Prod.fst) (measurable_of_finite _),
    Measure.map_map (measurable_of_finite Prod.fst) (measurable_of_finite _)]
  simp only [Function.comp_def,Measure.map_const]
  rw [h0,h1]
  simp [D3CountingMatter.countingMeasure,D3CountingMatter.atomMass,Fin.sum_univ_two]

theorem exact_coarse_observables (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (g : Fin 2 → ℝ) :
    (∫ e,g e.1 ∂fineMeasure m z n)=∫ i,g i ∂D3CountingMatter.countingMeasure z := by
  have h := integral_map_of_stronglyMeasurable (μ:=fineMeasure m z n)
    (measurable_of_finite Prod.fst) (measurable_of_finite g).stronglyMeasurable
  rw [exact_coarse_pushforward m hz n] at h
  exact h.symm

theorem anchor_label_section (n : ℕ) (i : Fin 2) : Prod.fst ((i,none):Fine n)=i := rfl

theorem fine_total_original (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    fineMeasure m z n univ=ENNReal.ofReal (D3CountingMatter.volume z) := by
  have h := congrArg (fun μ : Measure (Fin 2) => μ univ) (exact_coarse_pushforward m hz n)
  simpa [Measure.map_apply (measurable_of_finite Prod.fst),D3CountingMatter.measure_total hz] using h

theorem fine_card (n : ℕ) : Fintype.card (Fine n)=2*(1+(N n)^4) := by
  simp [Fine,Local,Grid,Fintype.card_fun,add_comm]

theorem fine_atom_positive (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Fine n) : 0<fineMeasure m z n {e} := by
  rcases e with ⟨i,t⟩
  have hp (i j : Fin 2) (t : Local n) :
      (fun e : Local n => (i,e)) ⁻¹' {(j,t)}=if i=j then {t} else ∅ := by
    ext e
    by_cases hij : i=j <;> simp [hij]
  have h := local_atom_positive m (chart_mass hz i) (labelOffset i) n t
  fin_cases i
  · change 0<fineMeasure m z n {((0:Fin 2),t)}
    have he : fineMeasure m z n {(0,t)}=localMeasure m z.1 (-1) n {t} := by
      simp [fineMeasure,Measure.map_apply (measurable_of_finite _),hp]
    rw [he]
    simpa [D3CountingMatter.atomMass,labelOffset] using h
  · change 0<fineMeasure m z n {((1:Fin 2),t)}
    have he : fineMeasure m z n {(1,t)}=localMeasure m (2*z.2) 0 n {t} := by
      simp [fineMeasure,Measure.map_apply (measurable_of_finite _),hp]
    rw [he]
    simpa [D3CountingMatter.atomMass,labelOffset] using h

theorem target_total_original (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) :
    targetMeasure m z univ=ENNReal.ofReal (D3CountingMatter.volume z) := by
  rw [targetMeasure,Measure.add_apply,
    cellMeasure_total m (w:=z.1) (by simpa [D3CountingMatter.atomMass] using chart_mass hz 0) (-1),
    cellMeasure_total m (w:=2*z.2) (by simpa [D3CountingMatter.atomMass] using chart_mass hz 1) 0]
  rw [←ENNReal.ofReal_add hz.1.le (by linarith [hz.2.2.1]),D3CountingMatter.volume_eq]

theorem exact_fixed_volume_return (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (v : D3CountingMatter.Parameter)
    (hv : D3CountingMatter.lawfulTangent v) (t : ℝ)
    (ht : D3CountingMatter.chart (D3CountingMatter.curve z v t)) :
    fineMeasure m (D3CountingMatter.curve z v t) n univ=fineMeasure m z n univ := by
  rw [fine_total_original m ht n,fine_total_original m hz n,D3CountingMatter.lawful_curve_volume z v hv t]

end SixBirdsQGGR.Continuum.C2MassRefinement


noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace SixBirdsQGGR.Continuum.C2MassRefinement
open C2EFVolumeCells

def Test (L : ℝ) (f : Coord → ℝ) : Prop :=
  Continuous f ∧ (∀ x,|f x|≤1) ∧ (∀ x y,|f x-f y|≤L*dist x y)

theorem test_integrable {L : ℝ} {f : Coord → ℝ} (hf : Test L f)
    (μ : Measure Coord) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hf.2.1 x)

theorem cell_real_total (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) :
    (cellMeasure m w a).real univ=w := by
  rw [measureReal_def,cellMeasure_total m hw a,ENNReal.toReal_ofReal hw.1.le]

def localReturned (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) : Measure Coord :=
  (localMeasure m w a n).map (localEmbedding w a n)
instance localReturnedFinite (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) : IsFiniteMeasure (localReturned m w a n) := by
  dsimp [localReturned]; infer_instance
instance embeddedFinite (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) : IsFiniteMeasure (embeddedMeasure m z n) := by
  dsimp [embeddedMeasure]; infer_instance
instance uniformProbability (n : ℕ) : IsProbabilityMeasure (uniformGrid n) := by
  dsimp [uniformGrid]; infer_instance

def qMoment (m : ℝ → ℝ) (w a : ℝ) (n : ℕ) (f : Coord → ℝ) : ℝ :=
  ∫ x,f (gridPoint w a n (quantize w a n x)) ∂cellMeasure m w a
def uMoment (w a : ℝ) (n : ℕ) (f : Coord → ℝ) : ℝ :=
  ∫ i,f (gridPoint w a n i) ∂uniformGrid n

theorem raw_quantized_error (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ)
    {L : ℝ} (hL : 0≤L) {f : Coord → ℝ} (hf : Test L f) :
    |qMoment m w a n f-(∫ x,f x ∂cellMeasure m w a)|≤w*(2*L/(N n:ℝ)) := by
  have hi := test_integrable hf (cellMeasure m w a)
  have hmeas : Measurable (fun x => f (gridPoint w a n (quantize w a n x))) :=
    hf.1.measurable.comp ((measurable_of_finite (gridPoint w a n)).comp (quantize_measurable w a n))
  have hiq : Integrable (fun x => f (gridPoint w a n (quantize w a n x))) (cellMeasure m w a) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hf.2.1 _)
  rw [qMoment,←integral_sub hiq hi]
  have hp : ∀ᵐ x ∂cellMeasure m w a,‖f (gridPoint w a n (quantize w a n x))-f x‖≤2*L/(N n:ℝ) := by
    filter_upwards [cellMeasure_supported m w a] with x hx
    rw [Real.norm_eq_abs]
    calc
      _ ≤ L*dist (gridPoint w a n (quantize w a n x)) x := hf.2.2 _ _
      _ ≤ L*(2/(N n:ℝ)) := mul_le_mul_of_nonneg_left
        (quantization_error hw a n (cell_subset_closure w a hx)) hL
      _ = 2*L/(N n:ℝ) := by ring
  have h := norm_integral_le_of_norm_le_const hp
  rw [cell_real_total m hw a] at h
  simpa [mul_comm] using h

theorem local_integral_formula (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ)
    {f : Coord → ℝ} (hf : Continuous f) :
    (∫ x,f x ∂localReturned m w a n)=
      (1-2/(N n:ℝ))*qMoment m w a n f+
        (w/(N n:ℝ))*f (anchor a)+(w/(N n:ℝ))*uMoment w a n f := by
  have hN := N_real_positive n
  have hN4 : (4:ℝ)≤(N n:ℝ) := by exact_mod_cast N_bound n
  have hc : 0≤1-2/(N n:ℝ) := by apply sub_nonneg.mpr; apply (div_le_one hN).mpr; linarith
  have hb : 0≤w/(N n:ℝ) := div_nonneg hw.1.le hN.le
  rw [localReturned,integral_map_of_stronglyMeasurable (measurable_of_finite _) hf.stronglyMeasurable]
  have hiq : Integrable (fun e => f (localEmbedding w a n e)) (quantizedLocal m w a n) := .of_finite
  have hia : Integrable (fun e => f (localEmbedding w a n e)) (Measure.dirac none) := .of_finite
  have hiu : Integrable (fun e => f (localEmbedding w a n e)) (uniformLocal n) := .of_finite
  rw [localMeasure,integral_add_measure
    ((hiq.smul_measure ENNReal.ofReal_ne_top).add_measure (hia.smul_measure ENNReal.ofReal_ne_top))
    (hiu.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hiq.smul_measure ENNReal.ofReal_ne_top) (hia.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hb,smul_eq_mul]
  rw [quantizedLocal,integral_map_of_stronglyMeasurable (option_quantizer_measurable w a n)
    (measurable_of_finite _).stronglyMeasurable,
    uniformLocal,integral_map_of_stronglyMeasurable (measurable_of_finite some)
      (measurable_of_finite _).stronglyMeasurable]
  simp [qMoment,uMoment,localEmbedding]

/-- Exact raw estimate for one actual geometric cell. Both w/N source terms
are charged; the target measure is never posterior-normalized or rescaled. -/
theorem local_raw_error (m : ℝ → ℝ) {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) (n : ℕ)
    {L : ℝ} (hL : 0≤L) {f : Coord → ℝ} (hf : Test L f) :
    |(∫ x,f x ∂localReturned m w a n)-(∫ x,f x ∂cellMeasure m w a)|≤w*(2*L+4)/(N n:ℝ) := by
  let c := 1-2/(N n:ℝ)
  let b := w/(N n:ℝ)
  let q := qMoment m w a n f
  let u := uMoment w a n f
  let t := ∫ x,f x ∂cellMeasure m w a
  let A := f (anchor a)
  have hN := N_real_positive n
  have hN4 : (4:ℝ)≤(N n:ℝ) := by exact_mod_cast N_bound n
  have hc : 0≤c ∧ c≤1 := by dsimp [c]; constructor <;> field_simp <;> nlinarith
  have hb : 0≤b := div_nonneg hw.1.le hN.le
  have hq : |q-t|≤w*(2*L/(N n:ℝ)) := raw_quantized_error m hw a n hL hf
  have ht : |t|≤w := by
    have h := norm_integral_le_of_norm_le_const (μ:=cellMeasure m w a) (f:=f)
      (C:=1) (ae_of_all _ fun x => by simpa using hf.2.1 x)
    simpa [cell_real_total m hw a] using h
  have hu : |u|≤1 := by
    have h := norm_integral_le_of_norm_le_const (μ:=uniformGrid n) (f:=fun i => f (gridPoint w a n i))
      (C:=1) (ae_of_all _ fun i => by simpa using hf.2.1 _)
    simpa [u,uMoment,measureReal_def] using h
  have hA : |A|≤1 := hf.2.1 _
  rw [local_integral_formula m hw a n hf.1]
  change |c*q+b*A+b*u-t|≤_
  have he : c*q+b*A+b*u-t=c*(q-t)+b*A+b*u-(2/(N n:ℝ))*t := by dsimp [c]; ring
  rw [he]
  calc
    _ ≤ |c*(q-t)|+|b*A|+|b*u|+|(2/(N n:ℝ))*t| := by
      have h1 := abs_add_le (c*(q-t)) (b*A)
      have h2 := abs_add_le (c*(q-t)+b*A) (b*u)
      have h3 := abs_sub (c*(q-t)+b*A+b*u) ((2/(N n:ℝ))*t)
      linarith
    _ = c*|q-t|+b*|A|+b*|u|+(2/(N n:ℝ))*|t| := by
      simp only [abs_mul,abs_of_nonneg hc.1,abs_of_nonneg hb,
        abs_of_nonneg (show 0≤2/(N n:ℝ) by positivity)]
    _ ≤ c*(w*(2*L/(N n:ℝ)))+b+b+(2/(N n:ℝ))*w := by
      have hA' : b*|A|≤b := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hA hb
      have hu' : b*|u|≤b := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hb
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq hc.1) hA') hu')
        (mul_le_mul_of_nonneg_left ht (by positivity))
    _ ≤ w*(2*L+4)/(N n:ℝ) := by
      have hp : 0≤w*(2*L/(N n:ℝ)) :=
        mul_nonneg hw.1.le (div_nonneg (mul_nonneg (by norm_num) hL) hN.le)
      have hh : c*(w*(2*L/(N n:ℝ)))≤w*(2*L/(N n:ℝ)) :=
        mul_le_of_le_one_left hp hc.2
      calc
        _ ≤ w*(2*L/(N n:ℝ))+b+b+(2/(N n:ℝ))*w := by linarith
        _ = w*(2*L+4)/(N n:ℝ) := by dsimp [b]; ring

theorem embedded_disintegration (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) :
    embeddedMeasure m z n=localReturned m z.1 (-1) n+localReturned m (2*z.2) 0 n := by
  rw [embeddedMeasure,fineMeasure,Measure.map_add _ _ (measurable_of_finite _),
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1 <;> congr 1 <;> funext e <;>
    simp [Function.comp_def,fineEmbedding,labelOffset,D3CountingMatter.atomMass,localReturned]

theorem raw_refinement_error (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {L : ℝ} (hL : 0≤L)
    {f : Coord → ℝ} (hf : Test L f) :
    |(∫ x,f x ∂embeddedMeasure m z n)-(∫ x,f x ∂targetMeasure m z)|≤
      (z.1+2*z.2)*(2*L+4)/(N n:ℝ) := by
  have h0 := local_raw_error m (chart_mass hz 0) (-1) n hL hf
  have h1 := local_raw_error m (chart_mass hz 1) 0 n hL hf
  rw [embedded_disintegration,integral_add_measure (test_integrable hf _) (test_integrable hf _),
    targetMeasure,integral_add_measure (test_integrable hf _) (test_integrable hf _)]
  have he : ∀ a b c d : ℝ,(a+b)-(c+d)=(a-c)+(b-d) := by intros; ring
  rw [he]
  exact (abs_add_le _ _).trans (by simpa [D3CountingMatter.atomMass,add_div,add_mul] using add_le_add h0 h1)

/-- This single bound is uniform over the whole open chart, including masses
arbitrarily close to zero. No smaller interior box or minimum mass is imposed. -/
theorem chart_uniform_error (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {L : ℝ} (hL : 0≤L)
    {f : Coord → ℝ} (hf : Test L f) :
    |(∫ x,f x ∂embeddedMeasure m z n)-(∫ x,f x ∂targetMeasure m z)|≤3*(2*L+4)/(N n:ℝ) := by
  exact (raw_refinement_error m hz n hL hf).trans (by
    apply div_le_div_of_nonneg_right _ (N_real_positive n).le
    exact mul_le_mul_of_nonneg_right (by linarith [hz.2.1,hz.2.2.2]) (by linarith))

theorem uniform_raw_return (m : ℝ → ℝ) {L : ℝ} (hL : 0≤L) :
    ∀ ε>0,∃ n₀:ℕ,∀ n≥n₀,∀ z:D3CountingMatter.Parameter, D3CountingMatter.chart z →
      ∀ f:Coord→ℝ,Test L f →
        |(∫ x,f x ∂embeddedMeasure m z n)-(∫ x,f x ∂targetMeasure m z)|<ε := by
  intro ε hε
  have hlim : Tendsto (fun n => 3*(2*L+4)/(N n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 2).2
      (tendsto_const_div_atTop_nhds_zero_nat (3*(2*L+4)/2:ℝ))
    convert h using 1
    ext n
    simp only [N,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,div_div]
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  refine ⟨n₀,?_⟩
  intro n hnn z hz f hf
  exact (chart_uniform_error m hz n hL hf).trans_lt (hn n hnn)

end SixBirdsQGGR.Continuum.C2MassRefinement


/- SOURCE ONLY. Probability normalization below is only for a quantum ket.
The raw geometric/source measures remain those of ExactMassSource unchanged. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Continuum.C2MassRefinement

def rawWeight (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : ℝ :=
  (fineMeasure m z n).real {e}
def probabilityWeight (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : ℝ :=
  rawWeight m z n e/D3CountingMatter.volume z

theorem rawWeight_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : ∑ e,rawWeight m z n e=D3CountingMatter.volume z := by
  have h := sum_measureReal_singleton (μ:=fineMeasure m z n) (Finset.univ : Finset (Fine n))
  simpa [rawWeight,measureReal_def,fine_total_original m hz n,
    ENNReal.toReal_ofReal (show 0≤D3CountingMatter.volume z by
      rw [D3CountingMatter.volume_eq]; linarith [hz.1,hz.2.2.1])] using h

theorem volume_positive {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z) :
    0<D3CountingMatter.volume z := by
  rw [D3CountingMatter.volume_eq]
  linarith [hz.1,hz.2.2.1]

theorem probabilityWeight_positive (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Fine n) : 0<probabilityWeight m z n e := by
  change 0<(fineMeasure m z n {e}).toReal/D3CountingMatter.volume z
  exact div_pos (ENNReal.toReal_pos (ne_of_gt (fine_atom_positive m hz n e)) (by finiteness)) (volume_positive hz)

theorem probabilityWeight_sum (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : ∑ e,probabilityWeight m z n e=1 := by
  simp only [probabilityWeight]
  rw [←Finset.sum_div,rawWeight_sum m hz n,div_self (ne_of_gt (volume_positive hz))]

def refinedKet (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (n : ℕ) (e : Fine n) : ℂ :=
  (Real.sqrt (probabilityWeight m z n e):ℂ)

theorem refinedKet_Born (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Fine n) :
    refinedKet m z n e*star (refinedKet m z n e)=(probabilityWeight m z n e:ℂ) := by
  simp [refinedKet,Complex.star_def,←Complex.ofReal_mul,
    Real.mul_self_sqrt (probabilityWeight_positive m hz n e).le]

/-- This exactly pays the normalization hypothesis of the earlier generic
labelLift isometry/cut construction; no all-antichain certificate follows. -/
theorem refinedKet_normalized (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : ∑ e,refinedKet m z n e*star (refinedKet m z n e)=1 := by
  simp_rw [refinedKet_Born m hz n]
  simpa only [←Complex.ofReal_sum,probabilityWeight_sum m hz n,Complex.ofReal_one]

def samplingDensity (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : Density (Fine n) :=
  Density.pure (refinedKet m z n) (refinedKet_normalized m hz n)
def jointState (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :=
  (D3CountingMatter.fullState z.1 z.2).tensor (samplingDensity m hz n)

theorem jointState_recovers_original (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    partialTraceRight (jointState m hz n).matrix=(D3CountingMatter.fullState z.1 z.2).matrix := by
  ext a b
  change (∑ e,(D3CountingMatter.fullState z.1 z.2).matrix a b*(samplingDensity m hz n).matrix e e)=_
  rw [←Finset.mul_sum]
  change (D3CountingMatter.fullState z.1 z.2).matrix a b*Matrix.trace (samplingDensity m hz n).matrix=_
  rw [(samplingDensity m hz n).trace_one,mul_one]

theorem raw_mass_from_sampling_Born (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Fine n) :
    rawWeight m z n e=D3CountingMatter.volume z*((samplingDensity m hz n).matrix e e).re := by
  change rawWeight m z n e=D3CountingMatter.volume z*
    (refinedKet m z n e*star (refinedKet m z n e)).re
  rw [refinedKet_Born m hz n]
  simp only [Complex.ofReal_re,probabilityWeight]
  field_simp [ne_of_gt (volume_positive hz)]
  <;> ring

end SixBirdsQGGR.Continuum.C2MassRefinement

#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.radial_geometry
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.rFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.φFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.rawFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.raw_is_open_cell_restriction
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cellBorel_is_restriction
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.pack_preimage_cell
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cellMeasure_is_restriction
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.actual_cell_density
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_density_integrable
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.borelFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cellFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_product_integral
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_radial_integral
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_density_integral_eq_cellIntegral
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cellBorel_total
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cellMeasure_total
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cellMeasure_supported
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.gridNonempty
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.N_bound
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.N_positive
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.N_real_positive
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.grid_card
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.width_bounds
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_subset_closure
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.anchor_in_cell
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.gridPoint_bounds
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.gridPoint_in_cell
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.gridPoint_injective
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.grid_avoids_anchor_time
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.quantize_measurable
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.clamped_midpoint_error
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.quantization_error
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.localMeasurable
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.localMeasurableSingleton
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.chart_mass
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.localEmbedding_in_cell
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_is_regular
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fineEmbedding_regular
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.localEmbedding_injective
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fineEmbedding_injective
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fine_anchor_exact
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.anchor_induced_order
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.option_quantizer_measurable
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.uniformGridFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.quantizedFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.uniformLocalFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.localFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.local_total
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.local_anchor_mass
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.local_atom_positive
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fineFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.targetFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.exact_coarse_pushforward
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.exact_coarse_observables
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.anchor_label_section
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fine_total_original
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fine_card
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.fine_atom_positive
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.target_total_original
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.exact_fixed_volume_return
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.test_integrable
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.cell_real_total
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.localReturnedFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.embeddedFinite
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.uniformProbability
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.raw_quantized_error
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.local_integral_formula
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.local_raw_error
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.embedded_disintegration
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.raw_refinement_error
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.chart_uniform_error
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.uniform_raw_return
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.rawWeight_sum
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.volume_positive
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.probabilityWeight_positive
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.probabilityWeight_sum
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.refinedKet_Born
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.refinedKet_normalized
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.jointState_recovers_original
#print axioms SixBirdsQGGR.Continuum.C2MassRefinement.raw_mass_from_sampling_Born
