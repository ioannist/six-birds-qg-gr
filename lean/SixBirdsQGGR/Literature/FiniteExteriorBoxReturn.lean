import SixBirdsQGGR.Literature.ActualJointGeneratorReturn
import SixBirdsQGGR.Literature.FlatMovingSourceDetector

/-! P6325 SOURCE. ROOT is sole compiler. Actual finite exterior spatial cells.
No target evolution, amplitude, integral identity or density is supplied as data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators TensorProduct InnerProductSpace

namespace SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualJointSourceContraction ActualJointGeneratorReturn

/-- Exterior legs precede the existing source legs. The length d+e makes
the successor equation definitionally the accepted recursive Joint carrier. -/
def stack {α : Type} (d : ℕ) :
    (e : ℕ) → (Fin e → α) → (Fin d → α) → Fin (d+e) → α :=
  @Nat.rec (fun e => (Fin e → α) → (Fin d → α) → Fin (d+e) → α)
    (fun _ f => f)
    (fun _ previous g f => Fin.cases (g 0) (previous (fun i => g i.succ) f))

theorem stack_map {α β : Type} (F : α → β) (d : ℕ) :
    ∀ e (g : Fin e → α) (f : Fin d → α),
    (fun j => F (stack d e g f j))=stack d e (fun j => F (g j)) (fun j => F (f j))
  | 0,_,_ => rfl
  | e+1,g,f => by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact congrFun (stack_map F d e (fun j => g j.succ) f) i

theorem stack_prod {α : Type} [CommMonoid α] (d : ℕ) :
    ∀ e (g : Fin e → α) (f : Fin d → α),
    (∏ j,stack d e g f j)=(∏ j,g j)*(∏ j,f j)
  | 0,g,f => by simp (config := {congrConsts := false}) [stack]
  | e+1,g,f => by
    calc
      (∏ j,stack d (e+1) g f j)=
          stack d (e+1) g f 0 * ∏ j : Fin (d+e),stack d (e+1) g f j.succ :=
        Fin.prod_univ_succ (fun j : Fin ((d+e)+1) => stack d (e+1) g f j)
      _=(∏ j,g j)*(∏ j,f j) := by
        change g 0*(∏ j,stack d e (fun j => g j.succ) f j)=_
        rw [stack_prod,Fin.prod_univ_succ,mul_assoc]

theorem stack_sum {α : Type} [AddCommMonoid α] (d : ℕ) :
    ∀ e (g : Fin e → α) (f : Fin d → α),
    (∑ j,stack d e g f j)=(∑ j,g j)+(∑ j,f j)
  | 0,g,f => by simp (config := {congrConsts := false}) [stack]
  | e+1,g,f => by
    calc
      (∑ j,stack d (e+1) g f j)=
          stack d (e+1) g f 0 + ∑ j : Fin (d+e),stack d (e+1) g f j.succ :=
        Fin.sum_univ_succ (fun j : Fin ((d+e)+1) => stack d (e+1) g f j)
      _=(∑ j,g j)+(∑ j,f j) := by
        change g 0+(∑ j,stack d e (fun j => g j.succ) f j)=_
        rw [stack_sum,Fin.sum_univ_succ,add_assoc]

theorem stack_tail_injective {α : Type} (d : ℕ) :
    ∀ e (g : Fin e → α) (f h : Fin d → α),
    stack d e g f=stack d e g h → f=h
  | 0,_,_,_,hh => hh
  | e+1,g,f,h,hh =>
    stack_tail_injective d e (fun j => g j.succ) f h
      (funext fun i => congrFun hh i.succ)

/-- Only geometric/measurable data. Arbitrary finite positive-volume cells,
including genuine exterior cells, are allowed; no ball label is imposed. -/
structure Partition (n : ℕ) where
  cell : Fin n → Set Source.Space
  measurable : ∀ j,MeasurableSet (cell j)
  finite : ∀ j,volume (cell j)≠⊤
  positive : ∀ j,volume (cell j)≠0
  disjoint : ∀ j k,j≠k → Disjoint (cell j) (cell k)

namespace Partition
variable {n : ℕ} (q : Partition n)
def mass (j : Fin n) : ℝ := (volume (q.cell j)).toReal
theorem mass_pos (j : Fin n) : 0 < q.mass j :=
  ENNReal.toReal_pos (q.positive j) (q.finite j)
def raw (j : Fin n) (x : Source.Space) : ℂ :=
  (q.cell j).indicator (fun _ => 1/(Real.sqrt (q.mass j):ℂ)) x
def mode (j : Fin n) : SourceModeFockIsometry.OneParticle :=
  indicatorConstLp (s:=q.cell j) 2 (q.measurable j) (q.finite j)
    (1/(Real.sqrt (q.mass j):ℂ))
theorem mode_coe (j : Fin n) :
    (q.mode j : Source.Space → ℂ)=ᵐ[volume] q.raw j := indicatorConstLp_coeFn
theorem mode_norm (j : Fin n) : ‖q.mode j‖=1 := by
  rw [mode,norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  change ‖(1/(Real.sqrt (q.mass j):ℂ))‖*q.mass j^(1/(2:ℝ))=1
  rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_eq_rpow]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (q.mass_pos j)).ne'
theorem modes_orthonormal : Orthonormal ℂ q.mode := by
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hjk : j=k
  · subst k
    simp (config := {congrConsts := false}) [inner_self_eq_norm_sq_to_K,mode_norm]
  · rw [if_neg hjk,L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [q.mode_coe j,q.mode_coe k] with x hj hk
    rw [hj,hk]
    by_cases hx : x∈q.cell j
    · have hy : x∉q.cell k := fun hy => Set.disjoint_left.mp (q.disjoint j k hjk) hx hy
      simp (config := {congrConsts := false}) [raw,hx,hy]
    · simp (config := {congrConsts := false}) [raw,hx]

def potential (R G M : ℝ) (centers : Fin 4 → Source.Space) (j : Fin n) : ℝ :=
  (∫ x in q.cell j,Source.potential G M R centers x)/q.mass j
theorem potential_integrable {R G M : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin n) :
    IntegrableOn (Source.potential G M R centers) (q.cell j) volume := by
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.2 (q.finite j))
    (Source.potential_measurable G M R centers).aestronglyMeasurable.restrict (3*G*M/R)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact Source.potential_abs_upper centers hG hM hR x
theorem potential_bounds {R G M : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin n) :
    -3*G*M/R≤q.potential R G M centers j ∧ q.potential R G M centers j≤0 := by
  have hm := q.mass_pos j
  have hi : (∫ x in q.cell j,Source.potential G M R centers x)≤0 :=
    integral_nonpos (fun x => Source.potential_nonpositive centers hG hM hR x)
  have hn := norm_setIntegral_le_of_norm_le_const
    (f:=Source.potential G M R centers) (C:=3*G*M/R)
    (lt_top_iff_ne_top.2 (q.finite j))
    (fun x (_ : x∈q.cell j) => by
      rw [Real.norm_eq_abs]
      exact Source.potential_abs_upper centers hG hM hR x)
  have ha : |q.potential R G M centers j|≤3*G*M/R := by
    rw [potential,abs_div,abs_of_pos hm]
    apply (div_le_iff₀ hm).2
    simpa (config := {congrConsts := false}) [Real.norm_eq_abs,mass,measureReal_def] using hn
  exact ⟨by simpa (config := {congrConsts := false}) only [neg_mul,neg_div]
      using (abs_le.mp ha).1,div_nonpos_of_nonpos_of_nonneg hi hm.le⟩

def physicalCells {R G M m c hbar : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) (j : Fin n) : Cell where
  m := m
  c := c
  hbar := hbar
  Phi := q.potential R G M centers j
  hm := hm
  hc := hc
  hhbar := hhbar
  hweak := by
    have hb := (q.potential_bounds centers hG hM hR j).1
    have hh : -(c^2)/4 < -(3*G*M/R) := by
      simpa (config := {congrConsts := false}) only [neg_div] using neg_lt_neg hweak
    apply lt_of_lt_of_le hh
    simpa (config := {congrConsts := false}) only [neg_mul,neg_div] using hb
  hPhi := (q.potential_bounds centers hG hM hR j).2
end Partition

variable {d e : ℕ} {R : ℝ} {centers : Fin 4 → Source.Space}

/-- Exact enclosing finite region and its exterior partition. `box` may be
a rectangular box; no regularity or mesh assumption is required by the finite
return. Literal coverage, including source boundaries, is explicit. -/
structure BoxPartition (p : BallPartition R centers (Fin d)) (e : ℕ) where
  box : Set Source.Space
  measurableBox : MeasurableSet box
  finiteBox : volume box≠⊤
  containsClosures : ∀ j,closure (Metric.ball (centers j) R)⊆box
  exterior : Partition e
  outside : ∀ j k,Disjoint (exterior.cell j) (Metric.ball (centers k) R)
  cover : ∀ x,x∈box ↔ (∃ j,x∈Metric.ball (centers j) R) ∨ ∃ j,x∈exterior.cell j

def sourcePartition (p : BallPartition R centers (Fin d)) : Partition d where
  cell := p.cell
  measurable := p.measurable
  finite j := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono (p.inBall j))
  positive := p.nonzero
  disjoint := p.disjoint

theorem stack_forall {α : Type} (P : α → Prop) (d : ℕ) :
    ∀ e (g : Fin e → α) (f : Fin d → α),
    (∀ j,P (g j)) → (∀ j,P (f j)) → ∀ j,P (stack d e g f j)
  | 0,_,_,_,hf => hf
  | e+1,g,f,hg,hf => Fin.cases (hg 0)
      (stack_forall P d e (fun j => g j.succ) f (fun j => hg j.succ) hf)

private theorem stack_disjoint (d : ℕ) :
    ∀ e (g : Fin e → Set Source.Space) (f : Fin d → Set Source.Space),
    (∀ j k,j≠k → Disjoint (g j) (g k)) →
    (∀ j k,j≠k → Disjoint (f j) (f k)) →
    (∀ j k,Disjoint (g j) (f k)) →
    ∀ j k,j≠k → Disjoint (stack d e g f j) (stack d e g f k)
  | 0,_,_,_,hf,_,j,k,hjk => hf j k hjk
  | e+1,g,f,hg,hf,hd,j,k,hjk => by
    have hh : ∀ i,Disjoint (g 0) (stack d e (fun j => g j.succ) f i) :=
      stack_forall (fun s => Disjoint (g 0) s) d e (fun j => g j.succ) f
        (fun j => hg 0 j.succ (fun h => Fin.succ_ne_zero j h.symm)) (hd 0)
    revert hjk
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun k _ => hh k) k
      intro h
      exact False.elim (h rfl)
    · refine Fin.cases (fun _ => (hh j).symm) (fun k hjk => ?_) k
      exact stack_disjoint d e (fun j => g j.succ) f
        (fun j k h => hg j.succ k.succ (fun h' => h (Fin.succ_injective _ h')))
        hf (fun j k => hd j.succ k) j k (fun h => hjk (congrArg Fin.succ h))

def joinPartition (q : Partition e) (s : Partition d)
    (hd : ∀ j k,Disjoint (q.cell j) (s.cell k)) : Partition (d+e) where
  cell := stack d e q.cell s.cell
  measurable := stack_forall MeasurableSet d e q.cell s.cell q.measurable s.measurable
  finite := stack_forall (fun u => volume u≠⊤) d e q.cell s.cell q.finite s.finite
  positive := stack_forall (fun u => volume u≠0) d e q.cell s.cell q.positive s.positive
  disjoint := stack_disjoint d e q.cell s.cell q.disjoint s.disjoint hd

def BoxPartition.full {p : BallPartition R centers (Fin d)} (b : BoxPartition p e) :
    Partition (d+e) :=
  joinPartition b.exterior (sourcePartition p)
    (fun j k => (b.outside j (p.label k)).mono_right (p.inBall k))

theorem stack_exists {α : Type} (P : α → Prop) (d : ℕ) :
    ∀ e (g : Fin e → α) (f : Fin d → α),
    (∃ j,P (stack d e g f j)) ↔ (∃ j,P (g j)) ∨ ∃ j,P (f j)
  | 0,g,f => by simp (config := {congrConsts := false}) [stack]
  | e+1,g,f => by
    rw [show (∃ j,P (stack d (e+1) g f j)) ↔
      (P (stack d (e+1) g f 0) ∨ ∃ j : Fin (d+e),P (stack d (e+1) g f j.succ))
      from Fin.exists_fin_succ]
    change (P (g 0) ∨ ∃ j:Fin (d+e),P (stack d e (fun i => g i.succ) f j)) ↔ _
    rw [stack_exists,Fin.exists_fin_succ]
    simp only [or_assoc]

theorem full_covers_box {p : BallPartition R centers (Fin d)} (b : BoxPartition p e)
    (x : Source.Space) : x∈b.box ↔ ∃ j,x∈b.full.cell j := by
  rw [b.cover]
  change _ ↔ ∃ j,x∈stack d e b.exterior.cell p.cell j
  rw [stack_exists (fun U : Set Source.Space => x∈U) d e b.exterior.cell p.cell]
  constructor
  · rintro (⟨j,hj⟩ | he)
    · obtain ⟨k,_,hk⟩ := (p.cover j x).1 hj
      exact Or.inr ⟨k,hk⟩
    · exact Or.inl he
  · rintro (he | ⟨k,hk⟩)
    · exact Or.inr he
    · exact Or.inl ⟨p.label k,p.inBall k hk⟩

/-- Nonvacuity: a concrete complement cell in a finite enclosing region.
The remote test ball is geometry only; it proves strictly positive exterior
volume without introducing any stronger physical or success assumption. -/
def canonicalBox (p : BallPartition R centers (Fin d)) (hR : 0 < R)
    (z : Source.Space) (hfar : ∀ j,2*R<dist z (centers j)) : BoxPartition p 1 := by
  let L := 1+R+‖z‖+∑ j,‖centers j‖
  let B : Set Source.Space := {x | ∀ i:Fin 3,‖x i‖≤L}
  have hL : 0 < L := by
    dsimp [L]
    positivity
  have hBmeas : MeasurableSet B := by
    have heq : B=(⋂ i:Fin 3,{x:Source.Space | ‖x i‖≤L}) := by
      ext x
      simp only [B,Set.mem_setOf_eq,Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).norm continuous_const).measurableSet)
  have hBbound : B⊆Metric.closedBall (0:Source.Space) (3*L) := by
    intro x hx
    have hs : ‖x‖^2≤3*L^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _≤∑ i:Fin 3,L^2 := by
          apply Finset.sum_le_sum
          intro i _
          gcongr
          exact hx i
        _=3*L^2 := by simp (config := {congrConsts := false})
    change dist x 0≤3*L
    rw [dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg x) (by positivity : 0≤3*L)).1
    nlinarith [sq_nonneg L]
  have hBfinite : volume B≠⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hBbound)
  let U := {x | ∃ j:Fin 4,x∈Metric.ball (centers j) R}
  have hU : MeasurableSet U := by
    have heq : U=(⋃ j:Fin 4,Metric.ball (centers j) R) := by
      ext x
      simp only [U,Set.mem_setOf_eq,Set.mem_iUnion]
    rw [heq]
    exact MeasurableSet.iUnion (fun _ => measurableSet_ball)
  have hsum (j : Fin 4) : ‖centers j‖≤∑ k,‖centers k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (centers k)) (Finset.mem_univ j)
  have hcent (j : Fin 4) : closure (Metric.ball (centers j) R)⊆B := by
    intro x hx
    have hclosed : closure (Metric.ball (centers j) R)⊆Metric.closedBall (centers j) R :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hdist := hclosed hx
    have hnorm : ‖x‖≤‖x-centers j‖+‖centers j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-centers j) (centers j)
    have hxc : ‖x-centers j‖≤R := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hdist
    have hxl : ‖x‖≤L := by
      dsimp [L]
      linarith [hsum j,norm_nonneg z]
    exact fun i => (PiLp.norm_apply_le x i).trans hxl
  have hremote : Metric.ball z R⊆B \ U := by
    intro x hx
    have hdist : dist x z<R := hx
    have hnorm : ‖x‖≤‖x-z‖+‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (x-z) z
    have hB : x∈B := by
      have hxr : ‖x-z‖<R := by simpa only [dist_eq_norm] using hdist
      have hxl : ‖x‖≤L := by
        dsimp [L]
        linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (centers j))]
      exact fun i => (PiLp.norm_apply_le x i).trans hxl
    refine ⟨hB,?_⟩
    rintro ⟨j,hj⟩
    have hd := dist_triangle z x (centers j)
    have hh : dist x (centers j)<R := hj
    rw [dist_comm z x] at hd
    linarith [hfar j]
  have hpos : volume (B \ U)≠0 := by
    intro hz
    have hzero : volume (Metric.ball z R)=0 :=
      le_antisymm ((measure_mono hremote).trans (le_of_eq hz)) (zero_le _)
    have hv := Source.actual_ball_volume hR z
    rw [measureReal_def,hzero,ENNReal.toReal_zero] at hv
    linarith [Source.ballVolume_positive hR]
  exact
    { box := B
      measurableBox := hBmeas
      finiteBox := hBfinite
      containsClosures := hcent
      exterior :=
        { cell := fun _ => B \ U
          measurable := fun _ => hBmeas.diff hU
          finite := fun _ => ne_top_of_le_ne_top hBfinite (measure_mono diff_subset)
          positive := fun _ => hpos
          disjoint := fun j k hjk => False.elim (hjk (Subsingleton.elim _ _)) }
      outside := by
        intro j k
        apply Set.disjoint_left.2
        intro x hx hk
        exact hx.2 ⟨k,hk⟩
      cover := by
        intro x
        constructor
        · intro hx
          by_cases hu : x∈U
          · exact Or.inl hu
          · exact Or.inr ⟨0,hx,hu⟩
        · rintro (⟨j,hj⟩ | ⟨j,hj⟩)
          · exact hcent j (subset_closure hj)
          · exact hj.1 }

theorem exists_box (p : BallPartition R centers (Fin d)) (hR : 0 < R) :
    Nonempty (BoxPartition p 1) := by
  obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ Source.Space (2*R+∑ j,‖centers j‖)
  refine ⟨canonicalBox p hR z (fun j => ?_)⟩
  have hj : ‖centers j‖≤∑ k,‖centers k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (centers k)) (Finset.mem_univ j)
  have ht : ‖z‖≤‖z-centers j‖+‖centers j‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-centers j) (centers j)
  rw [dist_eq_norm]
  linarith

end SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators TensorProduct InnerProductSpace

namespace SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualPairOrbit.FieldHilbertJoin
open ActualJointSourceContraction ActualJointGeneratorReturn

variable {d e k : ℕ} {R : ℝ} {centers : Fin 4 → Source.Space}

theorem stack_zip {α β γ : Type} (F : α → β → γ) (d : ℕ) :
    ∀ e (g : Fin e → α) (f : Fin d → α) (v : Fin e → β) (u : Fin d → β),
    (fun j => F (stack d e g f j) (stack d e v u j))=
      stack d e (fun j => F (g j) (v j)) (fun j => F (f j) (u j))
  | 0,_,_,_,_ => rfl
  | e+1,g,f,v,u => by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact congrFun (stack_zip F d e (fun j => g j.succ) f (fun j => v j.succ) u) i

def allCells (src : Fin d → Cell) (ext : Fin e → Cell) : Fin (d+e) → Cell :=
  stack d e ext src
def extendCount (n : Fin d → ℕ) : Fin (d+e) → ℕ :=
  stack d e (fun _ => 0) n

theorem extendCount_injective : Function.Injective (extendCount (d:=d) (e:=e)) :=
  fun _ _ h => stack_tail_injective d e (fun _ => 0) _ _ h

/-- Actual exterior Hilbert curve, with every pair occupation. -/
def exteriorVacuum (ext : Fin e → Cell) (t : ℝ) : Joint e :=
  jointOrbit ext (fun _ => 0) t

/-- The epsilon-retaining product is evaluated from the actual local cells. -/
def exteriorFactor (ext : Fin e → Cell) (t : ℝ) : ℂ := vacuumProduct ext t

theorem exterior_factor_actual_printed_coordinates (ext : Fin e → Cell) (t : ℝ) :
    exteriorFactor ext t=∏ j,printedOrbit (ext j) 0 t (0,0) := by
  simp (config := {congrConsts := false}) only
    [printedOrbit_vacuum_coordinate,if_pos rfl,ite_true,pow_zero,mul_one]
  simp (config := {congrConsts := false}) only
    [exteriorFactor,vacuumProduct,cellVacuum,cellPhase_eq_scalarPhase]

theorem exterior_factor_nonzero (ext : Fin e → Cell) (t : ℝ) :
    exteriorFactor ext t≠0 := by
  change (∏ j : Fin e,cellVacuum (ext j) t)≠0
  apply Finset.prod_ne_zero_iff.2
  intro j _
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (Complex.exp_ne_zero _) (q_ne_zero (ext j) t))

theorem exterior_vacuum_bra (ext : Fin e → Cell) (t : ℝ) :
    inner ℂ (exteriorVacuum ext 0) (exteriorVacuum ext t)=exteriorFactor ext t := by
  rw [exteriorVacuum,exteriorVacuum,joint_orbit_source_bra]
  simp (config := {congrConsts := false}) [occupationProduct,exteriorFactor]

theorem exterior_factor_at_zero (ext : Fin e → Cell) : exteriorFactor ext 0=1 := by
  rw [← exterior_vacuum_bra]
  change inner ℂ (jointOrbit ext (fun _ => 0) 0) (jointOrbit ext (fun _ => 0) 0)=1
  rw [joint_orbit_inner,if_pos rfl]

theorem exterior_factor_empty (ext : Fin 0 → Cell) (t : ℝ) : exteriorFactor ext t=1 := by
  simp (config := {congrConsts := false}) [exteriorFactor,vacuumProduct]

theorem exterior_vacuum_initial (ext : Fin e → Cell) :
    exteriorVacuum ext 0=completeJoint (fun _ => lp.single 2 (0,0) 1) :=
  jointOrbit_initial ext (fun _ => 0)

theorem exterior_vacuum_dynamics (ext : Fin e → Cell) (hbar : ℝ)
    (hhbar : ∀ j,(ext j).hbar=hbar) (t : ℝ) :
    HasDerivAt (exteriorVacuum ext) (jointDerivative ext (fun _ => 0) t) t ∧
    JointGeneratorGraph ext (exteriorVacuum ext t)
      (((hbar:ℂ)*Complex.I) • jointDerivative ext (fun _ => 0) t) :=
  ⟨jointOrbit_hasDerivAt ext (fun _ => 0) t,
    jointOrbit_strong_equation ext hbar hhbar (fun _ => 0) t⟩

theorem exterior_vacuum_norm (ext : Fin e → Cell) (t : ℝ) :
    ‖exteriorVacuum ext t‖=1 := by
  have hh := joint_orbit_inner ext (fun _ => 0) (fun _ => 0) t
  rw [if_pos rfl,inner_self_eq_norm_sq_to_K] at hh
  have hhC : ((‖exteriorVacuum ext t‖^2 : ℝ) : ℂ)=1 := by
    simpa only [exteriorVacuum,Complex.ofReal_pow] using hh
  have hr : ‖exteriorVacuum ext t‖^2=(1:ℝ) := by exact_mod_cast hhC
  nlinarith [norm_nonneg (exteriorVacuum ext t)]

theorem exterior_factor_bound (ext : Fin e → Cell) (t : ℝ) :
    ‖exteriorFactor ext t‖≤1 := by
  rw [← exterior_vacuum_bra]
  simpa (config := {congrConsts := false}) only [exterior_vacuum_norm,one_mul]
    using norm_inner_le_norm (𝕜:=ℂ) (exteriorVacuum ext 0) (exteriorVacuum ext t)

private theorem stacked_vacuumProduct (src : Fin d → Cell) (ext : Fin e → Cell) (t : ℝ) :
    vacuumProduct (allCells src ext) t=exteriorFactor ext t*vacuumProduct src t := by
  change (∏ j,cellVacuum (stack d e ext src j) t)=_
  rw [stack_map (fun s => cellVacuum s t),stack_prod]
  rfl

private theorem stacked_occupationProduct (src : Fin d → Cell) (ext : Fin e → Cell)
    (n : Fin d → ℕ) (t : ℝ) :
    occupationProduct (allCells src ext) (extendCount (e:=e) n) t=
      occupationProduct src n t := by
  change (∏ j,conditionalMultiplier (stack d e ext src j) t^
    (stack d e (fun _ => 0) n j))=_
  rw [stack_zip (fun s n => conditionalMultiplier s t^n),stack_prod]
  simp (config := {congrConsts := false}) [occupationProduct]

theorem extended_orbit_inner (src : Fin d → Cell) (ext : Fin e → Cell)
    (n m : Fin d → ℕ) (t : ℝ) :
    inner ℂ (jointOrbit (allCells src ext) (extendCount n) t)
      (jointOrbit (allCells src ext) (extendCount m) t)=
      inner ℂ (jointOrbit src n t) (jointOrbit src m t) := by
  rw [joint_orbit_inner,joint_orbit_inner]
  have he : extendCount (e:=e) n=extendCount m ↔ n=m :=
    ⟨fun h => extendCount_injective (d:=d) (e:=e) h,
      fun h => congrArg (extendCount (e:=e)) h⟩
  simp only [he]

/-- Computed full box vacuum/source contraction, before source superposition. -/
theorem extended_orbit_bra (src : Fin d → Cell) (ext : Fin e → Cell)
    (n m : Fin d → ℕ) (t : ℝ) :
    inner ℂ (jointOrbit (allCells src ext) (extendCount n) 0)
      (jointOrbit (allCells src ext) (extendCount m) t)=
      exteriorFactor ext t*inner ℂ (jointOrbit src n 0) (jointOrbit src m t) := by
  rw [joint_orbit_source_bra,joint_orbit_source_bra]
  have he : extendCount (e:=e) n=extendCount m ↔ n=m :=
    ⟨fun h => extendCount_injective (d:=d) (e:=e) h,
      fun h => congrArg (extendCount (e:=e)) h⟩
  simp only [he]
  by_cases h : n=m
  · subst m
    rw [if_pos rfl,if_pos rfl,stacked_vacuumProduct,stacked_occupationProduct]
    ring
  · simp (config := {congrConsts := false}) [h]

/-- Canonical algebraic finite-tensor identification: adjoin the actual
exterior vectors as tensor legs, leaving the original source tensor intact.
It is independently specified by the tensor universal map, not by amplitudes. -/
def exteriorTensor (d : ℕ) : (e : ℕ) → (Fin e → Fock) →
    JointPower d →ₗ[ℂ] JointPower (d+e) :=
  @Nat.rec (fun e => (Fin e → Fock) → JointPower d →ₗ[ℂ] JointPower (d+e))
    (fun _ => LinearMap.id)
    (fun e previous v =>
      (TensorProduct.mk ℂ Fock (JointPower (d+e)) (v 0)).comp
        (previous (fun j => v j.succ)))

theorem exteriorTensor_pure (d : ℕ) : ∀ e (v : Fin e → Fock) (u : Fin d → Fock),
    exteriorTensor d e v (jointPure d u)=jointPure (d+e) (stack d e v u)
  | 0,_,_ => rfl
  | e+1,v,u => by
    change v 0 ⊗ₜ[ℂ] exteriorTensor d e (fun j => v j.succ) (jointPure d u)=_
    rw [exteriorTensor_pure]
    rfl

theorem extended_orbit_tensor (src : Fin d → Cell) (ext : Fin e → Cell)
    (n : Fin d → ℕ) (t : ℝ) :
    jointOrbit (allCells src ext) (extendCount n) t=
      (UniformSpace.Completion.toComplₗᵢ : JointPower (d+e) →ₗᵢ[ℂ] Joint (d+e))
        (exteriorTensor d e (fun j => cellVector (ext j) 0 t)
          (jointPure d (fun j => cellVector (src j) (n j) t))) := by
  change (↑(jointPure (d+e) (fun j =>
    cellVector (stack d e ext src j) (stack d e (fun _ => 0) n j) t)) : Joint (d+e))=_
  rw [stack_zip (fun s n => cellVector s n t),exteriorTensor_pure]
  rfl

variable (p : BallPartition R centers (Fin d))

def sourcePower (src : Fin d → Cell) (f : InitialSector p (k:=k)) (t : ℝ) : JointPower d :=
  ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
    jointPure d (fun j => cellVector (src j) (n.1 j) t)

theorem sourcePower_return (src : Fin d → Cell) (f : InitialSector p (k:=k)) (t : ℝ) :
    (UniformSpace.Completion.toComplₗᵢ : JointPower d →ₗᵢ[ℂ] Joint d)
      (sourcePower p src f t)=sourceJointIsometry p src t f := by
  simp (config := {congrConsts := false}) only [sourcePower,map_sum,map_smul]
  rfl

/-- This map reads the genuine source coefficients, then evolves actual
all-cell occupation inputs. The exterior initial particle count is zero. -/
def boxMap (src : Fin d → Cell) (ext : Fin e → Cell) (t : ℝ) :
    InitialSector p (k:=k) →ₗ[ℂ] Joint (d+e) where
  toFun f := ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
    jointOrbit (allCells src ext) (extendCount n.1) t
  map_add' f g := by
    simp (config := {congrConsts := false}) [inner_add_right,add_smul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp (config := {congrConsts := false}) [inner_smul_right,mul_smul,Finset.smul_sum]

theorem boxMap_inner (src : Fin d → Cell) (ext : Fin e → Cell) (t : ℝ)
    (f g : InitialSector p (k:=k)) :
    inner ℂ (boxMap p src ext t f) (boxMap p src ext t g)=inner ℂ f g := by
  rw [← joint_map_inner p src t f g]
  change inner ℂ (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • _)
    (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) g.1 • _)=
    inner ℂ (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • _)
      (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) g.1 • _)
  simp (config := {congrConsts := false}) only
    [sum_inner,inner_sum,inner_smul_left,inner_smul_right,extended_orbit_inner]

def boxIsometry (src : Fin d → Cell) (ext : Fin e → Cell) (t : ℝ) :
    InitialSector p (k:=k) →ₗᵢ[ℂ] Joint (d+e) :=
  (boxMap (k:=k) p src ext t).isometryOfInner (boxMap_inner (k:=k) p src ext t)

/-- The actual box curve IS the original source tensor with the genuine
full-pair exterior vacuum tensor adjoined, in the canonical identification.
Together with sourcePower_return this supplies the original-state bridge. -/
theorem box_tensor_return (src : Fin d → Cell) (ext : Fin e → Cell)
    (f : InitialSector p (k:=k)) (t : ℝ) :
    boxIsometry p src ext t f=
      (UniformSpace.Completion.toComplₗᵢ : JointPower (d+e) →ₗᵢ[ℂ] Joint (d+e))
        (exteriorTensor d e (fun j => cellVector (ext j) 0 t) (sourcePower p src f t)) := by
  change (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
    jointOrbit (allCells src ext) (extendCount n.1) t)=_
  simp (config := {congrConsts := false}) only [sourcePower,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro n _
  exact congrArg (fun w : Joint (d+e) => inner ℂ (sourceBasis p n) f.1 • w)
    (extended_orbit_tensor src ext n.1 t)

theorem box_sector_bra (src : Fin d → Cell) (ext : Fin e → Cell)
    (f g : InitialSector p (k:=k)) (t : ℝ) :
    inner ℂ (boxIsometry p src ext 0 f) (boxIsometry p src ext t g)=
      exteriorFactor ext t*inner ℂ (sourceJointIsometry p src 0 f)
        (sourceJointIsometry p src t g) := by
  change inner ℂ (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • _)
    (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) g.1 • _)=
    exteriorFactor ext t*inner ℂ
      (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 • _)
      (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) g.1 • _)
  simp (config := {congrConsts := false}) only
    [sum_inner,inner_sum,inner_smul_left,inner_smul_right,extended_orbit_bra,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def boxSource (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) : Joint (d+e) :=
  boxIsometry p src ext t (preparedSource p hR a b N)

/-- Removing exterior cells recovers the accepted source map literally. -/
theorem box_source_empty (hR : 0 < R) (src : Fin d → Cell) (ext : Fin 0 → Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    boxSource p hR src ext a b N t=jointSource p hR src a b N t := rfl

theorem box_original_fock_input_gram (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (a b c f : Fin 4) (N : ℕ) :
    inner ℂ (boxSource p hR src ext a b N 0) (boxSource p hR src ext c f N 0)=
      inner ℂ
        (SourceModeFockIsometry.fockWord (SourceModeFockIsometry.actualPair R (centers a) (centers b))
          (N+N) (SourceModeFockIsometry.blockWord N N))
        (SourceModeFockIsometry.fockWord (SourceModeFockIsometry.actualPair R (centers c) (centers f))
          (N+N) (SourceModeFockIsometry.blockWord N N)) := by
  rw [boxSource,boxSource,LinearIsometry.inner_map_map]
  change inner ℂ (sourceAmbient (R:=R) (centers:=centers) a b N)
    (sourceAmbient (R:=R) (centers:=centers) c f N)=_
  exact source_ambient_cross_inner a b c f N

theorem box_source_norm (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (a b : Fin 4) (hsep : 2*R<dist (centers a) (centers b)) (N : ℕ) (t : ℝ) :
    ‖boxSource p hR src ext a b N t‖=1 := by
  change ‖boxIsometry p src ext t (preparedSource p hR a b N)‖=1
  rw [LinearIsometry.norm_map]
  have hh := joint_source_norm p hR src a b hsep N t
  rw [jointSource,LinearIsometry.norm_map] at hh
  exact hh

def boxDerivative (src : Fin d → Cell) (ext : Fin e → Cell)
    (f : InitialSector p (k:=k)) (t : ℝ) : Joint (d+e) :=
  ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
    jointDerivative (allCells src ext) (extendCount n.1) t
def boxGraphTensor (src : Fin d → Cell) (ext : Fin e → Cell)
    (f : InitialSector p (k:=k)) (t : ℝ) : GraphTensor (d+e) (allCells src ext) :=
  ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
    orbitGraphTensor (allCells src ext) (extendCount n.1) t

theorem box_hasDerivAt (src : Fin d → Cell) (ext : Fin e → Cell)
    (f : InitialSector p (k:=k)) (t : ℝ) :
    HasDerivAt (fun u => boxIsometry p src ext u f) (boxDerivative p src ext f t) t := by
  change HasDerivAt
    (fun u => ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
      jointOrbit (allCells src ext) (extendCount n.1) u)
    (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
      jointDerivative (allCells src ext) (extendCount n.1) t) t
  exact HasDerivAt.fun_sum (fun n _ =>
    (jointOrbit_hasDerivAt (allCells src ext) (extendCount (e:=e) n.1) t).const_smul (inner ℂ (sourceBasis p n) f.1))

theorem box_strong_equation (src : Fin d → Cell) (ext : Fin e → Cell) (hbar : ℝ)
    (hs : ∀ j,(src j).hbar=hbar) (he : ∀ j,(ext j).hbar=hbar)
    (f : InitialSector p (k:=k)) (t : ℝ) :
    JointGeneratorGraph (allCells src ext) (boxIsometry p src ext t f)
      (((hbar:ℂ)*Complex.I) • boxDerivative p src ext f t) := by
  have hall : ∀ j,(allCells src ext j).hbar=hbar :=
    stack_forall (fun s : Cell => s.hbar=hbar) d e ext src he hs
  refine ⟨boxGraphTensor p src ext f t,?_,?_⟩
  · simp (config := {congrConsts := false}) only
      [boxGraphTensor,map_sum,map_smul,orbitGraphTensor_input]
    rfl
  · simp (config := {congrConsts := false}) only
      [boxGraphTensor,map_sum,map_smul,orbitGraphTensor_energy _ hbar hall]
    rw [boxDerivative,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact smul_comm _ _ _

/-- Initial source embedding explicitly contains the actual exterior vacuum
occupation in every exterior cell. It is not a desired amplitude definition. -/
theorem box_initial (src : Fin d → Cell) (ext : Fin e → Cell)
    (f : InitialSector p (k:=k)) :
    boxIsometry p src ext 0 f=
      ∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
        completeJoint (fun j => lp.single 2 (extendCount (e:=e) n.1 j,0) 1) := by
  change (∑ n:CountIndex d k,inner ℂ (sourceBasis p n) f.1 •
    jointOrbit (allCells src ext) (extendCount n.1) 0)=_
  simp (config := {congrConsts := false}) only [jointOrbit_initial]

def boxAmplitude (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (boxSource p hR src ext a b N 0) (boxSource p hR src ext a b N t)

theorem box_amplitude_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (a b : Fin 4) (N : ℕ) (t : ℝ) :
    boxAmplitude p hR src ext a b N t=exteriorFactor ext t*sourceAmplitude p hR src a b N t :=
  box_sector_bra p src ext (preparedSource p hR a b N) (preparedSource p hR a b N) t

end SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators TensorProduct InnerProductSpace
namespace SixBirdsQGGR.Literature.FiniteExteriorBoxReturn.Spatial
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualPairOrbit.FieldHilbertJoin ActualJointSourceContraction ActualJointGeneratorReturn
open ActualJointGeneratorReturn.Spatial

private theorem legOperator_sub_local {d : ℕ} (f : Fin d → ActualJointGeneratorReturn.Spatial.Core) (j : Fin d) (O P : End) :
    legOperator f j (O-P)=legOperator f j O-legOperator f j P := by
  calc
    _=legOperator f j (O+(-1:ℂ) • P) := congrArg (legOperator f j) (by module)
    _=legOperator f j O+(-1:ℂ) • legOperator f j P := by rw [map_add,map_smul]
    _=_ := by module

variable {d : ℕ} {R : ℝ} {centers : Fin 4 → Source.Space}
variable (q : Partition d)

/-- Squared normalized real indicator, independently specified in physical space. -/
def weight (j : Fin d) (x : Source.Space) : ℝ :=
  (q.cell j).indicator (fun _ => 1/q.mass j) x
def potentialWeight (G M : ℝ) (j : Fin d) (x : Source.Space) : ℝ :=
  (q.cell j).indicator (fun x => Source.potential G M R centers x/q.mass j) x

theorem cellRaw_square (j : Fin d) (x : Source.Space) :
    q.raw j x*q.raw j x=(weight q j x:ℂ) := by
  change ((q.cell j).indicator (fun _ => 1/(Real.sqrt (q.mass j):ℂ)) x)*
    ((q.cell j).indicator (fun _ => 1/(Real.sqrt (q.mass j):ℂ)) x)=_
  by_cases hx : x∈q.cell j
  · simp (config := {congrConsts := false}) only [weight,Set.indicator_of_mem hx]
    have hs : (Real.sqrt (q.mass j):ℂ)^2=(q.mass j:ℂ) := by
      exact_mod_cast Real.sq_sqrt (q.mass_pos j).le
    rw [one_div_mul_one_div,← pow_two,hs]
    simp (config := {congrConsts := false}) only [Complex.ofReal_div,Complex.ofReal_one]
  · simp (config := {congrConsts := false}) [weight,hx]

theorem cellRaw_cross_zero (j k : Fin d) (hjk : j≠k) (x : Source.Space) :
    q.raw j x*q.raw k x=0 := by
  change ((q.cell j).indicator (fun _ => 1/(Real.sqrt (q.mass j):ℂ)) x)*
    ((q.cell k).indicator (fun _ => 1/(Real.sqrt (q.mass k):ℂ)) x)=0
  by_cases hx : x∈q.cell j
  · have hk : x∉q.cell k := fun hk => Set.disjoint_left.mp (q.disjoint j k hjk) hx hk
    simp (config := {congrConsts := false}) [hk]
  · simp (config := {congrConsts := false}) [hx]

theorem double_field_diagonal (V : Fin d→Fin d→Joint d) (x : Source.Space) :
    (∑ j,∑ k,(q.raw j x*q.raw k x) • V j k)=
      ∑ j,(weight q j x:ℂ) • V j j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [cellRaw_square]
  · intro k _ hkj
    rw [cellRaw_cross_zero q j k hkj.symm,zero_smul]
  · simp (config := {congrConsts := false})

theorem weight_integral (j : Fin d) : (∫ x,weight q j x)=1 := by
  change (∫ x,(q.cell j).indicator (fun _ => 1/q.mass j) x)=1
  rw [integral_indicator_const _ (q.measurable j)]
  change q.mass j*(1/q.mass j)=1
  exact mul_one_div_cancel (q.mass_pos j).ne'

theorem potentialWeight_integral (G M : ℝ) (j : Fin d) :
    (∫ x,potentialWeight (R:=R) (centers:=centers) q G M j x)=q.potential R G M centers j := by
  change (∫ x,(q.cell j).indicator (fun x => Source.potential G M R centers x/q.mass j) x)=_
  rw [integral_indicator (q.measurable j),integral_div]
  rfl

theorem weight_integrable (j : Fin d) : Integrable (weight q j) := by
  apply IntegrableOn.integrable_indicator _ (q.measurable j)
  exact integrableOn_const (q.finite j)

theorem potentialWeight_integrable {G M : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (j : Fin d) : Integrable (potentialWeight (R:=R) (centers:=centers) q G M j) :=
  IntegrableOn.integrable_indicator
    ((q.potential_integrable centers hG hM hR j).div_const (q.mass j)) (q.measurable j)

/-- Literal rest-frequency spatial field polynomial applied to a pure core
tensor. Products use their ordered two-leg actions; no sum-Hamiltonian field
is supplied. All cell mode factors are the actual normalized indicators. -/
def spatialDensity (f : Fin d→ ActualJointGeneratorReturn.Spatial.Core) (G M m c hbar : ℝ) (x : Source.Space) : Joint d :=
  ((m*c^2:ℝ):ℂ) •
    (∑ j,(q.raw j x*q.raw j x) • legOperator f j SourceField.number)+
  ((4*Source.potential G M R centers x/c^2:ℝ):ℂ) •
    (∑ j,∑ k,(q.raw j x*q.raw k x) •
      (twoLeg f j k (SourceField.pi m c) (SourceField.piDagger m c)-
        ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
          twoLeg f j k (SourceField.phiDagger m hbar) (SourceField.phi m hbar)))

def freeLeg (f : Fin d→ ActualJointGeneratorReturn.Spatial.Core) (m c : ℝ) (j : Fin d) : Joint d :=
  ((m*c^2:ℝ):ℂ) • legOperator f j SourceField.number
def gravityLeg (f : Fin d→ ActualJointGeneratorReturn.Spatial.Core) (m : ℝ) (j : Fin d) : Joint d :=
  (m:ℂ) • legOperator f j (SourceField.number+1-(3:ℂ) • SourceField.pair)

/-- The literal field products diagonalize because the ACTUAL spatial
indicators are disjoint; then accepted local normal ordering is applicable. -/
theorem spatialDensity_diagonal (f : Fin d→ ActualJointGeneratorReturn.Spatial.Core) {G M m c hbar : ℝ}
    (hm : 0 < m) (hc : c≠0) (hhbar : hbar≠0) (x : Source.Space) :
    spatialDensity (R:=R) (centers:=centers) q f G M m c hbar x=
      ∑ j,((weight q j x:ℂ) • freeLeg f m c j+ (potentialWeight (R:=R) (centers:=centers) q G M j x:ℂ) • gravityLeg f m j) := by
  have hn (j : Fin d) := congrArg (legOperator f j)
    (SourceField.source_interaction_normal_order hm hc hhbar
      (Source.potential G M R centers x))
  have hlocal (j : Fin d) :
      ((4*Source.potential G M R centers x/c^2:ℝ):ℂ) •
        (legOperator f j (SourceField.pi m c*SourceField.piDagger m c)-
          ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
            legOperator f j (SourceField.phiDagger m hbar*SourceField.phi m hbar))=
      ((Source.potential G M R centers x:ℝ):ℂ) • gravityLeg f m j := by
    have hh := hn j
    change legOperator f j
      (((4*Source.potential G M R centers x/c^2:ℝ):ℂ) •
        (SourceField.pi m c*SourceField.piDagger m c-
          ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
            (SourceField.phiDagger m hbar*SourceField.phi m hbar)))=_ at hh
    rw [map_smul,legOperator_sub_local,map_smul] at hh
    simpa (config := {congrConsts := false}) only [map_smul,gravityLeg,Complex.ofReal_mul,smul_smul,mul_comm]
      using hh
  rw [spatialDensity,double_field_diagonal]
  simp (config := {congrConsts := false}) only [cellRaw_square,twoLeg,if_pos rfl,ite_true]
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm _ _ (_-_),hlocal]
  have hw : (weight q j x:ℂ)*(Source.potential G M R centers x:ℂ)=
      (potentialWeight (R:=R) (centers:=centers) q G M j x:ℂ) := by
    by_cases hx : x∈q.cell j
    · simp (config := {congrConsts := false}) only [weight,potentialWeight,Set.indicator_of_mem hx]
      push_cast
      ring
    · simp (config := {congrConsts := false}) [weight,potentialWeight,hx]
  simp (config := {congrConsts := false}) only [freeLeg,smul_smul,hw]
  module

/-- Actual Bochner spatial integral -> sum of the literal local full fields,
proved on every pure finite tensor core. No unbounded operator integral norm
or physical Hamiltonian=sum premise is introduced. -/
theorem spatial_integral_eq_local_sum (f : Fin d→ ActualJointGeneratorReturn.Spatial.Core) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : c≠0) (hhbar : hbar≠0) :
    (∫ x,spatialDensity (R:=R) (centers:=centers) q f G M m c hbar x)=
      ∑ j,legOperator f j (SourceField.fullHamiltonian m c hbar (q.potential R G M centers j)) := by
  simp_rw (config := {congrConsts := false}) [spatialDensity_diagonal (R:=R) (centers:=centers) q f hm hc hhbar]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have hw : Integrable (fun x => (weight q j x:ℂ) • freeLeg f m c j) :=
      (weight_integrable q j).ofReal.smul_const _
    have hp : Integrable (fun x => (potentialWeight (R:=R) (centers:=centers) q G M j x:ℂ) • gravityLeg f m j) :=
      (potentialWeight_integrable (R:=R) (centers:=centers) q hG hM hR j).ofReal.smul_const _
    rw [integral_add hw hp,integral_smul_const,integral_smul_const,
      integral_complex_ofReal (f:=weight q j),
      integral_complex_ofReal (f:=potentialWeight (R:=R) (centers:=centers) q G M j),weight_integral,potentialWeight_integral,
      Complex.ofReal_one,one_smul]
    rw [SourceField.source_full_hamiltonian hm hc hhbar]
    simp (config := {congrConsts := false}) only [freeLeg,gravityLeg,legOperator_sub_local,map_add,map_smul,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_neg]
    module
  · intro j _
    exact ((weight_integrable q j).ofReal.smul_const _).add
      ((potentialWeight_integrable (R:=R) (centers:=centers) q hG hM hR j).ofReal.smul_const _)

/-- The literal spatial polynomial, now including exterior cells, returns
into the SAME independent accepted tensor Hamiltonian graph. -/
theorem actual_spatial_integral_graph (f : Fin d → ActualJointGeneratorReturn.Spatial.Core) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) :
    let cells := q.physicalCells centers hG hM hR hm hc hhbar hweak
    JointGeneratorGraph cells (completeJoint (fun j => inclusion (f j)))
      (∫ x,spatialDensity (R:=R) (centers:=centers) q f G M m c hbar x) := by
  dsimp only
  refine ⟨coreGraphPure _ f,coreGraphPure_input _ f,?_⟩
  rw [coreGraphPure_energy,spatial_integral_eq_local_sum (R:=R) (centers:=centers) q f hG hM hR hm hc.ne' hhbar.ne']
  rfl

/-- All finite core tensor relations descend to the same spatial integral.
This follows from the earned input injectivity of the independent graph. -/
theorem spatial_integral_respects_tensor_relations
    {ι : Type} [Fintype ι] (a : ι → ℂ) (f : ι → Fin d → ActualJointGeneratorReturn.Spatial.Core) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (hz : (∑ i,a i • completeJoint (fun j => inclusion (f i j)))=0) :
    (∑ i,a i • (∫ x,spatialDensity (R:=R) (centers:=centers) q (f i) G M m c hbar x))=0 := by
  let cells := q.physicalCells centers hG hM hR hm hc hhbar hweak
  let v : GraphTensor d cells := ∑ i,a i • coreGraphPure cells (f i)
  have hv : jointInput d cells v=0 := by
    simpa (config := {congrConsts := false}) only [v,map_sum,map_smul,coreGraphPure_input] using hz
  have hv0 : v=0 := jointInput_injective d cells (hv.trans (map_zero _).symm)
  have hH (i : ι) : jointHamiltonian d cells (coreGraphPure cells (f i))=
      ∫ x,spatialDensity (R:=R) (centers:=centers) q (f i) G M m c hbar x := by
    rw [coreGraphPure_energy,spatial_integral_eq_local_sum (R:=R) (centers:=centers) q (f i)
      hG hM hR hm hc.ne' hhbar.ne']
    rfl
  calc
    _=jointHamiltonian d cells v := by
      simp (config := {congrConsts := false}) only [v,map_sum,map_smul,hH]
    _=0 := by rw [hv0,map_zero]

end SixBirdsQGGR.Literature.FiniteExteriorBoxReturn.Spatial
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators InnerProductSpace TensorProduct
namespace SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualJointSourceContraction ActualFiniteSourceReadout FlatMovingSourceDetector

variable {d e : ℕ} {R : ℝ} {centers : Fin 4 → Source.Space}
variable (p : BallPartition R centers (Fin d))

def boxTaggedOutput (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) : TaggedJoint (d+e) :=
  WithLp.toLp 2 (fun ij => (1/2:ℂ) •
    boxSource p hR src ext (firstLabel ij.1) (secondLabel ij.2) N t)
def boxProjection (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (v : TaggedJoint (d+e)) : ActualFiniteSourceReadout.Spin :=
  WithLp.toLp 2 (fun ij => inner ℂ
    (boxSource p hR src ext (firstLabel ij.1) (secondLabel ij.2) N 0) (v ij))
def boxSuccessfulSpin (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) : ActualFiniteSourceReadout.Spin :=
  boxProjection p hR src ext N (boxTaggedOutput p hR src ext N t)
def boxSuccess (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) : ℝ := ‖boxSuccessfulSpin p hR src ext N t‖^2

theorem box_projection_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) :
    boxSuccessfulSpin p hR src ext N t=
      exteriorFactor ext t • sourceSuccessfulSpin p hR src N t := by
  ext ij
  change inner ℂ
    (boxSource p hR src ext (firstLabel ij.1) (secondLabel ij.2) N 0)
    ((1/2:ℂ) • boxSource p hR src ext (firstLabel ij.1) (secondLabel ij.2) N t)=
      exteriorFactor ext t*(branchAmplitude p hR src N t ij/2)
  rw [inner_smul_right]
  change (1/2:ℂ)*boxAmplitude p hR src ext _ _ N t=_
  rw [box_amplitude_return]
  change (1/2:ℂ)*(exteriorFactor ext t*branchAmplitude p hR src N t ij)=_
  ring

theorem box_success_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) :
    boxSuccess p hR src ext N t=‖exteriorFactor ext t‖^2*sourceSuccess p hR src N t := by
  rw [boxSuccess,box_projection_return,norm_smul,mul_pow]
  rfl

theorem box_success_probability (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) :
    boxSuccess p hR src ext N t=
      (∑ ij:Branch,‖boxAmplitude p hR src ext (firstLabel ij.1) (secondLabel ij.2) N t‖^2)/4 := by
  rw [box_success_return,source_success_probability]
  simp_rw (config := {congrConsts := false}) [box_amplitude_return,norm_mul,mul_pow]
  rw [← Finset.mul_sum]
  simp (config := {congrConsts := false}) only [branchAmplitude]
  ring

private theorem labels_distinct (i j : Fin 2) : firstLabel i≠secondLabel j := by
  intro h
  have hh := congrArg Fin.val h
  dsimp [firstLabel,secondLabel] at hh
  omega

theorem box_tagged_output_normalized (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (hsep : ∀ a b:Fin 4,a≠b → 2*R<dist (centers a) (centers b)) (N : ℕ) (t : ℝ) :
    ‖boxTaggedOutput p hR src ext N t‖^2=1 := by
  have hn : ∀ ij:Branch,
      ‖boxSource p hR src ext (firstLabel ij.1) (secondLabel ij.2) N t‖=1 := by
    intro ij
    exact box_source_norm p hR src ext _ _ (hsep _ _ (labels_distinct ij.1 ij.2)) N t
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ ij:Branch,‖(1/2:ℂ) • boxSource p hR src ext
    (firstLabel ij.1) (secondLabel ij.2) N t‖^2)=1
  simp (config := {congrConsts := false}) only [norm_smul,hn]
  norm_num

theorem box_success_bounds (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (hsep : ∀ a b:Fin 4,a≠b → 2*R<dist (centers a) (centers b)) (N : ℕ) (t : ℝ) :
    0≤boxSuccess p hR src ext N t ∧ boxSuccess p hR src ext N t≤1 := by
  have hs := actual_source_success_bounds p hR src hsep N t
  have he := exterior_factor_bound ext t
  constructor
  · exact sq_nonneg _
  · rw [box_success_return]
    have he2 : ‖exteriorFactor ext t‖^2≤1 := by nlinarith [norm_nonneg (exteriorFactor ext t)]
    calc
      _≤1*sourceSuccess p hR src N t := mul_le_mul_of_nonneg_right he2 hs.1
      _≤1 := by simpa (config := {congrConsts := false}) only [one_mul] using hs.2

theorem box_success_at_zero (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (hsep : ∀ a b:Fin 4,a≠b → 2*R<dist (centers a) (centers b)) (N : ℕ) :
    boxSuccess p hR src ext N 0=1 := by
  rw [box_success_return,exterior_factor_at_zero,norm_one,one_pow,one_mul]
  exact actual_source_success_at_zero p hR src hsep N

theorem box_success_iff (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) :
    0 < boxSuccess p hR src ext N t ↔ 0 < sourceSuccess p hR src N t := by
  rw [box_success_return]
  exact mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.2 (exterior_factor_nonzero ext t)))

def unitScalar (z : ℂ) : ℂ := z/(‖z‖:ℂ)
theorem unitScalar_norm (z : ℂ) (hz : z≠0) : ‖unitScalar z‖=1 := by
  rw [unitScalar,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.2 hz)

def normalizeSpin (v : ActualFiniteSourceReadout.Spin) : ActualFiniteSourceReadout.Spin :=
  ((1/‖v‖:ℝ):ℂ) • v
private theorem normalize_smul (z : ℂ) (v : ActualFiniteSourceReadout.Spin) :
    normalizeSpin (z • v)=unitScalar z • normalizeSpin v := by
  rw [normalizeSpin,norm_smul,normalizeSpin,unitScalar,smul_smul,smul_smul]
  congr 1
  push_cast
  simp only [one_div,mul_inv_rev]
  ring
private theorem normalize_norm (v : ActualFiniteSourceReadout.Spin) (hp : 0 < ‖v‖^2) :
    ‖normalizeSpin v‖=1 := by
  have hn : ‖v‖≠0 := by intro h; rw [h] at hp; norm_num at hp
  rw [normalizeSpin,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1/‖v‖)]
  exact div_mul_cancel₀ 1 hn

def boxNormalizedSpin (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) : ActualFiniteSourceReadout.Spin :=
  normalizeSpin (boxSuccessfulSpin p hR src ext N t)
theorem box_normalized_spin_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) :
    boxNormalizedSpin p hR src ext N t=
      unitScalar (exteriorFactor ext t) • sourceNormalizedSpin p hR src N t := by
  rw [boxNormalizedSpin,box_projection_return,normalize_smul]
  rfl

def boxConditionalDensity (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) (hp : 0 < boxSuccess p hR src ext N t) : Density (Fin 4) :=
  ActualSourceOperationReturn.PureNegativity.pureState
    (boxNormalizedSpin p hR src ext N t)
    (normalize_norm _ hp)

private theorem pureMatrix_unit_scalar (z : ℂ) (hz : ‖z‖=1) (v : ActualFiniteSourceReadout.Spin) :
    ActualSourceOperationReturn.PureNegativity.pureMatrix (z • v)=
      ActualSourceOperationReturn.PureNegativity.pureMatrix v := by
  have hzz : z*star z=1 := by
    change z*(starRingEnd ℂ) z=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  ext i j
  change (z*v (TwoQubit.first i,TwoQubit.second i))*
      star (z*v (TwoQubit.first j,TwoQubit.second j))=
    v (TwoQubit.first i,TwoQubit.second i)*star (v (TwoQubit.first j,TwoQubit.second j))
  rw [star_mul]
  calc
    _=(z*star z)*(v (TwoQubit.first i,TwoQubit.second i)*
        star (v (TwoQubit.first j,TwoQubit.second j))) := by ring
    _=_ := by rw [hzz,one_mul]

private theorem density_ext (rho sigma : Density (Fin 4))
    (h : rho.matrix=sigma.matrix) : rho=sigma := by
  cases rho
  cases sigma
  cases h
  rfl

theorem box_density_eq (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) (hp : 0 < boxSuccess p hR src ext N t) :
    boxConditionalDensity p hR src ext N t hp=
      sourceConditionalDensity p hR src N t ((box_success_iff p hR src ext N t).1 hp) := by
  apply density_ext
  change ActualSourceOperationReturn.PureNegativity.pureMatrix (boxNormalizedSpin p hR src ext N t)=
    ActualSourceOperationReturn.PureNegativity.pureMatrix (sourceNormalizedSpin p hR src N t)
  rw [box_normalized_spin_return,pureMatrix_unit_scalar _
    (unitScalar_norm _ (exterior_factor_nonzero ext t))]

theorem box_native_neg_zero (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (N : ℕ) (t : ℝ) (hp : 0 < boxSuccess p hR src ext N t) :
    negativity (TwoQubit.partialTranspose (boxConditionalDensity p hR src ext N t hp).matrix)=0 := by
  rw [box_density_eq]
  exact actual_source_native_neg_zero p hR src N t _

/-- Apply the genuine original free source functor FIRST and then the SAME
initial box embedding. Exterior occupations in this embedding are still zero. -/
def boxMovingSource (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) : Joint (d+e) :=
  boxIsometry p src ext 0 (freePreparedSource p hR m c hbar t a b N)

theorem box_moving_source_phase (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) :
    boxMovingSource p hR src ext m c hbar a b N t=
      freePhase m c hbar t^(N+N) • boxSource p hR src ext a b N 0 := by
  rw [boxMovingSource,free_prepared_source_phase,map_smul]
  rfl

def boxMovingAmplitude (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (boxMovingSource p hR src ext m c hbar a b N t)
    (boxSource p hR src ext a b N t)

theorem box_moving_amplitude_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (a b : Fin 4) (N : ℕ) (t : ℝ) :
    boxMovingAmplitude p hR src ext m c hbar a b N t=
      exteriorFactor ext t*movingAmplitude p hR src m c hbar a b N t :=
  box_sector_bra p src ext (freePreparedSource p hR m c hbar t a b N)
    (preparedSource p hR a b N) t

/-- The same functor on degree zero is the actual initial vacuum, phase1. -/
theorem free_initial_vacuum (m c hbar t : ℝ) (a b : Fin 4) :
    freeSourceAmbient (R:=R) (centers:=centers) m c hbar t a b 0=
      sourceAmbient (R:=R) (centers:=centers) a b 0 := by
  rw [free_source_phase]
  simp (config := {congrConsts := false}) only [Nat.zero_add,pow_zero,one_smul]

def boxMovingProjection (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) (v : TaggedJoint (d+e)) : ActualFiniteSourceReadout.Spin :=
  WithLp.toLp 2 (fun ij => inner ℂ
    (boxMovingSource p hR src ext m c hbar (firstLabel ij.1) (secondLabel ij.2) N t) (v ij))
def boxMovingSuccessfulSpin (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) : ActualFiniteSourceReadout.Spin :=
  boxMovingProjection p hR src ext m c hbar N t (boxTaggedOutput p hR src ext N t)
theorem box_moving_projection_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    boxMovingSuccessfulSpin p hR src ext m c hbar N t=
      detectorPhase m c hbar N t • boxSuccessfulSpin p hR src ext N t := by
  ext ij
  change inner ℂ (boxMovingSource p hR src ext m c hbar _ _ N t) _=
    detectorPhase m c hbar N t*inner ℂ (boxSource p hR src ext _ _ N 0) _
  rw [box_moving_source_phase,inner_smul_left]
  rfl

def boxMovingSuccess (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ‖boxMovingSuccessfulSpin p hR src ext m c hbar N t‖^2
theorem box_moving_success_eq (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    boxMovingSuccess p hR src ext m c hbar N t=boxSuccess p hR src ext N t := by
  rw [boxMovingSuccess,box_moving_projection_return,norm_smul,detectorPhase_norm,one_mul]
  rfl

theorem box_moving_source_success_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    boxMovingSuccess p hR src ext m c hbar N t=
      ‖exteriorFactor ext t‖^2*movingSuccess p hR src m c hbar N t := by
  rw [box_moving_success_eq,moving_success_eq,box_success_return]

def boxMovingNormalizedSpin (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) : ActualFiniteSourceReadout.Spin :=
  normalizeSpin (boxMovingSuccessfulSpin p hR src ext m c hbar N t)
theorem box_moving_normalized_return (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ) :
    boxMovingNormalizedSpin p hR src ext m c hbar N t=
      detectorPhase m c hbar N t • boxNormalizedSpin p hR src ext N t := by
  rw [boxMovingNormalizedSpin,box_moving_projection_return,normalize_smul]
  have hz : unitScalar (detectorPhase m c hbar N t)=detectorPhase m c hbar N t := by
    rw [unitScalar,detectorPhase_norm,Complex.ofReal_one,div_one]
  rw [hz]
  rfl

def boxMovingConditionalDensity (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < boxMovingSuccess p hR src ext m c hbar N t) : Density (Fin 4) :=
  ActualSourceOperationReturn.PureNegativity.pureState
    (boxMovingNormalizedSpin p hR src ext m c hbar N t) (normalize_norm _ hp)

theorem box_moving_density_eq (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < boxMovingSuccess p hR src ext m c hbar N t) :
    boxMovingConditionalDensity p hR src ext m c hbar N t hp=
      boxConditionalDensity p hR src ext N t
        (by rwa [box_moving_success_eq] at hp) := by
  apply density_ext
  change ActualSourceOperationReturn.PureNegativity.pureMatrix
    (boxMovingNormalizedSpin p hR src ext m c hbar N t)=
    ActualSourceOperationReturn.PureNegativity.pureMatrix (boxNormalizedSpin p hR src ext N t)
  rw [box_moving_normalized_return,pureMatrix_unit_scalar _ (detectorPhase_norm m c hbar N t)]

theorem box_moving_native_neg_zero (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < boxMovingSuccess p hR src ext m c hbar N t) :
    negativity (TwoQubit.partialTranspose
      (boxMovingConditionalDensity p hR src ext m c hbar N t hp).matrix)=0 := by
  rw [box_moving_density_eq]
  exact box_native_neg_zero p hR src ext N t _

theorem box_moving_source_density_eq (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (m c hbar : ℝ) (N : ℕ) (t : ℝ)
    (hp : 0 < boxMovingSuccess p hR src ext m c hbar N t) :
    boxMovingConditionalDensity p hR src ext m c hbar N t hp=
      sourceConditionalDensity p hR src N t
        (by
          apply (box_success_iff p hR src ext N t).1
          rwa [box_moving_success_eq] at hp) := by
  rw [box_moving_density_eq,box_density_eq]

theorem box_positive_time_success (hR : 0 < R) (src : Fin d → Cell) (ext : Fin e → Cell)
    (hsep : ∀ a b:Fin 4,a≠b → 2*R<dist (centers a) (centers b)) (N : ℕ) :
    ∃ epsilon:ℝ,0 < epsilon ∧ ∀ t:ℝ,0 < t → t<epsilon → 0 < boxSuccess p hR src ext N t := by
  obtain ⟨epsilon,he,hh⟩ := actual_source_positive_time_success p hR src hsep N
  exact ⟨epsilon,he,fun t ht hte => (box_success_iff p hR src ext N t).2 (hh t ht hte)⟩

end SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
end


/-! P6325 SOURCE ONLY, no formal credit until ROOT qualification.
Finite-box complement modes and the original source/free detector on ONE
actual all-cell Joint Hilbert carrier. Every pair occupation is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators InnerProductSpace TensorProduct

namespace SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualPairOrbit.FieldHilbertJoin ActualJointSourceContraction ActualJointGeneratorReturn
open ActualFiniteSourceReadout

variable {d e : ℕ} {R : ℝ} {centers : Fin 4 → Source.Space}
variable (p : BallPartition R centers (Fin d)) (b : BoxPartition p e)

def sourceIndex (d : ℕ) : (e : ℕ) → Fin d → Fin (d+e) :=
  Nat.rec id (fun _ previous j => (previous j).succ)

theorem stack_source {α : Type} (d : ℕ) :
    ∀ e (ext : Fin e → α) (src : Fin d → α) (j : Fin d),
      stack d e ext src (sourceIndex d e j)=src j
  | 0,_,_,_ => rfl
  | e+1,ext,src,j => stack_source d e (fun i => ext i.succ) src j

theorem box_source_mode (j : Fin d) : b.full.mode (sourceIndex d e j)=cellMode p j := by
  have hs : b.full.cell (sourceIndex d e j)=p.cell j := stack_source d e _ _ j
  apply Lp.ext
  filter_upwards [b.full.mode_coe (sourceIndex d e j),cell_mode_coe p j] with x hx hy
  rw [hx,hy]
  change (b.full.cell _).indicator (fun _ => 1/(Real.sqrt ((volume (b.full.cell _)).toReal):ℂ)) x=
    (p.cell j).indicator (fun _ => 1/(Real.sqrt ((volume (p.cell j)).toReal):ℂ)) x
  rw [hs]

/-- The unchanged original sharp source is EXACTLY supported in its actual
full-box modes. The other full-box modes are orthogonal exterior modes. -/
theorem box_packet_expansion (hR : 0 < R) (j : Fin 4) :
    Source.packet R (centers j)=
      ∑ k,sourceWeight p j k • b.full.mode (sourceIndex d e k) := by
  simp_rw (config := {congrConsts := false}) [box_source_mode p b]
  exact actual_packet_cell_expansion p hR j

private theorem cell_ext_values (s t : Cell)
    (hm : s.m=t.m) (hc : s.c=t.c) (hh : s.hbar=t.hbar) (hPhi : s.Phi=t.Phi) : s=t := by
  cases s
  cases t
  simp_all (config := {congrConsts := false})

/-- Actual finite exterior cells with averages of the SAME global potential,
using exactly the original common constants and weak stability inequality. -/
def physicalExterior {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) : Fin e → Cell :=
  b.exterior.physicalCells centers hG hM hR hm hc hhbar hweak

/-- The actual full-box cell average construction agrees with the canonical
source/exterior ordering used by the state and independent sum Hamiltonian.
This is a physical coefficient identification, not a scalar ancilla. -/
theorem all_physical_cells_eq {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) :
    allCells (actualSourceCells p hG hM hR hm hc hhbar hweak)
      (physicalExterior p b hG hM hR hm hc hhbar hweak)=
      b.full.physicalCells centers hG hM hR hm hc hhbar hweak := by
  let src := actualSourceCells p hG hM hR hm hc hhbar hweak
  let ext := physicalExterior p b hG hM hR hm hc hhbar hweak
  have hmass : ∀ j,(allCells src ext j).m=m :=
    stack_forall (fun s : Cell => s.m=m) d e ext src (fun _ => rfl) (fun _ => rfl)
  have hcval : ∀ j,(allCells src ext j).c=c :=
    stack_forall (fun s : Cell => s.c=c) d e ext src (fun _ => rfl) (fun _ => rfl)
  have hhval : ∀ j,(allCells src ext j).hbar=hbar :=
    stack_forall (fun s : Cell => s.hbar=hbar) d e ext src (fun _ => rfl) (fun _ => rfl)
  have hpot : (fun j => (allCells src ext j).Phi)=b.full.potential R G M centers := by
    calc
      _=stack d e (fun j => (ext j).Phi) (fun j => (src j).Phi) := stack_map Cell.Phi d e ext src
      _=b.full.potential R G M centers := by
        change stack d e
          (fun j => (∫ x in b.exterior.cell j,Source.potential G M R centers x)/
            (volume (b.exterior.cell j)).toReal)
          (fun j => (∫ x in p.cell j,Source.potential G M R centers x)/
            (volume (p.cell j)).toReal)=
          (fun j => (∫ x in stack d e b.exterior.cell p.cell j,Source.potential G M R centers x)/
            (volume (stack d e b.exterior.cell p.cell j)).toReal)
        exact (stack_map (fun s : Set Source.Space =>
          (∫ x in s,Source.potential G M R centers x)/(volume s).toReal)
          d e b.exterior.cell p.cell).symm
  funext j
  exact cell_ext_values _ _ (hmass j) (hcval j) (hhval j) (congrFun hpot j)

/-- The original full-box spatial field polynomial integrates into the SAME
Hamiltonian used for the full pair source curve, including exterior modes. -/
theorem physical_box_spatial_graph {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (f : Fin (d+e) → ActualJointGeneratorReturn.Spatial.Core) :
    let src := actualSourceCells p hG hM hR hm hc hhbar hweak
    let ext := physicalExterior p b hG hM hR hm hc hhbar hweak
    JointGeneratorGraph (allCells src ext) (completeJoint (fun j => inclusion (f j)))
      (∫ x,Spatial.spatialDensity (R:=R) (centers:=centers) b.full f G M m c hbar x) := by
  dsimp only
  rw [all_physical_cells_eq p b hG hM hR hm hc hhbar hweak]
  exact Spatial.actual_spatial_integral_graph b.full f hG hM hR hm hc hhbar hweak

theorem physical_box_source_dynamics {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (a f : Fin 4) (N : ℕ) (t : ℝ) :
    let src := actualSourceCells p hG hM hR hm hc hhbar hweak
    let ext := physicalExterior p b hG hM hR hm hc hhbar hweak
    let prepared := preparedSource p hR a f N
    HasDerivAt (boxSource p hR src ext a f N) (boxDerivative p src ext prepared t) t ∧
    JointGeneratorGraph (allCells src ext) (boxSource p hR src ext a f N t)
      (((hbar:ℂ)*Complex.I) • boxDerivative p src ext prepared t) := by
  dsimp only
  exact ⟨box_hasDerivAt p _ _ _ t,
    box_strong_equation p _ _ hbar (fun _ => rfl) (fun _ => rfl) _ t⟩

/-- Full finite-box return, at every real time and every original N. The
actual success hypothesis is exactly the source hypothesis, with no stronger
lower bound or extra small-time physical approximation. -/
theorem physical_finite_box_return {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4) (N : ℕ) (t : ℝ) :
    let src := actualSourceCells p hG hM hR hm hc hhbar hweak
    let ext := physicalExterior p b hG hM hR hm hc hhbar hweak
    exteriorFactor ext t≠0 ∧
    (∀ a f,boxAmplitude p hR src ext a f N t=
      exteriorFactor ext t*sourceAmplitude p hR src a f N t) ∧
    boxSuccess p hR src ext N t=‖exteriorFactor ext t‖^2*sourceSuccess p hR src N t ∧
    FlatMovingSourceDetector.detectorPhase m c hbar N t≠0 ∧
    boxMovingSuccess p hR src ext m c hbar N t=boxSuccess p hR src ext N t ∧
    ∀ hp : 0 < boxSuccess p hR src ext N t,
      boxConditionalDensity p hR src ext N t hp=
        sourceConditionalDensity p hR src N t ((box_success_iff p hR src ext N t).1 hp) ∧
      negativity (TwoQubit.partialTranspose (boxConditionalDensity p hR src ext N t hp).matrix)=0 := by
  dsimp only
  refine ⟨exterior_factor_nonzero _ t,fun a f => box_amplitude_return p hR _ _ a f N t,
    box_success_return p hR _ _ N t,?_,box_moving_success_eq p hR _ _ m c hbar N t,?_⟩
  · exact norm_ne_zero_iff.1 (by rw [FlatMovingSourceDetector.detectorPhase_norm]; norm_num)
  · intro hp
    exact ⟨box_density_eq p hR _ _ N t hp,box_native_neg_zero p hR _ _ N t hp⟩

/-- Both actual static and moving events have the accepted nonempty
positive-time regime under the ORIGINAL physical M=N*m relation. -/
theorem physical_box_positive_native_return {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R<c^2/4)
    (hsep : ∀ a f:Fin 4,a≠f → 2*R<dist (centers a) (centers f))
    (N : ℕ) (hMass : M=(N:ℝ)*m) :
    let src := actualSourceCells p hG hM hR hm hc hhbar hweak
    let ext := physicalExterior p b hG hM hR hm hc hhbar hweak
    ∃ epsilon:ℝ,0 < epsilon ∧ ∀ t:ℝ,0 < t → t<epsilon →
      ∃ hp:0 < boxSuccess p hR src ext N t,
        ∃ hmp:0 < boxMovingSuccess p hR src ext m c hbar N t,
          boxMovingConditionalDensity p hR src ext m c hbar N t hmp=
            boxConditionalDensity p hR src ext N t hp ∧
          negativity (TwoQubit.partialTranspose
            (boxConditionalDensity p hR src ext N t hp).matrix)=0 ∧
          negativity (TwoQubit.partialTranspose
            (boxMovingConditionalDensity p hR src ext m c hbar N t hmp).matrix)=0 := by
  dsimp only
  obtain ⟨epsilon,he,hh⟩ := box_positive_time_success p hR
    (actualSourceCells p hG hM hR hm hc hhbar hweak)
    (physicalExterior p b hG hM hR hm hc hhbar hweak) hsep N
  refine ⟨epsilon,he,?_⟩
  intro t ht hte
  have hp := hh t ht hte
  have hmp : 0 < boxMovingSuccess p hR
      (actualSourceCells p hG hM hR hm hc hhbar hweak)
      (physicalExterior p b hG hM hR hm hc hhbar hweak) m c hbar N t := by
    rwa [box_moving_success_eq]
  exact ⟨hp,hmp,box_moving_density_eq p hR _ _ m c hbar N t hmp,
    box_native_neg_zero p hR _ _ N t hp,box_moving_native_neg_zero p hR _ _ m c hbar N t hmp⟩

end SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
end
