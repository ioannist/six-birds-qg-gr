import SixBirdsQGGR.Literature.SourceModeFockIsometry
import SixBirdsQGGR.Literature.ActualFreeOccupationReturn
import SixBirdsQGGR.Literature.ActualPairOrbit
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
P6308 actual sharp source -> finite cell modes -> genuine fixed-degree source
tensor expansion and source-potential cell orbit inputs. SOURCE / UNCOMPILED.

The finite-color normalized occupation / joint active output identification is
explicitly UNPAID at the end. No requested factorized amplitude, normalized spin,
Neg0, or local-K kernel is made a primitive to conceal that source bridge.
The initial degree is arbitrary 2N; no universal occupation isomorphism is made
an extra prerequisite. Active one-cell output occupations remain infinite.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators InnerProductSpace TensorProduct

namespace SixBirdsQGGR.Literature.ActualCellSourceReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Exact finite geometric partition of the four original sharp source balls.
These fields are measurable geometry, not target kernels or Fock readouts. -/
structure BallPartition (R : ℝ) (centers : Fin 4→Source.Space) (C : Type)
    [Fintype C] where
  cell : C→Set Source.Space
  label : C→Fin 4
  measurable : ∀ c,MeasurableSet (cell c)
  inBall : ∀ c,cell c⊆Metric.ball (centers (label c)) R
  disjoint : ∀ c d,c≠d→Disjoint (cell c) (cell d)
  cover : ∀ j x,x∈Metric.ball (centers j) R ↔ ∃ c,label c=j ∧ x∈cell c
  nonzero : ∀ c,volume (cell c)≠0

variable {R : ℝ} {centers : Fin 4→Source.Space}

private theorem cell_ne_top (p : BallPartition R centers C) (c : C) :
    volume (p.cell c)≠⊤ :=
  ne_top_of_le_ne_top measure_ball_ne_top (measure_mono (p.inBall c))

def cellMass (p : BallPartition R centers C) (c : C) : ℝ :=
  (volume (p.cell c)).toReal

theorem cell_mass_pos (p : BallPartition R centers C) (c : C) :
    0 < cellMass p c := ENNReal.toReal_pos (p.nonzero c) (cell_ne_top p c)

def cellRaw (p : BallPartition R centers C) (c : C) (x : Source.Space) : ℂ :=
  (p.cell c).indicator (fun _ => 1/(Real.sqrt (cellMass p c):ℂ)) x

def cellMode (p : BallPartition R centers C) (c : C) : OneParticle :=
  indicatorConstLp (s:=p.cell c) 2 (p.measurable c) (cell_ne_top p c)
    (1/(Real.sqrt (cellMass p c):ℂ))

theorem cell_mode_coe (p : BallPartition R centers C) (c : C) :
    (cellMode p c:Source.Space→ℂ)=ᵐ[volume] cellRaw p c := indicatorConstLp_coeFn

theorem cell_mode_norm (p : BallPartition R centers C) (c : C) : ‖cellMode p c‖=1 := by
  rw [cellMode,norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  change ‖(1/(Real.sqrt (cellMass p c):ℂ))‖*cellMass p c^(1/(2:ℝ))=1
  rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_eq_rpow]
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (cell_mass_pos p c)).ne'

theorem cell_modes_orthonormal (p : BallPartition R centers C) :
    Orthonormal ℂ (cellMode p) := by
  rw [orthonormal_iff_ite]
  intro c d
  by_cases hcd : c=d
  · subst d
    simp (config := {congrConsts := false}) [inner_self_eq_norm_sq_to_K,cell_mode_norm]
  · rw [if_neg hcd,L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [cell_mode_coe p c,cell_mode_coe p d] with x hc hd
    rw [hc,hd]
    by_cases hx : x∈p.cell c
    · have hy : x∉p.cell d := fun hy => Set.disjoint_left.mp (p.disjoint c d hcd) hx hy
      simp (config := {congrConsts := false}) [cellRaw,hx,hy]
    · simp (config := {congrConsts := false}) [cellRaw,hx]

/-- The actual finite geometry is inhabited; the main statements below allow
every finite adapted refinement, rather than specializing to these four cells. -/
def canonicalPartition (hR : 0 < R)
    (hsep : ∀ j k : Fin 4,j≠k→2*R<dist (centers j) (centers k)) :
    BallPartition R centers (Fin 4) where
  cell := fun j => Metric.ball (centers j) R
  label := id
  measurable := fun _ => measurableSet_ball
  inBall := fun _ => Set.Subset.rfl
  disjoint := by
    intro j k hjk
    apply Metric.ball_disjoint_ball
    linarith [hsep j k hjk]
  cover := by intro j x; simp (config := {congrConsts := false})
  nonzero := by
    intro j
    intro hz
    have hv := Source.actual_ball_volume hR (centers j)
    rw [measureReal_def,hz,ENNReal.toReal_zero] at hv
    have hp := Source.ballVolume_positive hR
    linarith

def sourceWeight (p : BallPartition R centers C) (j : Fin 4) (c : C) : ℂ :=
  if p.label c=j then
    ((Real.sqrt (cellMass p c)/Real.sqrt (Source.ballVolume R):ℝ):ℂ) else 0

private theorem finite_coe_sum (f : C→OneParticle) :
    (((∑ c,f c):OneParticle):Source.Space→ℂ)=ᵐ[volume] fun x => ∑ c,f c x := by
  have hh : ∀ s : Finset C,
      (((∑ c∈s,f c):OneParticle):Source.Space→ℂ)=ᵐ[volume] fun x => ∑ c∈s,f c x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa (config := {congrConsts := false}) using (Lp.coeFn_zero ℂ 2 (volume:Measure Source.Space))
    | @insert c s hc ih =>
      simp (config := {congrConsts := false}) only [Finset.sum_insert hc]
      filter_upwards [Lp.coeFn_add (f c) (∑ d∈s,f d),ih] with x ha hb
      rw [ha]
      change f c x+((∑ d∈s,f d):OneParticle) x=f c x+∑ d∈s,f d x
      rw [hb]
  simpa (config := {congrConsts := false}) using hh Finset.univ

private theorem source_raw_cell_expansion (p : BallPartition R centers C)
    (hR : 0 < R) (j : Fin 4) (x : Source.Space) :
    Source.packetRaw R (centers j) x=
      ∑ c,sourceWeight p j c*cellRaw p c x := by
  by_cases hx : x∈Metric.ball (centers j) R
  · obtain ⟨c,hlabel,hxc⟩ := (p.cover j x).1 hx
    rw [Finset.sum_eq_single c]
    · have hm : (Real.sqrt (cellMass p c):ℂ)≠0 := by
        exact_mod_cast (Real.sqrt_pos.2 (cell_mass_pos p c)).ne'
      have hv : (Real.sqrt (Source.ballVolume R):ℂ)≠0 := by
        exact_mod_cast (Real.sqrt_pos.2 (Source.ballVolume_positive hR)).ne'
      simp (config := {congrConsts := false}) [Source.packetRaw,hx,sourceWeight,hlabel,cellRaw,hxc]
      field_simp [hm,hv]
    · intro d hd hdc
      have hxd : x∉p.cell d := fun hxd =>
        Set.disjoint_left.mp (p.disjoint c d hdc.symm) hxc hxd
      simp (config := {congrConsts := false}) [cellRaw,hxd]
    · simp (config := {congrConsts := false})
  · have hzero : ∀ c,sourceWeight p j c*cellRaw p c x=0 := by
      intro c
      by_cases hl : p.label c=j
      · have hxc : x∉p.cell c := fun hc => hx (hl ▸ p.inBall c hc)
        simp (config := {congrConsts := false}) [cellRaw,hxc]
      · simp (config := {congrConsts := false}) [sourceWeight,hl]
    simp (config := {congrConsts := false}) [Source.packetRaw,hx,hzero]

/-- Exact original sharp L2 mode adapter for EVERY adapted finite partition. -/
theorem actual_packet_cell_expansion (p : BallPartition R centers C)
    (hR : 0 < R) (j : Fin 4) :
    Source.packet R (centers j)=∑ c,sourceWeight p j c • cellMode p c := by
  apply Lp.ext
  have hcell : ∀ᵐ x:Source.Space,∀ c: C,cellMode p c x=cellRaw p c x :=
    ae_all_iff.2 (cell_mode_coe p)
  have hsmul : ∀ᵐ x:Source.Space,∀ c:C,
      (sourceWeight p j c • cellMode p c) x=sourceWeight p j c*cellMode p c x := by
    apply ae_all_iff.2
    intro c
    simpa (config := {congrConsts := false}) only [Pi.smul_apply,smul_eq_mul] using Lp.coeFn_smul (sourceWeight p j c) (cellMode p c)
  filter_upwards [Source.packet_coe R (centers j),
    finite_coe_sum (fun c => sourceWeight p j c • cellMode p c),hcell,hsmul]
    with x hp hs hc hm
  rw [hp,hs,source_raw_cell_expansion p hR j x]
  apply Finset.sum_congr rfl
  intro c _
  rw [hm c,hc c]

def cellPotential (p : BallPartition R centers C) (G M : ℝ) (c : C) : ℝ :=
  (∫ x in p.cell c,Source.potential G M R centers x)/cellMass p c

theorem actual_potential_integrable (p : BallPartition R centers C)
    {G M : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (c : C) :
    IntegrableOn (Source.potential G M R centers) (p.cell c) volume := by
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.2 (cell_ne_top p c))
    (Source.potential_measurable G M R centers).aestronglyMeasurable.restrict
    (3*G*M/R)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact Source.potential_abs_upper centers hG hM hR x

theorem actual_cell_potential_bounds (p : BallPartition R centers C)
    {G M : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (c : C) :
    -3*G*M/R≤cellPotential p G M c ∧ cellPotential p G M c≤0 := by
  have hm := cell_mass_pos p c
  have hi : (∫ x in p.cell c,Source.potential G M R centers x)≤0 :=
    integral_nonpos (fun x => Source.potential_nonpositive centers hG hM hR x)
  have hn := norm_setIntegral_le_of_norm_le_const
    (f:=Source.potential G M R centers) (C:=3*G*M/R)
    (lt_top_iff_ne_top.2 (cell_ne_top p c))
    (fun x (_ : x∈p.cell c) => by
      rw [Real.norm_eq_abs]
      exact Source.potential_abs_upper centers hG hM hR x)
  have ha : |cellPotential p G M c|≤3*G*M/R := by
    rw [cellPotential,abs_div,abs_of_pos hm]
    apply (div_le_iff₀ hm).2
    simpa (config := {congrConsts := false}) [Real.norm_eq_abs,cellMass,measureReal_def] using hn
  have hnonpos : cellPotential p G M c≤0 := div_nonpos_of_nonpos_of_nonneg hi hm.le
  exact ⟨by simpa (config := {congrConsts := false}) only [neg_mul,neg_div] using (abs_le.mp ha).1,hnonpos⟩

/-- Source-derived physical inputs to the active full-pair cell theorem. -/
def actualCell (p : BallPartition R centers C) {G M m c hbar : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hweak : 3*G*M/R < c^2/4) (d : C) :
    SixBirdsQGGR.Literature.ActualPairOrbit.Cell where
  m := m
  c := c
  hbar := hbar
  Phi := cellPotential p G M d
  hm := hm
  hc := hc
  hhbar := hhbar
  hweak := by
    have h := (actual_cell_potential_bounds p hG hM hR d).1
    have hh : -(c^2)/4 < -(3*G*M/R) := by
      simpa (config := {congrConsts := false}) only [neg_div] using neg_lt_neg hweak
    apply lt_of_lt_of_le hh
    simpa (config := {congrConsts := false}) only [neg_mul,neg_div] using h
  hPhi := (actual_cell_potential_bounds p hG hM hR d).2

private def splitChoice (k : ℕ) : (Fin (k+1)→C) ≃ C×(Fin k→C) where
  toFun a := (a 0,fun i => a i.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv a := by cases a; rfl

private theorem pure_succ (k : ℕ) (f : Fin (k+1)→OneParticle) :
    SourceModeFockIsometry.pure (k+1) f=
      f 0 ⊗ₜ[ℂ] SourceModeFockIsometry.pure k (fun i => f i.succ) := rfl

private theorem pure_cell_expansion (mode : C→OneParticle) :
    ∀ (k : ℕ) (a : Fin k→C→ℂ),
    SourceModeFockIsometry.pure k (fun i => ∑ c,a i c • mode c)=
      ∑ b : Fin k→C,(∏ i,a i (b i)) • SourceModeFockIsometry.pure k (fun i => mode (b i))
  | 0,a => by
    simp (config := {congrConsts := false}) only [Fin.prod_univ_zero,one_smul,Fintype.sum_unique]
    congr 1
    funext i
    exact Fin.elim0 i
  | k+1,a => by
    change (∑ c,a 0 c • mode c) ⊗ₜ[ℂ]
      SourceModeFockIsometry.pure k (fun i => ∑ c,a i.succ c • mode c)=_
    rw [pure_cell_expansion mode k (fun i c => a i.succ c)]
    calc
      _=∑ c:C,∑ b:Fin k→C,(a 0 c*(∏ i,a i.succ (b i))) •
          (mode c ⊗ₜ[ℂ] SourceModeFockIsometry.pure k (fun i => mode (b i))) := by
        simp (config := {congrConsts := false}) only [TensorProduct.sum_tmul,TensorProduct.tmul_sum,
          TensorProduct.smul_tmul,TensorProduct.tmul_smul,Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro b _
        rw [mul_comm]
      _=∑ b:Fin (k+1)→C,(∏ i,a i (b i)) •
          SourceModeFockIsometry.pure (k+1) (fun i => mode (b i)) := by
        symm
        calc
          _=∑ b:C×(Fin k→C),
              (∏ i,a i ((splitChoice k).symm b i)) •
                SourceModeFockIsometry.pure (k+1) (fun i => mode ((splitChoice k).symm b i)) :=
            Fintype.sum_equiv (splitChoice k) _ _ (fun b => by simp (config := {congrConsts := false}))
          _=_ := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro c _
            apply Finset.sum_congr rfl
            intro b _
            simp (config := {congrConsts := false}) [splitChoice,Fin.prod_univ_succ,pure_succ]

private theorem complete_pure_cell_expansion (mode : C→OneParticle)
    (k : ℕ) (a : Fin k→C→ℂ) :
    completePure k (fun i => ∑ c,a i c • mode c)=
      ∑ b:Fin k→C,(∏ i,a i (b i)) • completePure k (fun i => mode (b i)) := by
  let L : Power k→ₗ[ℂ] UniformSpace.Completion (Power k) :=
    (UniformSpace.Completion.toComplₗᵢ :
      Power k→ₗᵢ[ℂ] UniformSpace.Completion (Power k)).toLinearMap
  have h := congrArg L (pure_cell_expansion mode k a)
  simpa (config := {congrConsts := false}) only [map_sum,map_smul,completePure] using h

/-- Finite expansion in the ACTUAL completed positive symmetric tensor sector.
The accepted orthogonal projection earns this from tensor multilinearity. -/
theorem sym_tensor_cell_expansion (p : BallPartition R centers C)
    (k : ℕ) (a : Fin k→C→ℂ) :
    symTensor k (fun i => ∑ c,a i c • cellMode p c)=
      ∑ b:Fin k→C,(∏ i,a i (b i)) • symTensor k (fun i => cellMode p (b i)) := by
  have h := congrArg (symmetricPower k).starProjection
    (complete_pure_cell_expansion (cellMode p) k a)
  simpa (config := {congrConsts := false}) only [map_sum,map_smul,project_completePure] using h

/-- Exact independent Gram law on finite cell words. This is the concrete
input to the remaining fixed-degree occupation grouping, not that grouping. -/
theorem cell_word_gram (p : BallPartition R centers C) (k : ℕ)
    (a b : Fin k→C) :
    inner ℂ (symTensor k (fun i => cellMode p (a i)))
      (symTensor k (fun i => cellMode p (b i)))=
      (1/(k.factorial:ℂ))*∑ sigma:Equiv.Perm (Fin k),
        ∏ i,if a (sigma i)=b i then (1:ℂ) else 0 := by
  rw [ActualFreeOccupationReturn.symmetric_permanent]
  simp_rw (config := {congrConsts := false}) [orthonormal_iff_ite.mp (cell_modes_orthonormal p)]

def sourceLegWeight (p : BallPartition R centers C) (a b : Fin 4)
    (N : ℕ) (i : Fin (N+N)) (c : C) : ℂ :=
  if blockWord N N i=0 then sourceWeight p a c else sourceWeight p b c

/-- Exact original N/N source vector, expanded into all finite cell words in
its SAME genuine positive sector. Normalization needs the original separation
hypothesis, carried separately in actual_source_NN_normalized below. -/
theorem actual_source_sector_cell_expansion (p : BallPartition R centers C)
    (hR : 0 < R) (a b : Fin 4) (N : ℕ) :
    (sourceSymmetricState R (centers a) (centers b) N N :
      UniformSpace.Completion (Power (N+N)))=
      (normalization (blockWord N N):ℂ) •
        ∑ w:Fin (N+N)→C,(∏ i,sourceLegWeight p a b N i (w i)) •
          symTensor (N+N) (fun i => cellMode p (w i)) := by
  change (normalization (blockWord N N):ℂ) •
    symTensor (N+N) (fun i => actualPair R (centers a) (centers b) (blockWord N N i))=_
  congr 1
  rw [← sym_tensor_cell_expansion]
  congr 1
  funext i
  by_cases hi : blockWord N N i=0
  · simp (config := {congrConsts := false}) only [actualPair,sourceLegWeight,hi,if_true]
    exact actual_packet_cell_expansion p hR a
  · simp (config := {congrConsts := false}) only [actualPair,sourceLegWeight,hi,if_false]
    exact actual_packet_cell_expansion p hR b

private def sectorInjection (k : ℕ) :
    UniformSpace.Completion (Power k)→L[ℂ] SymmetricFock :=
  (lp.singleContinuousLinearMap ℂ (fun k : ℕ => symmetricPower k) 2 k).comp
    (symmetricPower k).orthogonalProjection

private theorem sectorInjection_normalizedWord (q : Fin 2→OneParticle)
    (k : ℕ) (a : Fin k→Fin 2) :
    sectorInjection k (normalizedWord q k a)=fockWord q k a := by
  change lp.single (E:=fun k : ℕ => symmetricPower k) 2 k ((symmetricPower k).orthogonalProjection (normalizedWord q k a))=
    lp.single (E:=fun k : ℕ => symmetricPower k) 2 k ⟨normalizedWord q k a,normalized_word_mem q k a⟩
  exact congrArg (lp.single (E:=fun k : ℕ => symmetricPower k) 2 k)
    (Submodule.orthogonalProjection_mem_subspace_eq_self
      (⟨normalizedWord q k a,normalized_word_mem q k a⟩:symmetricPower k))

def cellFockWord (p : BallPartition R centers C) (k : ℕ) (a : Fin k→C) :
    SymmetricFock := sectorInjection k (symTensor k (fun i => cellMode p (a i)))

/-- The preceding identity returned to the accepted full symmetric Fock
carrier. No formal coefficient carrier replaces the actual source vector. -/
theorem actual_source_fock_cell_expansion (p : BallPartition R centers C)
    (hR : 0 < R) (a b : Fin 4) (N : ℕ) :
    fockWord (actualPair R (centers a) (centers b)) (N+N) (blockWord N N)=
      (normalization (blockWord N N):ℂ) •
        ∑ w:Fin (N+N)→C,(∏ i,sourceLegWeight p a b N i (w i)) •
          cellFockWord p (N+N) w := by
  have h := congrArg (sectorInjection (N+N))
    (actual_source_sector_cell_expansion p hR a b N)
  simpa (config := {congrConsts := false}) only [sourceSymmetricState,sectorInjection_normalizedWord,map_sum,
    map_smul,cellFockWord] using h

/-- Carry the accepted actual source normalization under its ORIGINAL radius
and separation conditions. The expanded vector is not normalized by decree. -/
theorem actual_source_NN_normalized (hR : 0 < R) (a b : Fin 4)
    (hsep : 2*R<dist (centers a) (centers b)) (N : ℕ) :
    inner ℂ
      (fockWord (actualPair R (centers a) (centers b)) (N+N) (blockWord N N))
      (fockWord (actualPair R (centers a) (centers b)) (N+N) (blockWord N N))=1 := by
  rw [fock_word_same_inner]
  exact normalized_word_self _
    (actual_pair_orthonormal (centers a) (centers b) hR hsep) _ _

section
open SixBirdsQGGR.Literature.ActualPairOrbit
variable (p : BallPartition R centers C) {G M m c hbar : ℝ}
variable (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
variable (hhbar : 0 < hbar) (hweak : 3*G*M/R < c^2/4)

/-- Explicit phase from the literal printed epsilon=mPhi cell term. ROOT owns
its printed-field/core/Hilbert identification. It is not silently set to zero. -/
def printedCellPhase (d : C) (t : ℝ) : ℂ :=
  Complex.exp (((-m*cellPotential p G M d*t/hbar:ℝ):ℂ)*Complex.I)

def sourceCellOrbit (d : C) (n : ℕ) (t : ℝ) : Fock :=
  printedCellPhase p (G:=G) (M:=M) (m:=m) (hbar:=hbar) d t •
    orbit (actualCell p hG hM hR hm hc hhbar hweak d) n t

theorem source_cell_orbit_norm (d : C) (n : ℕ) (t : ℝ) :
    ‖sourceCellOrbit p hG hM hR hm hc hhbar hweak d n t‖=1 := by
  rw [sourceCellOrbit,norm_smul,orbit_norm]
  simp (config := {congrConsts := false}) [printedCellPhase,Complex.norm_exp]

/-- Each local kernel is COMPUTED from the active all-pair Hilbert orbit with
the actual averaged source potential; it is not supplied as local-K data. -/
theorem source_cell_vacuum_coordinate (d : C) (n l : ℕ) (t : ℝ) :
    sourceCellOrbit p hG hM hR hm hc hhbar hweak d n t (l,0)=
      printedCellPhase p (G:=G) (M:=M) (m:=m) (hbar:=hbar) d t*
        (if l=n then
          vacuumFactor (actualCell p hG hM hR hm hc hhbar hweak d) t*
            conditionalMultiplier (actualCell p hG hM hR hm hc hhbar hweak d) t^n
         else 0) := by
  change printedCellPhase p (G:=G) (M:=M) (m:=m) (hbar:=hbar) d t*
    orbit (actualCell p hG hM hR hm hc hhbar hweak d) n t (l,0)=_
  rw [orbit_vacuum_coordinate]
end

/-!
EXACT UNPAID NEXT LEAF / NO FACTORIZED ANSWER PRIMITIVE:

The actual sharp L2 mode and genuine fixed-degree 2N Fock expansions above are
constructed, and the active local cell input/orbit/vacuum coordinates use the
actual potential averages. What is not yet constructed is the fixed-degree
finite-color occupation dictionary that maps these source cell words into the
joint product of full particle/antiparticle cell Hilberts, with its correct
stabilizer normalization and inner-product return.

Only the INITIAL degree 2N is needed, for arbitrary N. Its normalized finite
color count fibers, or an equivalent fixed-degree Gram-preserving map, suffice;
no universal all-occupation/all-antiparticle-input isomorphism is demanded.
Each cell's ACTIVE output still contains every pair occupation, without a cap.

The immediate exact proof obligation is: construct that map on the finite
span of the actual 2N cell words, preserving the earned cell_word_gram, send an
occupation count vector to the product of the actual sourceCellOrbit vectors,
and prove the source-bra/no-antiparticle contraction. Grouping the established
finite word expansion would then yield cPi*a_i^N*b_j^N, followed by ordinary
successful normalization and the accepted universal native SourceModeFockIsometry.pure-Neg theorem.

That map/return is NOT a field, premise, definition of the desired amplitude,
or theorem in this source. Thus no joint N/N amplitude, positive conditional
Spin or native Neg0 is claimed here. This is a partial SOURCE construction;
the original requested child remains unpaid until that source Fock return is
proved and ROOT qualifies all imports/proof terms/axioms at unchanged caps.
-/

end SixBirdsQGGR.Literature.ActualCellSourceReturn
end
