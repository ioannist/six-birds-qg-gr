import SixBirdsQGGR.Literature.ActualPhysicalSourceKernel
import SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
import SixBirdsQGGR.Literature.ActualGaussianCore
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! P6379 SOURCE CANDIDATE ONLY. The exact momentum convention on actual L²,
followed by original sharp source states. No omega weight, UV state filter,
Fourier equality/unitarity, occupation isometry or source readout is a premise.
ROOT alone compiles and qualifies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set FourierTransform
open scoped InnerProductSpace BigOperators

namespace SixBirdsQGGR.Literature.ActualPhysicalFourierState
open FiniteTimeScalarAdapter
open ActualPhysicalSourceKernel

abbrev Space := ActualPhysicalSourceKernel.Space
abbrev PositionHilbert := Source.Hilbert
abbrev MomentumHilbert := ActualPhysicalSourceKernel.OneParticle

def twoPi : ℝ := 2*Real.pi

theorem twoPi_pos : 0<twoPi := by unfold twoPi; positivity
theorem twoPi_ne_zero : twoPi≠0 := twoPi_pos.ne'

def toMomentum (xi : Space) : Space := twoPi • xi
def toFrequency (k : Space) : Space := twoPi⁻¹ • k

theorem frequency_momentum (xi : Space) : toFrequency (toMomentum xi)=xi := by
  simp (config := {congrConsts := false}) only [toFrequency,toMomentum,smul_smul,inv_mul_cancel₀ twoPi_ne_zero,one_smul]
theorem momentum_frequency (k : Space) : toMomentum (toFrequency k)=k := by
  simp (config := {congrConsts := false}) only [toFrequency,toMomentum,smul_smul,mul_inv_cancel₀ twoPi_ne_zero,one_smul]

/-- The actual coordinate change xi -> k=2pi*xi, with actual inverse. -/
def momentumCoordinates : Space ≃ᵐ Space where
  toFun := toMomentum
  invFun := toFrequency
  left_inv := frequency_momentum
  right_inv := momentum_frequency
  measurable_toFun := by
    change Measurable toMomentum
    exact (show Continuous toMomentum from by unfold toMomentum; fun_prop).measurable
  measurable_invFun := by
    change Measurable toFrequency
    exact (show Continuous toFrequency from by unfold toFrequency; fun_prop).measurable

/-- Earn the exact Jacobian: pushforward dxi is dk/(2pi)^3. -/
theorem toMomentum_measurePreserving :
    MeasurePreserving toMomentum (volume : Measure Space) momentumMeasure := by
  refine ⟨momentumCoordinates.measurable,?_⟩
  change Measure.map (twoPi • ·) (volume : Measure Space)=momentumMeasure
  rw [Measure.map_addHaar_smul (volume : Measure Space) twoPi_ne_zero]
  simp (config := {congrConsts := false}) only [finrank_euclideanSpace_fin]
  rw [abs_of_pos (inv_pos.2 (pow_pos twoPi_pos 3)),
    ENNReal.ofReal_inv_of_pos (pow_pos twoPi_pos 3)]
  rfl

/-- The inverse coordinate map pulls actual momentum measure back to dxi. -/
theorem toFrequency_measurePreserving :
    MeasurePreserving toFrequency momentumMeasure (volume : Measure Space) :=
  MeasurePreserving.symm momentumCoordinates toMomentum_measurePreserving

def momentumPullback : PositionHilbert →ₗᵢ[ℂ] MomentumHilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ toFrequency toFrequency_measurePreserving

def frequencyPullback : MomentumHilbert →ₗᵢ[ℂ] PositionHilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ toMomentum toMomentum_measurePreserving

theorem momentum_pullback_ae (f : PositionHilbert) :
    (momentumPullback f : Space → ℂ)=ᵐ[momentumMeasure] fun k => f (toFrequency k) :=
  Lp.coeFn_compMeasurePreserving f toFrequency_measurePreserving

theorem frequency_pullback_ae (f : MomentumHilbert) :
    (frequencyPullback f : Space → ℂ)=ᵐ[volume] fun xi => f (toMomentum xi) :=
  Lp.coeFn_compMeasurePreserving f toMomentum_measurePreserving

theorem frequency_momentum_pullback (f : PositionHilbert) :
    frequencyPullback (momentumPullback f)=f := by
  apply Lp.ext
  have ha := toMomentum_measurePreserving.quasiMeasurePreserving.ae
    (momentum_pullback_ae f)
  filter_upwards [frequency_pullback_ae (momentumPullback f),ha] with xi hx hy
  rw [hx,hy,frequency_momentum]

theorem momentum_frequency_pullback (f : MomentumHilbert) :
    momentumPullback (frequencyPullback f)=f := by
  apply Lp.ext
  have ha := toFrequency_measurePreserving.quasiMeasurePreserving.ae
    (frequency_pullback_ae f)
  filter_upwards [momentum_pullback_ae (frequencyPullback f),ha] with k hx hy
  rw [hx,hy,momentum_frequency]

/-- Genuine actual L² isometric EQUIVALENCE, with both inverse laws earned. -/
def momentumConvention : PositionHilbert ≃ₗᵢ[ℂ] MomentumHilbert :=
  LinearIsometryEquiv.ofLinearIsometry momentumPullback frequencyPullback.toLinearMap
    (LinearMap.ext (fun f => momentum_frequency_pullback f))
    (LinearMap.ext (fun f => frequency_momentum_pullback f))

theorem momentum_convention_ae (f : PositionHilbert) :
    (momentumConvention f : Space → ℂ)=ᵐ[momentumMeasure] fun k => f (toFrequency k) :=
  momentum_pullback_ae f

theorem momentum_convention_norm (f : PositionHilbert) : ‖momentumConvention f‖=‖f‖ :=
  momentumConvention.norm_map f

theorem momentum_convention_inner (f g : PositionHilbert) :
    inner ℂ (momentumConvention f) (momentumConvention g)=inner ℂ f g :=
  momentumConvention.inner_map_map f g

/-- Exact measure return, also for totalized Bochner integrals; physical use
retains its separately earned integrability hypotheses. -/
theorem momentum_measure_integral (f : Space → ℂ) :
    (∫ k, f (toFrequency k) ∂momentumMeasure)=(∫ xi, f xi ∂(volume : Measure Space)) :=
  toFrequency_measurePreserving.integral_comp momentumCoordinates.symm.measurableEmbedding f

/-- Source convention Fourier transform. The only amplitude change is the
coordinate change; its Jacobian is already in the actual momentum measure. -/
def physicalFourier : PositionHilbert ≃ₗᵢ[ℂ] MomentumHilbert :=
  Kernel.fourier.trans momentumConvention

theorem physical_fourier_pullback_ae (f : PositionHilbert) :
    (physicalFourier f : Space → ℂ)=ᵐ[momentumMeasure]
      fun k => Kernel.fourier f (toFrequency k) :=
  momentum_pullback_ae (Kernel.fourier f)

theorem physical_fourier_norm (f : PositionHilbert) : ‖physicalFourier f‖=‖f‖ :=
  physicalFourier.norm_map f

theorem physical_fourier_inner (f g : PositionHilbert) :
    inner ℂ (physicalFourier f) (physicalFourier g)=inner ℂ f g :=
  physicalFourier.inner_map_map f g

theorem physical_fourier_symm_apply (f : PositionHilbert) :
    physicalFourier.symm (physicalFourier f)=f := physicalFourier.symm_apply_apply f

theorem physical_fourier_apply_symm (f : MomentumHilbert) :
    physicalFourier (physicalFourier.symm f)=f := physicalFourier.apply_symm_apply f

/-- Independent actual integral with the source k convention, no frequency
weight and no state cutoff. -/
def sourceIntegralFourier (f : Space → ℂ) (k : Space) : ℂ :=
  ∫ x, ActualPhysicalSourceKernel.phase (-inner ℝ k x)*f x

theorem fourier_phase_rescale (k x : Space) :
    Complex.exp (((-2*Real.pi*inner ℝ x (toFrequency k):ℝ):ℂ)*Complex.I)=
      ActualPhysicalSourceKernel.phase (-inner ℝ k x) := by
  unfold ActualPhysicalSourceKernel.phase toFrequency
  rw [inner_smul_right]
  have he : -2*Real.pi*(twoPi⁻¹*inner ℝ x k) = -inner ℝ k x := by
    rw [real_inner_comm k x]
    unfold twoPi
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [he]

theorem ordinary_fourier_rescale (f : Space → ℂ) (k : Space) :
    𝓕 f (toFrequency k)=sourceIntegralFourier f k := by
  simp (config := {congrConsts := false}) only [Real.fourier_eq',smul_eq_mul,sourceIntegralFourier]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change Complex.exp (((-2*Real.pi*inner ℝ x (toFrequency k):ℝ):ℂ)*Complex.I)*f x =
      ActualPhysicalSourceKernel.phase (-inner ℝ k x)*f x
    rw [fourier_phase_rescale])

/-- The ACTUAL L² equivalence has the literal integral formula on L¹∩L².
The accepted source theorem earns L²/integral Fourier agreement independently;
only its exact coordinate/phase return is new here. -/
theorem physical_fourier_integral_ae (f : PositionHilbert)
    (hf : Integrable (f : Space → ℂ) volume) :
    (physicalFourier f : Space → ℂ)=ᵐ[momentumMeasure]
      sourceIntegralFourier (f : Space → ℂ) := by
  refine (physical_fourier_pullback_ae f).trans ?_
  have ha := toFrequency_measurePreserving.quasiMeasurePreserving.ae
    (CompleteStationaryExchange.FourierReturn.integralFourier_ae f hf)
  filter_upwards [ha] with k hk
  rw [hk,ordinary_fourier_rescale]

/-- Actual normalized sharp source state, with its ORIGINAL position packet. -/
def physicalPacket (R : ℝ) (center : Source.Space) : MomentumHilbert :=
  physicalFourier (Source.packet R center)

def sharpPacketIntegral (R : ℝ) (center : Source.Space) (k : Space) : ℂ :=
  sourceIntegralFourier (Source.packetRaw R center) k

theorem physical_packet_norm {R : ℝ} (hR : 0<R) (center : Source.Space) :
    ‖physicalPacket R center‖=1 := by
  rw [physicalPacket,physical_fourier_norm,Source.packet_norm hR]

theorem physical_packet_integral_ae (R : ℝ) (center : Source.Space) :
    (physicalPacket R center : Space → ℂ)=ᵐ[momentumMeasure]
      sharpPacketIntegral R center := by
  have hi : Integrable (Source.packet R center : Space → ℂ) volume :=
    (ActualFreeSourceSymmetry.packet_raw_integrable R center).congr
      (Source.packet_coe R center).symm
  refine (physical_fourier_integral_ae (Source.packet R center) hi).trans ?_
  apply ae_of_all
  intro k
  apply integral_congr_ae
  filter_upwards [Source.packet_coe R center] with x hx
  rw [hx]

/-- Literal original sharp-ball formula, including its ORIGINAL L² norm.
It contains neither omega nor chi. -/
theorem sharp_packet_integral_literal (R : ℝ) (center : Source.Space) (k : Space) :
    sharpPacketIntegral R center k =
      ∫ x, ActualPhysicalSourceKernel.phase (-inner ℝ k x)*
        (Metric.ball center R).indicator
          (fun _ => 1/(Real.sqrt (Source.ballVolume R):ℂ)) x := rfl

/-- Exact mode-family transport used by the general finite-E W hypotheses.
No universal extension theorem is made an additional preparation input. -/
theorem transport_orthonormal {ι : Type*} (q : ι → PositionHilbert)
    (hq : Orthonormal ℂ q) : Orthonormal ℂ (fun i => physicalFourier (q i)) :=
  hq.comp_linearIsometry physicalFourier.toLinearIsometry

def transportedPair (R : ℝ) (A B : Source.Space) (i : Fin 2) : MomentumHilbert :=
  physicalFourier (SourceModeFockIsometry.actualPair R A B i)

theorem transported_pair_orthonormal {R : ℝ} (A B : Source.Space)
    (hR : 0<R) (hsep : 2*R<dist A B) : Orthonormal ℂ (transportedPair R A B) :=
  transport_orthonormal _ (SourceModeFockIsometry.actual_pair_orthonormal A B hR hsep)

theorem transported_pair_zero (R : ℝ) (A B : Source.Space) :
    transportedPair R A B 0=physicalPacket R A := by
  simp (config := {congrConsts := false}) only [transportedPair,SourceModeFockIsometry.actualPair,if_pos rfl,ite_true,physicalPacket]
theorem transported_pair_one (R : ℝ) (A B : Source.Space) :
    transportedPair R A B 1=physicalPacket R B := by
  simp (config := {congrConsts := false}) [transportedPair,SourceModeFockIsometry.actualPair,physicalPacket]

/-- TWO spatial modes per OBJECT, all FOUR in the PARTICLE species. The
object label does not identify particle/antiparticle charge. -/
def object1Modes (R : ℝ) (centers : Fin 4 → Source.Space) : Fin 2 → MomentumHilbert :=
  transportedPair R (centers 0) (centers 1)
def object2Modes (R : ℝ) (centers : Fin 4 → Source.Space) : Fin 2 → MomentumHilbert :=
  transportedPair R (centers 2) (centers 3)

theorem object1_modes_orthonormal {R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0<R) (hsep : 2*R<dist (centers 0) (centers 1)) :
    Orthonormal ℂ (object1Modes R centers) :=
  transported_pair_orthonormal _ _ hR hsep

theorem object2_modes_orthonormal {R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0<R) (hsep : 2*R<dist (centers 2) (centers 3)) :
    Orthonormal ℂ (object2Modes R centers) :=
  transported_pair_orthonormal _ _ hR hsep

/-- Within-object pairs, not a particle/antiparticle preparation split. -/
theorem object_pair_mode_inputs {R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0<R) (hA : 2*R<dist (centers 0) (centers 1))
    (hB : 2*R<dist (centers 2) (centers 3)) :
    Orthonormal ℂ (object1Modes R centers) ∧
      Orthonormal ℂ (object2Modes R centers) :=
  ⟨object1_modes_orthonormal centers hR hA,object2_modes_orthonormal centers hR hB⟩

theorem original_four_packets (R : ℝ) (centers : Fin 4 → Source.Space) :
    object1Modes R centers 0=physicalPacket R (centers 0) ∧
    object1Modes R centers 1=physicalPacket R (centers 1) ∧
    object2Modes R centers 0=physicalPacket R (centers 2) ∧
    object2Modes R centers 1=physicalPacket R (centers 3) :=
  ⟨transported_pair_zero _ _ _,transported_pair_one _ _ _,
    transported_pair_zero _ _ _,transported_pair_one _ _ _⟩

/-- Actual original four object/branch modes, ALL in the a-particle space.
The antiparticle Fock factor of the prepared input is in its vacuum. -/
def sourcePacketModes (R : ℝ) (centers : Fin 4 → Source.Space) (i : Fin 4) : MomentumHilbert :=
  physicalPacket R (centers i)

theorem source_packet_modes_orthonormal {R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0<R) (hsep : ∀ i j : Fin 4,i≠j → 2*R<dist (centers i) (centers j)) :
    Orthonormal ℂ (sourcePacketModes R centers) := by
  change Orthonormal ℂ (fun i : Fin 4 => physicalFourier (Source.packet R (centers i)))
  apply transport_orthonormal
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K,Source.packet_norm hR]
    norm_num
  · rw [if_neg hij]
    exact SourceModeFockIsometry.actual_packets_orthogonal _ _ (hsep i j hij)

/-- A convenient matched finite regulator takes e=h=the same actual four
one-particle functions. This is BASIS data only, not an antiparticle excitation. -/
theorem original_W_mode_inputs {R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0<R) (hsep : ∀ i j : Fin 4,i≠j → 2*R<dist (centers i) (centers j)) :
    Orthonormal ℂ (sourcePacketModes R centers) ∧
      Orthonormal ℂ (sourcePacketModes R centers) :=
  ⟨source_packet_modes_orthonormal centers hR hsep,
    source_packet_modes_orthonormal centers hR hsep⟩

def object1Index (i : Fin 2) : Fin 4 := ⟨i.val,by omega⟩
def object2Index (j : Fin 2) : Fin 4 := ⟨j.val+2,by omega⟩

theorem object_indices_distinct (i j : Fin 2) : object1Index i≠object2Index j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val=j.val+2 at hv
  omega

/-- Original branch: N particles in each of its two selected object modes,
zero in the other particle modes. All antiparticle occupations remain zero. -/
def sourceBranchOccupation (N : ℕ) (i j : Fin 2) : ActualGaussianCore.Occ (Fin 4) :=
  fun k => (if k=object1Index i then N else 0)+(if k=object2Index j then N else 0)

theorem source_branch_occupation_first (N : ℕ) (i j : Fin 2) :
    sourceBranchOccupation N i j (object1Index i)=N := by
  simp (config := {congrConsts := false}) only [sourceBranchOccupation,if_pos rfl,ite_true,if_neg (object_indices_distinct i j),add_zero]
theorem source_branch_occupation_second (N : ℕ) (i j : Fin 2) :
    sourceBranchOccupation N i j (object2Index j)=N := by
  simp (config := {congrConsts := false}) only [sourceBranchOccupation,if_pos rfl,ite_true,if_neg (Ne.symm (object_indices_distinct i j)),zero_add]
theorem source_branch_occupation_other (N : ℕ) (i j : Fin 2) (k : Fin 4)
    (h1 : k≠object1Index i) (h2 : k≠object2Index j) : sourceBranchOccupation N i j k=0 := by
  simp (config := {congrConsts := false}) only [sourceBranchOccupation,if_neg h1,if_neg h2,zero_add]

def sourceBranchCore (N : ℕ) (i j : Fin 2) : ActualGaussianCore.JointCore (Fin 4) :=
  Finsupp.single (sourceBranchOccupation N i j,0) 1

theorem source_branch_antiparticle_vacuum (N : ℕ) (i j : Fin 2)
    (p r : ActualGaussianCore.Occ (Fin 4)) (hr : r≠0) : sourceBranchCore N i j (p,r)=0 := by
  have hn : (sourceBranchOccupation N i j,0)≠(p,r) := by
    intro h
    exact hr (congrArg Prod.snd h).symm
  simp (config := {congrConsts := false}) only [sourceBranchCore,Finsupp.single_apply,if_neg hn]

end SixBirdsQGGR.Literature.ActualPhysicalFourierState
end
