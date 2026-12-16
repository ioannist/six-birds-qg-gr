import SixBirdsQGGR.Completion.RadiationSampling
import SixBirdsQGGR.Stage2.NativeD3Bridge
import SixBirdsQGGR.Continuum.ActualNativeEntropyReturn

/-! One D3 response to the finite flux on every sampled ball. Fix the counting unit in flat space. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal D3CountingMatter Stage2.NativeD3Bridge
open scoped Matrix ComplexOrder

namespace Ball

variable {q : Data} (B : Ball q) (r : ℝ) (hr : B.admitted r) (N : ℕ)

def countUnit (r : ℝ) : ℝ := (4 * Real.pi * r ^ 3 / 3) / P6703.volumeReference

theorem count_volume : countUnit r * P6703.volumeReference = physMssBallVolume 0 r := by
  simp [countUnit, P6703.volumeReference, physMssBallVolume, physMssSphereArea,
    intervalIntegral.integral_const_mul, integral_pow]
  ring

def amplitude := B.sampled r hr N / P6703.energyUnit q.hbar

def direction : Parameter :=
  (-2 * B.amplitude r hr N, B.amplitude r hr N)

def state (t : ℝ) : Parameter := curve base (B.direction r hr N) t

theorem chart_formula (t : ℝ) :
    B.state r hr N t = P6703.nativeParameter (t * B.amplitude r hr N) := by
  simp [state, curve, direction, base, P6703.nativeParameter]
  ring

theorem lawful : lawfulTangent (B.direction r hr N) := by
  simp [lawfulTangent, dVolume, direction]

theorem fixed (t : ℝ) :
    D3CountingMatter.volume (B.state r hr N t) = P6703.volumeReference := by
  rw [state, lawful_curve_volume base _ (B.lawful r hr N) t, volume_eq]
  norm_num [base, P6703.volumeReference]

theorem collar :
    ∀ᶠ t : ℝ in 𝓝 0, D3CountingMatter.chart (B.state r hr N t) ∧ (B.state r hr N t).1 ≠ 1/2 ∧
      (∀ i, 1/20 ≤ D3CountingMatter.weight (B.state r hr N t).1 i) ∧
      (∀ i, 1/20 ≤ D3CountingMatter.weight (B.state r hr N t).2 i) := by
  have hc : ContinuousAt (fun t : ℝ => |t * B.amplitude r hr N|) 0 := by fun_prop
  have h0 : |0 * B.amplitude r hr N| < 1 / 40 := by norm_num
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with t ht
  change |t * B.amplitude r hr N| < 1 / 40 at ht
  obtain ⟨hm, ha⟩ := P6703.original_uniform_chart ht.le
  rw [B.chart_formula]
  refine ⟨hm, ?_, ha⟩
  simp only [P6703.nativeParameter]
  linarith [(abs_lt.mp ht).1]

def cut (z : Parameter) : ℝ :=
  CutGraph.minCut Geometry.graph Geometry.terminals Geometry.region (Geometry.capacity z.1)

/-- The original two parents recover the volume and the energy of the very same full code.
The radius is the selected physical radius, while the unit uses only the reference radius. -/
structure Native (q : Data) (B : Ball q) (r : ℝ) (z : Chart) : Prop where
  positive : (fullAdapter (nativeMatrix z)).PosSemidef
  normalized : Matrix.trace (fullAdapter (nativeMatrix z)) = 1
  full : fullAdapter (nativeMatrix z) = (qQFull z.val).matrix
  count : recoverP (nativeMatrix z) + 2 * recoverQ (nativeMatrix z) = D3CountingMatter.volume z.val
  calibrated : countUnit r * (recoverP (nativeMatrix z) + 2 * recoverQ (nativeMatrix z)) =
    actualBallVolume (metric q) B.chart (B.radius r)
  observed : (Matrix.trace (partialTraceRight (fullAdapter (nativeMatrix z)) *
    physicalMatterHamiltonian)).re = recoverQ (nativeMatrix z)
  measured : recoverQ (nativeMatrix z) = D3CountingMatter.energy z.val
  strict : z.val.1 ≠ 1/2
  minimum : areaEntropy z.val = cut z.val
  entropy : totalEntropy z.val = areaEntropy z.val + bulkEntropy z.val

theorem finite_native :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ hc : D3CountingMatter.chart (B.state r hr N t),
      Native q B r ⟨B.state r hr N t, hc⟩ := by
  filter_upwards [B.collar r hr N] with t ht
  let z : Chart := ⟨B.state r hr N t, ht.1⟩
  have hcount := volume_from_both_original_parents z
  have hp := adapter_positive_trace_one z
  refine ⟨ht.1, hp.1, hp.2, fullAdapter_native z, hcount.symm, ?_,
    energy_from_original_quantum_parent z, ?_, ht.2.1, strict_cut_return z ht.2.1,
    registered_harlow_return _⟩
  · rw [← hcount, hr.1.2.2]
    change countUnit r * D3CountingMatter.volume (B.state r hr N t) = _
    rw [B.fixed, count_volume]
  · rw [energy_eq ht.1]
    exact congrArg Prod.snd (recover_parameters z)

theorem physical_units :
    P6703.energyUnit q.hbar * B.amplitude r hr N = B.sampled r hr N := by
  have h : 0 < P6703.energyUnit q.hbar := by
    have := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have := q.hh
    unfold P6703.energyUnit
    positivity
  exact mul_div_cancel₀ _ h.ne'

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
