import SixBirdsQGGR.Continuum.NativeD3GeometricCoreCommutator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
P5481, original V2.C3.BRACKETS: intrinsic readout extension geometry.
SOURCE ONLY / UNCOMPILED / AXIOMS UNCHECKED / UNCREDITED.
The import above denotes the frozen P5463 packet in root's scratch tree.
Every intrinsic smooth complex C_c readout is covered, on the actual full
native sphere including both poles. No extension/coverage premise is used.
Ambient Euclidean coordinates are readout geometry only, never state data.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Metric
open scoped Topology ContDiff Manifold CompactlySupported Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3IntrinsicReadoutExtension
open C2GlobalSphere C3NativeD3SpatialAction C3NativeD3GeometricCoreCommutator

/-! First zero extension: UV<1 times the entire sphere to E2 times sphere. -/

def productExtension (f : C_c(FullTarget, ℂ)) : ProductSpace → ℂ :=
  (Subtype.val : FullTarget → ProductSpace).extend f 0

theorem productExtension_smooth (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) :
    ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (productExtension f) :=
  ContMDiff.extend_zero f.hasCompactSupport hf

theorem productExtension_compact (f : C_c(FullTarget, ℂ)) :
    HasCompactSupport (productExtension f) :=
  f.hasCompactSupport.extend_zero continuous_subtype_val

@[simp] theorem productExtension_native (f : C_c(FullTarget, ℂ)) (x : FullTarget) :
    productExtension f x.val = f x :=
  Subtype.val_injective.extend_apply f 0 x

/-- Actual compact UV projection of the intrinsic topological support. -/
def uvSupport (f : C_c(FullTarget, ℂ)) : Set E2 :=
  (fun x : FullTarget => x.val.1) '' tsupport (f : FullTarget → ℂ)

theorem uvSupport_compact (f : C_c(FullTarget, ℂ)) : IsCompact (uvSupport f) :=
  f.hasCompactSupport.image (continuous_fst.comp continuous_subtype_val)

theorem uvSupport_inside (f : C_c(FullTarget, ℂ)) {u : E2}
    (hu : u ∈ uvSupport f) : u 0 * u 1 < 1 := by
  rcases hu with ⟨x,_,rfl⟩
  exact x.property

theorem productExtension_nonzero_uv (f : C_c(FullTarget, ℂ)) (p : ProductSpace)
    (hp : productExtension f p ≠ 0) : p.1 ∈ uvSupport f := by
  have ht : p ∈ tsupport (productExtension f) := subset_tsupport _ hp
  obtain ⟨x,hx,hxp⟩ :=
    f.hasCompactSupport.tsupport_extend_zero_subset
      (g := (Subtype.val : FullTarget → ProductSpace)) continuous_subtype_val ht
  exact ⟨x,hx,congrArg Prod.fst hxp⟩

/-! Smooth radial retraction on punctured ambient Euclidean space. -/

def punctured : TopologicalSpace.Opens Ambient :=
  ⟨{z | z.2 ≠ 0},isOpen_ne_fun continuous_snd continuous_const⟩

def radialNorm (z : punctured) : ℝ := ‖z.val.2‖

theorem radialNorm_ne_zero (z : punctured) : radialNorm z ≠ 0 :=
  norm_ne_zero_iff.mpr z.property

theorem radialNorm_smooth : ContMDiff 𝓘(ℝ,Ambient) 𝓘(ℝ,ℝ) ∞ radialNorm := by
  intro z
  apply (contMDiffAt_subtype_iff (f := fun w : Ambient => ‖w.2‖)).mpr
  exact ((contDiffAt_norm ℝ z.property).comp z.val contDiffAt_snd).contMDiffAt

def radialVector (z : punctured) : E3 := (radialNorm z)⁻¹ • z.val.2

theorem radialVector_smooth : ContMDiff 𝓘(ℝ,Ambient) 𝓘(ℝ,E3) ∞ radialVector := by
  intro z
  apply (contMDiffAt_subtype_iff (f := fun w : Ambient => ‖w.2‖⁻¹ • w.2)).mpr
  have hn : ContDiffAt ℝ ∞ (fun w : Ambient => ‖w.2‖) z.val :=
    (contDiffAt_norm ℝ z.property).comp z.val contDiffAt_snd
  exact ((hn.inv (norm_ne_zero_iff.mpr z.property)).smul contDiffAt_snd).contMDiffAt

theorem radialVector_mem_sphere (z : punctured) : radialVector z ∈ Metric.sphere (0 : E3) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  simp (config := {congrConsts := false}) only [radialVector,radialNorm,norm_smul,norm_inv,norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.property)

def radialSphere : punctured → Sphere := Set.codRestrict radialVector _ radialVector_mem_sphere

theorem radialSphere_smooth : ContMDiff 𝓘(ℝ,Ambient) (𝓡 2) ∞ radialSphere :=
  radialVector_smooth.codRestrict_sphere radialVector_mem_sphere

def radialRetraction (z : punctured) : ProductSpace := (z.val.1,radialSphere z)

theorem radialRetraction_smooth :
    ContMDiff 𝓘(ℝ,Ambient) ProductModel ∞ radialRetraction :=
  (contDiff_fst.contMDiff.comp contMDiff_subtype_val).prodMk radialSphere_smooth

/-- Positive shell cutoff; radius 1 lies in its plateau. -/
def radiusBump : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

@[simp] theorem radiusBump_one : radiusBump 1 = 1 :=
  radiusBump.one_of_mem_closedBall (by
    simp (config := {congrConsts := false}) only [Metric.mem_closedBall,dist_self]
    exact radiusBump.rIn_pos.le)

def shell : Set E3 := {y | (1:ℝ)/2 ≤ ‖y‖ ∧ ‖y‖ ≤ (3:ℝ)/2}

theorem shell_closed : IsClosed shell :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem shell_compact : IsCompact shell := by
  apply (isCompact_closedBall (0 : E3) ((3:ℝ)/2)).of_isClosed_subset shell_closed
  intro y hy
  simpa (config := {congrConsts := false}) only [Metric.mem_closedBall,dist_zero_right] using hy.2

theorem shell_ne_zero {y : E3} (hy : y ∈ shell) : y ≠ 0 := by
  intro he
  have h := hy.1
  rw [he,norm_zero] at h
  norm_num at h

theorem radiusBump_nonzero_shell {r : ℝ} (hr : radiusBump r ≠ 0) :
    (1:ℝ)/2 ≤ r ∧ r ≤ (3:ℝ)/2 := by
  have ht := subset_tsupport (radiusBump : ℝ → ℝ) hr
  rw [radiusBump.tsupport_eq] at ht
  have hd : |r-1| ≤ (1:ℝ)/2 := by
    simpa (config := {congrConsts := false}) only [Metric.mem_closedBall,Real.dist_eq,radiusBump] using ht
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor <;> linarith

def supportBox (f : C_c(FullTarget, ℂ)) : Set Ambient := uvSupport f ×ˢ shell

theorem supportBox_compact (f : C_c(FullTarget, ℂ)) : IsCompact (supportBox f) :=
  (uvSupport_compact f).prod shell_compact

theorem supportBox_punctured (f : C_c(FullTarget, ℂ)) :
    supportBox f ⊆ Set.range (Subtype.val : punctured → Ambient) := by
  intro z hz
  exact ⟨⟨z,shell_ne_zero hz.2⟩,rfl⟩

theorem supportBox_inside (f : C_c(FullTarget, ℂ)) : supportBox f ⊆ ambientDomain := by
  intro z hz
  exact uvSupport_inside f hz.1

/-! The lifted function has actual compact support before zero extension. -/

def puncturedProfile (f : C_c(FullTarget, ℂ)) (z : punctured) : ℂ :=
  radiusBump (radialNorm z) • productExtension f (radialRetraction z)

theorem puncturedProfile_smooth (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) :
    ContMDiff 𝓘(ℝ,Ambient) 𝓘(ℝ,ℂ) ∞ (puncturedProfile f) :=
  (radiusBump.contDiff.contMDiff.comp radialNorm_smooth).smul
    ((productExtension_smooth f hf).comp radialRetraction_smooth)

theorem puncturedProfile_support_subset (f : C_c(FullTarget, ℂ)) :
    Function.support (puncturedProfile f) ⊆
      (Subtype.val : punctured → Ambient) ⁻¹' supportBox f := by
  intro z hz
  have hb : radiusBump (radialNorm z) ≠ 0 := by
    intro he
    exact hz (by simp (config := {congrConsts := false}) [puncturedProfile,he])
  have hp : productExtension f (radialRetraction z) ≠ 0 := by
    intro he
    exact hz (by simp (config := {congrConsts := false}) [puncturedProfile,he])
  exact ⟨productExtension_nonzero_uv f _ hp,radiusBump_nonzero_shell hb⟩

theorem puncturedProfile_tsupport_subset (f : C_c(FullTarget, ℂ)) :
    tsupport (puncturedProfile f) ⊆
      (Subtype.val : punctured → Ambient) ⁻¹' supportBox f :=
  closure_minimal (puncturedProfile_support_subset f)
    ((supportBox_compact f).isClosed.preimage continuous_subtype_val)

theorem puncturedProfile_compact (f : C_c(FullTarget, ℂ)) :
    HasCompactSupport (puncturedProfile f) := by
  have hK : IsCompact ((Subtype.val : punctured → Ambient) ⁻¹' supportBox f) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (supportBox_compact f) (supportBox_punctured f)
  exact hK.of_isClosed_subset (isClosed_tsupport _) (puncturedProfile_tsupport_subset f)

/-! Second zero extension: the radial cutoff removes the origin singularity. -/

def ambientProfile (f : C_c(FullTarget, ℂ)) : Ambient → ℂ :=
  (Subtype.val : punctured → Ambient).extend (puncturedProfile f) 0

theorem ambientProfile_smooth (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) :
    ContDiff ℝ ∞ (ambientProfile f) :=
  (ContMDiff.extend_zero (puncturedProfile_compact f) (puncturedProfile_smooth f hf)).contDiff

theorem ambientProfile_compact (f : C_c(FullTarget, ℂ)) : HasCompactSupport (ambientProfile f) :=
  (puncturedProfile_compact f).extend_zero continuous_subtype_val

theorem ambientProfile_tsupport_subset (f : C_c(FullTarget, ℂ)) :
    tsupport (ambientProfile f) ⊆ supportBox f := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ :=
    (puncturedProfile_compact f).tsupport_extend_zero_subset continuous_subtype_val hz
  exact puncturedProfile_tsupport_subset f hw

theorem ambientProfile_inside (f : C_c(FullTarget, ℂ)) :
    tsupport (ambientProfile f) ⊆ ambientDomain :=
  (ambientProfile_tsupport_subset f).trans (supportBox_inside f)

def nativePunctured (x : FullTarget) : punctured :=
  ⟨nativeEmbedding x,by
    change (x.val.2 : E3) ≠ 0
    have hn : ‖(x.val.2 : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.val.2.property
    intro he
    have : (0:ℝ) = 1 := by simpa (config := {congrConsts := false}) [he] using hn
    norm_num at this⟩

@[simp] theorem radialNorm_native (x : FullTarget) : radialNorm (nativePunctured x) = 1 :=
  mem_sphere_zero_iff_norm.mp x.val.2.property

@[simp] theorem radialRetraction_native (x : FullTarget) :
    radialRetraction (nativePunctured x) = x.val := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (radialNorm (nativePunctured x))⁻¹ • (x.val.2 : E3) = (x.val.2 : E3)
    rw [radialNorm_native,inv_one,one_smul]

theorem ambientProfile_native (f : C_c(FullTarget, ℂ)) (x : FullTarget) :
    ambientProfile f (nativeEmbedding x) = f x := by
  change (Subtype.val : punctured → Ambient).extend (puncturedProfile f) 0
    (Subtype.val (nativePunctured x)) = f x
  rw [Subtype.val_injective.extend_apply]
  simp (config := {congrConsts := false}) only [puncturedProfile,radialNorm_native,radiusBump_one,
    radialRetraction_native,one_smul,productExtension_native]

/-- Constructed extension, not an extension-existence field or assumed coverage. -/
def intrinsicAmbientExtension (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) : AmbientReadout where
  profile := ⟨⟨ambientProfile f,(ambientProfile_smooth f hf).continuous⟩,ambientProfile_compact f⟩
  smooth := ambientProfile_smooth f hf
  inside := ambientProfile_inside f

@[simp] theorem intrinsicAmbientExtension_native (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) (x : FullTarget) :
    (intrinsicAmbientExtension f hf).native x = f x :=
  ambientProfile_native f x

/-- Restriction onto EVERY intrinsic complex compact smooth readout is surjective. -/
theorem intrinsicReadout_ambientExtension (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) :
    ∃ a : AmbientReadout, ∀ x : FullTarget, a.native x = f x :=
  ⟨intrinsicAmbientExtension f hf,intrinsicAmbientExtension_native f hf⟩

/-! Well-defined native Lie return: ambient extension choices cannot change it. -/

theorem ambientLie_native_independent (a b : AmbientReadout)
    (hab : ∀ x : FullTarget, a.native x = b.native x) (x : FullTarget) :
    a.lie.native x = b.lie.native x := by
  have ha := native_readout_hasDerivAt a x 0
  have hb := native_readout_hasDerivAt b x 0
  have he : (fun t : ℝ => a.native (phi t x)) = (fun t : ℝ => b.native (phi t x)) :=
    funext (fun t => hab (phi t x))
  rw [he] at ha
  simpa (config := {congrConsts := false}) only [phi_zero] using ha.unique hb

theorem lieIter_native_independent (a b : AmbientReadout)
    (hab : ∀ x : FullTarget, a.native x = b.native x) (n : ℕ) :
    ∀ x : FullTarget, (lieIter a n).native x = (lieIter b n).native x := by
  induction n with
  | zero => exact hab
  | succ n ih => exact ambientLie_native_independent (lieIter a n) (lieIter b n) ih

/-- Definition on the actual intrinsic native carrier, with actual shear orbit. -/
def intrinsicLie (f : FullTarget → ℂ) (x : FullTarget) : ℂ :=
  deriv (fun t : ℝ => f (phi t x)) 0

theorem intrinsicLie_extension_return (f : FullTarget → ℂ) (a : AmbientReadout)
    (ha : ∀ x : FullTarget, a.native x = f x) (x : FullTarget) :
    intrinsicLie f x = a.lie.native x := by
  have hd := native_readout_hasDerivAt a x 0
  have he : (fun t : ℝ => a.native (phi t x)) = (fun t : ℝ => f (phi t x)) :=
    funext (fun t => ha (phi t x))
  rw [he] at hd
  simpa (config := {congrConsts := false}) only [intrinsicLie,phi_zero] using hd.deriv

theorem intrinsicReadout_hasDerivAt (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ))
    (x : FullTarget) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (phi t x)) (intrinsicLie f (phi s x)) s := by
  let a := intrinsicAmbientExtension f hf
  have ha : ∀ y : FullTarget, a.native y = f y := intrinsicAmbientExtension_native f hf
  have hd := native_readout_hasDerivAt a x s
  have he : (fun t : ℝ => a.native (phi t x)) = (fun t : ℝ => f (phi t x)) :=
    funext (fun t => ha (phi t x))
  rw [he,← intrinsicLie_extension_return f a ha (phi s x)] at hd
  exact hd

theorem intrinsicLie_smooth_compact (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) :
    ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (intrinsicLie f) ∧ HasCompactSupport (intrinsicLie f) := by
  let a := intrinsicAmbientExtension f hf
  have ha : ∀ y : FullTarget, a.native y = f y := intrinsicAmbientExtension_native f hf
  have he : intrinsicLie f = a.lie.native :=
    funext (intrinsicLie_extension_return f a ha)
  rw [he]
  exact ⟨a.lie.native_smooth,a.lie.native_compact⟩

end SixBirdsQGGR.Continuum.C3NativeD3IntrinsicReadoutExtension
end
