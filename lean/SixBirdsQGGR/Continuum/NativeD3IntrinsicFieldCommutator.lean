import SixBirdsQGGR.Continuum.NativeD3FullFieldCommutator
import SixBirdsQGGR.Continuum.NativeD3IntrinsicReadoutExtension

/-!
Original V2.C3.BRACKETS. Root construction SOURCE ONLY / UNCOMPILED /
AXIOMS UNCHECKED / UNCREDITED. The two input bridges are accepted.
The operator is defined directly from the intrinsic readout, without selecting
an extension. The earned extension is used only in the proofs. Old Bulk/H/K,
all Aux and both internal registers remain unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ContDiff Manifold CompactlySupported Classical BoundedContinuousFunction

namespace SixBirdsQGGR.Continuum.C3NativeD3IntrinsicFieldCommutator
open C2GlobalSphere C2GlobalNativeSampling C2D3CompletedFieldReturn
open C3NativeD3SpatialAction C3NativeD3FactorCovariance
open C3NativeD3DenseOrbitCore C3NativeD3GeometricCoreCommutator
open C3NativeD3FullFieldCommutator C3NativeD3IntrinsicReadoutExtension

/-- Cache precisely the already available real structure, without changing it. -/
private def fieldRealSpace (M : ℝ) (hM : 0 < M) : NormedSpace ℝ (K M hM) := inferInstance
attribute [local instance] fieldRealSpace

private def fieldRealModule (M : ℝ) (hM : 0 < M) : Module ℝ (K M hM) :=
  (fieldRealSpace M hM).toModule
attribute [local instance] fieldRealModule

private def fieldRealComplexTower (M : ℝ) (hM : 0 < M) :
    IsScalarTower ℝ ℂ (K M hM) := inferInstance
attribute [local instance] fieldRealComplexTower

private def fieldComplexRealComm (M : ℝ) (hM : 0 < M) :
    SMulCommClass ℂ ℝ (K M hM) where
  smul_comm c r v := by
    calc
      c • (r • v) = c • ((algebraMap ℝ ℂ r) • v) :=
        congrArg (fun w : K M hM => c • w) (algebraMap_smul ℂ r v).symm
      _ = (c * algebraMap ℝ ℂ r) • v := smul_smul _ _ _
      _ = (algebraMap ℝ ℂ r * c) • v :=
        congrArg (fun z : ℂ => z • v) (mul_comm _ _)
      _ = (algebraMap ℝ ℂ r) • (c • v) := (smul_smul _ _ _).symm
      _ = r • (c • v) := algebraMap_smul ℂ r (c • v)
attribute [local instance] fieldComplexRealComm

private def fieldOperatorRealSpace (M : ℝ) (hM : 0 < M) :
    NormedSpace ℝ (K M hM →L[ℂ] K M hM) := inferInstance
attribute [local instance] fieldOperatorRealSpace

private def fieldOperatorRealModule (M : ℝ) (hM : 0 < M) : Module ℝ (K M hM →L[ℂ] K M hM) :=
  (fieldOperatorRealSpace M hM).toModule
attribute [local instance] fieldOperatorRealModule

/-- The actual intrinsic readout operator: it does not depend on a smoothness
proof or on any ambient extension. -/
def intrinsicFieldMultiplier (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ)) : K M hM →L[ℂ] K M hM :=
  factorReadoutLift M hM j f.toBoundedContinuousFunction

theorem intrinsicFieldMultiplier_eq_original (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ)) :
    intrinsicFieldMultiplier M hM j f =
      factorMultiplier M hM j f f.continuous.measurable
        (readoutBound f.toBoundedContinuousFunction)
        (readoutBound_pos f.toBoundedContinuousFunction)
        (readoutBound_apply f.toBoundedContinuousFunction) := rfl

theorem intrinsicFieldMultiplier_norm (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ)) :
    ‖intrinsicFieldMultiplier M hM j f‖ ≤ 2*‖f.toBoundedContinuousFunction‖ :=
  boundedFactor_norm M hM j f.toBoundedContinuousFunction

/-- Pointwise native return, not an extension-choice premise on the final
intrinsic theorem. This equality applies to every actual extension. -/
theorem intrinsicFieldMultiplier_eq_geometric (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ)) (a : AmbientReadout)
    (ha : ∀ x : FullTarget, a.native x = f x) :
    intrinsicFieldMultiplier M hM j f = geometricFieldMultiplier M hM j a := by
  have he : f.toBoundedContinuousFunction = nativeReadoutOrbit a 0 0 := by
    apply BoundedContinuousFunction.ext
    intro x
    change f x = a.native (phi 0 x)
    exact (ha x).symm.trans (congrArg a.native (phi_zero x)).symm
  exact (congrArg (factorReadoutLift M hM j) he).trans
    (fieldReadoutOrbit_initial M hM j a 0)

/-- The actual intrinsic Lie readout, with compactness and continuity earned
from the checked intrinsic derivative theorem. -/
def intrinsicLieCc (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) : C_c(FullTarget, ℂ) :=
  ⟨⟨intrinsicLie f,(intrinsicLie_smooth_compact f hf).1.continuous⟩,
    (intrinsicLie_smooth_compact f hf).2⟩

theorem intrinsicFieldMultiplier_domain_invariance (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ))
    (v : FieldSmoothDomain M hM) :
    intrinsicFieldMultiplier M hM j f v.val ∈ FieldSmoothDomain M hM := by
  let a := intrinsicAmbientExtension f hf
  have he := intrinsicFieldMultiplier_eq_geometric M hM j f a
    (intrinsicAmbientExtension_native f hf)
  exact Eq.mp (congrArg (fun T : K M hM →L[ℂ] K M hM =>
    T v.val ∈ FieldSmoothDomain M hM) he.symm)
      (geometricFieldMultiplier_domain_invariance M hM j a v)

/-- Literal all-intrinsic-readout commutator on the actual common smooth
domain, with the actual intrinsic derivative on its right side. -/
theorem intrinsicFieldMultiplier_commutator (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ))
    (v : FieldSmoothDomain M hM) :
    fieldGenerator M hM ⟨intrinsicFieldMultiplier M hM j f v.val,
      intrinsicFieldMultiplier_domain_invariance M hM j f hf v⟩ -
      intrinsicFieldMultiplier M hM j f (fieldGenerator M hM v) =
        intrinsicFieldMultiplier M hM j (intrinsicLieCc f hf) v.val := by
  let a := intrinsicAmbientExtension f hf
  have h0 := intrinsicFieldMultiplier_eq_geometric M hM j f a
    (intrinsicAmbientExtension_native f hf)
  have hder (x : FullTarget) : a.lie.native x = intrinsicLieCc f hf x :=
    (intrinsicLie_extension_return f a (intrinsicAmbientExtension_native f hf) x).symm
  have h1 := intrinsicFieldMultiplier_eq_geometric M hM j (intrinsicLieCc f hf) a.lie hder
  have hv : (⟨intrinsicFieldMultiplier M hM j f v.val,
      intrinsicFieldMultiplier_domain_invariance M hM j f hf v⟩ : FieldSmoothDomain M hM) =
    ⟨geometricFieldMultiplier M hM j a v.val,
      geometricFieldMultiplier_domain_invariance M hM j a v⟩ :=
    Subtype.ext (congrArg (fun T : K M hM →L[ℂ] K M hM => T v.val) h0)
  have hg := congrArg (fieldGenerator M hM) hv
  have hm := congrArg (fun T : K M hM →L[ℂ] K M hM => T (fieldGenerator M hM v)) h0
  have ho := congrArg (fun T : K M hM →L[ℂ] K M hM => T v.val) h1
  exact (congrArg₂ (fun x y : K M hM => x-y) hg hm).trans
    ((geometricFieldMultiplier_commutator M hM j a v).trans ho.symm)

/-- Operator-norm smoothness of the actual conjugation orbit for every
intrinsic compact smooth native readout and every original factor. -/
theorem intrinsicFieldMultiplier_conjugation_smooth (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ))
    (hf : ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ (f : FullTarget → ℂ)) :
    ContDiff ℝ ∞ (fun s : ℝ => (fieldAction M hM s).toContinuousLinearMap.comp
      ((intrinsicFieldMultiplier M hM j f).comp
        (fieldAction M hM (-s)).toContinuousLinearMap)) := by
  let a := intrinsicAmbientExtension f hf
  have h0 := intrinsicFieldMultiplier_eq_geometric M hM j f a
    (intrinsicAmbientExtension_native f hf)
  have he : (fun s : ℝ => (fieldAction M hM s).toContinuousLinearMap.comp
      ((intrinsicFieldMultiplier M hM j f).comp (fieldAction M hM (-s)).toContinuousLinearMap)) =
    (fun s : ℝ => (fieldAction M hM s).toContinuousLinearMap.comp
      ((geometricFieldMultiplier M hM j a).comp (fieldAction M hM (-s)).toContinuousLinearMap)) :=
    funext (fun s => congrArg (fun T : K M hM →L[ℂ] K M hM =>
      (fieldAction M hM s).toContinuousLinearMap.comp
        (T.comp (fieldAction M hM (-s)).toContinuousLinearMap)) h0)
  have hs : ContDiff ℝ ∞ (fun s : ℝ => (fieldAction M hM s).toContinuousLinearMap.comp
      ((geometricFieldMultiplier M hM j a).comp (fieldAction M hM (-s)).toContinuousLinearMap)) :=
    field_geometric_conjugation_smooth M hM j a 0
  exact Eq.mpr (congrArg (fun B : ℝ → (K M hM →L[ℂ] K M hM) => ContDiff ℝ ∞ B) he) hs

/-- All original Aux labels remain. The selected geometric readout is zero,
with both internal registers and every other mode arbitrary. -/
theorem intrinsicFieldMultiplier_auxiliary_zero (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : C_c(FullTarget, ℂ)) (v : InternalHilbert) (b c d : H M hM)
    (u : C2NativeLocalizedQuantum.Aux M hM) :
    intrinsicFieldMultiplier M hM j f
      (insertFactor M hM j v b c d (WithLp.toLp 2 (0,u))) = 0 := by
  apply (congrArg (fun T : K M hM →L[ℂ] K M hM =>
    T (insertFactor M hM j v b c d (WithLp.toLp 2 (0,u))))
      (intrinsicFieldMultiplier_eq_original M hM j f)).trans
  exact factorMultiplier_auxiliary_zero M hM j f f.continuous.measurable
    (readoutBound f.toBoundedContinuousFunction) (readoutBound_pos f.toBoundedContinuousFunction)
    (readoutBound_apply f.toBoundedContinuousFunction) v b c d u

end SixBirdsQGGR.Continuum.C3NativeD3IntrinsicFieldCommutator
end
