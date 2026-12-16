import Mathlib
import SixBirdsQGGR.Continuum.C2NativeDistributedRegionModes
import SixBirdsQGGR.Continuum.NativeAntichainQuantum
import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn

/-!
ORIGINAL V2.C2.JOINT. SOURCE ONLY, UNCOMPILED.
An explicit tensor field extension, with actual original Physical registers.
Local alphabet = Option Physical x Option Physical x Fin 2. The two Option
factors label the TWO ORDERED ORIGINAL boundary registers, not postulated
bosons/fermions. The last factor is the original geometric sampling marker.
The extension does NOT identify its density with the old anchored site density.
No old audit IO is executed. No target, isometry or source-return field is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical

namespace SixBirdsQGGR.Continuum.C2D3DistributedField

section FiniteField
variable {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

abbrev Material := P × P
abbrev Position := E × (E × E)
abbrev Local := Option P × (Option P × Fin 2)
abbrev Config := E → Local (P := P)
abbrev Source := Material (P := P) × Position (E := E)

/-- A single material token, including its genuine vacancy symbol. -/
def token (a : P) (e : E) : E → Option P := fun t => if t=e then some a else none

theorem token_injective : Function.Injective (fun ae : P × E => token ae.1 ae.2) := by
  rintro ⟨a,e⟩ ⟨b,f⟩ h
  have hef : e=f := by
    by_contra hne
    have ht := congrFun h e
    simp (config := {congrConsts := false}) [token, hne] at ht
  subst f
  have hab : a=b := by
    have ht := congrFun h e
    simpa (config := {congrConsts := false}) [token] using ht
  exact Prod.ext hab rfl

/-- A literal finite tensor-site basis configuration: two distributed material
tokens, and the independent original one-excitation geometric marker. -/
def placement (u : Source (E := E) (P := P)) : Config (E := E) (P := P) := fun t =>
  (token u.1.1 u.2.1 t, (token u.1.2 u.2.2.1 t, C2SiteTensor.oneHot u.2.2.2 t))

theorem placement_injective : Function.Injective (placement (E := E) (P := P)) := by
  rintro ⟨⟨a,b⟩,⟨e,f,g⟩⟩ ⟨⟨c,d⟩,⟨h,i,j⟩⟩ heq
  have hL : (a,e)=(c,h) := token_injective (by
    funext t
    exact congrArg Prod.fst (congrFun heq t))
  have hR : (b,f)=(d,i) := token_injective (by
    funext t
    exact congrArg (fun x : Local (P := P) => x.2.1) (congrFun heq t))
  have hG : g=j := C2SiteTensor.oneHot_injective (by
    funext t
    exact congrArg (fun x : Local (P := P) => x.2.2) (congrFun heq t))
  cases hL
  cases hR
  cases hG
  rfl

def siteEncoder : CMatrix (Config (E := E) (P := P)) (Source (E := E) (P := P)) :=
  basisEncoding placement

theorem siteEncoder_isometry : IsEncoding ((C2D3DistributedField.siteEncoder (E := E) (P := P))) :=
  basisEncoding_isometry _ placement_injective

/-- The position state is constructed independently of the material state;
its complete complex density, rather than only its diagonal, is retained. -/
def fieldState (ρ : Density (Material (P := P))) (σ : Density (Position (E := E))) :
    Density (Config (E := E) (P := P)) :=
  (ρ.tensor σ).encode (C2D3DistributedField.siteEncoder (E := E) (P := P)) siteEncoder_isometry

/-- Actual finite source density kernel: take coefficients along the constructed
site-code basis, before tracing any position register. -/
def sourceDensityKernel (A : CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P))) :
    CMatrix (Source (E := E) (P := P)) (Source (E := E) (P := P)) :=
  (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) * A * (C2D3DistributedField.siteEncoder (E := E) (P := P))

theorem sourceDensityKernel_return (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) :
    sourceDensityKernel (fieldState ρ σ).matrix = (ρ.tensor σ).matrix := by
  change ((Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) *
    ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * (ρ.tensor σ).matrix * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) * (C2D3DistributedField.siteEncoder (E := E) (P := P)) = _
  simp (config := {congrConsts := false}) only [← Matrix.mul_assoc]
  rw [siteEncoder_isometry, Matrix.one_mul]
  rw [Matrix.mul_assoc, siteEncoder_isometry, Matrix.mul_one]

def materialKernel (A : CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P))) :
    CMatrix (Material (P := P)) (Material (P := P)) :=
  partialTraceRight (sourceDensityKernel A)

theorem full_material_return (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) : materialKernel (fieldState ρ σ).matrix=ρ.matrix := by
  rw [materialKernel, sourceDensityKernel_return, C2TensorRegions.tensor_trace_right]

def markerEffect (t : E) : CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P)) :=
  Matrix.diagonal (fun c => if (c t).2.2=1 then 1 else 0)

def materialPresence (left : Bool) (t : E) :
    CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P)) :=
  Matrix.diagonal (fun c => if (if left then (c t).1 else (c t).2.1).isSome then 1 else 0)

/-- An actual sum of on-site internal observables in the left material species.
Vacuum contributes zero. This earns a spatial realization for the original
DIAGONAL energy, area and fixed-reference modular operators. -/
def leftSiteDiagonal (d : P → ℂ) :
    CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P)) :=
  Matrix.diagonal (fun c => ∑ t : E, match (c t).1 with | none => 0 | some a => d a)

theorem leftSiteDiagonal_compression (d : P → ℂ) :
    (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) * leftSiteDiagonal (E := E) d * (C2D3DistributedField.siteEncoder (E := E) (P := P)) =
      Matrix.diagonal (fun u : Source (E := E) (P := P) => d u.1.1) := by
  unfold leftSiteDiagonal C2D3DistributedField.siteEncoder
  rw [C2SiteTensor.diagonal_compression _ placement_injective]
  congr 1
  funext u
  change (∑ t : E, match token u.1.1 u.2.1 t with | none => 0 | some a => d a)=d u.1.1
  have h (t : E) : (match token u.1.1 u.2.1 t with | none => 0 | some a => d a) =
      if t=u.2.1 then d u.1.1 else 0 := by by_cases ht : t=u.2.1 <;> simp (config := {congrConsts := false}) [token,ht]
  simp_rw (config := {congrConsts := false}) [h]
  simp (config := {congrConsts := false})

theorem marker_effect_positive_complete (t : E) :
    (markerEffect (P := P) t).PosSemidef ∧
      (1-markerEffect (P := P) t).PosSemidef ∧
      markerEffect (P := P) t + (1-markerEffect t)=1 := by
  have hp : (markerEffect (P := P) t).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro c
    by_cases hc : (c t).2.2=1 <;> simp (config := {congrConsts := false}) [markerEffect,hc]
  have hc : (1-markerEffect (P := P) t)=Matrix.diagonal
      (fun c : Config (E := E) (P := P) => if (c t).2.2=1 then (0 : ℂ) else 1) := by
    ext c d
    by_cases hcd : c=d
    · subst d; by_cases hc : (c t).2.2=1 <;> simp (config := {congrConsts := false}) [markerEffect,hc]
    · simp (config := {congrConsts := false}) [markerEffect,Matrix.diagonal_apply,hcd]
  refine ⟨hp,?_,by abel⟩
  rw [hc]
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro c
  by_cases hc : (c t).2.2=1 <;> simp (config := {congrConsts := false}) [hc]

theorem markerEffect_compression (t : E) :
    (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) * markerEffect (P := P) t * (C2D3DistributedField.siteEncoder (E := E) (P := P)) =
      Matrix.diagonal (fun u : Source (E := E) (P := P) => if u.2.2.2=t then (1 : ℂ) else 0) := by
  unfold markerEffect C2D3DistributedField.siteEncoder
  rw [C2SiteTensor.diagonal_compression _ placement_injective]
  congr 1
  funext u
  by_cases ht : u.2.2.2=t
  · simp (config := {congrConsts := false}) [Function.comp_def,placement,C2SiteTensor.oneHot,ht]
  · simp (config := {congrConsts := false}) [Function.comp_def,placement,C2SiteTensor.oneHot,ht,Ne.symm ht]

def markerBorn (ρ : Density (Config (E := E) (P := P))) (t : E) : ℝ :=
  (Matrix.trace (markerEffect t * ρ.matrix)).re

theorem markerBorn_return (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) (t : E) :
    markerBorn (fieldState ρ σ) t = (∑ e : E, ∑ f : E, σ.matrix (e,f,t) (e,f,t)).re := by
  change (Matrix.trace (markerEffect t *
    ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * (ρ.tensor σ).matrix * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))))).re = _
  rw [trace_encoded_pairing, markerEffect_compression]
  change (Matrix.trace (Matrix.diagonal
    (fun u : Source (E := E) (P := P) => if u.2.2.2=t then (1 : ℂ) else 0) *
      (ρ.matrix ⊗ₖ σ.matrix))).re = _
  simp (config := {congrConsts := false}) only [Matrix.trace, Matrix.diagonal_mul, Matrix.diag_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw (config := {congrConsts := false}) [← Finset.mul_sum]
  let S : ℂ := ∑ e : E, ∑ f : E, σ.matrix (e,f,t) (e,f,t)
  change (∑ a : P, ∑ b : P, ρ.matrix (a,b) (a,b) * S).re = S.re
  have hinner (a : P) : (∑ b : P, ρ.matrix (a,b) (a,b) * S) =
      (∑ b : P, ρ.matrix (a,b) (a,b)) * S :=
    (Finset.sum_mul Finset.univ (fun b : P => ρ.matrix (a,b) (a,b)) S).symm
  have hfactor : (∑ a : P, ∑ b : P, ρ.matrix (a,b) (a,b) * S) =
      (∑ a : P, ∑ b : P, ρ.matrix (a,b) (a,b)) * S :=
    (Finset.sum_congr rfl (fun a _ => hinner a)).trans
      (Finset.sum_mul Finset.univ (fun a : P => ∑ b : P, ρ.matrix (a,b) (a,b)) S).symm
  rw [hfactor]
  have hρ : (∑ a : P, ∑ b : P, ρ.matrix (a,b) (a,b)) = 1 := by
    simpa (config := {congrConsts := false}) only [Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type] using ρ.trace_one
  rw [hρ, one_mul]

theorem leftSiteDiagonal_readout (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) (d : P → ℂ) :
    Matrix.trace (leftSiteDiagonal (E := E) d * (fieldState ρ σ).matrix) =
      Matrix.trace (Matrix.diagonal d * ρ.marginalRight.matrix) := by
  change Matrix.trace (leftSiteDiagonal d *
    ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * (ρ.tensor σ).matrix * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) = _
  rw [trace_encoded_pairing, leftSiteDiagonal_compression]
  have hst : (∑ e : E, ∑ f : E, ∑ g : E, σ.matrix (e,f,g) (e,f,g))=1 := by
    simpa (config := {congrConsts := false}) only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using σ.trace_one
  have hs (a b : P) : (∑ e : E, ∑ f : E, ∑ g : E,
      d a*(ρ.matrix (a,b) (a,b)*σ.matrix (e,f,g) (e,f,g)))=d a*ρ.matrix (a,b) (a,b) := by
    simp_rw (config := {congrConsts := false}) [← mul_assoc]
    simp_rw (config := {congrConsts := false}) [← Finset.mul_sum]
    rw [hst, mul_one]
  change Matrix.trace (Matrix.diagonal
    (fun u : Source (E := E) (P := P) => d u.1.1) * (ρ.matrix ⊗ₖ σ.matrix)) =
      Matrix.trace (Matrix.diagonal d * partialTraceRight ρ.matrix)
  simp (config := {congrConsts := false}) only [Matrix.trace, Matrix.diagonal_mul, Matrix.diag_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, partialTraceRight]
  simp_rw (config := {congrConsts := false}) [hs, Finset.mul_sum]

/-- Transport of a SPECIFIED source operator. This algebraic identity alone
does not admit arbitrary operators to the native physical protocol alphabet. -/
def physicalLift (O : CMatrix (Material (P := P)) (Material (P := P))) :
    CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P)) :=
  (C2D3DistributedField.siteEncoder (E := E) (P := P)) * (O ⊗ₖ (1 : CMatrix (Position (E := E)) (Position (E := E)))) * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P)))

theorem physicalLift_compression (O : CMatrix (Material (P := P)) (Material (P := P))) :
    (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))) * (C2D3DistributedField.physicalLift (E := E) (P := P) O) * (C2D3DistributedField.siteEncoder (E := E) (P := P)) =
      O ⊗ₖ (1 : CMatrix (Position (E := E)) (Position (E := E))) := by
  unfold physicalLift
  simp (config := {congrConsts := false}) only [← Matrix.mul_assoc]
  rw [siteEncoder_isometry, Matrix.one_mul]
  rw [Matrix.mul_assoc, siteEncoder_isometry, Matrix.mul_one]

theorem physical_readout_return (ρ : Density (Material (P := P)))
    (σ : Density (Position (E := E))) (O : CMatrix (Material (P := P)) (Material (P := P))) :
    Matrix.trace ((C2D3DistributedField.physicalLift (E := E) (P := P) O) * (fieldState ρ σ).matrix) = Matrix.trace (O * ρ.matrix) := by
  change Matrix.trace ((C2D3DistributedField.physicalLift (E := E) (P := P) O) *
    ((C2D3DistributedField.siteEncoder (E := E) (P := P)) * (ρ.tensor σ).matrix * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := E) (P := P))))) = _
  rw [trace_encoded_pairing, physicalLift_compression]
  change Matrix.trace ((O ⊗ₖ (1 : CMatrix (Position (E := E)) (Position (E := E)))) *
    (ρ.matrix ⊗ₖ σ.matrix)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
    σ.trace_one, mul_one]

def productAmplitude (u v χ : E → ℂ) (r : Position (E := E)) : ℂ := u r.1 * v r.2.1 * χ r.2.2

theorem productAmplitude_normalized (u v χ : E → ℂ)
    (hu : ∑ e, u e * star (u e)=1) (hv : ∑ e, v e * star (v e)=1)
    (hχ : ∑ e, χ e * star (χ e)=1) :
    (∑ r : Position (E := E), productAmplitude u v χ r * star (productAmplitude u v χ r))=1 := by
  have he (e f g : E) :
      (u e*v f*χ g)*star (u e*v f*χ g)=
      (u e*star (u e))*(v f*star (v f))*(χ g*star (χ g)) := by simp (config := {congrConsts := false}) only [star_mul]; ring
  simp (config := {congrConsts := false}) only [productAmplitude, Fintype.sum_prod_type, he,
    ← Finset.mul_sum, ← Finset.sum_mul, hu, hv, hχ, one_mul, mul_one]

def positionState (u v χ : E → ℂ)
    (hu : ∑ e, u e * star (u e)=1) (hv : ∑ e, v e * star (v e)=1)
    (hχ : ∑ e, χ e * star (χ e)=1) : Density (Position (E := E)) :=
  Density.pure (productAmplitude u v χ) (productAmplitude_normalized u v χ hu hv hχ)

theorem product_markerBorn (ρ : Density (Material (P := P))) (u v χ : E → ℂ)
    (hu : ∑ e, u e * star (u e)=1) (hv : ∑ e, v e * star (v e)=1)
    (hχ : ∑ e, χ e * star (χ e)=1) (t : E) :
    markerBorn (fieldState ρ (positionState u v χ hu hv hχ)) t = (χ t*star (χ t)).re := by
  rw [markerBorn_return]
  change (∑ e : E, ∑ f : E,
    (u e*v f*χ t)*star (u e*v f*χ t)).re = _
  have he (e f : E) : (u e*v f*χ t)*star (u e*v f*χ t)=
      (u e*star (u e))*(v f*star (v f))*(χ t*star (χ t)) := by simp (config := {congrConsts := false}) only [star_mul]; ring
  simp (config := {congrConsts := false}) only [he, ← Finset.mul_sum, ← Finset.sum_mul, hu, hv, one_mul]

/-- The left MATERIAL one-particle density, including its internal register.
This is not the original geometric sampling marker density. -/
def leftSourceDensityKernel
    (A : CMatrix (Config (E := E) (P := P)) (Config (E := E) (P := P))) :
    CMatrix (P × E) (P × E) := fun ae cf =>
  ∑ b : P, ∑ r : E, ∑ g : E,
    sourceDensityKernel A ((ae.1,b),(ae.2,r,g)) ((cf.1,b),(cf.2,r,g))

theorem leftSourceDensityKernel_return (ρ : Density (Material (P := P))) (u v χ : E → ℂ)
    (hu : ∑ e, u e * star (u e)=1) (hv : ∑ e, v e * star (v e)=1)
    (hχ : ∑ e, χ e * star (χ e)=1) (a c : P) (e f : E) :
    leftSourceDensityKernel (fieldState ρ (positionState u v χ hu hv hχ)).matrix (a,e) (c,f) =
      ρ.marginalRight.matrix a c * (u e*star (u f)) := by
  unfold leftSourceDensityKernel
  rw [sourceDensityKernel_return]
  change (∑ b : P, ∑ r : E, ∑ g : E,
    ρ.matrix (a,b) (c,b) * ((u e*v r*χ g)*star (u f*v r*χ g))) = _
  have he (b : P) (r g : E) :
      ρ.matrix (a,b) (c,b) * ((u e*v r*χ g)*star (u f*v r*χ g)) =
      (ρ.matrix (a,b) (c,b)*(u e*star (u f)))*(v r*star (v r))*(χ g*star (χ g)) := by
    simp (config := {congrConsts := false}) only [star_mul]; ring
  simp (config := {congrConsts := false}) only [he, ← Finset.mul_sum, ← Finset.sum_mul, hv, hχ, mul_one]
  rfl

/-- Exact old anchored-site control. The positive effect detecting any departure
from the fixed material vacuum at a nonanchor compresses to ZERO for every
original material state and every original sampling state. -/
theorem old_nonanchor_deviation_zero (a b t : E) (hab : a≠b) (p₀ : P)
    (hta : t≠a) (htb : t≠b) :
    (C2SiteTensor.siteEncoder a b p₀).conjTranspose *
      Matrix.diagonal (fun c : C2SiteTensor.Config (E := E) (P := P) =>
        if (c t).1≠p₀ then (1 : ℂ) else 0) * C2SiteTensor.siteEncoder a b p₀ = 0 := by
  change (Matrix.conjTranspose (basisEncoding (C2SiteTensor.placement a b p₀))) *
      Matrix.diagonal (fun c : C2SiteTensor.Config (E := E) (P := P) =>
        if (c t).1≠p₀ then (1 : ℂ) else 0) *
      basisEncoding (C2SiteTensor.placement a b p₀) = 0
  rw [C2SiteTensor.diagonal_compression _
    (C2SiteTensor.placement_injective a b hab p₀)]
  ext i j
  simp (config := {congrConsts := false}) [Function.comp_def, C2SiteTensor.placement, C2SiteTensor.material, hta, htb]

end FiniteField

abbrev OriginalPhysical := D3CountingMatter.Physical
abbrev OriginalMaterial := OriginalPhysical × OriginalPhysical

section ActualModes
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling

def actualRegion (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) := C2D3MovingNativeRegions.eventRegion M hM z hz i

def actualRawKet (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) : EuclideanSpace ℂ (Sample M hM n) :=
  C2NativeDistributedRegionModes.regionKet M hM n (actualRegion M hM z hz i)

def actualMode (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) : EuclideanSpace ℂ (Sample M hM n) :=
  C2NativeLocalizedQuantum.normalize (actualRawKet M hM z hz n i)

/-- Native finite marker: uses ACTUAL finite sampled region masses, with no
continuum p/2q oracle substituted for finite occupation. -/
def actualMarker (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : EuclideanSpace ℂ (Sample M hM n) :=
  C2NativeLocalizedQuantum.normalize
    (actualRawKet M hM z hz n 0 + actualRawKet M hM z hz n 1)

def actualPositionAmplitude (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : Position (E := Sample M hM n) → ℂ :=
  productAmplitude (actualMode M hM z hz n 0) (actualMode M hM z hz n 1)
    (actualMarker M hM z hz n)

def finiteParameter (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) :=
  C2NativeDistributedRegionModes.finiteRecoveredParameter M hM z hz n

def goodStage (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : Prop :=
  ∀ i : Fin 2, 0 < C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz i)

theorem goodStage_eventually (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : ∀ᶠ n in atTop, goodStage M hM z hz n := by
  have h0 := (C2NativeDistributedRegionModes.actual_region_mass_tendsto M hM z hz 0).eventually
    (Ioi_mem_nhds (D3CountingMatter.atomMass_positive hz 0))
  have h1 := (C2NativeDistributedRegionModes.actual_region_mass_tendsto M hM z hz 1).eventually
    (Ioi_mem_nhds (D3CountingMatter.atomMass_positive hz 1))
  filter_upwards [h0,h1] with n hn0 hn1
  intro i
  fin_cases i
  · exact hn0
  · exact hn1

theorem actualMode_unit (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) (i : Fin 2) :
    ‖actualMode M hM z hz n i‖=1 :=
  C2NativeDistributedRegionModes.normalized_regionKet_unit_of_positive M hM n _ (hg i)

theorem actualRawKet_orthogonal (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    inner ℂ (actualRawKet M hM z hz n 0) (actualRawKet M hM z hz n 1)=0 :=
  C2NativeDistributedRegionModes.regionKet_inner_zero M hM n
    (C2D3MovingNativeRegions.regions_disjoint M hM z hz)

theorem actualRawKet_sum_norm_sq (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    ‖actualRawKet M hM z hz n 0 + actualRawKet M hM z hz n 1‖^2 =
      C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 0) +
      C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 1) := by
  rw [norm_add_sq (𝕜 := ℂ), actualRawKet_orthogonal]
  simp (config := {congrConsts := false}) only [RCLike.zero_re, mul_zero, add_zero]
  rw [actualRawKet, actualRawKet, C2NativeDistributedRegionModes.regionKet_norm_sq,
    C2NativeDistributedRegionModes.regionKet_norm_sq]

theorem actualMarker_coordinate_norm_sq (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Sample M hM n) :
    ‖actualMarker M hM z hz n e‖^2 =
      (weight M hM n e).toReal *
        (if site M hM n e ∈ actualRegion M hM z hz 0 ∨
          site M hM n e ∈ actualRegion M hM z hz 1 then 1 else 0) /
      (C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 0) +
        C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 1)) := by
  classical
  change ‖((‖actualRawKet M hM z hz n 0 + actualRawKet M hM z hz n 1‖ : ℂ)⁻¹) *
    (actualRawKet M hM z hz n 0 e + actualRawKet M hM z hz n 1 e)‖^2 = _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), mul_pow, inv_pow, actualRawKet_sum_norm_sq]
  have hd := C2D3MovingNativeRegions.regions_disjoint M hM z hz
  by_cases h0 : site M hM n e ∈ actualRegion M hM z hz 0
  · have h1 : site M hM n e ∉ actualRegion M hM z hz 1 :=
      fun h => Set.disjoint_left.mp hd h0 h
    simp (config := {congrConsts := false}) [actualRawKet, C2NativeDistributedRegionModes.regionKet,
      C2NativeDistributedRegionModes.finiteCoefficient, h0, h1,
      Real.sq_sqrt ENNReal.toReal_nonneg, div_eq_mul_inv, mul_comm]
  · by_cases h1 : site M hM n e ∈ actualRegion M hM z hz 1 <;>
      simp (config := {congrConsts := false}) [actualRawKet, C2NativeDistributedRegionModes.regionKet,
        C2NativeDistributedRegionModes.finiteCoefficient, h0, h1,
        Real.sq_sqrt ENNReal.toReal_nonneg, div_eq_mul_inv, mul_comm]

theorem actualMarker_unit (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    ‖actualMarker M hM z hz n‖=1 := by
  apply C2NativeLocalizedQuantum.normalize_norm
  intro he
  have hn := norm_add_sq (𝕜 := ℂ) (actualRawKet M hM z hz n 0) (actualRawKet M hM z hz n 1)
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0), actualRawKet_orthogonal] at hn
  have hp := hg 0
  have hm := C2NativeDistributedRegionModes.regionKet_norm_sq M hM n (actualRegion M hM z hz 0)
  change ‖actualRawKet M hM z hz n 0‖^2 = _ at hm
  have hnon := sq_nonneg ‖actualRawKet M hM z hz n 1‖
  simp (config := {congrConsts := false}) only [RCLike.zero_re, mul_zero, add_zero] at hn
  linarith

theorem coefficient_weight_one {I : Type*} [Fintype I] (u : EuclideanSpace ℂ I)
    (hu : ‖u‖=1) : (∑ i, u i*star (u i))=1 := by
  calc
    (∑ i, u i*star (u i)) = ∑ i, ((‖u i‖^2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ((‖u‖^2 : ℝ) : ℂ) := by rw [PiLp.norm_sq_eq_of_L2]; simp (config := {congrConsts := false})
    _ = 1 := by rw [hu]; norm_num

/-- Only ordinary finite positive-energy data are required; goodStage itself
is earned on a cofinal tail for EVERY actual original chart point. -/
def actualFieldState (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) :
    Density (Config (E := Sample M hM n) (P := OriginalPhysical)) :=
  fieldState (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
    (finiteParameter M hM z hz n).2)
    (positionState _ _ _
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
      (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
      (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg)))

theorem actual_full_material_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) :
    materialKernel (actualFieldState M hM z hz n hg).matrix =
      (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
        (finiteParameter M hM z hz n).2).matrix := full_material_return _ _

theorem actual_markerBorn_native (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) (e : Sample M hM n) :
    markerBorn (actualFieldState M hM z hz n hg) e =
      (weight M hM n e).toReal *
        (if site M hM n e ∈ actualRegion M hM z hz 0 ∨
          site M hM n e ∈ actualRegion M hM z hz 1 then 1 else 0) /
      (C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 0) +
        C2NativeAEBoundedQuantum.sampledRegionMass M hM n (actualRegion M hM z hz 1)) := by
  unfold actualFieldState
  rw [product_markerBorn]
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact actualMarker_coordinate_norm_sq M hM z hz n e

theorem actual_finite_parameter_eventually_chart (M : ℝ) (hM : 0<M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ᶠ n in atTop, D3CountingMatter.chart (finiteParameter M hM z hz n) :=
  C2NativeDistributedRegionModes.finiteRecoveredParameter_eventually_chart M hM z hz

theorem actual_left_oneparticle_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n)
    (i k e g : Fin 2) (s t : Sample M hM n) :
    leftSourceDensityKernel (actualFieldState M hM z hz n hg).matrix
      (⟨(),(i,e)⟩,s) (⟨(),(k,g)⟩,t) =
      (D3CountingMatter.qubit (finiteParameter M hM z hz n).2).matrix i k *
      (D3CountingMatter.qubit (finiteParameter M hM z hz n).1).matrix e g *
      (actualMode M hM z hz n 0 s * star (actualMode M hM z hz n 0 t)) := by
  unfold actualFieldState
  rw [leftSourceDensityKernel_return, D3CountingMatter.fullState_reduction]

def actualSiteEnergy {E : Type*} [Fintype E] [DecidableEq E] :
    CMatrix (Config (E := E) (P := OriginalPhysical)) (Config (E := E) (P := OriginalPhysical)) :=
  leftSiteDiagonal (fun a : OriginalPhysical => if a.2.1=0 then 1 else 0)

theorem actual_site_energy_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) :
    (Matrix.trace (actualSiteEnergy * (actualFieldState M hM z hz n hg).matrix)).re =
      D3CountingMatter.matterEnergy (finiteParameter M hM z hz n).2 := by
  unfold actualSiteEnergy actualFieldState
  rw [leftSiteDiagonal_readout, Matrix.trace_mul_comm]
  exact D3CountingMatter.actual_physical_energy _ _

def actualSiteArea {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) :
    CMatrix (Config (E := E) (P := OriginalPhysical)) (Config (E := E) (P := OriginalPhysical)) :=
  leftSiteDiagonal (fun _ : OriginalPhysical => (D3CountingMatter.h (D3CountingMatter.safe p) : ℂ))

theorem actual_site_area_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) (p : ℝ) :
    (Matrix.trace (actualSiteArea p * (actualFieldState M hM z hz n hg).matrix)).re =
      D3CountingMatter.h (D3CountingMatter.safe p) := by
  unfold actualSiteArea actualFieldState
  rw [leftSiteDiagonal_readout]
  simp (config := {congrConsts := false}) only [Matrix.trace, Matrix.diagonal_mul, Matrix.diag_apply, ← Finset.mul_sum]
  change ((D3CountingMatter.h (D3CountingMatter.safe p) : ℂ) *
    Matrix.trace (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2).marginalRight.matrix).re = _
  rw [Density.trace_one, mul_one]
  rfl

/-- The fixed-reference modular operator is separately realized by its actual
source diagonal, and is never substituted for the selected central area. -/
def actualSiteReferenceModular {E : Type*} [Fintype E] [DecidableEq E] (p q : ℝ) :
    CMatrix (Config (E := E) (P := OriginalPhysical)) (Config (E := E) (P := OriginalPhysical)) :=
  leftSiteDiagonal (fun a : OriginalPhysical =>
    ((-Real.log (D3CountingMatter.weight q a.2.1 * D3CountingMatter.weight p a.2.2) : ℝ) : ℂ))

theorem actual_site_modular_return (M : ℝ) (hM : 0<M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (hg : goodStage M hM z hz n) (p q : ℝ) :
    Matrix.trace (actualSiteReferenceModular p q * (actualFieldState M hM z hz n hg).matrix) =
      Matrix.trace ((D3CountingMatter.fullState (finiteParameter M hM z hz n).1
        (finiteParameter M hM z hz n).2).marginalRight.matrix * D3CountingMatter.referenceModular p q) := by
  unfold actualSiteReferenceModular actualFieldState
  rw [leftSiteDiagonal_readout, Matrix.trace_mul_comm, D3CountingMatter.referenceModular_diagonal]

end ActualModes
end SixBirdsQGGR.Continuum.C2D3DistributedField
end
