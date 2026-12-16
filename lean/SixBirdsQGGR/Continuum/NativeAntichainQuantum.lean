import SixBirdsQGGR.Foundation.PartialTrace
import Lean.Util.CollectAxioms
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Tensors.FiniteProduct
import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Continuum.NativeMassRefinement


/- P4006 SOURCE ONLY. Actual product-basis subsystem traces for arbitrary
finite regions, with composition earned by finite environment reindexing. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical
namespace SixBirdsQGGR.Continuum.C2TensorRegions

theorem density_ext {A : Type*} [Fintype A] {ρ σ : Density A}
    (h : ρ.matrix=σ.matrix) : ρ=σ := by
  cases ρ
  cases σ
  cases h
  rfl

theorem tensor_trace_right {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Density A) (σ : Density B) : partialTraceRight (ρ.tensor σ).matrix=ρ.matrix := by
  ext a b
  change (∑ j,ρ.matrix a b*σ.matrix j j)=_
  rw [←Finset.mul_sum]
  change ρ.matrix a b*Matrix.trace σ.matrix=_
  rw [σ.trace_one,mul_one]

section Regions
variable {E A : Type*} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
abbrev Configuration := E → A
abbrev Kept (R : Finset E) := {e : E // e∈R} → A
abbrev Lost (R : Finset E) := {e : E // e∉R} → A
abbrev Rest (R S : Finset E) := {e : {e : E // e∈R} // e.val∉S} → A

def split (R : Finset E) : Configuration (E:=E) (A:=A) ≃ Kept (A:=A) R × Lost (A:=A) R where
  toFun x := (fun e => x e.val,fun e => x e.val)
  invFun x e := if he : e∈R then x.1 ⟨e,he⟩ else x.2 ⟨e,he⟩
  left_inv x := by funext e; by_cases he : e∈R <;> simp [he]
  right_inv x := by
    apply Prod.ext
    · funext e; simp [e.property]
    · funext e; simp [e.property]

/-- Every region density is obtained by an actual basis permutation and the
existing positive trace-preserving partialTraceRight constructor. -/
def marginal (ρ : Density (Configuration (E:=E) (A:=A))) (R : Finset E) : Density (Kept (A:=A) R) :=
  (ρ.reindex (split R)).marginalRight

theorem marginal_entries (ρ : Density (Configuration (E:=E) (A:=A))) (R : Finset E)
    (u v : Kept (A:=A) R) :
    (marginal ρ R).matrix u v=∑ c : Lost (A:=A) R,
      ρ.matrix ((split R).symm (u,c)) ((split R).symm (v,c)) := rfl

def relativeSplit {R S : Finset E} (h : S⊆R) :
    Kept (A:=A) R ≃ Kept (A:=A) S × Rest (A:=A) R S where
  toFun x := (fun e => x ⟨e.val,h e.property⟩,fun e => x e.val)
  invFun x e := if hs : e.val∈S then x.1 ⟨e.val,hs⟩ else x.2 ⟨e,hs⟩
  left_inv x := by funext e; by_cases hs : e.val∈S <;> simp [hs]
  right_inv x := by
    apply Prod.ext
    · funext e; simp [e.property]
    · funext e; simp [e.property]

def restrict {R S : Finset E} (h : S⊆R) (ρ : Density (Kept (A:=A) R)) : Density (Kept (A:=A) S) :=
  (ρ.reindex (relativeSplit h)).marginalRight

/-- The exact bijection between the two traced environments and the single
complement. No consistency/marginal endpoint is an assumed record field. -/
def environmentSplit {R S : Finset E} (h : S⊆R) :
    Lost (A:=A) S ≃ Rest (A:=A) R S × Lost (A:=A) R where
  toFun x := (fun e => x ⟨e.val.val,e.property⟩,
    fun e => x ⟨e.val,fun hs => e.property (h hs)⟩)
  invFun x e := if hr : e.val∈R then x.1 ⟨⟨e.val,hr⟩,e.property⟩ else x.2 ⟨e.val,hr⟩
  left_inv x := by funext e; by_cases hr : e.val∈R <;> simp [hr]
  right_inv x := by
    apply Prod.ext
    · funext e; simp [e.val.property]
    · funext e; simp [e.property]

theorem merge_nested {R S : Finset E} (h : S⊆R) (u : Kept (A:=A) S)
    (r : Rest (A:=A) R S) (c : Lost (A:=A) R) :
    (split R).symm ((relativeSplit h).symm (u,r),c)=
      (split S).symm (u,(environmentSplit h).symm (r,c)) := by
  funext e
  by_cases hs : e∈S
  · have hr := h hs
    simp [split,relativeSplit,environmentSplit,hs,hr]
  · by_cases hr : e∈R <;>
      simp [split,relativeSplit,environmentSplit,hs,hr]

theorem restriction_consistency (ρ : Density (Configuration (E:=E) (A:=A)))
    {R S : Finset E} (h : S⊆R) : restrict h (marginal ρ R)=marginal ρ S := by
  apply density_ext
  ext u v
  change (∑ r : Rest (A:=A) R S,∑ c : Lost (A:=A) R,
    ρ.matrix ((split R).symm ((relativeSplit h).symm (u,r),c))
      ((split R).symm ((relativeSplit h).symm (v,r),c)))=
    ∑ c : Lost (A:=A) S,ρ.matrix ((split S).symm (u,c)) ((split S).symm (v,c))
  rw [←Equiv.sum_comp (environmentSplit h).symm
    (fun c => ρ.matrix ((split S).symm (u,c)) ((split S).symm (v,c))),Fintype.sum_prod_type]
  simp_rw [merge_nested h]

def vacuum (R : Finset E) (a₀ : A) : Density (Lost (A:=A) R) :=
  Density.pure (fun c => if c=(fun _ => a₀) then 1 else 0) (by simp)
def pad (R : Finset E) (a₀ : A) (ρ : Density (Kept (A:=A) R)) : Density (Configuration (E:=E) (A:=A)) :=
  (ρ.tensor (vacuum R a₀)).reindex (split R).symm

theorem marginal_pad (R : Finset E) (a₀ : A) (ρ : Density (Kept (A:=A) R)) : marginal (pad R a₀ ρ) R=ρ := by
  apply density_ext
  change partialTraceRight
    (((ρ.tensor (vacuum R a₀)).reindex (split R).symm).reindex (split R)).matrix=ρ.matrix
  have he : (((ρ.tensor (vacuum R a₀)).reindex (split R).symm).reindex (split R)).matrix=
      (ρ.tensor (vacuum R a₀)).matrix := by
    ext u v
    simp [Density.reindex]
  rw [he,tensor_trace_right]

/-- Composition is proved for EVERY density on R. Its global extension is
constructed by pad, not assumed to exist. Empty and full regions are included. -/
theorem restriction_composition (a₀ : A) {R S T : Finset E} (hSR : S⊆R) (hTS : T⊆S)
    (ρ : Density (Kept (A:=A) R)) :
    restrict hTS (restrict hSR ρ)=restrict (hTS.trans hSR) ρ := by
  let τ := pad R a₀ ρ
  have hR : marginal τ R=ρ := marginal_pad R a₀ ρ
  rw [←hR,restriction_consistency τ hSR,restriction_consistency τ hTS,
    restriction_consistency τ (hTS.trans hSR)]

theorem overlap_consistency (ρ : Density (Configuration (E:=E) (A:=A))) (R S : Finset E) :
    restrict (Finset.inter_subset_left : R∩S⊆R) (marginal ρ R)=
      restrict (Finset.inter_subset_right : R∩S⊆S) (marginal ρ S) := by
  rw [restriction_consistency,restriction_consistency]

/-- Exact equality of local and global diagonal event readouts, with the
outside configuration ACTUALLY traced. Arbitrary complex diagonal weights. -/
theorem diagonal_readout_return (ρ : Density (Configuration (E:=E) (A:=A))) (R : Finset E)
    (d : Kept (A:=A) R → ℂ) :
    (∑ u,d u*(marginal ρ R).matrix u u)=
      ∑ c,d (fun e => c e.val)*ρ.matrix c c := by
  simp_rw [marginal_entries,Finset.mul_sum]
  have h := Equiv.sum_comp (split R).symm
    (fun c : Configuration (E:=E) (A:=A) => d (fun e => c e.val)*ρ.matrix c c)
  rw [Fintype.sum_prod_type] at h
  simpa [split] using h

end Regions
end SixBirdsQGGR.Continuum.C2TensorRegions


/- P4006 SOURCE ONLY. An actual tensor configuration space over every event.
The old material registers live at two anchors; the sampling label is encoded
as one excitation across all local occupation qubits. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical
namespace SixBirdsQGGR.Continuum.C2SiteTensor
open C2TensorRegions

section Generic
variable {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
abbrev Site := P × Fin 2
abbrev Config := E → Site (P:=P)
abbrev Original := P × P
abbrev Input := Original (P:=P) × E

def oneHot (e : E) : E → Fin 2 := fun t => if t=e then 1 else 0
theorem oneHot_injective : Function.Injective (oneHot (E:=E)) := by
  intro e f h
  by_contra hef
  have he := congrFun h e
  simp [oneHot,hef] at he

def oneExcitationEncoder : CMatrix (E → Fin 2) E := basisEncoding (oneHot (E:=E))
theorem oneExcitationEncoder_isometry : IsEncoding (oneExcitationEncoder (E:=E)) :=
  basisEncoding_isometry _ oneHot_injective
theorem oneHot_number (e : E) : (∑ t : E,if oneHot e t=1 then (1:ℕ) else 0)=1 := by
  simp [oneHot]

def material (a b : E) (p₀ : P) (u : Original (P:=P)) : E → P :=
  fun e => if e=a then u.1 else if e=b then u.2 else p₀
def placement (a b : E) (p₀ : P) (u : Input (E:=E) (P:=P)) : Config (E:=E) (P:=P) :=
  fun e => (material a b p₀ u.1 e,oneHot u.2 e)

theorem placement_injective (a b : E) (hab : a≠b) (p₀ : P) :
    Function.Injective (placement a b p₀) := by
  rintro ⟨u,e⟩ ⟨v,f⟩ h
  have hbit : oneHot e=oneHot f := by
    funext t
    exact congrArg Prod.snd (congrFun h t)
  have hef := oneHot_injective hbit
  have ha := congrArg Prod.fst (congrFun h a)
  have hb := congrArg Prod.fst (congrFun h b)
  have huv : u=v := by
    apply Prod.ext
    · simpa [placement,material] using ha
    · simpa [placement,material,hab,Ne.symm hab] using hb
  exact Prod.ext huv hef

def siteEncoder (a b : E) (p₀ : P) : CMatrix (Config (E:=E) (P:=P)) (Input (E:=E) (P:=P)) :=
  basisEncoding (placement a b p₀)
theorem siteEncoder_isometry (a b : E) (hab : a≠b) (p₀ : P) : IsEncoding (siteEncoder a b p₀) :=
  basisEncoding_isometry _ (placement_injective a b hab p₀)

/-- A density on the full product basis E -> (P x Fin2), not on an auxiliary
label register. Positivity and trace one follow from the constructed isometry. -/
def state (a b : E) (hab : a≠b) (p₀ : P) (ρ : Density (Original (P:=P))) (σ : Density E) :
    Density (Config (E:=E) (P:=P)) :=
  (ρ.tensor σ).encode (siteEncoder a b p₀) (siteEncoder_isometry a b hab p₀)

abbrev NonAnchor (a b : E) := {e : E // e≠a ∧ e≠b}
abbrev Environment (a b : E) := (NonAnchor a b → P) × (E → Fin 2)

/-- This is only a permutation of actual local matter/occupation factors.
It retains the material factor at a and b, tracing all other local factors. -/
def anchorLayout (a b : E) (hab : a≠b) :
    Config (E:=E) (P:=P) ≃ Original (P:=P) × Environment (P:=P) a b where
  toFun c := (((c a).1,(c b).1),((fun e => (c e.val).1),(fun e => (c e).2)))
  invFun x e := ((if ha : e=a then x.1.1 else if hb : e=b then x.1.2 else x.2.1 ⟨e,ha,hb⟩),x.2.2 e)
  left_inv c := by
    funext e
    by_cases ha : e=a
    · subst e; simp
    · by_cases hb : e=b
      · subst e; simp [hab,Ne.symm hab]
      · simp [ha,hb]
  right_inv x := by
    apply Prod.ext
    · apply Prod.ext <;> simp [hab,Ne.symm hab]
    · apply Prod.ext
      · funext e; simp [e.property.1,e.property.2]
      · funext e; rfl

def environmentPlacement (a b : E) (p₀ : P) (e : E) : Environment (P:=P) a b :=
  ((fun _ => p₀),oneHot e)
theorem environmentPlacement_injective (a b : E) (p₀ : P) :
    Function.Injective (environmentPlacement (P:=P) a b p₀) := by
  intro e f h
  exact oneHot_injective (congrArg Prod.snd h)

theorem anchorLayout_placement (a b : E) (hab : a≠b) (p₀ : P)
    (u : Original (P:=P)) (e : E) :
    anchorLayout a b hab (placement a b p₀ (u,e))=(u,environmentPlacement a b p₀ e) := by
  apply Prod.ext
  · apply Prod.ext <;> simp [anchorLayout,placement,material,hab,Ne.symm hab]
  · apply Prod.ext
    · funext t; simp [anchorLayout,placement,material,environmentPlacement,t.property.1,t.property.2]
    · rfl

theorem reindex_basis_encoded {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] (f : I → C) (d : C ≃ D) (A : CMatrix I I) :
    (basisEncoding f*A*(basisEncoding f)ᴴ).submatrix d.symm d.symm=
      basisEncoding (d ∘ f)*A*(basisEncoding (d ∘ f))ᴴ := by
  ext c e
  simp [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,basisEncoding,
    Equiv.symm_apply_eq,Function.comp_def]

theorem product_basisEncoding {A B C : Type*} [Fintype A] [DecidableEq A] [DecidableEq C]
    (f : B → C) : basisEncoding (fun u : A × B => (u.1,f u.2))=
      (1 : CMatrix A A) ⊗ₖ basisEncoding f := by
  ext ⟨a,c⟩ ⟨b,d⟩
  by_cases hab : a=b <;> simp [basisEncoding,Matrix.kroneckerMap_apply,Matrix.one_apply,hab]

def environmentDensity (a b : E) (p₀ : P) (σ : Density E) : Density (Environment (P:=P) a b) :=
  σ.encode (basisEncoding (environmentPlacement a b p₀))
    (basisEncoding_isometry _ (environmentPlacement_injective a b p₀))

theorem anchorLayout_state (a b : E) (hab : a≠b) (p₀ : P)
    (ρ : Density (Original (P:=P))) (σ : Density E) :
    (state a b hab p₀ ρ σ).reindex (anchorLayout a b hab)=ρ.tensor (environmentDensity a b p₀ σ) := by
  apply density_ext
  change (basisEncoding (placement a b p₀)*(ρ.tensor σ).matrix*
    (basisEncoding (placement a b p₀))ᴴ).submatrix (anchorLayout a b hab).symm (anchorLayout a b hab).symm=_
  rw [reindex_basis_encoded]
  have he : (anchorLayout a b hab) ∘ placement a b p₀=
      (fun u : Input (E:=E) (P:=P) => (u.1,environmentPlacement a b p₀ u.2)) := by
    funext u
    exact anchorLayout_placement a b hab p₀ u.1 u.2
  rw [he,product_basisEncoding]
  delta Density.tensor
  simp only [Density.encode,environmentDensity,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul,Matrix.mul_one]

def anchorMatterMarginal (a b : E) (hab : a≠b) (ρ : Density (Config (E:=E) (P:=P))) :
    Density (Original (P:=P)) := (ρ.reindex (anchorLayout a b hab)).marginalRight

theorem anchorMatter_entries (a b : E) (hab : a≠b) (ρ : Density (Config (E:=E) (P:=P)))
    (u v : Original (P:=P)) :
    (anchorMatterMarginal a b hab ρ).matrix u v=
      ∑ c : Environment (P:=P) a b,
        ρ.matrix ((anchorLayout a b hab).symm (u,c)) ((anchorLayout a b hab).symm (v,c)) := rfl

/-- Exact original-state return by a product-factor permutation and ACTUAL
partial trace. This is not global compression by the code's adjoint. -/
theorem original_state_return (a b : E) (hab : a≠b) (p₀ : P)
    (ρ : Density (Original (P:=P))) (σ : Density E) :
    anchorMatterMarginal a b hab (state a b hab p₀ ρ σ)=ρ := by
  apply density_ext
  change partialTraceRight ((state a b hab p₀ ρ σ).reindex (anchorLayout a b hab)).matrix=ρ.matrix
  rw [anchorLayout_state,tensor_trace_right]

def occupationEffect (e : E) : CMatrix (Config (E:=E) (P:=P)) (Config (E:=E) (P:=P)) :=
  Matrix.diagonal (fun c => if (c e).2=1 then 1 else 0)
def vacantEffect (e : E) : CMatrix (Config (E:=E) (P:=P)) (Config (E:=E) (P:=P)) :=
  Matrix.diagonal (fun c => if (c e).2=1 then 0 else 1)

theorem occupation_measurement_positive (e : E) :
    (occupationEffect (P:=P) e).PosSemidef ∧ (vacantEffect (P:=P) e).PosSemidef := by
  constructor <;> apply Matrix.posSemidef_diagonal_iff.mpr <;>
    intro c <;> by_cases hc : (c e).2=1 <;> simp [occupationEffect,vacantEffect,hc]

theorem occupation_measurement_complete (e : E) :
    occupationEffect (P:=P) e+vacantEffect e=1 := by
  ext c d
  by_cases hcd : c=d
  · subst d
    by_cases hc : (c e).2=1 <;> simp [occupationEffect,vacantEffect,hc]
  · simp [occupationEffect,vacantEffect,Matrix.diagonal_apply_ne _ hcd,Matrix.one_apply_ne hcd]

def occupationBorn (ρ : Density (Config (E:=E) (P:=P))) (e : E) : ℝ :=
  (Matrix.trace (occupationEffect e*ρ.matrix)).re

theorem diagonal_compression {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (f : I → C) (hf : Function.Injective f) (d : C → ℂ) :
    (basisEncoding f)ᴴ*Matrix.diagonal d*basisEncoding f=Matrix.diagonal (d ∘ f) := by
  rw [basisEncoding_compression]
  ext i j
  by_cases hij : i=j <;> simp [Matrix.submatrix_apply,Matrix.diagonal_apply,hij,hf.eq_iff,Function.comp_def]

theorem occupation_return (a b : E) (hab : a≠b) (p₀ : P)
    (ρ : Density (Original (P:=P))) (σ : Density E) (e : E) :
    occupationBorn (state a b hab p₀ ρ σ) e=(σ.matrix e e).re := by
  unfold occupationBorn
  change (Matrix.trace (occupationEffect e*(siteEncoder a b p₀*(ρ.tensor σ).matrix*(siteEncoder a b p₀)ᴴ))).re=_
  rw [trace_encoded_pairing]
  unfold siteEncoder occupationEffect
  rw [diagonal_compression _ (placement_injective a b hab p₀)]
  have he : (fun u : Input (E:=E) (P:=P) => if (placement a b p₀ u e).2=1 then (1:ℂ) else 0)=
      (fun u => if u.2=e then 1 else 0) := by
    funext u
    by_cases hu : u.2=e
    · simp [placement,oneHot,hu]
    · simp [placement,oneHot,hu,Ne.symm hu]
  simp only [Function.comp_def]
  rw [he]
  delta Density.tensor
  simp only [Matrix.trace,Matrix.diagonal_mul,Matrix.diag_apply,
    Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [←Finset.sum_mul]
  change (Matrix.trace ρ.matrix*σ.matrix e e).re=_
  rw [ρ.trace_one,one_mul]

theorem total_occupation_one (a b : E) (hab : a≠b) (p₀ : P)
    (ρ : Density (Original (P:=P))) (σ : Density E) :
    ∑ e,occupationBorn (state a b hab p₀ ρ σ) e=1 := by
  simp_rw [occupation_return]
  rw [←Complex.re_sum]
  change (Matrix.trace σ.matrix).re=1
  rw [σ.trace_one]
  rfl

/-- Site occupation is visible in EVERY retained region containing that site,
not only by measuring a global label register. -/
def regionalOccupationBorn (ρ : Density (Config (E:=E) (P:=P))) (R : Finset E) (e : E) (he : e∈R) : ℝ :=
  (∑ u, (if (u ⟨e,he⟩).2=1 then (1:ℂ) else 0)*(marginal ρ R).matrix u u).re

theorem regional_occupation_return (ρ : Density (Config (E:=E) (P:=P))) (R : Finset E)
    (e : E) (he : e∈R) : regionalOccupationBorn ρ R e he=occupationBorn ρ e := by
  unfold regionalOccupationBorn
  rw [diagonal_readout_return]
  simp [occupationBorn,occupationEffect,Matrix.trace,Matrix.diagonal_mul]

end Generic
end SixBirdsQGGR.Continuum.C2SiteTensor


/- SOURCE ONLY. The exact original density is available from the two-anchor
REGION state, discarding its two occupation qubits. Global code compression is
not used. The two actual partial traces agree by an explicit environment bijection. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical
namespace SixBirdsQGGR.Continuum.C2SiteTensor
open C2TensorRegions
variable {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

def anchorSet (a b : E) : Finset E := {a,b}

def anchorOnlyLayout (a b : E) (hab : a≠b) :
    Kept (A:=Site (P:=P)) (anchorSet a b) ≃ Original (P:=P) × (Fin 2 × Fin 2) where
  toFun c := (((c ⟨a,by simp [anchorSet]⟩).1,(c ⟨b,by simp [anchorSet]⟩).1),
    ((c ⟨a,by simp [anchorSet]⟩).2,(c ⟨b,by simp [anchorSet]⟩).2))
  invFun x e := if e.val=a then (x.1.1,x.2.1) else (x.1.2,x.2.2)
  left_inv c := by
    funext e
    rcases e with ⟨e,he⟩
    simp only [anchorSet,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [hab,Ne.symm hab]
  right_inv x := by
    apply Prod.ext <;> apply Prod.ext <;> simp [hab,Ne.symm hab]

def anchorRegionReadout (a b : E) (hab : a≠b)
    (ρ : Density (Kept (A:=Site (P:=P)) (anchorSet a b))) : Density (Original (P:=P)) :=
  (ρ.reindex (anchorOnlyLayout a b hab)).marginalRight

def twoStepEnvironment (a b : E) (hab : a≠b) : Environment (P:=P) a b ≃
    (Fin 2 × Fin 2) × Lost (A:=Site (P:=P)) (anchorSet a b) where
  toFun c := ((c.2 a,c.2 b),fun e =>
    (c.1 ⟨e.val,by simpa [anchorSet,not_or] using e.property⟩,c.2 e.val))
  invFun x := (fun e => (x.2 ⟨e.val,by simpa [anchorSet,not_or] using e.property⟩).1,
    fun e => if ha : e=a then x.1.1 else if hb : e=b then x.1.2
      else (x.2 ⟨e,by simp [anchorSet,ha,hb]⟩).2)
  left_inv c := by
    apply Prod.ext
    · funext e; rfl
    · funext e
      by_cases ha : e=a
      · subst e; simp
      · by_cases hb : e=b
        · subst e; simp [hab,Ne.symm hab]
        · simp [ha,hb]
  right_inv x := by
    apply Prod.ext
    · apply Prod.ext <;> simp [hab,Ne.symm hab]
    · funext e
      have hne : e.val≠a ∧ e.val≠b := by simpa [anchorSet,not_or] using e.property
      simp [hne.1,hne.2]

theorem join_two_step (a b : E) (hab : a≠b) (u : Original (P:=P))
    (c : Environment (P:=P) a b) :
    (anchorLayout a b hab).symm (u,c)=
      (split (anchorSet a b)).symm
        ((anchorOnlyLayout a b hab).symm (u,(twoStepEnvironment a b hab c).1),
          (twoStepEnvironment a b hab c).2) := by
  funext e
  by_cases ha : e=a
  · subst e
    simp [anchorLayout,split,anchorSet,anchorOnlyLayout,twoStepEnvironment]
  · by_cases hb : e=b
    · subst e
      simp [anchorLayout,split,anchorSet,anchorOnlyLayout,twoStepEnvironment,
        hab,Ne.symm hab]
    · simp [anchorLayout,split,anchorSet,anchorOnlyLayout,twoStepEnvironment,
        ha,hb]

theorem anchor_region_equals_material_trace (a b : E) (hab : a≠b)
    (ρ : Density (Config (E:=E) (P:=P))) :
    anchorRegionReadout a b hab (marginal ρ (anchorSet a b))=anchorMatterMarginal a b hab ρ := by
  apply density_ext
  ext u v
  change (∑ bits : Fin 2 × Fin 2,∑ c : Lost (A:=Site (P:=P)) (anchorSet a b),
    ρ.matrix ((split (anchorSet a b)).symm ((anchorOnlyLayout a b hab).symm (u,bits),c))
      ((split (anchorSet a b)).symm ((anchorOnlyLayout a b hab).symm (v,bits),c)))=
    ∑ c : Environment (P:=P) a b,
      ρ.matrix ((anchorLayout a b hab).symm (u,c)) ((anchorLayout a b hab).symm (v,c))
  rw [←Equiv.sum_comp (twoStepEnvironment a b hab).symm
    (fun c => ρ.matrix ((anchorLayout a b hab).symm (u,c))
      ((anchorLayout a b hab).symm (v,c)))]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro bits _
  apply Finset.sum_congr rfl
  intro c _
  rw [join_two_step a b hab u ((twoStepEnvironment a b hab).symm (bits,c)),
    join_two_step a b hab v ((twoStepEnvironment a b hab).symm (bits,c))]
  simp only [Equiv.apply_symm_apply]

/-- Full original state from the actual two-site region marginal, through
the local discard of its two occupancy qubits. Both trace steps are constructed. -/
theorem original_from_anchor_region (a b : E) (hab : a≠b) (p₀ : P)
    (ρ : Density (Original (P:=P))) (σ : Density E) :
    anchorRegionReadout a b hab (marginal (state a b hab p₀ ρ σ) (anchorSet a b))=ρ := by
  rw [anchor_region_equals_material_trace,original_state_return]

end SixBirdsQGGR.Continuum.C2SiteTensor


/- P4006 SOURCE ONLY. NativeMassRefinement is Root's planned canonical P3999
provider and remains uncompiled/unqualified when this packet is authored. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix ComplexOrder Kronecker Classical
namespace SixBirdsQGGR.Continuum.C2FineTensorApplication
open C2TensorRegions

abbrev Event (n : ℕ) := C2MassRefinement.Fine n
abbrev Matter := D3CountingMatter.Physical
abbrev LocalBasis := C2SiteTensor.Site (P:=Matter)
abbrev ProductBasis (n : ℕ) := Event n → LocalBasis
def leftAnchor (n : ℕ) : Event n := (0,none)
def rightAnchor (n : ℕ) : Event n := (1,none)
theorem anchors_distinct (n : ℕ) : leftAnchor n≠rightAnchor n := by
  intro h
  have he := congrArg Prod.fst h
  norm_num [leftAnchor,rightAnchor] at he
def matterVacuum : Matter := ⟨(),(0,0)⟩
def anchors (n : ℕ) : Finset (Event n) := C2SiteTensor.anchorSet (leftAnchor n) (rightAnchor n)

/-- Actual growing tensor density with a local P x Fin2 site at EVERY event.
The original D3 material factors are situated at the two original anchors. -/
def siteState (m : ℝ → ℝ) {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (n : ℕ) : Density (ProductBasis n) :=
  C2SiteTensor.state (leftAnchor n) (rightAnchor n) (anchors_distinct n) matterVacuum
    (D3CountingMatter.fullState z.1 z.2) (C2MassRefinement.samplingDensity m hz n)

def regionState (m : ℝ → ℝ) {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (n : ℕ) (R : Finset (Event n)) : Density (Kept (A:=LocalBasis) R) := marginal (siteState m hz n) R

def IsNativeAntichain (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (R : Finset (Event n)) : Prop :=
  IsAntichain (C2MassRefinement.fineOrder m hz n).le (↑R : Set (Event n))

def antichainState (m : ℝ → ℝ) {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (n : ℕ) (R : Finset (Event n)) (_hR : IsNativeAntichain m hz n R) := regionState m hz n R

theorem antichain_region_entries (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (R : Finset (Event n))
    (u v : Kept (A:=LocalBasis) R) :
    (regionState m hz n R).matrix u v=∑ c : Lost (A:=LocalBasis) R,
      (siteState m hz n).matrix ((split R).symm (u,c)) ((split R).symm (v,c)) := rfl

theorem region_restriction (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {R S : Finset (Event n)} (h : S⊆R) :
    restrict h (regionState m hz n R)=regionState m hz n S := restriction_consistency _ h

theorem subregion_is_antichain (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {R S : Finset (Event n)} (h : S⊆R)
    (hR : IsNativeAntichain m hz n R) : IsNativeAntichain m hz n S := by
  exact hR.subset (by intro e he; exact h he)

theorem antichain_restriction (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) {R S : Finset (Event n)} (h : S⊆R)
    (hR : IsNativeAntichain m hz n R) :
    restrict h (antichainState m hz n R hR)=
      antichainState m hz n S (subregion_is_antichain m hz n h hR) := region_restriction m hz n h

theorem restriction_maps_compose {n : ℕ} {R S T : Finset (Event n)} (hSR : S⊆R) (hTS : T⊆S)
    (ρ : Density (Kept (A:=LocalBasis) R)) :
    restrict hTS (restrict hSR ρ)=restrict (hTS.trans hSR) ρ :=
  restriction_composition (matterVacuum,0) hSR hTS ρ

theorem overlaps_agree (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (R S : Finset (Event n)) :
    restrict (Finset.inter_subset_left : R∩S⊆R) (regionState m hz n R)=
      restrict (Finset.inter_subset_right : R∩S⊆S) (regionState m hz n S) := overlap_consistency _ R S

theorem anchors_are_native_antichain (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) : IsNativeAntichain m hz n (anchors n) := by
  intro e he f hf hne hrel
  have he' : e=leftAnchor n ∨ e=rightAnchor n := by simpa [anchors,C2SiteTensor.anchorSet] using he
  have hf' : f=leftAnchor n ∨ f=rightAnchor n := by simpa [anchors,C2SiteTensor.anchorSet] using hf
  rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
  · exact hne rfl
  · have h := (C2MassRefinement.anchor_induced_order m hz n 0 1).mp hrel
    change (0:Fin 2)=1 at h
    norm_num at h
  · have h := (C2MassRefinement.anchor_induced_order m hz n 1 0).mp hrel
    change (1:Fin 2)=0 at h
    norm_num at h
  · exact hne rfl

/-- Full original D3 state from an actual native ANTICHAIN region density,
followed only by the local discard of the two occupation qubits. -/
theorem original_D3_from_anchor_antichain (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    C2SiteTensor.anchorRegionReadout (leftAnchor n) (rightAnchor n) (anchors_distinct n)
      (regionState m hz n (anchors n))=D3CountingMatter.fullState z.1 z.2 :=
  C2SiteTensor.original_from_anchor_region (leftAnchor n) (rightAnchor n) (anchors_distinct n)
    matterVacuum (D3CountingMatter.fullState z.1 z.2) (C2MassRefinement.samplingDensity m hz n)

theorem raw_mass_from_local_site (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Event n) :
    C2MassRefinement.rawWeight m z n e=D3CountingMatter.volume z*C2SiteTensor.occupationBorn (siteState m hz n) e := by
  rw [siteState,C2SiteTensor.occupation_return]
  exact C2MassRefinement.raw_mass_from_sampling_Born m hz n e

/-- The normalized quantum readout is the probability attached to the raw
geometric mass, rather than the original D3 edge parameter p. -/
theorem site_occupation_probability (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Event n) :
    C2SiteTensor.occupationBorn (siteState m hz n) e=
      C2MassRefinement.rawWeight m z n e/D3CountingMatter.volume z := by
  rw [siteState,C2SiteTensor.occupation_return]
  change (C2MassRefinement.refinedKet m z n e*star (C2MassRefinement.refinedKet m z n e)).re=_
  rw [C2MassRefinement.refinedKet_Born m hz n e]
  rfl

theorem total_site_occupation (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    (∑ e : Event n,C2SiteTensor.occupationBorn (siteState m hz n) e)=1 :=
  C2SiteTensor.total_occupation_one (leftAnchor n) (rightAnchor n) (anchors_distinct n)
    matterVacuum (D3CountingMatter.fullState z.1 z.2) (C2MassRefinement.samplingDensity m hz n)

/-- Every region containing e supplies its exact original RAW fine mass by
a local occupation readout; this is not a global sampling-register observable. -/
theorem raw_mass_from_any_retaining_region (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (R : Finset (Event n)) (e : Event n) (he : e∈R) :
    C2MassRefinement.rawWeight m z n e=D3CountingMatter.volume z*
      C2SiteTensor.regionalOccupationBorn (siteState m hz n) R e he := by
  rw [C2SiteTensor.regional_occupation_return]
  exact raw_mass_from_local_site m hz n e

/-- The two original raw masses also return by aggregation of the SAME local
occupation readouts. This is a measure readout; it asserts no order collapse. -/
theorem coarse_mass_from_occupations (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) :
    D3CountingMatter.volume z*(∑ e : Event n,if e.1=i then C2SiteTensor.occupationBorn (siteState m hz n) e else 0)=
      D3CountingMatter.atomMass z i := by
  have hi : Integrable (fun e : Event n => if e.1=i then (1:ℝ) else 0)
      (C2MassRefinement.fineMeasure m z n) := .of_finite
  have h := C2MassRefinement.exact_coarse_observables m hz n (fun j => if j=i then (1:ℝ) else 0)
  rw [integral_fintype _ hi] at h
  letI : IsFiniteMeasure (D3CountingMatter.countingMeasure z) := by
    constructor
    rw [D3CountingMatter.measure_total hz]
    exact ENNReal.ofReal_lt_top
  have ho : (∫ j : Fin 2,(if j=i then (1:ℝ) else 0) ∂D3CountingMatter.countingMeasure z)=
      D3CountingMatter.atomMass z i := by
    rw [integral_fintype _ (.of_finite)]
    have hp : 0≤z.1 := hz.1.le
    have hq : 0≤2*z.2 := by linarith [hz.2.2.1]
    have hq0 : 0≤z.2 := hz.2.2.1.le
    fin_cases i <;> simp [D3CountingMatter.countingMeasure,D3CountingMatter.atomMass,
      Fin.sum_univ_two,measureReal_def,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal hq0]
  rw [ho] at h
  calc
    _ = ∑ e : Event n,if e.1=i then C2MassRefinement.rawWeight m z n e else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e.1=i
      · simp only [he,if_true]
        exact (raw_mass_from_local_site m hz n e).symm
      · simp [he]
    _ = D3CountingMatter.atomMass z i := by simpa [C2MassRefinement.rawWeight] using h

theorem local_occupation_positive (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (n : ℕ) (e : Event n) :
    0<C2SiteTensor.occupationBorn (siteState m hz n) e := by
  rw [siteState,C2SiteTensor.occupation_return]
  change 0<(C2MassRefinement.refinedKet m z n e*star (C2MassRefinement.refinedKet m z n e)).re
  rw [C2MassRefinement.refinedKet_Born m hz n e]
  exact C2MassRefinement.probabilityWeight_positive m hz n e

end SixBirdsQGGR.Continuum.C2FineTensorApplication

#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.density_ext
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.tensor_trace_right
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.marginal_entries
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.merge_nested
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.restriction_consistency
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.marginal_pad
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.restriction_composition
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.overlap_consistency
#print axioms SixBirdsQGGR.Continuum.C2TensorRegions.diagonal_readout_return
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.oneHot_injective
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.oneExcitationEncoder_isometry
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.oneHot_number
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.placement_injective
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.siteEncoder_isometry
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.environmentPlacement_injective
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.anchorLayout_placement
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.reindex_basis_encoded
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.product_basisEncoding
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.anchorLayout_state
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.anchorMatter_entries
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.original_state_return
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.occupation_measurement_positive
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.occupation_measurement_complete
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.diagonal_compression
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.occupation_return
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.total_occupation_one
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.regional_occupation_return
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.join_two_step
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.anchor_region_equals_material_trace
#print axioms SixBirdsQGGR.Continuum.C2SiteTensor.original_from_anchor_region
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.anchors_distinct
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.antichain_region_entries
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.region_restriction
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.subregion_is_antichain
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.antichain_restriction
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.restriction_maps_compose
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.overlaps_agree
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.anchors_are_native_antichain
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.original_D3_from_anchor_antichain
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.raw_mass_from_local_site
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.site_occupation_probability
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.total_site_occupation
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.raw_mass_from_any_retaining_region
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.coarse_mass_from_occupations
#print axioms SixBirdsQGGR.Continuum.C2FineTensorApplication.local_occupation_positive
