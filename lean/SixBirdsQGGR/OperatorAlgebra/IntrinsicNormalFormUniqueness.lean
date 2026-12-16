import Lean.Util.CollectAxioms
import SixBirdsQGGR.OperatorAlgebra.SectorTensorMultiplicity
import SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphismCompat
import SixBirdsQGGR.OperatorAlgebra.NormalForm
import SixBirdsQGGR.OperatorAlgebra.StarReducibility
import SixBirdsQGGR.OperatorAlgebra.WedgeProjections
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! P1140 SOURCE ONLY. ALL complex-linear endomorphisms of a finite L2
block-coordinate space. Full tuple selectors eliminate cross sectors;
off-diagonal units derive actual B_i on the actual K_i. No commutant,
block-diagonality, right-factor form or center field is assumed. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (d : I → ℕ) (K : I → Type v)
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]

abbrev Rows (i : I) := PiLp 2 (fun _ : Fin (d i) => K i)
abbrev Carrier := PiLp 2 (Rows d K)

def singleLp {J : Type*} [Fintype J] [DecidableEq J] {E : J → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] (j : J) : E j →ₗ[ℂ] PiLp 2 E :=
  (WithLp.linearEquiv 2 ℂ (∀ j, E j)).symm.toLinearMap.comp (LinearMap.single ℂ E j)

def embed (i : I) (j : Fin (d i)) : K i →ₗ[ℂ] Carrier d K :=
  (singleLp (E := Rows d K) i).comp (singleLp (E := fun _ : Fin (d i) => K i) j)

def coordinate (i : I) (j : Fin (d i)) : Carrier d K →ₗ[ℂ] K i where
  toFun x := x i j
  map_add' x y := rfl
  map_smul' c x := rfl

lemma embed_outer_same (i : I) (s : Fin (d i)) (k : K i) :
    embed d K i s k i = singleLp s k := by simp [embed,singleLp]

lemma embed_outer_ne (i j : I) (hji : j ≠ i) (s : Fin (d i)) (k : K i) :
    embed d K i s k j = 0 := by simp [embed,singleLp,hji,Ne.symm hji]

lemma coordinate_apply (i : I) (j : Fin (d i)) (x : Carrier d K) :
    coordinate d K i j x = x i j := rfl

lemma coordinate_embed (i : I) (r s : Fin (d i)) (k : K i) :
    coordinate d K i r (embed d K i s k) = if r = s then k else 0 := by
  by_cases h : r = s
  · subst r
    simp [coordinate,embed,singleLp]
  · simp [coordinate,embed,singleLp,h,Ne.symm h]

def leftBlock (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) : Module.End ℂ (Carrier d K) where
  toFun x := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun r => ∑ s, M i r s • x i s))
  map_add' x y := by ext i r; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i r
    change (∑ s, M i r s • (c • x i s)) = c • ∑ s, M i r s • x i s
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    exact smul_comm (M i r s) c (x i s)

def rightBlock (B : ∀ i, Module.End ℂ (K i)) : Module.End ℂ (Carrier d K) where
  toFun x := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun r => B i (x i r)))
  map_add' x y := by ext i r; exact map_add _ _ _
  map_smul' c x := by ext i r; exact map_smul _ _ _

def unitBlock (i : I) (r s : Fin (d i)) : Module.End ℂ (Carrier d K) :=
  (embed d K i r).comp (coordinate d K i s)

lemma leftBlock_unit (i : I) (r s : Fin (d i)) :
    leftBlock d K (Pi.single i (Matrix.single r s 1)) = unitBlock d K i r s := by
  apply LinearMap.ext
  intro x
  ext j t
  by_cases h : j = i
  · subst j
    by_cases htr : t = r
    · subst t
      simp [leftBlock,unitBlock,embed,coordinate,singleLp,Matrix.single,eq_comm]
    · simp [leftBlock,unitBlock,embed,coordinate,singleLp,Matrix.single,htr,Ne.symm htr]
  · simp [leftBlock,unitBlock,embed,coordinate,singleLp,h,Ne.symm h]

def selector (i : I) : Module.End ℂ (Carrier d K) := leftBlock d K (Pi.single i 1)

lemma selector_same (i : I) (x : Carrier d K) : selector d K i x i = x i := by
  ext r
  simp [selector,leftBlock,Matrix.one_apply,eq_comm]

lemma selector_ne (i j : I) (h : j ≠ i) (x : Carrier d K) : selector d K i x j = 0 := by
  ext r
  simp [selector,leftBlock,h,Ne.symm h]

lemma selector_embed (i : I) (s : Fin (d i)) (k : K i) :
    selector d K i (embed d K i s k) = embed d K i s k := by
  ext j r
  by_cases h : j = i
  · subst j
    rw [selector_same]
  · simp [selector_ne d K i j h,embed,singleLp,h,Ne.symm h]

def CommutesLeft (T : Module.End ℂ (Carrier d K)) : Prop :=
  ∀ M, T * leftBlock d K M = leftBlock d K M * T

/-- Actual central tuple selectors force BOTH off-sector directions zero.
No cross-sector block-preservation hypothesis is supplied. -/
lemma no_cross_sector (T : Module.End ℂ (Carrier d K)) (hc : CommutesLeft d K T)
    (i j : I) (hji : j ≠ i) (s : Fin (d i)) (k : K i) :
    T (embed d K i s k) j = 0 := by
  have h := congrArg (fun F : Module.End ℂ (Carrier d K) => F (embed d K i s k) j)
    (hc (Pi.single i 1))
  change T (selector d K i (embed d K i s k)) j = selector d K i (T (embed d K i s k)) j at h
  rw [selector_embed,selector_ne d K i j hji] at h
  exact h

variable (o : ∀ i, Fin (d i))

/-- The ACTUAL E00 fiber extraction B_i=coordinate∘T∘embedded-fiber.
In native application K_i is the previously constructed E00 range. -/
def extracted (T : Module.End ℂ (Carrier d K)) (i : I) : Module.End ℂ (K i) :=
  ((coordinate d K i (o i)).comp T).comp (embed d K i (o i))

/-- Off-diagonal E_(o,r) fixes EVERY row to the SAME extracted B_i.
Together with selectors this is the full ALL-End necessity argument. -/
lemma coordinate_extracted (T : Module.End ℂ (Carrier d K)) (hc : CommutesLeft d K T)
    (x : Carrier d K) (i : I) (r : Fin (d i)) :
    T x i r = extracted d K o T i (x i r) := by
  have hu : T * unitBlock d K i (o i) r = unitBlock d K i (o i) r * T := by
    rw [← leftBlock_unit]
    exact hc _
  have h := congrArg (fun F : Module.End ℂ (Carrier d K) => coordinate d K i (o i) (F x)) hu
  change coordinate d K i (o i) (T (embed d K i (o i) (coordinate d K i r x))) =
    coordinate d K i (o i) (embed d K i (o i) (coordinate d K i r (T x))) at h
  rw [coordinate_embed,if_pos rfl] at h
  simpa only [extracted,LinearMap.comp_apply,coordinate_apply] using h.symm

lemma equals_extracted_right (T : Module.End ℂ (Carrier d K)) (hc : CommutesLeft d K T) :
    T = rightBlock d K (extracted d K o T) := by
  apply LinearMap.ext
  intro x
  ext i r
  exact coordinate_extracted d K o T hc x i r

lemma rightBlock_commutes (B : ∀ i, Module.End ℂ (K i)) : CommutesLeft d K (rightBlock d K B) := by
  intro M
  apply LinearMap.ext
  intro x
  ext i r
  change B i (∑ s, M i r s • x i s) = ∑ s, M i r s • B i (x i s)
  simp only [map_sum,map_smul]

include o in
/-- Both full commutant containments, quantifying over EVERY complex-linear
endomorphism T and every full tuple M, not only Hermitian/diagonal tests. -/
lemma commutant_iff (T : Module.End ℂ (Carrier d K)) :
    CommutesLeft d K T ↔ ∃ B : ∀ i, Module.End ℂ (K i), T = rightBlock d K B := by
  constructor
  · intro hc
    exact ⟨extracted d K o T,equals_extracted_right d K o T hc⟩
  · rintro ⟨B,rfl⟩
    exact rightBlock_commutes d K B

lemma rightBlock_fiber (B : ∀ i, Module.End ℂ (K i)) (i : I) (r s : Fin (d i)) (k : K i) :
    coordinate d K i r (rightBlock d K B (embed d K i s k)) = if r = s then B i k else 0 := by
  by_cases h : r = s
  · subst r
    simp [coordinate,rightBlock,embed,singleLp]
  · simp [coordinate,rightBlock,embed,singleLp,h,Ne.symm h]

lemma rightBlock_embed (B : ∀ i, Module.End ℂ (K i)) (i : I) (s : Fin (d i)) (k : K i) :
    rightBlock d K B (embed d K i s k) = embed d K i s (B i k) := by
  ext j r
  by_cases h : j = i
  · subst j
    by_cases hrs : r = s
    · subst r
      simp [rightBlock,embed,singleLp]
    · simp [rightBlock,embed,singleLp,hrs,Ne.symm hrs]
  · simp [rightBlock,embed,singleLp,h,Ne.symm h]

lemma extracted_rightBlock (B : ∀ i, Module.End ℂ (K i)) : extracted d K o (rightBlock d K B) = B := by
  funext i
  apply LinearMap.ext
  intro k
  exact (rightBlock_fiber d K B i (o i) (o i) k).trans (if_pos rfl)

include o in
lemma rightBlock_injective : Function.Injective (rightBlock d K) := by
  intro B C h
  have he := congrArg (extracted d K o) h
  simpa only [extracted_rightBlock] using he

end SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant

/-! P1140 SOURCE ONLY. Actual intersection with the full commutant, first
as operators and then as faithful matrix coefficients. Nonzero K_i is used
explicitly for faithful left action and unique scalar readout. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

namespace SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (d : I → ℕ) (K : I → Type v)
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable (o : ∀ i, Fin (d i))

lemma leftBlock_fiber (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (i : I) (r s : Fin (d i)) (k : K i) :
    coordinate d K i r (leftBlock d K M (embed d K i s k)) = M i r s • k := by
  change (∑ t, M i r t • embed d K i s k i t) = M i r s • k
  rw [Finset.sum_eq_single s]
  · rw [embed_outer_same]
    simp [singleLp]
  · intro t ht hts
    rw [embed_outer_same]
    simp [singleLp,hts]
  · simp

def scalarBlock (c : I → ℂ) : Module.End ℂ (Carrier d K) :=
  rightBlock d K (fun i => c i • (1 : Module.End ℂ (K i)))

lemma scalarBlock_left (c : I → ℂ) :
    scalarBlock d K c = leftBlock d K (fun i => c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  apply LinearMap.ext
  intro x
  ext i r
  simp [scalarBlock,rightBlock,leftBlock,Matrix.one_apply,eq_comm]

include o in
/-- Actual endomorphism intersection: full left image AND full commutant
is precisely independent scalar identity on each occupied block. -/
lemma center_operator_iff (T : Module.End ℂ (Carrier d K)) :
    ((∃ M, T = leftBlock d K M) ∧ CommutesLeft d K T) ↔
      ∃ c : I → ℂ, T = scalarBlock d K c := by
  constructor
  · rintro ⟨⟨M,hM⟩,hc⟩
    obtain ⟨B,hB⟩ := (commutant_iff d K o T).mp hc
    have hscalar (i : I) : B i = M i (o i) (o i) • (1 : Module.End ℂ (K i)) := by
      apply LinearMap.ext
      intro k
      have h := congrArg (fun F : Module.End ℂ (Carrier d K) =>
        coordinate d K i (o i) (F (embed d K i (o i) k))) (hM.symm.trans hB)
      change coordinate d K i (o i) (leftBlock d K M (embed d K i (o i) k)) =
        coordinate d K i (o i) (rightBlock d K B (embed d K i (o i) k)) at h
      rw [leftBlock_fiber,rightBlock_fiber,if_pos rfl] at h
      exact h.symm
    refine ⟨fun i => M i (o i) (o i),?_⟩
    rw [hB]
    change rightBlock d K B = rightBlock d K (fun i => M i (o i) (o i) • (1 : Module.End ℂ (K i)))
    exact congrArg (rightBlock d K) (funext hscalar)
  · rintro ⟨c,rfl⟩
    refine ⟨⟨_,scalarBlock_left d K c⟩,?_⟩
    exact rightBlock_commutes d K _

lemma scalar_eq_of_smul_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {k : E} (hk : k ≠ 0) {z w : ℂ} (h : z • k = w • k) : z = w := by
  classical
  by_contra hne
  have hn : z-w ≠ 0 := sub_ne_zero.mpr hne
  have hz : (z-w) • k = 0 := by rw [sub_smul,h,sub_self]
  have hi := congrArg (fun v : E => (z-w)⁻¹ • v) hz
  apply hk
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul,smul_zero] using hi

/-- Faithfulness needs an actual nonzero multiplicity vector in EVERY
sector. Native application derives those vectors, never assumes them on A. -/
lemma leftBlock_injective (hK : ∀ i, ∃ k : K i, k ≠ 0) : Function.Injective (leftBlock d K) := by
  intro M N h
  funext i r s
  obtain ⟨k,hk⟩ := hK i
  have he := congrArg (fun F : Module.End ℂ (Carrier d K) =>
    coordinate d K i r (F (embed d K i s k))) h
  change coordinate d K i r (leftBlock d K M (embed d K i s k)) =
    coordinate d K i r (leftBlock d K N (embed d K i s k)) at he
  rw [leftBlock_fiber,leftBlock_fiber] at he
  exact scalar_eq_of_smul_eq hk he

include o in
/-- The same actual operator-center result gives the actual full matrix
readout iff each block is scalar, using derived nonzero-K faithfulness. -/
lemma center_left_iff (hK : ∀ i, ∃ k : K i, k ≠ 0)
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    CommutesLeft d K (leftBlock d K M) ↔
      ∃ c : I → ℂ, M = fun i => c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  constructor
  · intro hc
    obtain ⟨c,hc'⟩ := (center_operator_iff d K o (leftBlock d K M)).mp ⟨⟨M,rfl⟩,hc⟩
    refine ⟨c,?_⟩
    apply leftBlock_injective d K hK
    rw [hc',scalarBlock_left]
  · rintro ⟨c,rfl⟩
    rw [← scalarBlock_left]
    exact rightBlock_commutes d K _

include o in
lemma scalarBlock_injective (hK : ∀ i, ∃ k : K i, k ≠ 0) : Function.Injective (scalarBlock d K) := by
  intro c c' h
  have hm := leftBlock_injective d K hK (by simpa only [scalarBlock_left] using h)
  funext i
  have he := congrArg (fun M => M i (o i) (o i)) hm
  simpa using he

end SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant

/-! P1148 SOURCE ONLY. Actual finite L2 coordinates on the EXACT owning
NormalForm.Carrier, retaining sector/row/multiplicity indices. The Hilbert
isometry is proved from the sum inner product, never from raw-Pi norms. -/
noncomputable section
open scoped BigOperators InnerProductSpace Kronecker Matrix

namespace SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (d m : I → ℕ)

abbrev BlockCarrier := NormalForm.Carrier (fun i => Fin (d i)) (fun i => Fin (m i))
abbrev Nested := PiLp 2 (fun i => PiLp 2 (fun _ : Fin (d i) => EuclideanSpace ℂ (Fin (m i))))

/-- Only the linear flattening is packaged first; its actual Hilbert
inner-product theorem is proved independently below. -/
def flattenLinear : Nested d m ≃ₗ[ℂ] EuclideanSpace ℂ (BlockCarrier d m) where
  toFun z := WithLp.toLp 2 (fun q => z q.1 q.2.1 q.2.2)
  invFun x := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun r =>
    WithLp.toLp 2 (fun t => x ⟨i,(r,t)⟩)))
  left_inv z := by ext i r t; rfl
  right_inv x := by ext q; rcases q with ⟨i,r,t⟩; rfl
  map_add' z w := by ext q; rfl
  map_smul' c z := by ext q; rfl

lemma flatten_inner (z w : Nested d m) :
    inner ℂ (flattenLinear d m z) (flattenLinear d m w) = inner ℂ z w := by
  change (∑ q : BlockCarrier d m,
    inner ℂ (z q.1 q.2.1 q.2.2) (w q.1 q.2.1 q.2.2)) =
      ∑ i, ∑ r : Fin (d i), ∑ t : Fin (m i), inner ℂ (z i r t) (w i r t)
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]

def flattenUnitary : Nested d m ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BlockCarrier d m) :=
  (flattenLinear d m).isometryOfInner (flatten_inner d m)

lemma flatten_apply (z : Nested d m) (i : I) (r : Fin (d i)) (t : Fin (m i)) :
    flattenUnitary d m z ⟨i,(r,t)⟩ = z i r t := rfl

lemma flatten_symm_apply (x : EuclideanSpace ℂ (BlockCarrier d m))
    (i : I) (r : Fin (d i)) (t : Fin (m i)) :
    (flattenUnitary d m).symm x i r t = x ⟨i,(r,t)⟩ := rfl

lemma flatten_left_inverse (z : Nested d m) :
    (flattenUnitary d m).symm (flattenUnitary d m z) = z :=
  (flattenUnitary d m).symm_apply_apply z

lemma flatten_right_inverse (x : EuclideanSpace ℂ (BlockCarrier d m)) :
    flattenUnitary d m ((flattenUnitary d m).symm x) = x :=
  (flattenUnitary d m).apply_symm_apply x

/-- FULL owning leftHom matrix action, retaining ALL off-diagonal row
coefficients and actual independent sector selectors. -/
lemma normalForm_left_action (M : ∀ i, CMatrix (Fin (d i)) (Fin (d i)))
    (x : EuclideanSpace ℂ (BlockCarrier d m)) (i : I)
    (r : Fin (d i)) (t : Fin (m i)) :
    Matrix.toEuclideanLin (NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) M)
      x ⟨i,(r,t)⟩ = ∑ s, M i r s * x ⟨i,(s,t)⟩ := by
  change (∑ q : BlockCarrier d m,
    NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) M ⟨i,(r,t)⟩ q * x q) = _
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [Fintype.sum_prod_type,NormalForm.leftHom_entry,ite_mul]
  · intro j hj hji
    have hc (s : Fin (d j) × Fin (m j)) :
        NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) M ⟨i,(r,t)⟩ ⟨j,s⟩ = 0 :=
      by
        rw [NormalForm.leftHom_apply]
        exact Matrix.blockDiagonal'_apply_ne
          (o := I) (α := ℂ)
          (m' := fun k : I => Fin (d k) × Fin (m k))
          (n' := fun k : I => Fin (d k) × Fin (m k))
          (k := i) (k' := j)
          (fun k : I => M k ⊗ₖ (1 : CMatrix (Fin (m k)) (Fin (m k))))
          (r,t) s (Ne.symm hji)
    simp_rw [hc,zero_mul]
    exact Finset.sum_const_zero
  · simp

/-- FULL owning rightHom matrix action in the actual multiplicity index;
the row index is retained and all multiplicity off-diagonals are allowed. -/
lemma normalForm_right_action (B : ∀ i, CMatrix (Fin (m i)) (Fin (m i)))
    (x : EuclideanSpace ℂ (BlockCarrier d m)) (i : I)
    (r : Fin (d i)) (t : Fin (m i)) :
    Matrix.toEuclideanLin (NormalForm.rightHom (fun i => Fin (d i)) (fun i => Fin (m i)) B)
      x ⟨i,(r,t)⟩ = ∑ s, B i t s * x ⟨i,(r,s)⟩ := by
  change (∑ q : BlockCarrier d m,
    NormalForm.rightHom (fun i => Fin (d i)) (fun i => Fin (m i)) B ⟨i,(r,t)⟩ q * x q) = _
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [Fintype.sum_prod_type,NormalForm.rightHom_entry,ite_mul]
  · intro j hj hji
    have hc (s : Fin (d j) × Fin (m j)) :
        NormalForm.rightHom (fun i => Fin (d i)) (fun i => Fin (m i)) B ⟨i,(r,t)⟩ ⟨j,s⟩ = 0 :=
      by
        rw [NormalForm.rightHom_apply]
        exact Matrix.blockDiagonal'_apply_ne
          (o := I) (α := ℂ)
          (m' := fun k : I => Fin (d k) × Fin (m k))
          (n' := fun k : I => Fin (d k) × Fin (m k))
          (k := i) (k' := j)
          (fun k : I => (1 : CMatrix (Fin (d k)) (Fin (d k))) ⊗ₖ B k)
          (r,t) s (Ne.symm hji)
    simp_rw [hc,zero_mul]
    exact Finset.sum_const_zero
  · simp

end SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates

/-! P1158 continuation of P1150, SOURCE ONLY, untyped. Arbitrary genuine full product readouts,
not merely two outputs of one construction. No inverse of a sector map. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

universe u v w
abbrev C := ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) C
abbrev Product (d : I → ℕ) := ∀ i, Mat (d i)

variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {d : I → ℕ} {e : J → ℕ}

def selector (d : I → ℕ) (i : I) : Product d := Pi.single i 1
def Central {R : Type*} [Mul R] (p : R) : Prop := ∀ x, p*x=x*p

theorem selector_central (i : I) : Central (selector d i) := by
  intro x
  funext k
  by_cases h : k=i
  · subst k
    simp [selector]
  · simp [selector,h]

theorem selector_idempotent (i : I) : selector d i * selector d i = selector d i := by
  funext k
  by_cases h : k=i
  · subst k
    simp [selector]
  · simp [selector,h]

theorem selector_nonzero (hd : ∀ i, 0 < d i) (i : I) : selector d i ≠ 0 := by
  intro h
  have he := congrArg (fun x : Product d => x i ⟨0,hd i⟩ ⟨0,hd i⟩) h
  simpa [selector] using he

theorem selector_injective (hd : ∀ i, 0 < d i) : Function.Injective (selector d) := by
  intro i k h
  by_contra hne
  have he := congrArg (fun x : Product d => x i ⟨0,hd i⟩ ⟨0,hd i⟩) h
  simpa [selector,hne,Ne.symm hne] using he

theorem central_component_scalar (x : Product d) (hx : Central x) (i : I) :
    ∃ c : C, x i = c • (1 : Mat (d i)) := by
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := x i) (fun r s hrs => by
      have h := congrArg (fun y : Product d => y i)
        (hx (Pi.single i (Matrix.single r s 1)))
      simpa using h.symm)
  refine ⟨c,?_⟩
  rw [← hc]
  ext r s
  by_cases h : r=s <;> simp [Matrix.scalar_apply,Matrix.one_apply,h]

theorem central_idempotent_component (hd : ∀ i, 0 < d i)
    (x : Product d) (hx : Central x) (hxx : x*x=x) (i : I) :
    x i = 0 ∨ x i = 1 := by
  obtain ⟨c,hc⟩ := central_component_scalar x hx i
  have h := congrArg (fun y : Product d => y i) hxx
  change x i * x i = x i at h
  rw [hc] at h
  have hc2 : c*c=c := by
    have he := congrArg (fun M : Mat (d i) => M ⟨0,hd i⟩ ⟨0,hd i⟩) h
    simpa [Matrix.mul_apply,Matrix.one_apply] using he
  have hz : c*(c-1)=0 := by rw [mul_sub,mul_one,hc2,sub_self]
  rcases mul_eq_zero.mp hz with hc0 | hc1
  · exact Or.inl (by simp [hc,hc0])
  · exact Or.inr (by simp [hc,sub_eq_zero.mp hc1])

/-- Central atoms are proved from actual full coordinates, not supplied labels. -/
theorem central_supported_eq_selector (hd : ∀ i, 0 < d i)
    (x : Product d) (hx : Central x) (hxx : x*x=x)
    (hn : x ≠ 0) (i : I) (hs : x * selector d i = x) : x=selector d i := by
  have hout (k : I) (hki : k ≠ i) : x k=0 := by
    have h := congrArg (fun y : Product d => y k) hs
    simpa [selector,hki,Ne.symm hki] using h.symm
  have hi : x i ≠ 0 := by
    intro hzero
    apply hn
    funext k
    by_cases hki : k=i
    · subst k
      exact hzero
    · exact hout k hki
  have hi1 : x i=1 := (central_idempotent_component hd x hx hxx i).resolve_left hi
  funext k
  by_cases hki : k=i
  · subst k
    simpa [selector] using hi1
  · simp [selector,hki,Ne.symm hki,hout k hki]

theorem central_map (T : Product d ≃⋆ₐ[C] Product e) (x : Product d)
    (hx : Central x) : Central (T x) := by
  intro y
  obtain ⟨z,rfl⟩ := T.surjective y
  simpa only [map_mul] using congrArg T (hx z)

/-- A full product equivalence maps each proved central atom to one atom. -/
theorem selector_image_exists (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (T : Product d ≃⋆ₐ[C] Product e) (i : I) :
    ∃ j : J, T (selector d i) = selector e j := by
  let y := T (selector d i)
  have hyc : Central y := central_map T _ (selector_central i)
  have hyy : y*y=y := by
    simpa only [map_mul] using congrArg T (selector_idempotent (d := d) i)
  have hyn : y ≠ 0 := by
    intro h
    exact selector_nonzero hd i (T.injective (h.trans (map_zero T).symm))
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hyn (funext h)
  have hj1 : y j=1 := (central_idempotent_component he y hyc hyy j).resolve_left hj
  have hys : y * selector e j=selector e j := by
    funext k
    by_cases h : k=j
    · subst k
      simp [selector,hj1]
    · simp [selector,h]
  let z := T.symm (selector e j)
  have hzc : Central z := central_map T.symm _ (selector_central j)
  have hzz : z*z=z := by
    simpa only [map_mul] using congrArg T.symm (selector_idempotent (d := e) j)
  have hzn : z ≠ 0 := by
    intro h
    exact selector_nonzero he j (T.symm.injective (h.trans (map_zero T.symm).symm))
  have hzs : z * selector d i=z := by
    apply T.injective
    change T (z * selector d i) = T z
    rw [map_mul]
    change T z * T (selector d i) = T z
    have htz : T z = selector e j := T.apply_symm_apply _
    rw [htz]
    have hc := hyc (selector e j)
    change selector e j * y = selector e j
    exact hc.symm.trans hys
  have hz := central_supported_eq_selector hd z hzc hzz hzn i hzs
  refine ⟨j,?_⟩
  have h := congrArg T hz
  simpa [z,y] using h.symm

def sectorMatch (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (T : Product d ≃⋆ₐ[C] Product e) (i : I) : J :=
  Classical.choose (selector_image_exists hd he T i)

theorem sectorMatch_spec (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (T : Product d ≃⋆ₐ[C] Product e) (i : I) :
    T (selector d i)=selector e (sectorMatch hd he T i) :=
  Classical.choose_spec (selector_image_exists hd he T i)

def sectorPermutation (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (T : Product d ≃⋆ₐ[C] Product e) : I ≃ J := by
  apply Equiv.ofBijective (sectorMatch hd he T)
  constructor
  · intro i k h
    apply selector_injective hd
    apply T.injective
    change T (selector d i) = T (selector d k)
    rw [sectorMatch_spec hd he T i,sectorMatch_spec hd he T k,h]
  · intro j
    obtain ⟨i,hi⟩ := selector_image_exists he hd T.symm j
    refine ⟨i,?_⟩
    apply selector_injective he
    rw [← sectorMatch_spec hd he T i,← hi,T.apply_symm_apply]

theorem sectorPermutation_spec (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (T : Product d ≃⋆ₐ[C] Product e) (i : I) :
    T (selector d i)=selector e (sectorPermutation hd he T i) :=
  sectorMatch_spec hd he T i

section CommonCorner
variable {B : Type w} [Ring B] [StarRing B] [Algebra C B] [StarModule C B]
variable (Q : B ≃⋆ₐ[C] Product d) (Q' : B ≃⋆ₐ[C] Product e)

def sector (i : I) : B := Q.symm (selector d i)
def lift (i : I) (M : Mat (d i)) : B := Q.symm (Pi.single i M)

theorem lift_readout (i : I) (M : Mat (d i)) : Q (lift Q i M)=Pi.single i M :=
  Q.apply_symm_apply _

/-- The inverse is applied to FULL Q only; its support is then proved. -/
theorem lift_reconstruct (i : I) (a : B) : lift Q i (Q a i)=a * sector Q i := by
  have hs : Pi.single i (Q a i) = Q a * Pi.single i 1 := by
    funext k
    by_cases h : k = i
    · subst k
      simp
    · simp [h]
  change Q.symm (Pi.single i (Q a i)) = a * Q.symm (Pi.single i 1)
  rw [hs]
  calc
    Q.symm (Q a * Pi.single i 1) = Q.symm (Q a) * Q.symm (Pi.single i 1) :=
      map_mul Q.symm _ _
    _ = a * Q.symm (Pi.single i 1) := by rw [Q.symm_apply_apply]

theorem lift_supported (i : I) (M : Mat (d i)) :
    lift Q i M * sector Q i=lift Q i M := by
  simpa only [lift_readout,Pi.single_eq_same] using
    (lift_reconstruct Q i (lift Q i M)).symm

theorem lift_add (i : I) (M N : Mat (d i)) : lift Q i (M+N)=lift Q i M+lift Q i N := by
  unfold lift
  rw [Pi.single_add]
  exact map_add Q.symm _ _

theorem lift_mul (i : I) (M N : Mat (d i)) : lift Q i (M*N)=lift Q i M*lift Q i N := by
  unfold lift
  rw [Pi.single_mul]
  exact map_mul Q.symm _ _

theorem lift_smul (i : I) (c : C) (M : Mat (d i)) : lift Q i (c • M)=c • lift Q i M := by
  unfold lift
  rw [Pi.single_smul]
  exact map_smul Q.symm c _

theorem lift_star (i : I) (M : Mat (d i)) : lift Q i (star M)=star (lift Q i M) := by
  unfold lift
  rw [Pi.single_star]
  exact map_star Q.symm _

theorem matched_sector (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j) (i : I) :
    sector Q i=sector Q' (sectorPermutation hd he (Q.symm.trans Q') i) := by
  apply Q'.injective
  exact (sectorPermutation_spec hd he (Q.symm.trans Q') i).trans
    (Q'.apply_symm_apply _).symm

/-- Actual common-corner lifts, with both inverse composites constructed. -/
def cornerEquiv (i : I) (j : J) (hp : sector Q i=sector Q' j) :
    Mat (d i) ≃⋆ₐ[C] Mat (e j) where
  toFun M := Q' (lift Q i M) j
  invFun N := Q (lift Q' j N) i
  left_inv M := by
    have h := lift_reconstruct Q' j (lift Q i M)
    rw [← hp,lift_supported] at h
    have he := congrArg (fun a : B => Q a i) h
    simpa [lift_readout] using he
  right_inv N := by
    have h := lift_reconstruct Q i (lift Q' j N)
    rw [hp,lift_supported] at h
    have he := congrArg (fun a : B => Q' a j) h
    simpa [lift_readout] using he
  map_mul' M N := by simp only [lift_mul,map_mul,Pi.mul_apply]
  map_add' M N := by simp only [lift_add,map_add,Pi.add_apply]
  map_smul' c M := by simp only [lift_smul,map_smul,Pi.smul_apply]
  map_star' M := by simp only [lift_star,map_star,Pi.star_apply]

theorem cornerEquiv_one (i : I) (j : J) (hp : sector Q i=sector Q' j) :
    cornerEquiv Q Q' i j hp 1=1 := by
  change Q' (sector Q i) j=1
  rw [hp]
  simp [sector,selector]

theorem corner_all_original (i : I) (j : J) (hp : sector Q i=sector Q' j) (a : B) :
    cornerEquiv Q Q' i j hp (Q a i)=Q' a j := by
  change Q' (lift Q i (Q a i)) j=Q' a j
  rw [lift_reconstruct,hp,map_mul]
  simp [sector,selector]

theorem factor_dimension_eq (i : I) (j : J) (hp : sector Q i=sector Q' j) : d i=e j := by
  have h := (cornerEquiv Q Q' i j hp).toAlgEquiv.toLinearEquiv.finrank_eq
  have hsq : d i*d i=e j*e j := by
    simpa [Mat,Module.finrank_matrix] using h
  nlinarith

/-- Equality transports the target carrier itself; this is not a rational surrogate. -/
def equalSizeAutomorphism (i : I) (j : J) (hp : sector Q i=sector Q' j) :
    Mat (d i) ≃⋆ₐ[C] Mat (d i) := by
  have h := factor_dimension_eq Q Q' i j hp
  exact (cornerEquiv Q Q' i j hp).trans
    (StarAlgEquiv.ofAlgEquiv
      (Matrix.reindexAlgEquiv C C (finCongr h.symm)) (by
        intro M
        ext r s
        rfl))

theorem corner_unitary_implementer (hd : ∀ i, 0 < d i)
    (i : I) (j : J) (hp : sector Q i=sector Q' j) :
    ∃ U : unitary (Mat (d i)), equalSizeAutomorphism Q Q' i j hp =
      Unitary.conjStarAlgAut C (Mat (d i)) U :=
  UnitaryFactorAutomorphism.exists_native_unitary (hd i)
    (equalSizeAutomorphism Q Q' i j hp)

end CommonCorner
end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

/-! P1158 continuation of P1150, SOURCE ONLY. FullForm is the DEFINITION of an arbitrary normal
form in a comparison theorem. It is never an input to an existence theorem
for arbitrary A. Even star preservation of its readout is derived below. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace TensorProduct
namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
open PiLpBlockCommutant

universe u v w t s
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra C (Matrix H H C))
variable {I : Type v} [Fintype I] [DecidableEq I] (d : I → ℕ)
variable (K : I → Type w) [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace C (K i)] [∀ i, FiniteDimensional C (K i)]

structure FullForm where
  readout : A ≃ₐ[C] Product d
  frame : Carrier d K ≃ₗᵢ[C] StarReducibility.Space H
  intertwines : ∀ (a : A) (x : Carrier d K),
    StarReducibility.representation A a (frame x)=frame (leftBlock d K (readout a) x)

abbrev TensorCarrier := PiLp 2 (fun i => EuclideanSpace C (Fin (d i)) ⊗[C] K i)

def tensorCoordinates : TensorCarrier d K ≃ₗᵢ[C] Carrier d K :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    HilbertTensorPi.tensorPiUnitary (Fin (d i)) (K i))

def tensorBlock (M : Product d) : Module.End C (TensorCarrier d K) where
  toFun z := WithLp.toLp 2 (fun i =>
    HilbertTensorPi.leftTensorAction (Fin (d i)) (K i) (M i) (z i))
  map_add' z w := by
    ext i
    exact (HilbertTensorPi.leftTensorAction (Fin (d i)) (K i) (M i)).map_add (z i) (w i)
  map_smul' c z := by
    ext i
    exact (HilbertTensorPi.leftTensorAction (Fin (d i)) (K i) (M i)).map_smul c (z i)

theorem tensorCoordinates_action (M : Product d) (z : TensorCarrier d K) :
    tensorCoordinates d K (tensorBlock d K M z)=leftBlock d K M (tensorCoordinates d K z) := by
  ext i r
  exact HilbertTensorPi.tensorPiUnitary_action_coordinate _ _ _ _ _

/-- ANY full tensor normal form supplies this comparison object. Q/G are
the already given form, never new hypotheses for existence on original A. -/
def fullFormOfTensor (Q : A ≃ₐ[C] Product d)
    (G : TensorCarrier d K ≃ₗᵢ[C] StarReducibility.Space H)
    (hG : ∀ (a : A) (z : TensorCarrier d K),
      StarReducibility.representation A a (G z)=G (tensorBlock d K (Q a) z)) :
    FullForm A d K where
  readout := Q
  frame := (tensorCoordinates d K).symm.trans G
  intertwines a x := by
    change StarReducibility.representation A a (G ((tensorCoordinates d K).symm x))=_
    rw [hG]
    apply congrArg G
    apply (tensorCoordinates d K).injective
    rw [tensorCoordinates_action,LinearIsometryEquiv.apply_symm_apply]
    exact ((tensorCoordinates d K).apply_symm_apply _).symm

theorem leftBlock_star_inner (M : Product d) (x y : Carrier d K) :
    inner C (leftBlock d K (star M) x) y=inner C x (leftBlock d K M y) := by
  change (∑ i, ∑ r, inner C (∑ s, star (M i s r) • x i s) (y i r)) =
    (∑ i, ∑ r, inner C (x i r) (∑ s, M i r s • y i s))
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_star]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_comm

variable {d K A}

/-- No star law is supplied as a new second-form convention. It follows from
actual unitary frame, native star action and faithful nonzero block action. -/
theorem FullForm.readout_star (F : FullForm A d K)
    (hK : ∀ i, ∃ k : K i, k ≠ 0) (a : A) :
    F.readout (star a)=star (F.readout a) := by
  apply leftBlock_injective d K hK
  apply LinearMap.ext
  intro x
  apply ext_inner_right C
  intro y
  calc
    inner C (leftBlock d K (F.readout (star a)) x) y =
        inner C (F.frame (leftBlock d K (F.readout (star a)) x)) (F.frame y) :=
      (F.frame.inner_map_map _ _).symm
    _ = inner C (StarReducibility.representation A (star a) (F.frame x)) (F.frame y) := by
      rw [F.intertwines]
    _ = inner C (F.frame x) (StarReducibility.representation A a (F.frame y)) := by
      exact (StarReducibility.inner_native_smul A a (F.frame x) (F.frame y)).symm
    _ = inner C x (leftBlock d K (F.readout a) y) := by
      rw [F.intertwines,F.frame.inner_map_map]
    _ = inner C (leftBlock d K (star (F.readout a)) x) y :=
      (leftBlock_star_inner d K _ x y).symm

def FullForm.starReadout (F : FullForm A d K) (hK : ∀ i, ∃ k : K i, k ≠ 0) :
    A ≃⋆ₐ[C] Product d :=
  StarAlgEquiv.ofAlgEquiv F.readout (F.readout_star hK)

def fixedRange (p : A) : Submodule C (StarReducibility.Space H) where
  carrier := {x | StarReducibility.representation A p x=x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change StarReducibility.representation A p (x+y)=x+y
    rw [map_add,hx,hy]
  smul_mem' c x hx := by
    change StarReducibility.representation A p (c • x)=c • x
    rw [map_smul,hx]

theorem rows_finrank (i : I) :
    Module.finrank C (Rows d K i)=d i * Module.finrank C (K i) := by
  calc
    Module.finrank C (Rows d K i)=Module.finrank C (Fin (d i) → K i) :=
      (WithLp.linearEquiv 2 C (Fin (d i) → K i)).finrank_eq
    _ = _ := by simp [Module.finrank_pi_fintype]

variable (F : FullForm A d K) (hK : ∀ i, ∃ k : K i, k ≠ 0)

def FullForm.projection (i : I) : A := sector (F.starReadout hK) i

theorem FullForm.projection_idempotent (i : I) :
    F.projection hK i * F.projection hK i=F.projection hK i := by
  change (F.starReadout hK).symm (selector d i) *
    (F.starReadout hK).symm (selector d i) = (F.starReadout hK).symm (selector d i)
  rw [← map_mul,selector_idempotent]

theorem FullForm.projection_star (i : I) : star (F.projection hK i)=F.projection hK i := by
  change star ((F.starReadout hK).symm (selector d i)) =
    (F.starReadout hK).symm (selector d i)
  rw [← map_star]
  congr 1
  funext j
  by_cases h : j=i
  · subst j
    simp [selector]
  · simp [selector,h,eq_comm]

theorem fixedRange_eq_range (p : A) (hp : p*p=p) :
    fixedRange p=LinearMap.range (StarReducibility.representation A p) := by
  ext x
  constructor
  · intro hx
    exact ⟨x,hx⟩
  · rintro ⟨y,rfl⟩
    have h := congrArg (fun a : A => StarReducibility.representation A a y) hp
    simpa only [map_mul,Module.End.mul_apply] using h

theorem FullForm.projection_range (i : I) :
    fixedRange (F.projection hK i)=
      LinearMap.range (StarReducibility.representation A (F.projection hK i)) :=
  fixedRange_eq_range (F.projection hK i) (F.projection_idempotent hK i)

theorem FullForm.projection_action (i : I) (x : Carrier d K) :
    StarReducibility.representation A (F.projection hK i) (F.frame x)=
      F.frame (PiLpBlockCommutant.selector d K i x) := by
  rw [F.intertwines]
  change F.frame (leftBlock d K (F.readout (F.readout.symm (selector d i))) x)=_
  rw [F.readout.apply_symm_apply]
  rfl

theorem FullForm.selector_outer (i : I) (k : Rows d K i) :
    PiLpBlockCommutant.selector d K i (singleLp i k)=singleLp i k := by
  ext j r
  by_cases h : j=i
  · subst j
    rw [selector_same]
  · simp [selector_ne d K i j h,singleLp,h,Ne.symm h]

/-- Actual sector rows identify with the SAME original p-fixed subspace. -/
def FullForm.rangeEquiv (i : I) :
    Rows d K i ≃ₗ[C] fixedRange (F.projection hK i) where
  toFun k := ⟨F.frame (singleLp i k),by
    change StarReducibility.representation A (F.projection hK i)
      (F.frame (singleLp i k))=F.frame (singleLp i k)
    rw [F.projection_action,FullForm.selector_outer]⟩
  invFun x := F.frame.symm x i
  left_inv k := by simp [singleLp]
  right_inv x := by
    apply Subtype.ext
    apply F.frame.symm.injective
    simp only [LinearIsometryEquiv.symm_apply_apply]
    have hfix : PiLpBlockCommutant.selector d K i (F.frame.symm x)=F.frame.symm x := by
      apply F.frame.injective
      rw [← F.projection_action,LinearIsometryEquiv.apply_symm_apply]
      exact x.property
    ext j r
    by_cases h : j=i
    · subst j
      simp [singleLp]
    · have he := congrArg (fun z : Carrier d K => z j r) hfix
      change PiLpBlockCommutant.selector d K i (F.frame.symm x) j r =
        F.frame.symm x j r at he
      rw [selector_ne d K i j h] at he
      simpa [singleLp,h,Ne.symm h] using he
  map_add' k l := by
    apply Subtype.ext
    change F.frame (singleLp i (k+l))=F.frame (singleLp i k)+F.frame (singleLp i l)
    rw [map_add,map_add]
  map_smul' c k := by
    apply Subtype.ext
    change F.frame (singleLp i (c • k))=c • F.frame (singleLp i k)
    rw [map_smul,map_smul]

theorem FullForm.range_finrank (i : I) :
    Module.finrank C (fixedRange (F.projection hK i))=d i * Module.finrank C (K i) := by
  rw [← (F.rangeEquiv hK i).finrank_eq]
  exact rows_finrank i

section Two
variable {J : Type t} [Fintype J] [DecidableEq J] {e : J → ℕ}
variable {L : J → Type s} [∀ j, NormedAddCommGroup (L j)]
  [∀ j, InnerProductSpace C (L j)] [∀ j, FiniteDimensional C (L j)]
variable (F' : FullForm A e L) (hL : ∀ j, ∃ l : L j, l ≠ 0)

def FullForm.actualChange : Carrier d K ≃ₗᵢ[C] Carrier e L := F.frame.trans F'.frame.symm

theorem FullForm.actualChange_intertwines (a : A) (x : Carrier d K) :
    F.actualChange F' (leftBlock d K (F.readout a) x)=
      leftBlock e L (F'.readout a) (F.actualChange F' x) := by
  apply F'.frame.injective
  change F'.frame (F'.frame.symm (F.frame (leftBlock d K (F.readout a) x)))=_
  rw [LinearIsometryEquiv.apply_symm_apply,← F.intertwines,← F'.intertwines]
  change StarReducibility.representation A a (F.frame x)=
    StarReducibility.representation A a (F'.frame (F'.frame.symm (F.frame x)))
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem FullForm.multiplicity_finrank_eq (hdpos : ∀ i, 0 < d i) (i : I) (j : J)
    (hp : F.projection hK i=F'.projection hL j) :
    Module.finrank C (K i)=Module.finrank C (L j) := by
  have hd := factor_dimension_eq (F.starReadout hK) (F'.starReadout hL) i j hp
  have h := F.range_finrank hK i
  have h' := F'.range_finrank hL j
  rw [hp] at h
  have hdim : d i * Module.finrank C (K i)=e j * Module.finrank C (L j) := h.symm.trans h'
  rw [← hd] at hdim
  have hpos := hdpos i
  nlinarith

def FullForm.multiplicityUnitary (hdpos : ∀ i, 0 < d i) (i : I) (j : J)
    (hp : F.projection hK i=F'.projection hL j) : K i ≃ₗᵢ[C] L j :=
  (stdOrthonormalBasis C (K i)).equiv (stdOrthonormalBasis C (L j))
    (finCongr (F.multiplicity_finrank_eq hK F' hL hdpos i j hp))

end Two
end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

/-! P1158 continuation of P1150, SOURCE ONLY. Actual C=G'^{-1}G is factored; no unrelated
intertwiner or unitary multiplicity factor is an assumed target field. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace TensorProduct ENNReal
namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
open PiLpBlockCommutant

universe u v w t s

def matrixUnitary (n : ℕ) (U : unitary (Mat n)) :
    EuclideanSpace C (Fin n) ≃ₗᵢ[C] EuclideanSpace C (Fin n) := by
  let f := UnitaryFactorAutomorphism.action (U : Mat n)
  let g := UnitaryFactorAutomorphism.action (star (U : Mat n))
  have hleft := (Unitary.mem_iff.mp U.property).1
  have hright := (Unitary.mem_iff.mp U.property).2
  let E : EuclideanSpace C (Fin n) ≃ₗ[C] EuclideanSpace C (Fin n) :=
    { toFun := f
      invFun := g
      left_inv := by intro x; change g (f x)=x
                     rw [← UnitaryFactorAutomorphism.action_mul,hleft]
                     exact UnitaryFactorAutomorphism.action_one x
      right_inv := by intro x; change f (g x)=x
                      rw [← UnitaryFactorAutomorphism.action_mul,hright]
                      exact UnitaryFactorAutomorphism.action_one x
      map_add' := f.map_add
      map_smul' := f.map_smul }
  exact E.isometryOfInner (by
    intro x y
    change inner C (f x) (f y)=inner C x y
    rw [UnitaryFactorAutomorphism.inner_action_left,
      ← UnitaryFactorAutomorphism.action_mul]
    simpa [Matrix.star_eq_conjTranspose] using
      congrArg (fun M : Mat n => inner C x (UnitaryFactorAutomorphism.action M y)) hleft)

def sizeReindex {n m : ℕ} (h : n=m) :
    EuclideanSpace C (Fin n) ≃ₗᵢ[C] EuclideanSpace C (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 C C (finCongr h)

theorem sizeReindex_action {n m : ℕ} (h : n=m) (M : Mat n)
    (x : EuclideanSpace C (Fin n)) :
    sizeReindex h (Matrix.toEuclideanLin M x)=
      Matrix.toEuclideanLin (Matrix.reindexAlgEquiv C C (finCongr h) M)
        (sizeReindex h x) := by
  cases h
  ext r
  simp [sizeReindex,LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft',Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply]

/-- Dependent sector permutation with the actual finite L2 inner product. -/
def dependentReindex {I : Type v} {J : Type t} [Fintype I] [Fintype J]
    (E : J → Type w) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace C (E j)] (σ : I ≃ J) :
    PiLp 2 (fun i => E (σ i)) ≃ₗᵢ[C] PiLp 2 E :=
  (((WithLp.linearEquiv 2 C (∀ i, E (σ i))).trans
    (LinearEquiv.piCongrLeft C E σ)).trans
      (WithLp.linearEquiv 2 C (∀ j, E j)).symm).isometryOfInner (by
        intro x y
        change (∑ j, inner C _ _)=(∑ i, inner C (x i) (y i))
        symm
        apply Fintype.sum_equiv σ
        intro i
        change inner C (x i) (y i) =
          inner C (Equiv.piCongrLeft E σ x.ofLp (σ i))
            (Equiv.piCongrLeft E σ y.ofLp (σ i))
        rw [Equiv.piCongrLeft_apply_apply,Equiv.piCongrLeft_apply_apply])

theorem dependentReindex_at {I : Type v} {J : Type t} [Fintype I] [Fintype J]
    (E : J → Type w) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace C (E j)] (σ : I ≃ J)
    (x : PiLp 2 (fun i => E (σ i))) (i : I) : dependentReindex E σ x (σ i)=x i := by
  change Equiv.piCongrLeft E σ x.ofLp (σ i)=x i
  exact Equiv.piCongrLeft_apply_apply E σ x.ofLp i

section Row
variable {n m : ℕ} {K : Type w} {L : Type s}
  [NormedAddCommGroup K] [InnerProductSpace C K]
  [NormedAddCommGroup L] [InnerProductSpace C L]

def rowAction (M : Mat n) : Module.End C (PiLp 2 (fun _ : Fin n => K)) where
  toFun x := WithLp.toLp 2 (fun r => ∑ t, M r t • x t)
  map_add' x y := by ext r; simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext r
    change (∑ t, M r t • (c • x t))=c • ∑ t, M r t • x t
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    exact smul_comm (M r t) c (x t)

theorem tensorPi_rowAction (M : Mat n) (z : EuclideanSpace C (Fin n) ⊗[C] K) :
    HilbertTensorPi.tensorPiUnitary (Fin n) K
      (HilbertTensorPi.leftTensorAction (Fin n) K M z)=
    rowAction M (HilbertTensorPi.tensorPiUnitary (Fin n) K z) := by
  ext r
  exact HilbertTensorPi.tensorPiUnitary_action_coordinate _ _ _ _ _

def rowUnitary (S : EuclideanSpace C (Fin n) ≃ₗᵢ[C] EuclideanSpace C (Fin m))
    (V : K ≃ₗᵢ[C] L) :
    PiLp 2 (fun _ : Fin n => K) ≃ₗᵢ[C] PiLp 2 (fun _ : Fin m => L) :=
  ((HilbertTensorPi.tensorPiUnitary (Fin n) K).symm.trans
    (TensorProduct.congrIsometry S V)).trans
      (HilbertTensorPi.tensorPiUnitary (Fin m) L)

theorem rowUnitary_tmul (S : EuclideanSpace C (Fin n) ≃ₗᵢ[C] EuclideanSpace C (Fin m))
    (V : K ≃ₗᵢ[C] L) (x : EuclideanSpace C (Fin n)) (k : K) :
    rowUnitary S V (HilbertTensorPi.tensorPiUnitary (Fin n) K (x ⊗ₜ[C] k))=
      HilbertTensorPi.tensorPiUnitary (Fin m) L (S x ⊗ₜ[C] V k) := by
  simp [rowUnitary]

theorem rowUnitary_intertwines
    (S : EuclideanSpace C (Fin n) ≃ₗᵢ[C] EuclideanSpace C (Fin m))
    (V : K ≃ₗᵢ[C] L) (M : Mat n) (N : Mat m)
    (hS : ∀ x, S (Matrix.toEuclideanLin M x)=Matrix.toEuclideanLin N (S x))
    (x : PiLp 2 (fun _ : Fin n => K)) :
    rowUnitary S V (rowAction M x)=rowAction N (rowUnitary S V x) := by
  obtain ⟨z,rfl⟩ := (HilbertTensorPi.tensorPiUnitary (Fin n) K).surjective x
  rw [← tensorPi_rowAction]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y k =>
      rw [HilbertTensorPi.leftTensorAction_tmul,rowUnitary_tmul,hS]
      rw [rowUnitary_tmul,← tensorPi_rowAction,HilbertTensorPi.leftTensorAction_tmul]
  | add z w hz hw => simp only [map_add,hz,hw]

theorem tensorPi_right (R : Module.End C K)
    (z : EuclideanSpace C (Fin n) ⊗[C] K) :
    HilbertTensorPi.tensorPiUnitary (Fin n) K
      (TensorProduct.map (LinearMap.id : Module.End C (EuclideanSpace C (Fin n))) R z)=
      WithLp.toLp 2 (fun r => R (HilbertTensorPi.tensorPiUnitary (Fin n) K z r)) := by
  induction z using TensorProduct.induction_on with
  | zero => ext r; simp
  | tmul x k => simp [HilbertTensorPi.tensorPiUnitary_tmul,map_smul]
  | add z w hz hw => simp only [map_add,hz,hw,PiLp.add_apply]; rfl

theorem rowUnitary_comp_right
    (S : EuclideanSpace C (Fin n) ≃ₗᵢ[C] EuclideanSpace C (Fin m))
    (R : K ≃ₗᵢ[C] K) (V : K ≃ₗᵢ[C] L)
    (x : PiLp 2 (fun _ : Fin n => K)) :
    rowUnitary S V (WithLp.toLp 2 (fun r => R (x r)))=
      rowUnitary S (R.trans V) x := by
  obtain ⟨z,rfl⟩ := (HilbertTensorPi.tensorPiUnitary (Fin n) K).surjective x
  have ht := tensorPi_right (n := n) R.toLinearEquiv.toLinearMap z
  change HilbertTensorPi.tensorPiUnitary (Fin n) K
    (TensorProduct.map (LinearMap.id : Module.End C (EuclideanSpace C (Fin n)))
      R.toLinearEquiv.toLinearMap z) = WithLp.toLp 2
        (fun r => R (HilbertTensorPi.tensorPiUnitary (Fin n) K z r)) at ht
  rw [← ht]
  clear ht
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y k =>
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,
        rowUnitary_tmul,LinearIsometryEquiv.trans_apply]
      rfl
  | add z w hz hw => simp only [map_add,hz,hw]

end Row

section Comparison
variable {H : Type u} [Fintype H] [DecidableEq H]
variable {A : StarSubalgebra C (Matrix H H C)}
variable {I : Type v} [Fintype I] [DecidableEq I] {d : I → ℕ}
variable {J : Type t} [Fintype J] [DecidableEq J] {e : J → ℕ}
variable {K : I → Type w} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace C (K i)] [∀ i, FiniteDimensional C (K i)]
variable {L : J → Type s} [∀ j, NormedAddCommGroup (L j)]
  [∀ j, InnerProductSpace C (L j)] [∀ j, FiniteDimensional C (L j)]
variable (F : FullForm A d K) (F' : FullForm A e L)
variable (hK : ∀ i, ∃ k : K i, k ≠ 0) (hL : ∀ j, ∃ l : L j, l ≠ 0)
variable (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)

def matching : I ≃ J := sectorPermutation hd he ((F.starReadout hK).symm.trans (F'.starReadout hL))

theorem matching_projection (i : I) :
    F.projection hK i=F'.projection hL (matching F F' hK hL hd he i) :=
  matched_sector (F.starReadout hK) (F'.starReadout hL) hd he i

include hd in
theorem projection_injective : Function.Injective (F.projection hK) := by
  intro i k h
  apply selector_injective hd
  have h' := congrArg (F.starReadout hK) h
  simpa [FullForm.projection,sector] using h'

theorem matching_unique (τ : I ≃ J)
    (hτ : ∀ i, F.projection hK i=F'.projection hL (τ i)) :
    τ=matching F F' hK hL hd he := by
  apply Equiv.ext
  intro i
  apply projection_injective F' hL he
  exact (hτ i).symm.trans (matching_projection F F' hK hL hd he i)

def matchedSize (i : I) : d i=e (matching F F' hK hL hd he i) :=
  factor_dimension_eq (F.starReadout hK) (F'.starReadout hL) i _
    (matching_projection F F' hK hL hd he i)

theorem matched_pairs (i : I) :
    d i=e (matching F F' hK hL hd he i) ∧
      Module.finrank C (K i)=Module.finrank C (L (matching F F' hK hL hd he i)) := by
  exact ⟨matchedSize F F' hK hL hd he i,
    F.multiplicity_finrank_eq hK F' hL hd i _ (matching_projection F F' hK hL hd he i)⟩

def matchedCorner (i : I) : Mat (d i) ≃⋆ₐ[C] Mat (e (matching F F' hK hL hd he i)) :=
  cornerEquiv (F.starReadout hK) (F'.starReadout hL) i _
    (matching_projection F F' hK hL hd he i)

def chosenS (i : I) : unitary (Mat (d i)) := Classical.choose
  (corner_unitary_implementer (F.starReadout hK) (F'.starReadout hL) hd i _
    (matching_projection F F' hK hL hd he i))

theorem chosenS_spec (i : I) :
    equalSizeAutomorphism (F.starReadout hK) (F'.starReadout hL) i _
      (matching_projection F F' hK hL hd he i)=
    Unitary.conjStarAlgAut C (Mat (d i)) (chosenS F F' hK hL hd he i) :=
  Classical.choose_spec (corner_unitary_implementer (F.starReadout hK) (F'.starReadout hL) hd i _
    (matching_projection F F' hK hL hd he i))

theorem matchedCorner_conjugation (i : I) (M : Mat (d i)) :
    matchedCorner F F' hK hL hd he i M=
      Matrix.reindexAlgEquiv C C (finCongr (matchedSize F F' hK hL hd he i))
        ((chosenS F F' hK hL hd he i : Mat (d i))*M*
          star (chosenS F F' hK hL hd he i : Mat (d i))) := by
  have h := congrArg (fun T : Mat (d i) ≃⋆ₐ[C] Mat (d i) => T M)
    (chosenS_spec F F' hK hL hd he i)
  have h' := congrArg
    (Matrix.reindexAlgEquiv C C (finCongr (matchedSize F F' hK hL hd he i))) h
  change Matrix.reindexAlgEquiv C C (finCongr (matchedSize F F' hK hL hd he i))
      (Matrix.reindexAlgEquiv C C (finCongr (matchedSize F F' hK hL hd he i)).symm
        (matchedCorner F F' hK hL hd he i M)) = _ at h'
  simpa only [AlgEquiv.apply_symm_apply,Unitary.conjStarAlgAut_apply] using h'

def factorUnitary (i : I) :
    EuclideanSpace C (Fin (d i)) ≃ₗᵢ[C]
      EuclideanSpace C (Fin (e (matching F F' hK hL hd he i))) :=
  (matrixUnitary (d i) (chosenS F F' hK hL hd he i)).trans
    (sizeReindex (matchedSize F F' hK hL hd he i))

theorem factorUnitary_intertwines (i : I) (M : Mat (d i))
    (x : EuclideanSpace C (Fin (d i))) :
    factorUnitary F F' hK hL hd he i (Matrix.toEuclideanLin M x)=
      Matrix.toEuclideanLin (matchedCorner F F' hK hL hd he i M)
        (factorUnitary F F' hK hL hd he i x) := by
  let U := chosenS F F' hK hL hd he i
  rw [matchedCorner_conjugation]
  change sizeReindex (matchedSize F F' hK hL hd he i)
    (matrixUnitary (d i) U (Matrix.toEuclideanLin M x)) =
      Matrix.toEuclideanLin
        (Matrix.reindexAlgEquiv C C (finCongr (matchedSize F F' hK hL hd he i))
          ((U : Mat (d i))*M*star (U : Mat (d i))))
        (sizeReindex (matchedSize F F' hK hL hd he i) (matrixUnitary (d i) U x))
  rw [← sizeReindex_action]
  congr 1
  change UnitaryFactorAutomorphism.action (U : Mat (d i))
      (UnitaryFactorAutomorphism.action M x)=
    UnitaryFactorAutomorphism.action ((U : Mat (d i))*M*star (U : Mat (d i)))
      (UnitaryFactorAutomorphism.action (U : Mat (d i)) x)
  rw [← UnitaryFactorAutomorphism.action_mul,← UnitaryFactorAutomorphism.action_mul]
  have hU := (Unitary.mem_iff.mp U.property).1
  have hm : (U : Mat (d i))*M=((U : Mat (d i))*M*star (U : Mat (d i)))*(U : Mat (d i)) := by
    simp only [Matrix.mul_assoc,hU,Matrix.mul_one]
  exact congrArg (fun N : Mat (d i) => UnitaryFactorAutomorphism.action N x) hm

def baseMultiplicity (i : I) : K i ≃ₗᵢ[C] L (matching F F' hK hL hd he i) :=
  F.multiplicityUnitary hK F' hL hd i _ (matching_projection F F' hK hL hd he i)

def baseChange : Carrier d K ≃ₗᵢ[C] Carrier e L :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    rowUnitary (factorUnitary F F' hK hL hd he i) (baseMultiplicity F F' hK hL hd he i))).trans
    (dependentReindex (Rows e L) (matching F F' hK hL hd he))

theorem baseChange_at (x : Carrier d K) (i : I) :
    baseChange F F' hK hL hd he x (matching F F' hK hL hd he i)=
      rowUnitary (factorUnitary F F' hK hL hd he i)
        (baseMultiplicity F F' hK hL hd he i) (x i) := by
  rw [baseChange,LinearIsometryEquiv.trans_apply,dependentReindex_at]
  rfl

theorem baseChange_intertwines (a : A) (x : Carrier d K) :
    baseChange F F' hK hL hd he (leftBlock d K (F.readout a) x)=
      leftBlock e L (F'.readout a) (baseChange F F' hK hL hd he x) := by
  ext j r
  obtain ⟨i,rfl⟩ := (matching F F' hK hL hd he).surjective j
  rw [baseChange_at]
  have hc := corner_all_original (F.starReadout hK) (F'.starReadout hL) i _
    (matching_projection F F' hK hL hd he i) a
  change matchedCorner F F' hK hL hd he i (F.readout a i) =
    F'.readout a (matching F F' hK hL hd he i) at hc
  have h := rowUnitary_intertwines (factorUnitary F F' hK hL hd he i)
    (baseMultiplicity F F' hK hL hd he i) (F.readout a i) (F'.readout a _)
    (by intro y; rw [← hc]; exact factorUnitary_intertwines F F' hK hL hd he i _ y) (x i)
  change rowUnitary (factorUnitary F F' hK hL hd he i)
      (baseMultiplicity F F' hK hL hd he i)
      (rowAction (F.readout a i) (x i)) r =
    ∑ s, F'.readout a (matching F F' hK hL hd he i) r s •
      baseChange F F' hK hL hd he x (matching F F' hK hL hd he i) s
  rw [baseChange_at]
  exact congrArg (fun z => z r) h

/-- The residual is formed from the ACTUAL existing coordinate change. -/
def residual : Carrier d K ≃ₗᵢ[C] Carrier d K :=
  (F.actualChange F').trans (baseChange F F' hK hL hd he).symm

theorem residual_commutes : CommutesLeft d K
    (residual F F' hK hL hd he).toLinearEquiv.toLinearMap := by
  intro M
  apply LinearMap.ext
  intro x
  let a : A := F.readout.symm M
  have hC := F.actualChange_intertwines F' a x
  have hB := baseChange_intertwines F F' hK hL hd he a
    (residual F F' hK hL hd he x)
  have hBR (z : Carrier d K) :
      baseChange F F' hK hL hd he (residual F F' hK hL hd he z) =
        F.actualChange F' z := by
    change baseChange F F' hK hL hd he
      ((baseChange F F' hK hL hd he).symm (F.actualChange F' z)) = _
    exact (baseChange F F' hK hL hd he).apply_symm_apply _
  rw [hBR] at hB
  apply (baseChange F F' hK hL hd he).injective
  change baseChange F F' hK hL hd he
      (residual F F' hK hL hd he (leftBlock d K M x)) =
    baseChange F F' hK hL hd he
      (leftBlock d K M (residual F F' hK hL hd he x))
  rw [hBR]
  simpa only [a,F.readout.apply_symm_apply] using hC.trans hB.symm

def extractedR (i : I) : Module.End C (K i) :=
  extracted d K (fun i => ⟨0,hd i⟩)
    (residual F F' hK hL hd he).toLinearEquiv.toLinearMap i

theorem residual_right : (residual F F' hK hL hd he).toLinearEquiv.toLinearMap=
    rightBlock d K (extractedR F F' hK hL hd he) :=
  equals_extracted_right d K (fun i => ⟨0,hd i⟩) _
    (residual_commutes F F' hK hL hd he)

theorem extractedR_unique (B : ∀ i, Module.End C (K i))
    (hB : (residual F F' hK hL hd he).toLinearEquiv.toLinearMap=rightBlock d K B) :
    B=extractedR F F' hK hL hd he :=
  rightBlock_injective d K (fun i => ⟨0,hd i⟩)
    (hB.symm.trans (residual_right F F' hK hL hd he))

/-- The same residual transported through the SAME first frame, providing
the actual original-carrier commutation before coordinate extraction. -/
def originalResidual : Module.End C (StarReducibility.Space H) :=
  F.frame.toLinearEquiv.conj (residual F F' hK hL hd he).toLinearEquiv.toLinearMap

theorem originalResidual_commutes (a : A) :
    originalResidual F F' hK hL hd he * StarReducibility.representation A a=
      StarReducibility.representation A a * originalResidual F F' hK hL hd he := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := F.frame.surjective x
  have h := congrArg (fun T : Module.End C (Carrier d K) => T z)
    (residual_commutes F F' hK hL hd he (F.readout a))
  change F.frame (residual F F' hK hL hd he
      (F.frame.symm (StarReducibility.representation A a (F.frame z))))=
    StarReducibility.representation A a
      (F.frame (residual F F' hK hL hd he (F.frame.symm (F.frame z))))
  rw [F.intertwines,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,F.intertwines]
  exact congrArg F.frame h

theorem embed_inner (i : I) (r : Fin (d i)) (k l : K i) :
    inner C (embed d K i r k) (embed d K i r l)=inner C k l := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · rw [embed_outer_same,embed_outer_same,PiLp.inner_apply,Finset.sum_eq_single r]
    · simp [singleLp]
    · intro s _ hsr
      simp [singleLp,Pi.single_eq_of_ne hsr]
    · simp
  · intro j _ hji
    rw [embed_outer_ne d K i j hji,embed_outer_ne d K i j hji]
    simp
  · simp

theorem extractedR_inner (i : I) (k l : K i) :
    inner C (extractedR F F' hK hL hd he i k) (extractedR F F' hK hL hd he i l)=
      inner C k l := by
  have hf (k : K i) : residual F F' hK hL hd he (embed d K i ⟨0,hd i⟩ k)=
      embed d K i ⟨0,hd i⟩ (extractedR F F' hK hL hd he i k) := by
    have h := congrArg (fun T : Module.End C (Carrier d K) => T (embed d K i ⟨0,hd i⟩ k))
      (residual_right F F' hK hL hd he)
    exact h.trans (rightBlock_embed d K _ i _ k)
  have h := (residual F F' hK hL hd he).inner_map_map
    (embed d K i ⟨0,hd i⟩ k) (embed d K i ⟨0,hd i⟩ l)
  rw [hf,hf,embed_inner,embed_inner] at h
  exact h

/-- Onto is established by finite-dimensional injective=>surjective. -/
def residualMultiplicity (i : I) : K i ≃ₗᵢ[C] K i := by
  let R := extractedR F F' hK hL hd he i
  have hi := (R.isometryOfInner (extractedR_inner F F' hK hL hd he i)).injective
  have hs : Function.Surjective R := LinearMap.surjective_of_injective hi
  exact (LinearEquiv.ofBijective R ⟨hi,hs⟩).isometryOfInner
    (extractedR_inner F F' hK hL hd he i)

/-- Actual coordinate change, not merely existence of a commuting unitary. -/
theorem actualChange_factorization (x : Carrier d K) :
    F.actualChange F' x=baseChange F F' hK hL hd he
      (rightBlock d K (fun i => (residualMultiplicity F F' hK hL hd he i).toLinearEquiv.toLinearMap) x) := by
  have h := congrArg (fun T : Module.End C (Carrier d K) => T x)
    (residual_right F F' hK hL hd he)
  change residual F F' hK hL hd he x =
    rightBlock d K (extractedR F F' hK hL hd he) x at h
  change F.actualChange F' x =
    baseChange F F' hK hL hd he (rightBlock d K (extractedR F F' hK hL hd he) x)
  calc
    F.actualChange F' x =
        baseChange F F' hK hL hd he (residual F F' hK hL hd he x) := by
      change F.actualChange F' x = baseChange F F' hK hL hd he
        ((baseChange F F' hK hL hd he).symm (F.actualChange F' x))
      exact ((baseChange F F' hK hL hd he).apply_symm_apply _).symm
    _ = _ := congrArg (baseChange F F' hK hL hd he) h

def finalMultiplicity (i : I) : K i ≃ₗᵢ[C] L (matching F F' hK hL hd he i) :=
  (residualMultiplicity F F' hK hL hd he i).trans (baseMultiplicity F F' hK hL hd he i)

set_option maxRecDepth 4096 in
/-- Literal permutation and tensor factorization of the EXISTING C. -/
theorem actualChange_tensor_formula (x : Carrier d K) (i : I) :
    F.actualChange F' x (matching F F' hK hL hd he i)=
      HilbertTensorPi.tensorPiUnitary (Fin (e (matching F F' hK hL hd he i)))
        (L (matching F F' hK hL hd he i))
        (TensorProduct.congrIsometry (factorUnitary F F' hK hL hd he i)
          (finalMultiplicity F F' hK hL hd he i)
          ((HilbertTensorPi.tensorPiUnitary (Fin (d i)) (K i)).symm (x i))) := by
  rw [actualChange_factorization,baseChange_at]
  have h := rowUnitary_comp_right (factorUnitary F F' hK hL hd he i)
    (residualMultiplicity F F' hK hL hd he i) (baseMultiplicity F F' hK hL hd he i) (x i)
  change rowUnitary (factorUnitary F F' hK hL hd he i)
      (baseMultiplicity F F' hK hL hd he i)
      (WithLp.toLp 2 (fun r => residualMultiplicity F F' hK hL hd he i (x i r))) =
    rowUnitary (factorUnitary F F' hK hL hd he i)
      (finalMultiplicity F F' hK hL hd he i) (x i)
  exact h

/-- BOTH given frames remain in the statement, and every complete vector is
covered. Expanding baseChange gives permutation (S_i tensor V0_i R_i). -/
theorem actual_original_frame_return (x : StarReducibility.Space H) :
    F'.frame.symm x=baseChange F F' hK hL hd he
      (rightBlock d K (fun i => (residualMultiplicity F F' hK hL hd he i).toLinearEquiv.toLinearMap)
        (F.frame.symm x)) := by
  have h := actualChange_factorization F F' hK hL hd he (F.frame.symm x)
  simpa [FullForm.actualChange,LinearIsometryEquiv.trans_apply] using h

end Comparison
end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

/-! P1158 continuation of P1150, SOURCE ONLY. ANY valid concrete owning matrix normal form can
enter the arbitrary comparison, not only P1148's selected first output. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace ENNReal
namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
open PiLpBlockCommutant HilbertBlockCoordinates

universe u v w
def rectangularUnitary {P : Type u} {Q : Type v} [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q] (U : Matrix P Q C)
    (hleft : Uᴴ*U=1) (hright : U*Uᴴ=1) :
    EuclideanSpace C Q ≃ₗᵢ[C] EuclideanSpace C P := by
  let f := Matrix.toEuclideanLin U
  let g := Matrix.toEuclideanLin Uᴴ
  have hleft_apply (x : EuclideanSpace C Q) :
      Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U x) = x := by
    calc
      Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U x) =
          Matrix.toEuclideanLin (Uᴴ * U) x :=
        (congrArg (fun T : Module.End C (EuclideanSpace C Q) => T x)
          (Matrix.toLpLin_mul_same (2 : ℝ≥0∞) Uᴴ U)).symm
      _ = x := by rw [hleft,Matrix.toLpLin_one]; rfl
  have hright_apply (x : EuclideanSpace C P) :
      Matrix.toEuclideanLin U (Matrix.toEuclideanLin Uᴴ x) = x := by
    calc
      Matrix.toEuclideanLin U (Matrix.toEuclideanLin Uᴴ x) =
          Matrix.toEuclideanLin (U * Uᴴ) x :=
        (congrArg (fun T : Module.End C (EuclideanSpace C P) => T x)
          (Matrix.toLpLin_mul_same (2 : ℝ≥0∞) U Uᴴ)).symm
      _ = x := by rw [hright,Matrix.toLpLin_one]; rfl
  let E : EuclideanSpace C Q ≃ₗ[C] EuclideanSpace C P :=
    { toFun := f
      invFun := g
      left_inv := hleft_apply
      right_inv := hright_apply
      map_add' := f.map_add
      map_smul' := f.map_smul }
  exact E.isometryOfInner (by
    intro x y
    change inner C (f x) (f y)=inner C x y
    rw [← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner C x (Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U y)) = inner C x y
    rw [hleft_apply])

theorem flatten_leftBlock {I : Type v} [Fintype I] [DecidableEq I]
    (d m : I → ℕ) (M : Product d)
    (x : Carrier d (fun i => EuclideanSpace C (Fin (m i)))) :
    flattenUnitary d m (leftBlock d (fun i => EuclideanSpace C (Fin (m i))) M x)=
      Matrix.toEuclideanLin (NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) M)
        (flattenUnitary d m x) := by
  ext ⟨i,r,t⟩
  rw [normalForm_left_action]
  simp [flatten_apply,leftBlock,Finset.sum_apply]

def matrixFullForm {H : Type u} [Fintype H] [DecidableEq H]
    (A : StarSubalgebra C (Matrix H H C))
    {I : Type v} [Fintype I] [DecidableEq I] (d m : I → ℕ)
    (Q : A ≃ₐ[C] Product d) (U : Matrix H (BlockCarrier d m) C)
    (hleft : Uᴴ*U=1) (hright : U*Uᴴ=1)
    (hcompress : ∀ a : A, Uᴴ*(a : Matrix H H C)*U=
      NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) (Q a)) :
    FullForm A d (fun i => EuclideanSpace C (Fin (m i))) where
  readout := Q
  frame := (flattenUnitary d m).trans (rectangularUnitary U hleft hright)
  intertwines a x := by
    have hmat : (a : Matrix H H C)*U=U*
        NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) (Q a) := by
      calc
        (a : Matrix H H C)*U=(U*Uᴴ)*(a : Matrix H H C)*U := by rw [hright,Matrix.one_mul]
        _ = U*(Uᴴ*(a : Matrix H H C)*U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcompress]
    change Matrix.toEuclideanLin (a : Matrix H H C)
      (Matrix.toEuclideanLin U (flattenUnitary d m x))=
      Matrix.toEuclideanLin U (flattenUnitary d m (leftBlock d _ (Q a) x))
    rw [flatten_leftBlock]
    have hlin := congrArg
      (fun M : Matrix H (BlockCarrier d m) C =>
        Matrix.toEuclideanLin M (flattenUnitary d m x)) hmat
    simpa only [Matrix.toLpLin_mul_same,LinearMap.comp_apply] using hlin

end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

/-! P1158 continuation of P1150, SOURCE ONLY. The second matrix normal form may be given ONLY
by its rectangular unitary and exact owning star-algebra image. Its full Q
is CONSTRUCTED here, not an additional comparison premise or chosen oracle. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace ENNReal
namespace SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
open HilbertBlockCoordinates

universe u v w
variable {H : Type u} [Fintype H] [DecidableEq H]
variable {I : Type v} [Fintype I] [DecidableEq I] (d m : I → ℕ)
variable (U : Matrix H (BlockCarrier d m) C) (hleft : Uᴴ*U=1) (hright : U*Uᴴ=1)

def imageAmbient : Matrix H H C ≃ₐ[C] Matrix (BlockCarrier d m) (BlockCarrier d m) C :=
  ((Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).trans
    ((rectangularUnitary U hleft hright).toLinearEquiv.symm.conjAlgEquiv C)).trans
      (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).symm

theorem imageAmbient_apply (X : Matrix H H C) :
    imageAmbient d m U hleft hright X=Uᴴ*X*U := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)
    ((Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)).symm
      ((rectangularUnitary U hleft hright).toLinearEquiv.symm.conjAlgEquiv C
        (Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞) X)))=_
  rw [AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin X (Matrix.toEuclideanLin U x))=_
  simp only [Matrix.toLpLin_mul_same,LinearMap.comp_apply]

theorem imageAmbient_star (X : Matrix H H C) :
    imageAmbient d m U hleft hright (star X)=star (imageAmbient d m U hleft hright X) := by
  rw [imageAmbient_apply,imageAmbient_apply]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

def imageAmbientStar : Matrix H H C ≃⋆ₐ[C]
    Matrix (BlockCarrier d m) (BlockCarrier d m) C :=
  StarAlgEquiv.ofAlgEquiv (imageAmbient d m U hleft hright)
    (imageAmbient_star d m U hleft hright)

variable (A : StarSubalgebra C (Matrix H H C))
variable (himage : A.map (StarAlgHomClass.toStarAlgHom (imageAmbientStar d m U hleft hright))=
  NormalForm.leftStarAlgebra (fun i => Fin (d i)) (fun i => Fin (m i)))

include himage in
theorem image_factor_exists (a : A) : ∃ M : Product d,
    NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) M=
      imageAmbient d m U hleft hright (a : Matrix H H C) := by
  have hmem : imageAmbient d m U hleft hright (a : Matrix H H C) ∈
      A.map (StarAlgHomClass.toStarAlgHom (imageAmbientStar d m U hleft hright)) := by
    exact ⟨a,a.property,rfl⟩
  rw [himage] at hmem
  exact hmem

def imageFactor (a : A) : Product d :=
  Classical.choose (image_factor_exists d m U hleft hright A himage a)

theorem imageFactor_spec (a : A) :
    NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i))
      (imageFactor d m U hleft hright A himage a)=
      imageAmbient d m U hleft hright (a : Matrix H H C) :=
  Classical.choose_spec (image_factor_exists d m U hleft hright A himage a)

section Occupied
variable [∀ i, Nonempty (Fin (m i))]

/-- Full complex algebra laws are derived by faithful leftHom, not readout fields. -/
def imageFactorHom : A →ₐ[C] Product d where
  toFun := imageFactor d m U hleft hright A himage
  map_zero' := by
    apply NormalForm.leftHom_injective (fun i => Fin (d i)) (fun i => Fin (m i))
    rw [imageFactor_spec,map_zero]
    simp
  map_one' := by
    apply NormalForm.leftHom_injective (fun i => Fin (d i)) (fun i => Fin (m i))
    rw [imageFactor_spec,map_one]
    simp
  map_add' a b := by
    apply NormalForm.leftHom_injective (fun i => Fin (d i)) (fun i => Fin (m i))
    rw [map_add,imageFactor_spec,imageFactor_spec,imageFactor_spec]
    exact map_add (imageAmbient d m U hleft hright) _ _
  map_mul' a b := by
    apply NormalForm.leftHom_injective (fun i => Fin (d i)) (fun i => Fin (m i))
    rw [map_mul,imageFactor_spec,imageFactor_spec,imageFactor_spec]
    exact map_mul (imageAmbient d m U hleft hright) _ _
  commutes' c := by
    apply NormalForm.leftHom_injective (fun i => Fin (d i)) (fun i => Fin (m i))
    rw [imageFactor_spec,(NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i))).commutes]
    exact (imageAmbient d m U hleft hright).commutes c

theorem imageFactor_injective : Function.Injective (imageFactorHom d m U hleft hright A himage) := by
  intro a b h
  apply Subtype.ext
  apply (imageAmbient d m U hleft hright).injective
  change imageFactor d m U hleft hright A himage a =
    imageFactor d m U hleft hright A himage b at h
  have hh := congrArg
    (NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i))) h
  rw [imageFactor_spec,imageFactor_spec] at hh
  exact hh

theorem imageFactor_surjective : Function.Surjective (imageFactorHom d m U hleft hright A himage) := by
  intro M
  have hm : NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i)) M ∈
      NormalForm.leftStarAlgebra (fun i => Fin (d i)) (fun i => Fin (m i)) := ⟨M,rfl⟩
  rw [← himage] at hm
  obtain ⟨a,ha,he⟩ := hm
  refine ⟨⟨a,ha⟩,?_⟩
  apply NormalForm.leftHom_injective (fun i => Fin (d i)) (fun i => Fin (m i))
  change NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i))
    (imageFactor d m U hleft hright A himage ⟨a,ha⟩)=_
  rw [imageFactor_spec]
  exact he

/-- The absent full Q is supplied by an actual bijective derived AlgHom. -/
def imageReadout : A ≃ₐ[C] Product d :=
  AlgEquiv.ofBijective (imageFactorHom d m U hleft hright A himage)
    ⟨imageFactor_injective d m U hleft hright A himage,
      imageFactor_surjective d m U hleft hright A himage⟩

theorem imageReadout_compression (a : A) :
    Uᴴ*(a : Matrix H H C)*U=
      NormalForm.leftHom (fun i => Fin (d i)) (fun i => Fin (m i))
        (imageReadout d m U hleft hright A himage a) := by
  rw [← imageAmbient_apply]
  exact (imageFactor_spec d m U hleft hright A himage a).symm

/-- No Q, star law, action or uniqueness conclusion is supplied. -/
def imageFullForm : FullForm A d (fun i => EuclideanSpace C (Fin (m i))) :=
  matrixFullForm A d m (imageReadout d m U hleft hright A himage) U hleft hright
    (imageReadout_compression d m U hleft hright A himage)

end Occupied

def positiveImageFullForm (hm : ∀ i, 0 < m i) :
    FullForm A d (fun i => EuclideanSpace C (Fin (m i))) := by
  letI : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0,hm i⟩⟩
  exact imageFullForm d m U hleft hright A himage

/-- Occupancy is constructed from the actual positive Euclidean coordinate,
without assuming any chosen nonzero vector in the comparison interface. -/
theorem positiveEuclidean_nonzero (hm : ∀ i, 0 < m i) :
    ∀ i, ∃ k : EuclideanSpace C (Fin (m i)), k ≠ 0 := by
  intro i
  let o : Fin (m i) := ⟨0,hm i⟩
  refine ⟨WithLp.toLp 2 (Pi.single o 1),?_⟩
  intro h
  have he := congrArg (fun k : EuclideanSpace C (Fin (m i)) => k o) h
  simpa [o] using he

/-- This is the actual inverse of the given rectangular matrix frame. -/
theorem positiveImageFullForm_symm_apply (hm : ∀ i, 0 < m i)
    (x : StarReducibility.Space H) :
    (positiveImageFullForm d m U hleft hright A himage hm).frame.symm x=
      (flattenUnitary d m).symm (Matrix.toEuclideanLin Uᴴ x) := rfl

/-- Even for image-only input, the full readout star law is a consequence of
the genuine unitary action and occupied left faithfulness, not a premise. -/
theorem positiveImageFullForm_readout_star (hm : ∀ i, 0 < m i) (a : A) :
    (positiveImageFullForm d m U hleft hright A himage hm).readout (star a)=
      star ((positiveImageFullForm d m U hleft hright A himage hm).readout a) :=
  FullForm.readout_star _ (positiveEuclidean_nonzero m hm) a

section TwoImageForms
variable {J : Type w} [Fintype J] [DecidableEq J] (e n : J → ℕ)
variable (U' : Matrix H (BlockCarrier e n) C)
variable (hleft' : U'ᴴ*U'=1) (hright' : U'*U'ᴴ=1)
variable (himage' : A.map
    (StarAlgHomClass.toStarAlgHom (imageAmbientStar e n U' hleft' hright'))=
      NormalForm.leftStarAlgebra (fun j => Fin (e j)) (fun j => Fin (n j)))
variable (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
variable (he : ∀ j, 0 < e j) (hn : ∀ j, 0 < n j)

local notation "F₁" => positiveImageFullForm d m U hleft hright A himage hm
local notation "F₂" => positiveImageFullForm e n U' hleft' hright' A himage' hn
local notation "hK" => positiveEuclidean_nonzero m hm
local notation "hL" => positiveEuclidean_nonzero n hn

include hleft hright himage hleft' hright' himage' hd hm he hn in
/-- TWO arbitrary concrete owning matrix normal forms. The only form data
are positive dimensions, both rectangular unitary composites, and exact
owning image. Q, its star law, action, matching and factorization are ALL
constructed. The returned equation concerns every ORIGINAL H-vector and
the ACTUAL given U/U', retaining the genuine tensor factors. -/
theorem image_only_comparison :
    ∃ (σ : I ≃ J)
      (S : ∀ i, EuclideanSpace C (Fin (d i)) ≃ₗᵢ[C]
        EuclideanSpace C (Fin (e (σ i))))
      (V : ∀ i, EuclideanSpace C (Fin (m i)) ≃ₗᵢ[C]
        EuclideanSpace C (Fin (n (σ i)))),
      (∀ i, d i=e (σ i) ∧ m i=n (σ i)) ∧
      ∀ (x : StarReducibility.Space H) (i : I),
        (flattenUnitary e n).symm (Matrix.toEuclideanLin U'ᴴ x) (σ i)=
          HilbertTensorPi.tensorPiUnitary (Fin (e (σ i)))
            (EuclideanSpace C (Fin (n (σ i))))
            (TensorProduct.congrIsometry (S i) (V i)
              ((HilbertTensorPi.tensorPiUnitary (Fin (d i))
                (EuclideanSpace C (Fin (m i)))).symm
                  ((flattenUnitary d m).symm (Matrix.toEuclideanLin Uᴴ x) i))) := by
  refine ⟨matching F₁ F₂ hK hL hd he,
    factorUnitary F₁ F₂ hK hL hd he,
    finalMultiplicity F₁ F₂ hK hL hd he,?_,?_⟩
  · intro i
    have hp := matched_pairs F₁ F₂ hK hL hd he i
    simpa only [finrank_euclideanSpace,Fintype.card_fin] using hp
  · intro x i
    have h := actualChange_tensor_formula F₁ F₂ hK hL hd he ((F₁).frame.symm x) i
    simp only [FullForm.actualChange,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] at h
    simpa only [positiveImageFullForm_symm_apply] using h

include hleft hright himage hleft' hright' himage' hd hm he hn in
/-- Uniqueness is intrinsic to the SAME original sector projections, for
these image-only inputs as well. Implementers may still absorb scalar phases. -/
theorem image_only_matching_unique (τ : I ≃ J)
    (hτ : ∀ i, (F₁).projection hK i=(F₂).projection hL (τ i)) :
    τ=matching F₁ F₂ hK hL hd he :=
  matching_unique F₁ F₂ hK hL hd he τ hτ

end TwoImageForms

end SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness
namespace SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant
#check Rows
#print axioms Rows
#check Carrier
#print axioms Carrier
#check singleLp
#print axioms singleLp
#check embed
#print axioms embed
#check coordinate
#print axioms coordinate
#check embed_outer_same
#print axioms embed_outer_same
#check embed_outer_ne
#print axioms embed_outer_ne
#check coordinate_apply
#print axioms coordinate_apply
#check coordinate_embed
#print axioms coordinate_embed
#check leftBlock
#print axioms leftBlock
#check rightBlock
#print axioms rightBlock
#check unitBlock
#print axioms unitBlock
#check leftBlock_unit
#print axioms leftBlock_unit
#check selector
#print axioms selector
#check selector_same
#print axioms selector_same
#check selector_ne
#print axioms selector_ne
#check selector_embed
#print axioms selector_embed
#check CommutesLeft
#print axioms CommutesLeft
#check no_cross_sector
#print axioms no_cross_sector
#check extracted
#print axioms extracted
#check coordinate_extracted
#print axioms coordinate_extracted
#check equals_extracted_right
#print axioms equals_extracted_right
#check rightBlock_commutes
#print axioms rightBlock_commutes
#check commutant_iff
#print axioms commutant_iff
#check rightBlock_fiber
#print axioms rightBlock_fiber
#check rightBlock_embed
#print axioms rightBlock_embed
#check extracted_rightBlock
#print axioms extracted_rightBlock
#check rightBlock_injective
#print axioms rightBlock_injective
#check leftBlock_fiber
#print axioms leftBlock_fiber
#check scalarBlock
#print axioms scalarBlock
#check scalarBlock_left
#print axioms scalarBlock_left
#check center_operator_iff
#print axioms center_operator_iff
#check scalar_eq_of_smul_eq
#print axioms scalar_eq_of_smul_eq
#check leftBlock_injective
#print axioms leftBlock_injective
#check center_left_iff
#print axioms center_left_iff
#check scalarBlock_injective
#print axioms scalarBlock_injective
end SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant
namespace SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates
#check BlockCarrier
#print axioms BlockCarrier
#check Nested
#print axioms Nested
#check flattenLinear
#print axioms flattenLinear
#check flatten_inner
#print axioms flatten_inner
#check flattenUnitary
#print axioms flattenUnitary
#check flatten_apply
#print axioms flatten_apply
#check flatten_symm_apply
#print axioms flatten_symm_apply
#check flatten_left_inverse
#print axioms flatten_left_inverse
#check flatten_right_inverse
#print axioms flatten_right_inverse
#check normalForm_left_action
#print axioms normalForm_left_action
#check normalForm_right_action
#print axioms normalForm_right_action
end SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates

/- P1158 continuation of P1150: REQUEST ONLY. Not executed or runtime authorization.
Root controls isolated exact-byte materialization of this entire SOURCE stack.
122 explicit declarations plus generated exports require actual full types
and complete transitive axiom/dependency review before any promotion. -/
set_option pp.all true
set_option pp.proofs true
set_option pp.universes true
open SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

#print prefix SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness

#check C
#print axioms C
#check Mat
#print axioms Mat
#check Product
#print axioms Product
#check selector
#print axioms selector
#check Central
#print axioms Central
#check selector_central
#print axioms selector_central
#check selector_idempotent
#print axioms selector_idempotent
#check selector_nonzero
#print axioms selector_nonzero
#check selector_injective
#print axioms selector_injective
#check central_component_scalar
#print axioms central_component_scalar
#check central_idempotent_component
#print axioms central_idempotent_component
#check central_supported_eq_selector
#print axioms central_supported_eq_selector
#check central_map
#print axioms central_map
#check selector_image_exists
#print axioms selector_image_exists
#check sectorMatch
#print axioms sectorMatch
#check sectorMatch_spec
#print axioms sectorMatch_spec
#check sectorPermutation
#print axioms sectorPermutation
#check sectorPermutation_spec
#print axioms sectorPermutation_spec
#check sector
#print axioms sector
#check lift
#print axioms lift
#check lift_readout
#print axioms lift_readout
#check lift_reconstruct
#print axioms lift_reconstruct
#check lift_supported
#print axioms lift_supported
#check lift_add
#print axioms lift_add
#check lift_mul
#print axioms lift_mul
#check lift_smul
#print axioms lift_smul
#check lift_star
#print axioms lift_star
#check matched_sector
#print axioms matched_sector
#check cornerEquiv
#print axioms cornerEquiv
#check cornerEquiv_one
#print axioms cornerEquiv_one
#check corner_all_original
#print axioms corner_all_original
#check factor_dimension_eq
#print axioms factor_dimension_eq
#check equalSizeAutomorphism
#print axioms equalSizeAutomorphism
#check corner_unitary_implementer
#print axioms corner_unitary_implementer

#check FullForm
#print axioms FullForm
#check TensorCarrier
#print axioms TensorCarrier
#check tensorCoordinates
#print axioms tensorCoordinates
#check tensorBlock
#print axioms tensorBlock
#check tensorCoordinates_action
#print axioms tensorCoordinates_action
#check fullFormOfTensor
#print axioms fullFormOfTensor
#check leftBlock_star_inner
#print axioms leftBlock_star_inner
#check FullForm.readout_star
#print axioms FullForm.readout_star
#check FullForm.starReadout
#print axioms FullForm.starReadout
#check fixedRange
#print axioms fixedRange
#check rows_finrank
#print axioms rows_finrank
#check FullForm.projection
#print axioms FullForm.projection
#check FullForm.projection_idempotent
#print axioms FullForm.projection_idempotent
#check FullForm.projection_star
#print axioms FullForm.projection_star
#check fixedRange_eq_range
#print axioms fixedRange_eq_range
#check FullForm.projection_range
#print axioms FullForm.projection_range
#check FullForm.projection_action
#print axioms FullForm.projection_action
#check FullForm.selector_outer
#print axioms FullForm.selector_outer
#check FullForm.rangeEquiv
#print axioms FullForm.rangeEquiv
#check FullForm.range_finrank
#print axioms FullForm.range_finrank
#check FullForm.actualChange
#print axioms FullForm.actualChange
#check FullForm.actualChange_intertwines
#print axioms FullForm.actualChange_intertwines
#check FullForm.multiplicity_finrank_eq
#print axioms FullForm.multiplicity_finrank_eq
#check FullForm.multiplicityUnitary
#print axioms FullForm.multiplicityUnitary

#check matrixUnitary
#print axioms matrixUnitary
#check sizeReindex
#print axioms sizeReindex
#check sizeReindex_action
#print axioms sizeReindex_action
#check dependentReindex
#print axioms dependentReindex
#check dependentReindex_at
#print axioms dependentReindex_at
#check rowAction
#print axioms rowAction
#check tensorPi_rowAction
#print axioms tensorPi_rowAction
#check rowUnitary
#print axioms rowUnitary
#check rowUnitary_tmul
#print axioms rowUnitary_tmul
#check rowUnitary_intertwines
#print axioms rowUnitary_intertwines
#check tensorPi_right
#print axioms tensorPi_right
#check rowUnitary_comp_right
#print axioms rowUnitary_comp_right
#check matching
#print axioms matching
#check matching_projection
#print axioms matching_projection
#check projection_injective
#print axioms projection_injective
#check matching_unique
#print axioms matching_unique
#check matchedSize
#print axioms matchedSize
#check matched_pairs
#print axioms matched_pairs
#check matchedCorner
#print axioms matchedCorner
#check chosenS
#print axioms chosenS
#check chosenS_spec
#print axioms chosenS_spec
#check matchedCorner_conjugation
#print axioms matchedCorner_conjugation
#check factorUnitary
#print axioms factorUnitary
#check factorUnitary_intertwines
#print axioms factorUnitary_intertwines
#check baseMultiplicity
#print axioms baseMultiplicity
#check baseChange
#print axioms baseChange
#check baseChange_at
#print axioms baseChange_at
#check baseChange_intertwines
#print axioms baseChange_intertwines
#check residual
#print axioms residual
#check residual_commutes
#print axioms residual_commutes
#check extractedR
#print axioms extractedR
#check residual_right
#print axioms residual_right
#check extractedR_unique
#print axioms extractedR_unique
#check originalResidual
#print axioms originalResidual
#check originalResidual_commutes
#print axioms originalResidual_commutes
#check embed_inner
#print axioms embed_inner
#check extractedR_inner
#print axioms extractedR_inner
#check residualMultiplicity
#print axioms residualMultiplicity
#check actualChange_factorization
#print axioms actualChange_factorization
#check finalMultiplicity
#print axioms finalMultiplicity
#check actualChange_tensor_formula
#print axioms actualChange_tensor_formula
#check actual_original_frame_return
#print axioms actual_original_frame_return

#check rectangularUnitary
#print axioms rectangularUnitary
#check flatten_leftBlock
#print axioms flatten_leftBlock
#check matrixFullForm
#print axioms matrixFullForm

#check imageAmbient
#print axioms imageAmbient
#check imageAmbient_apply
#print axioms imageAmbient_apply
#check imageAmbient_star
#print axioms imageAmbient_star
#check imageAmbientStar
#print axioms imageAmbientStar
#check image_factor_exists
#print axioms image_factor_exists
#check imageFactor
#print axioms imageFactor
#check imageFactor_spec
#print axioms imageFactor_spec
#check imageFactorHom
#print axioms imageFactorHom
#check imageFactor_injective
#print axioms imageFactor_injective
#check imageFactor_surjective
#print axioms imageFactor_surjective
#check imageReadout
#print axioms imageReadout
#check imageReadout_compression
#print axioms imageReadout_compression
#check imageFullForm
#print axioms imageFullForm
#check positiveImageFullForm
#print axioms positiveImageFullForm
#check positiveEuclidean_nonzero
#print axioms positiveEuclidean_nonzero
#check positiveImageFullForm_symm_apply
#print axioms positiveImageFullForm_symm_apply
#check positiveImageFullForm_readout_star
#print axioms positiveImageFullForm_readout_star
#check image_only_comparison
#print axioms image_only_comparison
#check image_only_matching_unique
#print axioms image_only_matching_unique

-- Known structure-generated declarations; Root must register ALL others too.
#check FullForm.mk
#print axioms FullForm.mk
#check FullForm.readout
#print axioms FullForm.readout
#check FullForm.frame
#print axioms FullForm.frame
#check FullForm.intertwines
#print axioms FullForm.intertwines
#check FullForm.rec
#print axioms FullForm.rec
#check FullForm.recOn
#print axioms FullForm.recOn
#check FullForm.casesOn
#print axioms FullForm.casesOn
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.IntrinsicNormalFormUniquenessTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.IntrinsicNormalFormUniquenessTypeEncoding

-- P1502 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.IntrinsicNormalFormUniquenessTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.IntrinsicNormalFormUniqueness do
    throwError "P1502 unexpected main module {env.mainModule}"
  let schema := "P1502_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #["SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.",
    "SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.",
    "SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.IntrinsicNormalFormUniquenessTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.Rows, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.Carrier, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.singleLp, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.embed, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.coordinate, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.embed_outer_same, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.embed_outer_ne, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.coordinate_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.coordinate_embed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.leftBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.rightBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.unitBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.leftBlock_unit, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.selector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.selector_same, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.selector_ne, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.selector_embed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.CommutesLeft, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.no_cross_sector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.extracted, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.coordinate_extracted, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.equals_extracted_right, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.rightBlock_commutes, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.commutant_iff, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.rightBlock_fiber, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.rightBlock_embed, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.extracted_rightBlock, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.rightBlock_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.leftBlock_fiber, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.scalarBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.scalarBlock_left, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.center_operator_iff, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.scalar_eq_of_smul_eq, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.leftBlock_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.center_left_iff, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.PiLpBlockCommutant.scalarBlock_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.BlockCarrier, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.Nested, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flattenLinear, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flatten_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flattenUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flatten_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flatten_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flatten_left_inverse, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.flatten_right_inverse, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.normalForm_left_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.HilbertBlockCoordinates.normalForm_right_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.C, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.Mat, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.Product, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.selector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.Central, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.selector_central, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.selector_idempotent, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.selector_nonzero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.selector_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.central_component_scalar, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.central_idempotent_component, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.central_supported_eq_selector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.central_map, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.selector_image_exists, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sectorMatch, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sectorMatch_spec, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sectorPermutation, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sectorPermutation_spec, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sector, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_readout, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_reconstruct, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_supported, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_add, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_smul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.lift_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matched_sector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.cornerEquiv, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.cornerEquiv_one, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.corner_all_original, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.factor_dimension_eq, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.equalSizeAutomorphism, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.corner_unitary_implementer, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm, "INDUCTIVE"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.TensorCarrier, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.tensorCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.tensorBlock, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.tensorCoordinates_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.fullFormOfTensor, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.leftBlock_star_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.readout_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.starReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.fixedRange, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rows_finrank, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.projection, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.projection_idempotent, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.projection_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.fixedRange_eq_range, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.projection_range, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.projection_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.selector_outer, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.rangeEquiv, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.range_finrank, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.actualChange, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.actualChange_intertwines, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.multiplicity_finrank_eq, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.FullForm.multiplicityUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matrixUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sizeReindex, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.sizeReindex_action, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.dependentReindex, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.dependentReindex_at, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rowAction, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.tensorPi_rowAction, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rowUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rowUnitary_tmul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rowUnitary_intertwines, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.tensorPi_right, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rowUnitary_comp_right, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matching, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matching_projection, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.projection_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matching_unique, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matchedSize, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matched_pairs, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matchedCorner, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.chosenS, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.chosenS_spec, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matchedCorner_conjugation, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.factorUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.factorUnitary_intertwines, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.baseMultiplicity, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.baseChange, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.baseChange_at, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.baseChange_intertwines, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.residual, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.residual_commutes, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.extractedR, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.residual_right, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.extractedR_unique, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.originalResidual, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.originalResidual_commutes, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.embed_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.extractedR_inner, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.residualMultiplicity, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.actualChange_factorization, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.finalMultiplicity, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.actualChange_tensor_formula, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.actual_original_frame_return, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.rectangularUnitary, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.flatten_leftBlock, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.matrixFullForm, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageAmbient, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageAmbient_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageAmbient_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageAmbientStar, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.image_factor_exists, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageFactor, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageFactor_spec, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageFactorHom, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageFactor_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageFactor_surjective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageReadout, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageReadout_compression, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.imageFullForm, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.positiveImageFullForm, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.positiveEuclidean_nonzero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.positiveImageFullForm_symm_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.positiveImageFullForm_readout_star, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.image_only_comparison, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.IntrinsicUniqueness.image_only_matching_unique, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1502_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1502_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1502_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1502_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1502_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1502 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1502_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1502_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1502 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1502_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1502_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1502_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1502_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1502_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1502_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1502_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1502_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1502_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1502_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1502_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1502_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

