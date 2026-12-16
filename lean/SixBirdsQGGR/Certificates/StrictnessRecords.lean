import Mathlib.Data.Nat.Find
import SixBirdsQGGR.Certificates.NormalFormRecords
import SixBirdsQGGR.Certificates.ExactFaithfulness
import SixBirdsQGGR.Join.CoherentSectors
import SixBirdsQGGR.Join.WedgeReadouts
import SixBirdsQGGR.OperatorAlgebra.BlockCenter

/-! P4748 SOURCE CANDIDATE ONLY. Root owns compiler and axiom qualification.
The runtime carrier is four rational coordinates. No sqrt witness, density,
positivity proof, center rank, or desired quantum equation is input data.
The inferred coefficient test below avoids requiring sqrt(p) in Q(sqrt(2)).
All decidable tests are over finite exact data, never Classical.decide.
JSON-AST semantics is separate from JSON bytes / CPython / SymPy semantics. -/
open scoped ComplexOrder
namespace SixBirdsQGGR.Certificate.StrictnessRecord
open Lean
open scoped BigOperators Matrix ComplexOrder
namespace N
export NormalFormRecord (Sector A B Coordinate coordinates dimension coordinateEquiv
  coordinateEquiv_apply coordinates_source_order flatten flatten_entry)
end N

theorem dimension_coordinates (ds : List (ℕ × ℕ)) :
    N.dimension ds=(N.coordinates ds).length := rfl

/-- Exact sign of a+b sqrt(2), expressed with rational arithmetic only. -/
def QuadraticNonnegative (a b : ℚ) : Prop :=
  (0 ≤ a ∧ 0 ≤ b) ∨ (a < 0 ∧ 0 ≤ b ∧ a^2 ≤ 2*b^2) ∨
    (0 ≤ a ∧ b < 0 ∧ 2*b^2 ≤ a^2)
instance (a b : ℚ) : Decidable (QuadraticNonnegative a b) := by
  unfold QuadraticNonnegative; infer_instance

theorem quadratic_nonnegative_iff (a b : ℚ) :
    QuadraticNonnegative a b ↔ 0 ≤ (a : ℝ)+(b : ℝ)*Real.sqrt 2 := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  by_cases ha : 0 ≤ a
  · have har : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    by_cases hb : 0 ≤ b
    · have hbr : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      constructor
      · intro _; exact add_nonneg har (mul_nonneg hbr hs)
      · intro _; exact Or.inl ⟨ha,hb⟩
    · have hb' : b < 0 := lt_of_not_ge hb
      have hbr : 0 ≤ -(b : ℝ) := neg_nonneg.mpr (by exact_mod_cast (le_of_lt hb'))
      have hsq : ((-(b : ℝ))*Real.sqrt 2)^2=2*(b : ℝ)^2 := by
        rw [mul_pow,neg_sq,hs2]; ring
      have he : 2*(b : ℝ)^2 ≤ (a : ℝ)^2 ↔ 0 ≤ (a : ℝ)+(b : ℝ)*Real.sqrt 2 := by
        rw [← hsq,sq_le_sq₀ (mul_nonneg hbr hs) har]
        constructor <;> intro h <;> nlinarith
      have hred : QuadraticNonnegative a b ↔ 2*b^2 ≤ a^2 := by
        simp [QuadraticNonnegative,ha,hb,hb',not_lt_of_ge ha]
      rw [hred]
      constructor
      · intro h; apply he.mp; exact_mod_cast h
      · intro h; have h' := he.mpr h; exact_mod_cast h'

  · have ha' : a < 0 := lt_of_not_ge ha
    have har : 0 ≤ -(a : ℝ) := neg_nonneg.mpr (by exact_mod_cast (le_of_lt ha'))
    by_cases hb : 0 ≤ b
    · have hbr : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have hsq : ((b : ℝ)*Real.sqrt 2)^2=2*(b : ℝ)^2 := by
        rw [mul_pow,hs2]; ring
      have he : (a : ℝ)^2 ≤ 2*(b : ℝ)^2 ↔ 0 ≤ (a : ℝ)+(b : ℝ)*Real.sqrt 2 := by
        rw [← hsq,← neg_sq (a : ℝ),sq_le_sq₀ har (mul_nonneg hbr hs)]
        constructor <;> intro h <;> nlinarith
      have hred : QuadraticNonnegative a b ↔ a^2 ≤ 2*b^2 := by
        simp [QuadraticNonnegative,ha,ha',hb,not_lt_of_ge hb]
      rw [hred]
      constructor
      · intro h; apply he.mp; exact_mod_cast h
      · intro h; have h' := he.mpr h; exact_mod_cast h'

    · have hbr : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
      have har' : (a : ℝ) < 0 := by exact_mod_cast ha'
      have hn : ¬ 0 ≤ (a : ℝ)+(b : ℝ)*Real.sqrt 2 := by
        have := mul_nonpos_of_nonpos_of_nonneg hbr hs
        linarith
      simp [QuadraticNonnegative,ha,hb,hn]

def nonnegative? (x : ExactScalar) : Bool :=
  decide (x.c=0 ∧ x.d=0 ∧ QuadraticNonnegative x.a x.b)

/-- Independent analytic semantics of the executable sign test. -/
def Nonnegative (x : ExactScalar) : Prop := ∃ r : ℝ,x.value=(r : ℂ) ∧ 0 ≤ r

noncomputable def realValue (x : ExactScalar) : ℝ := (x.a : ℝ)+(x.b : ℝ)*Real.sqrt 2

theorem nonnegative_sound {x : ExactScalar} (h : nonnegative? x=true) :
    x.value=(realValue x : ℂ) ∧ 0 ≤ realValue x := by
  obtain ⟨hc,hd,hq⟩ := of_decide_eq_true h
  refine ⟨?_,(quadratic_nonnegative_iff _ _).mp hq⟩
  simp [ExactScalar.value,realValue,hc,hd]

theorem nonnegative_complete {x : ExactScalar} (h : Nonnegative x) : nonnegative? x=true := by
  obtain ⟨r,hr,hp⟩ := h
  have him := congrArg Complex.im hr
  have hi : x.c=0 ∧ x.d=0 := rational_sqrt_two_zero _ _ (by simpa [ExactScalar.value] using him)
  have hre : realValue x=r := by simpa [ExactScalar.value,realValue] using congrArg Complex.re hr
  apply decide_eq_true
  exact ⟨hi.1,hi.2,(quadratic_nonnegative_iff _ _).mpr (by change 0 ≤ realValue x; rw [hre]; exact hp)⟩

theorem nonnegative_iff (x : ExactScalar) : nonnegative? x=true ↔ Nonnegative x := by
  constructor
  · intro h; exact ⟨realValue x,(nonnegative_sound h).1,(nonnegative_sound h).2⟩
  · exact nonnegative_complete

/-- The only nonlinear bridge needed. Both factors may vanish. -/
theorem nonnegative_square_unique {x p q : ExactScalar}
    (hx : nonnegative? x=true) (hp : nonnegative? p=true) (hq : nonnegative? q=true)
    (he : ExactScalar.mul x x=ExactScalar.mul p q) :
    x.value=((Real.sqrt (realValue p)*Real.sqrt (realValue q) : ℝ) : ℂ) := by
  obtain ⟨hxr,hx0⟩ := nonnegative_sound hx
  obtain ⟨hpr,hp0⟩ := nonnegative_sound hp
  obtain ⟨hqr,hq0⟩ := nonnegative_sound hq
  have hc := congrArg ExactScalar.value he
  rw [ExactScalar.value_mul,ExactScalar.value_mul,hxr,hpr,hqr] at hc
  have hr : (realValue x)^2=realValue p*realValue q := by
    have := congrArg Complex.re hc
    simpa [pow_two] using this
  have hy0 : 0 ≤ Real.sqrt (realValue p)*Real.sqrt (realValue q) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hy2 : (Real.sqrt (realValue p)*Real.sqrt (realValue q))^2=realValue p*realValue q := by
    rw [mul_pow,Real.sq_sqrt hp0,Real.sq_sqrt hq0]
  have hu := (sq_eq_sq₀ hx0 hy0).mp (hr.trans hy2.symm)
  exact hxr.trans (congrArg Complex.ofReal hu)

/-- No square root has been supplied or added to the source schema. -/
structure Core (n m : ℕ) where
  vectors : ExactMatrix n m
  weights : ExactMatrix m m
  coherent : ExactMatrix n n
  dephased : ExactMatrix n n

def encode {n m : ℕ} (V : ExactMatrix n m) (K : ExactMatrix m m) : ExactMatrix n n :=
  ExactMatrix.mul (ExactMatrix.mul V K) (ExactMatrix.adjoint V)
def coefficients {n m : ℕ} (d : Core n m) : ExactMatrix m m :=
  ExactMatrix.mul (ExactMatrix.mul (ExactMatrix.adjoint d.vectors) d.coherent) d.vectors

theorem encode_matrix {n m : ℕ} (V : ExactMatrix n m) (K : ExactMatrix m m) :
    (encode V K).value=V.value*K.value*V.value.conjTranspose := by
  rw [encode,ExactMatrix.value_mul,ExactMatrix.value_mul,ExactMatrix.value_adjoint]

theorem coefficients_matrix {n m : ℕ} (d : Core n m) :
    (coefficients d).value=d.vectors.value.conjTranspose*d.coherent.value*d.vectors.value := by
  rw [coefficients,ExactMatrix.value_mul,ExactMatrix.value_mul,ExactMatrix.value_adjoint]

theorem compression_encoded {n m : ℕ} (V : CMatrix (Fin n) (Fin m))
    (A : CMatrix (Fin m) (Fin m)) (hV : V.conjTranspose*V=1) :
    V.conjTranspose*(V*A*V.conjTranspose)*V=A := by
  calc
    _ = (V.conjTranspose*V)*A*(V.conjTranspose*V) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hV]; simp

def CoreTests {n m : ℕ} (labels : Fin n → Fin m) (d : Core n m) : Prop :=
  ExactMatrix.isometry? d.vectors=true ∧
  (∀ i a,labels i≠a → d.vectors i a=ExactScalar.zero) ∧
  (∀ a b,d.weights a b=if a=b then d.weights a a else ExactScalar.zero) ∧
  (∀ a,nonnegative? (d.weights a a)=true) ∧
  scalarSum (List.ofFn fun a => d.weights a a)=ExactScalar.one ∧
  ExactMatrix.equal? d.coherent (encode d.vectors (coefficients d))=true ∧
  ExactMatrix.equal? d.dephased (encode d.vectors d.weights)=true ∧
  (∀ a b,nonnegative? (coefficients d a b)=true ∧
    ExactScalar.mul (coefficients d a b) (coefficients d a b)=
      ExactScalar.mul (d.weights a a) (d.weights b b))
instance {n m : ℕ} (labels : Fin n → Fin m) (d : Core n m) : Decidable (CoreTests labels d) := by
  unfold CoreTests; infer_instance

def coreCheck {n m : ℕ} (labels : Fin n → Fin m) (d : Core n m) : Bool := decide (CoreTests labels d)

noncomputable section

def probabilities {n m : ℕ} (d : Core n m) : Fin m → ℝ := fun a => realValue (d.weights a a)

theorem weights_nonnegative {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) (a : Fin m) : 0 ≤ probabilities d a := (nonnegative_sound (h.2.2.2.1 a)).2

theorem weights_sum {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) : ∑ a, probabilities d a=1 := by
  have hh := congrArg ExactScalar.value h.2.2.2.2.1
  rw [scalarSum_value,ExactScalar.value_one] at hh
  simp only [List.map_ofFn,List.sum_ofFn] at hh
  simpa [probabilities,realValue,ExactScalar.value] using congrArg Complex.re hh

def sectorVectors {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) : CoherentSectors.SectorVectors labels where
  matrix := d.vectors.value
  supported := by intro i a ha; change (d.vectors i a).value=0; rw [h.2.1 i a ha]; exact ExactScalar.value_zero
  normalized := by
    intro a
    have hv := ExactMatrix.isometry_sound h.1
    have hh := congrArg (fun M : CMatrix (Fin m) (Fin m) => M a a) hv
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm] using hh

theorem weights_value {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) : d.weights.value=Matrix.diagonal (fun a => (probabilities d a : ℂ)) := by
  ext a b
  change (d.weights a b).value=_
  rw [h.2.2.1 a b]
  by_cases he : a=b
  · subst b
    simpa using (nonnegative_sound (h.2.2.2.1 a)).1
  · simp [he,Matrix.diagonal_apply]

theorem coefficients_value {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) :
    (coefficients d).value=(CoherentSectors.logicalPure (probabilities d)
      (weights_nonnegative h) (weights_sum h)).matrix := by
  ext a b
  change (coefficients d a b).value=
    (Real.sqrt (probabilities d a) : ℂ)*star (Real.sqrt (probabilities d b) : ℂ)
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
  exact nonnegative_square_unique (h.2.2.2.2.2.2.2 a b).1
    (h.2.2.2.1 a) (h.2.2.2.1 b) (h.2.2.2.2.2.2.2 a b).2

/-- Return to the SAME supplied matrices, not just to isomorphic states. -/
theorem coherent_return {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) :
    d.coherent.value=((sectorVectors h).coherent (probabilities d)
      (weights_nonnegative h) (weights_sum h)).matrix := by
  have hh := ExactMatrix.equal_sound h.2.2.2.2.2.1
  change d.coherent.value=(encode d.vectors (coefficients d)).value at hh
  rw [encode_matrix,coefficients_value h] at hh
  exact hh

theorem dephased_return {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) :
    d.dephased.value=((sectorVectors h).dephased (probabilities d)
      (weights_nonnegative h) (weights_sum h)).matrix := by
  have hh := ExactMatrix.equal_sound h.2.2.2.2.2.2.1
  change d.dephased.value=(encode d.vectors d.weights).value at hh
  rw [encode_matrix,weights_value h] at hh
  change d.dephased.value=d.vectors.value*
    (CoherentSectors.logicalDephased (probabilities d) (weights_nonnegative h) (weights_sum h)).matrix*
      d.vectors.value.conjTranspose
  rw [CoherentSectors.logicalDephased_matrix]
  exact hh

theorem core_densities {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (h : CoreTests labels d) :
    d.coherent.value.PosSemidef ∧ Matrix.trace d.coherent.value=1 ∧
    d.dephased.value.PosSemidef ∧ Matrix.trace d.dephased.value=1 ∧
    pinching labels d.coherent.value=d.dephased.value := by
  rw [coherent_return h,dephased_return h]
  exact ⟨((sectorVectors h).coherent _ _ _).positive,
    ((sectorVectors h).coherent _ _ _).trace_one,
    ((sectorVectors h).dephased _ _ _).positive,
    ((sectorVectors h).dephased _ _ _).trace_one,
    (sectorVectors h).pinching_coherent _ _ _⟩

/-- Completeness for ALL represented source pure/mixture inputs. Individual
sqrt(p_a) need not be represented: only the supplied matrices are exact data. -/
theorem coreCheck_complete {n m : ℕ} {labels : Fin n → Fin m} {d : Core n m}
    (V : CoherentSectors.SectorVectors labels) (hv : d.vectors.value=V.matrix)
    (p : Fin m → ℝ) (hp : ∀ a,0 ≤ p a) (hs : ∑ a,p a=1)
    (hw : d.weights.value=Matrix.diagonal (fun a => (p a : ℂ)))
    (hc : d.coherent.value=(V.coherent p hp hs).matrix)
    (hd : d.dephased.value=(V.dephased p hp hs).matrix) :
    coreCheck labels d=true := by
  have hk : (coefficients d).value=(CoherentSectors.logicalPure p hp hs).matrix := by
    rw [coefficients_matrix,hv,hc]
    change V.matrix.conjTranspose*(V.matrix*(CoherentSectors.logicalPure p hp hs).matrix*
      V.matrix.conjTranspose)*V.matrix=(CoherentSectors.logicalPure p hp hs).matrix
    exact compression_encoded V.matrix _ V.isometry
  have hdiag (a : Fin m) : (d.weights a a).value=(p a : ℂ) := by
    change d.weights.value a a=_; rw [hw]; simp
  apply decide_eq_true
  refine ⟨ExactMatrix.isometry_complete (by simpa only [hv] using V.isometry),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i a ha
    apply ExactScalar.value_injective
    change d.vectors.value i a=_
    rw [hv,V.supported i a ha,ExactScalar.value_zero]
  · intro a b
    apply ExactScalar.value_injective
    change d.weights.value a b=_
    rw [hw]
    by_cases hab : a=b
    · subst b; simpa using (hdiag a).symm
    · simp [hab,Matrix.diagonal_apply]
  · intro a; exact nonnegative_complete ⟨p a,hdiag a,hp a⟩
  · apply ExactScalar.value_injective
    rw [scalarSum_value,ExactScalar.value_one,List.map_ofFn,List.sum_ofFn]
    change (∑ a,(d.weights a a).value)=(1 : ℂ)
    calc
      _ = ∑ a,(p a : ℂ) := Finset.sum_congr rfl (fun a _ => hdiag a)
      _ = 1 := by rw [← Complex.ofReal_sum,hs]; rfl
  · apply ExactMatrix.equal_complete
    rw [encode_matrix,hv,hk]
    exact hc
  · apply ExactMatrix.equal_complete
    rw [encode_matrix,hv,hw]
    change d.dephased.value=V.matrix*(CoherentSectors.logicalDephased p hp hs).matrix*
      V.matrix.conjTranspose at hd
    rw [CoherentSectors.logicalDephased_matrix] at hd
    exact hd
  · intro a b
    have he : (coefficients d a b).value=((Real.sqrt (p a)*Real.sqrt (p b) : ℝ) : ℂ) := by
      have hh := congrArg (fun M : CMatrix (Fin m) (Fin m) => M a b) hk
      change (coefficients d a b).value=
        (Real.sqrt (p a) : ℂ)*star (Real.sqrt (p b) : ℂ) at hh
      simpa only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul] using hh
    refine ⟨nonnegative_complete ⟨_,he,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩,?_⟩
    apply ExactScalar.value_injective
    rw [ExactScalar.value_mul,ExactScalar.value_mul,he,hdiag,hdiag]
    norm_cast
    calc
      _ = (Real.sqrt (p a))^2*(Real.sqrt (p b))^2 := by ring
      _ = p a*p b := by rw [Real.sq_sqrt (hp a),Real.sq_sqrt (hp b)]

end

/-! JSON labels retain arbitrary JSON values, rather than silently requiring
natural phase labels. Numeric labels use exact decimal-rational AST semantics;
Bool false/true share numeric classes 0/1. This is NOT a theorem about CPython
float parsing (in particular binary64 rounding of long decimal tokens). -/
/-! P4757 SOURCE-ONLY replacement for frozen P4748 lines 286--352.
Insert after the original Core development and before structure Probe.
The surrounding StrictnessRecord namespace/open Lean are already active.
Mathlib.Data.Nat.Find must be imported in the ROOT-qualified file header.
Root owns every compiler/IR/axiom check. Frozen P4748/P4752 files stay unchanged.

The representation is a finite token list in a NONRECURSIVE wrapper.
Length-framed child chunks make array/object constructors injective even for
arbitrary token payloads. Mutual denotation relations are strictly positive;
there is no nested And/List.Forall₂ positivity pattern.
Runtime search tests labelFuel success. sizeOf occurs ONLY inside erased
existence/completeness proofs, never in a runtime definition. -/

inductive LabelToken where
  | null | number (q : ℚ) | text (s : String)
  | array (count : ℕ) | object (count : ℕ)
  | key (s : String) | slot (length : ℕ)
  deriving DecidableEq, Repr

structure LabelValue where
  tokens : List LabelToken
  deriving DecidableEq, Repr

namespace LabelValue

def null : LabelValue := ⟨[.null]⟩
def number (q : ℚ) : LabelValue := ⟨[.number q]⟩
def text (s : String) : LabelValue := ⟨[.text s]⟩
def frame (v : LabelValue) : List LabelToken := .slot v.tokens.length::v.tokens
def frames (vs : List LabelValue) : List LabelToken := vs.flatMap frame

def array (vs : List LabelValue) : LabelValue := ⟨.array vs.length::frames vs⟩
def objectFrames (vs : List (String × LabelValue)) : List LabelToken :=
  vs.flatMap (fun kv => .key kv.1::frame kv.2)
def object (vs : List (String × LabelValue)) : LabelValue := ⟨.object vs.length::objectFrames vs⟩

theorem number.injEq (a b : ℚ) : number a=number b ↔ a=b := by simp [number]
theorem text.injEq (a b : String) : text a=text b ↔ a=b := by simp [text]

theorem frames_injective : Function.Injective frames := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [frames,frame] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [frames,frame] at h
    | cons y ys =>
      have he : LabelToken.slot x.tokens.length::(x.tokens ++ frames xs)=
          LabelToken.slot y.tokens.length::(y.tokens ++ frames ys) := h
      have hh := List.cons.inj he
      have hlength : x.tokens.length=y.tokens.length := LabelToken.slot.inj hh.1
      have hparts := List.append_inj hh.2 hlength
      have hxy : x=y := by cases x; cases y; exact congrArg LabelValue.mk hparts.1
      exact congrArg₂ List.cons hxy (ih hparts.2)

theorem objectFrames_injective : Function.Injective objectFrames := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [objectFrames,frame] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [objectFrames,frame] at h
    | cons y ys =>
      have he : LabelToken.key x.1::LabelToken.slot x.2.tokens.length::(x.2.tokens ++ objectFrames xs)=
          LabelToken.key y.1::LabelToken.slot y.2.tokens.length::(y.2.tokens ++ objectFrames ys) := h
      have hk := List.cons.inj he
      have hkey : x.1=y.1 := LabelToken.key.inj hk.1
      have hv := List.cons.inj hk.2
      have hlength : x.2.tokens.length=y.2.tokens.length := LabelToken.slot.inj hv.1
      have hparts := List.append_inj hv.2 hlength
      have hvalue : x.2=y.2 := by
        cases x with
        | mk key vx =>
          cases y with
          | mk other vy =>
            exact congrArg LabelValue.mk hparts.1
      have hxy : x=y := Prod.ext hkey hvalue
      exact congrArg₂ List.cons hxy (ih hparts.2)

theorem array.injEq (a b : List LabelValue) : array a=array b ↔ a=b := by
  constructor
  · intro h
    apply frames_injective
    have ht := congrArg LabelValue.tokens h
    exact (List.cons.inj ht).2
  · intro h; rw [h]

theorem object.injEq (a b : List (String × LabelValue)) : object a=object b ↔ a=b := by
  constructor
  · intro h
    apply objectFrames_injective
    have ht := congrArg LabelValue.tokens h
    exact (List.cons.inj ht).2
  · intro h; rw [h]

/-- Constructor tags are distinct; normalized labels never gain an accidental
collision between scalar, array and object kinds. -/
def tag (v : LabelValue) : Option LabelToken := v.tokens.head?
@[simp] theorem tag_null : tag null=some .null := rfl
@[simp] theorem tag_number (q : ℚ) : tag (number q)=some (.number q) := rfl
@[simp] theorem tag_text (s : String) : tag (text s)=some (.text s) := rfl
@[simp] theorem tag_array (xs : List LabelValue) : tag (array xs)=some (.array xs.length) := rfl
@[simp] theorem tag_object (xs : List (String × LabelValue)) : tag (object xs)=some (.object xs.length) := rfl

end LabelValue

mutual
  /-- Independent normalized JSON semantics, with Bool aliases and exact
  decimal-rational numbers. Object order is the actual finite-map entry order. -/
  inductive LabelDenotes : Json → LabelValue → Prop where
    | null : LabelDenotes .null LabelValue.null
    | bool (b : Bool) : LabelDenotes (.bool b) (LabelValue.number (if b then 1 else 0))
    | num (q : JsonNumber) : LabelDenotes (.num q)
        (LabelValue.number ((q.mantissa : ℚ)/(10 : ℚ)^q.exponent))
    | text (s : String) : LabelDenotes (.str s) (LabelValue.text s)
    | array {xs : Array Json} {ys : List LabelValue}
        (h : LabelListDenotes xs.toList ys) : LabelDenotes (.arr xs) (LabelValue.array ys)
    | object {fs : Std.TreeMap.Raw String Json compare} {ys : List (String × LabelValue)}
        (h : LabelEntriesDenote fs.toList ys) : LabelDenotes (.obj fs) (LabelValue.object ys)

  inductive LabelListDenotes : List Json → List LabelValue → Prop where
    | nil : LabelListDenotes [] []
    | cons {j : Json} {v : LabelValue} {js : List Json} {vs : List LabelValue}
        (head : LabelDenotes j v) (tail : LabelListDenotes js vs) : LabelListDenotes (j::js) (v::vs)

  /-- Separate entry relation: recursive occurrence is a direct positive field,
  rather than an And nested under a local-variable Forall₂ relation. -/
  inductive LabelEntryDenotes : (String × Json) → (String × LabelValue) → Prop where
    | entry (key : String) {raw : Json} {v : LabelValue} (value : LabelDenotes raw v) :
        LabelEntryDenotes (key,raw) (key,v)

  inductive LabelEntriesDenote : List (String × Json) → List (String × LabelValue) → Prop where
    | nil : LabelEntriesDenote [] []
    | cons {j : String × Json} {v : String × LabelValue}
        {js : List (String × Json)} {vs : List (String × LabelValue)}
        (head : LabelEntryDenotes j v) (tail : LabelEntriesDenote js vs) :
        LabelEntriesDenote (j::js) (v::vs)
end

theorem labelList_iff_forall₂ (xs : List Json) (ys : List LabelValue) :
    LabelListDenotes xs ys ↔ List.Forall₂ LabelDenotes xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => .nil⟩
    | cons y ys => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      constructor
      · intro h; cases h with | cons hh ht => exact .cons hh ((ih ys).mp ht)
      · intro h; cases h with | cons hh ht => exact .cons hh ((ih ys).mpr ht)

theorem labelEntry_iff (j : String × Json) (v : String × LabelValue) :
    LabelEntryDenotes j v ↔ j.1=v.1 ∧ LabelDenotes j.2 v.2 := by
  rcases j with ⟨key,raw⟩
  rcases v with ⟨out,value⟩
  constructor
  · intro h; cases h with | entry _ hd => exact ⟨rfl,hd⟩
  · rintro ⟨hk,hd⟩
    change key=out at hk
    subst out
    exact .entry key hd

theorem labelEntries_iff_forall₂ (xs : List (String × Json)) (ys : List (String × LabelValue)) :
    LabelEntriesDenote xs ys ↔ List.Forall₂ LabelEntryDenotes xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => .nil⟩
    | cons y ys => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      constructor
      · intro h; cases h with | cons hh ht => exact .cons hh ((ih ys).mp ht)
      · intro h; cases h with | cons hh ht => exact .cons hh ((ih ys).mpr ht)

/-- Exactly the original intended object-entry predicate, now outside any
inductive declaration, where conjunction and local variables are legal. -/
theorem labelEntries_original_iff (xs : List (String × Json)) (ys : List (String × LabelValue)) :
    LabelEntriesDenote xs ys ↔
      List.Forall₂ (fun kv out => kv.1=out.1 ∧ LabelDenotes kv.2 out.2) xs ys := by
  rw [labelEntries_iff_forall₂]
  constructor
  · intro h; exact h.imp (fun j v hh => (labelEntry_iff j v).mp hh)
  · intro h; exact h.imp (fun j v hh => (labelEntry_iff j v).mpr hh)

/-- Executable bounded evaluator, same ordered JSON traversal and same values;
only the safe finite representation of those values has changed. -/
def labelStep (recur : Json → Option LabelValue) : Json → Option LabelValue
  | .null => some LabelValue.null
  | .bool b => some (LabelValue.number (if b then 1 else 0))
  | .num q => some (LabelValue.number ((q.mantissa : ℚ)/(10 : ℚ)^q.exponent))
  | .str s => some (LabelValue.text s)
  | .arr xs => do
      let ys ← decodeList recur xs.toList
      some (LabelValue.array ys)
  | .obj fs => do
      let ys ← decodeList (fun kv => do
        let v ← recur kv.2
        some (kv.1,v)) fs.toList
      some (LabelValue.object ys)

def labelFuel (fuel : ℕ) : Json → Option LabelValue :=
  Nat.rec (motive := fun _ => Json → Option LabelValue)
    (fun _ => none) (fun _ recur => labelStep recur) fuel

theorem labelFuel_zero (raw : Json) : labelFuel 0 raw=none := rfl
theorem labelFuel_succ (fuel : ℕ) (raw : Json) :
    labelFuel (fuel+1) raw=labelStep (labelFuel fuel) raw := rfl

theorem labelFuel_sound {n : ℕ} {raw : Json} {v : LabelValue}
    (h : labelFuel n raw=some v) : LabelDenotes raw v := by
  induction n generalizing raw v with
  | zero => simp [labelFuel_zero,labelFuel_succ,labelStep] at h
  | succ n ih =>
    cases raw with
    | null => simp only [labelFuel_zero,labelFuel_succ,labelStep,Option.some.injEq] at h; cases h; exact .null
    | bool b => simp only [labelFuel_zero,labelFuel_succ,labelStep,Option.some.injEq] at h; cases h; exact .bool b
    | num q => simp only [labelFuel_zero,labelFuel_succ,labelStep,Option.some.injEq] at h; cases h; exact .num q
    | str s => simp only [labelFuel_zero,labelFuel_succ,labelStep,Option.some.injEq] at h; cases h; exact .text s
    | arr xs =>
      simp only [labelFuel_zero,labelFuel_succ,labelStep,bind,pure,Recovery.bind_some_iff,Option.some.injEq] at h
      obtain ⟨ys,hy,hv⟩ := h
      cases hv
      apply LabelDenotes.array
      apply (labelList_iff_forall₂ _ _).mpr
      exact ((decodeList_iff _ _ _).mp hy).imp (fun _ _ hh => ih hh)
    | obj fs =>
      simp only [labelFuel_zero,labelFuel_succ,labelStep,bind,pure,Recovery.bind_some_iff,Option.some.injEq] at h
      obtain ⟨ys,hy,hv⟩ := h
      cases hv
      apply LabelDenotes.object
      apply (labelEntries_iff_forall₂ _ _).mpr
      apply ((decodeList_iff _ _ _).mp hy).imp
      intro kv out hh
      simp only [bind,pure,Recovery.bind_some_iff,Option.some.injEq] at hh
      obtain ⟨value,hvalue,he⟩ := hh
      cases he
      exact .entry kv.1 (ih hvalue)
namespace Completeness

/-- Structural inorder traversal, used only to prove what the library's
actual TreeMap.toList enumerates. No WF/balance/cached-size hypothesis. -/
noncomputable def inorder {κ ν : Type*} (t : Std.DTreeMap.Internal.Impl κ (fun _ => ν)) : List (κ × ν) :=
  Std.DTreeMap.Internal.Impl.rec (motive := fun _ => List (κ × ν))
    (fun _ key value _ _ left right => left ++ (key,value)::right) [] t

theorem inorder_leaf {κ ν : Type*} :
    inorder (.leaf : Std.DTreeMap.Internal.Impl κ (fun _ => ν))=[] := rfl
theorem inorder_inner {κ ν : Type*} (stored : ℕ) (key : κ) (value : ν)
    (left right : Std.DTreeMap.Internal.Impl κ (fun _ => ν)) :
    inorder (.inner stored key value left right)=inorder left ++ (key,value)::inorder right := rfl

theorem foldr_inorder {κ ν : Type*} (t : Std.DTreeMap.Internal.Impl κ (fun _ => ν))
    (acc : List (κ × ν)) :
    t.foldr (fun key value tail => (key,value)::tail) acc=inorder t ++ acc := by
  induction t generalizing acc with
  | leaf => rfl
  | inner stored key value left right ihl ihr =>
    change left.foldr (fun key value tail => (key,value)::tail)
      ((key,value)::right.foldr (fun key value tail => (key,value)::tail) acc)=
        (inorder left ++ (key,value)::inorder right) ++ acc
    rw [ihl,ihr]
    simp only [List.cons_append,List.append_assoc]

theorem toList_inorder {κ ν : Type*} (t : Std.DTreeMap.Internal.Impl κ (fun _ => ν)) :
    Std.DTreeMap.Internal.Impl.Const.toList t=inorder t := by
  change t.foldr (fun key value tail => (key,value)::tail) []=inorder t
  simpa only [List.append_nil] using foldr_inorder t []

/-- A child value is smaller than the actual tree containing it, even when the
stored Nat size or ordering/balance invariants in Raw are arbitrary. -/
theorem inorder_value_size_lt {κ ν : Type*} [SizeOf κ] [SizeOf ν]
    (t : Std.DTreeMap.Internal.Impl κ (fun _ => ν)) (kv : κ × ν)
    (h : kv∈inorder t) : sizeOf kv.2<sizeOf t := by
  revert h
  induction t with
  | leaf => intro h; simp only [inorder_leaf,inorder_inner,List.not_mem_nil] at h
  | inner stored key value left right ihl ihr =>
    intro h
    simp only [inorder_leaf,inorder_inner,List.mem_append,List.mem_cons] at h
    rcases h with hleft | hcenter | hright
    · have hc := ihl hleft
      have hp : sizeOf left<sizeOf (Std.DTreeMap.Internal.Impl.inner stored key value left right) := by
        simp +arith
      exact hc.trans hp
    · subst kv
      simp +arith
    · have hc := ihr hright
      have hp : sizeOf right<sizeOf (Std.DTreeMap.Internal.Impl.inner stored key value left right) := by
        simp +arith
      exact hc.trans hp

theorem object_value_size_lt (fs : Std.TreeMap.Raw String Json compare) (kv : String × Json)
    (h : kv∈fs.toList) : sizeOf kv.2<sizeOf (Json.obj fs) := by
  change kv∈Std.DTreeMap.Internal.Impl.Const.toList fs.inner.inner at h
  rw [toList_inorder] at h
  have hc := inorder_value_size_lt fs.inner.inner kv h
  have hp : sizeOf fs.inner.inner<sizeOf (Json.obj fs) := by
    cases fs with
    | mk inner =>
      cases inner with
      | mk tree => simp +arith
  exact hc.trans hp

theorem array_value_size_lt (xs : Array Json) (j : Json) (h : j∈xs.toList) :
    sizeOf j<sizeOf (Json.arr xs) := by
  have hc : sizeOf j<sizeOf xs := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp h)
  have hp : sizeOf xs<sizeOf (Json.arr xs) := by simp +arith
  exact hc.trans hp

/-- This bounded list lifting remembers membership in the original input list,
so every recursive child is governed by the separately proved parent bound. -/
theorem forall₂_imp_mem {α β : Type*} {P Q : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) (hpq : ∀ x∈xs,∀ y,P x y → Q x y) : List.Forall₂ Q xs ys := by
  revert hpq
  induction h with
  | nil => intro _; exact .nil
  | @cons x y xs ys hxy htail ih =>
    intro hpq
    exact .cons (hpq x (by simp) y hxy)
      (ih (fun z hz w hzw => hpq z (by simp [hz]) w hzw))

/-- Completeness for bounded evaluation. sizeOf is confined to this erased
proof; it is NOT called by any executable definition below. -/
theorem labelFuel_complete {raw : Json} {v : LabelValue} {fuel : ℕ}
    (hd : LabelDenotes raw v) (hsize : sizeOf raw<fuel) : labelFuel fuel raw=some v := by
  induction fuel generalizing raw v with
  | zero => omega
  | succ fuel ih =>
    cases hd with
    | null => rfl
    | bool b => rfl
    | num q => rfl
    | text s => rfl
    | @array xs ys hxy =>
      have hentries : decodeList (labelFuel fuel) xs.toList=some ys := by
        apply (decodeList_iff _ _ _).mpr
        apply forall₂_imp_mem ((labelList_iff_forall₂ _ _).mp hxy)
        intro child hchild out hden
        have hlt := array_value_size_lt xs child hchild
        exact ih hden (by omega)
      simp only [labelFuel_zero,labelFuel_succ,labelStep,hentries,Option.bind_some,bind,pure]
    | @object fs ys hxy =>
      have hentries : decodeList (fun kv : String × Json => do
          let value ← labelFuel fuel kv.2
          some (kv.1,value)) fs.toList=some ys := by
        apply (decodeList_iff _ _ _).mpr
        apply forall₂_imp_mem ((labelEntries_iff_forall₂ _ _).mp hxy)
        intro kv hkv out hentry
        have hlt := object_value_size_lt fs kv hkv
        obtain ⟨hkey,hden⟩ := (labelEntry_iff kv out).mp hentry
        have hv := ih hden (by omega)
        change (labelFuel fuel kv.2).bind (fun value => some (kv.1,value))=some out
        rw [hv]
        change some (kv.1,out.2)=some out
        exact congrArg some (Prod.ext hkey rfl)
      exact congrArg (fun result : Option (List (String × LabelValue)) =>
        result.bind (fun values => some (LabelValue.object values))) hentries
/-- A list of total successful child evaluators has a successful traversal.
This proof uses existential elimination only, not executable choice. -/
theorem decodeList_exists {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x∈xs,∃ y,f x=some y) : ∃ ys,decodeList f xs=some ys := by
  revert h
  induction xs with
  | nil => intro _; exact ⟨[],rfl⟩
  | cons x xs ih =>
    intro h
    obtain ⟨y,hy⟩ := h x (by simp)
    obtain ⟨ys,hys⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨y::ys,by simp only [decodeList,hy,hys,Option.bind_some,bind,pure]⟩

/-- Independent totality: every raw JSON value succeeds at sufficiently large
raw-size fuel. No denotation, successful decode, WF or finite-height witness
is supplied by the caller. -/
theorem labelFuel_total {raw : Json} {fuel : ℕ} (hsize : sizeOf raw<fuel) :
    ∃ v,labelFuel fuel raw=some v := by
  induction fuel generalizing raw with
  | zero => omega
  | succ fuel ih =>
    cases raw with
    | null => exact ⟨.null,rfl⟩
    | bool b => exact ⟨.number (if b then 1 else 0),rfl⟩
    | num q => exact ⟨.number ((q.mantissa : ℚ)/(10 : ℚ)^q.exponent),rfl⟩
    | str s => exact ⟨.text s,rfl⟩
    | arr xs =>
      obtain ⟨ys,hys⟩ := decodeList_exists (labelFuel fuel) xs.toList (by
        intro child hchild
        have hlt := array_value_size_lt xs child hchild
        exact ih (by omega))
      exact ⟨.array ys,by simp only [labelFuel_zero,labelFuel_succ,labelStep,hys,Option.bind_some,bind,pure]⟩
    | obj fs =>
      obtain ⟨ys,hys⟩ := decodeList_exists
        (fun kv : String × Json => do
          let value ← labelFuel fuel kv.2
          some (kv.1,value)) fs.toList (by
            intro kv hkv
            have hlt := object_value_size_lt fs kv hkv
            obtain ⟨value,hvalue⟩ := ih (raw := kv.2) (by omega)
            exact ⟨(kv.1,value),by simp only [hvalue,Option.bind_some,bind,pure]⟩)
      exact ⟨.object ys,congrArg (fun result : Option (List (String × LabelValue)) =>
        result.bind (fun values => some (LabelValue.object values))) hys⟩

end Completeness

/-- Decidable EXECUTABLE predicate: bounded evaluation returned some value.
No equality/denotation/quantum property is searched or classically decided. -/
def labelSucceeds (raw : Json) (fuel : ℕ) : Prop := (labelFuel fuel raw).isSome=true
instance labelSucceeds_decidable (raw : Json) : DecidablePred (labelSucceeds raw) :=
  fun fuel => inferInstanceAs (Decidable ((labelFuel fuel raw).isSome=true))

/-- Unconditional existence used ONLY as erased termination justification for
Nat.find. It need not supply an executable sizeOf implementation. -/
theorem labelSucceeds_exists (raw : Json) : ∃ fuel,labelSucceeds raw fuel := by
  obtain ⟨v,hv⟩ := Completeness.labelFuel_total (raw := raw) (fuel := sizeOf raw+1) (Nat.lt_succ_self _)
  exact ⟨sizeOf raw+1,by simp only [labelSucceeds,hv,Option.isSome_some]⟩

/-- Mathlib's safe computable Nat.find performs increasing natural search using
only labelSucceeds_decidable. Its existence proof is a Prop and erased by IR. -/
def labelSearchFuel (raw : Json) : ℕ := Nat.find (labelSucceeds_exists raw)
def label? (raw : Json) : Option LabelValue := labelFuel (labelSearchFuel raw) raw

theorem label_total (raw : Json) : ∃ v,label? raw=some v := by
  have hs := Nat.find_spec (labelSucceeds_exists raw)
  change (label? raw).isSome=true at hs
  cases hv : label? raw with
  | none => simp only [hv,Option.isSome_none,Bool.false_eq_true] at hs
  | some v => exact ⟨v,rfl⟩

theorem label_sound {raw : Json} {v : LabelValue} (h : label? raw=some v) : LabelDenotes raw v :=
  labelFuel_sound h

theorem label_denotation_unique {raw : Json} {v w : LabelValue}
    (hv : LabelDenotes raw v) (hw : LabelDenotes raw w) : v=w := by
  have hv' := Completeness.labelFuel_complete hv (fuel := sizeOf raw+1) (Nat.lt_succ_self _)
  have hw' := Completeness.labelFuel_complete hw (fuel := sizeOf raw+1) (Nat.lt_succ_self _)
  exact Option.some.inj (hv'.symm.trans hw')

/-- SAME quantifiers as P4752's target. No caller-supplied fuel, denotation
existence, decode-success witness or additional label restriction. -/
theorem label_complete {raw : Json} {v : LabelValue} (h : LabelDenotes raw v) : label? raw=some v := by
  obtain ⟨w,hw⟩ := label_total raw
  have he := label_denotation_unique (label_sound hw) h
  exact hw.trans (congrArg some he)

theorem label_iff (raw : Json) (v : LabelValue) : label? raw=some v ↔ LabelDenotes raw v :=
  ⟨label_sound,label_complete⟩

theorem label_denotation_total (raw : Json) : ∃ v,LabelDenotes raw v := by
  obtain ⟨v,hv⟩ := label_total raw
  exact ⟨v,label_sound hv⟩

/-- Explicit operational repair equivalence: the SAFE searched runtime output
is exactly the value the original data-derived proof fuel denotes. This theorem
mentions sizeOf only in Prop, and changes no runtime dependency. -/
theorem label_eq_sizeFuel (raw : Json) : label? raw=labelFuel (sizeOf raw+1) raw := by
  obtain ⟨v,hv⟩ := label_total raw
  have he := Completeness.labelFuel_complete (label_sound hv) (fuel := sizeOf raw+1) (Nat.lt_succ_self _)
  exact hv.trans he.symm

theorem labelSearchFuel_bound (raw : Json) : labelSearchFuel raw≤sizeOf raw+1 := by
  obtain ⟨v,hv⟩ := Completeness.labelFuel_total (raw := raw) (fuel := sizeOf raw+1) (Nat.lt_succ_self _)
  exact Nat.find_min' (labelSucceeds_exists raw) (by simp only [labelSucceeds,hv,Option.isSome_some])

/-- Primitive aliases retained exactly at the declared AST semantics. -/
theorem label_bool_alias (b : Bool) : label? (.bool b)=some (LabelValue.number (if b then 1 else 0)) :=
  label_complete (.bool b)
theorem label_numeric (q : JsonNumber) : label? (.num q)=
    some (LabelValue.number ((q.mantissa : ℚ)/(10 : ℚ)^q.exponent)) := label_complete (.num q)
theorem label_array {xs : Array Json} {ys : List LabelValue}
    (h : List.Forall₂ LabelDenotes xs.toList ys) : label? (.arr xs)=some (LabelValue.array ys) :=
  label_complete (.array ((labelList_iff_forall₂ _ _).mpr h))
theorem label_object {fs : Std.TreeMap.Raw String Json compare} {ys : List (String × LabelValue)}
    (h : List.Forall₂ (fun kv out => kv.1=out.1 ∧ LabelDenotes kv.2 out.2) fs.toList ys) :
    label? (.obj fs)=some (LabelValue.object ys) :=
  label_complete (.object ((labelEntries_original_iff _ _).mpr h))

namespace LabelValue

theorem constructor_separation (q : ℚ) (s : String) (xs : List LabelValue)
    (os : List (String × LabelValue)) :
    null≠number q ∧ null≠text s ∧ null≠array xs ∧ null≠object os ∧
    number q≠text s ∧ number q≠array xs ∧ number q≠object os ∧
    text s≠array xs ∧ text s≠object os ∧ array xs≠object os := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro h
    have ht := congrArg tag h
    simp only [tag_null,tag_number,tag_text,tag_array,tag_object,Option.some.injEq] at ht
    cases ht

end LabelValue


structure Probe where
  pair : ℕ × ℕ
  matrix : SparseData
  deriving DecidableEq, Repr
structure Phase where
  labels : List LabelValue
  indices : ℕ × ℕ
  observable : SparseData
  states : List SparseData
  deriving DecidableEq, Repr
structure Bell where
  plus : SparseData
  minus : SparseData
  probe : SparseData
  deriving DecidableEq, Repr
structure Data where
  version : ℕ
  sectors : List (ℕ × ℕ)
  labels : List LabelValue
  vectors : SparseData
  weights : SparseData
  coherent : SparseData
  dephased : SparseData
  probes : List Probe
  phase : Phase
  bell : Bell
  deriving DecidableEq, Repr

namespace R
export Recovery (HasField field field_iff get? get_sound array? array_sound bind_some_iff)
end R

def pair? (f : Json → Option ℕ) : Json → Option (ℕ × ℕ)
  | .arr xs => match xs.toList with
    | [a,b] => do let i ← f a; let j ← f b; some (i,j)
    | _ => none
  | _ => none

def PairDenotes (P : Json → ℕ → Prop) (raw : Json) (p : ℕ × ℕ) : Prop :=
  ∃ a b,raw=.arr #[a,b] ∧ P a p.1 ∧ P b p.2

theorem pair_sound {f : Json → Option ℕ} {P : Json → ℕ → Prop}
    (hf : ∀ {j n},f j=some n → P j n) {raw : Json} {p : ℕ × ℕ}
    (h : pair? f raw=some p) : PairDenotes P raw p := by
  unfold pair? at h
  split at h
  · rename_i xs
    split at h
    · rename_i a b he
      simp only [bind,pure,R.bind_some_iff,Option.some.injEq] at h
      obtain ⟨i,hi,j,hj,hp⟩ := h
      cases hp
      exact ⟨a,b,congrArg Json.arr (Array.toList_inj.mp he),hf hi,hf hj⟩
    · contradiction
  · contradiction

/-- The source phase indices access only positions zero and one, so extra
indices must not be silently rejected. Probe pairs still require exactly two. -/
def prefixPair? (f : Json → Option ℕ) : Json → Option (ℕ × ℕ)
  | .arr xs => match xs.toList with
    | a::b::_ => do let i ← f a; let j ← f b; some (i,j)
    | _ => none
  | _ => none

def PrefixPairDenotes (P : Json → ℕ → Prop) (raw : Json) (p : ℕ × ℕ) : Prop :=
  ∃ xs a b tail,raw=.arr xs ∧ xs.toList=a::b::tail ∧ P a p.1 ∧ P b p.2

theorem prefixPair_sound {f : Json → Option ℕ} {P : Json → ℕ → Prop}
    (hf : ∀ {j n},f j=some n → P j n) {raw : Json} {p : ℕ × ℕ}
    (h : prefixPair? f raw=some p) : PrefixPairDenotes P raw p := by
  unfold prefixPair? at h
  split at h
  · rename_i xs
    split at h
    · rename_i a b tail he
      simp only [bind,pure,R.bind_some_iff,Option.some.injEq] at h
      obtain ⟨i,hi,j,hj,hp⟩ := h
      cases hp
      exact ⟨xs,a,b,tail,rfl,he,hf hi,hf hj⟩
    · contradiction
  · contradiction

def VersionDenotes (raw : Json) (n : ℕ) : Prop := LabelDenotes raw (.number 1) ∧ n=1
def version? (raw : Json) : Option ℕ := do
  let v ← label? raw
  if v=.number 1 then some 1 else none

theorem version_sound {raw : Json} {n : ℕ} (h : version? raw=some n) : VersionDenotes raw n := by
  simp only [version?,bind,pure,R.bind_some_iff] at h
  obtain ⟨v,hv,he⟩ := h
  split_ifs at he with hp
  · exact ⟨hp ▸ label_sound hv,(Option.some.inj he).symm⟩

def probe? (raw : Json) : Option Probe := do
  let p ← R.get? raw "pair" (pair? NormalFormRecord.index?)
  let M ← R.get? raw "matrix" matrix?
  some ⟨p,M⟩
def phase? (raw : Json) : Option Phase := do
  let ls ← R.get? raw "labels" (R.array? label?)
  let ij ← R.get? raw "indices" (prefixPair? NormalFormRecord.index?)
  let H ← R.get? raw "observable" matrix?
  let rs ← R.get? raw "states" (R.array? matrix?)
  some ⟨ls,ij,H,rs⟩
def bell? (raw : Json) : Option Bell := do
  let p ← R.get? raw "plus" matrix?
  let m ← R.get? raw "minus" matrix?
  let H ← R.get? raw "probe" matrix?
  some ⟨p,m,H⟩
def decode? (raw : Json) : Option Data := do
  let v ← R.get? raw "schema_version" version?
  let ds ← R.get? raw "sector_dimensions" (R.array? shape?)
  let ls ← R.get? raw "labels" (R.array? label?)
  let V ← R.get? raw "vectors" matrix?
  let W ← R.get? raw "weights" matrix?
  let C ← R.get? raw "coherent" matrix?
  let D ← R.get? raw "dephased" matrix?
  let ps ← R.get? raw "probes" (R.array? probe?)
  let ph ← R.get? raw "phase_control" phase?
  let be ← R.get? raw "one_sector_control" bell?
  some ⟨v,ds,ls,V,W,C,D,ps,ph,be⟩

/-- Denotation uses independent field presence, literal token meanings,
Forall₂ traversal and the accepted matrix grammar, not decoder equations. -/
def FieldDenotes {α : Type} (P : Json → α → Prop) (raw : Json) (key : String) (a : α) : Prop :=
  ∃ j,R.HasField raw key j ∧ P j a
def ArrayDenotes {α : Type} (P : Json → α → Prop) (raw : Json) (as : List α) : Prop :=
  ∃ xs,raw=.arr xs ∧ List.Forall₂ P xs.toList as

def ProbeDenotes (raw : Json) (p : Probe) : Prop :=
  FieldDenotes (PairDenotes NormalFormRecord.IndexDenotes) raw "pair" p.pair ∧
  FieldDenotes MatrixDenotes raw "matrix" p.matrix
def PhaseDenotes (raw : Json) (p : Phase) : Prop :=
  FieldDenotes (ArrayDenotes LabelDenotes) raw "labels" p.labels ∧
  FieldDenotes (PrefixPairDenotes NormalFormRecord.IndexDenotes) raw "indices" p.indices ∧
  FieldDenotes MatrixDenotes raw "observable" p.observable ∧
  FieldDenotes (ArrayDenotes MatrixDenotes) raw "states" p.states
def BellDenotes (raw : Json) (b : Bell) : Prop :=
  FieldDenotes MatrixDenotes raw "plus" b.plus ∧
  FieldDenotes MatrixDenotes raw "minus" b.minus ∧
  FieldDenotes MatrixDenotes raw "probe" b.probe
def Denotes (raw : Json) (d : Data) : Prop :=
  FieldDenotes VersionDenotes raw "schema_version" d.version ∧
  FieldDenotes (ArrayDenotes ShapeDenotes) raw "sector_dimensions" d.sectors ∧
  FieldDenotes (ArrayDenotes LabelDenotes) raw "labels" d.labels ∧
  FieldDenotes MatrixDenotes raw "vectors" d.vectors ∧
  FieldDenotes MatrixDenotes raw "weights" d.weights ∧
  FieldDenotes MatrixDenotes raw "coherent" d.coherent ∧
  FieldDenotes MatrixDenotes raw "dephased" d.dephased ∧
  FieldDenotes (ArrayDenotes ProbeDenotes) raw "probes" d.probes ∧
  FieldDenotes PhaseDenotes raw "phase_control" d.phase ∧
  FieldDenotes BellDenotes raw "one_sector_control" d.bell

theorem get_denotes {α : Type} {f : Json → Option α} {P : Json → α → Prop}
    (hf : ∀ {j a},f j=some a → P j a) {raw : Json} {key : String} {a : α}
    (h : R.get? raw key f=some a) : FieldDenotes P raw key a := by
  obtain ⟨j,hj,ha⟩ := R.get_sound h
  exact ⟨j,hj,hf ha⟩
theorem array_denotes {α : Type} {f : Json → Option α} {P : Json → α → Prop}
    (hf : ∀ {j a},f j=some a → P j a) {raw : Json} {as : List α}
    (h : R.array? f raw=some as) : ArrayDenotes P raw as := by
  obtain ⟨xs,hx,ha⟩ := R.array_sound h
  exact ⟨xs,hx,ha.imp (fun _ _ hh => hf hh)⟩

theorem labels_sound {raw : Json} {ls : List LabelValue}
    (h : R.array? label? raw=some ls) : ArrayDenotes LabelDenotes raw ls :=
  array_denotes label_sound h

theorem probe_sound {raw : Json} {p : Probe} (h : probe? raw=some p) : ProbeDenotes raw p := by
  simp only [probe?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨ij,hij,M,hM,he⟩ := h
  cases he
  exact ⟨get_denotes (P := PairDenotes NormalFormRecord.IndexDenotes)
      (fun {j} {a} hh => pair_sound (P := NormalFormRecord.IndexDenotes)
        (fun {j} {n} hj => (NormalFormRecord.index_iff j n).mp hj) hh) hij,
    get_denotes matrix_sound hM⟩
theorem phase_sound {raw : Json} {p : Phase} (h : phase? raw=some p) : PhaseDenotes raw p := by
  simp only [phase?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨ls,hls,ij,hij,H,hH,rs,hrs,he⟩ := h
  cases he
  exact ⟨get_denotes labels_sound hls,
    get_denotes (P := PrefixPairDenotes NormalFormRecord.IndexDenotes)
      (fun {j} {a} hh => prefixPair_sound (P := NormalFormRecord.IndexDenotes)
        (fun {j} {n} hj => (NormalFormRecord.index_iff j n).mp hj) hh) hij,
    get_denotes matrix_sound hH,get_denotes (array_denotes matrix_sound) hrs⟩
theorem bell_sound {raw : Json} {p : Bell} (h : bell? raw=some p) : BellDenotes raw p := by
  simp only [bell?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨p,hp,m,hm,H,hH,he⟩ := h
  cases he
  exact ⟨get_denotes matrix_sound hp,get_denotes matrix_sound hm,get_denotes matrix_sound hH⟩
theorem decode_sound {raw : Json} {d : Data} (h : decode? raw=some d) : Denotes raw d := by
  simp only [decode?,bind,pure,R.bind_some_iff,Option.some.injEq] at h
  obtain ⟨v,hv,ds,hds,ls,hls,V,hV,W,hW,C,hC,D,hD,ps,hps,ph,hph,be,hbe,he⟩ := h
  cases he
  exact ⟨get_denotes version_sound hv,
    get_denotes (array_denotes shape_sound) hds,get_denotes labels_sound hls,
    get_denotes matrix_sound hV,get_denotes matrix_sound hW,get_denotes matrix_sound hC,
    get_denotes matrix_sound hD,get_denotes (array_denotes probe_sound) hps,
    get_denotes phase_sound hph,get_denotes bell_sound hbe⟩

def view (m n : ℕ) (M : SparseData) : ExactMatrix m n := fun i j => entryLookup M.entries i.val j.val
def Shape (m n : ℕ) (M : SparseData) : Prop := M.rows=m ∧ M.columns=n
instance (m n : ℕ) (M : SparseData) : Decidable (Shape m n M) := by unfold Shape; infer_instance

def Data.core (d : Data) : Core (N.dimension d.sectors) d.sectors.length :=
  ⟨view _ _ d.vectors,view _ _ d.weights,view _ _ d.coherent,view _ _ d.dephased⟩
def labels (ds : List (ℕ × ℕ)) : Fin (N.dimension ds) → Fin ds.length :=
  fun i => (N.coordinateEquiv ds i).1
def expectedLabels (ds : List (ℕ × ℕ)) : List LabelValue :=
  (N.coordinates ds).map fun p => .number (p.1.val : ℚ)
def Header (d : Data) : Prop := d.version=1 ∧ d.sectors≠[] ∧
  (∀ p∈d.sectors,0<p.1 ∧ 0<p.2) ∧ d.labels=expectedLabels d.sectors ∧
  Shape (N.dimension d.sectors) d.sectors.length d.vectors ∧
  Shape d.sectors.length d.sectors.length d.weights ∧
  Shape (N.dimension d.sectors) (N.dimension d.sectors) d.coherent ∧
  Shape (N.dimension d.sectors) (N.dimension d.sectors) d.dephased
instance (d : Data) : Decidable (Header d) := by unfold Header; infer_instance

def expectedPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a => ((List.range m).filter fun b => a<b).map fun b => (a,b)
def exchange (m : ℕ) (a b : ℕ) : ExactMatrix m m := fun i j =>
  ExactScalar.add (if i.val=a ∧ j.val=b then ExactScalar.one else ExactScalar.zero)
    (if i.val=b ∧ j.val=a then ExactScalar.one else ExactScalar.zero)
def ProbeTests (d : Data) (p : Probe) : Prop :=
  Shape (N.dimension d.sectors) (N.dimension d.sectors) p.matrix ∧
    ExactMatrix.equal? (view _ _ p.matrix)
      (encode d.core.vectors (exchange d.sectors.length p.pair.1 p.pair.2))=true
instance (d : Data) (p : Probe) : Decidable (ProbeTests d p) := by unfold ProbeTests; infer_instance

def ProbesTests (d : Data) : Prop :=
  ((d.probes.map Probe.pair).Nodup) ∧
  ((d.probes.map Probe.pair).Perm (expectedPairs d.sectors.length)) ∧
  ∀ p∈d.probes,ProbeTests d p
instance (d : Data) : Decidable (ProbesTests d) := by unfold ProbesTests; infer_instance

def half : ExactScalar := ⟨1/2,0,0,0⟩
def phaseUnit : Fin 4 → ExactScalar := ![⟨1,0,0,0⟩,⟨-1,0,0,0⟩,⟨0,0,1,0⟩,⟨0,0,-1,0⟩]
def phaseMatrix (n i j : ℕ) (u : ExactScalar) : ExactMatrix n n := fun a b =>
  scalarSum [if a.val=i ∧ b.val=i then half else ExactScalar.zero,
    if a.val=i ∧ b.val=j then ExactScalar.mul half (ExactScalar.conj u) else ExactScalar.zero,
    if a.val=j ∧ b.val=i then ExactScalar.mul half u else ExactScalar.zero,
    if a.val=j ∧ b.val=j then half else ExactScalar.zero]

def PhaseTests (p : Phase) : Prop :=
  p.indices.1<p.labels.length ∧ p.indices.2<p.labels.length ∧
  p.labels.getD p.indices.1 .null ≠ p.labels.getD p.indices.2 .null ∧
  Shape p.labels.length p.labels.length p.observable ∧
  ExactMatrix.equal? (view p.labels.length p.labels.length p.observable)
    (ExactMatrix.adjoint (view p.labels.length p.labels.length p.observable))=true ∧
  p.states.length=4 ∧
  (∀ k : Fin 4,let r := p.states.getD k.val ⟨0,0,[]⟩
    Shape p.labels.length p.labels.length r ∧
    ExactMatrix.equal? (view _ _ r) (phaseMatrix p.labels.length p.indices.1 p.indices.2 (phaseUnit k))=true) ∧
  entryLookup p.observable.entries p.indices.1 p.indices.2≠ExactScalar.zero
instance (p : Phase) : Decidable (PhaseTests p) := by unfold PhaseTests; infer_instance

def BellTests (b : Bell) : Prop := Shape 4 4 b.plus ∧ Shape 4 4 b.minus ∧ Shape 4 4 b.probe ∧
  ExactMatrix.equal? (view 4 4 b.plus) (phaseMatrix 4 0 3 (phaseUnit 0))=true ∧
  ExactMatrix.equal? (view 4 4 b.minus) (phaseMatrix 4 0 3 (phaseUnit 1))=true ∧
  ExactMatrix.equal? (view 4 4 b.probe) (exchange 4 0 3)=true
instance (b : Bell) : Decidable (BellTests b) := by unfold BellTests; infer_instance

def check (d : Data) : Bool := decide (Header d ∧ CoreTests (labels d.sectors) d.core ∧
  ProbesTests d ∧ PhaseTests d.phase ∧ BellTests d.bell)
def accepts (raw : Json) : Bool := match decode? raw with | none => false | some d => check d

def Correct (d : Data) : Prop := Header d ∧ CoreTests (labels d.sectors) d.core ∧
  ProbesTests d ∧ PhaseTests d.phase ∧ BellTests d.bell

theorem check_sound {d : Data} (h : check d=true) : Correct d := by
  unfold Correct
  exact of_decide_eq_true h

theorem accepts_sound {raw : Json} (h : accepts raw=true) : ∃ d,Denotes raw d ∧ Correct d := by
  unfold accepts at h
  cases hd : decode? raw with
  | none => simp [hd] at h
  | some d => exact ⟨d,decode_sound hd,check_sound (by simpa only [hd] using h)⟩

noncomputable section

theorem Correct.core {d : Data} (h : Correct d) : CoreTests (labels d.sectors) d.core := h.2.1

theorem Correct.densities {d : Data} (h : Correct d) :
    d.core.coherent.value.PosSemidef ∧ Matrix.trace d.core.coherent.value=1 ∧
    d.core.dephased.value.PosSemidef ∧ Matrix.trace d.core.dephased.value=1 ∧
    pinching (labels d.sectors) d.core.coherent.value=d.core.dephased.value := core_densities h.core

/-- Actual center of the complete block algebra, not supplied rank data. -/
theorem Correct.center_dimension {d : Data} (h : Correct d) :
    Module.finrank ℂ (BlockCenter.Center (labels d.sectors))=d.sectors.length := by
  have hsurj : Function.Surjective (labels d.sectors) := by
    intro a
    have hp := h.1.2.2.1 (d.sectors.get a) (List.get_mem _ _)
    let p : N.Coordinate d.sectors := ⟨a,(⟨0,hp.1⟩,⟨0,hp.2⟩)⟩
    refine ⟨(N.coordinateEquiv d.sectors).symm p,?_⟩
    simp [labels,p]
  rw [BlockCenter.finrank_center,Set.range_eq_univ.mpr hsurj,Nat.card_univ,Nat.card_fin]

/-- Reindexing is the accepted source order: sector, a, then b. -/
def coordinateMatrix (ds : List (ℕ × ℕ))
    (M : CMatrix (Fin (N.dimension ds)) (Fin (N.dimension ds))) :
    CMatrix (N.Coordinate ds) (N.Coordinate ds) := (N.flatten ds).symm M

theorem coordinateMatrix_entry (ds : List (ℕ × ℕ))
    (M : CMatrix (Fin (N.dimension ds)) (Fin (N.dimension ds))) (p q : N.Coordinate ds) :
    coordinateMatrix ds M p q=M ((N.coordinateEquiv ds).symm p) ((N.coordinateEquiv ds).symm q) := by
  have hh := congrArg (fun A : CMatrix (Fin (N.dimension ds)) (Fin (N.dimension ds)) =>
    A ((N.coordinateEquiv ds).symm p) ((N.coordinateEquiv ds).symm q))
      ((N.flatten ds).apply_symm_apply M)
  change (N.flatten ds ((N.flatten ds).symm M))
    ((N.coordinateEquiv ds).symm p) ((N.coordinateEquiv ds).symm q)=
      M ((N.coordinateEquiv ds).symm p) ((N.coordinateEquiv ds).symm q) at hh
  rw [N.flatten_entry] at hh
  simpa only [Equiv.apply_symm_apply,coordinateMatrix] using hh

def coordinateVectors {d : Data} (h : Correct d) :
    CoherentSectors.SectorVectors (fun p : N.Coordinate d.sectors => p.1) where
  matrix p a := (sectorVectors h.core).matrix ((N.coordinateEquiv d.sectors).symm p) a
  supported := by
    intro p a ha
    apply (sectorVectors h.core).supported
    simpa [labels] using ha
  normalized := by
    intro a
    exact (Equiv.sum_comp (N.coordinateEquiv d.sectors).symm
      (fun i => (sectorVectors h.core).matrix i a*star ((sectorVectors h.core).matrix i a))).trans
      ((sectorVectors h.core).normalized a)

theorem Correct.coordinate_dephased {d : Data} (h : Correct d) :
    coordinateMatrix d.sectors d.core.dephased.value=
      ((coordinateVectors h).dephased (probabilities d.core)
        (weights_nonnegative h.core) (weights_sum h.core)).matrix := by
  rw [dephased_return h.core]
  ext p q
  rw [coordinateMatrix_entry]
  rfl

theorem Correct.coordinate_pinching {d : Data} (h : Correct d) :
    pinching Sigma.fst (coordinateMatrix d.sectors d.core.coherent.value)=
      coordinateMatrix d.sectors d.core.dephased.value := by
  have hh := h.densities.2.2.2.2
  ext p q
  have he := congrArg (fun M : CMatrix (Fin (N.dimension d.sectors)) (Fin (N.dimension d.sectors)) =>
    M ((N.coordinateEquiv d.sectors).symm p) ((N.coordinateEquiv d.sectors).symm q)) hh
  change (if p.1=q.1 then coordinateMatrix d.sectors d.core.coherent.value p q else 0)=_
  rw [coordinateMatrix_entry,coordinateMatrix_entry]
  change (if labels d.sectors ((N.coordinateEquiv d.sectors).symm p)=
      labels d.sectors ((N.coordinateEquiv d.sectors).symm q)
    then d.core.coherent.value ((N.coordinateEquiv d.sectors).symm p) ((N.coordinateEquiv d.sectors).symm q)
    else 0)=d.core.dephased.value ((N.coordinateEquiv d.sectors).symm p) ((N.coordinateEquiv d.sectors).symm q) at he
  simpa only [labels,Equiv.apply_symm_apply] using he

/-- Both unnormalized wedge families retain their common q readout. -/
theorem Correct.weighted_marginals {d : Data} (h : Correct d) :
    WedgeReadouts.pairMarginal (N.A d.sectors) (N.B d.sectors)
      (coordinateMatrix d.sectors d.core.coherent.value)=
    WedgeReadouts.pairMarginal (N.A d.sectors) (N.B d.sectors)
      (coordinateMatrix d.sectors d.core.dephased.value) := by
  rw [← h.coordinate_pinching]
  exact (WedgeReadouts.pair_pinching _ _ _).symm

theorem sector_norm {α : Type*} [Fintype α] [DecidableEq α]
    (A B : α → Type*) [∀ a,Fintype (A a)] [∀ a,Fintype (B a)]
    [∀ a,DecidableEq (A a)] [∀ a,DecidableEq (B a)]
    (V : CoherentSectors.SectorVectors (fun p : WedgeReadouts.Carrier A B => p.1)) (a : α) :
    ∑ x : A a,∑ y : B a,V.matrix ⟨a,(x,y)⟩ a*star (V.matrix ⟨a,(x,y)⟩ a)=1 := by
  have hn := V.normalized a
  rw [Fintype.sum_sigma,Finset.sum_eq_single a] at hn
  · simpa only [Fintype.sum_prod_type] using hn
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro xy _
    rw [V.supported ⟨b,xy⟩ a hb,zero_mul]
  · simp

theorem weighted_dephased_trace {α : Type*} [Fintype α] [DecidableEq α]
    (A B : α → Type*) [∀ a,Fintype (A a)] [∀ a,Fintype (B a)]
    [∀ a,DecidableEq (A a)] [∀ a,DecidableEq (B a)]
    (V : CoherentSectors.SectorVectors (fun p : WedgeReadouts.Carrier A B => p.1))
    (p : α → ℝ) (hp : ∀ a,0 ≤ p a) (hs : ∑ a,p a=1) (a : α) :
    Matrix.trace (WedgeReadouts.leftMarginal A B (V.dephased p hp hs).matrix a)=(p a : ℂ) ∧
    Matrix.trace (WedgeReadouts.rightMarginal A B (V.dephased p hp hs).matrix a)=(p a : ℂ) := by
  have he (x y : WedgeReadouts.Carrier A B) :
      (V.dephased p hp hs).matrix x y=
      V.matrix x x.1*(Matrix.diagonal (fun a => (p a : ℂ))) x.1 y.1*star (V.matrix y y.1) := by
    change (V.matrix*(CoherentSectors.logicalDephased p hp hs).matrix*V.matrix.conjTranspose) x y=_
    rw [CoherentSectors.logicalDephased_matrix,V.encode_entry]
  have hm : (∑ x : A a,∑ y : B a,V.matrix ⟨a,(x,y)⟩ a*(p a : ℂ)*star (V.matrix ⟨a,(x,y)⟩ a))=(p a : ℂ) := by
    calc
      _ = (p a : ℂ)*(∑ x : A a,∑ y : B a,V.matrix ⟨a,(x,y)⟩ a*star (V.matrix ⟨a,(x,y)⟩ a)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [sector_norm A B V a,mul_one]
  have hd : (∑ x : A a,∑ y : B a,
      (V.dephased p hp hs).matrix ⟨a,(x,y)⟩ ⟨a,(x,y)⟩)=(p a : ℂ) := by
    calc
      _ = ∑ x : A a,∑ y : B a,
          V.matrix ⟨a,(x,y)⟩ a*(p a : ℂ)*star (V.matrix ⟨a,(x,y)⟩ a) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [he,Matrix.diagonal_apply_eq]
      _ = _ := hm
  constructor
  · exact hd
  · change (∑ y : B a,∑ x : A a,
      (V.dephased p hp hs).matrix ⟨a,(x,y)⟩ ⟨a,(x,y)⟩)=(p a : ℂ)
    rw [Finset.sum_comm]
    exact hd

theorem Correct.weighted_traces {d : Data} (h : Correct d) (a : N.Sector d.sectors) :
    Matrix.trace (WedgeReadouts.leftMarginal (N.A d.sectors) (N.B d.sectors)
      (coordinateMatrix d.sectors d.core.coherent.value) a)=(probabilities d.core a : ℂ) ∧
    Matrix.trace (WedgeReadouts.rightMarginal (N.A d.sectors) (N.B d.sectors)
      (coordinateMatrix d.sectors d.core.coherent.value) a)=(probabilities d.core a : ℂ) ∧
    Matrix.trace (WedgeReadouts.leftMarginal (N.A d.sectors) (N.B d.sectors)
      (coordinateMatrix d.sectors d.core.dephased.value) a)=(probabilities d.core a : ℂ) ∧
    Matrix.trace (WedgeReadouts.rightMarginal (N.A d.sectors) (N.B d.sectors)
      (coordinateMatrix d.sectors d.core.dephased.value) a)=(probabilities d.core a : ℂ) := by
  have hd := weighted_dephased_trace (N.A d.sectors) (N.B d.sectors) (coordinateVectors h)
    (probabilities d.core) (weights_nonnegative h.core) (weights_sum h.core) a
  rw [← h.coordinate_dephased] at hd
  have hm := h.weighted_marginals
  have hl := congrArg (fun z => Matrix.trace (z.1 a)) hm
  have hr := congrArg (fun z => Matrix.trace (z.2 a)) hm
  exact ⟨hl.trans hd.1,hr.trans hd.2,hd⟩

theorem exchange_formula {m : ℕ} (a b : Fin m) :
    Strictness.exchange a b=Matrix.single a b (1 : ℂ)+Matrix.single b a (1 : ℂ) := rfl

theorem exchange_value {m : ℕ} (a b : Fin m) :
    (exchange m a.val b.val).value=Strictness.exchange a b := by
  ext i j
  have hv (P : Prop) [Decidable P] :
      (if P then ExactScalar.one else ExactScalar.zero).value=(if P then (1 : ℂ) else 0) := by
    by_cases h : P <;> simp only [h,if_true,if_false,ExactScalar.value_one,ExactScalar.value_zero]
  have hab : (i.val=a.val ∧ j.val=b.val) ↔ (a=i ∧ b=j) := by
    constructor
    · rintro ⟨hi,hj⟩; exact ⟨(Fin.ext hi).symm,(Fin.ext hj).symm⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  have hba : (i.val=b.val ∧ j.val=a.val) ↔ (b=i ∧ a=j) := by
    constructor
    · rintro ⟨hi,hj⟩; exact ⟨(Fin.ext hi).symm,(Fin.ext hj).symm⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  change (ExactScalar.add
    (if i.val=a.val ∧ j.val=b.val then ExactScalar.one else ExactScalar.zero)
    (if i.val=b.val ∧ j.val=a.val then ExactScalar.one else ExactScalar.zero)).value=
      (Matrix.single a b (1 : ℂ)+Matrix.single b a (1 : ℂ)) i j
  rw [ExactScalar.value_add]
  simp only [hv,Matrix.add_apply,Matrix.single_apply]
  simp only [hab,hba]

theorem Correct.covers_pair {d : Data} (h : Correct d) (a b : Fin d.sectors.length) (hab : a<b) :
    ∃ r∈d.probes,r.pair=(a.val,b.val) := by
  have hk : (a.val,b.val)∈expectedPairs d.sectors.length := by
    simp [expectedPairs,List.mem_flatMap,List.mem_map,a.isLt,b.isLt,hab]
  have hm : (a.val,b.val)∈d.probes.map Probe.pair := (h.2.2.1.2.1.mem_iff).mpr hk
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  exact ⟨r,hr,he⟩

theorem Correct.probe_return {d : Data} (h : Correct d) (r : Probe) (hr : r∈d.probes)
    (a b : Fin d.sectors.length) (he : r.pair=(a.val,b.val)) :
    (view (N.dimension d.sectors) (N.dimension d.sectors) r.matrix).value=
      (sectorVectors h.core).observable a b := by
  have hp := h.2.2.1.2.2 r hr
  have hh := ExactMatrix.equal_sound hp.2
  rw [encode_matrix,he,exchange_value] at hh
  exact hh

theorem Correct.canonical_gap {d : Data} (h : Correct d) (a b : Fin d.sectors.length) (hab : a<b) :
    ∃ r∈d.probes,r.pair=(a.val,b.val) ∧
      (view (N.dimension d.sectors) (N.dimension d.sectors) r.matrix).value.IsHermitian ∧
      Matrix.trace ((d.core.coherent.value-d.core.dephased.value)*
        (view (N.dimension d.sectors) (N.dimension d.sectors) r.matrix).value)=
          ((2*Real.sqrt (probabilities d.core a*probabilities d.core b) : ℝ) : ℂ) := by
  obtain ⟨r,hr,he⟩ := h.covers_pair a b hab
  refine ⟨r,hr,he,?_,?_⟩
  · rw [h.probe_return r hr a b he]
    exact (sectorVectors h.core).observable_hermitian a b
  · rw [h.probe_return r hr a b he,coherent_return h.core,dephased_return h.core,
      Matrix.sub_mul,Matrix.trace_sub]
    exact (sectorVectors h.core).canonical_complex_gap _ _ _ a b (ne_of_lt hab)

/-- The gap vanishes at zero weights; strictness needs BOTH weights positive. -/
theorem Correct.strict_when_positive {d : Data} (h : Correct d) (a b : Fin d.sectors.length)
    (hab : a≠b) (ha : 0<probabilities d.core a) (hb : 0<probabilities d.core b) :
    ¬ Strictness.Factors (labels d.sectors) ((sectorVectors h.core).observable a b) :=
  (sectorVectors h.core).canonical_observable_strict (probabilities d.core)
    (weights_nonnegative h.core) (weights_sum h.core) a b hab ha hb

end

noncomputable section

theorem phaseUnit_norm (k : Fin 4) : star (phaseUnit k).value*(phaseUnit k).value=1 := by
  fin_cases k <;> norm_num [phaseUnit,ExactScalar.value,Complex.star_def]

theorem phaseMatrix_value (n : ℕ) (i j : Fin n) (u : ExactScalar) :
    (phaseMatrix n i.val j.val u).value=
      PhaseStates.embedding i j*PhaseStates.phaseMatrix u.value*(PhaseStates.embedding i j).conjTranspose := by
  ext a b
  rw [PhaseStates.embedding_entry]
  change (scalarSum [_,_,_,_]).value=_
  rw [scalarSum_value]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [apply_ite,ExactScalar.value_zero,ExactScalar.value_mul,ExactScalar.value_conj]
  by_cases hai : a=i <;> by_cases haj : a=j <;>
    by_cases hbi : b=i <;> by_cases hbj : b=j <;>
    simp_all [half,ExactScalar.value,PhaseStates.phaseMatrix,Fin.val_inj] <;> ring

def phaseI (p : Phase) (h : PhaseTests p) : Fin p.labels.length := ⟨p.indices.1,h.1⟩
def phaseJ (p : Phase) (h : PhaseTests p) : Fin p.labels.length := ⟨p.indices.2,h.2.1⟩
def phaseLabels (p : Phase) : Fin p.labels.length → LabelValue := p.labels.get

theorem phase_labels_ne {p : Phase} (h : PhaseTests p) :
    phaseLabels p (phaseI p h)≠phaseLabels p (phaseJ p h) := by
  have hh := h.2.2.1
  simpa [phaseLabels,phaseI,phaseJ,List.getD_eq_getElem?_getD,h.1,h.2.1] using hh

theorem phase_indices_ne {p : Phase} (h : PhaseTests p) : phaseI p h≠phaseJ p h :=
  fun he => phase_labels_ne h (congrArg (phaseLabels p) he)

def phaseDensity (p : Phase) (h : PhaseTests p) (k : Fin 4) : Density (Fin p.labels.length) :=
  PhaseStates.state (phaseI p h) (phaseJ p h) (phase_indices_ne h) (phaseUnit k).value (phaseUnit_norm k)
def phaseSupplied (p : Phase) (k : Fin 4) : ExactMatrix p.labels.length p.labels.length :=
  view _ _ (p.states.getD k.val ⟨0,0,[]⟩)
def phaseObservable (p : Phase) : ExactMatrix p.labels.length p.labels.length := view _ _ p.observable

theorem phase_return {p : Phase} (h : PhaseTests p) (k : Fin 4) :
    (phaseSupplied p k).value=(phaseDensity p h k).matrix := by
  have hh := ExactMatrix.equal_sound (h.2.2.2.2.2.2.1 k).2
  exact hh.trans ((phaseMatrix_value _ (phaseI p h) (phaseJ p h) (phaseUnit k)).trans
    (PhaseStates.state_matrix _ _ _ _ _).symm)

theorem phase_hermitian {p : Phase} (h : PhaseTests p) : (phaseObservable p).value.IsHermitian :=
  (by simpa only [phaseObservable,ExactMatrix.value_adjoint] using
    (ExactMatrix.equal_sound h.2.2.2.2.1).symm)

theorem phase_cross_nonzero {p : Phase} (h : PhaseTests p) :
    (phaseObservable p).value (phaseI p h) (phaseJ p h)≠0 := by
  intro he
  apply h.2.2.2.2.2.2.2
  apply ExactScalar.value_injective
  simpa only [phaseObservable,ExactMatrix.value,view,phaseI,phaseJ,ExactScalar.value_zero] using he

theorem phase_same_q {p : Phase} (h : PhaseTests p) (k l : Fin 4) :
    pinching (phaseLabels p) (phaseSupplied p k).value=
      pinching (phaseLabels p) (phaseSupplied p l).value := by
  rw [phase_return h,phase_return h]
  exact PhaseStates.pinched_states _ _ _ (phase_labels_ne h) (phase_indices_ne h) _ _ _ _

/-- Complex trace identities, with the SOURCE sign in the imaginary quadrature. -/
theorem phase_quadratures {p : Phase} (h : PhaseTests p) :
    Matrix.trace ((phaseSupplied p 0).value*(phaseObservable p).value)-
      Matrix.trace ((phaseSupplied p 1).value*(phaseObservable p).value)=
        ((2*((phaseObservable p).value (phaseI p h) (phaseJ p h)).re : ℝ) : ℂ) ∧
    Matrix.trace ((phaseSupplied p 2).value*(phaseObservable p).value)-
      Matrix.trace ((phaseSupplied p 3).value*(phaseObservable p).value)=
        ((-2*((phaseObservable p).value (phaseI p h) (phaseJ p h)).im : ℝ) : ℂ) := by
  have hj : (phaseObservable p).value (phaseJ p h) (phaseI p h)=
      star ((phaseObservable p).value (phaseI p h) (phaseJ p h)) :=
    (congrArg (fun H : CMatrix (Fin p.labels.length) (Fin p.labels.length) =>
      H (phaseJ p h) (phaseI p h)) (phase_hermitian h)).symm
  simp_rw [phase_return h]
  change _ ∧ _
  have hu0 : (phaseUnit (0 : Fin 4)).value=(1 : ℂ) := by
    change ExactScalar.value ⟨1,0,0,0⟩=1
    norm_num [ExactScalar.value]
  have hu1 : (phaseUnit (1 : Fin 4)).value=(-1 : ℂ) := by
    change ExactScalar.value ⟨-1,0,0,0⟩ = -1
    norm_num [ExactScalar.value]
  have hu2 : (phaseUnit (2 : Fin 4)).value=Complex.I := by
    change ExactScalar.value ⟨0,0,1,0⟩=Complex.I
    norm_num [ExactScalar.value]
  have hu3 : (phaseUnit (3 : Fin 4)).value= -Complex.I := by
    change ExactScalar.value ⟨0,0,-1,0⟩ = -Complex.I
    norm_num [ExactScalar.value]
  simp only [phaseDensity,PhaseStates.trace_expectation,hj,hu0,hu1,hu2,hu3]
  constructor <;> apply Complex.ext <;>
    norm_num [phaseUnit,ExactScalar.value,Complex.div_re,Complex.div_im,Complex.star_def] <;> ring

theorem phase_actual_split {p : Phase} (h : PhaseTests p) :
    Matrix.trace ((phaseSupplied p 0).value*(phaseObservable p).value)≠
      Matrix.trace ((phaseSupplied p 1).value*(phaseObservable p).value) ∨
    Matrix.trace ((phaseSupplied p 2).value*(phaseObservable p).value)≠
      Matrix.trace ((phaseSupplied p 3).value*(phaseObservable p).value) := by
  by_contra hh
  push_neg at hh
  obtain ⟨hr,hi⟩ := phase_quadratures h
  rw [hh.1,sub_self] at hr
  rw [hh.2,sub_self] at hi
  apply phase_cross_nonzero h
  apply Complex.ext
  · have := congrArg Complex.re hr
    norm_num at this ⊢
    linarith
  · have := congrArg Complex.re hi
    norm_num at this ⊢
    linarith

theorem phase_strict {p : Phase} (h : PhaseTests p) :
    ¬ Strictness.Factors (phaseLabels p) (phaseObservable p).value :=
  (Strictness.strict_iff_cross_sector _ _ (phase_hermitian h)).mpr
    ⟨phaseI p h,phaseJ p h,phase_labels_ne h,phase_cross_nonzero h⟩

def bellLeft (M : CMatrix (Fin 4) (Fin 4)) : CMatrix (Fin 2) (Fin 2) :=
  fun i j => ∑ k : Fin 2,M (finProdFinEquiv (i,k)) (finProdFinEquiv (j,k))
def bellRight (M : CMatrix (Fin 4) (Fin 4)) : CMatrix (Fin 2) (Fin 2) :=
  fun i j => ∑ k : Fin 2,M (finProdFinEquiv (k,i)) (finProdFinEquiv (k,j))

def bellDensity (k : Fin 2) : Density (Fin 4) :=
  PhaseStates.state (0 : Fin 4) 3 (by decide) (phaseUnit k.castSucc.castSucc).value
    (phaseUnit_norm k.castSucc.castSucc)

theorem bell_return {b : Bell} (h : BellTests b) :
    (view 4 4 b.plus).value=(bellDensity 0).matrix ∧
    (view 4 4 b.minus).value=(bellDensity 1).matrix ∧
    (view 4 4 b.probe).value=Strictness.exchange (0 : Fin 4) 3 := by
  refine ⟨?_,?_,?_⟩
  · exact (ExactMatrix.equal_sound h.2.2.2.1).trans
      ((phaseMatrix_value 4 0 3 (phaseUnit 0)).trans (PhaseStates.state_matrix _ _ _ _ _).symm)
  · exact (ExactMatrix.equal_sound h.2.2.2.2.1).trans
      ((phaseMatrix_value 4 0 3 (phaseUnit 1)).trans (PhaseStates.state_matrix _ _ _ _ _).symm)
  · exact (ExactMatrix.equal_sound h.2.2.2.2.2).trans (exchange_value (0 : Fin 4) 3)

theorem bell_marginals (u : ExactScalar) :
    bellLeft (phaseMatrix 4 0 3 u).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellRight (phaseMatrix 4 0 3 u).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [bellLeft,bellRight,Fin.sum_univ_succ,phaseMatrix,ExactMatrix.value,
      scalarSum,ExactScalar.add,ExactScalar.zero,scalarSum_value,ExactScalar.value_mul,ExactScalar.value_conj,half,ExactScalar.value,
      Matrix.smul_apply,Matrix.one_apply,finProdFinEquiv]

theorem bell_controls {b : Bell} (h : BellTests b) :
    (view 4 4 b.plus).value.PosSemidef ∧ Matrix.trace (view 4 4 b.plus).value=1 ∧
    (view 4 4 b.minus).value.PosSemidef ∧ Matrix.trace (view 4 4 b.minus).value=1 ∧
    pinching (fun _ : Fin 4 => (0 : Fin 1)) (view 4 4 b.plus).value=(view 4 4 b.plus).value ∧
    pinching (fun _ : Fin 4 => (0 : Fin 1)) (view 4 4 b.minus).value=(view 4 4 b.minus).value ∧
    bellLeft (view 4 4 b.plus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellLeft (view 4 4 b.minus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellRight (view 4 4 b.plus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellRight (view 4 4 b.minus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    (view 4 4 b.probe).value.IsHermitian ∧
    Matrix.trace ((view 4 4 b.plus).value*(view 4 4 b.probe).value)=1 ∧
    Matrix.trace ((view 4 4 b.minus).value*(view 4 4 b.probe).value)= -1 := by
  have hr := bell_return h
  have hplus := ExactMatrix.equal_sound h.2.2.2.1
  have hminus := ExactMatrix.equal_sound h.2.2.2.2.1
  refine ⟨hr.1.symm ▸ (bellDensity 0).positive,hr.1.symm ▸ (bellDensity 0).trace_one,
    hr.2.1.symm ▸ (bellDensity 1).positive,hr.2.1.symm ▸ (bellDensity 1).trace_one,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · ext i j; simp [pinching,Sbtq.recordPinch]
  · ext i j; simp [pinching,Sbtq.recordPinch]
  · rw [hplus]; exact (bell_marginals _).1
  · rw [hminus]; exact (bell_marginals _).1
  · rw [hplus]; exact (bell_marginals _).2
  · rw [hminus]; exact (bell_marginals _).2
  · rw [hr.2.2]; exact Strictness.exchange_hermitian _ _
  · rw [hr.1,hr.2.2]
    rw [exchange_formula]
    simp [bellDensity,PhaseStates.trace_expectation,Matrix.single_apply,
      phaseUnit,ExactScalar.value,Complex.star_def]
  · rw [hr.2.1,hr.2.2]
    rw [exchange_formula]
    simp [bellDensity,PhaseStates.trace_expectation,Matrix.single_apply,
      phaseUnit,ExactScalar.value,Complex.star_def]

/-- Full matrix/density/observable soundness endpoint. The algebra has its
actual center; the phase and Bell experiments have separate carriers/readouts. -/
theorem accepts_mathematics {raw : Json} (h : accepts raw=true) :
    ∃ d,∃ hc : Correct d,Denotes raw d ∧
      d.core.coherent.value.PosSemidef ∧ Matrix.trace d.core.coherent.value=1 ∧
      d.core.dephased.value.PosSemidef ∧ Matrix.trace d.core.dephased.value=1 ∧
      pinching (labels d.sectors) d.core.coherent.value=d.core.dephased.value ∧
      Module.finrank ℂ (BlockCenter.Center (labels d.sectors))=d.sectors.length ∧
      (∀ k : Fin 4,(phaseSupplied d.phase k).value=(phaseDensity d.phase hc.2.2.2.1 k).matrix) ∧
      (∀ k l : Fin 4,pinching (phaseLabels d.phase) (phaseSupplied d.phase k).value=
        pinching (phaseLabels d.phase) (phaseSupplied d.phase l).value) ∧
      ¬ Strictness.Factors (phaseLabels d.phase) (phaseObservable d.phase).value := by
  obtain ⟨d,hd,hc⟩ := accepts_sound h
  refine ⟨d,hc,hd,hc.densities.1,hc.densities.2.1,hc.densities.2.2.1,
    hc.densities.2.2.2.1,hc.densities.2.2.2.2,hc.center_dimension,?_,?_,?_⟩
  · exact phase_return hc.2.2.2.1
  · exact phase_same_q hc.2.2.2.1
  · exact phase_strict hc.2.2.2.1

end
end SixBirdsQGGR.Certificate.StrictnessRecord

namespace SixBirdsQGGR.Certificate.StrictnessRecord
open scoped BigOperators Matrix
noncomputable section

/-- The actual full unit family used by the source's commutator columns. -/
def sourceUnits {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (ls : ι → X) : Set (CMatrix ι ι) :=
  {U | ∃ i j,ls i=ls j ∧ U=Matrix.single i j 1}

theorem source_units_generate {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (ls : ι → X) : Algebra.adjoin ℂ (sourceUnits ls)=BlockCenter.blockAlgebra ls := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro U ⟨i,j,hij,rfl⟩
    exact BlockCenter.single_mem ls i j hij
  · intro M hM
    have he : M=∑ i,∑ j,M i j • Matrix.single i j (1 : ℂ) := by
      ext p q
      simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,ite_and]
    rw [he]
    apply Subalgebra.sum_mem
    intro i _
    apply Subalgebra.sum_mem
    intro j _
    by_cases hij : ls i=ls j
    · have hu : Matrix.single i j (1 : ℂ)∈Algebra.adjoin ℂ (sourceUnits ls) :=
        Algebra.subset_adjoin (show Matrix.single i j (1 : ℂ)∈sourceUnits ls from ⟨i,j,hij,rfl⟩)
      exact Subalgebra.smul_mem _ hu _
    · rw [hM i j hij,zero_smul]
      exact Subalgebra.zero_mem _

/-- The column-stack/flatten reshaping changes no zero constraint. This is
actual commutator-kernel membership, independent of any SymPy rank routine. -/
theorem source_center_constraints {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (ls : ι → X) (M : BlockCenter.blockAlgebra ls) :
    M∈BlockCenter.Center ls ↔
      ∀ i j,ls i=ls j → (M : CMatrix ι ι)*Matrix.single i j 1-
        Matrix.single i j 1*(M : CMatrix ι ι)=0 := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hc i j hij
    apply sub_eq_zero.mpr
    exact (congrArg (fun z : BlockCenter.blockAlgebra ls => (z : CMatrix ι ι))
      (hc ⟨Matrix.single i j 1,BlockCenter.single_mem ls i j hij⟩)).symm
  · intro hc N
    have hle : BlockCenter.blockAlgebra ls≤
        Subalgebra.centralizer ℂ ({(M : CMatrix ι ι)} : Set (CMatrix ι ι)) := by
      apply le_trans (le_of_eq (source_units_generate ls).symm)
      apply Algebra.adjoin_le
      rintro U ⟨i,j,hij,rfl⟩
      apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      intro H hH
      have hh : H=(M : CMatrix ι ι) := Set.mem_singleton_iff.mp hH
      subst H
      exact sub_eq_zero.mp (hc i j hij)
    apply Subtype.ext
    exact (((Subalgebra.mem_centralizer_iff ℂ).mp (hle N.property))
      (M : CMatrix ι ι) (Set.mem_singleton _)).symm

/-- Explicit pure-state and weighted-mixture returns are consequences, never
fields of the input record. -/
theorem Correct.original_state_construction {d : Data} (h : Correct d) :
    d.core.coherent.value=Matrix.vecMulVec ((sectorVectors h.core).superposition (probabilities d.core))
      (star ((sectorVectors h.core).superposition (probabilities d.core))) ∧
    d.core.dephased.value=∑ a,(probabilities d.core a : ℂ) •
      Matrix.vecMulVec (fun i => d.core.vectors.value i a) (fun j => star (d.core.vectors.value j a)) := by
  constructor
  · rw [coherent_return h.core]
    exact (sectorVectors h.core).coherent_outer _ _ _
  · rw [dephased_return h.core]
    exact (sectorVectors h.core).dephased_sum _ _ _

end
end SixBirdsQGGR.Certificate.StrictnessRecord

namespace SixBirdsQGGR.Certificate.StrictnessRecord.Controls

/-- Uniform weights 1/3 need sqrt(1/3) for individual amplitudes, but the
supplied coherent matrix and every inferred pair coefficient are rational. -/
def uniformThird : Core 3 3 :=
  ⟨ExactMatrix.identity 3,
    (fun a b => if a=b then ⟨1/3,0,0,0⟩ else ExactScalar.zero),
    (fun _ _ => ⟨1/3,0,0,0⟩),
    (fun a b => if a=b then ⟨1/3,0,0,0⟩ else ExactScalar.zero)⟩
theorem uniformThird_checked : coreCheck (fun a : Fin 3 => a) uniformThird=true := by decide +kernel

/-- Endpoint/zero-weight input: there is no forced strict canonical gap. -/
def zeroWeight : Core 2 2 :=
  ⟨ExactMatrix.identity 2,
    (fun a b => if a=0 ∧ b=0 then ExactScalar.one else ExactScalar.zero),
    (fun a b => if a=0 ∧ b=0 then ExactScalar.one else ExactScalar.zero),
    (fun a b => if a=0 ∧ b=0 then ExactScalar.one else ExactScalar.zero)⟩
theorem zeroWeight_checked : coreCheck (fun a : Fin 2 => a) zeroWeight=true := by decide +kernel

end SixBirdsQGGR.Certificate.StrictnessRecord.Controls

namespace SixBirdsQGGR.Certificate.StrictnessRecord
open Lean
noncomputable section

/-- Bind each finite view to the accepted independent sparse-matrix denotation;
this prevents a carrier-only identification of the original matrix entries. -/
theorem view_denotes {raw : Json} {M : SparseData} {m n : ℕ}
    (hd : MatrixDenotes raw M) (hs : Shape m n M) : MatrixOnDenotes raw (view m n M) := by
  rcases M with ⟨r,c,es⟩
  obtain ⟨rfl,rfl⟩ := hs
  exact ⟨es,hd,rfl⟩

theorem view_original_sum {raw : Json} {M : SparseData} {m n : ℕ}
    (hd : MatrixDenotes raw M) (hs : Shape m n M) (i : Fin m) (j : Fin n) :
    (view m n M).value i j=entrySum M.entries i.val j.val := by
  rcases M with ⟨r,c,es⟩
  obtain ⟨rfl,rfl⟩ := hs
  exact (SparseData.mk r c es).matrix_sum hd.valid i j

theorem expectedLabels_entry (ds : List (ℕ × ℕ)) (i : Fin (N.dimension ds)) :
    (expectedLabels ds).getD i.val .null=.number ((labels ds i).val : ℚ) := by
  have he := congrArg (fun p : N.Coordinate ds => LabelValue.number (p.1.val : ℚ))
    (N.coordinateEquiv_apply ds i).symm
  simpa [expectedLabels,labels,List.getD_eq_getElem?_getD,dimension_coordinates] using he

theorem Correct.labels_entry {d : Data} (h : Correct d) (i : Fin (N.dimension d.sectors)) :
    d.labels.getD i.val .null=.number ((labels d.sectors i).val : ℚ) := by
  rw [h.1.2.2.2.1]
  exact expectedLabels_entry _ _

/-- Original contiguous labels induce exactly the native pinching partition. -/
theorem Correct.labels_equal_iff {d : Data} (h : Correct d)
    (i j : Fin (N.dimension d.sectors)) :
    d.labels.getD i.val .null=d.labels.getD j.val .null ↔ labels d.sectors i=labels d.sectors j := by
  rw [h.labels_entry i,h.labels_entry j,LabelValue.number.injEq]
  constructor
  · intro he
    apply Fin.ext
    exact_mod_cast he
  · intro he
    rw [he]

end
end SixBirdsQGGR.Certificate.StrictnessRecord


/-! P4748 SOURCE-ONLY frozen AST transcription. Append to StrictnessRecords.lean
or import its root-qualified owner. No runtime or parser-byte equivalence claim. -/
namespace SixBirdsQGGR.Certificate.StrictnessRecord.Original
open Lean
open scoped BigOperators Matrix

def vectors : SparseData := ⟨8,3,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨1,0,⟨0,0,(1/2),0⟩⟩, ⟨2,0,⟨(1/2),0,0,0⟩⟩, ⟨3,0,⟨0,0,(-1/2),0⟩⟩, ⟨4,1,⟨(3/5),0,0,0⟩⟩, ⟨5,1,⟨0,0,(4/5),0⟩⟩, ⟨6,2,⟨0,(1/2),0,0⟩⟩, ⟨7,2,⟨0,0,0,(-1/2)⟩⟩]⟩
def rawVectors : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "1/2", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "-1/2", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨1,0⟩, .arr #[.str "3/5", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "4/5", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "1/2", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/2"]]])]
theorem decode_vectors : matrix? rawVectors=some vectors := by decide +kernel

def weights : SparseData := ⟨3,3,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨1,1,⟨(1/4),0,0,0⟩⟩, ⟨2,2,⟨(1/4),0,0,0⟩⟩]⟩
def rawWeights : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/4", .str "0", .str "0", .str "0"]]])]
theorem decode_weights : matrix? rawWeights=some weights := by decide +kernel

def coherent : SparseData := ⟨8,8,[⟨0,0,⟨(1/8),0,0,0⟩⟩, ⟨0,1,⟨0,0,(-1/8),0⟩⟩, ⟨0,2,⟨(1/8),0,0,0⟩⟩, ⟨0,3,⟨0,0,(1/8),0⟩⟩, ⟨0,4,⟨0,(3/40),0,0⟩⟩, ⟨0,5,⟨0,0,0,(-1/10)⟩⟩, ⟨0,6,⟨(1/8),0,0,0⟩⟩, ⟨0,7,⟨0,0,(1/8),0⟩⟩, ⟨1,0,⟨0,0,(1/8),0⟩⟩, ⟨1,1,⟨(1/8),0,0,0⟩⟩, ⟨1,2,⟨0,0,(1/8),0⟩⟩, ⟨1,3,⟨(-1/8),0,0,0⟩⟩, ⟨1,4,⟨0,0,0,(3/40)⟩⟩, ⟨1,5,⟨0,(1/10),0,0⟩⟩, ⟨1,6,⟨0,0,(1/8),0⟩⟩, ⟨1,7,⟨(-1/8),0,0,0⟩⟩, ⟨2,0,⟨(1/8),0,0,0⟩⟩, ⟨2,1,⟨0,0,(-1/8),0⟩⟩, ⟨2,2,⟨(1/8),0,0,0⟩⟩, ⟨2,3,⟨0,0,(1/8),0⟩⟩, ⟨2,4,⟨0,(3/40),0,0⟩⟩, ⟨2,5,⟨0,0,0,(-1/10)⟩⟩, ⟨2,6,⟨(1/8),0,0,0⟩⟩, ⟨2,7,⟨0,0,(1/8),0⟩⟩, ⟨3,0,⟨0,0,(-1/8),0⟩⟩, ⟨3,1,⟨(-1/8),0,0,0⟩⟩, ⟨3,2,⟨0,0,(-1/8),0⟩⟩, ⟨3,3,⟨(1/8),0,0,0⟩⟩, ⟨3,4,⟨0,0,0,(-3/40)⟩⟩, ⟨3,5,⟨0,(-1/10),0,0⟩⟩, ⟨3,6,⟨0,0,(-1/8),0⟩⟩, ⟨3,7,⟨(1/8),0,0,0⟩⟩, ⟨4,0,⟨0,(3/40),0,0⟩⟩, ⟨4,1,⟨0,0,0,(-3/40)⟩⟩, ⟨4,2,⟨0,(3/40),0,0⟩⟩, ⟨4,3,⟨0,0,0,(3/40)⟩⟩, ⟨4,4,⟨(9/100),0,0,0⟩⟩, ⟨4,5,⟨0,0,(-3/25),0⟩⟩, ⟨4,6,⟨0,(3/40),0,0⟩⟩, ⟨4,7,⟨0,0,0,(3/40)⟩⟩, ⟨5,0,⟨0,0,0,(1/10)⟩⟩, ⟨5,1,⟨0,(1/10),0,0⟩⟩, ⟨5,2,⟨0,0,0,(1/10)⟩⟩, ⟨5,3,⟨0,(-1/10),0,0⟩⟩, ⟨5,4,⟨0,0,(3/25),0⟩⟩, ⟨5,5,⟨(4/25),0,0,0⟩⟩, ⟨5,6,⟨0,0,0,(1/10)⟩⟩, ⟨5,7,⟨0,(-1/10),0,0⟩⟩, ⟨6,0,⟨(1/8),0,0,0⟩⟩, ⟨6,1,⟨0,0,(-1/8),0⟩⟩, ⟨6,2,⟨(1/8),0,0,0⟩⟩, ⟨6,3,⟨0,0,(1/8),0⟩⟩, ⟨6,4,⟨0,(3/40),0,0⟩⟩, ⟨6,5,⟨0,0,0,(-1/10)⟩⟩, ⟨6,6,⟨(1/8),0,0,0⟩⟩, ⟨6,7,⟨0,0,(1/8),0⟩⟩, ⟨7,0,⟨0,0,(-1/8),0⟩⟩, ⟨7,1,⟨(-1/8),0,0,0⟩⟩, ⟨7,2,⟨0,0,(-1/8),0⟩⟩, ⟨7,3,⟨(1/8),0,0,0⟩⟩, ⟨7,4,⟨0,0,0,(-3/40)⟩⟩, ⟨7,5,⟨0,(-1/10),0,0⟩⟩, ⟨7,6,⟨0,0,(-1/8),0⟩⟩, ⟨7,7,⟨(1/8),0,0,0⟩⟩]⟩
def rawCoherent : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "3/40", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/10"]], .arr #[.num ⟨0,0⟩, .num ⟨6,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "-1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "0", .str "3/40"]], .arr #[.num ⟨1,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "1/10", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨7,0⟩, .arr #[.str "-1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "3/40", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/10"]], .arr #[.num ⟨2,0⟩, .num ⟨6,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "-1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-3/40"]], .arr #[.num ⟨3,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "-1/10", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨7,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "3/40", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-3/40"]], .arr #[.num ⟨4,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "3/40", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "0", .str "3/40"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "9/100", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "-3/25", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "3/40", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "0", .str "3/40"]], .arr #[.num ⟨5,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/10"]], .arr #[.num ⟨5,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "1/10", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/10"]], .arr #[.num ⟨5,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "-1/10", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "3/25", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "4/25", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/10"]], .arr #[.num ⟨5,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "-1/10", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨0,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨2,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "3/40", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/10"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨1,0⟩, .arr #[.str "-1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨3,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-3/40"]], .arr #[.num ⟨7,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "-1/10", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]]])]
theorem decode_coherent : matrix? rawCoherent=some coherent := by decide +kernel

def dephased : SparseData := ⟨8,8,[⟨0,0,⟨(1/8),0,0,0⟩⟩, ⟨0,1,⟨0,0,(-1/8),0⟩⟩, ⟨0,2,⟨(1/8),0,0,0⟩⟩, ⟨0,3,⟨0,0,(1/8),0⟩⟩, ⟨1,0,⟨0,0,(1/8),0⟩⟩, ⟨1,1,⟨(1/8),0,0,0⟩⟩, ⟨1,2,⟨0,0,(1/8),0⟩⟩, ⟨1,3,⟨(-1/8),0,0,0⟩⟩, ⟨2,0,⟨(1/8),0,0,0⟩⟩, ⟨2,1,⟨0,0,(-1/8),0⟩⟩, ⟨2,2,⟨(1/8),0,0,0⟩⟩, ⟨2,3,⟨0,0,(1/8),0⟩⟩, ⟨3,0,⟨0,0,(-1/8),0⟩⟩, ⟨3,1,⟨(-1/8),0,0,0⟩⟩, ⟨3,2,⟨0,0,(-1/8),0⟩⟩, ⟨3,3,⟨(1/8),0,0,0⟩⟩, ⟨4,4,⟨(9/100),0,0,0⟩⟩, ⟨4,5,⟨0,0,(-3/25),0⟩⟩, ⟨5,4,⟨0,0,(3/25),0⟩⟩, ⟨5,5,⟨(4/25),0,0,0⟩⟩, ⟨6,6,⟨(1/8),0,0,0⟩⟩, ⟨6,7,⟨0,0,(1/8),0⟩⟩, ⟨7,6,⟨0,0,(-1/8),0⟩⟩, ⟨7,7,⟨(1/8),0,0,0⟩⟩]⟩
def rawDephased : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨3,0⟩, .arr #[.str "-1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨1,0⟩, .arr #[.str "-1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩, .arr #[.str "9/100", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "-3/25", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "3/25", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨5,0⟩, .arr #[.str "4/25", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨6,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "1/8", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "-1/8", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨7,0⟩, .arr #[.str "1/8", .str "0", .str "0", .str "0"]]])]
theorem decode_dephased : matrix? rawDephased=some dephased := by decide +kernel

def probe0 : SparseData := ⟨8,8,[⟨0,4,⟨(3/10),0,0,0⟩⟩, ⟨0,5,⟨0,0,(-2/5),0⟩⟩, ⟨1,4,⟨0,0,(3/10),0⟩⟩, ⟨1,5,⟨(2/5),0,0,0⟩⟩, ⟨2,4,⟨(3/10),0,0,0⟩⟩, ⟨2,5,⟨0,0,(-2/5),0⟩⟩, ⟨3,4,⟨0,0,(-3/10),0⟩⟩, ⟨3,5,⟨(-2/5),0,0,0⟩⟩, ⟨4,0,⟨(3/10),0,0,0⟩⟩, ⟨4,1,⟨0,0,(-3/10),0⟩⟩, ⟨4,2,⟨(3/10),0,0,0⟩⟩, ⟨4,3,⟨0,0,(3/10),0⟩⟩, ⟨5,0,⟨0,0,(2/5),0⟩⟩, ⟨5,1,⟨(2/5),0,0,0⟩⟩, ⟨5,2,⟨0,0,(2/5),0⟩⟩, ⟨5,3,⟨(-2/5),0,0,0⟩⟩]⟩
def rawProbe0 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨4,0⟩, .arr #[.str "3/10", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "-2/5", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "3/10", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨5,0⟩, .arr #[.str "2/5", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨4,0⟩, .arr #[.str "3/10", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "-2/5", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "-3/10", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨5,0⟩, .arr #[.str "-2/5", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨0,0⟩, .arr #[.str "3/10", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "-3/10", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨2,0⟩, .arr #[.str "3/10", .str "0", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "3/10", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "2/5", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨1,0⟩, .arr #[.str "2/5", .str "0", .str "0", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "2/5", .str "0"]], .arr #[.num ⟨5,0⟩, .num ⟨3,0⟩, .arr #[.str "-2/5", .str "0", .str "0", .str "0"]]])]
theorem decode_probe0 : matrix? rawProbe0=some probe0 := by decide +kernel

def probe1 : SparseData := ⟨8,8,[⟨0,6,⟨0,(1/4),0,0⟩⟩, ⟨0,7,⟨0,0,0,(1/4)⟩⟩, ⟨1,6,⟨0,0,0,(1/4)⟩⟩, ⟨1,7,⟨0,(-1/4),0,0⟩⟩, ⟨2,6,⟨0,(1/4),0,0⟩⟩, ⟨2,7,⟨0,0,0,(1/4)⟩⟩, ⟨3,6,⟨0,0,0,(-1/4)⟩⟩, ⟨3,7,⟨0,(1/4),0,0⟩⟩, ⟨6,0,⟨0,(1/4),0,0⟩⟩, ⟨6,1,⟨0,0,0,(-1/4)⟩⟩, ⟨6,2,⟨0,(1/4),0,0⟩⟩, ⟨6,3,⟨0,0,0,(1/4)⟩⟩, ⟨7,0,⟨0,0,0,(-1/4)⟩⟩, ⟨7,1,⟨0,(-1/4),0,0⟩⟩, ⟨7,2,⟨0,0,0,(-1/4)⟩⟩, ⟨7,3,⟨0,(1/4),0,0⟩⟩]⟩
def rawProbe1 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "1/4", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/4"]], .arr #[.num ⟨1,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/4"]], .arr #[.num ⟨1,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "-1/4", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "1/4", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/4"]], .arr #[.num ⟨3,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/4"]], .arr #[.num ⟨3,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "1/4", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "1/4", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/4"]], .arr #[.num ⟨6,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "1/4", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "0", .str "0", .str "1/4"]], .arr #[.num ⟨7,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/4"]], .arr #[.num ⟨7,0⟩, .num ⟨1,0⟩, .arr #[.str "0", .str "-1/4", .str "0", .str "0"]], .arr #[.num ⟨7,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-1/4"]], .arr #[.num ⟨7,0⟩, .num ⟨3,0⟩, .arr #[.str "0", .str "1/4", .str "0", .str "0"]]])]
theorem decode_probe1 : matrix? rawProbe1=some probe1 := by decide +kernel

def probe2 : SparseData := ⟨8,8,[⟨4,6,⟨0,(3/10),0,0⟩⟩, ⟨4,7,⟨0,0,0,(3/10)⟩⟩, ⟨5,6,⟨0,0,0,(2/5)⟩⟩, ⟨5,7,⟨0,(-2/5),0,0⟩⟩, ⟨6,4,⟨0,(3/10),0,0⟩⟩, ⟨6,5,⟨0,0,0,(-2/5)⟩⟩, ⟨7,4,⟨0,0,0,(-3/10)⟩⟩, ⟨7,5,⟨0,(-2/5),0,0⟩⟩]⟩
def rawProbe2 : Json := Json.mkObj [("shape", .arr #[.num ⟨8,0⟩, .num ⟨8,0⟩]), ("entries", .arr #[.arr #[.num ⟨4,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "3/10", .str "0", .str "0"]], .arr #[.num ⟨4,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "0", .str "0", .str "3/10"]], .arr #[.num ⟨5,0⟩, .num ⟨6,0⟩, .arr #[.str "0", .str "0", .str "0", .str "2/5"]], .arr #[.num ⟨5,0⟩, .num ⟨7,0⟩, .arr #[.str "0", .str "-2/5", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "3/10", .str "0", .str "0"]], .arr #[.num ⟨6,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-2/5"]], .arr #[.num ⟨7,0⟩, .num ⟨4,0⟩, .arr #[.str "0", .str "0", .str "0", .str "-3/10"]], .arr #[.num ⟨7,0⟩, .num ⟨5,0⟩, .arr #[.str "0", .str "-2/5", .str "0", .str "0"]]])]
theorem decode_probe2 : matrix? rawProbe2=some probe2 := by decide +kernel

def phaseObservableData : SparseData := ⟨3,3,[⟨0,0,⟨1,0,0,0⟩⟩, ⟨0,2,⟨2,0,3,0⟩⟩, ⟨1,1,⟨5,0,0,0⟩⟩, ⟨2,0,⟨2,0,-3,0⟩⟩, ⟨2,2,⟨-1,0,0,0⟩⟩]⟩
def rawPhaseObservableData : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "2", .str "0", .str "3", .str "0"]], .arr #[.num ⟨1,0⟩, .num ⟨1,0⟩, .arr #[.str "5", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "2", .str "0", .str "-3", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "-1", .str "0", .str "0", .str "0"]]])]
theorem decode_phaseObservableData : matrix? rawPhaseObservableData=some phaseObservableData := by decide +kernel

def phaseState0 : SparseData := ⟨3,3,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,2,⟨(1/2),0,0,0⟩⟩, ⟨2,0,⟨(1/2),0,0,0⟩⟩, ⟨2,2,⟨(1/2),0,0,0⟩⟩]⟩
def rawPhaseState0 : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_phaseState0 : matrix? rawPhaseState0=some phaseState0 := by decide +kernel

def phaseState1 : SparseData := ⟨3,3,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,2,⟨(-1/2),0,0,0⟩⟩, ⟨2,0,⟨(-1/2),0,0,0⟩⟩, ⟨2,2,⟨(1/2),0,0,0⟩⟩]⟩
def rawPhaseState1 : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "-1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "-1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_phaseState1 : matrix? rawPhaseState1=some phaseState1 := by decide +kernel

def phaseState2 : SparseData := ⟨3,3,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,2,⟨0,0,(-1/2),0⟩⟩, ⟨2,0,⟨0,0,(1/2),0⟩⟩, ⟨2,2,⟨(1/2),0,0,0⟩⟩]⟩
def rawPhaseState2 : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "-1/2", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "1/2", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_phaseState2 : matrix? rawPhaseState2=some phaseState2 := by decide +kernel

def phaseState3 : SparseData := ⟨3,3,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,2,⟨0,0,(1/2),0⟩⟩, ⟨2,0,⟨0,0,(-1/2),0⟩⟩, ⟨2,2,⟨(1/2),0,0,0⟩⟩]⟩
def rawPhaseState3 : Json := Json.mkObj [("shape", .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩, .arr #[.str "0", .str "0", .str "1/2", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨0,0⟩, .arr #[.str "0", .str "0", .str "-1/2", .str "0"]], .arr #[.num ⟨2,0⟩, .num ⟨2,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_phaseState3 : matrix? rawPhaseState3=some phaseState3 := by decide +kernel

def bellPlus : SparseData := ⟨4,4,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,3,⟨(1/2),0,0,0⟩⟩, ⟨3,0,⟨(1/2),0,0,0⟩⟩, ⟨3,3,⟨(1/2),0,0,0⟩⟩]⟩
def rawBellPlus : Json := Json.mkObj [("shape", .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_bellPlus : matrix? rawBellPlus=some bellPlus := by decide +kernel

def bellMinus : SparseData := ⟨4,4,[⟨0,0,⟨(1/2),0,0,0⟩⟩, ⟨0,3,⟨(-1/2),0,0,0⟩⟩, ⟨3,0,⟨(-1/2),0,0,0⟩⟩, ⟨3,3,⟨(1/2),0,0,0⟩⟩]⟩
def rawBellMinus : Json := Json.mkObj [("shape", .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "-1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "-1/2", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨3,0⟩, .arr #[.str "1/2", .str "0", .str "0", .str "0"]]])]
theorem decode_bellMinus : matrix? rawBellMinus=some bellMinus := by decide +kernel

def bellProbe : SparseData := ⟨4,4,[⟨0,3,⟨1,0,0,0⟩⟩, ⟨3,0,⟨1,0,0,0⟩⟩]⟩
def rawBellProbe : Json := Json.mkObj [("shape", .arr #[.num ⟨4,0⟩, .num ⟨4,0⟩]), ("entries", .arr #[.arr #[.num ⟨0,0⟩, .num ⟨3,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]], .arr #[.num ⟨3,0⟩, .num ⟨0,0⟩, .arr #[.str "1", .str "0", .str "0", .str "0"]]])]
theorem decode_bellProbe : matrix? rawBellProbe=some bellProbe := by decide +kernel

def sectors : List (ℕ × ℕ) := [(2,2),(1,2),(2,1)]
def probes : List Probe := [⟨(0,1),probe0⟩,⟨(0,2),probe1⟩,⟨(1,2),probe2⟩]
def phase : Phase := ⟨[.number 0,.number 0,.number 1],(0,2),phaseObservableData,
  [phaseState0,phaseState1,phaseState2,phaseState3]⟩
def bell : Bell := ⟨bellPlus,bellMinus,bellProbe⟩
def certificate : Data := ⟨1,sectors,[.number 0,.number 0,.number 0,.number 0,.number 1,.number 1,.number 2,.number 2],
  vectors,weights,coherent,dephased,probes,phase,bell⟩

def raw : Json := Json.mkObj [
  ("schema_version", .num ⟨1,0⟩),
  ("labels", .arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .num ⟨0,0⟩, .num ⟨0,0⟩, .num ⟨1,0⟩, .num ⟨1,0⟩, .num ⟨2,0⟩, .num ⟨2,0⟩]),
  ("sector_dimensions", .arr #[.arr #[.num ⟨2,0⟩, .num ⟨2,0⟩], .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩], .arr #[.num ⟨2,0⟩, .num ⟨1,0⟩]]),
  ("vectors", rawVectors),
  ("weights", rawWeights),
  ("coherent", rawCoherent),
  ("dephased", rawDephased),
  ("probes", .arr #[Json.mkObj [("pair", .arr #[.num ⟨0,0⟩, .num ⟨1,0⟩]), ("matrix", rawProbe0)], Json.mkObj [("pair", .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩]), ("matrix", rawProbe1)], Json.mkObj [("pair", .arr #[.num ⟨1,0⟩, .num ⟨2,0⟩]), ("matrix", rawProbe2)]]),
  ("phase_control", Json.mkObj [("labels", .arr #[.num ⟨0,0⟩, .num ⟨0,0⟩, .num ⟨1,0⟩]), ("indices", .arr #[.num ⟨0,0⟩, .num ⟨2,0⟩]), ("observable", rawPhaseObservableData), ("states", .arr #[rawPhaseState0, rawPhaseState1, rawPhaseState2, rawPhaseState3])]),
  ("one_sector_control", Json.mkObj [("plus", rawBellPlus), ("minus", rawBellMinus), ("probe", rawBellProbe)])]

theorem decoded : decode? raw=some certificate := by decide +kernel
theorem header_checked : Header certificate := by decide +kernel
theorem probes_checked : ProbesTests certificate := by decide +kernel
theorem phase_checked : PhaseTests certificate.phase := by decide +kernel
theorem bell_checked : BellTests certificate.bell := by decide +kernel
/-- A derived reduction cache, never an input or added JSON certificate. -/
def inferredCoefficients : ExactMatrix 3 3 := fun a b =>
  if a=0 ∧ b=0 then ⟨1/2,0,0,0⟩ else
  if a=0 ∨ b=0 then ⟨0,1/4,0,0⟩ else ⟨1/4,0,0,0⟩
theorem coefficients_computed : coefficients certificate.core=inferredCoefficients := by
  funext a b; fin_cases a <;> fin_cases b <;> decide +kernel
theorem core_checked : CoreTests (labels certificate.sectors) certificate.core := by
  unfold CoreTests
  rw [coefficients_computed]
  decide +kernel
theorem checked : check certificate=true := by
  apply decide_eq_true
  exact ⟨header_checked,core_checked,probes_checked,phase_checked,bell_checked⟩
theorem accepted : accepts raw=true := by
  simp only [accepts,decoded]; exact checked
theorem denotes : Denotes raw certificate := decode_sound decoded
theorem correct : Correct certificate := check_sound checked
theorem carrier_and_center : N.dimension certificate.sectors=8 ∧ certificate.sectors.length=3 ∧
    Module.finrank ℂ (BlockCenter.Center (labels certificate.sectors))=3 :=
  ⟨by decide +kernel,by decide +kernel,correct.center_dimension⟩
theorem actual_densities :     certificate.core.coherent.value.PosSemidef ∧ Matrix.trace certificate.core.coherent.value=1 ∧
    certificate.core.dephased.value.PosSemidef ∧ Matrix.trace certificate.core.dephased.value=1 ∧
    pinching (labels certificate.sectors) certificate.core.coherent.value=certificate.core.dephased.value := correct.densities
theorem actual_marginals :     WedgeReadouts.pairMarginal (N.A certificate.sectors) (N.B certificate.sectors)
      (coordinateMatrix certificate.sectors certificate.core.coherent.value)=
    WedgeReadouts.pairMarginal (N.A certificate.sectors) (N.B certificate.sectors)
      (coordinateMatrix certificate.sectors certificate.core.dephased.value) := correct.weighted_marginals
theorem actual_weighted_traces : ∀ a : N.Sector certificate.sectors,
    Matrix.trace (WedgeReadouts.leftMarginal (N.A certificate.sectors) (N.B certificate.sectors)
      (coordinateMatrix certificate.sectors certificate.core.coherent.value) a)=(probabilities certificate.core a : ℂ) ∧
    Matrix.trace (WedgeReadouts.rightMarginal (N.A certificate.sectors) (N.B certificate.sectors)
      (coordinateMatrix certificate.sectors certificate.core.coherent.value) a)=(probabilities certificate.core a : ℂ) ∧
    Matrix.trace (WedgeReadouts.leftMarginal (N.A certificate.sectors) (N.B certificate.sectors)
      (coordinateMatrix certificate.sectors certificate.core.dephased.value) a)=(probabilities certificate.core a : ℂ) ∧
    Matrix.trace (WedgeReadouts.rightMarginal (N.A certificate.sectors) (N.B certificate.sectors)
      (coordinateMatrix certificate.sectors certificate.core.dephased.value) a)=(probabilities certificate.core a : ℂ) := correct.weighted_traces
theorem actual_complete_probes : ∀ (a b : Fin certificate.sectors.length), a<b →
    ∃ r∈certificate.probes,r.pair=(a.val,b.val) ∧
      (view (N.dimension certificate.sectors) (N.dimension certificate.sectors) r.matrix).value.IsHermitian ∧
      Matrix.trace ((certificate.core.coherent.value-certificate.core.dephased.value)*
        (view (N.dimension certificate.sectors) (N.dimension certificate.sectors) r.matrix).value)=
          ((2*Real.sqrt (probabilities certificate.core a*probabilities certificate.core b) : ℝ) : ℂ) := correct.canonical_gap
theorem actual_quadratures :     Matrix.trace ((phaseSupplied certificate.phase 0).value*(phaseObservable certificate.phase).value)-
      Matrix.trace ((phaseSupplied certificate.phase 1).value*(phaseObservable certificate.phase).value)=
        ((2*((phaseObservable certificate.phase).value (phaseI certificate.phase phase_checked) (phaseJ certificate.phase phase_checked)).re : ℝ) : ℂ) ∧
    Matrix.trace ((phaseSupplied certificate.phase 2).value*(phaseObservable certificate.phase).value)-
      Matrix.trace ((phaseSupplied certificate.phase 3).value*(phaseObservable certificate.phase).value)=
        ((-2*((phaseObservable certificate.phase).value (phaseI certificate.phase phase_checked) (phaseJ certificate.phase phase_checked)).im : ℝ) : ℂ) := phase_quadratures phase_checked
theorem actual_phase_split :     Matrix.trace ((phaseSupplied certificate.phase 0).value*(phaseObservable certificate.phase).value)≠
      Matrix.trace ((phaseSupplied certificate.phase 1).value*(phaseObservable certificate.phase).value) ∨
    Matrix.trace ((phaseSupplied certificate.phase 2).value*(phaseObservable certificate.phase).value)≠
      Matrix.trace ((phaseSupplied certificate.phase 3).value*(phaseObservable certificate.phase).value) := phase_actual_split phase_checked
theorem actual_bell_control :     (view 4 4 certificate.bell.plus).value.PosSemidef ∧ Matrix.trace (view 4 4 certificate.bell.plus).value=1 ∧
    (view 4 4 certificate.bell.minus).value.PosSemidef ∧ Matrix.trace (view 4 4 certificate.bell.minus).value=1 ∧
    pinching (fun _ : Fin 4 => (0 : Fin 1)) (view 4 4 certificate.bell.plus).value=(view 4 4 certificate.bell.plus).value ∧
    pinching (fun _ : Fin 4 => (0 : Fin 1)) (view 4 4 certificate.bell.minus).value=(view 4 4 certificate.bell.minus).value ∧
    bellLeft (view 4 4 certificate.bell.plus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellLeft (view 4 4 certificate.bell.minus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellRight (view 4 4 certificate.bell.plus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    bellRight (view 4 4 certificate.bell.minus).value=(1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) ∧
    (view 4 4 certificate.bell.probe).value.IsHermitian ∧
    Matrix.trace ((view 4 4 certificate.bell.plus).value*(view 4 4 certificate.bell.probe).value)=1 ∧
    Matrix.trace ((view 4 4 certificate.bell.minus).value*(view 4 4 certificate.bell.probe).value)= -1 := bell_controls bell_checked

end SixBirdsQGGR.Certificate.StrictnessRecord.Original


/-! P4757 SOURCE-ONLY downstream P4752 adaptation.
Append after the P4748 downstream definitions/theorems (using the NEW label
block), optionally after its original-instance file. Do not append the old
P4752 source: its label definitions/bounds are replaced by ExecutableLabels.
Explicit relation/decoder parameters and explicit forall binders prevent the
higher-order implicit-binder inference failures in the initial full compile.
-/
namespace SixBirdsQGGR.Certificate.StrictnessRecord
open Lean

theorem field_complete {α : Type} {f : Json → Option α} {P : Json → α → Prop}
    (hf : ∀ j a,P j a → f j=some a) {raw : Json} {key : String} {a : α}
    (h : FieldDenotes P raw key a) : R.get? raw key f=some a := by
  obtain ⟨j,hj,ha⟩ := h
  exact NormalFormRecord.get_complete (raw := raw) (key := key) (f := f) (x := a)
    ⟨j,hj,hf j a ha⟩

theorem array_complete {α : Type} {f : Json → Option α} {P : Json → α → Prop}
    (hf : ∀ j a,P j a → f j=some a) {raw : Json} {as : List α}
    (h : ArrayDenotes P raw as) : R.array? f raw=some as := by
  obtain ⟨xs,hx,hxy⟩ := h
  exact NormalFormRecord.array_complete (f := f) ⟨xs,hx,hxy.imp hf⟩

theorem pair_complete {f : Json → Option ℕ} {P : Json → ℕ → Prop}
    (hf : ∀ j n,P j n → f j=some n) {raw : Json} {p : ℕ × ℕ}
    (h : PairDenotes P raw p) : pair? f raw=some p := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h
  rcases p with ⟨i,j⟩
  simp only [pair?,hf a i ha,hf b j hb,Option.bind_some,bind,pure]

theorem prefixPair_complete {f : Json → Option ℕ} {P : Json → ℕ → Prop}
    (hf : ∀ j n,P j n → f j=some n) {raw : Json} {p : ℕ × ℕ}
    (h : PrefixPairDenotes P raw p) : prefixPair? f raw=some p := by
  obtain ⟨xs,a,b,tail,rfl,hxs,ha,hb⟩ := h
  rcases p with ⟨i,j⟩
  simp only [prefixPair?,hxs,hf a i ha,hf b j hb,Option.bind_some,bind,pure]

theorem version_complete {raw : Json} {v : ℕ} (h : VersionDenotes raw v) : version? raw=some v := by
  obtain ⟨hv,rfl⟩ := h
  simp [version?,label_complete hv]

theorem version_iff (raw : Json) (v : ℕ) : version? raw=some v ↔ VersionDenotes raw v :=
  ⟨version_sound,version_complete⟩

theorem labels_complete {raw : Json} {ls : List LabelValue}
    (h : ArrayDenotes LabelDenotes raw ls) : R.array? label? raw=some ls :=
  array_complete (f := label?) (P := LabelDenotes) (fun j a hd => label_complete hd) h

theorem index_pair_complete {raw : Json} {p : ℕ × ℕ}
    (h : PairDenotes NormalFormRecord.IndexDenotes raw p) :
    pair? NormalFormRecord.index? raw=some p :=
  pair_complete (f := NormalFormRecord.index?) (P := NormalFormRecord.IndexDenotes)
    (fun j n hd => (NormalFormRecord.index_iff j n).mpr hd) h

theorem index_prefixPair_complete {raw : Json} {p : ℕ × ℕ}
    (h : PrefixPairDenotes NormalFormRecord.IndexDenotes raw p) :
    prefixPair? NormalFormRecord.index? raw=some p :=
  prefixPair_complete (f := NormalFormRecord.index?) (P := NormalFormRecord.IndexDenotes)
    (fun j n hd => (NormalFormRecord.index_iff j n).mpr hd) h

theorem probe_complete {raw : Json} {p : Probe} (h : ProbeDenotes raw p) : probe? raw=some p := by
  have hp : R.get? raw "pair" (pair? NormalFormRecord.index?)=some p.pair :=
    field_complete (f := pair? NormalFormRecord.index?)
      (P := PairDenotes NormalFormRecord.IndexDenotes) (fun j a hd => index_pair_complete hd) h.1
  have hm : R.get? raw "matrix" matrix?=some p.matrix :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) h.2
  simp only [probe?,hp,hm,Option.bind_some,bind,pure]

theorem phase_complete {raw : Json} {p : Phase} (h : PhaseDenotes raw p) : phase? raw=some p := by
  have hl : R.get? raw "labels" (R.array? label?)=some p.labels :=
    field_complete (f := R.array? label?) (P := ArrayDenotes LabelDenotes)
      (fun j a hd => labels_complete hd) h.1
  have hi : R.get? raw "indices" (prefixPair? NormalFormRecord.index?)=some p.indices :=
    field_complete (f := prefixPair? NormalFormRecord.index?)
      (P := PrefixPairDenotes NormalFormRecord.IndexDenotes)
      (fun j a hd => index_prefixPair_complete hd) h.2.1
  have ho : R.get? raw "observable" matrix?=some p.observable :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) h.2.2.1
  have hs : R.get? raw "states" (R.array? matrix?)=some p.states :=
    field_complete (f := R.array? matrix?) (P := ArrayDenotes MatrixDenotes)
      (fun j a hd => array_complete (f := matrix?) (P := MatrixDenotes)
        (fun j a hd => matrix_complete hd) hd) h.2.2.2
  simp only [phase?,hl,hi,ho,hs,Option.bind_some,bind,pure]

theorem bell_complete {raw : Json} {b : Bell} (h : BellDenotes raw b) : bell? raw=some b := by
  have hp : R.get? raw "plus" matrix?=some b.plus :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) h.1
  have hm : R.get? raw "minus" matrix?=some b.minus :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) h.2.1
  have hh : R.get? raw "probe" matrix?=some b.probe :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) h.2.2
  simp only [bell?,hp,hm,hh,Option.bind_some,bind,pure]

/-- Original endpoint quantifiers preserved: no Header, acceptance, scientific
law, fuel, raw-size or successful-decode premise is added. -/
theorem decode_complete {raw : Json} {d : Data} (h : Denotes raw d) : decode? raw=some d := by
  obtain ⟨hv,hd,hl,hV,hW,hC,hD,hps,hph,hbe⟩ := h
  have hv' : R.get? raw "schema_version" version?=some d.version :=
    field_complete (f := version?) (P := VersionDenotes) (fun j a hd => version_complete hd) hv
  have hd' : R.get? raw "sector_dimensions" (R.array? shape?)=some d.sectors :=
    field_complete (f := R.array? shape?) (P := ArrayDenotes ShapeDenotes)
      (fun j a hd => array_complete (f := shape?) (P := ShapeDenotes)
        (fun j a hd => shape_complete hd) hd) hd
  have hl' : R.get? raw "labels" (R.array? label?)=some d.labels :=
    field_complete (f := R.array? label?) (P := ArrayDenotes LabelDenotes)
      (fun j a hd => labels_complete hd) hl
  have hV' : R.get? raw "vectors" matrix?=some d.vectors :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) hV
  have hW' : R.get? raw "weights" matrix?=some d.weights :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) hW
  have hC' : R.get? raw "coherent" matrix?=some d.coherent :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) hC
  have hD' : R.get? raw "dephased" matrix?=some d.dephased :=
    field_complete (f := matrix?) (P := MatrixDenotes) (fun j a hd => matrix_complete hd) hD
  have hps' : R.get? raw "probes" (R.array? probe?)=some d.probes :=
    field_complete (f := R.array? probe?) (P := ArrayDenotes ProbeDenotes)
      (fun j a hd => array_complete (f := probe?) (P := ProbeDenotes)
        (fun j a hd => probe_complete hd) hd) hps
  have hph' : R.get? raw "phase_control" phase?=some d.phase :=
    field_complete (f := phase?) (P := PhaseDenotes) (fun j a hd => phase_complete hd) hph
  have hbe' : R.get? raw "one_sector_control" bell?=some d.bell :=
    field_complete (f := bell?) (P := BellDenotes) (fun j a hd => bell_complete hd) hbe
  simp only [decode?,hv',hd',hl',hV',hW',hC',hD',hps',hph',hbe',Option.bind_some,bind,pure]

theorem probe_iff (raw : Json) (p : Probe) : probe? raw=some p ↔ ProbeDenotes raw p :=
  ⟨probe_sound,probe_complete⟩
theorem phase_iff (raw : Json) (p : Phase) : phase? raw=some p ↔ PhaseDenotes raw p :=
  ⟨phase_sound,phase_complete⟩
theorem bell_iff (raw : Json) (b : Bell) : bell? raw=some b ↔ BellDenotes raw b :=
  ⟨bell_sound,bell_complete⟩
theorem decode_iff (raw : Json) (d : Data) : decode? raw=some d ↔ Denotes raw d :=
  ⟨decode_sound,decode_complete⟩

theorem accepts_iff (raw : Json) : accepts raw=true ↔ ∃ d,Denotes raw d ∧ check d=true := by
  constructor
  · intro h
    unfold accepts at h
    cases hd : decode? raw with
    | none => simp [hd] at h
    | some d => exact ⟨d,decode_sound hd,by simpa only [hd] using h⟩
  · rintro ⟨d,hd,hc⟩
    simp only [accepts,decode_complete hd]
    exact hc

end SixBirdsQGGR.Certificate.StrictnessRecord
