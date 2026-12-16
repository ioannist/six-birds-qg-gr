import SixBirdsQGGR.Foundation.Quantum
import SixBirdsQGGR.Literature.DiBiagioNewtonianReturn
import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Foundation.UnitaryTransport
import SixBirdsQGGR.Mediation.NativeGPTProcessApplication
import SixBirdsQGGR.Verdict.Semantics

/-! P6504 FUSED SOURCE CANDIDATE, sole qualification unit.
Common scientific prefix SixBirdsQGGR.Literature.CausalLocalityReturn.
Support, Native and Spacetime are complementary parts of ONE causal-source
return. Constructor ran NO Lean/lake/scientific/test processes. ROOT alone
qualifies and freezes this unit. See DERIVATION.md and HANDOFF.md. -/

/-! P6504 SOURCE CANDIDATE. One finite-event Heisenberg law, including
all-input finite-Kraus intervention independence. No channel-causality,
nonmediation, no-signalling, separability or desired readout field is assumed.
The independent primitive assumptions are tensor-site commutation, actual
operator expressions, isometry, co-location and speed-bounded worldlines.
No Lean/lake process was run by the constructor. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.Literature.CausalLocalityReturn.Support

variable {W Q H : Type*} [Fintype Q] [Fintype H] [DecidableEq H]

structure TensorNet (W Q H : Type*) [Fintype Q] [Fintype H] [DecidableEq H] where
  localAt : W → CMatrix Q Q → CMatrix H H
  adjoint : ∀ w L, (localAt w L)ᴴ = localAt w (Lᴴ)
  apart : ∀ w v, w ≠ v → ∀ L M, Commute (localAt w L) (localAt v M)

/-- Finite algebraic expressions over the declared local matrix factors.
This is an operation-language predicate, independently of any causal result. -/
inductive Generated (N : TensorNet W Q H) (S : Set W) : CMatrix H H → Prop
  | scalar (c : ℂ) : Generated N S (c • 1)
  | atom (w : W) (hw : w ∈ S) (L : CMatrix Q Q) : Generated N S (N.localAt w L)
  | add {X Y} : Generated N S X → Generated N S Y → Generated N S (X + Y)
  | mul {X Y} : Generated N S X → Generated N S Y → Generated N S (X * Y)
  | smul (c : ℂ) {X} : Generated N S X → Generated N S (c • X)

/-- A support upper bound, tested against every outside local matrix.
For a tensor net this includes every usual tensor-supported observable. -/
def Supported (N : TensorNet W Q H) (S : Set W) (X : CMatrix H H) : Prop :=
  ∀ w, w ∉ S → ∀ L, Commute X (N.localAt w L)

theorem supported_mono (N : TensorNet W Q H) {S T : Set W}
    (hST : S ⊆ T) {X : CMatrix H H} (hX : Supported N S X) : Supported N T X := by
  intro w hw L
  exact hX w (fun hs => hw (hST hs)) L

theorem generated_adjoint (N : TensorNet W Q H) {S : Set W}
    {X : CMatrix H H} (hX : Generated N S X) : Generated N S Xᴴ := by
  induction hX with
  | scalar c => simpa using Generated.scalar (N := N) (S := S) (star c)
  | atom w hw L => rw [N.adjoint]; exact Generated.atom w hw Lᴴ
  | add hX hY ihX ihY => simpa using Generated.add ihX ihY
  | mul hX hY ihX ihY => simpa using Generated.mul ihY ihX
  | smul c hX ihX => simpa using Generated.smul (star c) ihX

theorem generated_supported (N : TensorNet W Q H) {S : Set W}
    {X : CMatrix H H} (hX : Generated N S X) : Supported N S X := by
  intro w hw L
  induction hX with
  | scalar c => show (c • (1 : CMatrix H H)) * N.localAt w L = N.localAt w L * (c • 1); simp
  | atom v hv M => exact N.apart v w (fun he => hw (he ▸ hv)) M L
  | add hX hY ihX ihY => exact ihX.add_left ihY
  | mul hX hY ihX ihY => exact ihX.mul_left ihY
  | smul c hX ihX => exact ihX.smul_left c

theorem generated_commutes (N : TensorNet W Q H) {S T : Set W}
    {U X : CMatrix H H} (hU : Generated N T U) (hX : Supported N S X)
    (hST : Disjoint S T) : Commute U X := by
  induction hU with
  | scalar c => show (c • (1 : CMatrix H H)) * X = X * (c • 1); simp
  | atom w hw L =>
    exact (hX w (fun hs => Set.disjoint_left.mp hST hs hw) L).symm
  | add hU hV ihU ihV => exact ihU.add_left ihV
  | mul hU hV ihU ihV => exact ihU.mul_left ihV
  | smul c hU ihU => exact ihU.smul_left c

theorem pull_disjoint (N : TensorNet W Q H) {S T : Set W}
    {U X : CMatrix H H} (hU : Generated N T U) (hu : IsEncoding U)
    (hX : Supported N S X) (hST : Disjoint S T) : Uᴴ * X * U = X := by
  have hc := (generated_commutes N hU hX hST).symm.eq
  calc
    Uᴴ * X * U = Uᴴ * (X * U) := Matrix.mul_assoc _ _ _
    _ = Uᴴ * (U * X) := by rw [hc]
    _ = (Uᴴ * U) * X := (Matrix.mul_assoc _ _ _).symm
    _ = X := by rw [show Uᴴ * U = 1 from hu, Matrix.one_mul]

theorem pull_supported_union (N : TensorNet W Q H) {S T : Set W}
    {U X : CMatrix H H} (hU : Generated N T U) (hX : Supported N S X) :
    Supported N (S ∪ T) (Uᴴ * X * U) := by
  intro w hw L
  have hs : w ∉ S := fun hs => hw (Or.inl hs)
  have ht : w ∉ T := fun ht => hw (Or.inr ht)
  exact ((generated_supported N (generated_adjoint N hU) w ht L).mul_left
    (hX w hs L)).mul_left (generated_supported N hU w ht L)

def krausPull {R : Type*} [Fintype R] (K : R → CMatrix H H)
    (X : CMatrix H H) : CMatrix H H := ∑ r, (K r)ᴴ * X * K r

/-- Entire readout fixed by an arbitrary finite TP intervention outside its
support. No positivity/normalization assumption is needed on the input. -/
theorem krausPull_disjoint (N : TensorNet W Q H) {S T : Set W}
    {R : Type*} [Fintype R] (K : R → CMatrix H H)
    (hK : ∀ r, Generated N T (K r))
    (hTP : ∑ r, (K r)ᴴ * K r = 1) (X : CMatrix H H)
    (hX : Supported N S X) (hST : Disjoint S T) : krausPull K X = X := by
  have he (r : R) : (K r)ᴴ * X * K r = ((K r)ᴴ * K r) * X := by
    have hc := (generated_commutes N (hK r) hX hST).symm.eq
    calc
      _ = (K r)ᴴ * (X * K r) := Matrix.mul_assoc _ _ _
      _ = (K r)ᴴ * (K r * X) := by rw [hc]
      _ = _ := (Matrix.mul_assoc _ _ _).symm
  simp only [krausPull, he, ← Finset.sum_mul, hTP, Matrix.one_mul]

theorem trace_kraus_pairing {R : Type*} [Fintype R]
    (K : R → CMatrix H H) (X A : CMatrix H H) :
    Matrix.trace (X * krausMap K A) = Matrix.trace (krausPull K X * A) := by
  simp only [krausMap, krausPull, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact trace_encoded_pairing (K r) A X

/- The spacetime part is 1+1 Minkowski, embedded in the existing 1+3
Semantics.Point by (t,x) ↦ (t,(x,0,0)). Units c=1. -/
abbrev Point := ℝ × ℝ
def Cone (p r : Point) : Prop := |r.2 - p.2| ≤ r.1 - p.1
def Spacelike (p r : Point) : Prop := |r.1 - p.1| < |r.2 - p.2|

theorem cone_trans {p q r : Point} (hpq : Cone p q) (hqr : Cone q r) : Cone p r := by
  dsimp [Cone] at *
  calc
    |r.2-p.2| = |(r.2-q.2)+(q.2-p.2)| := by congr 1; ring
    _ ≤ |r.2-q.2|+|q.2-p.2| := by simpa only [Real.norm_eq_abs] using norm_add_le (r.2-q.2) (q.2-p.2)
    _ ≤ (r.1-q.1)+(q.1-p.1) := add_le_add hqr hpq
    _ = r.1-p.1 := by ring

theorem spacelike_not_cone {p r : Point} (h : Spacelike p r) : ¬ Cone p r := by
  dsimp [Spacelike, Cone] at *
  linarith [le_abs_self (r.1-p.1)]

structure Worldlines (W : Type*) where
  position : W → ℝ → ℝ
  speed : ∀ w s t, s ≤ t → |position w t-position w s| ≤ t-s

def past (L : Worldlines W) (s : ℝ) (r : Point) : Set W :=
  {w | Cone (s, L.position w s) r}

theorem past_antitone (L : Worldlines W) {s t : ℝ} (hst : s ≤ t) (r : Point) :
    past L t r ⊆ past L s r := by
  intro w hw
  exact cone_trans (q := (t,L.position w t)) (L.speed w s t hst) hw

structure EventGate (N : TensorNet W Q H) (L : Worldlines W) where
  time : ℝ
  position : ℝ
  region : Set W
  operator : CMatrix H H
  expression : Generated N region operator
  unitary : IsEncoding operator
  located : ∀ w ∈ region, L.position w time = position

theorem event_pull_past (N : TensorNet W Q H) (L : Worldlines W)
    (g : EventGate N L) (r : Point) (X : CMatrix H H)
    (hX : Supported N (past L g.time r) X) :
    Supported N (past L g.time r) (g.operatorᴴ * X * g.operator) := by
  by_cases hc : Cone (g.time, g.position) r
  · have hg : g.region ⊆ past L g.time r := by
      intro w hw
      simpa only [past, Set.mem_setOf_eq, g.located w hw] using hc
    exact supported_mono N (Set.union_subset (Set.Subset.refl _) hg)
      (pull_supported_union N g.expression hX)
  · have hd : Disjoint (past L g.time r) g.region := by
      apply Set.disjoint_left.mpr
      intro w hw hg
      apply hc
      simpa only [past, Set.mem_setOf_eq, g.located w hg] using hw
    rw [pull_disjoint N g.expression g.unitary hX hd]
    exact hX

inductive Chronological (N : TensorNet W Q H) (L : Worldlines W) :
    ℝ → ℝ → List (EventGate N L) → Prop
  | nil {s t} : s ≤ t → Chronological N L s t []
  | cons {s t} (g : EventGate N L) {gs} : s ≤ g.time →
      Chronological N L g.time t gs → Chronological N L s t (g :: gs)

def pull (N : TensorNet W Q H) (L : Worldlines W) :
    List (EventGate N L) → CMatrix H H → CMatrix H H
  := List.rec (fun X => X)
    (fun g _ ih X => g.operatorᴴ * ih X * g.operator)

def run (N : TensorNet W Q H) (L : Worldlines W) :
    List (EventGate N L) → CMatrix H H → CMatrix H H
  := List.rec (fun A => A)
    (fun g _ ih A => ih (g.operator * A * g.operatorᴴ))

/-- ONE finite-support causal-past theorem for every finite event-local
schedule; no case queue indexed by number of events or input states. -/
theorem pull_supported_past (N : TensorNet W Q H) (L : Worldlines W)
    {s t : ℝ} {gs : List (EventGate N L)} (hs : Chronological N L s t gs)
    (r : Point) (X : CMatrix H H) (hX : Supported N (past L t r) X) :
    Supported N (past L s r) (pull N L gs X) := by
  induction hs generalizing X with
  | nil hst => exact supported_mono N (past_antitone L hst r) hX
  | cons g hsg htail ih =>
    exact supported_mono N (past_antitone L hsg r) (event_pull_past N L g r _ (ih X hX))

theorem trace_run_pull (N : TensorNet W Q H) (L : Worldlines W)
    (gs : List (EventGate N L)) (X A : CMatrix H H) :
    Matrix.trace (X * run N L gs A) = Matrix.trace (pull N L gs X * A) := by
  induction gs generalizing A with
  | nil => rfl
  | cons g gs ih =>
    change Matrix.trace (X * run N L gs (g.operator * A * g.operatorᴴ)) =
      Matrix.trace ((g.operatorᴴ * pull N L gs X * g.operator) * A)
    rw [ih]
    exact trace_encoded_pairing g.operator A (pull N L gs X)

/-- Every finite-Kraus intervention at a spacelike event leaves the complete
local readout invariant, for ALL complex input matrices, hence all density
states including correlated/ancillary inputs on the declared finite carrier.
Selective outcomes require summing the instrument; postselection is excluded. -/
theorem spacelike_intervention_independent
    (N : TensorNet W Q H) (L : Worldlines W)
    {s t : ℝ} {gs : List (EventGate N L)} (hs : Chronological N L s t gs)
    (r : Point) (x : ℝ) (hspace : Spacelike (s,x) r)
    (R : Set W) (hloc : ∀ w ∈ R, L.position w s=x)
    {J : Type*} [Fintype J] (K : J → CMatrix H H)
    (hK : ∀ j, Generated N R (K j)) (hTP : ∑ j, (K j)ᴴ * K j=1)
    (X : CMatrix H H) (hX : Supported N (past L t r) X)
    (A : CMatrix H H) :
    Matrix.trace (X * run N L gs (krausMap K A)) =
      Matrix.trace (X * run N L gs A) := by
  have hp := pull_supported_past N L hs r X hX
  have hd : Disjoint (past L s r) R := by
    apply Set.disjoint_left.mpr
    intro w hw hr
    apply spacelike_not_cone hspace
    simpa only [past, Set.mem_setOf_eq, hloc w hr] using hw
  rw [trace_run_pull, trace_kraus_pairing,
    krausPull_disjoint N K hK hTP _ hp hd, trace_run_pull]

end SixBirdsQGGR.Literature.CausalLocalityReturn.Support
end

/-! P6504 SOURCE CANDIDATE ONLY. A finite causal attribution control.
A,B,Q are quantum matter registers. G is an independently prepared classical
bit. No gravitational law, QED or Wheeler--Feynman identification is claimed.
The accepted Newtonian exemplar is reused ONLY as an already-proved
entangled matrix readout; the present causal dynamics is independently built.
No compiler/science/test process was run by this constructor. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Literature.CausalLocalityReturn.Native
open Support
open Mediation
open Mediation.FixedMediatorWords (encoding_mul)
abbrev Bit := Fin 2
abbrev AB := Bit × Bit
abbrev QG := Bit × Bit
abbrev H := AB × QG

inductive Site where
  | a | b | q | g
  deriving DecidableEq

def localAt (w : Site) (L : CMatrix Bit Bit) : CMatrix H H :=
  match w with
  | .a => (L ⊗ₖ (1 : CMatrix Bit Bit)) ⊗ₖ (1 : CMatrix QG QG)
  | .b => ((1 : CMatrix Bit Bit) ⊗ₖ L) ⊗ₖ (1 : CMatrix QG QG)
  | .q => (1 : CMatrix AB AB) ⊗ₖ (L ⊗ₖ (1 : CMatrix Bit Bit))
  | .g => (1 : CMatrix AB AB) ⊗ₖ ((1 : CMatrix Bit Bit) ⊗ₖ L)

theorem at_adjoint (w : Site) (L : CMatrix Bit Bit) : (localAt w L)ᴴ = localAt w (Lᴴ) := by
  cases w <;> simp only [localAt, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem at_apart (w v : Site) (h : w ≠ v) (L M : CMatrix Bit Bit) :
    Commute (localAt w L) (localAt v M) := by
  cases w <;> cases v <;> try contradiction
  all_goals
    change localAt _ L * localAt _ M = localAt _ M * localAt _ L
    simp only [localAt, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

def net : TensorNet Site Bit H := ⟨localAt, at_adjoint, at_apart⟩

def proj (i : Bit) : CMatrix Bit Bit := Matrix.single i i 1
def flip (i : Bit) : Bit := if i=0 then 1 else 0

theorem flip_flip (i : Bit) : flip (flip i)=i := by fin_cases i <;> decide

/-- Copy A's basis label into the travelling quantum matter register Q.
B and G are actual spectators. -/
def toggle (x : H) : H :=
  (x.1, (if x.1.1=0 then x.2.1 else flip x.2.1, x.2.2))

theorem toggle_involution : Function.Involutive toggle := by
  intro x
  rcases x with ⟨⟨a,b⟩,⟨q,g⟩⟩
  by_cases ha : a=0 <;> simp [toggle,ha,flip_flip]

def toggleEquiv : H ≃ H :=
  ⟨toggle,toggle,toggle_involution,toggle_involution⟩

def copyGate : CMatrix H H := basisEncoding toggleEquiv

theorem copyGate_valid : IsEncoding copyGate :=
  basisEncoding_isometry toggleEquiv toggleEquiv.injective

theorem copyGate_adjoint : copyGateᴴ=copyGate := by
  ext x y
  have h : y=toggle x ↔ x=toggle y := by
    constructor
    · intro he; rw [he,toggle_involution]
    · intro he; rw [he,toggle_involution]
  simp [copyGate,basisEncoding,Matrix.conjTranspose_apply,toggleEquiv,h]

/-- Local source Hamiltonian phase at B. G=0 switches it off; G=1
controls a joint QUANTUM B--Q operation, rather than mediating AB through G. -/
def phase (x : H) : ℂ := if x.1.2=1 ∧ x.2.1=0 ∧ x.2.2=1 then -1 else 1
def phaseGate : CMatrix H H := Matrix.diagonal phase

theorem phase_unit (x : H) : star (phase x) * phase x=1 := by
  by_cases h : x.1.2=1 ∧ x.2.1=0 ∧ x.2.2=1 <;> simp [phase,h]

theorem phaseGate_valid : IsEncoding phaseGate := by
  change phaseGateᴴ * phaseGate=1
  ext x y
  by_cases hxy : x=y
  · subst y
    simpa [phaseGate,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
      using phase_unit x
  · simp [phaseGate,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,
      Matrix.one_apply,hxy,Ne.symm hxy]

theorem copyGate_expression : copyGate = localAt .a (proj 0) + localAt .a (proj 1) * localAt .q Classification.pauliX := by
  have hm : localAt .a (proj 1) * localAt .q Classification.pauliX =
      (proj 1 ⊗ₖ (1 : CMatrix Bit Bit)) ⊗ₖ
        (Classification.pauliX ⊗ₖ (1 : CMatrix Bit Bit)) := by
    simp only [localAt, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hm]
  ext ⟨⟨a,b⟩,⟨q,g⟩⟩ ⟨⟨c,d⟩,⟨r,h⟩⟩
  by_cases hbd : b=d
  · subst d
    by_cases hgh : g=h
    · subst h
      fin_cases a <;> fin_cases q <;> fin_cases c <;> fin_cases r <;>
        norm_num [copyGate,basisEncoding,toggleEquiv,toggle,flip,localAt,proj,
          Classification.pauliX,Matrix.kroneckerMap_apply,Matrix.single_apply,
          Matrix.one_apply]
    · simp [copyGate,basisEncoding,toggleEquiv,toggle,flip,localAt,proj,
        Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
        Prod.mk.injEq,hgh,Ne.symm hgh]
  · simp [copyGate,basisEncoding,toggleEquiv,toggle,flip,localAt,proj,
      Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply,
      Prod.mk.injEq,hbd,Ne.symm hbd]

private theorem proj_off_diagonal (i r s : Bit) (hrs : r ≠ s) : proj i r s=0 := by
  by_cases hr : r=i <;> by_cases hs : s=i <;> simp_all [proj,Matrix.single_apply] <;> exact Ne.symm hr

theorem phaseGate_expression : phaseGate =
    1 + (-2 : ℂ) • (localAt .b (proj 1) * localAt .q (proj 0) * localAt .g (proj 1)) := by
  have hm : localAt .b (proj 1) * localAt .q (proj 0) * localAt .g (proj 1) =
      ((1 : CMatrix Bit Bit) ⊗ₖ proj 1) ⊗ₖ (proj 0 ⊗ₖ proj 1) := by
    simp only [localAt, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hm]
  ext ⟨⟨a,b⟩,⟨q,g⟩⟩ ⟨⟨c,d⟩,⟨r,h⟩⟩
  by_cases hxy : ((a,b),(q,g))=((c,d),(r,h))
  · obtain ⟨hab,hqg⟩ := Prod.mk.inj hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hqg
    fin_cases b <;> fin_cases q <;> fin_cases g <;>
      norm_num [phaseGate,phase,proj,Matrix.diagonal_apply,
        Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.one_apply]
  · by_cases ha : a=c
    · by_cases hb : b=d
      · by_cases hqr : q=r
        · have hgh : g ≠ h := by
            intro he
            apply hxy
            simp [ha,hb,hqr,he]
          simp [phaseGate,Matrix.diagonal_apply,Matrix.kroneckerMap_apply,
            Matrix.one_apply,hxy,proj_off_diagonal 1 g h hgh]
        · simp [phaseGate,Matrix.diagonal_apply,Matrix.kroneckerMap_apply,
            Matrix.one_apply,hxy,proj_off_diagonal 0 q r hqr]
      · simp [phaseGate,Matrix.diagonal_apply,Matrix.kroneckerMap_apply,
          Matrix.one_apply,hxy,proj_off_diagonal 1 b d hb]
    · simp [phaseGate,Matrix.diagonal_apply,Matrix.kroneckerMap_apply,
        Matrix.one_apply,hxy,ha]

def copyRegion : Set Site := {.a,.q}
def phaseRegion : Set Site := {.b,.q,.g}

theorem copy_generated : Generated net copyRegion copyGate := by
  rw [copyGate_expression]
  exact Generated.add (Generated.atom (N := net) (S := copyRegion) Site.a (by simp [copyRegion]) (proj 0))
    (Generated.mul (Generated.atom (N := net) (S := copyRegion) Site.a (by simp [copyRegion]) (proj 1))
      (Generated.atom (N := net) (S := copyRegion) Site.q (by simp [copyRegion]) Classification.pauliX))

theorem phase_generated : Generated net phaseRegion phaseGate := by
  rw [phaseGate_expression]
  apply Generated.add
  · simpa using Generated.scalar (N := net) (S := phaseRegion) (1 : ℂ)
  · exact Generated.smul (-2) (Generated.mul
      (Generated.mul (Generated.atom (N := net) (S := phaseRegion) Site.b (by simp [phaseRegion]) (proj 1))
        (Generated.atom (N := net) (S := phaseRegion) Site.q (by simp [phaseRegion]) (proj 0)))
      (Generated.atom (N := net) (S := phaseRegion) Site.g (by simp [phaseRegion]) (proj 1)))

/-- Q makes one subluminal round trip; no spatial matrix gate is postulated. -/
def qPosition (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 2 then t/2 else if t ≤ 4 then 2-t/2 else 0

theorem q_speed (s t : ℝ) (hst : s ≤ t) : |qPosition t-qPosition s| ≤ t-s := by
  unfold qPosition
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

def position (w : Site) (t : ℝ) : ℝ :=
  match w with
  | .a => 0
  | .b => 1
  | .q => qPosition t
  | .g => 1

def world : Worldlines Site where
  position := position
  speed := by
    intro w s t hst
    cases w
    · simpa [position] using sub_nonneg.mpr hst
    · simpa [position] using sub_nonneg.mpr hst
    · exact q_speed s t hst
    · simpa [position] using sub_nonneg.mpr hst

def firstCopy : EventGate net world where
  time := 0
  position := 0
  region := copyRegion
  operator := copyGate
  expression := copy_generated
  unitary := copyGate_valid
  located := by intro w hw; simp only [copyRegion,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
                rcases hw with rfl | rfl <;> norm_num [world,position,qPosition]

def localPhase : EventGate net world where
  time := 2
  position := 1
  region := phaseRegion
  operator := phaseGate
  expression := phase_generated
  unitary := phaseGate_valid
  located := by intro w hw; simp only [phaseRegion,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
                rcases hw with rfl | rfl | rfl <;> norm_num [world,position,qPosition]

def lastCopy : EventGate net world where
  time := 4
  position := 0
  region := copyRegion
  operator := copyGate
  expression := copy_generated
  unitary := copyGate_valid
  located := by intro w hw; simp only [copyRegion,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
                rcases hw with rfl | rfl <;> norm_num [world,position,qPosition]

def schedule : List (EventGate net world) := [firstCopy,localPhase,lastCopy]

theorem schedule_chronological : Chronological net world (-1) 5 schedule := by
  apply Chronological.cons firstCopy (by norm_num [firstCopy])
  apply Chronological.cons localPhase (by norm_num [firstCopy,localPhase])
  apply Chronological.cons lastCopy (by norm_num [localPhase,lastCopy])
  exact Chronological.nil (by norm_num [lastCopy])

def evolution : CMatrix H H := copyGate * phaseGate * copyGate

theorem evolution_valid : IsEncoding evolution :=
  encoding_mul _ _ (encoding_mul _ _ copyGate_valid phaseGate_valid) copyGate_valid

def actualPhase (x : H) : ℂ := phase (toggle x)

theorem evolution_diagonal : evolution = Matrix.diagonal actualPhase := by
  have hh : copyGateᴴ * phaseGate * copyGate =
      phaseGate.submatrix toggleEquiv toggleEquiv :=
    basisEncoding_compression toggleEquiv phaseGate
  rw [copyGate_adjoint] at hh
  rw [show evolution=copyGate*phaseGate*copyGate from rfl, hh]
  ext x y
  simp [phaseGate,actualPhase,Matrix.submatrix_apply,Matrix.diagonal_apply,
    toggleEquiv.injective.eq_iff] <;> rfl

theorem actual_schedule_channel (R : CMatrix H H) :
    run net world schedule R = evolution * R * evolutionᴴ := by
  simp only [schedule,run,firstCopy,localPhase,lastCopy,evolution,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- An intervention at time s is inserted before any original event at s.
The prefix before s can produce ANY input R in the independence theorem. -/
def suffix (s : ℝ) : List (EventGate net world) :=
  if s ≤ 0 then [firstCopy,localPhase,lastCopy]
  else if s ≤ 2 then [localPhase,lastCopy]
  else if s ≤ 4 then [lastCopy] else []

theorem suffix_chronological (s : ℝ) (hs : s ≤ 5) :
    Chronological net world s 5 (suffix s) := by
  by_cases h0 : s ≤ 0
  · rw [suffix,if_pos h0]
    apply Chronological.cons _ (by simpa [firstCopy] using h0)
    apply Chronological.cons _ (by norm_num [firstCopy,localPhase])
    apply Chronological.cons _ (by norm_num [localPhase,lastCopy])
    exact Chronological.nil (by norm_num [lastCopy])
  · by_cases h2 : s ≤ 2
    · rw [suffix,if_neg h0,if_pos h2]
      apply Chronological.cons _ (by simpa [localPhase] using h2)
      apply Chronological.cons _ (by norm_num [localPhase,lastCopy])
      exact Chronological.nil (by norm_num [lastCopy])
    · by_cases h4 : s ≤ 4
      · rw [suffix,if_neg h0,if_neg h2,if_pos h4]
        apply Chronological.cons _ (by simpa [lastCopy] using h4)
        exact Chronological.nil (by norm_num [lastCopy])
      · rw [suffix,if_neg h0,if_neg h2,if_neg h4]
        exact Chronological.nil hs

/-- Actual-channel version: every local terminal readout, every intervention
time, every co-located finite TP Kraus intervention spacelike to that readout,
and every input matrix at the intervention cut. The support premise for the
readout is constructed here rather than supplied by the caller. -/
theorem actual_region_readout_independent
    (s : ℝ) (hs : s ≤ 5) (y : ℝ) (T : Set Site)
    (hterminal : ∀ v ∈ T, world.position v 5=y)
    (X : CMatrix H H) (hX : Generated net T X) (x : ℝ)
    (hspace : Support.Spacelike (s,x) (5,y))
    (R : Set Site) (hloc : ∀ v ∈ R, world.position v s=x)
    {J : Type*} [Fintype J] (K : J → CMatrix H H)
    (hK : ∀ j, Generated net R (K j)) (hTP : ∑ j, (K j)ᴴ * K j=1)
    (A : CMatrix H H) :
    Matrix.trace (X * run net world (suffix s) (krausMap K A)) =
      Matrix.trace (X * run net world (suffix s) A) := by
  apply spacelike_intervention_independent net world (suffix_chronological s hs)
    (5,y) x hspace R hloc K hK hTP X _ A
  apply supported_mono net _ (generated_supported net hX)
  intro v hv
  simp only [past,Set.mem_setOf_eq,hterminal v hv,Cone]
  norm_num

/-- Single-wire corollary, with every local matrix observable. -/
theorem actual_local_readout_independent
    (s : ℝ) (hs : s ≤ 5) (w : Site) (x : ℝ)
    (hspace : Support.Spacelike (s,x) (5,world.position w 5))
    (R : Set Site) (hloc : ∀ v ∈ R, world.position v s=x)
    {J : Type*} [Fintype J] (K : J → CMatrix H H)
    (hK : ∀ j, Generated net R (K j)) (hTP : ∑ j, (K j)ᴴ * K j=1)
    (M : CMatrix Bit Bit) (A : CMatrix H H) :
    Matrix.trace (localAt w M * run net world (suffix s) (krausMap K A)) =
      Matrix.trace (localAt w M * run net world (suffix s) A) := by
  apply spacelike_intervention_independent net world (suffix_chronological s hs)
    (5,world.position w 5) x hspace R hloc K hK hTP (localAt w M) _ A
  apply generated_supported
  exact Generated.atom w (by simp [past,Cone]) M

def initial (g : Bit) : Density H :=
  Classification.productInput.tensor ((Density.basis 0).tensor (Density.basis g))

def output (g : Bit) : Density H := (initial g).encode evolution evolution_valid

theorem output_matrix (g : Bit) (x y : H) :
    (output g).matrix x y = actualPhase x * (initial g).matrix x y * star (actualPhase y) := by
  change (evolution * (initial g).matrix * evolutionᴴ) x y = _
  rw [evolution_diagonal]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply]

theorem output_on : (output 1).marginalRight.matrix = DiBiagioNewtonianReturn.output.matrix := by
  rw [DiBiagioNewtonianReturn.output_matrix]
  change partialTraceRight (output 1).matrix = _
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [partialTraceRight,output_matrix,
      initial,Density.tensor,Classification.productInput_matrix,Density.basis_matrix,
      actualPhase,phase,toggle,flip,DiBiagioNewtonianReturn.phaseSign,
      Matrix.kroneckerMap_apply,Matrix.single_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem output_off : (output 0).marginalRight.matrix = Classification.productInput.matrix := by
  change partialTraceRight (output 0).matrix = _
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [partialTraceRight,output_matrix,
      initial,Density.tensor,Classification.productInput_matrix,Density.basis_matrix,
      actualPhase,phase,toggle,flip,Matrix.kroneckerMap_apply,Matrix.single_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem output_entangled : ¬ Classification.SeparableMatrix (output 1).marginalRight.matrix := by
  rw [output_on]
  exact DiBiagioNewtonianReturn.output_entangled

/-- Classicality is the full block-diagonal condition on independently
declared G, for ALL blocks/input states; it is not inferred from one run. -/
def GClassical (R : CMatrix H H) : Prop := ∀ x y, x.2.2 ≠ y.2.2 → R x y=0

def gravityLayout : H ≃ (AB × Bit) × Bit where
  toFun x := ((x.1,x.2.1),x.2.2)
  invFun x := (x.1.1,(x.1.2,x.2))
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

theorem GClassical_nativeCQ (R : CMatrix H H) : GClassical R ↔
    NativeClassicalWire.CQ (R.submatrix gravityLayout.symm gravityLayout.symm) := by
  constructor
  · intro h i j m n hmn
    exact h (i.1,(i.2,m)) (j.1,(j.2,n)) hmn
  · intro h x y hxy
    exact h (x.1,x.2.1) (y.1,y.2.1) x.2.2 y.2.2 hxy

theorem preserves_GClassical (R : CMatrix H H) (hR : GClassical R) :
    GClassical (evolution * R * evolutionᴴ) := by
  intro x y hxy
  rw [evolution_diagonal]
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hR x y hxy]

theorem evolved_diagonal (R : CMatrix H H) (x : H) :
    (evolution * R * evolutionᴴ) x x = R x x := by
  have he : (evolution * R * evolutionᴴ) x x =
      actualPhase x * R x x * star (actualPhase x) := by
    rw [evolution_diagonal]
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  rw [he]
  calc
    actualPhase x * R x x * star (actualPhase x) =
        (star (actualPhase x) * actualPhase x) * R x x := by ring
    _ = R x x := by rw [show star (actualPhase x)*actualPhase x=1 from phase_unit (toggle x),one_mul]

theorem G_basis_diagonal : NativeGPTProcessApplication.DiagonalMediator (Density.basis (1 : Bit)) := by
  intro g h hgh
  fin_cases g <;> fin_cases h <;> simp_all [Density.basis_matrix,Matrix.single_apply]

/-- No finite native AG/BG word through the SAME independently classical G
can give this AB output while preserving classicality at every primitive.
Q remains a separately named quantum matter communication carrier. -/
theorem no_same_classical_G_word {Code : Type*}
    (A : ProcessEmbedding.NativeAlphabet Code Bit) (declared : Set Code)
    (hcq : ∀ c ∈ declared,
      NativeClassicalWire.PreservesClassical (NativeGPTProcessApplication.jointPhi A c))
    (s : List Code) (hs : ∀ c ∈ s, c ∈ declared) :
    ((ProcessEmbedding.nativeState A s
      (Classification.productInput.tensor (Density.basis (1 : Bit)))).marginalRight).matrix ≠
        (output 1).marginalRight.matrix := by
  intro he
  have hsep := NativeGPTProcessApplication.actual_diagonal_native_separable A declared hcq s hs
    Classification.productInput Classification.productInput_separable
    (Density.basis (1 : Bit)) G_basis_diagonal
  rw [he] at hsep
  exact output_entangled hsep

/- The same output exclusion for the FULL accepted finite local GPT
operation language, including irreversible/stochastic classical updates.
This consumes the accepted law; the unitary-native result is not generalized
by assertion. The classical carrier remains the SAME two-point G. -/
abbrev LocalCone := (HermitianGPTSeparability.system Bit).cone
abbrev LocalUnit := HermitianGPTSeparability.unit Bit
abbrev QuantumProduct := HermitianGPTSeparability.product Bit Bit
abbrev ClassicalLetter := FiniteGPTMediation.GPTLetter LocalCone LocalCone
  LocalUnit LocalUnit QuantumProduct Bit

def classicalWordOutput (word : List ClassicalLetter)
    (p : FiniteGPTMediation.ClassicalState Bit) : HermitianGPTSeparability.Hermitian AB :=
  ∑ g, FiniteGPTMediation.actualRun LocalCone LocalCone LocalUnit LocalUnit
    QuantumProduct word (fun j => p.weight j •
      HermitianGPTSeparability.ofDensity Classification.productInput) g

theorem classicalWord_separable (word : List ClassicalLetter)
    (p : FiniteGPTMediation.ClassicalState Bit) :
    Classification.SeparableMatrix (HermitianGPTSeparability.matrix (classicalWordOutput word p)) := by
  have hi : HermitianGPTSeparability.ofDensity Classification.productInput ∈
      convexHull ℝ (NormalizedGPTBridge.NormalizedProducts LocalCone LocalCone
        LocalUnit LocalUnit QuantumProduct) := by
    change HermitianGPTSeparability.ofDensity Classification.productInput ∈
      convexHull ℝ (NormalizedGPTBridge.NormalizedProducts
        (HermitianGPTSeparability.system Bit).cone
        (HermitianGPTSeparability.system Bit).cone
        (HermitianGPTSeparability.system Bit).unit
        (HermitianGPTSeparability.system Bit).unit QuantumProduct)
    rw [← FiniteGPTOperationalDictionary.separability_dictionary
      (HermitianGPTSeparability.system Bit) (HermitianGPTSeparability.system Bit) QuantumProduct]
    exact (HermitianGPTSeparability.framework_separable_iff _).mpr
      Classification.productInput_separable
  have ho := NormalizedGPTBridge.normalized_actual_word LocalCone LocalCone
    LocalUnit LocalUnit QuantumProduct (HermitianGPTSeparability.unit AB)
    (HermitianGPTSeparability.system Bit).faithful
    (HermitianGPTSeparability.system Bit).faithful
    (fun a b => HermitianGPTSeparability.product_mass a b)
    word (HermitianGPTSeparability.ofDensity Classification.productInput) hi p
  apply (HermitianGPTSeparability.framework_separable_iff _).mp
  rw [FiniteGPTOperationalDictionary.separability_dictionary]
  exact ho.2

theorem no_general_classical_G_word (word : List ClassicalLetter)
    (p : FiniteGPTMediation.ClassicalState Bit) :
    HermitianGPTSeparability.matrix (classicalWordOutput word p) ≠
      (output 1).marginalRight.matrix := by
  intro he
  have hs := classicalWord_separable word p
  rw [he] at hs
  exact output_entangled hs


/-- The actual independently prepared trigger is in the declared CQ carrier. -/
theorem initial_GClassical (g : Bit) : GClassical (initial g).matrix := by
  intro x y hxy
  by_cases hx : x.2.2=g
  · by_cases hy : y.2.2=g
    · exact (hxy (hx.trans hy.symm)).elim
    · have hy' : g ≠ y.2.2 := Ne.symm hy
      simp [initial,Density.tensor,Density.basis_matrix,
        Matrix.kroneckerMap_apply,Matrix.single_apply,hy,hy']
  · have hx' : g ≠ x.2.2 := Ne.symm hx
    simp [initial,Density.tensor,Density.basis_matrix,
      Matrix.kroneckerMap_apply,Matrix.single_apply,hx,hx']

/-- Each original primitive preserves the FULL classical-G domain, including
all CQ correlations; final-only classicality is not used as a substitute. -/
theorem primitive_GClassical (R : CMatrix H H) (hR : GClassical R) :
    GClassical (copyGate*R*copyGateᴴ) ∧ GClassical (phaseGate*R*phaseGateᴴ) := by
  constructor
  · rw [copyGate_adjoint]
    have hc := basisEncoding_compression toggleEquiv R
    change copyGateᴴ*R*copyGate=R.submatrix toggleEquiv toggleEquiv at hc
    rw [copyGate_adjoint] at hc
    rw [hc]
    intro x y hxy
    exact hR (toggle x) (toggle y) hxy
  · intro x y hxy
    simp [phaseGate,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,hR x y hxy]

/-- Literal source-history applicability at all three gates and both trigger
settings, derived from the primitive law rather than an assumed source field. -/
theorem actual_history_GClassical (g : Bit) :
    GClassical (initial g).matrix ∧
    GClassical (copyGate*(initial g).matrix*copyGateᴴ) ∧
    GClassical (phaseGate*(copyGate*(initial g).matrix*copyGateᴴ)*phaseGateᴴ) ∧
    GClassical (output g).matrix := by
  have h0 := initial_GClassical g
  have h1 := (primitive_GClassical (initial g).matrix h0).1
  have h2 := (primitive_GClassical _ h1).2
  refine ⟨h0,h1,h2,?_⟩
  exact preserves_GClassical (initial g).matrix h0

end SixBirdsQGGR.Literature.CausalLocalityReturn.Native
end

/-! P6504 SOURCE CANDIDATE. Literal bridge to the accepted L3 spacetime
predicates; the auxiliary cone has no new definition of signal speed. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open scoped BigOperators

namespace SixBirdsQGGR.Literature.CausalLocalityReturn.Spacetime
open Support
open SixBirdsQGGR.Verdict

def embed (p : Support.Point) : ConcreteSemantics.Point :=
  (p.1, fun i => if i=0 then p.2 else 0)

theorem spatial_square (p q : Support.Point) :
    (∑ i, ((embed p).2 i-(embed q).2 i)^2) = (p.2-q.2)^2 := by
  norm_num [embed,Fin.sum_univ_succ]

theorem spacelike_exact (p q : Support.Point) :
    ConcreteSemantics.Spacelike (embed p) (embed q) ↔ Support.Spacelike p q := by
  change (p.1-q.1)^2 < (∑ i, ((embed p).2 i-(embed q).2 i)^2) ↔ Support.Spacelike p q
  rw [spatial_square]
  change (p.1-q.1)^2 < (p.2-q.2)^2 ↔ |q.1-p.1| < |q.2-p.2|
  rw [sq_lt_sq,abs_sub_comm p.1 q.1,abs_sub_comm p.2 q.2]

/-- CausalBefore is strict in time; Cone also admits zero-length worldline
segments. At every pair of distinct protocol event times they agree exactly. -/
theorem causalBefore_exact (p q : Support.Point) (h : p.1 < q.1) :
    ConcreteSemantics.CausalBefore (embed p) (embed q) ↔ Cone p q := by
  change (p.1 < q.1 ∧ (∑ i, ((embed p).2 i-(embed q).2 i)^2) ≤ (q.1-p.1)^2) ↔ Cone p q
  rw [spatial_square]
  change p.1 < q.1 ∧ (p.2-q.2)^2 ≤ (q.1-p.1)^2 ↔ |q.2-p.2| ≤ q.1-p.1
  constructor
  · intro hh
    have hsq : (q.2-p.2)^2 ≤ (q.1-p.1)^2 := by nlinarith [hh.2]
    simpa only [abs_of_pos (sub_pos.mpr h)] using (sq_le_sq.mp hsq)
  · intro hh
    refine ⟨h,?_⟩
    have ha : |q.2-p.2| ≤ |q.1-p.1| := by
      simpa only [abs_of_pos (sub_pos.mpr h)] using hh
    have hsq := sq_le_sq.mpr ha
    nlinarith [hsq]

end SixBirdsQGGR.Literature.CausalLocalityReturn.Spacetime
end
