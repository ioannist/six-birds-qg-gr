import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualOccupationWickReturn

/-! P6253 SOURCE ONLY / UNCOMPILED / ZERO CREDIT.
Interpreted stationary selected term, not a global Wick theorem. The Eq28
leg prescription is supplied; the phase/mode data and normal-ordered word
are separately represented and their return is derived. Fixed labeled
term only: Dyson 1/24 is retained, with no unproved integral cancellation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped InnerProductSpace BigOperators

namespace SixBirdsQGGR.Literature.StationaryExternalLegReturn

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

inductive Vertex | w | z | y | x deriving DecidableEq, Fintype
inductive Mode | A | B deriving DecidableEq
inductive Field | phi | dagger deriving DecidableEq
inductive FrequencySign | negative | positive deriving DecidableEq
inductive Flow | incoming | outgoing deriving DecidableEq

open Vertex

def vertexOrder : List Vertex := [w,z,y,x]

/-- Actual spatial labels in Eq54, independent of the displayed phases. -/
def spatialMode : Vertex → Mode
  | x => .B | z => .A | y => .A | w => .B

def opposite : Field → Field | .phi => .dagger | .dagger => .phi

/-- Supplied Eq28 plus its adjoint, using the actual source Eq11 convention. -/
def fieldFrequency : Field → FrequencySign
  | .phi => .negative | .dagger => .positive
def fieldFlow : Field → Flow | .phi => .incoming | .dagger => .outgoing
def fieldOfFrequency : FrequencySign → Field
  | .negative => .phi | .positive => .dagger

theorem field_frequency_inverse (f : Field) :
    fieldOfFrequency (fieldFrequency f) = f := by cases f <;> rfl
theorem frequency_field_inverse (s : FrequencySign) :
    fieldFrequency (fieldOfFrequency s) = s := by cases s <;> rfl

/-- Signed-frequency LABELS, not numerical inversion of exp at a time. -/
structure PhaseData where
  sign : Vertex → FrequencySign

def printedData : PhaseData := ⟨fun
  | x => .negative | z => .positive | y => .positive | w => .negative⟩
def correctedData : PhaseData := ⟨fun
  | x => .negative | z => .positive | y => .negative | w => .positive⟩

structure Leg where
  field : Field
  mode : Mode
  deriving DecidableEq

def sourceLeg (d : PhaseData) (v : Vertex) : Leg :=
  ⟨fieldOfFrequency (d.sign v),spatialMode v⟩

theorem source_leg_preserves_phase (d : PhaseData) (v : Vertex) :
    fieldFrequency (sourceLeg d v).field = d.sign v :=
  frequency_field_inverse _

theorem printed_external_flows :
    (vertexOrder.map (fun v => fieldFlow (sourceLeg printedData v).field)) =
      [.incoming,.outgoing,.outgoing,.incoming] := rfl
theorem corrected_external_flows :
    (vertexOrder.map (fun v => fieldFlow (sourceLeg correctedData v).field)) =
      [.outgoing,.outgoing,.incoming,.incoming] := rfl

/-- The selected external field leaves the OTHER field at its mass vertex. -/
def internalField (d : PhaseData) (v : Vertex) : Field :=
  opposite (sourceLeg d v).field
def selectedEdges : List (Vertex × Vertex) := [(x,z),(w,y)]
def chargedEdge (d : PhaseData) (e : Vertex × Vertex) : Prop :=
  internalField d e.1 = opposite (internalField d e.2)

theorem printed_internal_edges :
    internalField printedData x = .dagger ∧ internalField printedData z = .phi ∧
    internalField printedData w = .dagger ∧ internalField printedData y = .phi := by
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem corrected_internal_edges :
    internalField correctedData x = .dagger ∧ internalField correctedData z = .phi ∧
    internalField correctedData w = .phi ∧ internalField correctedData y = .dagger := by
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem selected_edges_charged :
    (∀ e ∈ selectedEdges, chargedEdge printedData e) ∧
    (∀ e ∈ selectedEdges, chargedEdge correctedData e) := by
  simp (config := {congrConsts := false}) [selectedEdges,chargedEdge,internalField,sourceLeg,printedData,correctedData,
    fieldOfFrequency,spatialMode,opposite]

def legOperator (l : Leg) : ActualOccupationWickReturn.Core →ₗ[ℂ] ActualOccupationWickReturn.Core :=
  match l.field,l.mode with
  | .phi,.A => ActualOccupationWickReturn.annihilateA
  | .phi,.B => ActualOccupationWickReturn.annihilateB
  | .dagger,.A => ActualOccupationWickReturn.createA
  | .dagger,.B => ActualOccupationWickReturn.createB

/-- Stable normal ordering of the selected Wick remainder. The vertex list
is the actual Eq53 order. This does not reorder a raw uncontracted product. -/
def normalLegs (d : PhaseData) : List Leg :=
  let ls := vertexOrder.map (sourceLeg d)
  ls.filter (fun l => decide (l.field = .dagger)) ++
    ls.filter (fun l => decide (l.field = .phi))
def execute (ls : List Leg) (v : ActualOccupationWickReturn.Core) :
    ActualOccupationWickReturn.Core :=
  ls.foldr (fun l acc => legOperator l acc) v

theorem printed_normal_legs : normalLegs printedData =
    [⟨.dagger,.A⟩,⟨.dagger,.A⟩,⟨.phi,.B⟩,⟨.phi,.B⟩] := rfl
theorem corrected_normal_legs : normalLegs correctedData =
    [⟨.dagger,.B⟩,⟨.dagger,.A⟩,⟨.phi,.A⟩,⟨.phi,.B⟩] := rfl

/-- The only reordering required by the actual Eq53 stable order. -/
theorem distinct_mode_creators_commute :
    ActualOccupationWickReturn.createB.comp ActualOccupationWickReturn.createA =
      ActualOccupationWickReturn.createA.comp ActualOccupationWickReturn.createB := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a = a • ActualOccupationWickReturn.ket n m := by
    simp (config := {congrConsts := false}) [ActualOccupationWickReturn.ket]
  rw [hs]
  simp (config := {congrConsts := false}) [LinearMap.comp_apply,map_smul,smul_smul,mul_comm,mul_left_comm,mul_assoc]

theorem printed_word_return (v : ActualOccupationWickReturn.Core) :
    execute (normalLegs printedData) v = ActualOccupationWickReturn.printed v := rfl
theorem corrected_word_return (v : ActualOccupationWickReturn.Core) :
    execute (normalLegs correctedData) v = ActualOccupationWickReturn.balanced v := by
  change ActualOccupationWickReturn.createB (ActualOccupationWickReturn.createA
    (ActualOccupationWickReturn.annihilateA (ActualOccupationWickReturn.annihilateB v))) =
    ActualOccupationWickReturn.createA (ActualOccupationWickReturn.createB
      (ActualOccupationWickReturn.annihilateA (ActualOccupationWickReturn.annihilateB v)))
  exact LinearMap.congr_fun distinct_mode_creators_commute _

def diagonal (d : PhaseData) (n m : ℕ) : ℂ :=
  inner ℂ (ActualOccupationWickReturn.hket n m)
    (ActualOccupationWickReturn.embed (execute (normalLegs d) (ActualOccupationWickReturn.ket n m)))

theorem printed_diagonal (n m : ℕ) : diagonal printedData n m = 0 := by
  rw [diagonal,printed_word_return]
  exact ActualOccupationWickReturn.printed_hilbert_matrix_element n m
theorem corrected_diagonal (n m : ℕ) :
    diagonal correctedData n m = (n : ℂ)*(m : ℂ) := by
  rw [diagonal,corrected_word_return]
  exact ActualOccupationWickReturn.balanced_hilbert_matrix_element n m

def signValue : FrequencySign → ℝ | .negative => -1 | .positive => 1
def phaseAt (d : PhaseData) (gamma : ℝ) (t : Vertex → ℝ) (v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(gamma:ℂ)*(t v:ℂ)*(signValue (d.sign v):ℂ))
def phaseProduct (d : PhaseData) (gamma : ℝ) (t : Vertex → ℝ) : ℂ :=
  (vertexOrder.map (phaseAt d gamma t)).prod

def printedPhase (gamma : ℝ) (t : Vertex → ℝ) : ℂ :=
  Complex.exp (Complex.I*(gamma:ℂ)*((t z-t x:ℝ):ℂ)) *
    Complex.exp (Complex.I*(gamma:ℂ)*((t y-t w:ℝ):ℂ))
def correctedPhase (gamma : ℝ) (t : Vertex → ℝ) : ℂ :=
  Complex.exp (Complex.I*(gamma:ℂ)*((t z-t x:ℝ):ℂ)) *
    Complex.exp (Complex.I*(gamma:ℂ)*((t w-t y:ℝ):ℂ))

theorem printed_phase_return (gamma : ℝ) (t : Vertex → ℝ) :
    phaseProduct printedData gamma t = printedPhase gamma t := by
  simp (config := {congrConsts := false}) only [phaseProduct,vertexOrder,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,phaseAt,printedData,signValue,printedPhase]
  simp (config := {congrConsts := false}) only [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem corrected_phase_return (gamma : ℝ) (t : Vertex → ℝ) :
    phaseProduct correctedData gamma t = correctedPhase gamma t := by
  simp (config := {congrConsts := false}) only [phaseProduct,vertexOrder,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,phaseAt,correctedData,signValue,correctedPhase]
  simp (config := {congrConsts := false}) only [← Complex.exp_add]
  congr 1
  push_cast
  ring

def centerAt (A B : Source.Space) : Mode → Source.Space | .A => A | .B => B
def packetAt (R : ℝ) (A B : Source.Space) (p : Vertex → Source.Space)
    (v : Vertex) : ℂ := Source.packetRaw R (centerAt A B (spatialMode v)) (p v)

theorem source_packet_real (R : ℝ) (a q : Source.Space) :
    star (Source.packetRaw R a q) = Source.packetRaw R a q := by
  by_cases h : q ∈ Metric.ball a R <;> simp (config := {congrConsts := false}) [Source.packetRaw,h]

def profileAt (d : PhaseData) (R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (v : Vertex) : ℂ :=
  match (sourceLeg d v).field with
  | .phi => packetAt R A B p v
  | .dagger => star (packetAt R A B p v)

theorem source_profile_return (d : PhaseData) (R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (v : Vertex) :
    profileAt d R A B p v = packetAt R A B p v := by
  unfold profileAt
  cases (sourceLeg d v).field
  · rfl
  · exact source_packet_real _ _ _

def spatialProduct (R : ℝ) (A B : Source.Space) (p : Vertex → Source.Space) : ℂ :=
  Source.packetRaw R B (p x) * Source.packetRaw R A (p z) *
    Source.packetRaw R A (p y) * Source.packetRaw R B (p w)

/-- One Eq28 normalization s at EACH external leg, with the source field's
conjugation and signed phase. No occupation factor is placed in this scalar. -/
def externalScalar (d : PhaseData) (s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (t : Vertex → ℝ) : ℂ :=
  (vertexOrder.map (fun v => s * phaseAt d gamma t v * profileAt d R A B p v)).prod

theorem external_scalar_return (d : PhaseData) (s : ℂ) (gamma R : ℝ)
    (A B : Source.Space) (p : Vertex → Source.Space) (t : Vertex → ℝ) :
    externalScalar d s gamma R A B p t =
      s^4 * spatialProduct R A B p * phaseProduct d gamma t := by
  simp (config := {congrConsts := false}) only [externalScalar,phaseProduct,vertexOrder,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,source_profile_return,packetAt,
    spatialMode,centerAt,spatialProduct]
  ring

/-- Interpreted external contribution of the selected normal-ordered term. -/
def externalTerm (d : PhaseData) (s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (t : Vertex → ℝ) (n m : ℕ) : ℂ :=
  externalScalar d s gamma R A B p t * diagonal d n m

theorem printed_external_term (s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (t : Vertex → ℝ) (n m : ℕ) :
    externalTerm printedData s gamma R A B p t n m = 0 := by
  simp (config := {congrConsts := false}) [externalTerm,printed_diagonal]

theorem corrected_external_term (s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (t : Vertex → ℝ) (n m : ℕ) :
    externalTerm correctedData s gamma R A B p t n m =
      s^4 * spatialProduct R A B p * correctedPhase gamma t * (n:ℂ)*(m:ℂ) := by
  rw [externalTerm,external_scalar_return,corrected_phase_return,corrected_diagonal]
  ring

/-- Actual oriented covariance slots left over at the two chosen edges. -/
def internalScalar (d : PhaseData) (C : Field → Vertex → Field → Vertex → ℂ) : ℂ :=
  C (internalField d x) x (internalField d z) z *
    C (internalField d w) w (internalField d y) y

theorem corrected_internal_scalar (C : Field → Vertex → Field → Vertex → ℂ) :
    internalScalar correctedData C = C .dagger x .phi z * C .phi w .dagger y := rfl

/-- A FIXED labeled selected term: four mass vertices, original static Phi,
oriented internal covariances and the interpreted external factor. The
Dyson1/24 is retained. No equality of 24 integrals is built into this object. -/
def selectedLabeledTerm (d : PhaseData) (mu s : ℂ) (gamma R : ℝ)
    (A B : Source.Space) (p : Vertex → Source.Space) (t : Vertex → ℝ)
    (Phi : Source.Space → ℂ) (C : Field → Vertex → Field → Vertex → ℂ)
    (n m : ℕ) : ℂ :=
  (1/(24:ℂ)) * (vertexOrder.map (fun v => mu*Phi (p v))).prod *
    internalScalar d C * externalTerm d s gamma R A B p t n m

theorem printed_selected_term (mu s : ℂ) (gamma R : ℝ)
    (A B : Source.Space) (p : Vertex → Source.Space) (t : Vertex → ℝ)
    (Phi : Source.Space → ℂ) (C : Field → Vertex → Field → Vertex → ℂ) (n m : ℕ) :
    selectedLabeledTerm printedData mu s gamma R A B p t Phi C n m = 0 := by
  simp (config := {congrConsts := false}) [selectedLabeledTerm,printed_external_term]

theorem corrected_selected_term (mu s : ℂ) (gamma R : ℝ)
    (A B : Source.Space) (p : Vertex → Source.Space) (t : Vertex → ℝ)
    (Phi : Source.Space → ℂ) (C : Field → Vertex → Field → Vertex → ℂ) (N : ℕ) :
    selectedLabeledTerm correctedData mu s gamma R A B p t Phi C N N =
      (mu^4*s^4*(N:ℂ)^2/24) *
      (Phi (p x)*Phi (p z)*Phi (p y)*Phi (p w)) *
      spatialProduct R A B p * correctedPhase gamma t *
      (C .dagger x .phi z * C .phi w .dagger y) := by
  rw [selectedLabeledTerm,corrected_external_term,corrected_internal_scalar]
  simp (config := {congrConsts := false}) only [vertexOrder,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ring

/-- The mass-vertex Dyson factor in coordinate time x0=ct. -/
def massVertex (m hbar c : ℂ) : ℂ := 2*Complex.I*m^2/(hbar^3*c)
/-- The scalar normalization of the actual supplied stationary Eq28 leg. -/
def stationaryNormalization (m hbar : ℝ) : ℂ :=
  (hbar:ℂ)/(Real.sqrt (2*m):ℂ)

theorem mass_vertex_fourth (m hbar c : ℂ) :
    massVertex m hbar c ^ 4 = 16*m^8/(hbar^12*c^4) := by
  simp (config := {congrConsts := false}) only [massVertex,div_pow,mul_pow,Complex.I_pow_four,pow_mul]
  ring

theorem stationary_normalization_fourth {m : ℝ} (hm : 0 < m) (hbar : ℝ) :
    stationaryNormalization m hbar ^ 4 = (hbar:ℂ)^4/(4*(m:ℂ)^2) := by
  have hs : (Real.sqrt (2*m):ℂ)^2 = 2*(m:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2*m by positivity)
  have hs4 : (Real.sqrt (2*m):ℂ)^4 = 4*(m:ℂ)^2 := by
    calc
      _ = ((Real.sqrt (2*m):ℂ)^2)^2 := by ring
      _ = _ := by rw [hs]; ring
  simp (config := {congrConsts := false}) only [stationaryNormalization,div_pow,hs4]

theorem source_unit_factor {m hbar c : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) :
    massVertex (m:ℂ) (hbar:ℂ) (c:ℂ)^4 * stationaryNormalization m hbar^4 *
      ((c:ℂ)*(hbar:ℂ))^2 = 4*(m:ℂ)^6/((hbar:ℂ)^6*(c:ℂ)^2) := by
  rw [mass_vertex_fourth,stationary_normalization_fourth hm]
  exact ActualOccupationWickReturn.dimensional_weight _ _ _
    (by exact_mod_cast hm.ne') (by exact_mod_cast hh.ne') (by exact_mod_cast hc.ne')

/-- Source Eq28-normalized, Eq44-mass-vertex, FIXED-LABEL return.
K carries the remaining covariance convention, including any factors of i.
No complete-square I^2 or 24-integral invariance is assumed or defined here. -/
theorem actual_stationary_selected_return {m hbar c : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (R G M : ℝ) (centers : Fin 4 → Source.Space) (A B : Source.Space)
    (p : Vertex → Source.Space) (t : Vertex → ℝ)
    (K : Field → Vertex → Field → Vertex → ℂ) (N : ℕ) :
    selectedLabeledTerm correctedData
      (massVertex (m:ℂ) (hbar:ℂ) (c:ℂ)) (stationaryNormalization m hbar)
      (m*c/hbar) R A B p t
      (fun q => (Source.potential G M R centers q:ℂ))
      (fun f v g u => ((c:ℂ)*(hbar:ℂ))*K f v g u) N N =
    (4*(m:ℂ)^6/((hbar:ℂ)^6*(c:ℂ)^2)) * (N:ℂ)^2/24 *
      ((Source.potential G M R centers (p x):ℂ)*
       (Source.potential G M R centers (p z):ℂ)*
       (Source.potential G M R centers (p y):ℂ)*
       (Source.potential G M R centers (p w):ℂ)) *
      spatialProduct R A B p * correctedPhase (m*c/hbar) t *
      (K .dagger x .phi z * K .phi w .dagger y) := by
  rw [corrected_selected_term,← source_unit_factor hm hh hc]
  ring

end SixBirdsQGGR.Literature.StationaryExternalLegReturn

end
