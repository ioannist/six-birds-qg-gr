import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.StationaryExternalLegReturn
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

/- Frozen construction chunk: SelectedWickGraphOrbit.lean -/

/-! P6259 SOURCE ONLY / UNCOMPILED / ZERO CREDIT.
The exact selected class: one external endpoint at every bilinear vertex,
one of each particle mode/flow role, and opposite-mode charged internal
matching. This class is constructed independently of the desired24 count.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open Vertex

def oppositeMode : Mode → Mode | .A => .B | .B => .A
def crossLeg (l : Leg) : Leg := ⟨opposite l.field,oppositeMode l.mode⟩
def canonicalLeg (r : Vertex) : Leg := sourceLeg correctedData r
def legRole : Leg → Vertex
  | ⟨.phi,.B⟩ => x | ⟨.dagger,.A⟩ => z
  | ⟨.phi,.A⟩ => y | ⟨.dagger,.B⟩ => w

def canonicalLegEquiv : Vertex ≃ Leg where
  toFun := canonicalLeg
  invFun := legRole
  left_inv r := by cases r <;> rfl
  right_inv l := by rcases l with ⟨f,m⟩; cases f <;> cases m <;> rfl

def canonicalPartner : Vertex → Vertex | x => z | z => x | y => w | w => y
theorem canonical_partner_leg (r : Vertex) :
    canonicalLeg (canonicalPartner r)=crossLeg (canonicalLeg r) := by cases r <;> rfl
theorem cross_leg_involutive (l : Leg) : crossLeg (crossLeg l)=l := by
  rcases l with ⟨f,m⟩
  cases f <;> cases m <;> rfl

/-- Raw structural data for precisely the selected two-chain contraction.
No integral, normal-order readout, multiplicity or desired equality is a
field. The charged/opposite-mode partner is NOT supplied as a permutation. -/
structure SelectedGraph where
  leg : Vertex → Leg
  bijective_leg : Function.Bijective leg
  partner : Vertex → Vertex
  partner_leg : ∀ v,leg (partner v)=crossLeg (leg v)

theorem selected_partner_involutive (G : SelectedGraph) (v : Vertex) :
    G.partner (G.partner v)=v := by
  apply G.bijective_leg.1
  rw [G.partner_leg,G.partner_leg,cross_leg_involutive]

theorem selected_partner_ne (G : SelectedGraph) (v : Vertex) : G.partner v≠v := by
  intro h
  have he := G.partner_leg v
  rw [h] at he
  have hf := congrArg Leg.field he
  rcases hl : G.leg v with ⟨f,m⟩
  cases f <;> simp [hl,crossLeg,opposite] at hf

theorem selected_graph_ext (G H : SelectedGraph) (hleg : G.leg=H.leg) : G=H := by
  rcases G with ⟨g,hg,p,hp⟩
  rcases H with ⟨h,hh,q,hq⟩
  change g=h at hleg
  subst h
  have he : p=q := by
    funext v
    apply hg.1
    exact (hp v).trans (hq v).symm
  subst q
  rfl

def roleMap (G : SelectedGraph) : Equiv.Perm Vertex :=
  canonicalLegEquiv.trans (Equiv.ofBijective G.leg G.bijective_leg).symm

theorem role_map_leg (G : SelectedGraph) (r : Vertex) :
    G.leg (roleMap G r)=canonicalLeg r := by
  exact (Equiv.ofBijective G.leg G.bijective_leg).apply_symm_apply _

theorem role_map_partner (G : SelectedGraph) (r : Vertex) :
    G.partner (roleMap G r)=roleMap G (canonicalPartner r) := by
  apply G.bijective_leg.1
  rw [G.partner_leg,role_map_leg,role_map_leg,canonical_partner_leg]

def graphOfPerm (σ : Equiv.Perm Vertex) : SelectedGraph where
  leg v := canonicalLeg (σ.symm v)
  bijective_leg := canonicalLegEquiv.bijective.comp σ.symm.bijective
  partner v := σ (canonicalPartner (σ.symm v))
  partner_leg v := by
    simp (config := {congrConsts := false}) only [Equiv.symm_apply_apply]
    exact canonical_partner_leg _

def graphPermEquiv : SelectedGraph ≃ Equiv.Perm Vertex where
  toFun := roleMap
  invFun := graphOfPerm
  left_inv G := by
    apply selected_graph_ext
    funext v
    have he := role_map_leg G ((roleMap G).symm v)
    simpa [graphOfPerm] using he.symm
  right_inv σ := by
    apply Equiv.ext
    intro r
    apply (graphOfPerm σ).bijective_leg.1
    rw [role_map_leg]
    simp [graphOfPerm]

instance selectedGraphFintype : Fintype SelectedGraph :=
  Fintype.ofEquiv (Equiv.Perm Vertex) graphPermEquiv.symm

theorem actual_selected_graph_count : Fintype.card SelectedGraph=24 := by
  rw [Fintype.card_congr graphPermEquiv,Fintype.card_perm]
  have hv : Fintype.card Vertex=4 := by decide
  rw [hv]
  norm_num

theorem selected_edges_are_exact (G : SelectedGraph) :
    G.partner (roleMap G x)=roleMap G z ∧
    G.partner (roleMap G y)=roleMap G w := by
  exact ⟨role_map_partner G x,role_map_partner G y⟩

/-- The alternative same-mode pairing is a DIFFERENT Wick class. -/
def sameModePartner : Vertex → Vertex | x => w | w => x | y => z | z => y
theorem same_mode_pairing_excluded :
    ¬∃ G : SelectedGraph,G.leg=canonicalLeg ∧ G.partner=sameModePartner := by
  rintro ⟨G,hleg,hpair⟩
  have h := G.partner_leg x
  rw [hleg,hpair] at h
  have hm := congrArg Leg.mode h
  cases hm

/-- Printed Eq54 has repeated B-in and A-out roles. It is not this balanced
class; its diagonal zero is the accepted separate discriminating control. -/
theorem printed_legs_not_selected :
    ¬∃ G : SelectedGraph,G.leg=sourceLeg printedData := by
  rintro ⟨G,hleg⟩
  have he : G.leg x=G.leg w := by rw [hleg]; rfl
  have hv := G.bijective_leg.1 he
  cases hv

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen construction chunk: SelectedWickWordReturn.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped InnerProductSpace
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open Vertex

theorem annihilators_commute :
    ActualOccupationWickReturn.annihilateA.comp ActualOccupationWickReturn.annihilateB =
      ActualOccupationWickReturn.annihilateB.comp ActualOccupationWickReturn.annihilateA := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ a
  have hs : Finsupp.single (n,m) a=a • ActualOccupationWickReturn.ket n m := by
    simp [ActualOccupationWickReturn.ket]
  rw [hs]
  cases n <;> cases m <;>
    simp (config := {congrConsts := false}) [LinearMap.comp_apply,map_smul,smul_smul,
      mul_comm,mul_left_comm,mul_assoc]

def creatorList (ls : List Leg) : List (ActualOccupationWickReturn.Core →ₗ[ℂ]
    ActualOccupationWickReturn.Core) :=
  (ls.filter (fun l => decide (l.field=.dagger))).map legOperator
def annihilatorList (ls : List Leg) : List (ActualOccupationWickReturn.Core →ₗ[ℂ]
    ActualOccupationWickReturn.Core) :=
  (ls.filter (fun l => decide (l.field=.phi))).map legOperator
def normalOperator (ls : List Leg) : ActualOccupationWickReturn.Core →ₗ[ℂ]
    ActualOccupationWickReturn.Core := (creatorList ls).prod*(annihilatorList ls).prod

theorem same_kind_creators_commute (a b : Leg) (ha : a.field=.dagger) (hb : b.field=.dagger) :
    Commute (legOperator a) (legOperator b) := by
  rcases a with ⟨af,am⟩
  rcases b with ⟨bf,bm⟩
  cases af <;> cases bf <;> simp at ha hb
  all_goals cases am <;> cases bm
  all_goals first
    | exact Commute.refl _
    | exact distinct_mode_creators_commute
    | exact distinct_mode_creators_commute.symm

theorem same_kind_annihilators_commute (a b : Leg) (ha : a.field=.phi) (hb : b.field=.phi) :
    Commute (legOperator a) (legOperator b) := by
  rcases a with ⟨af,am⟩
  rcases b with ⟨bf,bm⟩
  cases af <;> cases bf <;> simp at ha hb
  all_goals cases am <;> cases bm
  all_goals first
    | exact Commute.refl _
    | exact annihilators_commute
    | exact annihilators_commute.symm

theorem creator_list_pairwise (ls : List Leg) : (creatorList ls).Pairwise Commute := by
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  obtain ⟨la,hla,rfl⟩ := List.mem_map.mp ha
  obtain ⟨lb,hlb,rfl⟩ := List.mem_map.mp hb
  exact same_kind_creators_commute la lb
    (by simpa using (List.mem_filter.mp hla).2)
    (by simpa using (List.mem_filter.mp hlb).2)

theorem annihilator_list_pairwise (ls : List Leg) : (annihilatorList ls).Pairwise Commute := by
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  obtain ⟨la,hla,rfl⟩ := List.mem_map.mp ha
  obtain ⟨lb,hlb,rfl⟩ := List.mem_map.mp hb
  exact same_kind_annihilators_commute la lb
    (by simpa using (List.mem_filter.mp hla).2)
    (by simpa using (List.mem_filter.mp hlb).2)

theorem normal_operator_perm {a b : List Leg} (h : a.Perm b) : normalOperator a=normalOperator b := by
  have hc : (creatorList a).Perm (creatorList b) := (h.filter _).map _
  have ha : (annihilatorList a).Perm (annihilatorList b) := (h.filter _).map _
  rw [normalOperator,normalOperator,hc.prod_eq' (creator_list_pairwise a),
    ha.prod_eq' (annihilator_list_pairwise a)]

theorem operator_prod_apply (ls : List Leg) (v : ActualOccupationWickReturn.Core) :
    ((ls.map legOperator).prod) v=execute ls v := by
  induction ls generalizing v with
  | nil => rfl
  | cons l ls ih =>
    change (legOperator l * (ls.map legOperator).prod) v = legOperator l (execute ls v)
    rw [Module.End.mul_apply,ih]

theorem execute_append (a b : List Leg) (v : ActualOccupationWickReturn.Core) :
    execute (a++b) v=execute a (execute b v) := by
  induction a with
  | nil => rfl
  | cons l ls ih =>
    change legOperator l (execute (ls++b) v) = legOperator l (execute ls (execute b v))
    rw [ih]

theorem canonical_normal_operator (v : ActualOccupationWickReturn.Core) :
    normalOperator (vertexOrder.map canonicalLeg) v=execute (normalLegs correctedData) v := by
  rw [normalOperator,creatorList,annihilatorList,Module.End.mul_apply,
    operator_prod_apply,operator_prod_apply]
  exact (execute_append _ _ v).symm

theorem vertex_order_relabel_perm (σ : Equiv.Perm Vertex) :
    (vertexOrder.map σ).Perm vertexOrder := by
  have hn : vertexOrder.Nodup := by decide
  have hall : ∀ v : Vertex,v∈vertexOrder := by intro v; cases v <;> simp [vertexOrder]
  apply (List.perm_ext_iff_of_nodup (hn.map σ.injective) hn).mpr
  intro v
  constructor
  · intro _; exact hall v
  · intro _; exact List.mem_map.mpr ⟨σ.symm v,hall _,σ.apply_symm_apply v⟩

theorem graph_external_list_perm (G : SelectedGraph) :
    (vertexOrder.map G.leg).Perm (vertexOrder.map canonicalLeg) := by
  have he : G.leg=fun v => canonicalLeg ((roleMap G).symm v) := by
    funext v
    simpa using role_map_leg G ((roleMap G).symm v)
  rw [he]
  simpa [List.map_map,Function.comp_def] using
    (vertex_order_relabel_perm (roleMap G).symm).map canonicalLeg

def graphDiagonal (G : SelectedGraph) (n m : ℕ) : ℂ :=
  inner ℂ (ActualOccupationWickReturn.hket n m)
    (ActualOccupationWickReturn.embed
      (normalOperator (vertexOrder.map G.leg) (ActualOccupationWickReturn.ket n m)))

theorem actual_graph_diagonal (G : SelectedGraph) (n m : ℕ) :
    graphDiagonal G n m=(n:ℂ)*(m:ℂ) := by
  rw [graphDiagonal,normal_operator_perm (graph_external_list_perm G),canonical_normal_operator]
  exact corrected_diagonal n m

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen construction chunk: SelectedWickPointwiseReturn.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open Vertex

abbrev Spacetime := Source.Space × ℝ

theorem vertex_prod (f : Vertex → ℂ) :
    ∏ v,f v=(vertexOrder.map f).prod := by
  have hu : (Finset.univ:Finset Vertex)={w,z,y,x} := by decide
  rw [hu]
  simp (config := {congrConsts := false}) [vertexOrder]

/-- Local Eq28 leg prescription at an actual labeled vertex, before
choosing an occupation word or a desired integrated coefficient. -/
def localLeg (l : Leg) (s : ℂ) (gamma R : ℝ) (A B : Source.Space) (q : Spacetime) : ℂ :=
  s * Complex.exp (Complex.I*(gamma:ℂ)*(q.2:ℂ)*(signValue (fieldFrequency l.field):ℂ)) *
    (match l.field with
    | .phi => Source.packetRaw R (centerAt A B l.mode) q.1
    | .dagger => star (Source.packetRaw R (centerAt A B l.mode) q.1))

theorem canonical_local_leg (s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (p : Vertex → Source.Space) (t : Vertex → ℝ) (r : Vertex) :
    localLeg (canonicalLeg r) s gamma R A B (p r,t r)=
      s*phaseAt correctedData gamma t r*profileAt correctedData R A B p r := by
  cases r <;> rfl

def graphInternal (G : SelectedGraph) (q : Vertex → Spacetime)
    (C : Field → Spacetime → Field → Spacetime → ℂ) : ℂ :=
  C (opposite (G.leg (roleMap G x)).field) (q (roleMap G x))
    (opposite (G.leg (roleMap G z)).field) (q (roleMap G z)) *
  C (opposite (G.leg (roleMap G w)).field) (q (roleMap G w))
    (opposite (G.leg (roleMap G y)).field) (q (roleMap G y))

/-- One actual labeled MASS-vertex selected graph. Local external data,
actual normal-ordered word, and oriented remaining internal fields are
independent of the desired source integral. Dyson1/24 is retained. -/
def graphMassTerm (G : SelectedGraph) (mu s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (q : Vertex → Spacetime) (Phi : Source.Space → ℂ)
    (C : Field → Spacetime → Field → Spacetime → ℂ) (n m : ℕ) : ℂ :=
  (1/(24:ℂ)) * (∏ v,mu*Phi (q v).1) * graphInternal G q C *
    (∏ v,localLeg (G.leg v) s gamma R A B (q v)) * graphDiagonal G n m

theorem graph_mass_pointwise_pullback (G : SelectedGraph) (mu s : ℂ) (gamma R : ℝ)
    (A B : Source.Space) (q : Vertex → Spacetime) (Phi : Source.Space → ℂ)
    (C : Field → Spacetime → Field → Spacetime → ℂ) (n m : ℕ) :
    graphMassTerm G mu s gamma R A B q Phi C n m =
      selectedLabeledTerm correctedData mu s gamma R A B
        (fun r => (q (roleMap G r)).1) (fun r => (q (roleMap G r)).2) Phi
        (fun f r g u => C f (q (roleMap G r)) g (q (roleMap G u))) n m := by
  have hv : (∏ v,mu*Phi (q v).1)=
      (vertexOrder.map (fun r => mu*Phi (q (roleMap G r)).1)).prod := by
    rw [← vertex_prod]
    exact (Equiv.prod_comp (roleMap G) (fun v => mu*Phi (q v).1)).symm
  have hl : (∏ v,localLeg (G.leg v) s gamma R A B (q v)) =
      externalScalar correctedData s gamma R A B
        (fun r => (q (roleMap G r)).1) (fun r => (q (roleMap G r)).2) := by
    calc
      _ = ∏ r,localLeg (G.leg (roleMap G r)) s gamma R A B (q (roleMap G r)) :=
        (Equiv.prod_comp (roleMap G) _).symm
      _ = _ := by
        simp_rw [role_map_leg]
        rw [vertex_prod]
        unfold externalScalar
        congr 1
  have hi : graphInternal G q C = internalScalar correctedData
      (fun f r g u => C f (q (roleMap G r)) g (q (roleMap G u))) := by
    unfold graphInternal
    rw [role_map_leg G x,role_map_leg G z,role_map_leg G w,role_map_leg G y]
    rfl
  rw [graphMassTerm,hv,hl,hi,actual_graph_diagonal]
  rw [selectedLabeledTerm,externalTerm,corrected_diagonal]
  ring

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen construction chunk: SelectedWickProductIntegral.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set MeasureTheory
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open Vertex

def relabel {X : Type} [MeasurableSpace X] (σ : Equiv.Perm Vertex) :
    (Vertex → X) ≃ᵐ (Vertex → X) :=
  MeasurableEquiv.piCongrLeft (fun _ : Vertex => X) σ.symm

theorem relabel_apply {X : Type} [MeasurableSpace X] (σ : Equiv.Perm Vertex)
    (q : Vertex → X) (v : Vertex) : relabel σ q v=q (σ v) := by
  simpa only [relabel,Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Vertex => X) σ.symm q (σ v))

theorem relabel_measure_preserving {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (σ : Equiv.Perm Vertex) :
    MeasurePreserving (relabel σ) (Measure.pi fun _ : Vertex => μ) (Measure.pi fun _ : Vertex => μ) :=
  measurePreserving_piCongrLeft (fun _ : Vertex => μ) σ.symm

theorem relabel_integral {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (σ : Equiv.Perm Vertex) (F : (Vertex → X) → ℂ) :
    (∫ q,F (relabel σ q) ∂ Measure.pi (fun _ : Vertex => μ))=
      ∫ q,F q ∂ Measure.pi (fun _ : Vertex => μ) :=
  (relabel_measure_preserving μ σ).integral_comp' F

theorem relabel_integrable {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (σ : Equiv.Perm Vertex) (F : (Vertex → X) → ℂ)
    (hF : Integrable F (Measure.pi fun _ : Vertex => μ)) :
    Integrable (fun q => F (relabel σ q)) (Measure.pi fun _ : Vertex => μ) :=
  (relabel_measure_preserving μ σ).integrable_comp_of_integrable hF

/-- Generic spacetime dummy-variable return. The physical application below
earns integrability using accepted positive-epsilon source parents. This
generic theorem does not call an unregularized Feynman distribution L1. -/
theorem graph_mass_integral_relabel (μ : Measure Spacetime) [SigmaFinite μ]
    (G : SelectedGraph) (mu s : ℂ) (gamma R : ℝ) (A B : Source.Space)
    (Phi : Source.Space → ℂ) (C : Field → Spacetime → Field → Spacetime → ℂ) (n m : ℕ) :
    (∫ q,graphMassTerm G mu s gamma R A B q Phi C n m ∂ Measure.pi (fun _ : Vertex => μ)) =
    ∫ q,selectedLabeledTerm correctedData mu s gamma R A B (fun r => (q r).1)
      (fun r => (q r).2) Phi (fun f r g u => C f (q r) g (q u)) n m
      ∂ Measure.pi (fun _ : Vertex => μ) := by
  simp_rw [graph_mass_pointwise_pullback]
  simpa only [relabel_apply] using (relabel_integral μ (roleMap G)
    (fun q => selectedLabeledTerm correctedData mu s gamma R A B (fun r => (q r).1)
      (fun r => (q r).2) Phi (fun f r g u => C f (q r) g (q u)) n m))

def splitIndex : Vertex ≃ Fin 2 ⊕ Fin 2 where
  toFun | x => .inl 0 | z => .inl 1 | y => .inr 0 | w => .inr 1
  invFun | .inl i => if i=0 then x else z | .inr i => if i=0 then y else w
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl

def pairMap : (Vertex → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ) splitIndex).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ))).trans
    ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).prodCongr
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ))

theorem pair_map_apply (t : Vertex → ℝ) : pairMap t=((t x,t z),(t y,t w)) := rfl

def timeMeasure (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)
instance timeMeasure_finite (L : ℝ) : IsFiniteMeasure (timeMeasure L) :=
  isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
def timeCube (L : ℝ) : Measure (Vertex → ℝ) := Measure.pi (fun _ : Vertex => timeMeasure L)

theorem pair_map_measure_preserving (L : ℝ) :
    MeasurePreserving pairMap (timeCube L)
      ((Regulated.squareMeasure L).prod (Regulated.squareMeasure L)) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => timeMeasure L) splitIndex
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => timeMeasure L)
  have h3 := (measurePreserving_finTwoArrow (timeMeasure L)).prod
    (measurePreserving_finTwoArrow (timeMeasure L))
  exact h3.comp (h2.comp h1)

def twoEdge (F H : ℝ × ℝ → ℂ) (t : Vertex → ℝ) : ℂ := F (t x,t z)*H (t y,t w)

theorem two_edge_integrable (L : ℝ) (F H : ℝ × ℝ → ℂ)
    (hF : Integrable F (Regulated.squareMeasure L))
    (hH : Integrable H (Regulated.squareMeasure L)) : Integrable (twoEdge F H) (timeCube L) := by
  exact (pair_map_measure_preserving L).integrable_comp_of_integrable (hF.mul_prod hH)

theorem two_edge_integral (L : ℝ) (F H : ℝ × ℝ → ℂ) :
    (∫ t,twoEdge F H t ∂ timeCube L)=
      (∫ p,F p ∂ Regulated.squareMeasure L)*(∫ p,H p ∂ Regulated.squareMeasure L) := by
  calc
    _ = ∫ p : (ℝ × ℝ) × (ℝ × ℝ),F p.1*H p.2
        ∂ (Regulated.squareMeasure L).prod (Regulated.squareMeasure L) :=
      (pair_map_measure_preserving L).integral_comp' (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1*H p.2)
    _ = _ := integral_prod_mul F H

def graphPairedTerm (G : SelectedGraph) (W : ℂ) (F H : ℝ × ℝ → ℂ) (t : Vertex → ℝ) : ℂ :=
  W*twoEdge F H (relabel (roleMap G) t)

theorem graph_paired_integrable (G : SelectedGraph) (W : ℂ) (L : ℝ) (F H : ℝ × ℝ → ℂ)
    (hF : Integrable F (Regulated.squareMeasure L))
    (hH : Integrable H (Regulated.squareMeasure L)) :
    Integrable (graphPairedTerm G W F H) (timeCube L) :=
  (relabel_integrable (timeMeasure L) (roleMap G) (twoEdge F H)
    (two_edge_integrable L F H hF hH)).const_mul W

theorem graph_paired_integral (G : SelectedGraph) (W : ℂ) (L : ℝ) (F H : ℝ × ℝ → ℂ) :
    (∫ t,graphPairedTerm G W F H t ∂ timeCube L)=
      W*(∫ p,F p ∂ Regulated.squareMeasure L)*(∫ p,H p ∂ Regulated.squareMeasure L) := by
  change (∫ t : Vertex → ℝ,W*twoEdge F H (relabel (roleMap G) t) ∂ timeCube L) = _
  rw [integral_const_mul]
  have hr : (∫ t : Vertex → ℝ,twoEdge F H (relabel (roleMap G) t) ∂ timeCube L) =
      ∫ t : Vertex → ℝ,twoEdge F H t ∂ timeCube L :=
    relabel_integral (timeMeasure L) (roleMap G) (twoEdge F H)
  rw [hr,two_edge_integral]
  ring

theorem actual_graph_orbit_integral (W : ℂ) (L : ℝ) (F H : ℝ × ℝ → ℂ) :
    (∑ G : SelectedGraph,∫ t,graphPairedTerm G (W/24) F H t ∂ timeCube L)=
      W*(∫ p,F p ∂ Regulated.squareMeasure L)*(∫ p,H p ∂ Regulated.squareMeasure L) := by
  simp_rw [graph_paired_integral]
  simp (config := {congrConsts := false}) [Finset.sum_const,actual_selected_graph_count,nsmul_eq_mul]
  ring

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen construction chunk: ActualStationaryMassOrbit.lean -/

/-! Actual positive-epsilon source kernels, proved L1; exact mass graph
orbit return and accepted scalar boundary limit. SOURCE ONLY / UNCOMPILED.
No derivative/contact/full-W promotion is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set MeasureTheory Filter
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open Vertex

def sourceEdge (gamma eps : ℝ) (u v : Kernel.H) (p : ℝ × ℝ) : ℂ :=
  Regulated.physicalPhase gamma (p.1-p.2) * (((2*Real.pi:ℝ):ℂ)⁻¹ *
    ∫ q : ℝ,Uniform.inversePhase q (p.1-p.2)*Uniform.response gamma eps u v q)

theorem actual_source_edge_integrable {gamma eps : ℝ} (hg : 0 < gamma) (heps : 0 < eps)
    (L : ℝ) (u v : Kernel.H) : Integrable (sourceEdge gamma eps u v) (Regulated.squareMeasure L) :=
  Uniform.literalSquare_integrand_integrable hg heps L u v

theorem source_edge_integral (gamma L eps : ℝ) (u v : Kernel.H) :
    (∫ p,sourceEdge gamma eps u v p ∂ Regulated.squareMeasure L)=
      Uniform.literalFrequencySquare gamma L eps u v := rfl

theorem response_neg (gamma eps : ℝ) (u v : Kernel.H) (q : ℝ) :
    Uniform.response gamma eps u v (-q)=Uniform.response gamma eps u v q := by
  unfold Uniform.response Uniform.joint Regulated.resolvent
  simp

theorem inverse_response_even (gamma eps : ℝ) (u v : Kernel.H) (tau : ℝ) :
    (∫ q : ℝ,Uniform.inversePhase q (-tau)*Uniform.response gamma eps u v q)=
      ∫ q : ℝ,Uniform.inversePhase q tau*Uniform.response gamma eps u v q := by
  calc
    _ = ∫ q : ℝ,Uniform.inversePhase (-q) tau*Uniform.response gamma eps u v (-q) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun q => by
        dsimp only
        rw [response_neg]
        congr 1
        unfold Uniform.inversePhase
        congr 1
        push_cast
        ring)
    _ = _ := integral_neg_eq_self
      (fun q : ℝ => Uniform.inversePhase q tau*Uniform.response gamma eps u v q) volume

/-- Corrected second external phase, with the original covariance slot
w-phi/y-dagger retained. Only scalar time-reversal evenness is used. -/
theorem corrected_second_edge_orientation (gamma eps : ℝ) (u v : Kernel.H) (a b : ℝ) :
    sourceEdge gamma eps u v (a,b)=
      Complex.exp (Complex.I*(gamma:ℂ)*((b-a:ℝ):ℂ)) * (((2*Real.pi:ℝ):ℂ)⁻¹ *
        ∫ q : ℝ,Uniform.inversePhase q (b-a)*Uniform.response gamma eps u v q) := by
  have he := inverse_response_even gamma eps u v (a-b)
  rw [show -(a-b)=b-a by ring] at he
  rw [sourceEdge,← he]
  unfold Regulated.physicalPhase
  congr 2
  push_cast
  ring

theorem sphere_coordinate_swap (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (s : ℂ) :
    sphereCoordinate G M R centers i j s=sphereCoordinate G M R centers j i s := by
  change (∫ p : Source.Space × Source.Space,
      (Coulomb.coulombKernel G M R centers p:ℂ)*Complex.exp (-s*(dist p.1 p.2:ℂ))
        ∂ (Coulomb.ballMeasure R (centers i)).prod (Coulomb.ballMeasure R (centers j))) =
    ∫ p : Source.Space × Source.Space,
      (Coulomb.coulombKernel G M R centers p:ℂ)*Complex.exp (-s*(dist p.1 p.2:ℂ))
        ∂ (Coulomb.ballMeasure R (centers j)).prod (Coulomb.ballMeasure R (centers i))
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards [] with p
  simp (config := {congrConsts := false}) [Coulomb.coulombKernel,dist_comm,mul_comm,mul_left_comm,mul_assoc]

/-- Actual separated REAL source vertices, not arbitrary L2 bra/ket,
earn the transpose symmetry needed for the scalar square. -/
theorem actual_response_swap {G M R eps : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (gamma q : ℝ) (heps : 0 < eps) :
    Uniform.response gamma eps (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) q =
      Uniform.response gamma eps (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i) q := by
  rw [actual_helmholtz centers hG hM hR i j hsep gamma q heps,
    actual_helmholtz centers hG hM hR j i (by simpa [dist_comm] using hsep) gamma q heps,
    sphere_coordinate_swap]

theorem actual_source_edge_swap {G M R eps : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (gamma : ℝ) (heps : 0 < eps) :
    sourceEdge gamma eps (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) =
      sourceEdge gamma eps (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i) := by
  funext p
  unfold sourceEdge
  simp_rw [actual_response_swap centers hG hM hR i j hsep gamma _ heps]

def sourceWeight (G : SelectedGraph) (m hbar c : ℝ) (N : ℕ) : ℂ :=
  massVertex (m:ℂ) (hbar:ℂ) (c:ℂ)^4 * stationaryNormalization m hbar^4 *
    ((c:ℂ)*(hbar:ℂ))^2 * graphDiagonal G N N /24
def sourceQ (m hbar c : ℝ) (N : ℕ) : ℂ :=
  4*(m:ℂ)^6*(N:ℂ)^2/((hbar:ℂ)^6*(c:ℂ)^2)

theorem actual_source_weight {m hbar c : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (G : SelectedGraph) (N : ℕ) : sourceWeight G m hbar c N=sourceQ m hbar c N/24 := by
  rw [sourceWeight,source_unit_factor hm hh hc,actual_graph_diagonal]
  unfold sourceQ
  ring

/-- Paired actual selected source graph: all spatial factors are the SAME
accepted bilinear source vertices; both oriented exchanged edges retained.
Its coefficient is derived from local mass/leg/covariance factors and the
actual graph word, not inserted as Q or an assumed I-squared. -/
def actualPairedMassGraph (G : SelectedGraph) (m hbar c gamma eps : ℝ) (N : ℕ)
    (uA uB : Kernel.H) (t : Vertex → ℝ) : ℂ :=
  graphPairedTerm G (sourceWeight G m hbar c N)
    (sourceEdge gamma eps uB uA) (sourceEdge gamma eps uA uB) t

theorem actual_paired_graph_integrable {m hbar c gamma eps : ℝ} (hg : 0 < gamma)
    (heps : 0 < eps) (G : SelectedGraph) (L : ℝ) (N : ℕ) (uA uB : Kernel.H) :
    Integrable (actualPairedMassGraph G m hbar c gamma eps N uA uB) (timeCube L) :=
  graph_paired_integrable G _ L _ _
    (actual_source_edge_integrable hg heps L uB uA)
    (actual_source_edge_integrable hg heps L uA uB)

def actualMassOrbit (m hbar c gamma L eps : ℝ) (N : ℕ) (uA uB : Kernel.H) : ℂ :=
  ∑ G : SelectedGraph,∫ t,actualPairedMassGraph G m hbar c gamma eps N uA uB t ∂ timeCube L

theorem actual_mass_orbit_product {m hbar c : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (gamma L eps : ℝ) (N : ℕ) (uA uB : Kernel.H) :
    actualMassOrbit m hbar c gamma L eps N uA uB = sourceQ m hbar c N *
      Uniform.literalFrequencySquare gamma L eps uB uA *
      Uniform.literalFrequencySquare gamma L eps uA uB := by
  unfold actualMassOrbit actualPairedMassGraph
  simp_rw [actual_source_weight hm hh hc]
  rw [actual_graph_orbit_integral,source_edge_integral,source_edge_integral]

theorem actual_sphere_mass_orbit_square {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) (heps : 0 < eps)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (gamma L : ℝ) (N : ℕ) :
    actualMassOrbit m hbar c gamma L eps N
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) =
      sourceQ m hbar c N *
        Uniform.literalFrequencySquare gamma L eps
          (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)^2 := by
  rw [actual_mass_orbit_product hm hh hc]
  have hs := actual_source_edge_swap centers hG hM hR i j hsep gamma heps
  have hi : Uniform.literalFrequencySquare gamma L eps
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) =
      Uniform.literalFrequencySquare gamma L eps
        (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i) :=
    congrArg (fun F : ℝ × ℝ → ℂ => ∫ p,F p ∂ Regulated.squareMeasure L) hs
  rw [hi]
  ring

/-- Exact scalar MASS-topology boundary coefficient. This is the accepted
massiveLine, not sourceMomentumLine or the full derivative-vertex sum. -/
theorem actual_sphere_mass_orbit_boundary {m hbar c G M R gamma L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) (hg : 0 < gamma) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (N : ℕ) :
    Tendsto (fun eps : ℝ => actualMassOrbit m hbar c gamma L eps N
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j)) (𝓝[>] 0)
      (𝓝 (sourceQ m hbar c N *
        Kernel.massiveLine gamma L hg hL
          (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)^2)) := by
  have ht := (Uniform.literalFrequencySquare_tendsto_massiveLine hg hL
    (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)).pow 2
  apply (ht.const_mul (sourceQ m hbar c N)).congr'
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact (actual_sphere_mass_orbit_square hm hh hc heps centers hG hM hR i j hsep gamma L N).symm

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen construction chunk: CoordinateSelectedMassReturn.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

/-- Actual source coordinate integral: each spatial pair is integrated
at FIXED q0, with the original Phi, sharp spheres,1/V and4pi-distance
kernel in sphereCoordinate. Then q0 is integrated with dq0/(2pi), then
the finite time square. No unjustified q0/coordinate Fubini is used. -/
def coordinateEdge (G M R gamma eps : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (p : ℝ × ℝ) : ℂ :=
  Regulated.physicalPhase gamma (p.1-p.2) * (((2*Real.pi:ℝ):ℂ)⁻¹ *
    ∫ q : ℝ,Uniform.inversePhase q (p.1-p.2) *
      sphereCoordinate G M R centers i j (upperRoot (gamma^2-q^2) eps))

theorem coordinate_edge_source_return {G M R eps : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (gamma : ℝ) (heps : 0 < eps) :
    coordinateEdge G M R gamma eps centers i j =
      sourceEdge gamma eps (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) := by
  funext p
  unfold coordinateEdge sourceEdge
  simp_rw [← actual_helmholtz centers hG hM hR i j hsep gamma _ heps]

theorem coordinate_q0_integrable {G M R gamma eps : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j))
    (hg : 0 < gamma) (heps : 0 < eps) (tau : ℝ) :
    Integrable (fun q : ℝ => Uniform.inversePhase q tau *
      sphereCoordinate G M R centers i j (upperRoot (gamma^2-q^2) eps)) := by
  simp_rw [← actual_helmholtz centers hG hM hR i j hsep gamma _ heps]
  exact Uniform.response_inverse_integrable hg heps _ _ tau

theorem coordinate_edge_integrable {G M R gamma eps : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j))
    (hg : 0 < gamma) (heps : 0 < eps) (L : ℝ) :
    Integrable (coordinateEdge G M R gamma eps centers i j) (Regulated.squareMeasure L) := by
  rw [coordinate_edge_source_return centers hG hM hR i j hsep gamma heps]
  exact actual_source_edge_integrable hg heps L _ _

def coordinateMassGraph (W : SelectedGraph) (m hbar c G M R gamma eps : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) (t : Vertex → ℝ) : ℂ :=
  graphPairedTerm W (sourceWeight W m hbar c N)
    (coordinateEdge G M R gamma eps centers j i)
    (coordinateEdge G M R gamma eps centers i j) t

def coordinateMassOrbit (m hbar c G M R gamma L eps : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) : ℂ :=
  ∑ W : SelectedGraph,∫ t,coordinateMassGraph W m hbar c G M R gamma eps centers i j N t ∂ timeCube L

theorem coordinate_mass_graph_integrable {G M R gamma eps : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j))
    (hg : 0 < gamma) (heps : 0 < eps) (L m hbar c : ℝ) (N : ℕ) (W : SelectedGraph) :
    Integrable (coordinateMassGraph W m hbar c G M R gamma eps centers i j N) (timeCube L) :=
  graph_paired_integrable W _ L _ _
    (coordinate_edge_integrable centers hG hM hR j i (by simpa [dist_comm] using hsep) hg heps L)
    (coordinate_edge_integrable centers hG hM hR i j hsep hg heps L)

theorem coordinate_orbit_source_return {G M R eps : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j))
    (gamma L m hbar c : ℝ) (heps : 0 < eps) (N : ℕ) :
    coordinateMassOrbit m hbar c G M R gamma L eps centers i j N =
      actualMassOrbit m hbar c gamma L eps N
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) := by
  unfold coordinateMassOrbit coordinateMassGraph actualMassOrbit actualPairedMassGraph
  simp_rw [coordinate_edge_source_return centers hG hM hR i j hsep gamma heps,
    coordinate_edge_source_return centers hG hM hR j i (by simpa [dist_comm] using hsep) gamma heps]

/-- Full selected balanced MASS graph orbit, with actual source coordinate
pairings and proved24/Dyson cancellation. Covariance conventions are the
literal source +prescription; no pi or contact replacement is asserted. -/
theorem actual_coordinate_mass_orbit_coefficient {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) (heps : 0 < eps)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (gamma L : ℝ) (N : ℕ) :
    coordinateMassOrbit m hbar c G M R gamma L eps centers i j N =
      sourceQ m hbar c N *
        Uniform.literalFrequencySquare gamma L eps
          (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)^2 := by
  rw [coordinate_orbit_source_return centers hG hM hR i j hsep gamma L m hbar c heps N]
  exact actual_sphere_mass_orbit_square hm hh hc heps centers hG hM hR i j hsep gamma L N

theorem actual_coordinate_mass_orbit_boundary {m hbar c G M R gamma L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) (hg : 0 < gamma) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (N : ℕ) :
    Tendsto (fun eps : ℝ => coordinateMassOrbit m hbar c G M R gamma L eps centers i j N)
      (𝓝[>] 0) (𝓝 (sourceQ m hbar c N *
        Kernel.massiveLine gamma L hg hL
          (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)^2)) := by
  apply (actual_sphere_mass_orbit_boundary hm hh hc hg hL centers hG hM hR i j hsep N).congr'
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact (coordinate_orbit_source_return centers hG hM hR i j hsep gamma L m hbar c heps N).symm

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen raw-return construction: RawSpatialPairing.lean -/

/-! P6260 SOURCE ONLY / UNCOMPILED. Fixed-energy source covariance and
actual spatial pairing; no target integral equality is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open Vertex

def energyRoot (gamma eps q : ℝ) : ℂ := upperRoot (gamma^2-q^2) eps
def spatialCovariance (gamma eps q : ℝ) (a b : Source.Space) : ℂ :=
  Complex.exp (-energyRoot gamma eps q*(dist a b:ℂ))/((4*Real.pi*dist a b:ℝ):ℂ)

theorem spatial_covariance_swap (gamma eps q : ℝ) (a b : Source.Space) :
    spatialCovariance gamma eps q a b=spatialCovariance gamma eps q b a := by
  simp [spatialCovariance,dist_comm]

/-- The actual Phi times normalized packetRaw at both independent spatial
vertices, multiplied by the fixed-energy scalar covariance. -/
def rawSpatialPair (G M R gamma eps q : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (p : Source.Space × Source.Space) : ℂ :=
  Source.vertexRaw G M R centers i p.1*Source.vertexRaw G M R centers j p.2*
    spatialCovariance gamma eps q p.1 p.2

theorem raw_spatial_pair_indicator {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0 < R) (i j : Fin 4) (gamma eps q : ℝ) :
    rawSpatialPair G M R gamma eps q centers i j =
      (Metric.ball (centers i) R ×ˢ Metric.ball (centers j) R).indicator
        (fun p => (Coulomb.coulombKernel G M R centers p:ℂ)*
          Complex.exp (-energyRoot gamma eps q*(dist p.1 p.2:ℂ))) := by
  funext p
  by_cases hi : p.1 ∈ Metric.ball (centers i) R
  · by_cases hj : p.2 ∈ Metric.ball (centers j) R
    · rw [Set.indicator_of_mem (show p ∈ Metric.ball (centers i) R ×ˢ Metric.ball (centers j) R from ⟨hi,hj⟩)]
      rw [Coulomb.coulombKernel_eq_vertexRaw_on_balls centers hR i j hi hj]
      unfold rawSpatialPair spatialCovariance
      ring
    · simp (config := {congrConsts := false}) [rawSpatialPair,Source.vertexRaw,Source.packetRaw,hi,hj]
  · simp (config := {congrConsts := false}) [rawSpatialPair,Source.vertexRaw,Source.packetRaw,hi]

theorem raw_spatial_pair_integrable {G M R eps : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (gamma q : ℝ) (heps : 0 < eps) :
    Integrable (rawSpatialPair G M R gamma eps q centers i j)
      ((volume:Measure Source.Space).prod (volume:Measure Source.Space)) := by
  rw [raw_spatial_pair_indicator centers hR]
  apply (integrable_indicator_iff (measurableSet_ball.prod measurableSet_ball)).mpr
  have hi := coordinate_integrable (μ := Coulomb.pairMeasure R centers i j)
    (fun p => dist p.1 p.2) (fun p => (Coulomb.coulombKernel G M R centers p:ℂ))
    (continuous_fst.dist continuous_snd).measurable (ae_of_all _ (fun _ => dist_nonneg))
    (Coulomb.coulombKernel_integrable centers hG hM hR i j hsep).ofReal
    (upperRoot_re_pos (gamma^2-q^2) heps).le
  simpa [Coulomb.pairMeasure,Coulomb.ballMeasure,Measure.prod_restrict,energyRoot] using hi

theorem raw_spatial_pair_integral {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hR : 0 < R) (i j : Fin 4) (gamma eps q : ℝ) :
    (∫ p,rawSpatialPair G M R gamma eps q centers i j p
      ∂ ((volume:Measure Source.Space).prod (volume:Measure Source.Space))) =
      sphereCoordinate G M R centers i j (energyRoot gamma eps q) := by
  rw [raw_spatial_pair_indicator centers hR,
    integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  change (∫ p : Source.Space × Source.Space,
      (Coulomb.coulombKernel G M R centers p:ℂ)*
        Complex.exp (-energyRoot gamma eps q*(dist p.1 p.2:ℂ))
        ∂ (((volume:Measure Source.Space).prod volume).restrict
          (Metric.ball (centers i) R ×ˢ Metric.ball (centers j) R))) =
    ∫ p : Source.Space × Source.Space,
      (Coulomb.coulombKernel G M R centers p:ℂ)*
        Complex.exp (-energyRoot gamma eps q*(dist p.1 p.2:ℂ))
        ∂ ((volume:Measure Source.Space).restrict (Metric.ball (centers i) R)).prod
          ((volume:Measure Source.Space).restrict (Metric.ball (centers j) R))
  rw [Measure.prod_restrict]

def fourPairMap (X : Type) [MeasurableSpace X] : (Vertex → X) ≃ᵐ (X × X) × (X × X) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => X) splitIndex).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => X))).trans
    ((MeasurableEquiv.finTwoArrow : (Fin 2 → X) ≃ᵐ X × X).prodCongr
      (MeasurableEquiv.finTwoArrow : (Fin 2 → X) ≃ᵐ X × X))

theorem four_pair_map_apply {X : Type} [MeasurableSpace X] (p : Vertex → X) :
    fourPairMap X p=((p x,p z),(p y,p w)) := rfl

theorem four_pair_map_measure_preserving {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (fourPairMap X) (Measure.pi fun _ : Vertex => μ)
      ((μ.prod μ).prod (μ.prod μ)) := by
  exact ((measurePreserving_finTwoArrow μ).prod (measurePreserving_finTwoArrow μ)).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => μ)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => μ) splitIndex))

def spatialCube : Measure (Vertex → Source.Space) := Measure.pi (fun _ : Vertex => (volume:Measure Source.Space))

theorem two_spatial_pairs_integrable (F H : Source.Space × Source.Space → ℂ)
    (hF : Integrable F ((volume:Measure Source.Space).prod volume))
    (hH : Integrable H ((volume:Measure Source.Space).prod volume)) :
    Integrable (fun p : Vertex → Source.Space => F (p x,p z)*H (p y,p w)) spatialCube :=
  (four_pair_map_measure_preserving (volume:Measure Source.Space)).integrable_comp_of_integrable
    (hF.mul_prod hH)

theorem two_spatial_pairs_integral (F H : Source.Space × Source.Space → ℂ) :
    (∫ p : Vertex → Source.Space,F (p x,p z)*H (p y,p w) ∂ spatialCube) =
      (∫ p,F p ∂ ((volume:Measure Source.Space).prod volume))*
      (∫ p,H p ∂ ((volume:Measure Source.Space).prod volume)) := by
  calc
    _ = ∫ p : (Source.Space × Source.Space) × (Source.Space × Source.Space),F p.1*H p.2
        ∂ ((volume:Measure Source.Space).prod volume).prod ((volume:Measure Source.Space).prod volume) :=
      (four_pair_map_measure_preserving (volume:Measure Source.Space)).integral_comp'
        (fun p : (Source.Space × Source.Space) × (Source.Space × Source.Space) => F p.1*H p.2)
    _ = _ := integral_prod_mul F H

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen raw-return construction: RawFixedEnergyGraph.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set MeasureTheory
open scoped BigOperators Topology
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open Vertex

def physicalGamma (m hbar c : ℝ) : ℝ := m*c/hbar

/-- Two fixed line energies, attached to the actual charged covariance
orientations. This is not a product of prepaired source edges. -/
def twoEnergyCovariance (gamma eps : ℝ) (e : ℝ × ℝ) :
    Field → Spacetime → Field → Spacetime → ℂ
  | .dagger,a,.phi,b => Uniform.inversePhase e.1 (a.2-b.2)*spatialCovariance gamma eps e.1 a.1 b.1
  | .phi,a,.dagger,b => Uniform.inversePhase e.2 (a.2-b.2)*spatialCovariance gamma eps e.2 a.1 b.1
  | _,_,_,_ => 0

/-- Independent local graph data at four free spatial vertices and two
fixed energies. Original mass/leg normalization, Phi, packetRaw, fields,
normal-ordered word and Dyson1/24 all remain inside graphMassTerm. -/
def rawEnergyGraph (W : SelectedGraph) (m hbar c G M R eps : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ)
    (t : Vertex → ℝ) (p : Vertex → Source.Space) (e : ℝ × ℝ) : ℂ :=
  graphMassTerm W (massVertex (m:ℂ) (hbar:ℂ) (c:ℂ)) (stationaryNormalization m hbar)
    (physicalGamma m hbar c) R (centers i) (centers j) (fun v => (p v,t v))
    (fun a => (Source.potential G M R centers a:ℂ))
    (fun f a g b => ((c:ℂ)*(hbar:ℂ))*twoEnergyCovariance (physicalGamma m hbar c) eps e f a g b) N N

def canonicalRawEnergy (m hbar c G M R eps : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) (t : Vertex → ℝ) (p : Vertex → Source.Space) (e : ℝ × ℝ) : ℂ :=
  selectedLabeledTerm correctedData (massVertex (m:ℂ) (hbar:ℂ) (c:ℂ))
    (stationaryNormalization m hbar) (physicalGamma m hbar c) R (centers i) (centers j) p t
    (fun a => (Source.potential G M R centers a:ℂ))
    (fun f v g u => ((c:ℂ)*(hbar:ℂ))*
      twoEnergyCovariance (physicalGamma m hbar c) eps e f (p v,t v) g (p u,t u)) N N

theorem raw_energy_graph_pullback (W : SelectedGraph) (m hbar c G M R eps : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ)
    (t : Vertex → ℝ) (p : Vertex → Source.Space) (e : ℝ × ℝ) :
    rawEnergyGraph W m hbar c G M R eps centers i j N t p e =
      canonicalRawEnergy m hbar c G M R eps centers i j N
        (relabel (roleMap W) t) (relabel (roleMap W) p) e := by
  have hp : relabel (roleMap W) p=(fun v => p (roleMap W v)) :=
    funext (fun v => relabel_apply (roleMap W) p v)
  have ht : relabel (roleMap W) t=(fun v => t (roleMap W v)) :=
    funext (fun v => relabel_apply (roleMap W) t v)
  simpa only [rawEnergyGraph,canonicalRawEnergy,hp,ht] using
    (graph_mass_pointwise_pullback W (massVertex (m:ℂ) (hbar:ℂ) (c:ℂ))
      (stationaryNormalization m hbar) (physicalGamma m hbar c) R (centers i) (centers j)
      (fun v => (p v,t v)) (fun a => (Source.potential G M R centers a:ℂ))
      (fun f a g b => ((c:ℂ)*(hbar:ℂ))*twoEnergyCovariance
        (physicalGamma m hbar c) eps e f a g b) N N)

def fixedEnergyPhase (gamma : ℝ) (t : Vertex → ℝ) (e : ℝ × ℝ) : ℂ :=
  correctedPhase gamma t*Uniform.inversePhase e.1 (t x-t z)*Uniform.inversePhase e.2 (t w-t y)

/-- Factorization is a PROVED consequence of the independent local graph,
not its definition. The second covariance is reversed spatially by dist
symmetry, while its w-y time/frequency orientation is still retained. -/
theorem canonical_raw_energy_factorization {m hbar c : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (G M R eps : ℝ) (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ)
    (t : Vertex → ℝ) (p : Vertex → Source.Space) (e : ℝ × ℝ) :
    canonicalRawEnergy m hbar c G M R eps centers i j N t p e =
      (sourceQ m hbar c N/24)*fixedEnergyPhase (physicalGamma m hbar c) t e *
        rawSpatialPair G M R (physicalGamma m hbar c) eps e.1 centers j i (p x,p z) *
        rawSpatialPair G M R (physicalGamma m hbar c) eps e.2 centers i j (p y,p w) := by
  unfold canonicalRawEnergy physicalGamma
  rw [actual_stationary_selected_return hm hh hc]
  simp (config := {congrConsts := false}) only [twoEnergyCovariance]
  rw [spatial_covariance_swap (m*c/hbar) eps e.2 (p w) (p y)]
  unfold sourceQ fixedEnergyPhase rawSpatialPair Source.vertexRaw spatialProduct
  ring

theorem canonical_raw_spatial_integrable {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (N : ℕ) (t : Vertex → ℝ) (e : ℝ × ℝ) :
    Integrable (fun p => canonicalRawEnergy m hbar c G M R eps centers i j N t p e) spatialCube := by
  simp_rw [canonical_raw_energy_factorization hm hh hc]
  have hi := two_spatial_pairs_integrable
    (rawSpatialPair G M R (physicalGamma m hbar c) eps e.1 centers j i)
    (rawSpatialPair G M R (physicalGamma m hbar c) eps e.2 centers i j)
    (raw_spatial_pair_integrable centers hG hM hR j i (by simpa [dist_comm] using hsep) _ e.1 heps)
    (raw_spatial_pair_integrable centers hG hM hR i j hsep _ e.2 heps)
  simpa [mul_assoc] using hi.const_mul ((sourceQ m hbar c N/24)*fixedEnergyPhase (physicalGamma m hbar c) t e)

theorem canonical_raw_spatial_integral {m hbar c : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (G M R eps : ℝ) (centers : Fin 4 → Source.Space) (hR : 0 < R)
    (i j : Fin 4) (N : ℕ) (t : Vertex → ℝ) (e : ℝ × ℝ) :
    (∫ p,canonicalRawEnergy m hbar c G M R eps centers i j N t p e ∂ spatialCube) =
      (sourceQ m hbar c N/24)*fixedEnergyPhase (physicalGamma m hbar c) t e *
        sphereCoordinate G M R centers j i (energyRoot (physicalGamma m hbar c) eps e.1)*
        sphereCoordinate G M R centers i j (energyRoot (physicalGamma m hbar c) eps e.2) := by
  simp_rw [canonical_raw_energy_factorization hm hh hc]
  rw [show (fun p : Vertex → Source.Space =>
      sourceQ m hbar c N/24*fixedEnergyPhase (physicalGamma m hbar c) t e *
        rawSpatialPair G M R (physicalGamma m hbar c) eps e.1 centers j i (p x,p z) *
        rawSpatialPair G M R (physicalGamma m hbar c) eps e.2 centers i j (p y,p w)) =
      (fun p => (sourceQ m hbar c N/24*fixedEnergyPhase (physicalGamma m hbar c) t e)*
        (rawSpatialPair G M R (physicalGamma m hbar c) eps e.1 centers j i (p x,p z)*
        rawSpatialPair G M R (physicalGamma m hbar c) eps e.2 centers i j (p y,p w))) by
      funext p; ring]
  rw [integral_const_mul,two_spatial_pairs_integral,raw_spatial_pair_integral centers hR,
    raw_spatial_pair_integral centers hR]
  ring

theorem raw_graph_spatial_integrable {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (W : SelectedGraph) (N : ℕ) (t : Vertex → ℝ) (e : ℝ × ℝ) :
    Integrable (fun p => rawEnergyGraph W m hbar c G M R eps centers i j N t p e) spatialCube := by
  simp_rw [raw_energy_graph_pullback]
  exact relabel_integrable (volume:Measure Source.Space) (roleMap W) _
    (canonical_raw_spatial_integrable hm hh hc centers hG hM hR i j hsep heps N _ e)

theorem raw_graph_spatial_integral {m hbar c : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (G M R eps : ℝ) (centers : Fin 4 → Source.Space) (hR : 0 < R)
    (i j : Fin 4) (W : SelectedGraph) (N : ℕ) (t : Vertex → ℝ) (e : ℝ × ℝ) :
    (∫ p,rawEnergyGraph W m hbar c G M R eps centers i j N t p e ∂ spatialCube) =
      (sourceQ m hbar c N/24)*fixedEnergyPhase (physicalGamma m hbar c) (relabel (roleMap W) t) e *
        sphereCoordinate G M R centers j i (energyRoot (physicalGamma m hbar c) eps e.1)*
        sphereCoordinate G M R centers i j (energyRoot (physicalGamma m hbar c) eps e.2) := by
  simp_rw [raw_energy_graph_pullback]
  unfold spatialCube
  rw [relabel_integral (volume:Measure Source.Space) (roleMap W)
    (fun p => canonicalRawEnergy m hbar c G M R eps centers i j N
      (relabel (roleMap W) t) p e)]
  exact canonical_raw_spatial_integral hm hh hc G M R eps centers hR i j N _ e

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end

/- Frozen raw-return construction: RawToCoordinateMassReturn.lean -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace SixBirdsQGGR.Literature.StationaryWickOrbitReturn
open SixBirdsQGGR.Literature.StationaryExternalLegReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open Vertex

def inverseNormalization : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹

/-- The new primitive is the integral of the INDEPENDENT RAW LOCAL GRAPH:
four spatial vertices first, then the two independent fixed energies.
No sourceWeight, coordinateEdge, paired graph or I-squared is in this
definition. Each covariance has its own dq0/(2pi) normalization. -/
def rawPairedGraph (W : SelectedGraph) (m hbar c G M R eps : ℝ)
    (centers : Fin 4 → Source.Space) (i j : Fin 4) (N : ℕ) (t : Vertex → ℝ) : ℂ :=
  inverseNormalization^2 * ∫ e : ℝ × ℝ,
    (∫ p : Vertex → Source.Space,
      rawEnergyGraph W m hbar c G M R eps centers i j N t p e ∂ spatialCube)
      ∂ ((volume:Measure ℝ).prod volume)

theorem raw_postspatial_energy_integrable {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (W : SelectedGraph) (N : ℕ) (t : Vertex → ℝ) :
    Integrable (fun e : ℝ × ℝ => ∫ p,
      rawEnergyGraph W m hbar c G M R eps centers i j N t p e ∂ spatialCube)
      ((volume:Measure ℝ).prod volume) := by
  have hg : 0 < physicalGamma m hbar c := div_pos (mul_pos hm hc) hh
  have ha := coordinate_q0_integrable centers hG hM hR j i (by simpa [dist_comm] using hsep)
    hg heps ((relabel (roleMap W) t) x-(relabel (roleMap W) t) z)
  have hb := coordinate_q0_integrable centers hG hM hR i j hsep
    hg heps ((relabel (roleMap W) t) w-(relabel (roleMap W) t) y)
  have hi := (ha.mul_prod hb).const_mul
    (sourceQ m hbar c N/24*correctedPhase (physicalGamma m hbar c) (relabel (roleMap W) t))
  simp_rw [raw_graph_spatial_integral hm hh hc G M R eps centers hR i j W N t]
  simpa [fixedEnergyPhase,energyRoot,mul_assoc,mul_comm,mul_left_comm] using hi

theorem raw_paired_frequency_factorization {m hbar c : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (G M R eps : ℝ) (centers : Fin 4 → Source.Space) (hR : 0 < R)
    (i j : Fin 4) (W : SelectedGraph) (N : ℕ) (t : Vertex → ℝ) :
    rawPairedGraph W m hbar c G M R eps centers i j N t =
      (sourceQ m hbar c N/24)*correctedPhase (physicalGamma m hbar c) (relabel (roleMap W) t)*
      (inverseNormalization * ∫ a : ℝ,
        Uniform.inversePhase a ((relabel (roleMap W) t) x-(relabel (roleMap W) t) z)*
          sphereCoordinate G M R centers j i (energyRoot (physicalGamma m hbar c) eps a)) *
      (inverseNormalization * ∫ b : ℝ,
        Uniform.inversePhase b ((relabel (roleMap W) t) w-(relabel (roleMap W) t) y)*
          sphereCoordinate G M R centers i j (energyRoot (physicalGamma m hbar c) eps b)) := by
  unfold rawPairedGraph
  simp_rw [raw_graph_spatial_integral hm hh hc G M R eps centers hR i j W N t]
  have hf : (fun e : ℝ × ℝ =>
      (sourceQ m hbar c N/24)*fixedEnergyPhase (physicalGamma m hbar c) (relabel (roleMap W) t) e *
        sphereCoordinate G M R centers j i (energyRoot (physicalGamma m hbar c) eps e.1)*
        sphereCoordinate G M R centers i j (energyRoot (physicalGamma m hbar c) eps e.2)) =
      (fun e => (sourceQ m hbar c N/24*correctedPhase (physicalGamma m hbar c) (relabel (roleMap W) t))*
        ((Uniform.inversePhase e.1 ((relabel (roleMap W) t) x-(relabel (roleMap W) t) z)*
          sphereCoordinate G M R centers j i (energyRoot (physicalGamma m hbar c) eps e.1))*
         (Uniform.inversePhase e.2 ((relabel (roleMap W) t) w-(relabel (roleMap W) t) y)*
          sphereCoordinate G M R centers i j (energyRoot (physicalGamma m hbar c) eps e.2)))) := by
    funext e
    unfold fixedEnergyPhase
    ring
  rw [hf,integral_const_mul]
  rw [integral_prod_mul (μ := (volume:Measure ℝ)) (ν := (volume:Measure ℝ))
    (fun a : ℝ => Uniform.inversePhase a ((relabel (roleMap W) t) x-(relabel (roleMap W) t) z)*
      sphereCoordinate G M R centers j i (energyRoot (physicalGamma m hbar c) eps a))
    (fun b : ℝ => Uniform.inversePhase b ((relabel (roleMap W) t) w-(relabel (roleMap W) t) y)*
      sphereCoordinate G M R centers i j (energyRoot (physicalGamma m hbar c) eps b))]
  ring

/-- The exact formerly unused orientation hinge is now in the proof path:
actual Helmholtz source return -> corrected_second_edge_orientation ->
the original w/y phase and inverse-frequency integral. -/
theorem coordinate_second_edge_oriented {G M R eps : ℝ}
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (gamma : ℝ)
    (heps : 0 < eps) (a b : ℝ) :
    coordinateEdge G M R gamma eps centers i j (a,b) =
      Complex.exp (Complex.I*(gamma:ℂ)*((b-a:ℝ):ℂ)) *
        (inverseNormalization * ∫ q : ℝ,Uniform.inversePhase q (b-a)*
          sphereCoordinate G M R centers i j (energyRoot gamma eps q)) := by
  rw [coordinate_edge_source_return centers hG hM hR i j hsep gamma heps,
    corrected_second_edge_orientation gamma eps
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) a b]
  simp_rw [actual_helmholtz centers hG hM hR i j hsep gamma _ heps]
  rfl

theorem incoming_phase_reverse (gamma a b : ℝ) :
    Regulated.physicalPhase gamma (a-b)=Complex.exp (Complex.I*(gamma:ℂ)*((b-a:ℝ):ℂ)) := by
  unfold Regulated.physicalPhase
  congr 1
  push_cast
  ring

/-- FULL RAW-TO-PAIRED RETURN FOR EVERY PHYSICAL SELECTED GRAPH.
The left side is an integral of graphMassTerm, with actual local packet,
Phi, charged covariance and occupation data. The paired model is only the
proved right side. No desired integral equality is an input. -/
theorem raw_paired_eq_coordinate_mass_graph {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (W : SelectedGraph) (N : ℕ) (t : Vertex → ℝ) :
    rawPairedGraph W m hbar c G M R eps centers i j N t =
      coordinateMassGraph W m hbar c G M R (physicalGamma m hbar c) eps centers i j N t := by
  rw [raw_paired_frequency_factorization hm hh hc G M R eps centers hR i j W N t]
  unfold coordinateMassGraph graphPairedTerm twoEdge
  rw [actual_source_weight hm hh hc,
    coordinate_second_edge_oriented centers hG hM hR i j hsep (physicalGamma m hbar c) heps]
  unfold coordinateEdge
  rw [incoming_phase_reverse]
  unfold correctedPhase inverseNormalization energyRoot
  ring

theorem raw_paired_eq_actual_paired_mass_graph {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (W : SelectedGraph) (N : ℕ) (t : Vertex → ℝ) :
    rawPairedGraph W m hbar c G M R eps centers i j N t =
      actualPairedMassGraph W m hbar c (physicalGamma m hbar c) eps N
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) t := by
  rw [raw_paired_eq_coordinate_mass_graph hm hh hc centers hG hM hR i j hsep heps W N t]
  unfold coordinateMassGraph actualPairedMassGraph
  rw [coordinate_edge_source_return centers hG hM hR i j hsep _ heps,
    coordinate_edge_source_return centers hG hM hR j i (by simpa [dist_comm] using hsep) _ heps]

theorem raw_paired_time_integrable {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (L : ℝ) (W : SelectedGraph) (N : ℕ) :
    Integrable (rawPairedGraph W m hbar c G M R eps centers i j N) (timeCube L) := by
  change Integrable (fun t : Vertex → ℝ => rawPairedGraph W m hbar c G M R eps centers i j N t) (timeCube L)
  simp_rw [raw_paired_eq_coordinate_mass_graph hm hh hc centers hG hM hR i j hsep heps W N]
  exact coordinate_mass_graph_integrable centers hG hM hR i j hsep
    (div_pos (mul_pos hm hc) hh) heps L m hbar c N W

def rawMassOrbit (m hbar c G M R L eps : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (N : ℕ) : ℂ :=
  ∑ W : SelectedGraph,∫ t,rawPairedGraph W m hbar c G M R eps centers i j N t ∂ timeCube L

theorem raw_mass_orbit_coordinate_return {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (L : ℝ) (N : ℕ) :
    rawMassOrbit m hbar c G M R L eps centers i j N =
      coordinateMassOrbit m hbar c G M R (physicalGamma m hbar c) L eps centers i j N := by
  unfold rawMassOrbit coordinateMassOrbit
  simp_rw [raw_paired_eq_coordinate_mass_graph hm hh hc centers hG hM hR i j hsep heps]

theorem actual_raw_mass_orbit_coefficient {m hbar c G M R eps : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (heps : 0 < eps)
    (L : ℝ) (N : ℕ) :
    rawMassOrbit m hbar c G M R L eps centers i j N = sourceQ m hbar c N *
      Uniform.literalFrequencySquare (physicalGamma m hbar c) L eps
        (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)^2 := by
  rw [raw_mass_orbit_coordinate_return hm hh hc centers hG hM hR i j hsep heps L N]
  exact actual_coordinate_mass_orbit_coefficient hm hh hc heps centers hG hM hR i j hsep _ L N

theorem actual_raw_mass_orbit_boundary {m hbar c G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < c) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (hsep : 2*R < dist (centers i) (centers j)) (N : ℕ) :
    Tendsto (fun eps : ℝ => rawMassOrbit m hbar c G M R L eps centers i j N) (𝓝[>] 0)
      (𝓝 (sourceQ m hbar c N * Kernel.massiveLine (physicalGamma m hbar c) L
        (div_pos (mul_pos hm hc) hh) hL
        (Source.vertex centers hG hM hR j) (Source.vertex centers hG hM hR i)^2)) := by
  apply (actual_coordinate_mass_orbit_boundary hm hh hc (div_pos (mul_pos hm hc) hh) hL
    centers hG hM hR i j hsep N).congr'
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  exact (raw_mass_orbit_coordinate_return hm hh hc centers hG hM hR i j hsep heps L N).symm

end SixBirdsQGGR.Literature.StationaryWickOrbitReturn
end
