import SixBirdsQGGR.Moves.RawCanonicalIndexGeometry
import Mathlib.Data.List.Perm.Basic

/-!
P4394 SOURCE ONLY. Original T7.COVERAGE, DELTA/STAR canonical raw affine
transport. The six port orders act on the complete input occurrence carrier,
on triangle-edge indices, and on the raw NEW output block. No order-preserving
name-map hypothesis or rational-point inference supplies a uniform REAL law.
No Lean/lake/object/test/axiom/review/canonical qualification is supplied here.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.TriangleCanonicalAffine
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey FixedInverseTemplates
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open FiniteTopologyKey RawCanonicalTransport RawCanonicalIndexGeometry

/-- Target port position -> original port position. All SIX orders are retained. -/
inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq

def Order.inverse : Order → Order
  | .abc => .abc | .acb => .acb | .bac => .bac
  | .bca => .cab | .cab => .bca | .cba => .cba

def portTable : Order → Fin 3 → Fin 3
  | .abc => ![0,1,2] | .acb => ![0,2,1] | .bac => ![1,0,2]
  | .bca => ![1,2,0] | .cab => ![2,0,1] | .cba => ![2,1,0]

def portPerm (o : Order) : Equiv.Perm (Fin 3) where
  toFun := portTable o
  invFun := portTable o.inverse
  left_inv := by intro j; cases o <;> fin_cases j <;> rfl
  right_inv := by intro j; cases o <;> fin_cases j <;> rfl

/-- Pair positions are 01,02,12. This is the INDUCED edge permutation. -/
def edgeTable : Order → Fin 3 → Fin 3
  | .abc => ![0,1,2] | .acb => ![1,0,2] | .bac => ![0,2,1]
  | .bca => ![2,0,1] | .cab => ![1,2,0] | .cba => ![2,1,0]

def edgePerm (o : Order) : Equiv.Perm (Fin 3) where
  toFun := edgeTable o
  invFun := edgeTable o.inverse
  left_inv := by intro j; cases o <;> fin_cases j <;> rfl
  right_inv := by intro j; cases o <;> fin_cases j <;> rfl

def ports (u v w : String) : Fin 3 → String := ![u,v,w]
def edgeLeft : Fin 3 → Fin 3 := ![0,0,1]
def edgeRight : Fin 3 → Fin 3 := ![1,2,2]
def namedPorts (ρ : String ≃ String) (u v w : String) (o : Order) : Fin 3 → String :=
  fun j => ρ (ports u v w (portPerm o j))
def Sorted (p : Fin 3 → String) : Prop := p 0 < p 1 ∧ p 1 < p 2

theorem port_sort_exists (ρ : String ≃ String) (u v w : String)
    (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w) : ∃ o, Sorted (namedPorts ρ u v w o) := by
  have huv : ρ u ≠ ρ v := fun h => hd.1 (ρ.injective h)
  have huw : ρ u ≠ ρ w := fun h => hd.2.1 (ρ.injective h)
  have hvw : ρ v ≠ ρ w := fun h => hd.2.2 (ρ.injective h)
  rcases lt_or_gt_of_ne huv with hUV | hVU
  · rcases lt_or_gt_of_ne hvw with hVW | hWV
    · exact ⟨.abc,hUV,hVW⟩
    · rcases lt_or_gt_of_ne huw with hUW | hWU
      · exact ⟨.acb,hUW,hWV⟩
      · exact ⟨.cab,hWU,hUV⟩
  · rcases lt_or_gt_of_ne huw with hUW | hWU
    · exact ⟨.bac,hVU,hUW⟩
    · rcases lt_or_gt_of_ne hvw with hVW | hWV
      · exact ⟨.bca,hVW,hWU⟩
      · exact ⟨.cba,hWV,hVU⟩

def sortedOrder (ρ : String ≃ String) (u v w : String)
    (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w) : Order := (port_sort_exists ρ u v w hd).choose

theorem sortedOrder_sorted (ρ : String ≃ String) (u v w : String)
    (hd : u ≠ v ∧ u ≠ w ∧ v ≠ w) : Sorted (namedPorts ρ u v w (sortedOrder ρ u v w hd)) :=
  (port_sort_exists ρ u v w hd).choose_spec

theorem triple_perm {α : Type*} (o : Order) (f : Fin 3 → α) :
    [f (portPerm o 0),f (portPerm o 1),f (portPerm o 2)].Perm [f 0,f 1,f 2] := by
  have hp := RawCanonicalTransport.ofFn_comp_equiv (portPerm o) f
  simpa [List.ofFn_succ] using hp

/-- Unordered source pair associated to every target edge. -/
theorem edge_port_geometry (o : Order) (j : Fin 3) :
    (portPerm o (edgeLeft j) = edgeLeft (edgePerm o j) ∧
      portPerm o (edgeRight j) = edgeRight (edgePerm o j)) ∨
    (portPerm o (edgeLeft j) = edgeRight (edgePerm o j) ∧
      portPerm o (edgeRight j) = edgeLeft (edgePerm o j)) := by
  cases o <;> fin_cases j <;> decide +kernel

/-- Unlike P4393 appendPositions, the new block has its own earned permutation. -/
def appendPositionsNew {a b p : ℕ} (r : Fin a ≃ Fin b) (s : Equiv.Perm (Fin p)) :
    Fin (a+p) ≃ Fin (b+p) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr r s).trans finSumFinEquiv)

@[simp] theorem appendPositionsNew_old {a b p : ℕ} (r : Fin a ≃ Fin b)
    (s : Equiv.Perm (Fin p)) (j : Fin a) :
    appendPositionsNew r s (finSumFinEquiv (Sum.inl j)) = finSumFinEquiv (Sum.inl (r j)) := by
  simp [appendPositionsNew]
@[simp] theorem appendPositionsNew_new {a b p : ℕ} (r : Fin a ≃ Fin b)
    (s : Equiv.Perm (Fin p)) (j : Fin p) :
    appendPositionsNew r s (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (s j)) := by
  simp [appendPositionsNew]

theorem replaceMapNew_coeff {n m p : ℕ} (e : Fin n ≃ Fin m)
    (L : List (Fin n)) (K : List (Fin m)) (r : Fin L.length ≃ Fin K.length)
    (hr : ∀ j, K.get (r j) = e (L.get j)) (s : Equiv.Perm (Fin p))
    (a : Fin p → RowVector n) (b : Fin p → RowVector m)
    (hab : ∀ j k, b (s j) (e k) = a j k) (j : Fin (L.length+p)) (k : Fin n) :
    (replaceMap K b).coeff (appendPositionsNew r s j) (e k) = (replaceMap L a).coeff j k := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    rw [appendPositionsNew_old]
    simp only [replaceMap,linear,Equiv.symm_apply_apply,Sum.elim_inl,hr,unitRow_coeff]
  | inr j =>
    rw [appendPositionsNew_new]
    simpa only [replaceMap,linear,Equiv.symm_apply_apply,Sum.elim_inr] using hab j k

theorem replaceMapNew_eval {n m p : ℕ} (e : Fin n ≃ Fin m)
    (L : List (Fin n)) (K : List (Fin m)) (r : Fin L.length ≃ Fin K.length)
    (hr : ∀ j, K.get (r j) = e (L.get j)) (s : Equiv.Perm (Fin p))
    (a : Fin p → RowVector n) (b : Fin p → RowVector m)
    (hab : ∀ j k, b (s j) (e k) = a j k) (x : Fin n → ℝ) (j : Fin (L.length+p)) :
    (replaceMap K b).evalReal (vector e x) (appendPositionsNew r s j) =
      (replaceMap L a).evalReal x j := by
  have hz : (replaceMap K b).bias (appendPositionsNew r s j) = 0 := rfl
  have hz' : (replaceMap L a).bias j = 0 := rfl
  simp only [Affine.evalReal,Motzkin.rowValue,hz,hz',Rat.cast_zero,add_zero]
  rw [← e.sum_comp (fun k => ((replaceMap K b).coeff (appendPositionsNew r s j) k : ℝ) * vector e x k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [replaceMapNew_coeff e L K r hr s a b hab j k,vector_at]

def triangleIndices {n : ℕ} (a b c : Fin n) : Fin 3 → Fin n := ![a,b,c]
def targetEdges {n m : ℕ} (e : Fin n ≃ Fin m) (a b c : Fin n) (o : Order) : Fin 3 → Fin m :=
  fun j => e (triangleIndices a b c (edgePerm o j))
def targetLegs {n m : ℕ} (e : Fin n ≃ Fin m) (a b c : Fin n) (o : Order) : Fin 3 → Fin m :=
  fun j => e (triangleIndices a b c (portPerm o j))

/-- DELTA output legs follow the port permutation, not the input-edge permutation. -/
theorem deltaNew_coeff {n m : ℕ} (e : Fin n ≃ Fin m) (a b c : Fin n)
    (o : Order) (j : Fin 3) (k : Fin n) :
    deltaNew (targetEdges e a b c o 0) (targetEdges e a b c o 1) (targetEdges e a b c o 2)
      ((portPerm o).symm j) (e k) = deltaNew a b c j k := by
  cases o <;> fin_cases j <;>
    simp [deltaNew,targetEdges,triangleIndices,portPerm,portTable,edgePerm,edgeTable,
      Order.inverse,addRow,unitRow,add_comm]

/-- STAR output triangle edges follow the induced EDGE permutation. -/
theorem starNew_coeff {n m : ℕ} (e : Fin n ≃ Fin m) (a b c : Fin n)
    (o : Order) (j : Fin 3) (k : Fin n) :
    starNew (targetLegs e a b c o 0) (targetLegs e a b c o 1) (targetLegs e a b c o 2)
      ((edgePerm o).symm j) (e k) = starNew a b c j k := by
  cases o <;> fin_cases j <;>
    simp [starNew,targetLegs,triangleIndices,portPerm,portTable,edgePerm,edgeTable,
      Order.inverse,halfRow,unitRow,add_comm]

theorem star_branch {n m : ℕ} (e : Fin n ≃ Fin m) (a b c : Fin n)
    (o : Order) (x : Fin n → ℝ) :
    Motzkin.RealSolution (ConcreteAffineMoves.starBranch
      (targetLegs e a b c o 0) (targetLegs e a b c o 1) (targetLegs e a b c o 2)) (vector e x) ↔
      Motzkin.RealSolution (ConcreteAffineMoves.starBranch a b c) x := by
  simp only [starBranch_triangle_iff]
  cases o <;> simp [targetLegs,triangleIndices,portPerm,portTable,vector_at,
    and_comm,and_left_comm,and_assoc,add_comm]

/-- Canonical pair keys are replaced by unordered endpoint tests only when
ordinary port order has actually been established. -/
theorem key_pair_iff {n : ℕ} (f : Frame n) (k : Fin n) (u v : String) (huv : u ≤ v) :
    f.key k = (u,v) ↔
      ((f.left k = u ∧ f.right k = v) ∨ (f.left k = v ∧ f.right k = u)) := by
  dsimp only [Frame.key]
  constructor
  · intro h
    exact CanonicalTopologyTransport.minmax_eq_or_swap _ _ _ _
      (by simpa only [min_eq_left huv,max_eq_right huv] using h)
  · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩)
    · simp only [hl,hr,min_eq_left huv,max_eq_right huv]
    · simp only [hl,hr,min_eq_right huv,max_eq_left huv]

theorem deltaForbidden_predicate {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) (k : Fin n) :
    (q.key (e k) == (namedPorts ρ u v w o 0,namedPorts ρ u v w o 1) ||
      q.key (e k) == (namedPorts ρ u v w o 0,namedPorts ρ u v w o 2) ||
      q.key (e k) == (namedPorts ρ u v w o 1,namedPorts ρ u v w o 2)) =
    (f.key k == (u,v) || f.key k == (u,w) || f.key k == (v,w)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,beq_iff_eq,
    key_pair_iff q (e k) _ _ hT.1.le,
    key_pair_iff q (e k) _ _ (lt_trans hT.1 hT.2).le,
    key_pair_iff q (e k) _ _ hT.2.le,
    key_pair_iff f k u v hS.1.le,key_pair_iff f k u w (lt_trans hS.1 hS.2).le,
    key_pair_iff f k v w hS.2.le]
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩
  all_goals cases o <;> simp [namedPorts,ports,portPerm,portTable,hl,hr,
    and_comm,and_left_comm,and_assoc,or_comm,or_left_comm,or_assoc]

def deltaOutsidePositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) :
    Fin (f.deltaOutside u v w).length ≃
      Fin (q.deltaOutside (namedPorts ρ u v w o 0) (namedPorts ρ u v w o 1)
        (namedPorts ρ u v w o 2)).length :=
  filteredPositions e _ _ (fun k => congrArg Bool.not (deltaForbidden_predicate H u v w o hS hT k))

theorem deltaOutsidePositions_get {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) (j : Fin (f.deltaOutside u v w).length) :
    (q.deltaOutside (namedPorts ρ u v w o 0) (namedPorts ρ u v w o 1)
      (namedPorts ρ u v w o 2)).get (deltaOutsidePositions H u v w o hS hT j) =
        e ((f.deltaOutside u v w).get j) :=
  filteredPositions_get e _ _ (fun k => congrArg Bool.not (deltaForbidden_predicate H u v w o hS hT k)) j

def deltaOutputPositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) :=
  appendPositionsNew (deltaOutsidePositions H u v w o hS hT) (portPerm o).symm

theorem delta_coeff {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (a b c : Fin n) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) (j : Fin ((f.deltaOutside u v w).length+3)) (k : Fin n) :
    (deltaMap q (namedPorts ρ u v w o 0) (namedPorts ρ u v w o 1) (namedPorts ρ u v w o 2)
      (targetEdges e a b c o 0) (targetEdges e a b c o 1) (targetEdges e a b c o 2)).coeff
      (deltaOutputPositions H u v w o hS hT j) (e k) = (deltaMap f u v w a b c).coeff j k :=
  replaceMapNew_coeff e _ _ _ (deltaOutsidePositions_get H u v w o hS hT) _ _ _
    (deltaNew_coeff e a b c o) j k

theorem delta_eval {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (a b c : Fin n) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) (x : Fin n → ℝ) (j : Fin ((f.deltaOutside u v w).length+3)) :
    (deltaMap q (namedPorts ρ u v w o 0) (namedPorts ρ u v w o 1) (namedPorts ρ u v w o 2)
      (targetEdges e a b c o 0) (targetEdges e a b c o 1) (targetEdges e a b c o 2)).evalReal
      (vector e x) (deltaOutputPositions H u v w o hS hT j) = (deltaMap f u v w a b c).evalReal x j :=
  replaceMapNew_eval e _ _ _ (deltaOutsidePositions_get H u v w o hS hT) _ _ _
    (deltaNew_coeff e a b c o) x j

theorem delta_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w z : String) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts ρ u v w o)) :
    Geometry (deltaFrame f u v w z)
      (deltaFrame q (namedPorts ρ u v w o 0) (namedPorts ρ u v w o 1)
        (namedPorts ρ u v w o 2) (ρ z)) (deltaOutputPositions H u v w o hS hT) ρ := by
  intro j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    simpa only [deltaOutputPositions,appendPositionsNew_old,deltaFrame,Frame.append,
      Frame.restrict,Equiv.symm_apply_apply,Sum.elim_inl,deltaOutsidePositions_get] using H ((f.deltaOutside u v w).get j)
  | inr j =>
    dsimp only [deltaOutputPositions]
    rw [appendPositionsNew_new]
    cases o <;> fin_cases j <;>
      dsimp only [deltaFrame,Frame.append] <;>
      simp [namedPorts,ports,portPerm,portTable,Order.inverse]

/-- STAR ambient edges use outside(center), including old triangle-edge rows. -/
def starOutputPositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ) (z : String) (o : Order) :=
  appendPositionsNew (outsidePositions H z) (edgePerm o).symm

theorem star_coeff {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (a b c : Fin n) (o : Order) (j : Fin ((f.outside z).length+3)) (k : Fin n) :
    (starMap q (ρ z) (targetLegs e a b c o 0) (targetLegs e a b c o 1) (targetLegs e a b c o 2)).coeff
      (starOutputPositions H z o j) (e k) = (starMap f z a b c).coeff j k :=
  replaceMapNew_coeff e _ _ _ (outsidePositions_get H z) _ _ _ (starNew_coeff e a b c o) j k

theorem star_eval {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (a b c : Fin n) (o : Order) (x : Fin n → ℝ) (j : Fin ((f.outside z).length+3)) :
    (starMap q (ρ z) (targetLegs e a b c o 0) (targetLegs e a b c o 1) (targetLegs e a b c o 2)).evalReal
      (vector e x) (starOutputPositions H z o j) = (starMap f z a b c).evalReal x j :=
  replaceMapNew_eval e _ _ _ (outsidePositions_get H z) _ _ _ (starNew_coeff e a b c o) x j

theorem star_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z u v w : String) (o : Order) :
    Geometry (starFrame f z u v w)
      (starFrame q (ρ z) (namedPorts ρ u v w o 0) (namedPorts ρ u v w o 1)
        (namedPorts ρ u v w o 2)) (starOutputPositions H z o) ρ := by
  intro j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j => simpa only [starOutputPositions,appendPositionsNew_old,starFrame,Frame.append,
      Frame.restrict,Equiv.symm_apply_apply,Sum.elim_inl,outsidePositions_get] using H ((f.outside z).get j)
  | inr j =>
    dsimp only [starOutputPositions]
    rw [appendPositionsNew_new]
    cases o <;> fin_cases j <;>
      dsimp only [starFrame,Frame.append] <;>
      simp [namedPorts,ports,portPerm,portTable,edgePerm,edgeTable,Order.inverse]

/-! Actual source-selector bridges. The uniform coefficients above have already
been established from index tables, independently of this rational snapshot. -/
variable {g h : Data}

def deltaSchema (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v w z : String) (a b c : Occurrence g) (o : Order) : Schema (representative i) :=
  .delta (namedPorts (nameEquiv i) u v w o 0) (namedPorts (nameEquiv i) u v w o 1)
    (namedPorts (nameEquiv i) u v w o 2) (nameEquiv i z)
    (targetEdges (sourceOccurrences i) a b c o 0) (targetEdges (sourceOccurrences i) a b c o 1)
    (targetEdges (sourceOccurrences i) a b c o 2)

def starSchema (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g) (o : Order) : Schema (representative i) :=
  .star (nameEquiv i z) (namedPorts (nameEquiv i) u v w o 0)
    (namedPorts (nameEquiv i) u v w o 1) (namedPorts (nameEquiv i) u v w o 2)
    (targetLegs (sourceOccurrences i) a b c o 0) (targetLegs (sourceOccurrences i) a b c o 1)
    (targetLegs (sourceOccurrences i) a b c o 2)

theorem source_delta_endpoints (u v w z : String) (a b c : Occurrence g)
    (hs : (Schema.delta (g := g) u v w z a b c).Selectors) (j : Fin 3) :
    (actualFrame g).left (triangleIndices a b c j) = ports u v w (edgeLeft j) ∧
      (actualFrame g).right (triangleIndices a b c j) = ports u v w (edgeRight j) := by
  obtain ⟨_,_,ha,hb,hc,_⟩ := hs
  have h1 := FreshEquivariantGenerators.pairRow_some g u v _ ha
  have h2 := FreshEquivariantGenerators.pairRow_some g u w _ hb
  have h3 := FreshEquivariantGenerators.pairRow_some g v w _ hc
  fin_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2

theorem target_triangle_input_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v w : String) (a b c : Fin n) (o : Order)
    (hs : ∀ j, f.left (triangleIndices a b c j) = ports u v w (edgeLeft j) ∧
      f.right (triangleIndices a b c j) = ports u v w (edgeRight j)) (j : Fin 3) :
    (q.left (targetEdges e a b c o j) = namedPorts ρ u v w o (edgeLeft j) ∧
      q.right (targetEdges e a b c o j) = namedPorts ρ u v w o (edgeRight j)) ∨
    (q.left (targetEdges e a b c o j) = namedPorts ρ u v w o (edgeRight j) ∧
      q.right (targetEdges e a b c o j) = namedPorts ρ u v w o (edgeLeft j)) := by
  have hh := H (triangleIndices a b c (edgePerm o j))
  rw [(hs (edgePerm o j)).1,(hs (edgePerm o j)).2] at hh
  cases o <;> fin_cases j <;>
    simpa [targetEdges,namedPorts,ports,portPerm,portTable,edgePerm,edgeTable,
      edgeLeft,edgeRight,or_comm] using hh

/-- An actual canonical row with the unordered selected pair is the unique
actual pairRow? occurrence. No comparison of coefficient rows is involved. -/
theorem pairRow_from_geometry (d : Data) (vd : GraphAcceptance.Valid d)
    (U V : String) (a : Occurrence d) (hUV : U < V)
    (hp : ((d.weighted_edges.get a).left = U ∧ (d.weighted_edges.get a).right = V) ∨
      ((d.weighted_edges.get a).left = V ∧ (d.weighted_edges.get a).right = U)) :
    GraphAcceptance.pairRow? d U V = some (d.weighted_edges.get a) := by
  rcases hp with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · apply FreshEquivariantGenerators.find_unique _ _ _ (List.get_mem _ _)
    · change ((d.weighted_edges.get a).left == U && (d.weighted_edges.get a).right == V) = true
      simp only [hl,hr,beq_self_eq_true,Bool.and_self]
    · intro r hrg hpred
      have hfields : r.left = U ∧ r.right = V := by
        simpa only [Bool.and_eq_true,beq_iff_eq] using hpred
      apply List.inj_on_of_nodup_map vd.2.2.2.1 hrg (List.get_mem _ _)
      change (r.left,r.right) = ((d.weighted_edges.get a).left,(d.weighted_edges.get a).right)
      rw [hfields.1,hfields.2,hl,hr]
  · have h := vd.2.2.1 (d.weighted_edges.get a) (List.get_mem _ _)
    rw [hl,hr] at h
    exact ((not_lt_of_ge hUV.le) h).elim

theorem deltaSchema_selectors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (u v w z : String) (a b c : Occurrence g) (o : Order)
    (hs : (Schema.delta (g := g) u v w z a b c).Selectors)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o)) : (deltaSchema i u v w z a b c o).Selectors := by
  have hgeom := target_triangle_input_geometry (representative_geometry i) u v w a b c o
    (source_delta_endpoints u v w z a b c hs)
  have hp (j : Fin 3) : GraphAcceptance.pairRow? (representative i)
      (namedPorts (nameEquiv i) u v w o (edgeLeft j))
      (namedPorts (nameEquiv i) u v w o (edgeRight j)) =
        some ((representative i).weighted_edges.get (targetEdges (sourceOccurrences i) a b c o j)) := by
    apply pairRow_from_geometry _ (representative_valid i vg) _ _ _ _ (hgeom j)
    fin_cases j
    · exact hT.1
    · exact lt_trans hT.1 hT.2
    · exact hT.2
  exact ⟨hT.1,hT.2,hp 0,hp 1,hp 2,nameEquiv_fresh i z hs.2.2.2.2.2⟩

theorem actual_delta_choice (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (u v w z : String) (a b c : Occurrence g)
    (hs : (Schema.delta (g := g) u v w z a b c).Selectors) :
    ∃ o, Sorted (namedPorts (nameEquiv i) u v w o) ∧ (deltaSchema i u v w z a b c o).Selectors := by
  have hd : u ≠ v ∧ u ≠ w ∧ v ≠ w := ⟨hs.1.ne,(lt_trans hs.1 hs.2.1).ne,hs.2.1.ne⟩
  let o := sortedOrder (nameEquiv i) u v w hd
  have hT := sortedOrder_sorted (nameEquiv i) u v w hd
  exact ⟨o,hT,deltaSchema_selectors i vg u v w z a b c o hs hT⟩

/-- Raw target REAL coordinates use the same chosen port order for every x. -/
theorem deltaSchema_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v w z : String) (a b c : Occurrence g) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o))
    (j : Fin (Schema.delta (g := g) u v w z a b c).rawSize) (k : Occurrence g) :
    (deltaSchema i u v w z a b c o).rawMap.coeff
      (deltaOutputPositions (representative_geometry i) u v w o hS hT j) (sourceOccurrences i k) =
      (Schema.delta (g := g) u v w z a b c).rawMap.coeff j k :=
  delta_coeff (representative_geometry i) u v w a b c o hS hT j k

theorem deltaSchema_bias (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v w z : String) (a b c : Occurrence g) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o))
    (j : Fin (Schema.delta (g := g) u v w z a b c).rawSize) :
    (deltaSchema i u v w z a b c o).rawMap.bias
      (deltaOutputPositions (representative_geometry i) u v w o hS hT j) =
      (Schema.delta (g := g) u v w z a b c).rawMap.bias j := rfl

theorem deltaSchema_eval (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v w z : String) (a b c : Occurrence g) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o)) (x : Occurrence g → ℝ)
    (j : Fin (Schema.delta (g := g) u v w z a b c).rawSize) :
    (deltaSchema i u v w z a b c o).rawMap.evalReal (vector (sourceOccurrences i) x)
      (deltaOutputPositions (representative_geometry i) u v w o hS hT j) =
      (Schema.delta (g := g) u v w z a b c).rawMap.evalReal x j :=
  delta_eval (representative_geometry i) u v w a b c o hS hT x j

theorem deltaSchema_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v w z : String) (a b c : Occurrence g) (o : Order) (hS : u < v ∧ v < w)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o)) :
    Geometry (Schema.delta (g := g) u v w z a b c).rawFrame (deltaSchema i u v w z a b c o).rawFrame
      (deltaOutputPositions (representative_geometry i) u v w o hS hT) (nameEquiv i) :=
  delta_geometry (representative_geometry i) u v w z o hS hT

theorem deltaSchema_branch (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v w z : String) (a b c : Occurrence g) (o : Order) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (deltaSchema i u v w z a b c o).branch (vector (sourceOccurrences i) x) ↔
      Motzkin.RealSolution (Schema.delta (g := g) u v w z a b c).branch x := by
  simp only [Schema.branch_iff]
  rfl

/-! STAR: original occurrence indices are recovered from the full source
neighbor triple, before mapping and target sorting. Equal capacities cannot
identify or merge indices. -/
theorem source_star_incident (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) (j : Fin 3) :
    g.weighted_edges.get (triangleIndices a b c j) ∈ GraphAcceptance.incident g z := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hc,_⟩ := hs
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

theorem source_star_other (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) (j : Fin 3) :
    GraphAcceptance.other z (g.weighted_edges.get (triangleIndices a b c j)) = ports u v w j := by
  obtain ⟨_,_,_,ha,hb,hc,_,_,_,_⟩ := hs
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

theorem source_star_indices_perm (vg : GraphAcceptance.Valid g)
    (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) :
    (incidentIndices (actualFrame g) z).Perm [a,b,c] := by
  have hn := hs.2.2.1
  obtain ⟨hr,_,_⟩ := FreshEquivariantGenerators.star_incident_decomposition g vg z u v w
    (actualWeights g a) (actualWeights g b) (actualWeights g c) hn
  have row (j : Fin 3) : TriangleStarProgram.row (ports u v w j) z
      (actualWeights g (triangleIndices a b c j)) = g.weighted_edges.get (triangleIndices a b c j) := by
    rw [← source_star_other z u v w a b c hs j]
    exact (FreshEquivariantGenerators.incident_row g vg z _
      (source_star_incident z u v w a b c hs j)).symm
  have row0 := row 0
  have row1 := row 1
  have row2 := row 2
  change TriangleStarProgram.row u z (actualWeights g a) = g.weighted_edges.get a at row0
  change TriangleStarProgram.row v z (actualWeights g b) = g.weighted_edges.get b at row1
  change TriangleStarProgram.row w z (actualWeights g c) = g.weighted_edges.get c at row2
  rw [row0,row1,row2] at hr
  apply (List.map_perm_map_iff ((List.Nodup.of_map _ vg.2.2.2.1).injective_get)).mp
  simpa only [← incident_rows,List.map_cons,List.map_nil] using hr

theorem representative_weight (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (a : Occurrence g) :
    actualWeights (representative i) (sourceOccurrences i a) = actualWeights g a := by
  change ((representative i).weighted_edges.get (sourceOccurrences i a)).weight = (g.weighted_edges.get a).weight
  rw [source_row_return]
  rfl

theorem representative_incident (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a : Occurrence g) (ha : g.weighted_edges.get a ∈ GraphAcceptance.incident g z) :
    (representative i).weighted_edges.get (sourceOccurrences i a) ∈
      GraphAcceptance.incident (representative i) (nameEquiv i z) := by
  have hin := (FreshEquivariantGenerators.incident_mem g z _).mp ha
  have hi : a ∈ incidentIndices (actualFrame g) z := (incidentIndices_mem _ _ _).mpr hin.2
  have hm := (incidentIndices_perm (representative_geometry i) z).subset
    (List.mem_map.mpr ⟨a,hi,rfl⟩)
  exact (FreshEquivariantGenerators.incident_mem _ _ _).mpr
    ⟨List.get_mem _ _,(incidentIndices_mem _ _ _).mp hm⟩

theorem representative_star_other (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) (j : Fin 3) :
    GraphAcceptance.other (nameEquiv i z)
      ((representative i).weighted_edges.get (sourceOccurrences i (triangleIndices a b c j))) =
        nameEquiv i (ports u v w j) := by
  have hi := (FreshEquivariantGenerators.incident_mem g z _).mp (source_star_incident z u v w a b c hs j)
  have hh := otherEndpoint_return (representative_geometry i) z (triangleIndices a b c j) hi.2
  change GraphAcceptance.other (nameEquiv i z)
    ((representative i).weighted_edges.get (sourceOccurrences i (triangleIndices a b c j))) =
      nameEquiv i (GraphAcceptance.other z (g.weighted_edges.get (triangleIndices a b c j))) at hh
  rw [source_star_other z u v w a b c hs j] at hh
  exact hh

/-- Actual sorted-neighbor output follows from full occurrence transport and
sorted port names; the rational weights here establish source applicability
only, never the independent REAL coefficient identity. -/
theorem star_target_neighbor_perm (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) (o : Order) :
    ((GraphAcceptance.incident (representative i) (nameEquiv i z)).map
      (fun r => (GraphAcceptance.other (nameEquiv i z) r,r.weight))).Perm
    [(namedPorts (nameEquiv i) u v w o 0,actualWeights (representative i) (targetLegs (sourceOccurrences i) a b c o 0)),
     (namedPorts (nameEquiv i) u v w o 1,actualWeights (representative i) (targetLegs (sourceOccurrences i) a b c o 1)),
     (namedPorts (nameEquiv i) u v w o 2,actualWeights (representative i) (targetLegs (sourceOccurrences i) a b c o 2))] := by
  have hp := (incidentIndices_perm (representative_geometry i) z).symm.trans
    ((source_star_indices_perm vg z u v w a b c hs).map (sourceOccurrences i))
  have hmap := hp.map (fun k =>
    (GraphAcceptance.other (nameEquiv i z) ((representative i).weighted_edges.get k),
      actualWeights (representative i) k))
  have hn : ((GraphAcceptance.incident (representative i) (nameEquiv i z)).map
      (fun r => (GraphAcceptance.other (nameEquiv i z) r,r.weight))).Perm
      [(nameEquiv i u,actualWeights g a),(nameEquiv i v,actualWeights g b),(nameEquiv i w,actualWeights g c)] := by
    have hid : ((incidentIndices (actualFrame (representative i)) (nameEquiv i z)).map
        (fun k => (GraphAcceptance.other (nameEquiv i z) ((representative i).weighted_edges.get k),
          actualWeights (representative i) k))) =
        ((GraphAcceptance.incident (representative i) (nameEquiv i z)).map
          (fun r => (GraphAcceptance.other (nameEquiv i z) r,r.weight))) := by
      rw [incident_rows]
      simp only [List.map_map,Function.comp_def] <;> rfl
    rw [hid] at hmap
    have ho0 := representative_star_other i z u v w a b c hs 0
    have ho1 := representative_star_other i z u v w a b c hs 1
    have ho2 := representative_star_other i z u v w a b c hs 2
    change GraphAcceptance.other (nameEquiv i z) ((representative i).weighted_edges.get (sourceOccurrences i a)) = nameEquiv i u at ho0
    change GraphAcceptance.other (nameEquiv i z) ((representative i).weighted_edges.get (sourceOccurrences i b)) = nameEquiv i v at ho1
    change GraphAcceptance.other (nameEquiv i z) ((representative i).weighted_edges.get (sourceOccurrences i c)) = nameEquiv i w at ho2
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,ho0,ho1,ho2,representative_weight] using hmap
  have ht := triple_perm o (fun j => (nameEquiv i (ports u v w j),actualWeights g (triangleIndices a b c j)))
  apply hn.trans
  symm
  simpa only [namedPorts,targetLegs,representative_weight,ports,triangleIndices] using ht

/-- Sorting a permutation of a triple with STRICTLY ordered first coordinates
returns that exact triple, including every attached rational capacity. -/
theorem sorted_neighbor_triple (xs : List (String × ℚ))
    (U V W : String) (A B C : ℚ) (hUV : U < V) (hVW : V < W)
    (hp : xs.Perm [(U,A),(V,B),(W,C)]) :
    xs.mergeSort (fun p q => decide (p.1 ≤ q.1)) = [(U,A),(V,B),(W,C)] := by
  let K := [(U,A),(V,B),(W,C)]
  have hperm : (xs.mergeSort (fun p q => decide (p.1 ≤ q.1))).Perm K :=
    (List.mergeSort_perm _ _).trans hp
  have hnd : (K.map Prod.fst).Nodup := by
    simp [K,hUV.ne,(lt_trans hUV hVW).ne,hVW.ne]
  have hleft : (xs.mergeSort (fun p q => decide (p.1 ≤ q.1))).Pairwise
      (fun p q => p.1 ≤ q.1) := by
    have ht : ∀ a b c : String × ℚ, decide (a.1 ≤ b.1) = true →
        decide (b.1 ≤ c.1) = true → decide (a.1 ≤ c.1) = true := by
      intro a b c hab hbc
      simpa only [decide_eq_true_eq] using
        le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)
    have htotal : ∀ a b : String × ℚ,
        (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
      intro a b
      simpa only [Bool.or_eq_true,decide_eq_true_eq] using le_total a.1 b.1
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun p q : String × ℚ => decide (p.1 ≤ q.1)) ht htotal xs)
  have hright : K.Pairwise (fun p q => p.1 ≤ q.1) := by
    refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr hVW.le)
    intro p hp
    rcases List.mem_cons.mp hp with he | he
    · subst p
      exact hUV.le
    · have he' := List.mem_singleton.mp he
      subst p
      exact (lt_trans hUV hVW).le
  exact List.Perm.eq_of_pairwise (fun p q hp hq hpq hqp =>
    List.inj_on_of_nodup_map hnd (hperm.subset hp) hq (le_antisymm hpq hqp)) hleft hright hperm

theorem starSchema_sorted_neighbors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) (o : Order)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o)) :
    ((GraphAcceptance.incident (representative i) (nameEquiv i z)).map
      (fun r => (GraphAcceptance.other (nameEquiv i z) r,r.weight))).mergeSort
      (fun p q => decide (p.1 ≤ q.1)) =
    [(namedPorts (nameEquiv i) u v w o 0,actualWeights (representative i) (targetLegs (sourceOccurrences i) a b c o 0)),
     (namedPorts (nameEquiv i) u v w o 1,actualWeights (representative i) (targetLegs (sourceOccurrences i) a b c o 1)),
     (namedPorts (nameEquiv i) u v w o 2,actualWeights (representative i) (targetLegs (sourceOccurrences i) a b c o 2))] :=
  sorted_neighbor_triple _ _ _ _ _ _ _ hT.1 hT.2 (star_target_neighbor_perm i vg z u v w a b c hs o)

theorem node_nonterminal_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (hn : (GraphAcceptance.nodes g).contains z = true)
    (hnt : GraphAcceptance.nonterminalB g z = true) :
    (GraphAcceptance.nodes (representative i)).contains (nameEquiv i z) = true ∧
      GraphAcceptance.nonterminalB (representative i) (nameEquiv i z) = true := by
  have hz : z ∈ support g := (GraphAcceptance.mem_nodes g z).mp (List.contains_iff_mem.mp hn)
  constructor
  · apply List.contains_iff_mem.mpr
    apply (GraphAcceptance.mem_nodes _ _).mpr
    rw [nameEquiv_apply i z hz]
    exact (representativeIso i).map_mem _ hz
  · have hs : z ∉ GraphAcceptance.terminalNodes g := by
      dsimp only [GraphAcceptance.nonterminalB] at hnt
      simpa only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] using hnt
    have ht : nameEquiv i z ∉ GraphAcceptance.terminalNodes (representative i) := by
      rw [nameEquiv_apply i z hz]
      exact fun hh => hs (((representativeIso i).terminal_iff z hz).mp hh)
    dsimp only [GraphAcceptance.nonterminalB]
    simpa only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] using ht

theorem starSchema_selectors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (z u v w : String) (a b c : Occurrence g) (o : Order)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors)
    (hT : Sorted (namedPorts (nameEquiv i) u v w o)) : (starSchema i z u v w a b c o).Selectors := by
  have hn := node_nonterminal_return i z hs.1 hs.2.1
  have ho (j : Fin 3) : GraphAcceptance.other (nameEquiv i z)
      ((representative i).weighted_edges.get (targetLegs (sourceOccurrences i) a b c o j)) =
        namedPorts (nameEquiv i) u v w o j :=
    representative_star_other i z u v w a b c hs (portPerm o j)
  have hi (j : Fin 3) : (representative i).weighted_edges.get (targetLegs (sourceOccurrences i) a b c o j) ∈
      GraphAcceptance.incident (representative i) (nameEquiv i z) :=
    representative_incident i z _ (source_star_incident z u v w a b c hs (portPerm o j))
  exact ⟨hn.1,hn.2,starSchema_sorted_neighbors i vg z u v w a b c hs o hT,
    ho 0,ho 1,ho 2,hi 0,hi 1,hi 2,⟨hT.1.ne,(lt_trans hT.1 hT.2).ne,hT.2.ne⟩⟩

theorem actual_star_choice (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (z u v w : String) (a b c : Occurrence g)
    (hs : (Schema.star (g := g) z u v w a b c).Selectors) :
    ∃ o, Sorted (namedPorts (nameEquiv i) u v w o) ∧ (starSchema i z u v w a b c o).Selectors := by
  have hd : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := hs
    exact hd
  let o := sortedOrder (nameEquiv i) u v w hd
  have hT := sortedOrder_sorted (nameEquiv i) u v w hd
  exact ⟨o,hT,starSchema_selectors i vg z u v w a b c o hs hT⟩

theorem starSchema_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g) (o : Order)
    (j : Fin (Schema.star (g := g) z u v w a b c).rawSize) (k : Occurrence g) :
    (starSchema i z u v w a b c o).rawMap.coeff
      (starOutputPositions (representative_geometry i) z o j) (sourceOccurrences i k) =
      (Schema.star (g := g) z u v w a b c).rawMap.coeff j k :=
  star_coeff (representative_geometry i) z a b c o j k

theorem starSchema_bias (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g) (o : Order)
    (j : Fin (Schema.star (g := g) z u v w a b c).rawSize) :
    (starSchema i z u v w a b c o).rawMap.bias (starOutputPositions (representative_geometry i) z o j) =
      (Schema.star (g := g) z u v w a b c).rawMap.bias j := rfl

theorem starSchema_eval (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g) (o : Order) (x : Occurrence g → ℝ)
    (j : Fin (Schema.star (g := g) z u v w a b c).rawSize) :
    (starSchema i z u v w a b c o).rawMap.evalReal (vector (sourceOccurrences i) x)
      (starOutputPositions (representative_geometry i) z o j) =
      (Schema.star (g := g) z u v w a b c).rawMap.evalReal x j :=
  star_eval (representative_geometry i) z a b c o x j

theorem starSchema_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g) (o : Order) :
    Geometry (Schema.star (g := g) z u v w a b c).rawFrame (starSchema i z u v w a b c o).rawFrame
      (starOutputPositions (representative_geometry i) z o) (nameEquiv i) :=
  star_geometry (representative_geometry i) z u v w o

theorem starSchema_branch (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z u v w : String) (a b c : Occurrence g) (o : Order) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (starSchema i z u v w a b c o).branch (vector (sourceOccurrences i) x) ↔
      Motzkin.RealSolution (Schema.star (g := g) z u v w a b c).branch x :=
  star_branch (sourceOccurrences i) a b c o x

/-! The actual target selector choices are constructed above for EVERY ordinary
original source schema. Their fixed port/edge/output bijections work uniformly
for EVERY independent real input, including infeasible star branches (the iff
still holds). No normalized NAME/whole-word/runtime/COVERAGE claim is made. -/
end SixBirdsQGGR.Moves.TriangleCanonicalAffine
