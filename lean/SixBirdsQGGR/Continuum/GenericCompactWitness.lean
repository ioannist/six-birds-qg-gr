import Mathlib.Tactic.NormNum
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! SOURCE ONLY. A compact full-witness conditional return, not an actual C1
payload or target identification. The analytic coordinate has its declared
metric topology. Finite-test coverage is promoted by a separate FIP proof. -/
noncomputable section
open Filter Topology Set
namespace SixBirdsQGGR.Continuum.CompactWitness
universe u v w

/-- Exact source proof port of AOR.CompactPolicyLimit.compact_witness_return;
only its namespace/import infrastructure changes. See PROOF_BASIS.md. -/
theorem compact_witness_return {X : Type u} {W : Type v} {I : Type w}
    [TopologicalSpace X] [TopologicalSpace W] [CompactSpace W]
    (valid : X → W → Prop) (closed : IsClosed {p : X × W | valid p.1 p.2})
    (F : Filter I) [NeBot F] (x : I → X) (l : X) (hl : Tendsto x F (𝓝 l))
    (hstage : ∀ᶠ i in F, ∃ w, valid (x i) w) : ∃ w, valid l w := by
  have hc : IsClosed (Prod.fst '' {p : X × W | valid p.1 p.2}) :=
    isClosedMap_fst_of_compactSpace _ closed
  have hx : ∀ᶠ i in F, x i ∈ Prod.fst '' {p : X × W | valid p.1 p.2} := by
    filter_upwards [hstage] with i hi
    obtain ⟨w,hw⟩ := hi
    exact ⟨(x i,w),hw,rfl⟩
  obtain ⟨⟨a,w⟩,hw,he⟩ := hc.mem_of_tendsto hl hx
  cases he
  exact ⟨w,hw⟩

abbrev FullPayload (Q G A : Type*) := Q × (G × A)

section Full
variable {X W Test Q G A I : Type*}
  [TopologicalSpace X] [TopologicalSpace W]
  [MetricSpace Q] [MetricSpace G] [MetricSpace A]

def Valid (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Test → X → FullPayload Q G A) (tests : Finset Test) (s : X × ℝ) (w : W) : Prop :=
  accepted w ∧ 0 ≤ s.2 ∧ ∀ t ∈ tests,
    dist (payload t w).1 (target t s.1).1 ≤ s.2 ∧
    dist (payload t w).2.1 (target t s.1).2.1 ≤ s.2 ∧
    dist (payload t w).2.2 (target t s.1).2.2 ≤ s.2

theorem closed_validity (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Test → X → FullPayload Q G A) (tests : Finset Test)
    (ha : IsClosed {w | accepted w}) (hp : ∀ t, Continuous (payload t))
    (ht : ∀ t, Continuous (target t)) :
    IsClosed {p : (X × ℝ) × W | Valid accepted payload target tests p.1 p.2} := by
  have hac : IsClosed {p : (X × ℝ) × W | accepted p.2} := ha.preimage continuous_snd
  have he : IsClosed {p : (X × ℝ) × W | (0 : ℝ) ≤ p.1.2} :=
    isClosed_le continuous_const continuous_fst.snd
  have hc (t : Test) : IsClosed {p : (X × ℝ) × W |
      dist (payload t p.2).1 (target t p.1.1).1 ≤ p.1.2 ∧
      dist (payload t p.2).2.1 (target t p.1.1).2.1 ≤ p.1.2 ∧
      dist (payload t p.2).2.2 (target t p.1.1).2.2 ≤ p.1.2} :=
    (isClosed_le (((hp t).fst.comp continuous_snd).dist
      ((ht t).fst.comp continuous_fst.fst)) continuous_fst.snd).inter
    ((isClosed_le (((hp t).snd.fst.comp continuous_snd).dist
      ((ht t).snd.fst.comp continuous_fst.fst)) continuous_fst.snd).inter
    (isClosed_le (((hp t).snd.snd.comp continuous_snd).dist
      ((ht t).snd.snd.comp continuous_fst.fst)) continuous_fst.snd))
  simpa only [Valid, setOf_forall, setOf_and] using
    hac.inter (he.inter (isClosed_biInter fun t _ => hc t))

theorem zero_validity_iff (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Test → X → FullPayload Q G A) (tests : Finset Test) (l : X) (w : W) :
    Valid accepted payload target tests (l,0) w ↔
      accepted w ∧ ∀ t ∈ tests, payload t w = target t l := by
  constructor
  · rintro ⟨ha, _, h⟩
    refine ⟨ha, fun t ht => ?_⟩
    have hdist := h t ht
    exact Prod.ext (dist_le_zero.mp hdist.1)
      (Prod.ext (dist_le_zero.mp hdist.2.1) (dist_le_zero.mp hdist.2.2))
  · rintro ⟨ha,h⟩
    refine ⟨ha,le_rfl,?_⟩
    intro t ht
    rw [h t ht]
    simp

theorem compact_finite_test_return [CompactSpace W]
    (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Test → X → FullPayload Q G A) (tests : Finset Test)
    (ha : IsClosed {w | accepted w}) (hp : ∀ t, Continuous (payload t))
    (ht : ∀ t, Continuous (target t)) (F : Filter I) [NeBot F]
    (x : I → X) (l : X) (hx : Tendsto x F (𝓝 l))
    (error : I → ℝ) (herror : Tendsto error F (𝓝 0))
    (hstage : ∀ᶠ i in F, ∃ w, Valid accepted payload target tests (x i,error i) w) :
    ∃ w, accepted w ∧ ∀ t ∈ tests, payload t w = target t l := by
  obtain ⟨w,hw⟩ := compact_witness_return (Valid accepted payload target tests)
    (closed_validity accepted payload target tests ha hp ht) F
    (fun i => (x i,error i)) (l,0) (hx.prodMk_nhds herror) hstage
  exact ⟨w,(zero_validity_iff accepted payload target tests l w).mp hw⟩

/-- Separate FIP step: the SAME witness satisfies all tests, including an empty test family. -/
theorem compact_test_family_return (accepted : Set W) (hc : IsCompact accepted)
    (tests : Test → W → Prop) (hclosed : ∀ t, IsClosed {w | tests t w})
    (hfinite : ∀ F : Finset Test, ∃ w ∈ accepted, ∀ t ∈ F, tests t w) :
    ∃ w ∈ accepted, ∀ t, tests t w := by
  have hF (F : Finset Test) : (accepted ∩ ⋂ t ∈ F, {w | tests t w}).Nonempty := by
    obtain ⟨w,ha,hw⟩ := hfinite F
    exact ⟨w,ha,by simpa only [mem_iInter, mem_setOf_eq] using hw⟩
  obtain ⟨w,ha,hw⟩ := hc.inter_iInter_nonempty (fun t => {w | tests t w}) hclosed hF
  exact ⟨w,ha,by simpa only [mem_iInter, mem_setOf_eq] using hw⟩

theorem compact_all_test_return [CompactSpace W]
    (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Test → X → FullPayload Q G A)
    (ha : IsClosed {w | accepted w}) (hp : ∀ t, Continuous (payload t))
    (ht : ∀ t, Continuous (target t)) (F : Filter I) [NeBot F]
    (x : I → X) (l : X) (hx : Tendsto x F (𝓝 l))
    (error : I → ℝ) (herror : Tendsto error F (𝓝 0))
    (hcoverage : ∀ tests : Finset Test,
      ∀ᶠ i in F, ∃ w, Valid accepted payload target tests (x i,error i) w) :
    ∃ w, accepted w ∧ ∀ t, payload t w = target t l := by
  exact compact_test_family_return {w | accepted w} ha.isCompact
    (fun t w => payload t w = target t l)
    (fun t => isClosed_eq (hp t) continuous_const)
    (fun tests => compact_finite_test_return accepted payload target tests ha hp ht
      F x l hx error herror (hcoverage tests))

/-- Fixed finite pool, with closed validity for EACH actual full witness. -/
theorem finite_pool_return (valid : X → W → Prop) (pool : Finset W)
    (hclosed : ∀ w ∈ pool, IsClosed {x | valid x w})
    (F : Filter I) [NeBot F] (x : I → X) (l : X) (hx : Tendsto x F (𝓝 l))
    (hstage : ∀ᶠ i in F, ∃ w ∈ pool, valid (x i) w) :
    ∃ w ∈ pool, valid l w := by
  have hc : IsClosed (⋃ w ∈ pool, {x | valid x w}) :=
    isClosed_biUnion_finset hclosed
  have hm : ∀ᶠ i in F, x i ∈ ⋃ w ∈ pool, {x | valid x w} := by
    simpa only [mem_iUnion, mem_setOf_eq, exists_prop] using hstage
  have hl := hc.mem_of_tendsto hx hm
  simpa only [mem_iUnion, mem_setOf_eq, exists_prop] using hl

/-- A fixed finite accepted pool also promotes finite exact test coverage by FIP. -/
theorem finite_pool_all_tests (pool : Finset W) (accepted : W → Prop)
    (tests : Test → W → Prop) (hclosed : ∀ t, IsClosed {w | tests t w})
    (hfinite : ∀ F : Finset Test, ∃ w ∈ pool, accepted w ∧ ∀ t ∈ F, tests t w) :
    ∃ w ∈ pool, accepted w ∧ ∀ t, tests t w := by
  have hf : {w | w ∈ pool ∧ accepted w}.Finite :=
    pool.finite_toSet.subset (fun _ hw => hw.1)
  obtain ⟨w,hw,ht⟩ := compact_test_family_return {w | w ∈ pool ∧ accepted w}
    hf.isCompact tests hclosed (fun F => by
      obtain ⟨w,hp,ha,ht⟩ := hfinite F
      exact ⟨w,⟨hp,ha⟩,ht⟩)
  exact ⟨w,hw.1,hw.2,ht⟩

end Full

def errorBudget (amplification initial tail residual : ℕ → ℝ) (n : ℕ) : ℝ :=
  amplification n * (initial n + (tail n + residual n))

theorem errorBudget_nonnegative (amplification initial tail residual : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ amplification n) (hi : ∀ n, 0 ≤ initial n)
    (ht : ∀ n, 0 ≤ tail n) (hr : ∀ n, 0 ≤ residual n) (n : ℕ) :
    0 ≤ errorBudget amplification initial tail residual n := by
  exact mul_nonneg (ha n) (add_nonneg (hi n) (add_nonneg (ht n) (hr n)))

theorem bounded_amplification_vanishes (amplification initial tail residual : ℕ → ℝ)
    (B : ℝ) (ha : ∀ n, 0 ≤ amplification n) (hB : ∀ n, amplification n ≤ B)
    (hi : ∀ n, 0 ≤ initial n) (ht : ∀ n, 0 ≤ tail n) (hr : ∀ n, 0 ≤ residual n)
    (hiz : Tendsto initial atTop (𝓝 0)) (htz : Tendsto tail atTop (𝓝 0))
    (hrz : Tendsto residual atTop (𝓝 0)) :
    Tendsto (errorBudget amplification initial tail residual) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => initial n + (tail n + residual n)) atTop (𝓝 0) := by
    simpa using hiz.add (htz.add hrz)
  have hu : Tendsto (fun n => B * (initial n + (tail n + residual n))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · exact errorBudget_nonnegative amplification initial tail residual ha hi ht hr
  · intro n
    exact mul_le_mul_of_nonneg_right (hB n) (add_nonneg (hi n) (add_nonneg (ht n) (hr n)))

section Quantitative
variable {X W Test Q G A : Type*} [TopologicalSpace X] [TopologicalSpace W] [CompactSpace W]
  [MetricSpace Q] [MetricSpace G] [MetricSpace A]

theorem budget_all_test_return
    (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Test → X → FullPayload Q G A)
    (ha : IsClosed {w | accepted w}) (hp : ∀ t, Continuous (payload t))
    (htarget : ∀ t, Continuous (target t)) (x : ℕ → X) (l : X)
    (hx : Tendsto x atTop (𝓝 l)) (amplification initial tail residual : ℕ → ℝ)
    (B : ℝ) (hamp : ∀ n, 0 ≤ amplification n) (hB : ∀ n, amplification n ≤ B)
    (hi : ∀ n, 0 ≤ initial n) (ht : ∀ n, 0 ≤ tail n) (hr : ∀ n, 0 ≤ residual n)
    (hiz : Tendsto initial atTop (𝓝 0)) (htz : Tendsto tail atTop (𝓝 0))
    (hrz : Tendsto residual atTop (𝓝 0))
    (hcoverage : ∀ tests : Finset Test, ∀ᶠ n in atTop, ∃ w,
      Valid accepted payload target tests (x n,errorBudget amplification initial tail residual n) w) :
    ∃ w, accepted w ∧ ∀ t, payload t w = target t l := by
  exact compact_all_test_return accepted payload target ha hp htarget atTop x l hx
    (errorBudget amplification initial tail residual)
    (bounded_amplification_vanishes amplification initial tail residual B hamp hB hi ht hr hiz htz hrz)
    hcoverage

/-- Embeddings are quantified separately; no single witness across distinct embeddings is asserted. -/
theorem covered_embedding_return {Embedding : Type*} (admissible : Embedding → Prop)
    (accepted : W → Prop) (payload : Test → W → FullPayload Q G A)
    (target : Embedding → Test → X → FullPayload Q G A)
    (ha : IsClosed {w | accepted w}) (hp : ∀ t, Continuous (payload t))
    (ht : ∀ e t, Continuous (target e t)) (x : Embedding → ℕ → X) (l : Embedding → X)
    (hx : ∀ e, admissible e → Tendsto (x e) atTop (𝓝 (l e)))
    (error : Embedding → ℕ → ℝ)
    (he : ∀ e, admissible e → Tendsto (error e) atTop (𝓝 0))
    (hcoverage : ∀ e, admissible e → ∀ tests : Finset Test,
      ∀ᶠ n in atTop, ∃ w, Valid accepted payload (target e) tests (x e n,error e n) w) :
    ∀ e, admissible e → ∃ w, accepted w ∧ ∀ t, payload t w = target e t (l e) := by
  intro e hemb
  exact compact_all_test_return accepted payload (target e) ha hp (ht e)
    atTop (x e) (l e) (hx e hemb) (error e) (he e hemb) (hcoverage e hemb)

end Quantitative

/-- Exact full product equality retains all THREE declared readouts. -/
theorem full_equality_iff {Q G A : Type*} (p q : FullPayload Q G A) :
    p = q ↔ p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 := by
  simp only [Prod.ext_iff]

def escapeRelation (x w : ℝ) : Prop := x * w = 1

def escapeState (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def escapeWitness (n : ℕ) : ℝ := (n : ℝ) + 1

theorem escape_closed : IsClosed {p : ℝ × ℝ | escapeRelation p.1 p.2} :=
  isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

theorem escape_valid (n : ℕ) : escapeRelation (escapeState n) (escapeWitness n) := by
  dsimp [escapeRelation, escapeState, escapeWitness]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  exact div_mul_cancel₀ 1 hn

theorem escape_limit : Tendsto escapeState atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem escape_no_zero : ¬ ∃ w, escapeRelation 0 w := by
  simp [escapeRelation]

def changingPool (n : ℕ) : Finset ℝ := {escapeWitness n}

theorem changing_pool_stage (n : ℕ) :
    ∃ w ∈ changingPool n, escapeRelation (escapeState n) w := by
  exact ⟨escapeWitness n, Finset.mem_singleton_self _, escape_valid n⟩

theorem changing_pool_card (n : ℕ) : (changingPool n).card = 1 := by
  simp [changingPool]

/-- A fixed finite pool cannot cover this actual relation along the same stages. -/
theorem no_fixed_escape_pool (pool : Finset ℝ) :
    ¬ (∀ n, ∃ w ∈ pool, escapeRelation (escapeState n) w) := by
  intro h
  have hc (w : ℝ) : IsClosed {x : ℝ | escapeRelation x w} :=
    isClosed_eq (continuous_id.mul continuous_const) continuous_const
  obtain ⟨w,_,hw⟩ := finite_pool_return escapeRelation pool (fun w _ => hc w)
    atTop escapeState 0 escape_limit (Eventually.of_forall h)
  exact escape_no_zero ⟨w,hw⟩

/-- Both parent coordinates are displayed, with the escaping analytic coordinate retained. -/
def fullControl (n : ℕ) : FullPayload ℝ ℝ ℝ :=
  (escapeState n,(0,escapeWitness n))

theorem full_control_quantum (n : ℕ) : (fullControl n).1 = escapeState n := rfl

theorem full_control_geometry (n : ℕ) : (fullControl n).2.1 = 0 := rfl

theorem full_control_analytic (n : ℕ) : (fullControl n).2.2 = escapeWitness n := rfl

theorem full_control_law (n : ℕ) : (fullControl n).1 * (fullControl n).2.2 = 1 :=
  escape_valid n

theorem full_control_closed_law :
    IsClosed {p : FullPayload ℝ ℝ ℝ | p.1 * p.2.2 = 1} :=
  isClosed_eq (continuous_fst.mul continuous_snd.snd) continuous_const

theorem scalar_projection_continuous :
    Continuous (Prod.fst : FullPayload ℝ ℝ ℝ → ℝ) := continuous_fst

theorem scalar_projection_limit : Tendsto (fun n => (fullControl n).1) atTop (𝓝 0) :=
  escape_limit

theorem scalar_projection_compact_range :
    IsCompact (Icc (0 : ℝ) 1) ∧ ∀ n, (fullControl n).1 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨isCompact_Icc,?_⟩
  intro n
  change 0 ≤ 1 / ((n : ℝ)+1) ∧ 1 / ((n : ℝ)+1) ≤ 1
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨le_of_lt (one_div_pos.mpr hn),
    (div_le_one hn).mpr (by simpa using add_le_add_right hn0 1)⟩

/-- The compact scalar readout converges while the actual full payload has NO finite limit. -/
theorem full_control_no_limit :
    ¬ ∃ l : FullPayload ℝ ℝ ℝ, Tendsto fullControl atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  have hq : Tendsto (fun n => (fullControl n).1) atTop (𝓝 l.1) :=
    continuous_fst.continuousAt.tendsto.comp hl
  have hzero : l.1 = 0 := tendsto_nhds_unique hq scalar_projection_limit
  have hvalid : l.1 * l.2.2 = 1 :=
    full_control_closed_law.mem_of_tendsto hl (Eventually.of_forall full_control_law)
  rw [hzero, zero_mul] at hvalid
  exact zero_ne_one hvalid

/-- Unit amplification does not remove a persistent initial error. -/
theorem persistent_initial_control (n : ℕ) :
    errorBudget (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) n = 1 := by
  simp [errorBudget]

theorem persistent_initial_not_vanishing :
    ¬ Tendsto (errorBudget (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0))
      atTop (𝓝 0) := by
  intro h
  have hc : Tendsto (errorBudget (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0))
      atTop (𝓝 1) := by
    have heq : errorBudget (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) =
        (fun _ : ℕ => (1 : ℝ)) := funext persistent_initial_control
    rw [heq]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hc h)

end SixBirdsQGGR.Continuum.CompactWitness

#print axioms SixBirdsQGGR.Continuum.CompactWitness.compact_witness_return
#print axioms SixBirdsQGGR.Continuum.CompactWitness.closed_validity
#print axioms SixBirdsQGGR.Continuum.CompactWitness.compact_all_test_return
#print axioms SixBirdsQGGR.Continuum.CompactWitness.finite_pool_return
#print axioms SixBirdsQGGR.Continuum.CompactWitness.bounded_amplification_vanishes
#print axioms SixBirdsQGGR.Continuum.CompactWitness.budget_all_test_return
#print axioms SixBirdsQGGR.Continuum.CompactWitness.no_fixed_escape_pool
#print axioms SixBirdsQGGR.Continuum.CompactWitness.full_control_no_limit

/-! P2384 SOURCE extension. The preceding P1110 scientific bodies are retained
literally. The structures below contain input data and regularity laws, never
the returned witness, quotient readout, or vanishing total error. -/
namespace SixBirdsQGGR.Continuum.GenericCompactWitness
open SixBirdsQGGR.Continuum.CompactWitness

section Payload
variable (X W Test Q G A : Type*) [TopologicalSpace X] [TopologicalSpace W]
  [MetricSpace Q] [MetricSpace G] [MetricSpace A]

/-- The alphabet `Test` must encode each consumed protocol, parameter, region
and tangent. The three metric carriers and their topologies are fixed inputs. -/
structure PayloadInterface where
  accepted : W → Prop
  payload : Test → W → FullPayload Q G A
  target : Test → X → FullPayload Q G A
  accepted_closed : IsClosed {w | accepted w}
  payload_continuous : ∀ t, Continuous (payload t)
  target_continuous : ∀ t, Continuous (target t)

structure CompactSystem extends PayloadInterface X W Test Q G A where
  witness_compact : CompactSpace W

structure FinitePoolSystem extends PayloadInterface X W Test Q G A where
  pool : Finset W

end Payload

/-- A specific analytic predicate, rather than an uninterpreted F43 label. -/
def Vanishes (e : ℕ → ℝ) : Prop := Tendsto e atTop (𝓝 0)

/-- Primitive quantitative hypotheses. No field asserts total-budget decay. -/
structure ErrorData where
  amplification : ℕ → ℝ
  initial : ℕ → ℝ
  tail : ℕ → ℝ
  residual : ℕ → ℝ
  bound : ℝ
  amplification_nonnegative : ∀ n, 0 ≤ amplification n
  amplification_bounded : ∀ n, amplification n ≤ bound
  initial_nonnegative : ∀ n, 0 ≤ initial n
  tail_nonnegative : ∀ n, 0 ≤ tail n
  residual_nonnegative : ∀ n, 0 ≤ residual n
  initial_zero : Tendsto initial atTop (𝓝 0)
  tail_zero : Tendsto tail atTop (𝓝 0)
  residual_zero : Tendsto residual atTop (𝓝 0)

def ErrorData.budget (E : ErrorData) : ℕ → ℝ :=
  errorBudget E.amplification E.initial E.tail E.residual

theorem ErrorData.vanishes (E : ErrorData) : Vanishes E.budget :=
  bounded_amplification_vanishes E.amplification E.initial E.tail E.residual
    E.bound E.amplification_nonnegative E.amplification_bounded
    E.initial_nonnegative E.tail_nonnegative E.residual_nonnegative
    E.initial_zero E.tail_zero E.residual_zero

section Returns
variable {X W Test Q G A : Type*} [TopologicalSpace X] [TopologicalSpace W]
  [MetricSpace Q] [MetricSpace G] [MetricSpace A]

/-- The witness and stage may depend on the finite set; the eventual threshold
may depend on that set. No single-stage or single-witness coverage is assumed. -/
def Coverage (P : PayloadInterface X W Test Q G A) (x : ℕ → X) (e : ℕ → ℝ) : Prop :=
  ∀ tests : Finset Test, ∀ᶠ n in atTop, ∃ w,
    Valid P.accepted P.payload P.target tests (x n, e n) w

/-- Canonical test/stage relation for the payload error bound. This is the
covering sense of F43, not order-theoretic cofinality. -/
def StageCovers (P : PayloadInterface X W Test Q G A) (x : ℕ → X)
    (e : ℕ → ℝ) (n : ℕ) (t : Test) : Prop :=
  ∃ w, Valid P.accepted P.payload P.target {t} (x n, e n) w

theorem coverage_covers (P : PayloadInterface X W Test Q G A)
    (x : ℕ → X) (e : ℕ → ℝ) (hcoverage : Coverage P x e) :
    ∀ t, ∃ n, StageCovers P x e n t := by
  intro t
  exact (hcoverage {t}).exists

/-- Compact projection then FIP return ONE accepted witness for ALL tests. -/
theorem compact_exact_return [CompactSpace W]
    (P : PayloadInterface X W Test Q G A) (E : ErrorData)
    (x : ℕ → X) (l : X) (hx : Tendsto x atTop (𝓝 l))
    (hcoverage : Coverage P x E.budget) :
    ∃ w, P.accepted w ∧ ∀ t, P.payload t w = P.target t l :=
  compact_all_test_return P.accepted P.payload P.target P.accepted_closed
    P.payload_continuous P.target_continuous atTop x l hx E.budget
    E.vanishes hcoverage

/-- The same fixed actual pool occurs at every stage and for every finite test
set. There is no compactness assumption on the surrounding witness type. -/
theorem finite_pool_exact_return
    (P : PayloadInterface X W Test Q G A) (E : ErrorData)
    (pool : Finset W) (x : ℕ → X) (l : X) (hx : Tendsto x atTop (𝓝 l))
    (hcoverage : ∀ tests : Finset Test, ∀ᶠ n in atTop,
      ∃ w ∈ pool, Valid P.accepted P.payload P.target tests (x n, E.budget n) w) :
    ∃ w ∈ pool, P.accepted w ∧ ∀ t, P.payload t w = P.target t l := by
  apply finite_pool_all_tests pool P.accepted
    (fun t w => P.payload t w = P.target t l)
    (fun t => isClosed_eq (P.payload_continuous t) continuous_const)
  intro tests
  have hclosed (w : W) :
      IsClosed {s : X × ℝ | Valid P.accepted P.payload P.target tests s w} :=
    (closed_validity P.accepted P.payload P.target tests P.accepted_closed
      P.payload_continuous P.target_continuous).preimage
        (continuous_id.prodMk continuous_const)
  obtain ⟨w, hw, hv⟩ := finite_pool_return
    (fun s w => Valid P.accepted P.payload P.target tests s w)
    pool (fun w _ => hclosed w) atTop (fun n => (x n, E.budget n)) (l, 0)
    (hx.prodMk_nhds E.vanishes) (hcoverage tests)
  exact ⟨w, hw, (zero_validity_iff P.accepted P.payload P.target tests l w).mp hv⟩

theorem CompactSystem.exact_return (S : CompactSystem X W Test Q G A)
    (E : ErrorData) (x : ℕ → X) (l : X) (hx : Tendsto x atTop (𝓝 l))
    (hcoverage : Coverage S.toPayloadInterface x E.budget) :
    ∃ w, S.accepted w ∧ ∀ t, S.payload t w = S.target t l := by
  letI : CompactSpace W := S.witness_compact
  exact compact_exact_return S.toPayloadInterface E x l hx hcoverage

theorem FinitePoolSystem.exact_return (S : FinitePoolSystem X W Test Q G A)
    (E : ErrorData) (x : ℕ → X) (l : X) (hx : Tendsto x atTop (𝓝 l))
    (hcoverage : ∀ tests : Finset Test, ∀ᶠ n in atTop,
      ∃ w ∈ S.pool, Valid S.accepted S.payload S.target tests (x n, E.budget n) w) :
    ∃ w ∈ S.pool, S.accepted w ∧ ∀ t, S.payload t w = S.target t l :=
  finite_pool_exact_return S.toPayloadInterface E S.pool x l hx hcoverage

/-- No target predicate is hidden in a soundness field: consumers get equality
of the declared payload itself and apply their independently specified readout. -/
theorem exact_readout_return {B : Type*} (f : FullPayload Q G A → B)
    (P : PayloadInterface X W Test Q G A) (w : W) (l : X)
    (h : ∀ t, P.payload t w = P.target t l) :
    ∀ t, f (P.payload t w) = f (P.target t l) :=
  fun t => congrArg f (h t)

end Returns

/-! A direct proof of the actual dependent-carrier F43 argument. No live
sibling import and no assertion that F43 constructs an inverse limit. -/
section F43
variable {Index Test Limit Quot Recon : Type*} [Preorder Index]
  {Approx : Index → Type*}

structure InverseTower (Index Test Limit Quot Recon : Type*) [Preorder Index]
    (Approx : Index → Type*) where
  compare : ∀ i j, i ≤ j → Approx j → Approx i
  projection : ∀ i, Limit → Approx i
  stage : ∀ i, Approx i → Recon
  quotient : Limit → Quot
  covers : Index → Test → Prop

def Coherent (T : InverseTower Index Test Limit Quot Recon Approx) : Prop :=
  (∀ i a, T.compare i i le_rfl a = a) ∧
    ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) a,
      T.compare i k (le_trans hij hjk) a = T.compare i j hij (T.compare j k hjk a)

def ProjectionLaw (T : InverseTower Index Test Limit Quot Recon Approx) : Prop :=
  ∀ i j (hij : i ≤ j) x, T.compare i j hij (T.projection j x) = T.projection i x

def StageLaw (T : InverseTower Index Test Limit Quot Recon Approx) : Prop :=
  ∀ i j (hij : i ≤ j) a, T.stage i (T.compare i j hij a) = T.stage j a

/-- PaperCofinal's covering condition, with its actual direction and quantifier. -/
def Covering (T : InverseTower Index Test Limit Quot Recon Approx) : Prop :=
  ∀ t, ∃ i, T.covers i t

def Compatible (T : InverseTower Index Test Limit Quot Recon Approx) (f : Quot → Recon) : Prop :=
  ∀ i x, f (T.quotient x) = T.stage i (T.projection i x)

def Stable (T : InverseTower Index Test Limit Quot Recon Approx)
    (F : Filter Index) (e : Index → ℝ) : Prop :=
  Coherent T ∧ Covering T ∧ Tendsto e F (𝓝 0) ∧ ∃ f, Compatible T f

theorem stage_agreement (T : InverseTower Index Test Limit Quot Recon Approx)
    (hdirected : ∀ i j : Index, ∃ k, i ≤ k ∧ j ≤ k)
    (hp : ProjectionLaw T) (hs : StageLaw T) :
    ∀ i j x, T.stage i (T.projection i x) = T.stage j (T.projection j x) := by
  intro i j x
  obtain ⟨k, hik, hjk⟩ := hdirected i j
  calc
    T.stage i (T.projection i x) = T.stage i (T.compare i k hik (T.projection k x)) :=
      congrArg (T.stage i) (hp i k hik x).symm
    _ = T.stage k (T.projection k x) := hs i k hik _
    _ = T.stage j (T.compare j k hjk (T.projection k x)) := (hs j k hjk _).symm
    _ = T.stage j (T.projection j x) := congrArg (T.stage j) (hp j k hjk x)

/-- The sufficient fiber condition is also necessary. Surjectivity is used to
construct a total quotient readout and to prove uniqueness on ALL of Quot. -/
theorem quotient_descent_iff (T : InverseTower Index Test Limit Quot Recon Approx)
    (hdirected : ∀ i j : Index, ∃ k, i ≤ k ∧ j ≤ k)
    (hp : ProjectionLaw T) (hs : StageLaw T)
    (hq : Function.Surjective T.quotient) (b : Index) :
    (∃! f, Compatible T f) ↔
      ∀ x y, T.quotient x = T.quotient y →
        T.stage b (T.projection b x) = T.stage b (T.projection b y) := by
  constructor
  · rintro ⟨f, hf, _⟩ x y hxy
    exact (hf b x).symm.trans ((congrArg f hxy).trans (hf b y))
  · intro hfibers
    let representative : Quot → Limit := fun q => Classical.choose (hq q)
    have hrep : ∀ q, T.quotient (representative q) = q :=
      fun q => Classical.choose_spec (hq q)
    let f : Quot → Recon := fun q => T.stage b (T.projection b (representative q))
    have hf : Compatible T f := by
      intro i x
      exact (hfibers _ _ (hrep (T.quotient x))).trans (stage_agreement T hdirected hp hs b i x)
    refine ⟨f, hf, ?_⟩
    intro g hg
    funext q
    obtain ⟨x, rfl⟩ := hq q
    exact (hg b x).trans (hf b x).symm

/-- F43's four clauses with an explicitly proved quantitative Vanishes input.
The candidate Limit, projections, quotient and target fiber law remain inputs. -/
theorem f43_stable_return {NApprox : ℕ → Type*}
    (T : InverseTower ℕ Test Limit Quot Recon NApprox)
    (hp : ProjectionLaw T) (hs : StageLaw T) (hc : Coherent T) (hcov : Covering T)
    (hq : Function.Surjective T.quotient) (b : ℕ) (E : ErrorData)
    (hfibers : ∀ x y, T.quotient x = T.quotient y →
      T.stage b (T.projection b x) = T.stage b (T.projection b y)) :
    Stable T atTop E.budget ∧ ∃! f, Compatible T f := by
  have hdirected : ∀ i j : ℕ, ∃ k, i ≤ k ∧ j ≤ k :=
    fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨f, hf, hu⟩ := (quotient_descent_iff T hdirected hp hs hq b).mpr hfibers
  exact ⟨⟨hc, hcov, E.vanishes, f, hf⟩, f, hf, hu⟩

/-- The original target is a separately supplied map, and its exact stage
identification is explicit. No Cauchy-limit identification is inferred. -/
theorem f43_target_return {NApprox : ℕ → Type*}
    (T : InverseTower ℕ Test Limit Quot Recon NApprox)
    (hp : ProjectionLaw T) (hs : StageLaw T) (hc : Coherent T) (hcov : Covering T)
    (hq : Function.Surjective T.quotient) (b : ℕ) (E : ErrorData)
    (target : Limit → Recon)
    (hbase : ∀ x, T.stage b (T.projection b x) = target x)
    (hfibers : ∀ x y, T.quotient x = T.quotient y → target x = target y) :
    Stable T atTop E.budget ∧
      ∃! f, Compatible T f ∧ ∀ x, f (T.quotient x) = target x := by
  have hb : ∀ x y, T.quotient x = T.quotient y →
      T.stage b (T.projection b x) = T.stage b (T.projection b y) := by
    intro x y hxy
    exact (hbase x).trans ((hfibers x y hxy).trans (hbase y).symm)
  obtain ⟨hst, f, hf, hu⟩ := f43_stable_return T hp hs hc hcov hq b E hb
  refine ⟨hst, f, ⟨hf, fun x => (hf b x).trans (hbase x)⟩, ?_⟩
  intro g hg
  exact hu g hg.1

end F43

/-! An independently specified two-point pool: BOTH parents and the analytic
coordinate vary. The false-target control agrees on BOTH parent coordinates. -/
namespace Positive

def read (w : ℝ) : FullPayload ℝ ℝ ℝ := (w, (2 * w, 3 * w))

def interface : PayloadInterface ℝ ℝ Unit ℝ ℝ ℝ where
  accepted w := w = 0 ∨ w = 1
  payload _ := read
  target _ := read
  accepted_closed := by
    change IsClosed ({w : ℝ | w = 0} ∪ {w : ℝ | w = 1})
    exact (isClosed_eq continuous_id continuous_const).union
      (isClosed_eq continuous_id continuous_const)
  payload_continuous _ := continuous_id.prodMk
    ((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id))
  target_continuous _ := continuous_id.prodMk
    ((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id))

def errors : ErrorData where
  amplification _ := 1
  initial _ := 0
  tail _ := 0
  residual _ := 0
  bound := 1
  amplification_nonnegative _ := zero_le_one
  amplification_bounded _ := le_rfl
  initial_nonnegative _ := le_rfl
  tail_nonnegative _ := le_rfl
  residual_nonnegative _ := le_rfl
  initial_zero := tendsto_const_nhds
  tail_zero := tendsto_const_nhds
  residual_zero := tendsto_const_nhds

theorem pool_compact : IsCompact {w : ℝ | interface.accepted w} := by
  change IsCompact ({0} ∪ {1} : Set ℝ)
  exact isCompact_singleton.union isCompact_singleton

theorem pool_inhabited : ∃ w, interface.accepted w := ⟨1, Or.inr rfl⟩

/-- The actual accepted two-point subtype, equipped with its inherited real
topology. Compactness is proved from the independent finite-set specification. -/
abbrev Pool := {w : ℝ // interface.accepted w}

def compactSystem : CompactSystem ℝ Pool Unit ℝ ℝ ℝ where
  accepted _ := True
  payload _ w := read w.val
  target _ := read
  accepted_closed := isClosed_univ
  payload_continuous t := (interface.payload_continuous t).comp continuous_subtype_val
  target_continuous t := interface.target_continuous t
  witness_compact := isCompact_iff_compactSpace.mp pool_compact

def finiteSystem : FinitePoolSystem ℝ ℝ Unit ℝ ℝ ℝ where
  toPayloadInterface := interface
  pool := {0, 1}

theorem compact_positive_return :
    ∃ w : Pool, compactSystem.accepted w ∧
      ∀ t, compactSystem.payload t w = compactSystem.target t 1 := by
  apply CompactSystem.exact_return compactSystem errors (fun _ => 1) 1 tendsto_const_nhds
  intro tests
  apply Eventually.of_forall
  intro n
  refine ⟨⟨1, Or.inr rfl⟩, trivial, ?_, ?_⟩
  · simp [ErrorData.budget, errorBudget, errors]
  · intro t ht
    simp [compactSystem, ErrorData.budget, errorBudget, errors]

theorem pool_coverage (tests : Finset Unit) :
    ∀ᶠ n in atTop, ∃ w ∈ ({0, 1} : Finset ℝ),
      Valid interface.accepted interface.payload interface.target tests (1, errors.budget n) w := by
  apply Eventually.of_forall
  intro n
  refine ⟨1, by simp, Or.inr rfl, ?_, ?_⟩
  · simp [ErrorData.budget, errorBudget, errors]
  · intro t ht
    simp [interface, ErrorData.budget, errorBudget, errors]

/-- This existential is derived through the finite-pool return, not stored in
the interface or ErrorData. Its compact pool has two distinct payloads. -/
theorem exact_positive_return :
    ∃ w ∈ ({0, 1} : Finset ℝ), interface.accepted w ∧
      ∀ t, interface.payload t w = interface.target t 1 :=
  FinitePoolSystem.exact_return finiteSystem errors (fun _ => 1) 1
    tendsto_const_nhds pool_coverage

/-- A genuinely inhabited full-payload F43 instance, with identity projections
and quotient on the two-point Pool. No analytic inverse-limit claim is made. -/
def tower : InverseTower ℕ Unit Pool Pool (FullPayload ℝ ℝ ℝ) (fun _ => Pool) where
  compare _ _ _ w := w
  projection _ w := w
  stage _ w := read w.val
  quotient w := w
  covers _ _ := True

theorem exact_positive_f43 :
    Stable tower atTop errors.budget ∧
      ∃! f, Compatible tower f ∧ ∀ w, f (tower.quotient w) = read w.val := by
  apply f43_target_return tower (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ (fun _ => ⟨0, trivial⟩)
    (fun w => ⟨w, rfl⟩) 0 errors (fun w => read w.val) (fun _ => rfl)
  intro x y hxy
  exact congrArg (fun w : Pool => read w.val) hxy

theorem distinct_payloads : read 0 ≠ read 1 := by
  intro h
  have hh : (0 : ℝ) = 1 := congrArg Prod.fst h
  exact zero_ne_one hh

theorem same_parent_false_target :
    (read 1).1 = (1 : ℝ) ∧ (read 1).2.1 = 2 ∧
      ¬ ∃ w, read w = (1, (2, 4)) := by
  refine ⟨rfl, by norm_num [read], ?_⟩
  rintro ⟨w, h⟩
  have hw : w = 1 := congrArg Prod.fst h
  have ha : 3 * w = 4 := congrArg (fun p : FullPayload ℝ ℝ ℝ => p.2.2) h
  rw [hw] at ha
  norm_num at ha

end Positive
end SixBirdsQGGR.Continuum.GenericCompactWitness

#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.ErrorData.vanishes
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.coverage_covers
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.compact_exact_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.finite_pool_exact_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.CompactSystem.exact_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.FinitePoolSystem.exact_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.exact_readout_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.stage_agreement
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.quotient_descent_iff
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.f43_stable_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.f43_target_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.Positive.pool_compact
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.Positive.compact_positive_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.Positive.pool_coverage
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.Positive.exact_positive_return
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.Positive.exact_positive_f43
#print axioms SixBirdsQGGR.Continuum.GenericCompactWitness.Positive.same_parent_false_target
