import Mathlib

/-!
SOURCE ONLY. A fixed-family C1 negative-certificate interface. Certificate data
are valid-source sequences, continuous payload probes and ghost limits. Their
accepted analytic checks imply noncompactness, then exclude compact continuous
exact-return witnesses by a separately proved validity/coverage image equality.
No physical Stage-2 family or accepted certificate is constructed here.
-/

noncomputable section
open Filter Set Topology

namespace SixBirdsQGGR.Continuum.C1Obstruction

/-- A question retains parameter, region, tangent, stage, protocol and an
actual finite test set. Declared questions need not be finite or countable. -/
abbrev Question (Parameter Region Tangent Protocol Test : Type*) :=
  Parameter × Region × Tangent × ℕ × Protocol × Finset Test

/-- Raw frozen family/payload data. P carries the fixed physical comparison
norm. A faithful joint readout retains every declared quantum, geometry and
analytic value, without requiring arbitrary parent triples to be realizable.
It does not assert a compact return or obstruction.
No positivity, nonzero-mass or strength filter is imposed on admissibility. -/
structure Family (Embedding P Parameter Region Tangent Protocol Test Q G A : Type*)
    [NormedAddCommGroup P] where
  declared : Set (Question Parameter Region Tangent Protocol Test)
  fullReadout : P ↪ ((declared → Q) × ((declared → G) × (declared → A)))
  admissible : Set Embedding
  Source : Embedding → Type*
  sourceValid : ∀ e, Source e → Prop
  payload : ∀ e, Source e → P

section FixedFamily
variable {Embedding P Parameter Region Tangent Protocol Test Q G A : Type*}
  [NormedAddCommGroup P]
  (F : Family Embedding P Parameter Region Tangent Protocol Test Q G A)

def quantumAt (p : P) (q : F.declared) : Q := (F.fullReadout p).1 q

def geometryAt (p : P) (q : F.declared) : G := (F.fullReadout p).2.1 q

def analyticAt (p : P) (q : F.declared) : A := (F.fullReadout p).2.2 q

/-- Complete payload equality is exactly equality of BOTH whole parents and
the analytic coordinate on ALL declared questions, not a sampled marginal. -/
theorem full_payload_eq_iff (p r : P) :
    p = r ↔
      (∀ q, quantumAt F p q = quantumAt F r q) ∧
      (∀ q, geometryAt F p q = geometryAt F r q) ∧
      (∀ q, analyticAt F p q = analyticAt F r q) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨hq,hg,ha⟩
    apply F.fullReadout.injective
    exact Prod.ext (funext hq) (Prod.ext (funext hg) (funext ha))

/-- Allowed full payloads are specified from the original valid sources,
independently of every proposed witness representation. -/
def Allowed (e : Embedding) : Set P :=
  {p | ∃ x : F.Source e, F.sourceValid e x ∧ F.payload e x = p}

variable {W : Type*} [TopologicalSpace W]

def ReturnValid (e : Embedding) (accepted : Set W) (ret : W → P) : Prop :=
  ∀ w ∈ accepted, ret w ∈ Allowed F e

/-- Full source coverage: every valid original source is returned, with
equality in P, hence every parent/analytic question by full_payload_eq_iff. -/
def ReturnCovers (e : Embedding) (accepted : Set W) (ret : W → P) : Prop :=
  ∀ x : F.Source e, F.sourceValid e x →
    ∃ w ∈ accepted, ret w = F.payload e x

/-- No image equality is an assumed field. It follows from the separate
return-validity and full-source-coverage laws. -/
theorem return_image_eq_allowed (e : Embedding) (accepted : Set W) (ret : W → P)
    (hv : ReturnValid F e accepted ret) (hc : ReturnCovers F e accepted ret) :
    ret '' accepted = Allowed F e := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hv w hw
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw,he⟩ := hc x hx
    exact ⟨w,hw,he⟩

/-- Candidate laws are a predicate over raw carrier/map data, not certificate
fields. This class also contains a compact ambient witness with closed valid
subset and continuous full return; that inclusion is proved below. -/
def CompactExactReturn (e : Embedding) (accepted : Set W) (ret : W → P) : Prop :=
  IsCompact accepted ∧ ContinuousOn ret accepted ∧
    ReturnValid F e accepted ret ∧ ReturnCovers F e accepted ret

theorem compact_exact_return_allowed_compact (e : Embedding)
    (accepted : Set W) (ret : W → P)
    (h : CompactExactReturn F e accepted ret) : IsCompact (Allowed F e) := by
  have hi := h.1.image_of_continuousOn h.2.1
  rw [return_image_eq_allowed F e accepted ret h.2.2.1 h.2.2.2] at hi
  exact hi

theorem closed_valid_compact_return [CompactSpace W] (e : Embedding)
    (accepted : Set W) (ret : W → P) (ha : IsClosed accepted)
    (hr : Continuous ret) (hv : ReturnValid F e accepted ret)
    (hc : ReturnCovers F e accepted ret) :
    CompactExactReturn F e accepted ret :=
  ⟨ha.isCompact, hr.continuousOn, hv, hc⟩

variable (B : Type*) [NormedAddCommGroup B]

/-- Raw certificate DATA only. Its index is the entire frozen admissible
family; inadmissible or empty-source cases are not silently removed. No field
asserts absence of a desired witness, compactness failure, or soundness. -/
structure GhostCertificate where
  probe : {e : Embedding // e ∈ F.admissible} → P → B
  sequence : ∀ e : {e : Embedding // e ∈ F.admissible}, ℕ → F.Source e.val
  ghost : {e : Embedding // e ∈ F.admissible} → B

variable {B}

/-- Analytic acceptance checks independently specified valid source points,
convergence and a missing limit in a continuous projected payload image.
This is not claimed to be a finite decision procedure. -/
def Accepted (c : GhostCertificate F B) : Prop :=
  ∀ e : {e : Embedding // e ∈ F.admissible},
    Continuous (c.probe e) ∧
    (∀ n, F.sourceValid e.val (c.sequence e n)) ∧
    Tendsto (fun n => c.probe e (F.payload e.val (c.sequence e n)))
      atTop (𝓝 (c.ghost e)) ∧
    c.ghost e ∉ c.probe e '' Allowed F e.val

theorem accepted_sequence_in_image (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible}) (n : ℕ) :
    c.probe e (F.payload e.val (c.sequence e n)) ∈
      c.probe e '' Allowed F e.val :=
  ⟨F.payload e.val (c.sequence e n),
    ⟨c.sequence e n, (hc e).2.1 n, rfl⟩, rfl⟩

/-- Independent topological law: a valid convergent image sequence with an
excluded ghost limit makes that observed image nonclosed. -/
theorem accepted_image_not_closed (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible}) :
    ¬ IsClosed (c.probe e '' Allowed F e.val) := by
  intro hclosed
  have hm : ∀ᶠ n in atTop,
      c.probe e (F.payload e.val (c.sequence e n)) ∈
        c.probe e '' Allowed F e.val :=
    Eventually.of_forall (accepted_sequence_in_image F c hc e)
  exact (hc e).2.2.2 (hclosed.mem_of_tendsto (hc e).2.2.1 hm)

theorem accepted_image_not_compact (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible}) :
    ¬ IsCompact (c.probe e '' Allowed F e.val) :=
  fun hk => accepted_image_not_closed F c hc e hk.isClosed

/-- Soundness for EVERY compact continuous exact full-return witness carrier
over the same admissible embedding. Probe noncompactness is derived, and the
full witness image identity is derived from validity plus source coverage. -/
theorem accepted_no_compact_exact_return (c : GhostCertificate F B)
    (hc : Accepted F c) (e : {e : Embedding // e ∈ F.admissible})
    (accepted : Set W) (ret : W → P) :
    ¬ CompactExactReturn F e.val accepted ret := by
  intro hret
  have hp := compact_exact_return_allowed_compact F e.val accepted ret hret
  exact accepted_image_not_compact F c hc e (hp.image (hc e).1)

theorem accepted_no_closed_valid_return [CompactSpace W]
    (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible})
    (accepted : Set W) (ret : W → P) (ha : IsClosed accepted)
    (hr : Continuous ret) (hv : ReturnValid F e.val accepted ret)
    (hcov : ReturnCovers F e.val accepted ret) : False :=
  accepted_no_compact_exact_return F c hc e accepted ret
    (closed_valid_compact_return F e.val accepted ret ha hr hv hcov)

/-- Same-family positive refutation; admissibility, full return, norm and
source coverage are exactly those occurring in the negative certificate. -/
theorem positive_witness_refutes_certificate (c : GhostCertificate F B)
    (e : Embedding) (he : e ∈ F.admissible)
    (accepted : Set W) (ret : W → P)
    (hret : CompactExactReturn F e accepted ret) : ¬ Accepted F c :=
  fun hc => accepted_no_compact_exact_return F c hc ⟨e,he⟩ accepted ret hret

/-- Empty-family acceptance is explicitly vacuous, not a physical negative. -/
theorem accepted_empty_family (c : GhostCertificate F B)
    (hempty : F.admissible = ∅) : Accepted F c := by
  intro e
  have he : e.val ∈ (∅ : Set Embedding) := hempty ▸ e.property
  exact False.elim he

def empty_family_certificate (hempty : F.admissible = ∅) : GhostCertificate F B where
  probe e := False.elim (show False from by simpa only [hempty, mem_empty_iff_false] using e.property)
  sequence e := False.elim (show False from by simpa only [hempty, mem_empty_iff_false] using e.property)
  ghost e := False.elim (show False from by simpa only [hempty, mem_empty_iff_false] using e.property)

/-- If the original rules admit exactly one payload, including zero, a real
compact lawful candidate exists. No artificial nonzero/strongness gate. -/
theorem singleton_allowed_positive_return (e : Embedding) (p : P)
    (hallowed : Allowed F e = {p}) :
    CompactExactReturn F e (Set.univ : Set Unit) (fun _ => p) := by
  refine ⟨isCompact_univ, continuous_const.continuousOn, ?_, ?_⟩
  · intro w hw
    rw [hallowed]
    exact mem_singleton p
  · intro x hx
    have hp : F.payload e x ∈ Allowed F e := ⟨x,hx,rfl⟩
    rw [hallowed] at hp
    exact ⟨(), mem_univ (), (mem_singleton_iff.mp hp).symm⟩

theorem zero_allowed_refutes_certificate (c : GhostCertificate F B)
    (e : Embedding) (he : e ∈ F.admissible)
    (hallowed : Allowed F e = {0}) : ¬ Accepted F c :=
  positive_witness_refutes_certificate F c e he Set.univ (fun _ : Unit => 0)
    (singleton_allowed_positive_return F e 0 hallowed)

/-- Compactness of a weak constant projection is compatible with an arbitrary
full allowed image; it is never promoted to full-payload coverage. -/
theorem constant_projection_compact (s : Set P) (b : B) :
    IsCompact ((fun _ : P => b) '' s) := by
  have hf : ((fun _ : P => b) '' s).Finite :=
    (finite_singleton b).subset (by rintro y ⟨x,hx,rfl⟩; exact mem_singleton b)
  exact hf.isCompact

/-! P3140 extension: INPUT-DEPENDENT full returns and joint closed validity.
Only a compact input subset is used; global parameter/input compactness is
neither assumed nor inferred from compactness of the witness factor. -/
section IndexedReturn
variable {X : Type*} [TopologicalSpace X]

def JointPool (K : Set X) (H : Set W) (V : Set (X × W)) : Set (X × W) :=
  (K ×ˢ H) ∩ V

theorem joint_pool_compact (K : Set X) (H : Set W) (V : Set (X × W))
    (hK : IsCompact K) (hH : IsCompact H) (hV : IsClosed V) :
    IsCompact (JointPool K H V) :=
  (hK.prod hH).inter_right hV

def IndexedReturnValid (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P) : Prop :=
  ∀ x ∈ K, ∀ w ∈ H, (x,w) ∈ V → ret x w ∈ Allowed F e

def IndexedReturnCovers (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P) : Prop :=
  ∀ s : F.Source e, F.sourceValid e s →
    ∃ x ∈ K, ∃ w ∈ H, (x,w) ∈ V ∧ ret x w = F.payload e s

theorem indexed_return_validity (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P)
    (hv : IndexedReturnValid F e K H V ret) :
    ReturnValid F e (JointPool K H V) (Function.uncurry ret) := by
  rintro ⟨x,w⟩ ⟨⟨hx,hw⟩,hvw⟩
  exact hv x hx w hw hvw

theorem indexed_return_coverage (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P)
    (hcov : IndexedReturnCovers F e K H V ret) :
    ReturnCovers F e (JointPool K H V) (Function.uncurry ret) := by
  intro s hs
  obtain ⟨x,hx,w,hw,hvw,hr⟩ := hcov s hs
  exact ⟨(x,w),⟨⟨hx,hw⟩,hvw⟩,hr⟩

/-- Generic lowering of the jointly closed, input-dependent return class.
Continuity is required only on the relevant joint valid pool. -/
theorem indexed_compact_lowering (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P)
    (hK : IsCompact K) (hH : IsCompact H) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (JointPool K H V))
    (hv : IndexedReturnValid F e K H V ret)
    (hcov : IndexedReturnCovers F e K H V ret) :
    CompactExactReturn F e (JointPool K H V) (Function.uncurry ret) :=
  ⟨joint_pool_compact K H V hK hH hV, hr,
    indexed_return_validity F e K H V ret hv,
    indexed_return_coverage F e K H V ret hcov⟩

/-- The original-source-to-input map and its compact-footprint coverage stay
explicit. Compactness of H does not supply either premise. -/
theorem routed_source_coverage (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P) (inputOf : F.Source e → X)
    (hinput : ∀ s, F.sourceValid e s → inputOf s ∈ K)
    (hreturn : ∀ s, F.sourceValid e s →
      ∃ w ∈ H, (inputOf s,w) ∈ V ∧ ret (inputOf s) w = F.payload e s) :
    IndexedReturnCovers F e K H V ret := by
  intro s hs
  obtain ⟨w,hw,hv,hr⟩ := hreturn s hs
  exact ⟨inputOf s,hinput s hs,w,hw,hv,hr⟩

/-- All-question parent/analytic return laws imply full source coverage by
the faithful dictionary. ONE witness returns every declared question; no
pointwise or finite-prefix choice is silently promoted to this premise. -/
theorem routed_coordinate_coverage (e : Embedding) (K : Set X) (H : Set W)
    (V : Set (X × W)) (ret : X → W → P) (inputOf : F.Source e → X)
    (hinput : ∀ s, F.sourceValid e s → inputOf s ∈ K)
    (hreturn : ∀ s, F.sourceValid e s →
      ∃ w ∈ H, (inputOf s,w) ∈ V ∧
        ∀ q : F.declared,
          quantumAt F (ret (inputOf s) w) q = quantumAt F (F.payload e s) q ∧
          geometryAt F (ret (inputOf s) w) q = geometryAt F (F.payload e s) q ∧
          analyticAt F (ret (inputOf s) w) q = analyticAt F (F.payload e s) q) :
    IndexedReturnCovers F e K H V ret := by
  apply routed_source_coverage F e K H V ret inputOf hinput
  intro s hs
  obtain ⟨w,hw,hv,hq⟩ := hreturn s hs
  refine ⟨w,hw,hv,(full_payload_eq_iff F _ _).mpr ?_⟩
  exact ⟨fun q => (hq q).1, fun q => (hq q).2.1, fun q => (hq q).2.2⟩

def InputFootprint (x : ℕ → X) (l : X) : Set X := insert l (range x)

theorem input_footprint_eq_range_union_limit (x : ℕ → X) (l : X) :
    InputFootprint x l = range x ∪ {l} := by
  ext z
  simp only [InputFootprint, mem_insert_iff, mem_union, mem_singleton_iff]
  exact or_comm

theorem input_footprint_sequence_mem (x : ℕ → X) (l : X) (n : ℕ) :
    x n ∈ InputFootprint x l :=
  Or.inr ⟨n,rfl⟩

theorem input_footprint_limit_mem (x : ℕ → X) (l : X) :
    l ∈ InputFootprint x l :=
  Or.inl rfl

/-- Actual Mathlib compactness of a convergent sequence plus its limit.
X is arbitrary topological: no CompactSpace X or T2Space X is assumed. -/
theorem input_footprint_compact (x : ℕ → X) (l : X)
    (hx : Tendsto x atTop (𝓝 l)) : IsCompact (InputFootprint x l) :=
  hx.isCompact_insert_range

theorem convergent_input_compact_lowering (e : Embedding) (x : ℕ → X) (l : X)
    (H : Set W) (V : Set (X × W)) (ret : X → W → P)
    (hx : Tendsto x atTop (𝓝 l)) (hH : IsCompact H) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (JointPool (InputFootprint x l) H V))
    (hv : IndexedReturnValid F e (InputFootprint x l) H V ret)
    (hcov : IndexedReturnCovers F e (InputFootprint x l) H V ret) :
    CompactExactReturn F e (JointPool (InputFootprint x l) H V)
      (Function.uncurry ret) :=
  indexed_compact_lowering F e (InputFootprint x l) H V ret
    (input_footprint_compact x l hx) hH hV hr hv hcov

/-- Original compact-witness-factor specialization. Return continuity may be
proved on the whole relevant product, then restricted to joint validity. -/
theorem compact_witness_convergent_lowering [CompactSpace W]
    (e : Embedding) (x : ℕ → X) (l : X)
    (V : Set (X × W)) (ret : X → W → P)
    (hx : Tendsto x atTop (𝓝 l)) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (InputFootprint x l ×ˢ Set.univ))
    (hv : IndexedReturnValid F e (InputFootprint x l) Set.univ V ret)
    (hcov : IndexedReturnCovers F e (InputFootprint x l) Set.univ V ret) :
    CompactExactReturn F e (JointPool (InputFootprint x l) Set.univ V)
      (Function.uncurry ret) :=
  convergent_input_compact_lowering F e x l Set.univ V ret hx isCompact_univ hV
    (hr.mono (fun _ hp => hp.1)) hv hcov

theorem accepted_no_indexed_return (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible})
    (K : Set X) (H : Set W) (V : Set (X × W)) (ret : X → W → P)
    (hK : IsCompact K) (hH : IsCompact H) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (JointPool K H V))
    (hv : IndexedReturnValid F e.val K H V ret)
    (hcov : IndexedReturnCovers F e.val K H V ret) : False :=
  accepted_no_compact_exact_return F c hc e (JointPool K H V) (Function.uncurry ret)
    (indexed_compact_lowering F e.val K H V ret hK hH hV hr hv hcov)

theorem accepted_no_convergent_input_return
    (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible})
    (x : ℕ → X) (l : X) (H : Set W) (V : Set (X × W)) (ret : X → W → P)
    (hx : Tendsto x atTop (𝓝 l)) (hH : IsCompact H) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (JointPool (InputFootprint x l) H V))
    (hv : IndexedReturnValid F e.val (InputFootprint x l) H V ret)
    (hcov : IndexedReturnCovers F e.val (InputFootprint x l) H V ret) : False :=
  accepted_no_compact_exact_return F c hc e
    (JointPool (InputFootprint x l) H V) (Function.uncurry ret)
    (convergent_input_compact_lowering F e.val x l H V ret hx hH hV hr hv hcov)

theorem accepted_no_compact_witness_convergent_return [CompactSpace W]
    (c : GhostCertificate F B) (hc : Accepted F c)
    (e : {e : Embedding // e ∈ F.admissible})
    (x : ℕ → X) (l : X) (V : Set (X × W)) (ret : X → W → P)
    (hx : Tendsto x atTop (𝓝 l)) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (InputFootprint x l ×ˢ Set.univ))
    (hv : IndexedReturnValid F e.val (InputFootprint x l) Set.univ V ret)
    (hcov : IndexedReturnCovers F e.val (InputFootprint x l) Set.univ V ret) : False :=
  accepted_no_compact_exact_return F c hc e
    (JointPool (InputFootprint x l) Set.univ V) (Function.uncurry ret)
    (compact_witness_convergent_lowering F e.val x l V ret hx hV hr hv hcov)

/-- A matching lawful input-dependent compact return refutes the SAME frozen
family certificate, through the proved joint-pool lowering. -/
theorem indexed_positive_refutes_certificate (c : GhostCertificate F B)
    (e : Embedding) (he : e ∈ F.admissible)
    (K : Set X) (H : Set W) (V : Set (X × W)) (ret : X → W → P)
    (hK : IsCompact K) (hH : IsCompact H) (hV : IsClosed V)
    (hr : ContinuousOn (Function.uncurry ret) (JointPool K H V))
    (hv : IndexedReturnValid F e K H V ret)
    (hcov : IndexedReturnCovers F e K H V ret) : ¬ Accepted F c :=
  positive_witness_refutes_certificate F c e he (JointPool K H V) (Function.uncurry ret)
    (indexed_compact_lowering F e K H V ret hK hH hV hr hv hcov)

end IndexedReturn

end FixedFamily
end SixBirdsQGGR.Continuum.C1Obstruction

#print axioms SixBirdsQGGR.Continuum.C1Obstruction.full_payload_eq_iff
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.return_image_eq_allowed
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.compact_exact_return_allowed_compact
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.closed_valid_compact_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_sequence_in_image
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_image_not_closed
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_image_not_compact
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_no_compact_exact_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_no_closed_valid_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.positive_witness_refutes_certificate
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_empty_family
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.singleton_allowed_positive_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.zero_allowed_refutes_certificate
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.constant_projection_compact

#print axioms SixBirdsQGGR.Continuum.C1Obstruction.joint_pool_compact
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.indexed_return_validity
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.indexed_return_coverage
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.indexed_compact_lowering
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.routed_source_coverage
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.routed_coordinate_coverage
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.input_footprint_eq_range_union_limit
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.input_footprint_sequence_mem
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.input_footprint_limit_mem
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.input_footprint_compact
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.convergent_input_compact_lowering
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.compact_witness_convergent_lowering
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_no_indexed_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_no_convergent_input_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.accepted_no_compact_witness_convergent_return
#print axioms SixBirdsQGGR.Continuum.C1Obstruction.indexed_positive_refutes_certificate
