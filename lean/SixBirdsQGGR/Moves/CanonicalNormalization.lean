import SixBirdsQGGR.Moves.NormalizedSourceCells
import SixBirdsQGGR.Moves.RawCanonicalIndexGeometry

/-!
P4397 SOURCE ONLY. Original T7.COVERAGE: actual complete grouping and chosen-mask
normalization across arbitrary canonical name changes and raw permutations.

The generic raw coefficient/bias identities are explicit premises, not assumed
normalizer laws. All normalizer returns are proved from actual definitions.
The final three returns discharge those premises for actual SERIES,
ZERO-COLUMN and INSEPARABLE schemas, composed with an arbitrary global affine.
The target mask is chosen DATA, not either source's nominal retained mask.
No runtime, whole-word enumeration or full COVERAGE conclusion is claimed.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.CanonicalNormalization
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves TemplateSizeCaps NormalizedSourceCells
open RawCanonicalIndexGeometry RawCanonicalTransport FreshAffineSchema FixedInverseTemplates FiniteTopologyKey

/-- Normalization of a name pair is essential after an arbitrary name bijection. -/
def pairMap (ρ : String ≃ String) (p : String × String) : String × String :=
  (min (ρ p.1) (ρ p.2),max (ρ p.1) (ρ p.2))

theorem pairMap_normalize (ρ : String ≃ String) (a b : String) :
    pairMap ρ (min a b,max a b) = pairMap ρ (a,b) := by
  rcases le_total a b with h | h
  · simp only [min_eq_left h,max_eq_right h]
  · simp only [min_eq_right h,max_eq_left h,pairMap,min_comm,max_comm]

theorem pairMap_inverse (ρ : String ≃ String) (p : String × String)
    (hp : p.1 ≤ p.2) : pairMap ρ.symm (pairMap ρ p) = p := by
  change pairMap ρ.symm (min (ρ p.1) (ρ p.2),max (ρ p.1) (ρ p.2)) = p
  rw [pairMap_normalize]
  simp only [pairMap,Equiv.symm_apply_apply,min_eq_left hp,max_eq_right hp]

theorem pairMap_injective_on (ρ : String ≃ String) {p s : String × String}
    (hp : p.1 ≤ p.2) (hs : s.1 ≤ s.2) (h : pairMap ρ p = pairMap ρ s) : p = s := by
  simpa only [pairMap_inverse ρ p hp,pairMap_inverse ρ s hs] using congrArg (pairMap ρ.symm) h

theorem key_canonical {r : ℕ} (f : Frame r) (p : String × String)
    (hp : p ∈ sourceKeys f) : p.1 ≤ p.2 := by
  obtain ⟨k,rfl⟩ := (key_complete f p).mp hp
  exact min_le_max

theorem geometry_key {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ) (k : Fin r) :
    q.key (e k) = pairMap ρ (f.key k) := by
  change (min (q.left (e k)) (q.right (e k)),max (q.left (e k)) (q.right (e k))) =
    pairMap ρ (min (f.left k) (f.right k),max (f.left k) (f.right k))
  rw [pairMap_normalize]
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · simp only [hl,hr,pairMap]
  · simp only [hl,hr,pairMap,min_comm,max_comm]

theorem key_member_forward {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (p : String × String) (hp : p ∈ sourceKeys f) : pairMap ρ p ∈ sourceKeys q := by
  obtain ⟨k,rfl⟩ := (key_complete f p).mp hp
  exact (key_complete q _).mpr ⟨e k,geometry_key H k⟩

/-- The inverse is valid on the complete actual key list, not arbitrary pairs. -/
def keyMembers {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ) :
    {p // p ∈ sourceKeys f} ≃ {p // p ∈ sourceKeys q} where
  toFun p := ⟨pairMap ρ p.val,key_member_forward H p.val p.property⟩
  invFun p := ⟨pairMap ρ.symm p.val,key_member_forward H.inverse p.val p.property⟩
  left_inv p := Subtype.ext (pairMap_inverse ρ p.val (key_canonical f p.val p.property))
  right_inv p := Subtype.ext (pairMap_inverse ρ.symm p.val (key_canonical q p.val p.property))

def keyPositions {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ) :
    Fin (sourceKeys f).length ≃ Fin (sourceKeys q).length :=
  (((keys_nodup f).getEquiv _).trans (keyMembers H)).trans ((keys_nodup q).getEquiv _).symm

theorem keyPositions_get {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (j : Fin (sourceKeys f).length) :
    (sourceKeys q).get (keyPositions H j) = pairMap ρ ((sourceKeys f).get j) := by
  exact congrArg Subtype.val (((keys_nodup q).getEquiv _).apply_symm_apply
    (keyMembers H (((keys_nodup f).getEquiv _) j)))

/-- Complete list correspondence, with the target's actual sorted order retained. -/
theorem sourceKeys_perm {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ) :
    ((sourceKeys f).map (pairMap ρ)).Perm (sourceKeys q) := by
  have hn : ((sourceKeys f).map (pairMap ρ)).Nodup :=
    (keys_nodup f).map_on (fun a ha b hb h =>
      pairMap_injective_on ρ (key_canonical f a ha) (key_canonical f b hb) h)
  apply (List.perm_ext_iff_of_nodup hn (keys_nodup q)).mpr
  intro p
  constructor
  · rintro hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    exact key_member_forward H s hs
  · intro hp
    refine List.mem_map.mpr ⟨pairMap ρ.symm p,key_member_forward H.inverse p hp,?_⟩
    exact pairMap_inverse ρ.symm p (key_canonical q p hp)

/-- Sorted-list equality uses the actual source comparator, not name-order invariance. -/
theorem sourceKeys_sort {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ) :
    ((sourceKeys f).map (pairMap ρ)).mergeSort GraphAcceptance.pairLe = sourceKeys q := by
  apply CollisionProof.pair_sort _ _ (sourceKeys_perm H)
  have hm : (sourceKeys q).map (fun p => (toLex p : MapCode)) =
      (((List.ofFn q.key).dedup).map (fun p => (toLex p : MapCode))).mergeSort (· ≤ ·) :=
    List.map_mergeSort (fun a _ b _ => CollisionProof.pairLe_reflect a b)
  apply List.pairwise_map.mp
  rw [hm]
  exact List.pairwise_mergeSort' (· ≤ ·) _

theorem key_test {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (k : Fin r) (j : Fin (sourceKeys f).length) :
    q.key (e k) = (sourceKeys q).get (keyPositions H j) ↔ f.key k = (sourceKeys f).get j := by
  rw [geometry_key H,keyPositions_get H]
  constructor
  · exact pairMap_injective_on ρ min_le_max
      (key_canonical f _ (List.get_mem _ _))
  · exact congrArg (pairMap ρ)

theorem noLoops_transport {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ) : NoLoops q ↔ NoLoops f := by
  constructor
  · intro hn k he
    rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact hn (e k) (by rw [hl,hr,he])
    · exact hn (e k) (by rw [hl,hr,he])
  · intro hn j
    obtain ⟨k,rfl⟩ := e.surjective j
    rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rw [hl,hr]
      exact fun he => hn k (ρ.injective he)
    · rw [hl,hr]
      exact fun he => hn k (ρ.injective he).symm

section Group
variable {N r t : ℕ} {f : Frame r} {q : Frame t}
  {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
  (A : Affine N r) (B : Affine N t)
  (hc : ∀ k l, B.coeff (e k) l = A.coeff k l)
  (hb : ∀ k, B.bias (e k) = A.bias k)

include hc hb

theorem raw_eval (x : Fin N → ℝ) (k : Fin r) : B.evalReal x (e k) = A.evalReal x k := by
  simp only [Affine.evalReal,Motzkin.rowValue,hc,hb]

omit hb in
theorem group_coeff (j : Fin (sourceKeys f).length) (l : Fin N) :
    (groupMap B q).coeff (keyPositions H j) l = (groupMap A f).coeff j l := by
  simp only [groupMap,grouped_coeff]
  rw [← e.sum_comp (fun k => if q.key k = (sourceKeys q).get (keyPositions H j)
    then B.coeff k l else 0)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [key_test H,hc]

omit hc in
theorem group_bias (j : Fin (sourceKeys f).length) :
    (groupMap B q).bias (keyPositions H j) = (groupMap A f).bias j := by
  simp only [groupMap,grouped_bias]
  rw [← e.sum_comp (fun k => if q.key k = (sourceKeys q).get (keyPositions H j)
    then B.bias k else 0)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [key_test H,hb]

theorem group_eval (x : Fin N → ℝ) (j : Fin (sourceKeys f).length) :
    (groupMap B q).evalReal x (keyPositions H j) = (groupMap A f).evalReal x j := by
  simp only [Affine.evalReal,Motzkin.rowValue,group_coeff H A B hc,group_bias H A B hb]

end Group

def chosenMask {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (mask : Fin (sourceKeys f).length → Bool) : Fin (sourceKeys q).length → Bool :=
  fun j => mask ((keyPositions H).symm j)

@[simp] theorem chosenMask_at {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (mask : Fin (sourceKeys f).length → Bool) (j : Fin (sourceKeys f).length) :
    chosenMask H mask (keyPositions H j) = mask j := by simp only [chosenMask,Equiv.symm_apply_apply]

/-- The empty output and all-false mask require no special cases or inhabitants. -/
def outputPositions {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (mask : Fin (sourceKeys f).length → Bool) :
    Fin (kept mask).length ≃ Fin (kept (chosenMask H mask)).length :=
  filteredPositions (keyPositions H) mask (chosenMask H mask) (chosenMask_at H mask)

theorem outputPositions_get {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (mask : Fin (sourceKeys f).length → Bool) (j : Fin (kept mask).length) :
    (kept (chosenMask H mask)).get (outputPositions H mask j) = keyPositions H ((kept mask).get j) :=
  filteredPositions_get (keyPositions H) mask (chosenMask H mask) (chosenMask_at H mask) j

theorem outputFrame_pair {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (mask : Fin (sourceKeys f).length → Bool) (j : Fin (kept mask).length) :
    ((outputFrame q (chosenMask H mask)).left (outputPositions H mask j),
      (outputFrame q (chosenMask H mask)).right (outputPositions H mask j)) =
    pairMap ρ ((outputFrame f mask).left j,(outputFrame f mask).right j) := by
  change (sourceKeys q).get ((kept (chosenMask H mask)).get (outputPositions H mask j)) =
    pairMap ρ ((sourceKeys f).get ((kept mask).get j))
  rw [outputPositions_get,keyPositions_get]

theorem outputFrame_geometry {r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (mask : Fin (sourceKeys f).length → Bool) :
    Geometry (outputFrame f mask) (outputFrame q (chosenMask H mask)) (outputPositions H mask) ρ := by
  intro j
  have hh := outputFrame_pair H mask j
  have hl := congrArg Prod.fst hh
  have hr := congrArg Prod.snd hh
  rcases minmax_pair ρ ((outputFrame f mask).left j) ((outputFrame f mask).right j) with hp | hp
  · left
    exact ⟨hl.trans hp.1,hr.trans hp.2⟩
  · right
    exact ⟨hl.trans hp.1,hr.trans hp.2⟩

section Normalize
variable {N r t : ℕ} {f : Frame r} {q : Frame t}
  {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
  (A : Affine N r) (B : Affine N t)
  (hc : ∀ k l, B.coeff (e k) l = A.coeff k l)
  (hb : ∀ k, B.bias (e k) = A.bias k)
  (mask : Fin (sourceKeys f).length → Bool)

include hc hb

theorem output_eval (x : Fin N → ℝ) (j : Fin (kept mask).length) :
    (outputMap B q (chosenMask H mask)).evalReal x (outputPositions H mask j) =
      (outputMap A f mask).evalReal x j := by
  simpa only [output_capacity,outputPositions_get H,groupMap,grouped_eval]
    using group_eval H A B hc hb x ((kept mask).get j)

/-- Equality of the actual complete normalized affine packages after output reindex. -/
theorem outputMap_eq : outputMap B q (chosenMask H mask) =
    CanonicalTopologyTransport.codomainReindex (outputPositions H mask) (outputMap A f mask) := by
  apply Affine.ext_of_evalReal
  intro x
  funext j
  obtain ⟨j,rfl⟩ := (outputPositions H mask).surjective j
  dsimp only [CanonicalTopologyTransport.codomainReindex]
  simpa only [Affine.evalReal,Equiv.symm_apply_apply]
    using output_eval H A B hc hb mask x j

theorem output_coeff (j : Fin (kept mask).length) (l : Fin N) :
    (outputMap B q (chosenMask H mask)).coeff (outputPositions H mask j) l =
      (outputMap A f mask).coeff j l := by
  rw [outputMap_eq H A B hc hb mask]
  dsimp only [CanonicalTopologyTransport.codomainReindex]
  simp only [Equiv.symm_apply_apply]

theorem output_bias (j : Fin (kept mask).length) :
    (outputMap B q (chosenMask H mask)).bias (outputPositions H mask j) =
      (outputMap A f mask).bias j := by
  rw [outputMap_eq H A B hc hb mask]
  dsimp only [CanonicalTopologyTransport.codomainReindex]
  simp only [Equiv.symm_apply_apply]

theorem signCell_transport (x : Fin N → ℝ) :
    Motzkin.RealSolution (signCell B q (chosenMask H mask)) x ↔
      Motzkin.RealSolution (signCell A f mask) x := by
  simp only [signCell,pullback_realSolution_iff,positiveBranch_iff]
  constructor
  · intro h j
    simpa only [chosenMask_at,group_eval H A B hc hb] using h (keyPositions H j)
  · intro h j
    obtain ⟨j,rfl⟩ := (keyPositions H).surjective j
    simpa only [chosenMask_at,group_eval H A B hc hb] using h j

theorem cell_transport (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell B q (chosenMask H mask)) x ↔
      Motzkin.RealSolution (cell A f mask) x := by
  simp only [cell,appendGate_iff,signCell_transport H A B hc hb mask,noLoops_transport H]

end Normalize

/-- Comparison predicate only. No theorem assumes this return as a premise. -/
def Returns {N r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (A : Affine N r) (B : Affine N t) : Prop :=
  ∀ mask : Fin (sourceKeys f).length → Bool,
    outputMap B q (chosenMask H mask) =
      CanonicalTopologyTransport.codomainReindex (outputPositions H mask) (outputMap A f mask) ∧
    Geometry (outputFrame f mask) (outputFrame q (chosenMask H mask)) (outputPositions H mask) ρ ∧
    ∀ x : Fin N → ℝ,
      (Motzkin.RealSolution (signCell B q (chosenMask H mask)) x ↔
        Motzkin.RealSolution (signCell A f mask) x) ∧
      (Motzkin.RealSolution (cell B q (chosenMask H mask)) x ↔
        Motzkin.RealSolution (cell A f mask) x)

theorem normalization_return {N r t : ℕ} {f : Frame r} {q : Frame t}
    {e : Fin r ≃ Fin t} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (A : Affine N r) (B : Affine N t)
    (hc : ∀ k l, B.coeff (e k) l = A.coeff k l)
    (hb : ∀ k, B.bias (e k) = A.bias k) : Returns H A B := by
  intro mask
  exact ⟨outputMap_eq H A B hc hb mask,outputFrame_geometry H mask,
    fun x => ⟨signCell_transport H A B hc hb mask x,cell_transport H A B hc hb mask x⟩⟩

/-! GLOBAL INPUT STAGE. The permutation acts on the full intermediate codomain;
the independent global x is never cast, permuted, specialized or reconstructed. -/
def inputStage {N n m : ℕ} (e : Fin n ≃ Fin m) (C : Affine N n) : Affine N m :=
  CanonicalTopologyTransport.codomainReindex e C

theorem inputStage_eval {N n m : ℕ} (e : Fin n ≃ Fin m) (C : Affine N n) (x : Fin N → ℝ) :
    (inputStage e C).evalReal x = vector e (C.evalReal x) := rfl

theorem comp_coeff {N n m r t : ℕ} (e : Fin n ≃ Fin m) (d : Fin r ≃ Fin t)
    (R : Affine n r) (T : Affine m t) (hc : ∀ j k, T.coeff (d j) (e k) = R.coeff j k)
    (C : Affine N n) (j : Fin r) (l : Fin N) :
    (T.comp (inputStage e C)).coeff (d j) l = (R.comp C).coeff j l := by
  dsimp only [Affine.comp]
  rw [← e.sum_comp (fun k => T.coeff (d j) k * (inputStage e C).coeff k l)]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [inputStage,CanonicalTopologyTransport.codomainReindex]
  simp only [hc,Equiv.symm_apply_apply]

theorem comp_bias {N n m r t : ℕ} (e : Fin n ≃ Fin m) (d : Fin r ≃ Fin t)
    (R : Affine n r) (T : Affine m t) (hc : ∀ j k, T.coeff (d j) (e k) = R.coeff j k)
    (hb : ∀ j, T.bias (d j) = R.bias j) (C : Affine N n) (j : Fin r) :
    (T.comp (inputStage e C)).bias (d j) = (R.comp C).bias j := by
  dsimp only [Affine.comp]
  simp only [Motzkin.rowValueQ,hb]
  congr 1
  rw [← e.sum_comp (fun k => T.coeff (d j) k * (inputStage e C).bias k)]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [inputStage,CanonicalTopologyTransport.codomainReindex]
  simp only [hc,Equiv.symm_apply_apply]

theorem composed_return {N n m r t : ℕ} {f : Frame r} {q : Frame t}
    (e : Fin n ≃ Fin m) (d : Fin r ≃ Fin t) (ρ : String ≃ String) (H : Geometry f q d ρ)
    (R : Affine n r) (T : Affine m t)
    (hc : ∀ j k, T.coeff (d j) (e k) = R.coeff j k)
    (hb : ∀ j, T.bias (d j) = R.bias j) (C : Affine N n) :
    Returns H (R.comp C) (T.comp (inputStage e C)) :=
  normalization_return H _ _ (comp_coeff e d R T hc C) (comp_bias e d R T hc hb C)

/-! ACTUAL SOURCE RETURNS. The fixed schema/permutations work for every mask
and every independent global real x, after arbitrary affine input stage C. -/
variable {g h : Data}

theorem series_normalizer_return {N : ℕ}
    (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (vg : GraphAcceptance.Valid g)
    (z : String) (a b : Occurrence g) (c : Bool)
    (hs : (Schema.series (g := g) z a b c).Selectors) (C : Affine N g.weighted_edges.length) :
    ∃ r : Bool, (targetSeries i z a b r c).Selectors ∧
      Returns (targetSeries_geometry i z a b r c hs)
        ((Schema.series (g := g) z a b c).rawMap.comp C)
        ((targetSeries i z a b r c).rawMap.comp (inputStage (sourceOccurrences i) C)) := by
  obtain ⟨r,hr⟩ := targetSeries_selectors i vg z a b c hs
  refine ⟨r,hr,?_⟩
  exact composed_return (sourceOccurrences i)
    (appendPositions (outsidePositions (representative_geometry i) z)) (nameEquiv i)
    (targetSeries_geometry i z a b r c hs) _ _
    (targetSeries_coeff i z a b r c) (targetSeries_bias i z a b r c) C

theorem zeroColumn_normalizer_return {N : ℕ}
    (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (a : Occurrence g) (z : String) (hs : (Schema.zeroColumn (g := g) a z).Selectors)
    (C : Affine N g.weighted_edges.length) :
    (targetZero i a z).Selectors ∧ Returns (targetZero_geometry i a z)
      ((Schema.zeroColumn (g := g) a z).rawMap.comp C)
      ((targetZero i a z).rawMap.comp (inputStage (sourceOccurrences i) C)) := by
  refine ⟨targetZero_selectors i ug a z hs,?_⟩
  exact composed_return (sourceOccurrences i) (zeroPositions i a z) (nameEquiv i)
    (targetZero_geometry i a z) _ _ (targetZero_coeff i a z) (targetZero_bias i a z) C

theorem inseparable_normalizer_return {N : ℕ}
    (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (u v z : String) (hs : (Schema.inseparable (g := g) u v z).Selectors)
    (C : Affine N g.weighted_edges.length) :
    (targetInseparable i u v z).Selectors ∧ Returns (targetInseparable_geometry i u v z)
      ((Schema.inseparable (g := g) u v z).rawMap.comp C)
      ((targetInseparable i u v z).rawMap.comp (inputStage (sourceOccurrences i) C)) := by
  refine ⟨targetInseparable_selectors i ug u v z hs,?_⟩
  exact composed_return (sourceOccurrences i) (inseparablePositions i u v z) (nameEquiv i)
    (targetInseparable_geometry i u v z) _ _
    (targetInseparable_coeff i u v z) (targetInseparable_bias i u v z) C

end SixBirdsQGGR.Moves.CanonicalNormalization
