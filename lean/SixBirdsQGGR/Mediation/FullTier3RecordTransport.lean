import SixBirdsQGGR.Mediation.ArbitraryNativeBridge
import Mathlib.Logic.Equiv.Prod

/-! P2806 UNEXECUTED SOURCE. Physical finite-subset/complement readouts
and exact recovery/redundancy transport from a constructed SAME-M native
circuit. Fragment factorization, access, POVMs, metric, eligibility, time
conventions and future dynamics are declared model data. The circuit/table
return is derived from the independent constructive bridge/root laws.
Persistence is an explicitly separate external premise; no fixed-readout
to rotating/peripheral inference or full-D2/GPT claim is made. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.FullTier3RecordTransport
open FixedMediatorWords ProcessEmbedding

universe u v w z c
variable {M : Type u} [Fintype M] [DecidableEq M]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
variable {O : Type z} [Fintype O]

abbrev Fragment (F : K → Type w) (s : Finset K) := ∀ k : {k : K // k ∈ s}, F k
abbrev Complement (F : K → Type w) (s : Finset K) := ∀ k : {k : K // k ∉ s}, F k
abbrev Observations (F : K → Type w) := ∀ s : Finset K,
  Path → CMatrix (Fragment F s) (Fragment F s)
abbrev Loss (F : K → Type w) := ∀ s : Finset K,
  (Path → CMatrix (Fragment F s) (Fragment F s)) → ℝ

/-- Relabel the actual old M by the declared common fragment factorization,
then split precisely s from its complement. No register is adjoined. -/
def subsetLayout (e : M ≃ ∀ k, F k) (s : Finset K) :
    M ≃ Fragment F s × Complement F s :=
  e.trans (Equiv.piEquivPiSubtypeProd (fun k => k ∈ s) F)

theorem subsetLayout_apply (e : M ≃ ∀ k, F k) (s : Finset K) (m : M) :
    subsetLayout e s m=(fun k : {k : K // k ∈ s} => e m k.val,
      fun k : {k : K // k ∉ s} => e m k.val) := rfl

def subsetReadout (e : M ≃ ∀ k, F k) (s : Finset K)
    (access : KrausChannel (Fragment F s))
    (effect : O → CMatrix (Fragment F s) (Fragment F s))
    (legal : Classification.LegalPOVM effect) :
    FragmentReadout M (Fragment F s) (Complement F s) O where
  layout := subsetLayout e s
  count := access.count
  access := access.operator
  complete := access.complete
  effect := effect
  legal := legal

def readoutFamily (e : M ≃ ∀ k, F k)
    (access : ℕ → ∀ s : Finset K, KrausChannel (Fragment F s))
    (effect : ℕ → ∀ s : Finset K, O → CMatrix (Fragment F s) (Fragment F s))
    (legal : ∀ n s, Classification.LegalPOVM (effect n s)) (n : ℕ) (s : Finset K) :=
  subsetReadout e s (access n s) (effect n s) (legal n s)

abbrev Readouts (M : Type u) [Fintype M] [DecidableEq M] (F : K → Type w)
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)] (O : Type z) [Fintype O] :=
  ℕ → ∀ s : Finset K, FragmentReadout M (Fragment F s) (Complement F s) O

def accessMatrix {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (D : FragmentReadout M G H O) (S : CMatrix M M) : CMatrix G G :=
  krausMap D.access (D.fragmentMatrix S)

theorem accessMatrix_density {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (D : FragmentReadout M G H O) (tau : Density M) :
    accessMatrix D tau.matrix=(D.accessState tau).matrix := rfl

theorem probability_density {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (D : FragmentReadout M G H O) (tau : Density M) (o : O) :
    D.probability tau.matrix o=Classification.born (D.accessState tau) (D.effect o) := rfl

def observations (D : Readouts M F O) (future : ℕ → KrausChannel M)
    (states : Path → CMatrix M M) (n : ℕ) : Observations F :=
  fun s x => accessMatrix (D n s) (krausMap (future n).operator (states x))

def baselineObservations (D : Readouts M F O) (states : Path → CMatrix M M) : Observations F :=
  fun s x => accessMatrix (D 0 s) (states x)

def probabilityTable (D : Readouts M F O) (future : ℕ → KrausChannel M)
    (states : Path → CMatrix M M) (n : ℕ) (s : Finset K) (x : Path) (o : O) : ℝ :=
  (D n s).probability (krausMap (future n).operator (states x)) o

/-- An explicit classical-label risk functional; normalized nonnegative
prior and task interpretation are preregistered physical model premises. -/
def averageLabelError {G : Type*} [Fintype G] (prior : Path → ℝ) (label : Path → O)
    (effect : O → CMatrix G G) (states : Path → CMatrix G G) : ℝ :=
  ∑ x, prior x*(1-(Matrix.trace (effect (label x)*states x)).re)

def Recoverable (loss : Loss F) (obs : Observations F) (tolerance : ℝ) (s : Finset K) : Prop :=
  loss s (obs s) ≤ tolerance

/-- Eligible candidates are arbitrary nonempty subsets, NOT just singletons.
The selected packing contains mutually disjoint subsets with the same task. -/
def packingCandidates (eligible : Finset (Finset K)) (recovers : Finset K → Prop) :
    Finset (Finset (Finset K)) := by
  classical
  exact eligible.powerset.filter (fun packing =>
    (↑packing : Set (Finset K)).Pairwise (fun s t => Disjoint s t) ∧ ∀ s ∈ packing, s.Nonempty ∧ recovers s)

def redundancy (eligible : Finset (Finset K)) (recovers : Finset K → Prop) : ℕ :=
  (packingCandidates eligible recovers).sup (fun packing => packing.card)

theorem packingCandidates_nonempty (eligible : Finset (Finset K)) (recovers : Finset K → Prop) :
    (packingCandidates eligible recovers).Nonempty := by
  classical
  refine ⟨∅,?_⟩
  simp [packingCandidates]

theorem packing_card_le (eligible : Finset (Finset K)) (recovers : Finset K → Prop)
    (packing : Finset (Finset K)) (hp : packing ∈ packingCandidates eligible recovers) :
    packing.card ≤ redundancy eligible recovers := Finset.le_sup hp

theorem redundancy_attained (eligible : Finset (Finset K)) (recovers : Finset K → Prop) :
    ∃ packing ∈ packingCandidates eligible recovers, redundancy eligible recovers=packing.card :=
  Finset.exists_mem_eq_sup _ (packingCandidates_nonempty eligible recovers) _

theorem packingCandidates_congr (eligible : Finset (Finset K)) (p q : Finset K → Prop)
    (hpq : ∀ s ∈ eligible, p s ↔ q s) : packingCandidates eligible p=packingCandidates eligible q := by
  classical
  ext packing
  simp only [packingCandidates, Finset.mem_filter]
  constructor
  · rintro ⟨hsub,hpair,hgood⟩
    refine ⟨hsub,hpair,?_⟩
    intro s hs
    obtain ⟨hn,hp⟩ := hgood s hs
    exact ⟨hn,(hpq s ((Finset.mem_powerset.mp hsub) hs)).mp hp⟩
  · rintro ⟨hsub,hpair,hgood⟩
    refine ⟨hsub,hpair,?_⟩
    intro s hs
    obtain ⟨hn,hq⟩ := hgood s hs
    exact ⟨hn,(hpq s ((Finset.mem_powerset.mp hsub) hs)).mpr hq⟩

theorem redundancy_congr (eligible : Finset (Finset K)) (p q : Finset K → Prop)
    (hpq : ∀ s ∈ eligible, p s ↔ q s) : redundancy eligible p=redundancy eligible q := by
  unfold redundancy
  rw [packingCandidates_congr eligible p q hpq]

theorem observations_congr (D : Readouts M F O) (future : ℕ → KrausChannel M)
    (p q : Path → CMatrix M M) (hpq : ∀ x, p x=q x) :
    observations D future p=observations D future q := by
  funext n s x
  change accessMatrix (D n s) (krausMap (future n).operator (p x))=
    accessMatrix (D n s) (krausMap (future n).operator (q x))
  rw [hpq x]

def stage0Conditional (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (sigma : Density M) (x : Path) : Density M := sigma.encode (U x) (hU x)

def nativeBlocks {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (sigma : Density M) (x : Path) : CMatrix M M :=
  pathBlock (nativeState A schedule ((pathDensity x).tensor sigma)).matrix x

theorem native_observations {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M)
    (hc : ∀ x, nativeBlocks A schedule sigma x=(stage0Conditional U hU sigma x).matrix)
    (D : Readouts M F O) (future : ℕ → KrausChannel M) :
    observations D future (nativeBlocks A schedule sigma)=
      observations D future (fun x => (stage0Conditional U hU sigma x).matrix) :=
  observations_congr D future _ _ hc

theorem native_probability {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M)
    (hc : ∀ x, nativeBlocks A schedule sigma x=(stage0Conditional U hU sigma x).matrix)
    (D : Readouts M F O) (future : ℕ → KrausChannel M) (n : ℕ) (s : Finset K) (x : Path) (o : O) :
    probabilityTable D future (nativeBlocks A schedule sigma) n s x o=
      Classification.born ((D n s).accessState ((future n).apply (stage0Conditional U hU sigma x)))
        ((D n s).effect o) := by
  unfold probabilityTable
  rw [hc x]
  rfl

theorem native_redundancy {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M)
    (hc : ∀ x, nativeBlocks A schedule sigma x=(stage0Conditional U hU sigma x).matrix)
    (D : Readouts M F O) (future : ℕ → KrausChannel M) (loss : ℕ → Loss F)
    (eligible : Finset (Finset K)) (tolerance : ℝ) (n : ℕ) :
    redundancy eligible (Recoverable (loss n) (observations D future (nativeBlocks A schedule sigma) n) tolerance)=
      redundancy eligible (Recoverable (loss n)
        (observations D future (fun x => (stage0Conditional U hU sigma x).matrix) n) tolerance) := by
  rw [native_observations A schedule U hU sigma hc D future]

theorem native_recoverable {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M)
    (hc : ∀ x, nativeBlocks A schedule sigma x=(stage0Conditional U hU sigma x).matrix)
    (D : Readouts M F O) (future : ℕ → KrausChannel M) (loss : ℕ → Loss F)
    (tolerance : ℝ) (n : ℕ) (s : Finset K) :
    Recoverable (loss n) (observations D future (nativeBlocks A schedule sigma) n) tolerance s ↔
      Recoverable (loss n)
        (observations D future (fun x => (stage0Conditional U hU sigma x).matrix) n) tolerance s := by
  rw [native_observations A schedule U hU sigma hc D future]

/-- External time-frame/metric persistence, on independent states in a
declared domain. It is NOT inferred from Core.Persists or a fixed-point test. -/
def ScorePersists (D : Readouts M F O) (future : ℕ → KrausChannel M) (loss : ℕ → Loss F)
    (eligible : Finset (Finset K)) (domain : CMatrix M M → Prop) (times : Finset ℕ) : Prop :=
  ∀ n ∈ times, ∀ states : Path → CMatrix M M, (∀ x, domain (states x)) → ∀ s ∈ eligible,
    loss n s (observations D future states n s)=loss 0 s (baselineObservations D states s)

theorem external_redundancy_persistence (D : Readouts M F O) (future : ℕ → KrausChannel M)
    (loss : ℕ → Loss F) (eligible : Finset (Finset K)) (domain : CMatrix M M → Prop)
    (times : Finset ℕ) (hp : ScorePersists D future loss eligible domain times)
    (states : Path → CMatrix M M) (hin : ∀ x, domain (states x)) (tolerance : ℝ)
    (n : ℕ) (hn : n ∈ times) :
    redundancy eligible (Recoverable (loss n) (observations D future states n) tolerance)=
      redundancy eligible (Recoverable (loss 0) (baselineObservations D states) tolerance) := by
  apply redundancy_congr
  intro s hs
  change loss n s (observations D future states n s) ≤ tolerance ↔
    loss 0 s (baselineObservations D states s) ≤ tolerance
  rw [hp n hn states hin s hs]

/-- Accepted Persists gives only this FIXED readout/iterated-channel statement.
It supplies no rotating or full-state/metric-persistence conclusion. -/
theorem external_fixed_readout {Code : Type c} (A : NativeAlphabet Code M) (schedule : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M)
    (hc : ∀ x, nativeBlocks A schedule sigma x=(stage0Conditional U hU sigma x).matrix)
    {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (D : FragmentReadout M G H O) (future : KrausChannel M) (domain : CMatrix M M → Prop)
    (times : Finset ℕ) (hin : ∀ x, domain (stage0Conditional U hU sigma x).matrix)
    (hp : Persists D future domain times) (n : ℕ) (hn : n ∈ times) (x : Path) (o : O) :
    D.probability ((krausMap future.operator)^[n] (nativeBlocks A schedule sigma x)) o=
      D.probability (stage0Conditional U hU sigma x).matrix o := by
  rw [hc x]
  exact hp n hn _ (hin x) o

/-- Actual constructive witness; no circuit/table/conditional equality is an
input. The same S/schedule serves every preparation and every physical subset. -/
theorem exists_native_record_transport (hM : 2 ≤ Fintype.card M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (e : M ≃ ∀ k, F k)
    (access : ℕ → ∀ s : Finset K, KrausChannel (Fragment F s))
    (effect : ℕ → ∀ s : Finset K, O → CMatrix (Fragment F s) (Fragment F s))
    (legal : ∀ n s, Classification.LegalPOVM (effect n s))
    (future : ℕ → KrausChannel M) (loss : ℕ → Loss F)
    (eligible : Finset (Finset K)) (tolerance : ℝ) :
    ∃ (S : CMatrix M M) (hS : IsEncoding S),
      circuit (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS)
        (ArbitraryNativeBridge.finiteSchedule M)=ControlledSchur.controlled U ∧
      ∀ sigma : Density M,
        (∀ x, nativeBlocks (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS)
          (ArbitraryNativeBridge.finiteSchedule M) sigma x=(stage0Conditional U hU sigma x).matrix) ∧
        (observations (readoutFamily e access effect legal) future
          (nativeBlocks (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS)
            (ArbitraryNativeBridge.finiteSchedule M) sigma)=
          observations (readoutFamily e access effect legal) future
            (fun x => (stage0Conditional U hU sigma x).matrix)) ∧
        (∀ n s x o, probabilityTable (readoutFamily e access effect legal) future
          (nativeBlocks (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS)
            (ArbitraryNativeBridge.finiteSchedule M) sigma) n s x o=
          Classification.born ((readoutFamily e access effect legal n s).accessState
            ((future n).apply (stage0Conditional U hU sigma x))) (effect n s o)) ∧
        (∀ n, redundancy eligible (Recoverable (loss n)
          (observations (readoutFamily e access effect legal) future
            (nativeBlocks (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS)
              (ArbitraryNativeBridge.finiteSchedule M) sigma) n) tolerance)=
          redundancy eligible (Recoverable (loss n)
            (observations (readoutFamily e access effect legal) future
              (fun x => (stage0Conditional U hU sigma x).matrix) n) tolerance)) := by
  obtain ⟨S,hS,hSq⟩ := UnitarySquareRoot.exists_unitary_sqrt
    (ArbitraryBranchNativeSynthesis.residual U) (ArbitraryBranchNativeSynthesis.residual_valid U hU)
  have hb := ArbitraryNativeBridge.finiteBridge_dictionary hM
  have hc (sigma : Density M) (x : Path) :
      nativeBlocks (ArbitraryNativeBridge.finiteAlphabet hM U hU S hS)
        (ArbitraryNativeBridge.finiteSchedule M) sigma x=(stage0Conditional U hU sigma x).matrix :=
    ArbitraryNativeBridge.native_conditional_return _ _ hb U hU S hS hSq sigma x
  refine ⟨S,hS,?_,?_⟩
  · exact ArbitraryNativeBridge.circuit_dictionary _ _ hb U hU S hS hSq
  · intro sigma
    refine ⟨hc sigma,?_,?_,?_⟩
    · exact native_observations _ _ U hU sigma (hc sigma) _ future
    · exact native_probability _ _ U hU sigma (hc sigma) _ future
    · exact native_redundancy _ _ U hU sigma (hc sigma) _ future loss eligible tolerance

end SixBirdsQGGR.Mediation.FullTier3RecordTransport

#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.subsetLayout_apply
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.accessMatrix_density
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.probability_density
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.packingCandidates_nonempty
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.packing_card_le
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.redundancy_attained
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.packingCandidates_congr
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.redundancy_congr
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.native_observations
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.native_probability
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.native_redundancy
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.native_recoverable
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.external_redundancy_persistence
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.external_fixed_readout
#print axioms SixBirdsQGGR.Mediation.FullTier3RecordTransport.exists_native_record_transport
end
