import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.HermitianGPTSeparability
import SixBirdsQGGR.Mediation.NativeClassicalWire
import SixBirdsQGGR.Mediation.NativeGPTProcessApplication
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! SOURCE CANDIDATE ONLY, NOT COMPILED (P6088).
Concrete minimal-sector restriction and positive section in a supplied
simultaneous-diagonal basis. Arbitrary positive trace-preserving represented
maps, with invariant observable subspace, induce the accepted finite-GPT
Interaction. No coefficient-in-D assumption and no preservation of the
Schroedinger canonical section is used.

The dual-image condition below IS Heisenberg invariance, expressed using
all linear functionals on the abstract observable algebra. Its identification
with the concrete matrix algebra, and physical unitary/spectator transports,
are WRITTEN proofs in DERIVATION.md, not checked imports from this file.
-/
noncomputable section
open scoped Classical BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Mediation.FiniteAlgebraRestriction

universe u v w x
variable {M : Type u} {L : Type v} [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]
variable (label : M → L)

abbrev Fiber (a : L) := {m : M // label m = a}

def rank (a : L) : ℕ := Fintype.card (Fiber label a)

theorem rank_pos (hs : Function.Surjective label) (a : L) : 0 < rank label a := by
  obtain ⟨m, hm⟩ := hs a
  letI : Nonempty (Fiber label a) := ⟨⟨m, hm⟩⟩
  exact Fintype.card_pos

/-- Multiplicity is normalized with the actual represented sector rank. -/
def uniformWeight (m : M) : ℝ := (rank label (label m) : ℝ)⁻¹

theorem uniformWeight_nonnegative (m : M) : 0 ≤ uniformWeight label m :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem uniformWeight_sum (hs : Function.Surjective label) (a : L) :
    (∑ m : Fiber label a, uniformWeight label m.val) = 1 := by
  have hpos : (rank label a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (rank_pos label hs a))
  calc
    _ = ∑ _m : Fiber label a, (rank label a : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [uniformWeight, m.property]
    _ = (rank label a : ℝ) * (rank label a : ℝ)⁻¹ := by
      simp [rank, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hpos

section Coarse
variable {E : Type w} [AddCommGroup E] [Module ℝ E]

/-- Sum over a minimal spectral sector; not selection of one rank-one label. -/
def coarse : (M → E) →ₗ[ℝ] (L → E) where
  toFun f a := ∑ m : Fiber label a, f m.val
  map_add' f g := by ext a; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r f := by ext a; simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

def spread : (L → E) →ₗ[ℝ] (M → E) where
  toFun f m := uniformWeight label m • f (label m)
  map_add' f g := by ext m; exact smul_add _ _ _
  map_smul' r f := by
    ext m
    exact smul_comm (uniformWeight label m) r (f (label m))

theorem coarse_spread (hs : Function.Surjective label) (f : L → E) :
    coarse label (spread label f) = f := by
  ext a
  change (∑ m : Fiber label a, uniformWeight label m.val • f (label m.val)) = f a
  calc
    _ = ∑ m : Fiber label a, uniformWeight label m.val • f a := by
      apply Finset.sum_congr rfl
      intro m _
      rw [m.property]
    _ = (∑ m : Fiber label a, uniformWeight label m.val) • f a :=
      Finset.sum_smul.symm
    _ = f a := by rw [uniformWeight_sum label hs a, one_smul]

theorem sum_coarse (f : M → E) : (∑ a, coarse label f a) = ∑ m, f m :=
  Fintype.sum_fiberwise label f

theorem coarse_positive (C : PointedCone ℝ E) (f : M → E)
    (hf : ∀ m, f m ∈ C) : ∀ a, coarse label f a ∈ C := by
  intro a
  exact C.sum_mem (fun m _ => hf m.val)

theorem spread_positive (C : PointedCone ℝ E) (f : L → E)
    (hf : ∀ a, f a ∈ C) : ∀ m, spread label f m ∈ C := by
  intro m
  exact PointedCone.smul_mem C (uniformWeight_nonnegative label m) (hf (label m))

end Coarse

section ConcreteQuantum
variable {N : Type w} [Fintype N] [DecidableEq N]

/-- q_D in diagonal coordinates: actual sector partial traces, on ALL states. -/
def restrict : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] (L → NativeClassicalWire.Hermitian N) :=
  (coarse label).comp NativeClassicalWire.extract

/-- Canonical representative repeats each subnormalized laboratory state
with 1/rank. This is only a section of restriction, not the whole state space. -/
def sectionMap : (L → NativeClassicalWire.Hermitian N) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M) :=
  NativeClassicalWire.embed.comp (spread label)

theorem restrict_section (hs : Function.Surjective label) (f : L → NativeClassicalWire.Hermitian N) :
    restrict label (sectionMap label f) = f := by
  change coarse label (NativeClassicalWire.extract (NativeClassicalWire.embed (spread label f))) = f
  rw [NativeClassicalWire.extract_embed, coarse_spread label hs]

theorem restrict_positive (h : NativeClassicalWire.Hermitian (N × M))
    (hh : (NativeClassicalWire.matrix h).PosSemidef) :
    ∀ a, (NativeClassicalWire.matrix (restrict label h a)).PosSemidef := by
  intro a
  change (NativeClassicalWire.matrix (∑ m : Fiber label a, NativeClassicalWire.extract h m.val)).PosSemidef
  have he : NativeClassicalWire.matrix (∑ m : Fiber label a, NativeClassicalWire.extract h m.val) =
      ∑ m : Fiber label a, NativeClassicalWire.matrix (NativeClassicalWire.extract h m.val) := by
    exact map_sum HermitianGPTSeparability.matrix _ _
  rw [he]
  exact Matrix.posSemidef_sum _ (fun m _ => NativeClassicalWire.extract_positive h hh m.val)

theorem section_positive (f : L → NativeClassicalWire.Hermitian N)
    (hf : ∀ a, (NativeClassicalWire.matrix (f a)).PosSemidef) :
    (NativeClassicalWire.matrix (sectionMap label f)).PosSemidef := by
  apply (NativeClassicalWire.embed_positive_iff _).mpr
  intro m
  change (uniformWeight label m • NativeClassicalWire.matrix (f (label m))).PosSemidef
  exact (hf (label m)).smul (uniformWeight_nonnegative label m)

theorem restrict_discard (h : NativeClassicalWire.Hermitian (N × M)) :
    (∑ a, NativeClassicalWire.unit N (restrict label h a)) = NativeClassicalWire.unit (N × M) h := by
  change (∑ a, NativeClassicalWire.unit N (coarse label (NativeClassicalWire.extract h) a)) = _
  rw [← map_sum, sum_coarse, map_sum]
  exact NativeClassicalWire.sum_unit_extract h

theorem section_discard (hs : Function.Surjective label) (f : L → NativeClassicalWire.Hermitian N) :
    NativeClassicalWire.unit (N × M) (sectionMap label f) = ∑ a, NativeClassicalWire.unit N (f a) := by
  rw [← restrict_discard label (sectionMap label f), restrict_section label hs]

/-- The same physical reduced AB matrix is the sum of sector restrictions,
for every Hermitian matrix, including coherences and multiplicity states. -/
theorem actual_discard_dictionary (h : NativeClassicalWire.Hermitian (N × M)) :
    partialTraceRight (NativeClassicalWire.matrix h) = NativeClassicalWire.matrix (∑ a, restrict label h a) := by
  rw [show (∑ a, restrict label h a) = ∑ m, NativeClassicalWire.extract h m from
    sum_coarse label (NativeClassicalWire.extract h)]
  change partialTraceRight (NativeClassicalWire.matrix h) = HermitianGPTSeparability.matrix (∑ m, NativeClassicalWire.extract h m)
  rw [map_sum, NativeClassicalWire.partialTraceRight_blocks]
  rfl

/-- Actual scalar Born output for every classical effect, including all
hypercube coordinates; hidden multiplicity degrees never become effects. -/
theorem actual_effect_dictionary (e : L → ℝ) (h : NativeClassicalWire.Hermitian (N × M)) :
    NativeClassicalWire.nativeReadout (e ∘ label) (NativeClassicalWire.matrix h) =
      NativeClassicalWire.matrix (∑ a, e a • restrict label h a) := by
  rw [NativeClassicalWire.nativeReadout_blocks]
  change (∑ m, e (label m) • NativeClassicalWire.block (NativeClassicalWire.matrix h) m) =
    HermitianGPTSeparability.matrix (∑ a, e a • restrict label h a)
  rw [map_sum]
  simp only [map_smul]
  have hb (a : L) : HermitianGPTSeparability.matrix (restrict label h a) =
      ∑ m : Fiber label a, NativeClassicalWire.block (NativeClassicalWire.matrix h) m.val := by
    change HermitianGPTSeparability.matrix (∑ m : Fiber label a, NativeClassicalWire.extract h m.val) = _
    rw [map_sum]
    rfl
  simp_rw [hb]
  simp_rw [Finset.smul_sum]
  calc
    _ = ∑ a, ∑ m : Fiber label a, e (label m.val) • NativeClassicalWire.block (NativeClassicalWire.matrix h) m.val :=
      (sum_coarse label (fun m => e (label m) • NativeClassicalWire.block (NativeClassicalWire.matrix h) m)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro m _
      rw [m.property]

end ConcreteQuantum

/- The independent positive-retract law works for ALL positive physical
channels. Thus one need not assume/prove a Kraus classification merely to
cover every CP map. CP supplies positivity; no SEP fact is a primitive field. -/
section PositiveRetract
variable {P : Type w} {E : Type x} [AddCommGroup P] [Module ℝ P]
  [AddCommGroup E] [Module ℝ E]
variable (q : P →ₗ[ℝ] (L → E)) (s : (L → E) →ₗ[ℝ] P)

/-- The physical allowed-observable subspace is range(q*). Its invariance
under Phi* is ordinary Heisenberg algebra lawfulness, not a SEP/word law.
For concrete matrices q is restrict above and the full range is exactly
B(lab) tensor D under trace pairing; see DERIVATION.md §§3-4. -/
def ObservableInvariant (Phi : P →ₗ[ℝ] P) : Prop :=
  ∀ ell : (L → E) →ₗ[ℝ] ℝ, ∃ k : (L → E) →ₗ[ℝ] ℝ,
    (ell.comp q).comp Phi = k.comp q

def induced (Phi : P →ₗ[ℝ] P) : (L → E) →ₗ[ℝ] (L → E) :=
  q.comp (Phi.comp s)

/-- Full physical descent is DERIVED from invariant observables and q s=id.
It neither asserts Phi(s f)=s(L f) nor restricts the input to im(s). -/
theorem induced_return (hs : ∀ f, q (s f) = f) (Phi : P →ₗ[ℝ] P)
    (hPhi : ObservableInvariant q Phi) (h : P) :
    q (Phi h) = induced q s Phi (q h) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro ell
  obtain ⟨k, hk⟩ := hPhi ell
  have he1 := LinearMap.congr_fun hk h
  have he2 := LinearMap.congr_fun hk (s (q h))
  change ell (q (Phi h)) = k (q h) at he1
  change ell (q (Phi (s (q h)))) = k (q (s (q h))) at he2
  rw [hs] at he2
  rw [map_sub]
  exact sub_eq_zero.mpr (he1.trans he2.symm)

/-- Only independent physical positivity and total discard are used to
construct the accepted Interaction; Heisenberg invariance is needed for the
physical return, not for positivity of the induced operation. -/
def interaction (CP : PointedCone ℝ P) (CE : PointedCone ℝ E)
    (uP : P →ₗ[ℝ] ℝ) (uE : E →ₗ[ℝ] ℝ)
    (hq : ∀ h ∈ CP, ∀ a, q h a ∈ CE)
    (hs : ∀ f, (∀ a, f a ∈ CE) → s f ∈ CP)
    (hqd : ∀ h, (∑ a, uE (q h a)) = uP h)
    (hsd : ∀ f, uP (s f) = ∑ a, uE (f a))
    (Phi : P →ₗ[ℝ] P) (hp : ∀ h ∈ CP, Phi h ∈ CP)
    (ht : ∀ h, uP (Phi h) = uP h) : FiniteGPTMediation.Interaction CE uE L where
  operation := induced q s Phi
  positive := fun f hf => hq (Phi (s f)) (hp (s f) (hs f hf))
  discard_preserving := by
    intro f
    change (∑ a, uE (q (Phi (s f)) a)) = _
    rw [hqd, ht, hsd]

/-- Every output/input pair is retained, so permutations and stochastic
label changes are included without a diagonal-on-label assumption. -/
theorem branch_formula (CP : PointedCone ℝ P) (CE : PointedCone ℝ E)
    (uP : P →ₗ[ℝ] ℝ) (uE : E →ₗ[ℝ] ℝ)
    (hq : ∀ h ∈ CP, ∀ a, q h a ∈ CE)
    (hs : ∀ f, (∀ a, f a ∈ CE) → s f ∈ CP)
    (hqd : ∀ h, (∑ a, uE (q h a)) = uP h)
    (hsd : ∀ f, uP (s f) = ∑ a, uE (f a))
    (Phi : P →ₗ[ℝ] P) (hp : ∀ h ∈ CP, Phi h ∈ CP)
    (ht : ∀ h, uP (Phi h) = uP h) (b a : L) (z : E) :
    (interaction q s CP CE uP uE hq hs hqd hsd Phi hp ht).branch b a z =
      q (Phi (s (Pi.single a z))) b := rfl

end PositiveRetract

section ConcreteInteraction
variable {N : Type w} [Fintype N] [DecidableEq N]

def quantumInteraction (hs : Function.Surjective label)
    (Phi : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M))
    (hp : NativeClassicalWire.PreservesPositive Phi)
    (ht : ∀ h, NativeClassicalWire.unit (N × M) (Phi h) = NativeClassicalWire.unit (N × M) h) :
    FiniteGPTMediation.Interaction (HermitianGPTSeparability.system N).cone (NativeClassicalWire.unit N) L where
  operation := induced (restrict label) (sectionMap label) Phi
  positive := by
    intro f hf a
    apply (HermitianGPTSeparability.cone_iff_positive _).mpr
    exact restrict_positive label (Phi (sectionMap label f))
      (hp _ (section_positive label f (fun b => (HermitianGPTSeparability.cone_iff_positive _).mp (hf b)))) a
  discard_preserving := by
    intro f
    change (∑ a, NativeClassicalWire.unit N (restrict label (Phi (sectionMap label f)) a)) = _
    rw [restrict_discard, ht, section_discard label hs]

theorem quantumInteraction_return (hs : Function.Surjective label)
    (Phi : NativeClassicalWire.Hermitian (N × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (N × M))
    (hp : NativeClassicalWire.PreservesPositive Phi)
    (ht : ∀ h, NativeClassicalWire.unit (N × M) (Phi h) = NativeClassicalWire.unit (N × M) h)
    (hlaw : ObservableInvariant (restrict label) Phi) (h : NativeClassicalWire.Hermitian (N × M)) :
    restrict label (Phi h) = (quantumInteraction label hs Phi hp ht).operation (restrict label h) :=
  induced_return (restrict label) (sectionMap label) (restrict_section label hs) Phi hlaw h

end ConcreteInteraction

section WordReturn
variable {P : Type w} {E : Type x} {Code : Type*}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup E] [Module ℝ E]
variable (q : P →ₗ[ℝ] (L → E)) (s : (L → E) →ₗ[ℝ] P)

def physicalRun (Phi : Code → P →ₗ[ℝ] P) (word : List Code) (h : P) : P :=
  word.foldl (fun h c => Phi c h) h

def restrictionRun (Phi : Code → P →ₗ[ℝ] P) (word : List Code) (f : L → E) : L → E :=
  word.foldl (fun f c => induced q s (Phi c) f) f

theorem word_return (hs : ∀ f, q (s f) = f)
    (Phi : Code → P →ₗ[ℝ] P) (declared : Set Code)
    (hlaw : ∀ c ∈ declared, ObservableInvariant q (Phi c)) :
    ∀ (word : List Code), (∀ c ∈ word, c ∈ declared) → ∀ h,
      q (physicalRun Phi word h) = restrictionRun q s Phi word (q h) := by
  intro word
  induction word with
  | nil => intro _ h; rfl
  | cons c word ih =>
    intro hw h
    change q (physicalRun Phi word (Phi c h)) =
      restrictionRun q s Phi word (induced q s (Phi c) (q h))
    rw [ih (fun d hd => hw d (List.mem_cons_of_mem c hd)),
      induced_return q s hs (Phi c) (hlaw c (hw c (List.mem_cons_self ..))) h]

end WordReturn

section PhysicalLocality
open FixedMediatorWords

/-- Actual spectator placement, as an independently defined matrix map. -/
def reindexHermitian {J K : Type*} (e : K → J) :
    NativeClassicalWire.Hermitian J →ₗ[ℝ] NativeClassicalWire.Hermitian K where
  toFun h := ⟨(NativeClassicalWire.matrix h).submatrix e e, (NativeClassicalWire.matrix_hermitian h).submatrix e⟩
  map_add' h k := by apply Subtype.ext; rfl
  map_smul' r h := by apply Subtype.ext; rfl

def attachA (b : NativeClassicalWire.Hermitian Qubit) :
    NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M) :=
  (reindexHermitian agLayout).comp (HermitianGPTSeparability.product Qubit (Qubit × M) b)

def attachB (a : NativeClassicalWire.Hermitian Qubit) :
    NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M) :=
  (reindexHermitian bgLayout).comp (HermitianGPTSeparability.product Qubit (Qubit × M) a)

theorem restrict_attachA (b : NativeClassicalWire.Hermitian Qubit) (h : NativeClassicalWire.Hermitian (Qubit × M)) (a : L) :
    restrict label (attachA b h) a = HermitianGPTSeparability.product Qubit Qubit (restrict label h a) b := by
  have hb : ∀ m, NativeClassicalWire.extract (attachA b h) m = HermitianGPTSeparability.product Qubit Qubit (NativeClassicalWire.extract h m) b := by
    intro m
    apply Subtype.ext
    exact NativeGPTProcessApplication.block_attach_A (NativeClassicalWire.matrix b) (NativeClassicalWire.matrix h) m
  change (∑ m : Fiber label a, NativeClassicalWire.extract (attachA b h) m.val) = _
  simp_rw [hb]
  exact (map_sum ((HermitianGPTSeparability.product Qubit Qubit).flip b) _ _).symm

theorem restrict_attachB (a : NativeClassicalWire.Hermitian Qubit) (h : NativeClassicalWire.Hermitian (Qubit × M)) (b : L) :
    restrict label (attachB a h) b = HermitianGPTSeparability.product Qubit Qubit a (restrict label h b) := by
  have hb : ∀ m, NativeClassicalWire.extract (attachB a h) m = HermitianGPTSeparability.product Qubit Qubit a (NativeClassicalWire.extract h m) := by
    intro m
    apply Subtype.ext
    exact NativeGPTProcessApplication.block_attach_B (NativeClassicalWire.matrix a) (NativeClassicalWire.matrix h) m
  change (∑ m : Fiber label b, NativeClassicalWire.extract (attachB a h) m.val) = _
  simp_rw [hb]
  exact (map_sum (HermitianGPTSeparability.product Qubit Qubit a) _ _).symm

theorem section_attachA (f : L → NativeClassicalWire.Hermitian Qubit) (b : NativeClassicalWire.Hermitian Qubit) :
    sectionMap label (fun a => HermitianGPTSeparability.product Qubit Qubit (f a) b) =
      attachA b (sectionMap label f) := by
  apply Subtype.ext
  have hs : spread label (fun a => HermitianGPTSeparability.product Qubit Qubit (f a) b) =
      fun m => HermitianGPTSeparability.product Qubit Qubit (spread label f m) b := by
    funext m
    exact (LinearMap.map_smul ((HermitianGPTSeparability.product Qubit Qubit).flip b) _ _).symm
  change NativeClassicalWire.embedMatrix (fun m => NativeClassicalWire.matrix (spread label (fun a => HermitianGPTSeparability.product Qubit Qubit (f a) b) m)) = _
  rw [hs]
  exact NativeGPTProcessApplication.embed_product_A (spread label f) b

theorem section_attachB (a : NativeClassicalWire.Hermitian Qubit) (f : L → NativeClassicalWire.Hermitian Qubit) :
    sectionMap label (fun b => HermitianGPTSeparability.product Qubit Qubit a (f b)) =
      attachB a (sectionMap label f) := by
  apply Subtype.ext
  have hs : spread label (fun b => HermitianGPTSeparability.product Qubit Qubit a (f b)) =
      fun m => HermitianGPTSeparability.product Qubit Qubit a (spread label f m) := by
    funext m
    exact (map_smul (HermitianGPTSeparability.product Qubit Qubit a) _ _).symm
  change NativeClassicalWire.embedMatrix (fun m => NativeClassicalWire.matrix (spread label (fun b => HermitianGPTSeparability.product Qubit Qubit a (f b)) m)) = _
  rw [hs]
  exact NativeGPTProcessApplication.embed_product_B a (spread label f)

/-- Standard physical local-composite coherence, before any quotient or SEP
construction. This premise is satisfied by id tensor any linear local map;
for a full-matrix CP map it is its standard physical spectator extension. -/
def LocalA (Phi : NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Qubit × M))
    (Psi : NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)) : Prop :=
  ∀ b h, Psi (attachA b h) = attachA b (Phi h)

def LocalB (Phi : NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Qubit × M))
    (Psi : NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)) : Prop :=
  ∀ a h, Psi (attachB a h) = attachB a (Phi h)

/-- The finite-GPT spectator rule is earned from the ACTUAL physical local
extension and the concrete restriction/section tensor identities above. -/
def coreA (hs : Function.Surjective label)
    (Phi : NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Qubit × M))
    (Psi : NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M))
    (hp : NativeClassicalWire.PreservesPositive Phi)
    (ht : ∀ h, NativeClassicalWire.unit (Qubit × M) (Phi h) = NativeClassicalWire.unit (Qubit × M) h)
    (hloc : LocalA Phi Psi) :
    FiniteGPTMediation.GPTInteractionA (HermitianGPTSeparability.system Qubit).cone (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit) L where
  primitive := quantumInteraction label hs Phi hp ht
  jointOperation := induced (restrict label) (sectionMap label) Psi
  spectator_rule := by
    intro f b a
    change restrict label (Psi (sectionMap label (fun i => HermitianGPTSeparability.product Qubit Qubit (f i) b))) a = _
    rw [section_attachA, hloc, restrict_attachA]
    rfl

def coreB (hs : Function.Surjective label)
    (Phi : NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Qubit × M))
    (Psi : NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M))
    (hp : NativeClassicalWire.PreservesPositive Phi)
    (ht : ∀ h, NativeClassicalWire.unit (Qubit × M) (Phi h) = NativeClassicalWire.unit (Qubit × M) h)
    (hloc : LocalB Phi Psi) :
    FiniteGPTMediation.GPTInteractionB (HermitianGPTSeparability.system Qubit).cone (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit) L where
  primitive := quantumInteraction label hs Phi hp ht
  jointOperation := induced (restrict label) (sectionMap label) Psi
  spectator_rule := by
    intro a f b
    change restrict label (Psi (sectionMap label (fun i => HermitianGPTSeparability.product Qubit Qubit a (f i)))) b = _
    rw [section_attachB, hloc, restrict_attachB]
    rfl

end PhysicalLocality

section ArbitraryMediatorInput
variable {N : Type w} [Fintype N] [DecidableEq N]

/-- Every physical mediator density induces a simplex state, including
coherent states and arbitrary states inside repeated eigenspaces. -/
def mediatorState (sigma : Density M) : FiniteGPTMediation.ClassicalState L where
  weight a := ∑ m : Fiber label a, (sigma.matrix m.val m.val).re
  nonnegative a := Finset.sum_nonneg (fun m _ =>
    (Complex.nonneg_iff.mp (sigma.positive.diag_nonneg (i := m.val))).1)
  normalized := by
    change (∑ a, coarse label (fun m => (sigma.matrix m m).re) a) = 1
    rw [sum_coarse]
    have ht := congrArg Complex.re sigma.trace_one
    simpa only [Matrix.trace, Complex.re_sum, Complex.one_re] using ht

/-- The initial dictionary uses the SAME product density rho tensor sigma;
no canonical-section or diagonal-state replacement of sigma is made. -/
theorem independent_input_dictionary (rho : NativeClassicalWire.Hermitian N) (sigma : Density M) :
    restrict label (HermitianGPTSeparability.product N M rho (HermitianGPTSeparability.ofDensity sigma)) =
      fun a => (mediatorState label sigma).weight a • rho := by
  have hb : ∀ m, NativeClassicalWire.extract (HermitianGPTSeparability.product N M rho (HermitianGPTSeparability.ofDensity sigma)) m =
      (sigma.matrix m m).re • rho := by
    intro m
    apply Subtype.ext
    ext i j
    change NativeClassicalWire.matrix rho i j * sigma.matrix m m = ((sigma.matrix m m).re : ℂ) * NativeClassicalWire.matrix rho i j
    have hreal : ((sigma.matrix m m).re : ℂ) = sigma.matrix m m :=
      sigma.positive.isHermitian.coe_re_apply_self m
    rw [hreal]
    exact mul_comm _ _
  funext a
  change (∑ m : Fiber label a, NativeClassicalWire.extract (HermitianGPTSeparability.product N M rho (HermitianGPTSeparability.ofDensity sigma)) m.val) = _
  simp_rw [hb]
  exact Finset.sum_smul.symm

end ArbitraryMediatorInput


section SamePhysicalOutput
open FixedMediatorWords

/-- Independent primitive channel and physical locality laws. The invariant
field is a one-primitive Heisenberg law, never an output/SEP law. In concrete
use it is obtained by amplifying the local represented observable-algebra law
(WRITTEN proof, not yet mechanized by this candidate). -/
structure PhysicalA where
  localOperation : NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Qubit × M)
  jointOperation : NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)
  positive : NativeClassicalWire.PreservesPositive localOperation
  discard : ∀ h, NativeClassicalWire.unit (Qubit × M) (localOperation h) = NativeClassicalWire.unit (Qubit × M) h
  local_rule : LocalA localOperation jointOperation
  invariant : ObservableInvariant (restrict label) jointOperation

structure PhysicalB where
  localOperation : NativeClassicalWire.Hermitian (Qubit × M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Qubit × M)
  jointOperation : NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)
  positive : NativeClassicalWire.PreservesPositive localOperation
  discard : ∀ h, NativeClassicalWire.unit (Qubit × M) (localOperation h) = NativeClassicalWire.unit (Qubit × M) h
  local_rule : LocalB localOperation jointOperation
  invariant : ObservableInvariant (restrict label) jointOperation

inductive PhysicalLetter where
  | ag : PhysicalA label → PhysicalLetter
  | bg : PhysicalB label → PhysicalLetter

def letterCore (hs : Function.Surjective label) : PhysicalLetter label →
    FiniteGPTMediation.GPTLetter (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).cone
      (NativeClassicalWire.unit Qubit) (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit) L
  | .ag p => .ag (coreA label hs p.localOperation p.jointOperation p.positive p.discard p.local_rule)
  | .bg p => .bg (coreB label hs p.localOperation p.jointOperation p.positive p.discard p.local_rule)

def letterPhysical : PhysicalLetter label →
    NativeClassicalWire.Hermitian (Whole M) →ₗ[ℝ] NativeClassicalWire.Hermitian (Whole M)
  | .ag p => p.jointOperation
  | .bg p => p.jointOperation

theorem letter_return (hs : Function.Surjective label) (p : PhysicalLetter label)
    (h : NativeClassicalWire.Hermitian (Whole M)) :
    restrict label (letterPhysical label p h) =
      FiniteGPTMediation.actualStep (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).cone
        (NativeClassicalWire.unit Qubit) (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit)
        (letterCore label hs p) (restrict label h) := by
  cases p with
  | ag p =>
      exact induced_return (restrict label) (sectionMap label)
        (restrict_section label hs) p.jointOperation p.invariant h
  | bg p =>
      exact induced_return (restrict label) (sectionMap label)
        (restrict_section label hs) p.jointOperation p.invariant h

theorem physical_word_return (hs : Function.Surjective label) :
    ∀ (word : List (PhysicalLetter label)) (h : NativeClassicalWire.Hermitian (Whole M)),
      restrict label (physicalRun (letterPhysical label) word h) =
        FiniteGPTMediation.actualRun (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).cone
          (NativeClassicalWire.unit Qubit) (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit)
          (word.map (letterCore label hs)) (restrict label h) := by
  intro word
  induction word with
  | nil => intro h; rfl
  | cons p word ih =>
    intro h
    change restrict label (physicalRun (letterPhysical label) word (letterPhysical label p h)) = _
    rw [ih, letter_return label hs p h]
    rfl

theorem same_physical_discard (hs : Function.Surjective label)
    (word : List (PhysicalLetter label)) (rho : NativeClassicalWire.Hermitian Path) (sigma : Density M) :
    partialTraceRight (NativeClassicalWire.matrix
      (physicalRun (letterPhysical label) word (HermitianGPTSeparability.product Path M rho (HermitianGPTSeparability.ofDensity sigma)))) =
      NativeClassicalWire.matrix (∑ a, FiniteGPTMediation.actualRun (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).cone
        (NativeClassicalWire.unit Qubit) (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit)
        (word.map (letterCore label hs)) (fun b => (mediatorState label sigma).weight b • rho) a) := by
  rw [actual_discard_dictionary (N := Path) label, physical_word_return label hs, independent_input_dictionary label rho sigma]

/-- The accepted normalized GGS law returns to the SAME physical reduced
AB output; no canonical-state replacement, SEP-preserving primitive or final
return field has been assumed. Assumptions retained by PhysicalLetter are
one-primitive positivity/trace, standard locality and Heisenberg invariance. -/
theorem same_physical_separable (hs : Function.Surjective label)
    (word : List (PhysicalLetter label)) (rho : Density Path)
    (hrho : Classification.SeparableMatrix rho.matrix) (sigma : Density M) :
    Classification.SeparableMatrix
      (partialTraceRight (NativeClassicalWire.matrix (physicalRun (letterPhysical label) word
        (HermitianGPTSeparability.product Path M (HermitianGPTSeparability.ofDensity rho) (HermitianGPTSeparability.ofDensity sigma))))) := by
  have hconv : HermitianGPTSeparability.ofDensity rho ∈ convexHull ℝ
      (NormalizedGPTBridge.NormalizedProducts (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).cone
        (NativeClassicalWire.unit Qubit) (NativeClassicalWire.unit Qubit) (HermitianGPTSeparability.product Qubit Qubit)) := by
    change HermitianGPTSeparability.ofDensity rho ∈ convexHull ℝ
      (NormalizedGPTBridge.NormalizedProducts (HermitianGPTSeparability.system Qubit).cone
        (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).unit
        (HermitianGPTSeparability.system Qubit).unit (HermitianGPTSeparability.product Qubit Qubit))
    rw [← FiniteGPTOperationalDictionary.separability_dictionary
      (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.product Qubit Qubit)]
    exact (HermitianGPTSeparability.framework_separable_iff (HermitianGPTSeparability.ofDensity rho)).mpr hrho
  have hn := NormalizedGPTBridge.normalized_actual_word
    (HermitianGPTSeparability.system Qubit).cone (HermitianGPTSeparability.system Qubit).cone (NativeClassicalWire.unit Qubit) (NativeClassicalWire.unit Qubit)
    (HermitianGPTSeparability.product Qubit Qubit) (NativeClassicalWire.unit Path) (HermitianGPTSeparability.system Qubit).faithful (HermitianGPTSeparability.system Qubit).faithful
    (fun a b => HermitianGPTSeparability.product_mass a b) (word.map (letterCore label hs)) (HermitianGPTSeparability.ofDensity rho) hconv
    (mediatorState label sigma)
  rw [same_physical_discard label hs]
  apply (HermitianGPTSeparability.framework_separable_iff _).mp
  rw [FiniteGPTOperationalDictionary.separability_dictionary
    (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.system Qubit) (HermitianGPTSeparability.product Qubit Qubit)]
  exact hn.2

end SamePhysicalOutput
end SixBirdsQGGR.Mediation.FiniteAlgebraRestriction

end
