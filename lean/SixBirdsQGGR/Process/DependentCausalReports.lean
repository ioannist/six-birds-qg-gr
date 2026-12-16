import SixBirdsQGGR.Process.QuantumFinalCompletion
import SixBirdsQGGR.Operational.HistoryInstrumentTrees
import SixBirdsQGGR.Operational.ExperimentCarrier
import SixBirdsQGGR.Foundation.Heisenberg

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.DependentReports
open Operational.History.Output
open Operational Operational.Controller LocalOperation

variable {X Y : Type*} {A : X → Type*} {B : Y → Type*}
  [∀ x, Fintype (A x)] [∀ y, Fintype (B y)]

/-- One global ordered device family. The first report has its original
setting-dependent type and sees only that party's setting. -/
structure ABKernel (X Y : Type*) (A : X → Type*) (B : Y → Type*)
    [∀ x, Fintype (A x)] [∀ y, Fintype (B y)] where
  first : (x : X) → A x → ℝ
  second : (x : X) → (y : Y) → A x → B y → ℝ
  first_nonnegative : ∀ x a, 0 ≤ first x a
  second_nonnegative : ∀ x y a b, 0 ≤ second x y a b
  first_normalized : ∀ x, ∑ a, first x a = 1
  second_normalized : ∀ x y a, ∑ b, second x y a b = 1

def ABKernel.joint (K : ABKernel X Y A B) (x : X) (y : Y) (a : A x) (b : B y) : ℝ :=
  K.first x a * K.second x y a b

theorem ABKernel.joint_nonnegative (K : ABKernel X Y A B) (x y a b) :
    0 ≤ K.joint x y a b := mul_nonneg (K.first_nonnegative x a) (K.second_nonnegative x y a b)

theorem ABKernel.joint_normalized (K : ABKernel X Y A B) (x y) :
    ∑ a, ∑ b, K.joint x y a b = 1 := by
  simp [ABKernel.joint,← Finset.mul_sum,K.second_normalized,K.first_normalized]

variable [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)]
  (ψ : Qubit → ℂ) (hψ : Normalized ψ)
  (M : (x : X) → A x → Choi) (N : (y : Y) → B y → Choi)
  (hpM : ∀ x a, (M x a).PosSemidef) (hpN : ∀ y b, (N y b).PosSemidef)
  (htM : ∀ x, ChoiTP (∑ a, M x a)) (htN : ∀ y, ChoiTP (∑ b, N y b))

def first (x : X) (a : A x) : ℝ := (bornLab (M x a) identityChoi (labAB ψ)).re

include hpM in
theorem first_nonnegative (x : X) (a : A x) : 0 ≤ first ψ M x a :=
  firstAB_nonnegative ψ (fun (_ : Unit) => M x) (fun _ a => hpM x a) () a

include hψ htM in
theorem first_normalized (x : X) : ∑ a, first ψ M x a = 1 :=
  firstAB_normalized ψ hψ (fun (_ : Unit) => M x) (fun _ => htM x) ()

include htN in
theorem first_marginal (x : X) (y : Y) (a : A x) :
    (∑ b, orderAB ψ (M x a) (N y b)) = first ψ M x a :=
  orderAB_marginal ψ (fun (_ : Unit) => M x) (fun (_ : Unit) => N y)
    (fun _ => htN y) () () a

/-- Conditional sampling is normalized even on impossible histories; no
padding, report equivalence, rejected run, or desired-return field is used. -/
def switchAB : ABKernel X Y A B where
  first := first ψ M
  second x y a := conditional (fun b => orderAB ψ (M x a) (N y b))
  first_nonnegative := first_nonnegative ψ M hpM
  second_nonnegative x y a := conditional_nonnegative _
    (fun b => bornLab_AB_nonnegative _ _ _ (hpM x a) (hpN y b))
  first_normalized := first_normalized ψ hψ M htM
  second_normalized _ _ _ := conditional_normalized _

include htN in
theorem switchAB_return (x y a b) :
    (switchAB ψ hψ M N hpM hpN htM).joint x y a b = orderAB ψ (M x a) (N y b) := by
  change first ψ M x a * conditional (fun b => orderAB ψ (M x a) (N y b)) b = _
  rw [← first_marginal ψ M N htN x y a]
  exact conditional_return _ (fun b => bornLab_AB_nonnegative _ _ _ (hpM x a) (hpN y b)) b

def switchBA : ABKernel Y X B A := switchAB ψ hψ N M hpN hpM htN

include htM in
theorem switchBA_return (x y a b) :
    (switchBA ψ hψ M N hpM hpN htN).joint y x b a = orderBA ψ (M x a) (N y b) := by
  rw [switchBA,switchAB_return ψ hψ N M hpN hpM htN htM,orderAB,orderBA,bornLab_BA_swap]

/-- One density after both emitted local reports, before any final setting,
word, tree, or continuation is supplied. -/
structure PreparedSampler (X Y : Type*) (A : X → Type*) (B : Y → Type*)
    [∀ x, Fintype (A x)] [∀ y, Fintype (B y)] where
  weight : ℝ
  nonnegative : 0 ≤ weight
  le_one : weight ≤ 1
  ab : ABKernel X Y A B
  ba : ABKernel Y X B A
  final : (x : X) → (y : Y) → A x → B y → Density Final

def PreparedSampler.branchMass (K : PreparedSampler X Y A B) (x : X) (y : Y) (a : A x) (b : B y) : ℝ :=
  K.weight * K.ab.joint x y a b + (1-K.weight) * K.ba.joint y x b a

def PreparedSampler.output (K : PreparedSampler X Y A B) (x : X) (y : Y) (a : A x) (b : B y) : CMatrix Final Final :=
  K.branchMass x y a b • (K.final x y a b).matrix

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.mass_nonnegative (K : PreparedSampler X Y A B) (x y a b) :
    0 ≤ K.branchMass x y a b :=
  add_nonneg (mul_nonneg K.nonnegative (K.ab.joint_nonnegative x y a b))
    (mul_nonneg (sub_nonneg.mpr K.le_one) (K.ba.joint_nonnegative y x b a))

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.mass_normalized (K : PreparedSampler X Y A B) (x y) :
    (∑ a, ∑ b, K.branchMass x y a b) = 1 := by
  simp only [PreparedSampler.branchMass,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [K.ab.joint_normalized]
  have hba : (∑ a, ∑ b, K.ba.joint y x b a) = 1 := by
    rw [Finset.sum_comm]
    exact K.ba.joint_normalized y x
  rw [hba]
  ring

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.output_positive (K : PreparedSampler X Y A B) (x y a b) :
    (K.output x y a b).PosSemidef :=
  (K.final x y a b).positive.smul (K.mass_nonnegative x y a b)

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.output_mass (K : PreparedSampler X Y A B) (x y a b) :
    CausalCompletion.mass (K.output x y a b) = K.branchMass x y a b := by
  simp [CausalCompletion.mass,PreparedSampler.output,Matrix.trace_smul,
    (K.final x y a b).trace_one,Complex.real_smul]

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.output_normalized (K : PreparedSampler X Y A B) (x y) :
    (∑ a, ∑ b, CausalCompletion.mass (K.output x y a b)) = 1 := by
  simp_rw [K.output_mass]
  exact K.mass_normalized x y

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.zero_output (K : PreparedSampler X Y A B) (x y a b)
    (hz : K.branchMass x y a b = 0) : K.output x y a b = 0 := by
  simp [PreparedSampler.output,hz]

def PreparedSampler.event (K : PreparedSampler X Y A B) (x : X) (y : Y) (a : A x) (b : B y)
    (E : Choi) : ℝ := (Matrix.trace (E * K.output x y a b)).re

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.event_marginal {F : Type*} [Fintype F]
    (K : PreparedSampler X Y A B) (E : F → Choi) (hE : ∑ f, E f = 1) (x y a b) :
    (∑ f, K.event x y a b (E f)) = K.branchMass x y a b := by
  simp only [PreparedSampler.event,← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,hE,Matrix.one_mul]
  exact K.output_mass x y a b

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.event_normalized {F : Type*} [Fintype F]
    (K : PreparedSampler X Y A B) (E : F → Choi) (hE : ∑ f, E f = 1) (x y) :
    (∑ a, ∑ b, ∑ f, K.event x y a b (E f)) = 1 := by
  simp_rw [K.event_marginal E hE]
  exact K.mass_normalized x y

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.event_nonnegative (K : PreparedSampler X Y A B) (x y a b)
    (E : Choi) (hE : E.PosSemidef) : 0 ≤ K.event x y a b E :=
  (Complex.nonneg_iff.mp (trace_psd_pairing E _ hE (K.output_positive x y a b))).1

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.tree_complete {F : Type*} [Fintype F]
    (K : PreparedSampler X Y A B) (T : InstrumentTrees.Protocol)
    (E : F → Choi) (hE : ∑ f, E f = 1) (x y) :
    (∑ a, ∑ b, ∑ l : InstrumentTrees.Leaves T, ∑ f,
      treeProbability T l (E f) (K.output x y a b)) = 1 := by
  simp_rw [tree_probability_sum T E hE]
  exact K.output_normalized x y

variable (ρ : Density Qubit)

def fallback : Density Final := Density.tensor (sectorDensity 0) (sectorDensity 0)

/-- A single dependent family for all tested instruments. Pointwise Unit
families only reuse the proved normalization algorithm; they are not chosen
from the final setting or a desired model equality. -/
def preparedSwitch : PreparedSampler X Y A B where
  weight := (ρ.matrix 0 0).re
  nonnegative := (control_weight_interval ρ).1
  le_one := (control_weight_interval ρ).2
  ab := switchAB ψ hψ M N hpM hpN htM
  ba := switchBA ψ hψ M N hpM hpN htN
  final x y a b := finalDensity ψ ρ (fun (_ : Unit) => M x) (fun (_ : Unit) => N y)
    (fun _ a => hpM x a) (fun _ b => hpN y b) fallback () () a b

theorem preparedSwitch_selector :
    (preparedSwitch ψ hψ M N hpM hpN htM htN ρ).weight = (ρ.matrix 0 0).re := rfl

theorem preparedSwitch_output (x y a b) :
    (preparedSwitch ψ hψ M N hpM hpN htM htN ρ).output x y a b =
      processOutput (M x a) (N y b) (switch ψ ρ.matrix) := by
  change ((ρ.matrix 0 0).re * (switchAB ψ hψ M N hpM hpN htM).joint x y a b +
    (1-(ρ.matrix 0 0).re) * (switchBA ψ hψ M N hpM hpN htN).joint y x b a) •
    (finalDensity ψ ρ (fun (_ : Unit) => M x) (fun (_ : Unit) => N y)
      (fun _ a => hpM x a) (fun _ b => hpN y b) fallback () () a b).matrix = _
  rw [switchAB_return ψ hψ M N hpM hpN htM htN,switchBA_return ψ hψ M N hpM hpN htM htN]
  rw [← finalOutput_mass ψ ρ (fun (_ : Unit) => M x) (fun (_ : Unit) => N y) () () a b]
  exact normalizedOutput_return _ _ fallback

theorem preparedSwitch_event (x y a b) (E : Choi) :
    (preparedSwitch ψ hψ M N hpM hpN htM htN ρ).event x y a b E =
      (bornFinal (M x a) (N y b) E (switch ψ ρ.matrix)).re := by
  rw [PreparedSampler.event,preparedSwitch_output,process_output_pairing]

theorem preparedSwitch_tree (x y a b) (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    treeLeaf T l ((preparedSwitch ψ hψ M N hpM hpN htM htN ρ).output x y a b) =
      processOutput (M x a) (N y b) (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
  rw [preparedSwitch_output,tree_leaf_return]

theorem preparedSwitch_word (x y a b) (u : List (KrausChannel Final)) :
    evolveWord ((preparedSwitch ψ hψ M N hpM hpN htM htN ρ).output x y a b) u =
      processOutput (M x a) (N y b) (Continuation.run (switch ψ ρ.matrix) u) := by
  rw [preparedSwitch_output,process_output_future]

theorem preparedSwitch_linear {J : Type*} [Fintype J] (x y a b)
    (L : CMatrix Final Final →ₗ[ℝ] CMatrix J J) :
    (preparedSwitch ψ hψ M N hpM hpN htM htN ρ).branchMass x y a b •
      L ((preparedSwitch ψ hψ M N hpM hpN htM htN ρ).final x y a b).matrix =
      L (processOutput (M x a) (N y b) (switch ψ ρ.matrix)) := by
  rw [← preparedSwitch_output ψ hψ M N hpM hpN htM htN ρ x y a b]
  exact (L.map_smul _ _).symm

/-- Every word length has an actual original report, without padding. -/
def zeroWordReport : (P : List TrustedLab.Symbol) → TrustedLab.Outcomes P
  | [] => ()
  | _ :: P => (0,zeroWordReport P)

instance wordReportsNonempty (P : List TrustedLab.Symbol) : Nonempty (TrustedLab.Outcomes P) := ⟨zeroWordReport P⟩

def wordSampler (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    PreparedSampler (List TrustedLab.Symbol) (List TrustedLab.Symbol) TrustedLab.Outcomes TrustedLab.Outcomes :=
  preparedSwitch ψ hψ TrustedLab.wordChoi TrustedLab.wordChoi
    TrustedLab.word_choi_positive TrustedLab.word_choi_positive
    TrustedLab.word_total_tp TrustedLab.word_total_tp ρ

theorem wordSampler_output (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) :
    (wordSampler ψ hψ ρ).output P Q w v =
      processOutput (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (switch ψ ρ.matrix) :=
  preparedSwitch_output ψ hψ TrustedLab.wordChoi TrustedLab.wordChoi
    TrustedLab.word_choi_positive TrustedLab.word_choi_positive
    TrustedLab.word_total_tp TrustedLab.word_total_tp ρ P Q w v

theorem wordSampler_native (p : Experiments.Preparation)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q) :
    (wordSampler p.target p.normalized p.control).output P Q w v =
      History.Output.word p.data p.target P Q w v := by
  rw [wordSampler_output]
  exact process_output_word p.data p.target P Q w v

def programChoi (P : Program Qubit Qubit) (a : Reports P) : Choi := (leaf P a).signature.val

theorem programChoi_positive (P : Program Qubit Qubit) (a : Reports P) :
    (programChoi P a).PosSemidef := (leaf P a).signature.property

theorem programChoi_total (P : Program Qubit Qubit) :
    (∑ a, programChoi P a) = (total P).signature.val := (forget_signature (leaf P)).symm

theorem programChoi_tp (P : Program Qubit Qubit) : ChoiTP (∑ a, programChoi P a) := by
  rw [programChoi_total]
  exact (complete_iff_tp _).mp (total_complete P)

/-- A complete channel from the nonempty qubit input cannot have no report.
This derives report inhabitation rather than adding a common-label premise. -/
theorem program_reports_nonempty (P : Program Qubit Qubit) : Nonempty (Reports P) := by
  classical
  by_contra hn
  letI : IsEmpty (Reports P) := not_nonempty_iff.mp hn
  have ht := programChoi_tp P 0 0
  simp at ht

instance programReportsNonempty (P : Program Qubit Qubit) : Nonempty (Reports P) := program_reports_nonempty P

def programSampler (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    PreparedSampler (Program Qubit Qubit) (Program Qubit Qubit) Reports Reports :=
  preparedSwitch ψ hψ programChoi programChoi programChoi_positive programChoi_positive
    programChoi_tp programChoi_tp ρ

theorem programSampler_output (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (P Q : Program Qubit Qubit) (a : Reports P) (b : Reports Q) :
    (programSampler ψ hψ ρ).output P Q a b =
      processOutput (leaf P a).signature.val (leaf Q b).signature.val (switch ψ ρ.matrix) :=
  preparedSwitch_output ψ hψ programChoi programChoi programChoi_positive programChoi_positive
    programChoi_tp programChoi_tp ρ P Q a b

/-- The original dependent public reports appear unchanged on both sides.
The full independent native output uses their selected compiled CP histories. -/
theorem programSampler_native (p : Experiments.Preparation)
    (P Q : Program Qubit Qubit) (a : Reports P) (b : Reports Q) :
    (programSampler p.target p.normalized p.control).output P Q a b =
      History.Output.family p.data p.target (leaf P a).operator (leaf Q b).operator := by
  rw [programSampler_output]
  exact process_output_family p.data p.target (leaf P a).operator (leaf Q b).operator


/-- Optional order record is sampled before either tested setting; its marginal
is independent even though the public report types vary with those settings. -/
def PreparedSampler.orderedMass (K : PreparedSampler X Y A B) (o : Bool)
    (x : X) (y : Y) (a : A x) (b : B y) : ℝ :=
  if o then K.weight * K.ab.joint x y a b else (1-K.weight) * K.ba.joint y x b a

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.erase_order (K : PreparedSampler X Y A B) (x y a b) :
    (∑ o : Bool, K.orderedMass o x y a b) = K.branchMass x y a b := by
  simp [PreparedSampler.orderedMass,PreparedSampler.branchMass]

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.order_true_marginal (K : PreparedSampler X Y A B) (x y) :
    (∑ a, ∑ b, K.orderedMass true x y a b) = K.weight := by
  simp only [PreparedSampler.orderedMass,ite_true,← Finset.mul_sum,K.ab.joint_normalized,mul_one]

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.order_false_marginal (K : PreparedSampler X Y A B) (x y) :
    (∑ a, ∑ b, K.orderedMass false x y a b) = 1-K.weight := by
  simp only [PreparedSampler.orderedMass,Bool.false_eq_true,ite_false,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [K.ba.joint_normalized,mul_one]

omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
theorem PreparedSampler.zero_event (K : PreparedSampler X Y A B) (x y a b)
    (hz : K.branchMass x y a b = 0) (E : Choi) : K.event x y a b E = 0 := by
  simp [PreparedSampler.event,K.zero_output x y a b hz]

/-- Direct chronological interpretation of an original selected program report,
without first constructing its compiled Kraus-history object. -/
def selectedAction : {I O : Type} → [Fintype I] → [Fintype O] → [DecidableEq I] → [DecidableEq O] →
    (P : Program I O) → Reports P → CMatrix I I → CMatrix O O
  | _,_,_,_,_,_, @Program.halt _ _ _ _ _ _ h _, _, X => h.output X
  | _,_,_,_,_,_, @Program.step _ J O _ fj fo _ dj dO _ h _ next, p, X =>
      @selectedAction J O fj fo dj dO (next p.1) p.2 ((h p.1).output X)

theorem selectedAction_return {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (P : Program I O) (a : Reports P) (X : CMatrix I I) :
    (leaf P a).output X = selectedAction P a X := by
  induction P with
  | halt h hc => rfl
  | step h hc next ih =>
    rcases a with ⟨a,l⟩
    rw [leaf_step,compose_output]
    exact ih a l _

theorem selectedAction_complete {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (P : Program I O) (X : CMatrix I I) :
    (∑ a : Reports P, selectedAction P a X) = evaluate P X := by
  simp_rw [← selectedAction_return]
  exact report_forget P X


omit [∀ x, Nonempty (A x)] [∀ y, Nonempty (B y)] in
/-- Even final report types may depend on their settings. The post-local
preparation is shared by all of them, and no final setting signals backwards. -/
theorem PreparedSampler.final_setting_independent {Z : Type*} {F : Z → Type*}
    [∀ z, Fintype (F z)] (K : PreparedSampler X Y A B)
    (E : (z : Z) → F z → Choi) (hE : ∀ z, ∑ f, E z f = 1)
    (x y a b) (z z' : Z) :
    (∑ f : F z, K.event x y a b (E z f)) =
      ∑ f : F z', K.event x y a b (E z' f) := by
  rw [K.event_marginal (E z) (hE z),K.event_marginal (E z') (hE z')]

/-- A concrete unequal-cardinality control: the empty original word has one
report while every singleton word has two. Both belong to one wordSampler. -/
theorem unequal_word_report_types (s : TrustedLab.Symbol) :
    Fintype.card (TrustedLab.Outcomes []) = 1 ∧
    Fintype.card (TrustedLab.Outcomes [s]) = 2 := by
  simp [TrustedLab.Outcomes]


theorem unequal_word_no_bijection (s : TrustedLab.Symbol) :
    ¬ Nonempty (TrustedLab.Outcomes [] ≃ TrustedLab.Outcomes [s]) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  rw [(unequal_word_report_types s).1,(unequal_word_report_types s).2] at h
  norm_num at h


include htN in
/-- On every live first report, the later probability needs only the selected
CP descriptors and the already retained first probability; summing the whole
later instrument is eliminated by its proved TP marginal. -/
theorem switchAB_second_live (x y a b) (hs : first ψ M x a ≠ 0) :
    (switchAB ψ hψ M N hpM hpN htM).second x y a b =
      orderAB ψ (M x a) (N y b) / first ψ M x a := by
  change conditional (fun b => orderAB ψ (M x a) (N y b)) b = _
  unfold conditional
  rw [first_marginal ψ M N htN x y a]
  simp [hs]

end SixBirdsQGGR.Process.CausalCompletion.DependentReports
