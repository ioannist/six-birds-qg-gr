import SixBirdsQGGR.Process.SectorMarginal

/-! The observation is the original scalar path response, not a represented
matrix definition. L0 supplies the return to the represented nominal source.
The nominal point/preparation is fixed independently of all local settings. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.SectorMarginal
open Process Experiments Experiments.Physical Experiments.Physical.Nominal

/-- The final target identity really is traced; this is the original
computational control effect, with no selected target report. -/
theorem traced_sector_effect (c : Qubit) :
    (1 : CMatrix Qubit Qubit) ⊗ₖ Wiring.readingEffect .sector c = sectorEffect c := by
  ext ⟨t,g⟩ ⟨u,h⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,Wiring.readingEffect,
    Wiring.readingCoefficient,sectorEffect,Matrix.diagonal_apply,Prod.mk.injEq]
  by_cases htu : t=u <;> by_cases hgc : g=c <;> by_cases hhc : h=c <;> simp_all [eq_comm]

/-- Actual native scalar event: all target outcomes are ignored by T=identity. -/
def event (n : Carrier) (M N : Choi) (c : Qubit) : ℂ :=
  Wiring.response (source n).data (source n).target M N 1 .sector c

/-- This is an established return through L0, not the definition of event. -/
theorem event_return (n : Carrier) (M N : Choi) (c : Qubit) :
    event n M N c = bornFinal M N (sectorEffect c) (Nominal.represent n).val := by
  rw [event,Wiring.response_born_return]
  rw [traced_sector_effect]
  change _ = bornFinal M N (sectorEffect c) (Physical.matrix n.val)
  rw [← source_matrix,Preparation.seed,Preparation.control_matrix]

/-- Any actual supplied preparation, fixed before the tested local slots,
returns its own native scalar event, independently of the quotient's source choice. -/
theorem event_prepare (p : Experiments.Preparation) (M N : Choi) (c : Qubit) :
    event (prepare p) M N c = Wiring.response p.data p.target M N 1 .sector c := by
  rw [event_return,Wiring.response_born_return,traced_sector_effect]
  change bornFinal M N (sectorEffect c) (Physical.matrix (prepared p)) = _
  rw [prepared_matrix,Preparation.seed,Preparation.control_matrix]

variable {A B : Type*} [Fintype A] [Fintype B]

def marginal (n : Carrier) (M : A → Choi) (N : B → Choi) (c : Qubit) : ℂ :=
  ∑ a, ∑ b, event n (M a) (N b) c

theorem marginal_representation (n : Carrier) (M : A → Choi) (N : B → Choi) (c : Qubit) :
    marginal n M N c = Process.SectorMarginal.mass M N (represent n).val c := by
  simp only [marginal,Process.SectorMarginal.mass,event_return]

/-- Arbitrary local nonselective TP totals leave the actual operational q_G
unchanged. No lab/target report is conditioned on, and boundary flags are kept. -/
theorem operational_marginal (n : Carrier) (M : A → Choi) (N : B → Choi)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (c : Qubit) :
    marginal n M N c = (geometry n c : ℂ) := by
  rw [marginal_representation]
  change Process.SectorMarginal.mass M N (Physical.matrix n.val) c = _
  rw [← source_matrix,Preparation.seed,
    Process.SectorMarginal.represented_marginal _ (source n).normalized _ M N hM hN]
  exact (geometry_source n c).symm

theorem event_nonnegative (n : Carrier) (M N : Choi)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (c : Qubit) :
    0 ≤ event n M N c :=
  Wiring.response_nonnegative _ (canonical_native_positive (source n).geometry) _
    M N hM hN 1 Matrix.PosSemidef.one .sector c

theorem cptp_operational_law (n : Carrier) (M : A → Choi) (N : B → Choi)
    (hMp : ∀ a, (M a).PosSemidef) (hNp : ∀ b, (N b).PosSemidef)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) :
    (∀ a b c, 0 ≤ event n (M a) (N b) c) ∧
    (∀ c, marginal n M N c = (geometry n c : ℂ)) ∧
    (∑ c : Qubit, marginal n M N c) = 1 := by
  refine ⟨fun a b c => event_nonnegative n _ _ (hMp a) (hNp b) c,
    operational_marginal n M N hM hN,?_⟩
  simp_rw [operational_marginal n M N hM hN]
  rw [← Complex.ofReal_sum,geometry_total]
  rfl

/-- One n is chosen before the entire tested setting family. -/
theorem fixed_preparation_settings {X Y : Type*} (n : Carrier)
    (M : X → A → Choi) (N : Y → B → Choi)
    (hM : ∀ x, ChoiTP (∑ a, M x a)) (hN : ∀ y, ChoiTP (∑ b, N y b)) :
    ∀ x y c, marginal n (M x) (N y) c = (geometry n c : ℂ) :=
  fun x y c => operational_marginal n (M x) (N y) (hM x) (hN y) c

theorem setting_independent {X Y : Type*} (n : Carrier)
    (M : X → A → Choi) (N : Y → B → Choi)
    (hM : ∀ x, ChoiTP (∑ a, M x a)) (hN : ∀ y, ChoiTP (∑ b, N y b))
    (x x' : X) (y y' : Y) (c : Qubit) :
    marginal n (M x) (N y) c = marginal n (M x') (N y') c := by
  rw [fixed_preparation_settings n M N hM hN, fixed_preparation_settings n M N hM hN]

theorem realize_all_sources (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit)
    (M : A → Choi) (N : B → Choi)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (c : Qubit) :
    marginal (realize ψ hψ ρ) M N c = ρ.matrix c c := by
  rw [operational_marginal _ M N hM hN,geometry_realize]

/-- The actual raw preparation, rather than a setting-dependent chosen
representative, satisfies the arbitrary instrument marginal law. -/
theorem prepared_marginal (p : Experiments.Preparation) (M : A → Choi) (N : B → Choi)
    (hM : ChoiTP (∑ a, M a)) (hN : ChoiTP (∑ b, N b)) (c : Qubit) :
    (∑ a, ∑ b, Wiring.response p.data p.target (M a) (N b) 1 .sector c) =
      p.control.matrix c c := by
  simp_rw [Wiring.response_born_return,traced_sector_effect,← p.control_matrix]
  exact Process.SectorMarginal.represented_marginal p.target p.normalized p.control M N hM hN c

theorem prepared_fixed_settings {X Y : Type*} (p : Experiments.Preparation)
    (M : X → A → Choi) (N : Y → B → Choi)
    (hM : ∀ x, ChoiTP (∑ a, M x a)) (hN : ∀ y, ChoiTP (∑ b, N y b)) :
    ∀ x y c, (∑ a, ∑ b, Wiring.response p.data p.target (M x a) (N y b) 1 .sector c) =
      p.control.matrix c c :=
  fun x y c => prepared_marginal p (M x) (N y) (hM x) (hN y) c

/-- The original declared fixed finite alphabet, every finite word and report,
with target traced, returns exactly the same operational parent. -/
theorem declared_word_marginal (n : Carrier) (P Q : List TrustedLab.Symbol) (c : Qubit) :
    (∑ w, ∑ v, protocol n P Q w v .discard 0 .sector c) = geometry n c :=
  native_sector_marginal n P Q c

/-- Actual derived arbitrary-program compiler bridge, retaining shared memory
and all public/hidden reports; normalization comes from primitive completeness. -/
theorem compiled_program_marginal {A B : LocalMemory.Alphabet}
    {i : Fin A.states} {j : Fin B.states} {γ : Type*} [Fintype γ]
    (n : Carrier) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ)) (c : Qubit) :
    (∑ l, ∑ m, Matrix.trace (ExportedFuture.physicalOutput
      (advance n.val flagTree (flagLeaf c)) T U l m σ.matrix)) = (geometry n c : ℂ) :=
  ExportedLanding.complete_program_sector_mass n c T U σ

theorem compiled_live_conditional_total {A B : LocalMemory.Alphabet}
    {i : Fin A.states} {j : Fin B.states} {γ : Type*} [Fintype γ]
    (n : Carrier) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ)) (c : Qubit) (hc : geometry n c ≠ 0) :
    (∑ l, ∑ m, Matrix.trace (ExportedLanding.conditionalOutput n c T U l m σ.matrix)) = 1 :=
  ExportedLanding.live_conditional_total n c hc T U σ

theorem compiled_absent_conditional {A B : LocalMemory.Alphabet}
    {i : Fin A.states} {j : Fin B.states} {γ : Type*} [Fintype γ]
    (n : Carrier) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ)) (c : Qubit) (hc : geometry n c = 0)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U) :
    ExportedLanding.conditionalOutput n c T U l m σ.matrix = 0 :=
  ExportedLanding.absent_conditional_output n c hc T U l m σ.matrix

end SixBirdsQGGR.Operational.History.SectorMarginal
