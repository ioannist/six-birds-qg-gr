import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll

/-! Population transport for the rank-three split-or-local alphabet. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

open HeadlineShadowGQFTExclusion HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Close
open HeadlineShadowGQuantumB2R3Finish HeadlineShadowGQuantumB2R3FinishAll
open HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

open private mediatorEntry_mul population_of_matrix_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private split_or_local_row_separation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private liftA_mem_swap_iff from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private split_or_local_disjoint from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private phase_component_not_matching from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private siteBlock liftA_mediatorEntry liftB_monomial_mediatorEntry
  B_monomial_sandwich_entry from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

omit [Nonempty B] in
/-- A permutation of mediator labels with unitary blocks only relabels the
compressed populations, regardless of the matter unitary in each block. -/
theorem compressedEffect_mul_mediator_monomial
    (ω : CMatrix Path Path) (L W : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (σ : Bus B ≃ Bus B) (U : Bus B → CMatrix Path Path)
    (hU : ∀ k, (U k)ᴴ * U k = 1)
    (hL : ∀ k i, mediatorEntry L k i = if k = σ i then U i else 0)
    (k : Bus B) :
    compressedEffect ω (L * W) (σ k) = compressedEffect ω W k := by
  have hBlock (i : Bus B) :
      mediatorEntry (L * W) (σ k) i = U k * mediatorEntry W k i := by
    rw [mediatorEntry_mul, Finset.sum_eq_single k]
    · simp [hL]
    · intro j _ hj
      simp [hL, σ.injective.ne hj.symm]
    · simp
  ext i j
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using
    (calc
      Matrix.trace (compressedEffect ω (L * W) (σ k) * Matrix.single j i 1)
          = Matrix.trace (compressedEffect ω W k * Matrix.single j i 1) := by
        rw [population_of_matrix_unit, population_of_matrix_unit, hBlock, hBlock,
          Matrix.conjTranspose_mul]
        let X := mediatorEntry W k j * ω * (mediatorEntry W k i)ᴴ
        change (U k * mediatorEntry W k j * ω *
          ((mediatorEntry W k i)ᴴ * (U k)ᴴ)).trace = X.trace
        have hAssoc : U k * mediatorEntry W k j * ω *
            ((mediatorEntry W k i)ᴴ * (U k)ᴴ) = U k * X * (U k)ᴴ := by
          simp only [X, Matrix.mul_assoc]
        rw [hAssoc, Matrix.trace_mul_comm (U k * X), ← Matrix.mul_assoc, hU, Matrix.one_mul])

/-- A mediator-preserving Alice mixer cannot be carried by a monomial Bob
gate onto an Alice splitting label. The Bob blocks may vary arbitrarily
with the mediator label. Conjugation transports the entire Alice gate
back into the Alice subgroup. -/
theorem r3_3B3_monomial_B_transport_ZNorm
    (ctx : QuantumContext B)
    (hClassA : ∀ g, localLiftA g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (σ : Bus B ≃ Bus B) (U V : Bus B → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hgForm : ∀ a k b i, g (a, k) (b, i) = if k = i then U i a b else 0)
    (hhForm : ∀ a k b i, h (a, k) (b, i) = if k = σ i then V i a b else 0)
    (u : Bus B) (hu : σ u ∈ r3SiteASplitSupport ctx) :
    IsZNorm2 (U u) := by
  let g' : SiteGate B := fun x y => if x.2 = y.2 then U (σ.symm y.2) x.1 y.1 else 0
  let F := localLiftB h
  have hBlock (i j : Bus B) :
      siteBlock g i j = if i = j then U j else 0 := by
    ext a b
    by_cases hij : i = j <;> simp [siteBlock, hgForm, hij]
  have hBlock' (i j : Bus B) :
      siteBlock g' (σ i) (σ j) = if i = j then U j else 0 := by
    ext a b
    by_cases hij : i = j
    · subst j; simp [siteBlock, g']
    · simp [siteBlock, g', hij, σ.injective.ne hij]
  have hConj : Fᴴ * localLiftA g' * F = localLiftA g := by
    ext ⟨p, i⟩ ⟨q, j⟩
    change mediatorEntry (Fᴴ * localLiftA g' * F) i j p q =
      mediatorEntry (localLiftA g) i j p q
    rw [B_monomial_sandwich_entry F _ σ V (liftB_monomial_mediatorEntry h σ V hhForm),
      liftA_mediatorEntry, liftA_mediatorEntry, hBlock, hBlock']
    by_cases hij : i = j
    · subst j
      simp only [if_true, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hV]
    · simp [hij]
  have hFr : F * Fᴴ = 1 := (ctx.hG_unit _ hh).2
  have hG' : localLiftA g' ∈ ctx.G := by
    have hEq : localLiftA g' = F * localLiftA g * Fᴴ := by
      rw [← hConj, ← Matrix.mul_assoc F (Fᴴ * localLiftA g') F,
        ← Matrix.mul_assoc F Fᴴ, hFr, Matrix.one_mul, Matrix.mul_assoc, hFr, Matrix.mul_one]
    rw [hEq]
    exact ctx.hG_mul _ (ctx.hG_mul _ hh _ hg) _ (ctx.hG_adj _ hh)
  exact r3_3B3_siteA_local_block_ZNorm_on_split_support ctx hClassA g' hG'
    (σ u) (σ u) hu (U u) (hU u) (by intro b k a; simp [g'])

private def sameObservedCoordinates (S T : Set (Bus B)) (x y : Whole (Bus B)) : Prop :=
  x.2 = y.2 ∧ (x.2 ∈ S → x.1.1 = y.1.1) ∧ (x.2 ∈ T → x.1.2 = y.1.2)

private def pullsBackCoordinates (S T : Set (Bus B))
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) : Prop :=
  ∀ ⦃r s i j⦄, sameObservedCoordinates S T r s → W r i ≠ 0 → W s j ≠ 0 →
    sameObservedCoordinates S T i j

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem sameObservedCoordinates_refl (S T : Set (Bus B)) (i : Whole (Bus B)) :
    sameObservedCoordinates S T i i :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

omit [DecidableEq B] [Nonempty B] in
private theorem pullsBackCoordinates_mul (S T : Set (Bus B))
    (V W : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (hV : pullsBackCoordinates S T V) (hW : pullsBackCoordinates S T W) :
    pullsBackCoordinates S T (V * W) := by
  intro r s i j hrs hi hj
  rw [Matrix.mul_apply] at hi hj
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact hW (hV hrs (left_ne_zero_of_mul ha) (left_ne_zero_of_mul hb))
    (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)

private theorem siteA_pullsBackCoordinates
    (ctx : QuantumContext B)
    (hClass : ∀ g, localLiftA g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (T : Set (Bus B)) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hT : ∀ ⦃a b i k⦄, g (a, k) (b, i) ≠ 0 → (i ∈ T ↔ k ∈ T)) :
    pullsBackCoordinates (r3SiteASplitSupport ctx) T (localLiftA g) := by
  obtain ⟨S, hS⟩ := hClass g hg
  have hgr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  rintro ⟨⟨a, b⟩, k⟩ ⟨⟨a', b'⟩, k'⟩ ⟨⟨c, d⟩, i⟩ ⟨⟨c', d'⟩, j⟩ ⟨hkk', hA, hB⟩ hi hj
  change k = k' at hkk'
  subst k'
  have hbd : b = d := by by_contra h; exact hi (by simp [localLiftA_apply, h])
  have hbd' : b' = d' := by by_contra h; exact hj (by simp [localLiftA_apply, h])
  have hi' : g (a, k) (c, i) ≠ 0 := by simpa [localLiftA_apply, hbd] using hi
  have hj' : g (a', k) (c', j) ≠ 0 := by simpa [localLiftA_apply, hbd'] using hj
  have hMem := r3_3B3_siteA_split_support_invariant ctx hClass g hg hi'
  have hLoc (hin : i ∉ S) :
      ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧
        (∀ d l e, g (d, l) (e, i) = if l = k then U d e else 0) ∧
        (∀ v, v ≠ i → ∀ d e, g (d, k) (e, v) = 0) := by
    obtain ⟨m, U, hUl, hUr, hBlock⟩ := hS.1 i hin
    have hkm : k = m := by by_contra h; exact hi' (by simp [hBlock, h])
    subst m
    exact ⟨U, hUl, hBlock, fun v hv d e => (r3_3B2_g_row_sat g hgr S hS).1
      i hin k U hUr hBlock d e v hv⟩
  have hij : i = j := by
    by_cases hiA : i ∈ r3SiteASplitSupport ctx
    · have haa' : a = a' := hA (hMem.mp hiA)
      subst a'
      by_contra h
      exact hj' (split_or_local_row_separation g hgr S hS k i j a c c' h hi')
    · have hin : i ∉ S := fun hs => hiA ⟨g, S, hg, hS, hs⟩
      obtain ⟨_, _, _, hRow⟩ := hLoc hin
      by_contra h
      exact hj' (hRow j (Ne.symm h) a' c')
  subst j
  refine ⟨rfl, ?_, fun h => hbd.symm.trans ((hB ((hT hi').mp h)).trans hbd')⟩
  intro hm
  have haa' : a = a' := hA (hMem.mp hm)
  subst a'
  by_cases hs : i ∈ S
  · obtain ⟨_, _, k₀, k₁, _, _, _, _, _, _, hne, _, _, _, _, _, h₀, h₁, _, _⟩ :=
      hS.2 i hs
    have hk₀ (hx : g (a, k) (0, i) ≠ 0) : k = k₀ := by
      by_contra hn
      exact hx (by rw [h₀, if_neg (fun he => hn he.2)])
    have hk₁ (hx : g (a, k) (1, i) ≠ 0) : k = k₁ := by
      by_contra hn
      exact hx (by rw [h₁, if_neg (fun he => hn he.2)])
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
    have hc' : c' = 0 ∨ c' = 1 := by fin_cases c' <;> decide
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · rfl
    · exact (hne ((hk₀ hi').symm.trans (hk₁ hj'))).elim
    · exact (hne ((hk₀ hj').symm.trans (hk₁ hi'))).elim
    · rfl
  · obtain ⟨U, hU, hBlock, _⟩ := hLoc hs
    have hZ := r3_3B3_siteA_local_block_ZNorm_on_split_support ctx hClass g hg i k hm U hU hBlock
    have h₁ : U a c ≠ 0 := by simpa [hBlock] using hi'
    have h₂ : U a c' ≠ 0 := by simpa [hBlock] using hj'
    by_contra hn
    rcases hZ with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · fin_cases a <;> fin_cases c <;> fin_cases c' <;>
        first | exact hn rfl | exact h₁ h00 | exact h₁ h11 | exact h₂ h00 | exact h₂ h11
    · fin_cases a <;> fin_cases c <;> fin_cases c' <;>
        first | exact hn rfl | exact h₁ h01 | exact h₁ h10 | exact h₂ h01 | exact h₂ h10

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem siteB_pullsBackCoordinates (S T : Set (Bus B)) (g : SiteGate B)
    (h : pullsBackCoordinates T S (localLiftA g)) :
    pullsBackCoordinates S T (localLiftB g) := by
  rintro ⟨⟨a, b⟩, k⟩ ⟨⟨a', b'⟩, k'⟩ ⟨⟨c, d⟩, i⟩ ⟨⟨c', d'⟩, j⟩ ⟨hkk', hA, hB⟩ hi hj
  have hSwap := h (r := ((b, a), k)) (s := ((b', a'), k'))
    (i := ((d, c), i)) (j := ((d', c'), j)) ⟨hkk', hB, hA⟩
    (by simpa [localLiftA_apply, localLiftB_apply] using hi)
    (by simpa [localLiftA_apply, localLiftB_apply] using hj)
  exact ⟨hSwap.1, hSwap.2.2, hSwap.2.1⟩

/-- With both cross-site partition invariances, split-or-local words at
arbitrary depth have diagonal populations. The induction retains a
computational qubit coordinate precisely on its own site's split support. -/
theorem r3_3B3_partition_preservation_diagonal_populations
    (ctx : QuantumContext B)
    (hClassA : ∀ g, localLiftA g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (hClassB : ∀ g, localLiftB g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hCrossA : ∀ g, LocalLetter.siteB g ∈ terminal →
      ∀ ⦃a b i k⦄, g (a, k) (b, i) ≠ 0 →
        (i ∈ r3SiteASplitSupport ctx ↔ k ∈ r3SiteASplitSupport ctx))
    (hCrossB : ∀ g, LocalLetter.siteA g ∈ terminal →
      ∀ ⦃a b i k⦄, g (a, k) (b, i) ≠ 0 →
        (i ∈ r3SiteASplitSupport ctx.swap ↔ k ∈ r3SiteASplitSupport ctx.swap)) :
    ∀ k i j, i ≠ j → compressedEffect ctx.ω.matrix (localCircuit terminal) k i j = 0 := by
  have hClassSwap (g : SiteGate B) (hg : localLiftA g ∈ ctx.swap.G) :=
    hClassB g ((liftA_mem_swap_iff ctx g).mp hg)
  let S := r3SiteASplitSupport ctx
  let T := r3SiteASplitSupport ctx.swap
  have hTrace : pullsBackCoordinates S T (localCircuit terminal) := by
    have hGate (l : LocalLetter B) (hl : l ∈ terminal) : pullsBackCoordinates S T l.toMatrix := by
      cases l with
      | siteA g => exact siteA_pullsBackCoordinates ctx hClassA T g (hLetters _ hl) (hCrossB g hl)
      | siteB g =>
        apply siteB_pullsBackCoordinates
        exact siteA_pullsBackCoordinates ctx.swap hClassSwap S g
          ((liftA_mem_swap_iff ctx g).mpr (hLetters _ hl)) (hCrossA g hl)
    clear hLetters hCrossA hCrossB
    induction terminal with
    | nil =>
      intro r s i j h hi hj
      change (1 : CMatrix (Whole (Bus B)) (Whole (Bus B))) r i ≠ 0 at hi
      change (1 : CMatrix (Whole (Bus B)) (Whole (Bus B))) s j ≠ 0 at hj
      have hri : r = i := by by_contra hn; exact hi (Matrix.one_apply_ne hn)
      have hsj : s = j := by by_contra hn; exact hj (Matrix.one_apply_ne hn)
      exact hri ▸ hsj ▸ h
    | cons l tail ih =>
      exact pullsBackCoordinates_mul S T _ _
        (ih (fun x hx => hGate x (List.mem_cons_of_mem _ hx)))
        (hGate l (List.mem_cons_self ..))
  let W := localCircuit terminal
  intro k i j hij
  have hProj : (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ) =
      Matrix.diagonal (fun r : Whole (Bus B) => (Pi.single k (1 : ℂ) : Bus B → ℂ) r.2) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_single, Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul]
  unfold compressedEffect
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [hProj, Matrix.mul_assoc, Matrix.mul_apply]
  suffices hz : ∑ r : Whole (Bus B), Wᴴ (q, i) r *
      (Matrix.diagonal (fun x : Whole (Bus B) => (Pi.single k (1 : ℂ) : Bus B → ℂ) x.2) * W) r (p, j) = 0 by
    rw [hz, mul_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  by_cases he : W r (q, i) = 0
  · simp [he]
  · have hf : W r (p, j) = 0 := by
      by_contra hh
      exact hij (hTrace (sameObservedCoordinates_refl S T r) he hh).1
    rw [hf, mul_zero, mul_zero]

private structure SiteRouting (active spectator : Path → Qubit)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) where
  destination : Qubit → Bus B → Bus B
  route : ∀ p q k i, W (p, k) (q, i) ≠ 0 →
    k = destination (active q) i ∧ spectator p = spectator q
  inputLabel : ∀ p q x y k i j, active p = active q →
    W (p, k) (x, i) ≠ 0 → W (q, k) (y, j) ≠ 0 → i = j
  onePartner : ∀ i, ∃ v, ∀ j, j ≠ i → j ≠ v → ∀ k p q x y,
    W (p, k) (x, i) ≠ 0 → W (q, k) (y, j) = 0

omit [Nonempty B] in
private theorem siteRouting_of_splitOrLocal (active spectator : Path → Qubit)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (g : SiteGate B)
    (hW : ∀ p q k i, W (p, k) (q, i) =
      if spectator p = spectator q then g (active p, k) (active q, i) else 0)
    (hgr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) :
    Nonempty (SiteRouting active spectator W) := by
  have hDest (a : Qubit) (i : Bus B) :
      ∃ k, ∀ b n, g (b, n) (a, i) ≠ 0 → n = k := by
    by_cases hi : i ∈ S
    · obtain ⟨_, _, k₀, k₁, _, _, _, _, _, _, _, _, _, _, _, _, h₀, h₁, _, _⟩ :=
        hS.2 i hi
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> decide
      rcases ha with rfl | rfl
      · exact ⟨k₀, fun b n he => by
          by_contra hn
          exact he (by rw [h₀, if_neg (fun hz => hn hz.2)])⟩
      · exact ⟨k₁, fun b n he => by
          by_contra hn
          exact he (by rw [h₁, if_neg (fun hz => hn hz.2)])⟩
    · obtain ⟨k, _, _, _, hg⟩ := hS.1 i hi
      exact ⟨k, fun b n he => by
        by_contra hn
        exact he (by rw [hg, if_neg hn])⟩
  choose f hf using hDest
  have hEntry {p q : Path} {k i : Bus B} (he : W (p, k) (q, i) ≠ 0) :
      spectator p = spectator q ∧ g (active p, k) (active q, i) ≠ 0 := by
    rw [hW] at he
    split at he
    · exact ⟨by assumption, he⟩
    · exact (he rfl).elim
  refine ⟨⟨f, fun p q k i he => ⟨hf _ _ _ _ (hEntry he).2, (hEntry he).1⟩, ?_, ?_⟩⟩
  · intro p q x y k i j hp hi hj
    by_contra hij
    have hz := split_or_local_row_separation g hgr S hS k i j (active p)
      (active x) (active y) hij (hEntry hi).2
    exact (hEntry hj).2 (hp ▸ hz)
  · intro i
    obtain ⟨v, hv⟩ := split_or_local_disjoint g hgr S hS i
    refine ⟨v, fun j hj hjv k p q x y hi => ?_⟩
    by_contra he
    rcases hv j hj hjv k with hz | hz
    · exact (hEntry hi).2 (hz _ _)
    · exact (hEntry he).2 (hz _ _)

private def pullback (W X : CMatrix (Whole (Bus B)) (Whole (Bus B))) :=
  Wᴴ * X * W

omit [DecidableEq B] [Nonempty B] in
private theorem pullback_mul (V W X : CMatrix (Whole (Bus B)) (Whole (Bus B))) :
    pullback (V * W) X = pullback W (pullback V X) := by
  simp only [pullback, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq B] [Nonempty B] in
private theorem pullback_nonzero
    {W X : CMatrix (Whole (Bus B)) (Whole (Bus B))} {i j : Whole (Bus B)}
    (h : pullback W X i j ≠ 0) :
    ∃ r s, W r i ≠ 0 ∧ X r s ≠ 0 ∧ W s j ≠ 0 := by
  rw [pullback, Matrix.mul_apply] at h
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hL := left_ne_zero_of_mul hs
  rw [Matrix.mul_apply] at hL
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
  exact ⟨r, s, star_ne_zero.mp (left_ne_zero_of_mul hr),
    right_ne_zero_of_mul hr, right_ne_zero_of_mul hs⟩

omit [Nonempty B] in
private theorem SiteRouting.pullback_diagonal {active spectator : Path → Qubit}
    {W : CMatrix (Whole (Bus B)) (Whole (Bus B))}
    (R : SiteRouting active spectator W) (hW : Wᴴ * W = 1) (f : Qubit → Bus B → ℂ) :
    pullback W (Matrix.diagonal fun p : Whole (Bus B) => f (spectator p.1) p.2) =
      Matrix.diagonal (fun p : Whole (Bus B) => f (spectator p.1) (R.destination (active p.1) p.2)) := by
  let F := Matrix.diagonal fun p : Whole (Bus B) => f (spectator p.1) p.2
  let G := Matrix.diagonal fun p : Whole (Bus B) =>
    f (spectator p.1) (R.destination (active p.1) p.2)
  have hInter : F * W = W * G := by
    ext ⟨p, k⟩ ⟨q, i⟩
    dsimp only [F, G]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : W (p, k) (q, i) = 0
    · simp [h]
    · obtain ⟨hDest, hSpec⟩ := R.route p q k i h
      rw [hDest, hSpec, mul_comm]
  change pullback W F = G
  rw [pullback, Matrix.mul_assoc, hInter, ← Matrix.mul_assoc, hW, Matrix.one_mul]

omit [DecidableEq B] [Nonempty B] in
private theorem SiteRouting.pullback_preserves_label {active spectator : Path → Qubit}
    {W X : CMatrix (Whole (Bus B)) (Whole (Bus B))}
    (R : SiteRouting active spectator W)
    (hX : ∀ r s, X r s ≠ 0 → r.2 = s.2 ∧ active r.1 = active s.1) :
    ∀ i j, pullback W X i j ≠ 0 → i.2 = j.2 := by
  rintro ⟨x, i⟩ ⟨y, j⟩ he
  obtain ⟨⟨p, k⟩, ⟨q, l⟩, hp, hX', hq⟩ := pullback_nonzero he
  obtain ⟨hkl, hpq⟩ := hX _ _ hX'
  change k = l at hkl
  subst l
  exact R.inputLabel p q x y k i j hpq hp hq

omit [Nonempty B] in
private theorem five_alternating_population_matching
    (active spectator : Path → Qubit)
    (W₁ W₂ W₃ W₄ W₅ : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (R₁ : SiteRouting active spectator W₁) (R₂ : SiteRouting spectator active W₂)
    (R₃ : SiteRouting active spectator W₃) (R₄ : SiteRouting spectator active W₄)
    (R₅ : SiteRouting active spectator W₅)
    (hW₄ : W₄ᴴ * W₄ = 1) (hW₅ : W₅ᴴ * W₅ = 1)
    (ω : CMatrix Path Path) (k : Bus B) :
    ∀ i, ∃ v, ∀ j, j ≠ i → j ≠ v →
      compressedEffect ω (W₅ * W₄ * W₃ * W₂ * W₁) k i j = 0 := by
  let f : Bus B → ℂ := Pi.single k 1
  let P := (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)
  have hP : P = Matrix.diagonal (fun p : Whole (Bus B) => f p.2) := by
    dsimp only [P]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_single, Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul, f]
  let F (a : Qubit) (l : Bus B) := f (R₅.destination a l)
  have h₅ : pullback W₅ P = Matrix.diagonal (fun p : Whole (Bus B) => F (active p.1) p.2) := by
    rw [hP]
    exact R₅.pullback_diagonal hW₅ (fun _ => f)
  let X₄ := Matrix.diagonal fun p : Whole (Bus B) =>
    F (active p.1) (R₄.destination (spectator p.1) p.2)
  have h₄ : pullback W₄ (pullback W₅ P) = X₄ := by
    rw [h₅]
    exact R₄.pullback_diagonal hW₄ F
  let X₃ := pullback W₃ X₄
  have h₃ : ∀ r s, X₃ r s ≠ 0 → r.2 = s.2 ∧ spectator r.1 = spectator s.1 := by
    intro r s he
    have hDiag (p q : Whole (Bus B)) (h : X₄ p q ≠ 0) : p = q := by
      by_contra hn
      exact h (Matrix.diagonal_apply_ne _ hn)
    have hLabels := R₃.pullback_preserves_label (fun p q h => by rw [hDiag p q h]; exact ⟨rfl, rfl⟩)
      r s he
    obtain ⟨p, q, hp, hX, hq⟩ := pullback_nonzero he
    have hpq := hDiag p q hX
    subst q
    exact ⟨hLabels, ((R₃.route _ _ _ _ hp).2).symm.trans (R₃.route _ _ _ _ hq).2⟩
  let X₂ := pullback W₂ X₃
  have h₂ : ∀ r s, X₂ r s ≠ 0 → r.2 = s.2 := R₂.pullback_preserves_label h₃
  intro i
  obtain ⟨v, hv⟩ := R₁.onePartner i
  refine ⟨v, fun j hji hjv => ?_⟩
  have hz (p q : Path) : pullback W₁ X₂ (q, i) (p, j) = 0 := by
    by_contra he
    obtain ⟨⟨r, l⟩, ⟨s, l'⟩, hr, hX, hs⟩ := pullback_nonzero he
    have hll' : l = l' := h₂ _ _ hX
    subst l'
    exact hs (hv j hji hjv l r s q p hr)
  unfold compressedEffect
  change (∑ p : Path, ∑ q : Path, ω p q *
    pullback (W₅ * W₄ * W₃ * W₂ * W₁) P (q, i) (p, j)) = 0
  simp only [pullback_mul, h₄]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  exact mul_eq_zero_of_right _ (hz p q)

private theorem five_alternating_no_terminal
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (active spectator : Path → Qubit)
    (W₁ W₂ W₃ W₄ W₅ : CMatrix (Whole (Bus B)) (Whole (Bus B)))
    (R₁ : SiteRouting active spectator W₁) (R₂ : SiteRouting spectator active W₂)
    (R₃ : SiteRouting active spectator W₃) (R₄ : SiteRouting spectator active W₄)
    (R₅ : SiteRouting active spectator W₅)
    (hW₄ : W₄ ∈ ctx.G) (hW₅ : W₅ ∈ ctx.G)
    (hTerm : W₅ * W₄ * W₃ * W₂ * W₁ = ctx.T) : False := by
  obtain ⟨k, i, j, hij, hPop⟩ :=
    r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
  have hMatching := five_alternating_population_matching active spectator
    W₁ W₂ W₃ W₄ W₅ R₁ R₂ R₃ R₄ R₅
    (ctx.hG_unit _ hW₄).1 (ctx.hG_unit _ hW₅).1 ctx.ω.matrix k
  rw [hTerm] at hMatching
  obtain ⟨d, t, hPopForm⟩ :=
    compressedEffect_in_L_real ctx H hH hDiag hNe hKern ctx.T ctx.hT_mem k
  have hCoeff (x y : Bus B) (hxy : x ≠ y) :
      compressedEffect ctx.ω.matrix ctx.T k x y = (t : ℂ) * H x y := by
    simpa only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, zero_add,
      Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hPopForm x) y
  have ht : (t : ℂ) ≠ 0 := fun ht => hPop (by rw [hCoeff i j hij, ht, zero_mul])
  apply phase_component_not_matching H hH hDiag c₀ hCard
  intro x _
  obtain ⟨y, hy⟩ := hMatching x
  refine ⟨y, fun z hzx hzy => ?_⟩
  have hz := hy z hzx hzy
  rw [hCoeff x z hzx.symm] at hz
  have hZero := (mul_eq_zero.mp hz).resolve_left ht
  simpa only [Matrix.conjTranspose_apply, hZero, star_zero] using
    congrFun (congrFun hH.eq z) x |>.symm

/-- A strict terminal with a phase component of size at least three has
no split-or-local factorization with five alternating site runs. This
accepts non-monomial qubit blocks and uses the terminal kernel itself. -/
theorem r3_3B3_five_alternating_no_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (startsOnA : Bool) (g₁ g₂ g₃ g₄ g₅ : SiteGate B)
    (hLegal : Is3B3LegalWord ctx
      [if startsOnA then .siteA g₁ else .siteB g₁,
       if startsOnA then .siteB g₂ else .siteA g₂,
       if startsOnA then .siteA g₃ else .siteB g₃,
       if startsOnA then .siteB g₄ else .siteA g₄,
       if startsOnA then .siteA g₅ else .siteB g₅])
    (hTerm : localCircuit
      [if startsOnA then .siteA g₁ else .siteB g₁,
       if startsOnA then .siteB g₂ else .siteA g₂,
       if startsOnA then .siteA g₃ else .siteB g₃,
       if startsOnA then .siteB g₄ else .siteA g₄,
       if startsOnA then .siteA g₅ else .siteB g₅] = ctx.T) : False := by
  have routeA (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
      (hs : ∃ S, IsR3SplitOrLocal g S) : Nonempty (SiteRouting Prod.fst Prod.snd (localLiftA g)) := by
    obtain ⟨S, hS⟩ := hs
    exact siteRouting_of_splitOrLocal _ _ _ g
      (fun ⟨a, b⟩ ⟨c, d⟩ k i => localLiftA_apply g a b c d k i)
      (mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)) S hS
  have routeB (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
      (hs : ∃ S, IsR3SplitOrLocal g S) : Nonempty (SiteRouting Prod.snd Prod.fst (localLiftB g)) := by
    obtain ⟨S, hS⟩ := hs
    have hg' := (liftA_mem_swap_iff ctx g).mpr hg
    exact siteRouting_of_splitOrLocal _ _ _ g
      (fun ⟨a, b⟩ ⟨c, d⟩ k i => localLiftB_apply g a b c d k i)
      (mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.swap.hG_unit _ hg').1)) S hS
  cases startsOnA
  · simp only [Bool.false_eq_true, if_false] at hLegal hTerm
    have h₁ := hLegal.1 (.siteB g₁) (by simp)
    have h₂ := hLegal.1 (.siteA g₂) (by simp)
    have h₃ := hLegal.1 (.siteB g₃) (by simp)
    have h₄ := hLegal.1 (.siteA g₄) (by simp)
    have h₅ := hLegal.1 (.siteB g₅) (by simp)
    obtain ⟨R₁⟩ := routeB g₁ h₁ (hLegal.2.2 _ (by simp))
    obtain ⟨R₂⟩ := routeA g₂ h₂ (hLegal.2.1 _ (by simp))
    obtain ⟨R₃⟩ := routeB g₃ h₃ (hLegal.2.2 _ (by simp))
    obtain ⟨R₄⟩ := routeA g₄ h₄ (hLegal.2.1 _ (by simp))
    obtain ⟨R₅⟩ := routeB g₅ h₅ (hLegal.2.2 _ (by simp))
    exact five_alternating_no_terminal ctx H hH hDiag hNe hKern c₀ hCard
      _ _ _ _ _ _ _ R₁ R₂ R₃ R₄ R₅ h₄ h₅
      (by simpa [localCircuit, LocalLetter.toMatrix] using hTerm)
  · simp only [if_true] at hLegal hTerm
    have h₁ := hLegal.1 (.siteA g₁) (by simp)
    have h₂ := hLegal.1 (.siteB g₂) (by simp)
    have h₃ := hLegal.1 (.siteA g₃) (by simp)
    have h₄ := hLegal.1 (.siteB g₄) (by simp)
    have h₅ := hLegal.1 (.siteA g₅) (by simp)
    obtain ⟨R₁⟩ := routeA g₁ h₁ (hLegal.2.1 _ (by simp))
    obtain ⟨R₂⟩ := routeB g₂ h₂ (hLegal.2.2 _ (by simp))
    obtain ⟨R₃⟩ := routeA g₃ h₃ (hLegal.2.1 _ (by simp))
    obtain ⟨R₄⟩ := routeB g₄ h₄ (hLegal.2.2 _ (by simp))
    obtain ⟨R₅⟩ := routeA g₅ h₅ (hLegal.2.1 _ (by simp))
    exact five_alternating_no_terminal ctx H hH hDiag hNe hKern c₀ hCard
      _ _ _ _ _ _ _ R₁ R₂ R₃ R₄ R₅ h₄ h₅
      (by simpa [localCircuit, LocalLetter.toMatrix] using hTerm)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

open HeadlineShadowGQFTExclusion HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Close
open HeadlineShadowGQuantumB2R3Finish HeadlineShadowGQuantumB2R3FinishAll
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Uncond
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open private liftA_mem_swap_iff from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private SplitPacket.partner SplitPacket.different SplitPacket.color SplitPacket.target
  SplitPacket.distinct SplitPacket.leftPhase SplitPacket.rightPhase SplitPacket.leftUnit
  SplitPacket.rightUnit SplitPacket.leftColumn SplitPacket.rightColumn SplitPacket.row
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private SplitPacket split_packet matrix_eq_zero_of_square_zero_of_smul_hermitian
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private forward_readout from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private phase_nonzero from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

omit [Nonempty B] in
private theorem siteAB_split_column
    (g h : SiteGate B) (u : Bus B) (c : Qubit) (k : Qubit → Bus B) (φ : Qubit → ℂ)
    (hh : ∀ b l d, h (b,l) (d,u) = if b = c ∧ l = k d then φ d else 0)
    (a b x y : Qubit) (m : Bus B) :
    columnBlock (localLiftA g * localLiftB h) m u (a,b) (x,y) =
      if b = c then φ y * g (a,m) (x,k y) else 0 := by
  simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply, localLiftB_apply]
  by_cases hb : b = c
  · subst b
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single (k y)]
        · simp [hh, mul_comm]
        · intro l _ hl
          simp [hh, hl]
        · simp
      · intro d _ hd
        simp [hd.symm]
      · simp
    · intro z _ hz
      simp [hz]
    · simp
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun d _ =>
      Finset.sum_eq_zero fun l _ => ?_
    by_cases hd : b = d
    · subst d
      simp [hh, hb]
    · simp [hd]

private theorem siteAB_split_response_zero
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (u : Bus B) (P : SplitPacket h u) :
    partialTraceRight ((localLiftA g * localLiftB h) *
      (ctx.ω.matrix ⊗ₖ Matrix.single u (SplitPacket.partner P) 1) * (localLiftA g * localLiftB h)ᴴ) = 0 := by
  let W := localLiftA g * localLiftB h
  let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u (SplitPacket.partner P) 1) * Wᴴ)
  have hc : (SplitPacket.color P) ≠ 1 - (SplitPacket.color P) := by
    exact (by decide : ∀ c : Qubit, c ≠ 1 - c) _
  have hEntry (a b x y : Qubit) (hb : b ≠ (SplitPacket.color P) ∨ y ≠ 1 - (SplitPacket.color P)) :
      R (a,b) (x,y) = 0 := by
    dsimp only [R]
    rw [forward_readout, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), W,
      siteAB_split_column g h u (SplitPacket.color P) (SplitPacket.target P) (SplitPacket.leftPhase P) (SplitPacket.leftColumn P),
      siteAB_split_column g h (SplitPacket.partner P) (1 - (SplitPacket.color P)) (SplitPacket.target P) (SplitPacket.rightPhase P) (SplitPacket.rightColumn P)]
    rcases hb with hb | hb
    · simp [hb]
    · simp [hb]
  have hSq : R * R = 0 := by
    ext ⟨a,b⟩ ⟨x,y⟩
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ⟨d,e⟩ _ => ?_
    by_cases he : e = (SplitPacket.color P)
    · rw [hEntry a b d e (Or.inr (he ▸ hc)), zero_mul]
    · rw [hEntry d e x y (Or.inl he), mul_zero]
  obtain ⟨C,hC,hOff,_⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern W
    (ctx.hG_mul _ hg _ hh)
  exact matrix_eq_zero_of_square_zero_of_smul_hermitian R C _ hC
    (hOff u (SplitPacket.partner P) (SplitPacket.different P).symm) hSq

omit [Nonempty B] in
private theorem siteAB_split_response_one_leg
    (ω : CMatrix Path Path) (g h : SiteGate B) (u : Bus B) (P : SplitPacket h u)
    (a t : Qubit) (hOther : ∀ m x, g (a,m) (x,(SplitPacket.target P) (1-t)) = 0) :
    partialTraceRight ((localLiftA g * localLiftB h) *
      (ω ⊗ₖ Matrix.single u (SplitPacket.partner P) 1) * (localLiftA g * localLiftB h)ᴴ)
      (a,(SplitPacket.color P)) (a,1-(SplitPacket.color P)) =
      ((SplitPacket.leftPhase P) t * star ((SplitPacket.rightPhase P) t)) *
        ∑ m, (siteBlock g m ((SplitPacket.target P) t) *
          (Matrix.of fun x y : Qubit => ω (x,t) (y,t)) *
          (siteBlock g m ((SplitPacket.target P) t))ᴴ) a a := by
  rw [forward_readout, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    Fin.sum_univ_two,
    siteAB_split_column g h u (SplitPacket.color P) (SplitPacket.target P) (SplitPacket.leftPhase P) (SplitPacket.leftColumn P),
    siteAB_split_column g h (SplitPacket.partner P) (1 - (SplitPacket.color P)) (SplitPacket.target P) (SplitPacket.rightPhase P) (SplitPacket.rightColumn P),
    if_true, siteBlock]
  rcases (show t = 0 ∨ t = 1 by fin_cases t <;> decide) with rfl | rfl
  · have hz : ∀ m x, g (a,m) (x,(SplitPacket.target P) 1) = 0 := hOther
    simp [hz, star_mul']
    ring
  · have hz : ∀ m x, g (a,m) (x,(SplitPacket.target P) 0) = 0 := hOther
    simp [hz, star_mul']
    ring

private theorem r3_common_B_slice_posDef (ctx : QuantumContext B)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (t : Qubit) : (Matrix.of fun x y : Qubit => ctx.ω.matrix (x,t) (y,t)).PosDef := by
  let D : CMatrix Qubit Qubit := Matrix.of fun x y => ctx.ω.matrix (x,t) (y,t)
  have hp : D.PosSemidef := ctx.ω.positive.submatrix (fun a : Qubit => (a,t))
  have hDet := r3_3B3_equatorial_block_isUnit ctx.swap
    (fun a a' => by simpa [QuantumContext.swap, Density.reindex, swapPathMatrix] using hEqB a a')
    (by simpa only [show ctx.swap.swap = ctx by cases ctx; rfl] using hSliceA)
  have hDet' : IsUnit D.det := by
    suffices he : D = (Matrix.of fun x y : Qubit => ctx.swap.ω.matrix (0,x) (0,y)) by
      rwa [he]
    ext x y
    change ctx.ω.matrix (x,t) (y,t) = ctx.ω.matrix (x,0) (y,0)
    fin_cases t
    · rfl
    · exact (hEqB x y).symm
  have hInj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det D).mpr hDet')
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hp.1 fun x hx => ?_
  have hn : star x ⬝ᵥ (D *ᵥ x) ≠ 0 := by
    intro he
    exact hx (hInj ((hp.dotProduct_mulVec_zero_iff x).mp he |>.trans (Matrix.mulVec_zero _).symm))
  exact lt_of_le_of_ne ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 x) hn.symm

/-- The two destination labels of a Bob split have the same membership in
the splitting set of any admitted Alice split-or-local gate. -/
theorem r3_3B3_single_overlap_excluded
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (S T : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (hT : IsR3SplitOrLocal h T)
    (u : Bus B) (hu : u ∈ T) {b b' : Qubit} {k l : Bus B}
    (hk : h (b,k) (0,u) ≠ 0) (hl : h (b',l) (1,u) ≠ 0) :
    k ∈ S ↔ l ∈ S := by
  have hh' := (liftA_mem_swap_iff ctx h).mpr hh
  have hhr := mul_eq_one_comm.mp (localLiftA_unitary_left h (ctx.swap.hG_unit _ hh').1)
  obtain ⟨P⟩ := split_packet h hhr T hT u hu
  have hgr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hNoMixed (t : Qubit) (hs : (SplitPacket.target P) (1-t) ∈ S) (ht : (SplitPacket.target P) t ∉ S) : False := by
    obtain ⟨Q⟩ := split_packet g hgr S hS _ hs
    obtain ⟨m,U,_,hUr,hLoc⟩ := hS.1 _ ht
    let a : Qubit := 1 - (SplitPacket.color Q)
    have ha : a ≠ (SplitPacket.color Q) := by
      dsimp [a]
      exact (by decide : ∀ c : Qubit, 1 - c ≠ c) _
    have hOther (n : Bus B) (x : Qubit) : g (a,n) (x,(SplitPacket.target P) (1-t)) = 0 := by
      simp [(SplitPacket.leftColumn Q), ha]
    have he := siteAB_split_response_one_leg ctx.ω.matrix g h u P a t hOther
    rw [siteAB_split_response_zero ctx H hH hDiag hNe hKern g h hg hh u P, Matrix.zero_apply] at he
    have hBlock (n : Bus B) : siteBlock g n ((SplitPacket.target P) t) = if n = m then U else 0 := by
      ext x y
      by_cases hn : n = m <;> simp [siteBlock, hLoc, hn]
    rw [Finset.sum_eq_single m] at he
    · let D : CMatrix Qubit Qubit := Matrix.of fun x y => ctx.ω.matrix (x,t) (y,t)
      have hU : Function.Injective U.vecMul :=
        (Matrix.vecMul_injective_iff_isUnit).mpr (IsUnit.of_mul_eq_one _ hUr)
      have hpos : (U * D * Uᴴ).PosDef :=
        (r3_common_B_slice_posDef ctx hEqB hSliceA t).mul_mul_conjTranspose_same hU
      have hne : (U * D * Uᴴ) a a ≠ 0 := ne_of_gt hpos.diag_pos
      rw [hBlock, if_pos rfl] at he
      exact mul_ne_zero (mul_ne_zero (phase_nonzero ((SplitPacket.leftUnit P) t))
        (star_ne_zero.mpr (phase_nonzero ((SplitPacket.rightUnit P) t)))) hne he.symm
    · intro n _ hn
      simp [hBlock, hn]
    · simp
  have h₀ : k = (SplitPacket.target P) 0 := by
    by_contra he
    exact hk (by simp [(SplitPacket.leftColumn P), he])
  have h₁ : l = (SplitPacket.target P) 1 := by
    by_contra he
    exact hl (by simp [(SplitPacket.leftColumn P), he])
  rw [h₀, h₁]
  constructor
  · intro hs
    by_contra ht
    exact hNoMixed 1 (by simpa using hs) ht
  · intro hs
    by_contra ht
    exact hNoMixed 0 (by simpa using hs) ht

/-- The two outputs of a Bob split cannot be the two source labels of a
single Alice split packet. Shared Alice output labels test this pairing. -/
theorem r3_3B3_partner_overlap_excluded
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (S T : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (hT : IsR3SplitOrLocal h T)
    (u : Bus B) (hu : u ∈ T) {b b' : Qubit} {k l : Bus B}
    (hk : h (b,k) (0,u) ≠ 0) (hl : h (b',l) (1,u) ≠ 0) (hs : k ∈ S)
    (hShared : ∃ m a a' x x', g (a,m) (x,k) ≠ 0 ∧ g (a',m) (x',l) ≠ 0) : False := by
  have hh' := (liftA_mem_swap_iff ctx h).mpr hh
  have hhr := mul_eq_one_comm.mp (localLiftA_unitary_left h (ctx.swap.hG_unit _ hh').1)
  obtain ⟨P⟩ := split_packet h hhr T hT u hu
  have h₀ : k = (SplitPacket.target P) 0 := by
    by_contra he
    exact hk (by simp [(SplitPacket.leftColumn P), he])
  have h₁ : l = (SplitPacket.target P) 1 := by
    by_contra he
    exact hl (by simp [(SplitPacket.leftColumn P), he])
  subst k
  subst l
  have hgr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨Q⟩ := split_packet g hgr S hS _ hs
  have hPair : (SplitPacket.target P) 1 = (SplitPacket.partner Q) := by
    obtain ⟨m,a,a',x,x',hx,hx'⟩ := hShared
    have hm : m = (SplitPacket.target Q) x := by
      by_contra hn
      exact hx (by simp [(SplitPacket.leftColumn Q), hn])
    subst m
    by_contra hn
    have hn' := (SplitPacket.distinct P).ne (one_ne_zero : (1 : Qubit) ≠ 0)
    exact hx' (by rw [(SplitPacket.row Q) x a' x' ((SplitPacket.target P) 1)]
                  simp [hn, hn'])
  have hOther (m : Bus B) (x : Qubit) : g ((SplitPacket.color Q),m) (x,(SplitPacket.target P) (1-0)) = 0 := by
    have hn : (SplitPacket.color Q) ≠ 1 - (SplitPacket.color Q) := by
      exact (by decide : ∀ c : Qubit, c ≠ 1 - c) _
    simp [hPair, (SplitPacket.rightColumn Q), hn]
  have he := siteAB_split_response_one_leg ctx.ω.matrix g h u P (SplitPacket.color Q) 0 hOther
  rw [siteAB_split_response_zero ctx H hH hDiag hNe hKern g h hg hh u P, Matrix.zero_apply] at he
  let D : CMatrix Qubit Qubit := Matrix.of fun x y => ctx.ω.matrix (x,0) (y,0)
  have hAt (n : Bus B) (d : Qubit) (hd : n = (SplitPacket.target Q) d) :
      (siteBlock g n ((SplitPacket.target P) 0) * D * (siteBlock g n ((SplitPacket.target P) 0))ᴴ)
        (SplitPacket.color Q) (SplitPacket.color Q) = D d d := by
    subst n
    have hh (x : Qubit) :
        (SplitPacket.target Q) d = (SplitPacket.target Q) x ↔ x = d := ⟨fun h => ((SplitPacket.distinct Q) h).symm, fun h => h ▸ rfl⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock, (SplitPacket.leftColumn Q),
      true_and, hh]
    rw [Finset.sum_eq_single d]
    · simp only [if_true]
      rw [Finset.sum_eq_single d]
      · simp only [if_true]
        linear_combination D d d * (SplitPacket.leftUnit Q) d
      · intro x _ hx
        simp [hx]
      · simp
    · intro x _ hx
      simp [hx]
    · simp
  have hSum : ∑ n, (siteBlock g n ((SplitPacket.target P) 0) * D * (siteBlock g n ((SplitPacket.target P) 0))ᴴ)
        (SplitPacket.color Q) (SplitPacket.color Q) = D 0 0 + D 1 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({(SplitPacket.target Q) 0,(SplitPacket.target Q) 1} : Finset (Bus B))),
      Finset.sum_insert (by simp [(SplitPacket.distinct Q).ne zero_ne_one]), Finset.sum_singleton,
      hAt _ 0 rfl, hAt _ 1 rfl]
    intro n _ hn
    have hOutside (x : Qubit) : n ≠ (SplitPacket.target Q) x := by
      fin_cases x <;> exact fun e => hn (by simp [e])
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock, (SplitPacket.leftColumn Q), hOutside]
  change 0 = _ * ∑ n, (siteBlock g n ((SplitPacket.target P) 0) * D * (siteBlock g n ((SplitPacket.target P) 0))ᴴ)
        (SplitPacket.color Q) (SplitPacket.color Q) at he
  rw [hSum] at he
  have hTrace := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    Fin.sum_univ_two, ← hEqB] at hTrace
  have hD : D 0 0 + D 1 1 ≠ 0 := by
    intro hz
    change ctx.ω.matrix (0,0) (0,0) + ctx.ω.matrix (1,0) (1,0) = 0 at hz
    have hc : (0 : ℂ) = 1 := by linear_combination hTrace - 2 * hz
    exact zero_ne_one hc
  exact mul_ne_zero (mul_ne_zero (phase_nonzero ((SplitPacket.leftUnit P) 0))
    (star_ne_zero.mpr (phase_nonzero ((SplitPacket.rightUnit P) 0)))) hD he.symm

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

open HeadlineShadowGQFTExclusion HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3Le2Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open private forward_readout from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private split_or_local_disjoint from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private mediatorEntry_mul diagonalA from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private temporal_mediatorEntry_mul temporal_relative_not_scalar from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private SplitPacket split_packet SplitPacket.partner SplitPacket.different SplitPacket.color
  SplitPacket.target SplitPacket.distinct SplitPacket.leftPhase SplitPacket.rightPhase
  SplitPacket.leftUnit SplitPacket.rightUnit SplitPacket.leftColumn SplitPacket.rightColumn
  SplitPacket.opposite SplitPacket.row from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private phase_nonzero from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

private abbrev clockBranch (ctx : QuantumContext B) (i : Bus B) : CMatrix Path Path :=
  ctx.LA i.1 ⊗ₖ ctx.LB i.1

private theorem clockSplit_right_block (ctx : QuantumContext B)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (k i : Bus B) :
    columnBlock (W * sharedTemporalOp ctx.LA ctx.LB) k i =
      columnBlock W k i * clockBranch ctx i := by
  change mediatorEntry (W * sharedTemporalOp ctx.LA ctx.LB) k i = _
  have hClock (j : Bus B) :
      mediatorEntry (sharedTemporalOp ctx.LA ctx.LB) j i =
        if j = i then clockBranch ctx i else 0 := by
    ext p q
    by_cases hj : j = i
    · subst j
      rcases i with ⟨d,b⟩
      fin_cases d <;> simp [mediatorEntry, sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply]
    · simp [mediatorEntry, sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hj,
        Matrix.diagonal_apply_ne]
  rw [mediatorEntry_mul, Finset.sum_eq_single i]
  · simp [hClock]
    rfl
  · intro j _ hj
    simp [hClock, hj]
  · simp

private theorem clockSplit_pinching (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (W : CMatrix (Whole (Bus B)) (Whole (Bus B))) (hW : W ∈ ctx.G)
    (hSupp : ∀ k i, columnBlock (localLiftA g) k i = 0 → columnBlock W k i = 0) :
    ∀ i j : Bus B, i ≠ j → ∑ k, columnBlock W k i * ctx.ω.matrix * (columnBlock W k j)ᴴ = 0 := by
  have hgr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hSparse (i : Bus B) : ∃ v, ∀ j, j ≠ i → j ≠ v →
      ∑ k, columnBlock W k i * ctx.ω.matrix * (columnBlock W k j)ᴴ = 0 := by
    obtain ⟨v,hv⟩ := split_or_local_disjoint g hgr S hS i
    refine ⟨v, fun j hji hjv => Finset.sum_eq_zero fun k _ => ?_⟩
    have hZero (u : Bus B) (hu : ∀ a b, g (a,k) (b,u) = 0) : columnBlock W k u = 0 := by
      apply hSupp
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [columnBlock, localLiftA_apply, hu]
    rcases hv j hji hjv k with hi | hj
    · simp [hZero i hi]
    · simp [hZero j hj]
  have hC := (r3_C_zero_of_le1_herm_neighbor ctx H hH hDiag hNe hKern c₀ hCard W hW ?_).1
  · intro i j hij
    simpa only [forward_readout] using hC i j hij
  · intro i
    obtain ⟨v,hv⟩ := hSparse i
    refine ⟨v, fun j hji hjv => ⟨0, Matrix.isHermitian_zero, ?_, by simp⟩⟩
    simp [forward_readout, hv j hji hjv]

private theorem clockSplit_selector (X : CMatrix Path Path) (a b t : Qubit) :
    (Matrix.single a t (1 : ℂ) ⊗ₖ (1 : CMatrix Qubit Qubit)) * X *
        (Matrix.single b t (1 : ℂ) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ =
      Matrix.single a b (1 : ℂ) ⊗ₖ diagonalA X t := by
  ext ⟨p,q⟩ ⟨r,s⟩
  fin_cases a <;> fin_cases b <;> fin_cases t <;> fin_cases p <;> fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, diagonalA,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private theorem clockSplit_trace_slice (X : CMatrix Path Path) (A E : CMatrix Qubit Qubit) :
    (X * (A ⊗ₖ E)).trace = (sliceA_r3 X E * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, sliceA_r3, Fin.sum_univ_two]
  ring

private theorem clockSplit_diagonals_trace (X : CMatrix Path Path)
    (h : diagonalA X 0 = diagonalA X 1) (E : CMatrix Qubit Qubit) :
    (X * (pauliZ ⊗ₖ E)).trace = 0 := by
  rw [clockSplit_trace_slice]
  have he (b d : Qubit) : X (0,b) (0,d) = X (1,b) (1,d) :=
    congrFun (congrFun h b) d
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, pauliZ,
    Fin.sum_univ_two, he]
  ring

private theorem clockSplit_annihilator (X : CMatrix Path Path)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 X ↔ Y 0 0 = Y 1 1)
    (A : CMatrix Qubit Qubit) (h : ∀ E : CMatrix Qubit Qubit, (X * (A ⊗ₖ E)).trace = 0) :
    A = A 0 0 • pauliZ := by
  have ht (Y : CMatrix Qubit Qubit) (he : Y 0 0 = Y 1 1) : (Y * A).trace = 0 := by
    obtain ⟨E,hE⟩ := (hSlice Y).mpr he
    have hz := h E
    rwa [clockSplit_trace_slice, show sliceA_r3 X E = Y from hE] at hz
  have h01 := ht (Matrix.single 1 0 1) (by simp)
  have h10 := ht (Matrix.single 0 1 1) (by simp)
  have hd := ht 1 (by simp)
  rw [Matrix.trace_single_mul, one_smul] at h01 h10
  simp only [Matrix.one_mul, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hd
  have h11 : A 1 1 = -(A 0 0) := by linear_combination hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, h01, h10, h11]

omit [Fintype B] [Nonempty B] in
private theorem clockSplit_packet_block (g : SiteGate B)
    (u k : Bus B) (c t : Qubit) (target : Qubit → Bus B) (φ : Qubit → ℂ)
    (hCol : ∀ a m d, g (a,m) (d,u) = if a = c ∧ m = target d then φ d else 0)
    (ht : target t = k) (hOther : target (1-t) ≠ k) :
    columnBlock (localLiftA g) k u =
      φ t • (Matrix.single c t (1 : ℂ) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  ext ⟨a,b⟩ ⟨d,e⟩
  have hs : k ≠ target (1-t) := hOther.symm
  simp only [columnBlock, Matrix.of_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
  rw [hCol]
  by_cases ha : a = c
  · subst a
    fin_cases t <;> fin_cases d <;>
      simp_all [Matrix.kroneckerMap_apply, Matrix.one_apply]
  · simp [ha, Ne.symm ha, Matrix.kroneckerMap_apply]

omit [Fintype B] [Nonempty B] in
private theorem clockSplit_packet_block_zero (g : SiteGate B)
    (u k : Bus B) (c : Qubit) (target : Qubit → Bus B) (φ : Qubit → ℂ)
    (hCol : ∀ a m d, g (a,m) (d,u) = if a = c ∧ m = target d then φ d else 0)
    (hk : ∀ t, k ≠ target t) :
    columnBlock (localLiftA g) k u = 0 := by
  ext ⟨a,b⟩ ⟨d,e⟩
  simp [columnBlock, localLiftA_apply, hCol, hk]

private theorem clockSplit_trace_block_kronecker (A C : CMatrix Qubit Qubit) :
    partialTraceRight (A ⊗ₖ C) = C.trace • A := by
  ext i j
  simp [partialTraceRight, Matrix.trace, Matrix.kroneckerMap_apply, ← Finset.mul_sum, mul_comm]

private theorem clockSplit_equal_axis_to_scalar (A B' : CMatrix Qubit Qubit)
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : B'ᴴ * B' = 1 ∧ B' * B'ᴴ = 1)
    (c : Qubit)
    (hAxis : A * Matrix.single c (1-c) (1 : ℂ) * Aᴴ =
      B' * Matrix.single c (1-c) (1 : ℂ) * B'ᴴ) :
    ∃ z : ℂ, B'ᴴ * A = z • 1 := by
  let E : CMatrix Qubit Qubit := Matrix.single c (1-c) 1
  let R := B'ᴴ * A
  have commute (P : CMatrix Qubit Qubit) (h : A * P * Aᴴ = B' * P * B'ᴴ) :
      R * P = P * R := by
    have he := congrArg (fun W => B'ᴴ * W * A) h
    simp only [R, Matrix.mul_assoc, hA.1, Matrix.mul_one] at he ⊢
    rwa [← Matrix.mul_assoc B'ᴴ B', hB.1, Matrix.one_mul] at he
  have hE := commute E hAxis
  have hE' := commute Eᴴ (by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hAxis)
  have h01 : R * Matrix.single 0 1 (1 : ℂ) = Matrix.single 0 1 (1 : ℂ) * R := by
    fin_cases c
    · simpa [E] using hE
    · simpa [E, Matrix.conjTranspose_single] using hE'
  have h10 : R * Matrix.single 1 0 (1 : ℂ) = Matrix.single 1 0 (1 : ℂ) * R := by
    fin_cases c
    · simpa [E, Matrix.conjTranspose_single] using hE'
    · simpa [E] using hE
  have h₀ := congrFun (congrFun h01 0) 0
  have h₁ := congrFun (congrFun h10 0) 0
  have hd := congrFun (congrFun h01 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ hd
  refine ⟨R 0 0, ?_⟩
  change R = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀.symm, h₁, ← hd]

omit [Nonempty B] in
private theorem clockSplit_packet_balance
    (g : SiteGate B) (u : Bus B) (P : SplitPacket g u)
    (L : Bus B → CMatrix Path Path) (X : CMatrix Path Path)
    (hZero : ∑ k, (L k * columnBlock (localLiftA g) k u) * X *
      (L k * columnBlock (localLiftA g) k (SplitPacket.partner P))ᴴ = 0) :
    let E : CMatrix Qubit Qubit := Matrix.single (SplitPacket.color P) (1-SplitPacket.color P) 1
    L (SplitPacket.target P 0) * (E ⊗ₖ diagonalA X 0) * (L (SplitPacket.target P 0))ᴴ =
      L (SplitPacket.target P 1) * (E ⊗ₖ diagonalA X 1) * (L (SplitPacket.target P 1))ᴴ := by
  intro E
  have hSlot (t : Qubit) :
      (L (SplitPacket.target P t) * columnBlock (localLiftA g) (SplitPacket.target P t) u) * X *
          (L (SplitPacket.target P t) * columnBlock (localLiftA g) (SplitPacket.target P t)
            (SplitPacket.partner P))ᴴ =
        (SplitPacket.leftPhase P t * star (SplitPacket.rightPhase P t)) •
          (L (SplitPacket.target P t) * (E ⊗ₖ diagonalA X t) * (L (SplitPacket.target P t))ᴴ) := by
    have hOther : SplitPacket.target P (1-t) ≠ SplitPacket.target P t :=
      (SplitPacket.distinct P).ne ((by decide : ∀ d : Qubit, 1-d ≠ d) t)
    rw [clockSplit_packet_block g u _ (SplitPacket.color P) t _ _ (SplitPacket.leftColumn P) rfl hOther,
      clockSplit_packet_block g (SplitPacket.partner P) _ (1-SplitPacket.color P) t _ _
        (SplitPacket.rightColumn P) rfl hOther]
    simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
      smul_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc
      (Matrix.single (SplitPacket.color P) t (1 : ℂ) ⊗ₖ (1 : CMatrix Qubit Qubit)) X,
      ← Matrix.mul_assoc (Matrix.single (SplitPacket.color P) t (1 : ℂ) ⊗ₖ (1 : CMatrix Qubit Qubit) *
        X), clockSplit_selector]
    simp [E, mul_comm]
  have hne := (SplitPacket.distinct P).ne (zero_ne_one : (0 : Qubit) ≠ 1)
  rw [← Finset.sum_subset (Finset.subset_univ ({SplitPacket.target P 0,SplitPacket.target P 1} : Finset (Bus B)))
    (fun k _ hk => by
      have hOut (t : Qubit) : k ≠ SplitPacket.target P t := by
        fin_cases t <;> exact fun h => hk (by simp [h])
      rw [clockSplit_packet_block_zero g u k (SplitPacket.color P) _ _ (SplitPacket.leftColumn P) hOut,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]), Finset.sum_pair hne,
    hSlot, hSlot] at hZero
  have hPhase : SplitPacket.leftPhase P 1 * star (SplitPacket.rightPhase P 1) =
      -(SplitPacket.leftPhase P 0 * star (SplitPacket.rightPhase P 0)) := by
    simpa [mul_comm] using (SplitPacket.opposite P)
  have hScalar := mul_ne_zero (phase_nonzero (SplitPacket.leftUnit P 0))
    (star_ne_zero.mpr (phase_nonzero (SplitPacket.rightUnit P 0)))
  rw [hPhase, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hZero
  exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_left hScalar)

private theorem clockSplit_packet_output_order
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (u : Bus B) (P : SplitPacket g u) :
    ((SplitPacket.target P) 0).1 = ((SplitPacket.target P) 1).1 := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W := D * localLiftA g
  have hBlock (k i : Bus B) :
      columnBlock W k i = clockBranch ctx k * columnBlock (localLiftA g) k i :=
    temporal_mediatorEntry_mul ctx _ k i
  have hZero := clockSplit_pinching ctx H hH hDiag hNe hKern c₀ hCard g hg S hS W
    (ctx.hG_mul _ ctx.hD_mem _ hg) (fun k i hz => by rw [hBlock, hz, Matrix.mul_zero])
    u (SplitPacket.partner P) (SplitPacket.different P).symm
  let E : CMatrix Qubit Qubit := Matrix.single (SplitPacket.color P) (1-(SplitPacket.color P)) 1
  let R := diagonalA ctx.ω.matrix 0
  have hR : diagonalA ctx.ω.matrix 1 = R := by
    ext b d
    exact (hEq b d).symm
  simp only [hBlock] at hZero
  have hEqBranch := clockSplit_packet_balance g u P (clockBranch ctx) ctx.ω.matrix hZero
  change clockBranch ctx (SplitPacket.target P 0) * (E ⊗ₖ diagonalA ctx.ω.matrix 0) *
    (clockBranch ctx (SplitPacket.target P 0))ᴴ =
      clockBranch ctx (SplitPacket.target P 1) * (E ⊗ₖ diagonalA ctx.ω.matrix 1) *
        (clockBranch ctx (SplitPacket.target P 1))ᴴ at hEqBranch
  rw [hR] at hEqBranch
  have hReturn (k : Bus B) :
      partialTraceRight (clockBranch ctx k * (E ⊗ₖ R) * (clockBranch ctx k)ᴴ) =
        R.trace • (ctx.LA k.1 * E * (ctx.LA k.1)ᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      clockSplit_trace_block_kronecker, Matrix.trace_mul_comm (ctx.LB k.1 * R),
      ← Matrix.mul_assoc, (ctx.hLB_unit k.1).1, Matrix.one_mul]
  have hRne : R.trace ≠ 0 := by
    intro hz
    have ht : R.trace + (diagonalA ctx.ω.matrix 1).trace = 1 := by
      simpa [R, Matrix.trace, Matrix.diag_apply, diagonalA, Fintype.sum_prod_type,
        Fin.sum_univ_two] using ctx.ω.trace_one
    rw [hR, hz, zero_add] at ht
    exact zero_ne_one ht
  have hRead := congrArg (partialTraceRight (ι := Qubit) (κ := Qubit)) hEqBranch
  rw [hReturn, hReturn] at hRead
  have hAxis := (smul_right_injective _ hRne) hRead
  obtain ⟨z,hz⟩ := clockSplit_equal_axis_to_scalar _ _
    (ctx.hLA_unit ((SplitPacket.target P) 0).1) (ctx.hLA_unit ((SplitPacket.target P) 1).1) (SplitPacket.color P) hAxis
  by_contra hOrder
  exact temporal_relative_not_scalar ctx _ _ hOrder z hz


/-- The admitted clock makes the output order of a split-or-local Alice
gate a function of the input mediator label alone. In particular the two
destinations of every split packet have the same physical order. -/
theorem r3_3B3_clock_siteA_order_deterministic
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u : Bus B) :
    ∃ o : Qubit, ∀ a k b, g (a,k) (b,u) ≠ 0 → k.1 = o := by
  by_cases hu : u ∈ S
  · have hgr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    obtain ⟨P⟩ := split_packet g hgr S hS u hu
    have hOrders := clockSplit_packet_output_order ctx H hH hDiag hNe hKern c₀ hCard hEq g hg S hS u P
    refine ⟨((SplitPacket.target P) 0).1, fun a k b hk => ?_⟩
    have he : k = (SplitPacket.target P) b := by
      by_contra hn
      exact hk (by simp [(SplitPacket.leftColumn P), hn])
    rw [he]
    fin_cases b
    · rfl
    · exact hOrders.symm
  · obtain ⟨k,U,_,_,hColumn⟩ := hS.1 u hu
    refine ⟨k.1, fun a j b hj => ?_⟩
    have he : j = k := by
      by_contra hn
      exact hj (by simp [hColumn, hn])
    exact congrArg Prod.fst he

open private liftA_mem_swap_iff swap_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

/-- The same clock obstruction for Bob. Applying the law to an admitted
adjoint also gives a unique input order for each fixed output mediator
label, simultaneously for all of its matter rows. -/
theorem r3_3B3_clock_siteB_order_deterministic
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ a d : Qubit, ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1))
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u : Bus B) :
    ∃ o : Qubit, ∀ a k b, g (a,k) (b,u) ≠ 0 → k.1 = o := by
  exact r3_3B3_clock_siteA_order_deterministic ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X)) c₀ hCard
    (fun a d => by simpa [QuantumContext.swap, Density.reindex, swapPathMatrix] using hEq a d)
    g ((liftA_mem_swap_iff ctx g).mpr hg) S hS u


open private isZNorm2_of_column_product_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master

private theorem clockSplit_normalizes_of_relativeZ (A : CMatrix Qubit Qubit)
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (z : ℂ) (hz : Aᴴ * pauliZ * A = z • pauliZ) :
    IsZNorm2 A := by
  have hComm : pauliZ * A = A * (z • pauliZ) := by
    calc
      pauliZ * A = A * (Aᴴ * pauliZ * A) := by
        rw [← Matrix.mul_assoc A (Aᴴ * pauliZ) A, ← Matrix.mul_assoc A Aᴴ pauliZ,
          hA.2, Matrix.one_mul]
      _ = A * (z • pauliZ) := congrArg (fun M => A * M) hz
  have h0 := congrFun (congrFun hComm 0) 0
  have h1 := congrFun (congrFun hComm 1) 0
  norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  apply isZNorm2_of_column_product_zero A hA.1
  by_cases h : A 0 0 = 0
  · simp [h]
  · have hZ : z = 1 := mul_left_cancel₀ h (show A 0 0 * z = A 0 0 * 1 by
      simpa only [mul_one, one_mul, mul_comm] using h0.symm)
    rw [hZ] at h1
    have h' : A 1 0 = 0 := by linear_combination -h1 / 2
    simp [h']

private theorem clockSplit_preserved_equator
    (ω : CMatrix Path Path)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 = Y 1 1)
    (A C : CMatrix Qubit Qubit) (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1)
    (hC : Cᴴ * C = 1 ∧ C * Cᴴ = 1)
    (hEq : diagonalA ((A ⊗ₖ C) * ω * (A ⊗ₖ C)ᴴ) 0 =
      diagonalA ((A ⊗ₖ C) * ω * (A ⊗ₖ C)ᴴ) 1) :
    IsZNorm2 A := by
  have hTrace (E : CMatrix Qubit Qubit) :
      (ω * ((Aᴴ * pauliZ * A) ⊗ₖ E)).trace = 0 := by
    let K := A ⊗ₖ C
    let P := pauliZ ⊗ₖ (C * E * Cᴴ)
    have hCancel : Cᴴ * (C * E * Cᴴ) * C = E := by
      rw [← Matrix.mul_assoc Cᴴ (C * E) Cᴴ, ← Matrix.mul_assoc Cᴴ C E, hC.1,
        Matrix.one_mul, Matrix.mul_assoc, hC.1, Matrix.mul_one]
    have hConj : Kᴴ * P * K = (Aᴴ * pauliZ * A) ⊗ₖ E := by
      dsimp only [K, P]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hCancel]
    calc
      _ = (ω * (Kᴴ * P * K)).trace := by rw [hConj]
      _ = ((K * ω * Kᴴ) * P).trace := by
        rw [Matrix.mul_assoc (K * ω) Kᴴ P, Matrix.mul_assoc K ω (Kᴴ * P),
          Matrix.trace_mul_comm K]
        simp only [Matrix.mul_assoc]
      _ = 0 := clockSplit_diagonals_trace _ hEq (C * E * Cᴴ)
  let U := Aᴴ * pauliZ * A
  exact clockSplit_normalizes_of_relativeZ A hA (U 0 0) (clockSplit_annihilator ω hSlice U hTrace)

/-- A split requires a computational clock at the splitting site on its
input order. The adjoint's output-order law first puts the two source
labels in the same clock branch. Right multiplication by the clock then
tests whether it preserves the equatorial slice. -/
theorem r3_3B3_clock_siteA_split_input_ZNorm
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (hSlice : ∀ Y : CMatrix Qubit Qubit,
      Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔ Y 0 0 = Y 1 1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S S' : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (hS' : IsR3SplitOrLocal gᴴ S')
    (u : Bus B) (hu : u ∈ S) :
    IsZNorm2 (ctx.LA u.1) := by
  have hgr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨P⟩ := split_packet g hgr S hS u hu
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨o,ho⟩ := r3_3B3_clock_siteA_order_deterministic ctx H hH hDiag hNe hKern c₀ hCard
    hEq gᴴ hg' S' hS' (SplitPacket.target P 0)
  have hOrders : (SplitPacket.partner P).1 = u.1 := by
    have h₀ := ho 0 u (SplitPacket.color P)
      (by simpa [Matrix.conjTranspose_apply, SplitPacket.leftColumn P] using
        star_ne_zero.mpr (phase_nonzero (SplitPacket.leftUnit P 0)))
    have h₁ := ho 0 (SplitPacket.partner P) (1-SplitPacket.color P)
      (by simpa [Matrix.conjTranspose_apply, SplitPacket.rightColumn P] using
        star_ne_zero.mpr (phase_nonzero (SplitPacket.rightUnit P 0)))
    exact h₁.trans h₀.symm
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W := localLiftA g * D
  have hBlock (k i : Bus B) : columnBlock W k i =
      columnBlock (localLiftA g) k i * clockBranch ctx i := clockSplit_right_block ctx _ k i
  have hZero := clockSplit_pinching ctx H hH hDiag hNe hKern c₀ hCard g hg S hS W
    (ctx.hG_mul _ hg _ ctx.hD_mem) (fun k i hz => by rw [hBlock, hz, Matrix.zero_mul])
    u (SplitPacket.partner P) (SplitPacket.different P).symm
  let X := clockBranch ctx u * ctx.ω.matrix * (clockBranch ctx u)ᴴ
  let L : Bus B → CMatrix Path Path := fun _ => 1
  have hRead := clockSplit_packet_balance g u P L X (by
    have hBranch : clockBranch ctx (SplitPacket.partner P) = clockBranch ctx u := by
      simp only [clockBranch, hOrders]
    simpa only [L, X, hBlock, hBranch, Matrix.one_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc] using hZero)
  dsimp only at hRead
  simp only [L, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hRead
  apply clockSplit_preserved_equator ctx.ω.matrix hSlice _ _ (ctx.hLA_unit _) (ctx.hLB_unit _)
  change diagonalA X 0 = diagonalA X 1
  ext b d
  have he := congrFun (congrFun hRead (SplitPacket.color P,b)) (1-SplitPacket.color P,d)
  simpa [Matrix.kroneckerMap_apply] using he


/-- The input-order clock normalizes the computational axis on every Bob
split, by the same two clock probes after swapping the sites. -/
theorem r3_3B3_clock_siteB_split_input_ZNorm
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ a d : Qubit, ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1))
    (hSlice : ∀ Y : CMatrix Qubit Qubit,
      Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 = Y 1 1)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (S S' : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (hS' : IsR3SplitOrLocal gᴴ S')
    (u : Bus B) (hu : u ∈ S) :
    IsZNorm2 (ctx.LB u.1) := by
  exact r3_3B3_clock_siteA_split_input_ZNorm ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X)) c₀ hCard
    (fun a d => by simpa [QuantumContext.swap, Density.reindex, swapPathMatrix] using hEq a d)
    hSlice g ((liftA_mem_swap_iff ctx g).mpr hg) S S' hS hS' u hu

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll

open HeadlineShadowGQFTExclusion HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open private forward_readout from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private mediatorEntry_mul diagonalA from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private temporal_mediatorEntry_mul temporal_relative_not_scalar from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private trace_mul_partialTraceRight from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private SplitPacket split_packet SplitPacket.partner SplitPacket.different SplitPacket.color
  SplitPacket.target SplitPacket.distinct SplitPacket.leftPhase SplitPacket.rightPhase
  SplitPacket.leftUnit SplitPacket.rightUnit SplitPacket.leftColumn SplitPacket.rightColumn
  SplitPacket.opposite split_or_local_row_separation phase_component_not_matching from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private split_or_local_disjoint phase_nonzero from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private liftA_mem_swap_iff swap_kernel from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private abbrev WholeGate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

private def labelProbe (F : Bus B → CMatrix Path Path) : WholeGate B :=
  Matrix.of fun i j => if i.2 = j.2 then F i.2 i.1 j.1 else 0

omit [Fintype B] [Nonempty B] in
private theorem labelProbe_block (F : Bus B → CMatrix Path Path) (k i : Bus B) :
    columnBlock (labelProbe F) k i = if k = i then F k else 0 := by
  ext p q
  by_cases h : k = i <;> simp [labelProbe, columnBlock, h]

omit [DecidableEq B] [Nonempty B] in
private theorem clock_block_mul (V W : WholeGate B) (k i : Bus B) :
    columnBlock (V * W) k i = ∑ j, columnBlock V k j * columnBlock W j i :=
  mediatorEntry_mul V W k i

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem clock_block_adj (V : WholeGate B) (k i : Bus B) :
    columnBlock Vᴴ k i = (columnBlock V i k)ᴴ := by
  rfl

omit [Nonempty B] in
private theorem labelProbe_mul_block (F : Bus B → CMatrix Path Path) (V : WholeGate B)
    (k i : Bus B) :
    columnBlock (labelProbe F * V) k i = F k * columnBlock V k i := by
  rw [clock_block_mul, Finset.sum_eq_single k]
  · simp [labelProbe_block]
  · intro j _ hj
    simp [labelProbe_block, hj.symm]
  · simp

omit [Nonempty B] in
private theorem labelProbe_trace (F : Bus B → CMatrix Path Path) (X : WholeGate B) :
    (labelProbe F * X).trace = ∑ k, (F k * columnBlock X k k).trace := by
  change (∑ x : Whole (Bus B), (labelProbe F * X) x x) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (columnBlock (labelProbe F * X) k k).trace = _
  rw [labelProbe_mul_block]

omit [Fintype B] [Nonempty B] in
private theorem labelProbe_const (F : CMatrix Path Path) :
    labelProbe (B := B) (fun _ => F) = F ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) := by
  ext ⟨p,k⟩ ⟨q,i⟩
  by_cases h : k = i <;> simp [labelProbe, Matrix.kroneckerMap_apply, h]

omit [Nonempty B] in
private theorem clock_probe_pullback (V : WholeGate B)
    (A : Bus B → CMatrix Qubit Qubit) (C : Bus B → Bus B → CMatrix Qubit Qubit)
    (hV : ∀ k i, columnBlock V k i = A i ⊗ₖ C k i)
    (hOrth : ∀ k i j, i ≠ j → (C k i)ᴴ * C k j = 0)
    (hNorm : ∀ i, ∑ k, (C k i)ᴴ * C k i = 1)
    (F : CMatrix Qubit Qubit) :
    Vᴴ * (labelProbe (fun _ => F ⊗ₖ (1 : CMatrix Qubit Qubit)) * V) =
      labelProbe (fun i => ((A i)ᴴ * F * A i) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  let P := labelProbe (B := B) (fun _ => F ⊗ₖ (1 : CMatrix Qubit Qubit))
  change columnBlock (Vᴴ * (P * V)) i j p q =
    columnBlock (labelProbe (fun i => ((A i)ᴴ * F * A i) ⊗ₖ (1 : CMatrix Qubit Qubit))) i j p q
  have he : columnBlock (Vᴴ * (labelProbe (fun _ => F ⊗ₖ (1 : CMatrix Qubit Qubit)) * V)) i j =
      ∑ k, ((A i)ᴴ * F * A j) ⊗ₖ ((C k i)ᴴ * C k j) := by
    rw [clock_block_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [clock_block_adj, labelProbe_mul_block, hV, hV, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [he, labelProbe_block]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have hn := congrFun (congrFun (hNorm i) p.2) q.2
    simp only [Matrix.sum_apply] at hn
    simpa only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum] using
      congrArg (fun z : ℂ => ((A i)ᴴ * F * A i) p.1 q.1 * z) hn
  · simp [hij, hOrth]

omit [Nonempty B] in
private theorem clock_pair_diag (ω : CMatrix Path Path) (G : WholeGate B) (i j k : Bus B) :
    columnBlock (G * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * Gᴴ) k k =
      columnBlock G k i * ω * (columnBlock G k j)ᴴ := by
  have hm (l n : Bus B) : columnBlock (ω ⊗ₖ Matrix.single i j (1 : ℂ)) l n =
      if l = i ∧ n = j then ω else 0 := by
    ext p q
    by_cases hl : l = i <;> by_cases hn : n = j <;>
      simp [columnBlock, Matrix.kroneckerMap_apply, show (i = l) ↔ l = i from eq_comm,
        show (j = n) ↔ n = j from eq_comm, hl, hn]
  have hp (n : Bus B) : columnBlock (G * (ω ⊗ₖ Matrix.single i j (1 : ℂ))) k n =
      if n = j then columnBlock G k i * ω else 0 := by
    rw [clock_block_mul, Finset.sum_eq_single i]
    · by_cases h : n = j <;> simp [hm, h]
    · intro l _ hl
      simp [hm, hl]
    · simp
  rw [clock_block_mul, Finset.sum_eq_single j]
  · simp [hp, clock_block_adj]
  · intro n _ hn
    simp [hp, hn]
  · simp

omit [Nonempty B] in
private theorem clock_suffix_readout (ω : CMatrix Path Path) (V G : WholeGate B)
    (A : Bus B → CMatrix Qubit Qubit) (C : Bus B → Bus B → CMatrix Qubit Qubit)
    (hV : ∀ k i, columnBlock V k i = A i ⊗ₖ C k i)
    (hOrth : ∀ k i j, i ≠ j → (C k i)ᴴ * C k j = 0)
    (hNorm : ∀ i, ∑ k, (C k i)ᴴ * C k i = 1)
    (i j : Bus B) (F : CMatrix Qubit Qubit) :
    (F * partialTraceRight (partialTraceRight
      ((V * G) * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * (V * G)ᴴ))).trace =
      ∑ k, ((((A k)ᴴ * F * A k) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
        (columnBlock G k i * ω * (columnBlock G k j)ᴴ)).trace := by
  let X := G * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * Gᴴ
  rw [trace_mul_partialTraceRight, trace_mul_partialTraceRight, ← labelProbe_const]
  have hX : (V * G) * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * (V * G)ᴴ = V * X * Vᴴ := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  let P := labelProbe (B := B) (fun _ => F ⊗ₖ (1 : CMatrix Qubit Qubit))
  change (P * ((V * G) * (ω ⊗ₖ Matrix.single i j (1 : ℂ)) * (V * G)ᴴ)).trace = _
  rw [hX]
  have hCycle : (P * (V * X * Vᴴ)).trace = ((Vᴴ * (P * V)) * X).trace := by
    rw [← Matrix.mul_assoc P (V * X) Vᴴ, Matrix.trace_mul_comm _ Vᴴ]
    simp only [Matrix.mul_assoc]
  rw [hCycle, clock_probe_pullback V A C hV hOrth hNorm, labelProbe_trace]
  simp only [X, clock_pair_diag]

private theorem clock_suffix_vanish (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (V : WholeGate B) (hVG : V ∈ ctx.G)
    (A : Bus B → CMatrix Qubit Qubit) (C : Bus B → Bus B → CMatrix Qubit Qubit)
    (hV : ∀ k i, columnBlock V k i = A i ⊗ₖ C k i)
    (hOrth : ∀ k i j, i ≠ j → (C k i)ᴴ * C k j = 0)
    (hNorm : ∀ i, ∑ k, (C k i)ᴴ * C k i = 1)
    (F : CMatrix Qubit Qubit) (i j : Bus B) (hij : i ≠ j) :
    ∑ k, ((((A k)ᴴ * F * A k) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      (columnBlock (localLiftA g) k i * ctx.ω.matrix * (columnBlock (localLiftA g) k j)ᴴ)).trace = 0 := by
  let W := V * localLiftA g
  obtain ⟨R, _, hOff, _⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern W
    (ctx.hG_mul _ hVG _ hg)
  have hRead (i j : Bus B) :=
    clock_suffix_readout ctx.ω.matrix V (localLiftA g) A C hV hOrth hNorm i j F
  have hScale (i j : Bus B) (hij : i ≠ j) :
      (F * partialTraceRight (partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ))).trace =
        H j i * (((F ⊗ₖ (1 : CMatrix Qubit Qubit)) * R).trace) := by
    rw [trace_mul_partialTraceRight, hOff i j hij, Matrix.mul_smul, Matrix.trace_smul]
    rfl
  have hZero : ((F ⊗ₖ (1 : CMatrix Qubit Qubit)) * R).trace = 0 := by
    by_contra hn
    apply phase_component_not_matching H hH hDiag c₀ hCard
    intro u _
    have hr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    obtain ⟨v,hv⟩ := split_or_local_disjoint g hr S hS u
    refine ⟨v, fun t htu htv => ?_⟩
    have he := hRead u t
    rw [hScale u t htu.symm] at he
    have hSum : ∑ k, ((((A k)ᴴ * F * A k) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
        (columnBlock (localLiftA g) k u * ctx.ω.matrix *
          (columnBlock (localLiftA g) k t)ᴴ)).trace = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hl (m : Bus B) (hm : ∀ a b, g (a,k) (b,m) = 0) :
          columnBlock (localLiftA g) k m = 0 := by
        ext ⟨a,b⟩ ⟨c,d⟩
        simp [columnBlock, hm]
      rcases hv t htu htv k with h | h
      · simp [hl u h]
      · simp [hl t h]
    exact (mul_eq_zero.mp (he.trans hSum)).resolve_right hn
  have he := hRead i j
  rw [hScale i j hij, hZero, mul_zero] at he
  exact he.symm

private theorem clock_suffix_packet_axes (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u : Bus B) (P : SplitPacket g u)
    (V : WholeGate B) (hVG : V ∈ ctx.G)
    (A : Bus B → CMatrix Qubit Qubit) (C : Bus B → Bus B → CMatrix Qubit Qubit)
    (hV : ∀ k i, columnBlock V k i = A i ⊗ₖ C k i)
    (hOrth : ∀ k i j, i ≠ j → (C k i)ᴴ * C k j = 0)
    (hNorm : ∀ i, ∑ k, (C k i)ᴴ * C k i = 1) :
    let E : CMatrix Qubit Qubit := Matrix.single (SplitPacket.color P) (1-(SplitPacket.color P)) 1
    A ((SplitPacket.target P) 0) * E * (A ((SplitPacket.target P) 0))ᴴ =
      A ((SplitPacket.target P) 1) * E * (A ((SplitPacket.target P) 1))ᴴ := by
  intro E
  let R := diagonalA ctx.ω.matrix 0
  have hRone : diagonalA ctx.ω.matrix 1 = R := by
    ext b d
    exact (hEq b d).symm
  have hR (t : Qubit) : diagonalA ctx.ω.matrix t = R := by
    fin_cases t
    · rfl
    · exact hRone
  have hRne : R.trace ≠ 0 := by
    intro hz
    have ht : R.trace + (diagonalA ctx.ω.matrix 1).trace = 1 := by
      simpa [R, Matrix.trace, Matrix.diag_apply, diagonalA, Fintype.sum_prod_type,
        Fin.sum_univ_two] using ctx.ω.trace_one
    rw [hRone, hz, zero_add] at ht
    exact zero_ne_one ht
  ext a b
  let F : CMatrix Qubit Qubit := Matrix.single b a 1
  have hZero := clock_suffix_vanish ctx H hH hDiag hNe hKern c₀ hCard g hg S hS
    V hVG A C hV hOrth hNorm F u (SplitPacket.partner P) (SplitPacket.different P).symm
  have hSlot (t : Qubit) :
      ((((A ((SplitPacket.target P) t))ᴴ * F * A ((SplitPacket.target P) t)) ⊗ₖ (1 : CMatrix Qubit Qubit)) *
        (columnBlock (localLiftA g) ((SplitPacket.target P) t) u * ctx.ω.matrix *
          (columnBlock (localLiftA g) ((SplitPacket.target P) t) (SplitPacket.partner P))ᴴ)).trace =
        ((SplitPacket.leftPhase P) t * star ((SplitPacket.rightPhase P) t)) *
          (A ((SplitPacket.target P) t) * E * (A ((SplitPacket.target P) t))ᴴ) a b * R.trace := by
    have hOther : (SplitPacket.target P) (1-t) ≠ (SplitPacket.target P) t :=
      (SplitPacket.distinct P).ne ((by decide : ∀ d : Qubit, 1-d ≠ d) t)
    rw [clockSplit_packet_block g u _ (SplitPacket.color P) t _ _ (SplitPacket.leftColumn P) rfl hOther,
      clockSplit_packet_block g (SplitPacket.partner P) _ (1-(SplitPacket.color P)) t _ _ (SplitPacket.rightColumn P) rfl hOther]
    simp only [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, smul_smul]
    rw [clockSplit_selector, hR, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_kronecker]
    let U := A ((SplitPacket.target P) t)
    have hCycle : (Uᴴ * F * U * E).trace = ((U * E * Uᴴ) * F).trace := by
      rw [Matrix.mul_assoc (Uᴴ * F), Matrix.trace_mul_comm (Uᴴ * F),
        ← Matrix.mul_assoc (U * E) Uᴴ F]
    change _ * ((Uᴴ * F * U * E).trace * R.trace) = _
    rw [hCycle]
    simp only [F, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    ring
  have hne := (SplitPacket.distinct P).ne (zero_ne_one : (0 : Qubit) ≠ 1)
  rw [← Finset.sum_subset (Finset.subset_univ ({(SplitPacket.target P) 0,(SplitPacket.target P) 1} : Finset (Bus B)))
    (fun k _ hk => by
      have ho (t : Qubit) : k ≠ (SplitPacket.target P) t := by
        fin_cases t <;> exact fun h => hk (by simp [h])
      simp [clockSplit_packet_block_zero g u k (SplitPacket.color P) _ _ (SplitPacket.leftColumn P) ho]),
    Finset.sum_pair hne, hSlot, hSlot] at hZero
  have hPhase : (SplitPacket.leftPhase P) 1 * star ((SplitPacket.rightPhase P) 1) =
      -((SplitPacket.leftPhase P) 0 * star ((SplitPacket.rightPhase P) 0)) := by
    simpa [mul_comm] using (SplitPacket.opposite P)
  have hScalar := mul_ne_zero (phase_nonzero ((SplitPacket.leftUnit P) 0))
    (star_ne_zero.mpr (phase_nonzero ((SplitPacket.rightUnit P) 0)))
  rw [hPhase, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_mul, ← mul_sub] at hZero
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_right hRne)).resolve_left hScalar)

/-- For a fixed input mediator label, all nonzero blocks reach one physical order. -/
def ClockOrderDeterministic (W : WholeGate B) : Prop :=
  ∀ i : Bus B, ∃ o : Qubit, ∀ k : Bus B, columnBlock W k i ≠ 0 → k.1 = o

omit [DecidableEq B] [Nonempty B] in
private theorem clock_order_mul_support (V G : WholeGate B)
    (f : Bus B → Qubit) (hf : ∀ k i, columnBlock V k i ≠ 0 → k.1 = f i)
    (u : Bus B) (o : Qubit) (ho : ∀ i, columnBlock G i u ≠ 0 → f i = o) :
    ∀ k, columnBlock (V * G) k u ≠ 0 → k.1 = o := by
  intro k hk
  by_contra hn
  apply hk
  rw [clock_block_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hV : columnBlock V k i = 0
  · rw [hV, Matrix.zero_mul]
  · have hG : columnBlock G i u = 0 := by
      by_contra h
      exact hn ((hf k i hV).trans (ho i h))
    rw [hG, Matrix.mul_zero]

private theorem clock_order_after_suffix (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (V : WholeGate B) (hVG : V ∈ ctx.G)
    (A : Bus B → CMatrix Qubit Qubit) (C : Bus B → Bus B → CMatrix Qubit Qubit)
    (hA : ∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1)
    (hV : ∀ k i, columnBlock V k i = A i ⊗ₖ C k i)
    (hOrth : ∀ k i j, i ≠ j → (C k i)ᴴ * C k j = 0)
    (hNorm : ∀ i, ∑ k, (C k i)ᴴ * C k i = 1)
    (f : Bus B → Qubit) (hf : ∀ k i, C k i ≠ 0 → k.1 = f i) :
    ClockOrderDeterministic (V * localLiftA g) := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let A' : Bus B → CMatrix Qubit Qubit := fun i => ctx.LA (f i) * A i
  let C' : Bus B → Bus B → CMatrix Qubit Qubit := fun k i => ctx.LB k.1 * C k i
  have hVC (k i : Bus B) : columnBlock (D * V) k i = A' i ⊗ₖ C' k i := by
    change mediatorEntry (D * V) k i = _
    rw [temporal_mediatorEntry_mul]
    change (ctx.LA k.1 ⊗ₖ ctx.LB k.1) * columnBlock V k i = _
    rw [hV, ← Matrix.mul_kronecker_mul]
    by_cases hz : C k i = 0
    · simp [C', hz]
    · simp [A', C', hf k i hz]
  have hCancel (k i j : Bus B) : (C' k i)ᴴ * C' k j = (C k i)ᴴ * C k j := by
    simp only [C', Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB k.1)ᴴ (ctx.LB k.1), (ctx.hLB_unit k.1).1, Matrix.one_mul]
  have hVRoute (k i : Bus B) (hk : columnBlock V k i ≠ 0) : k.1 = f i := by
    apply hf k i
    intro h
    exact hk (by rw [hV, h, Matrix.kronecker_zero])
  intro u
  by_cases hu : u ∈ S
  · have hr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
    obtain ⟨P⟩ := split_packet g hr S hS u hu
    let k₀ := (SplitPacket.target P) 0
    let k₁ := (SplitPacket.target P) 1
    let E : CMatrix Qubit Qubit := Matrix.single (SplitPacket.color P) (1-(SplitPacket.color P)) 1
    have hUnclocked : A k₀ * E * (A k₀)ᴴ = A k₁ * E * (A k₁)ᴴ :=
      clock_suffix_packet_axes ctx H hH hDiag hNe hKern c₀ hCard hEq g hg S hS u P
        V hVG A C hV hOrth hNorm
    have hClocked : A' k₀ * E * (A' k₀)ᴴ = A' k₁ * E * (A' k₁)ᴴ :=
      clock_suffix_packet_axes ctx H hH hDiag hNe hKern c₀ hCard hEq g hg S hS u P
        (D * V) (ctx.hG_mul _ ctx.hD_mem _ hVG) A' C' hVC
        (by simpa only [hCancel] using hOrth) (by simpa only [hCancel] using hNorm)
    have hOrders : f k₀ = f k₁ := by
      by_contra hne
      let U₀ := ctx.LA (f k₀) * A k₀
      let U₁ := ctx.LA (f k₁) * A k₀
      have hAxis : U₀ * E * U₀ᴴ = U₁ * E * U₁ᴴ := by
        change A' k₀ * E * (A' k₀)ᴴ = _
        rw [hClocked]
        have hNest (L M : CMatrix Qubit Qubit) :
            (L * M) * E * (L * M)ᴴ = L * (M * E * Mᴴ) * Lᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        dsimp only [U₁, A']
        rw [hNest, hNest, hUnclocked]
      have hUnit (q : Qubit) :
          (ctx.LA q * A k₀)ᴴ * (ctx.LA q * A k₀) = 1 ∧
          (ctx.LA q * A k₀) * (ctx.LA q * A k₀)ᴴ = 1 := by
        constructor
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ctx.LA q)ᴴ,
            (ctx.hLA_unit q).1, Matrix.one_mul, (hA k₀).1]
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A k₀),
            (hA k₀).2, Matrix.one_mul, (ctx.hLA_unit q).2]
      obtain ⟨z,hz⟩ := clockSplit_equal_axis_to_scalar U₀ U₁ (hUnit (f k₀)) (hUnit (f k₁)) (SplitPacket.color P) hAxis
      have he := congrArg (fun X => A k₀ * X * (A k₀)ᴴ) hz
      have hCancelA : A k₀ * (U₁ᴴ * U₀) * (A k₀)ᴴ =
          (ctx.LA (f k₁))ᴴ * ctx.LA (f k₀) := by
        dsimp only [U₀, U₁]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (A k₀) (A k₀)ᴴ, (hA k₀).2, Matrix.one_mul, Matrix.mul_one]
      dsimp only at he
      rw [hCancelA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (hA k₀).2] at he
      exact temporal_relative_not_scalar ctx _ _ hne z he
    refine ⟨f k₀, clock_order_mul_support V (localLiftA g) f hVRoute u _ ?_⟩
    intro k hk
    by_cases h : k = k₀
    · rw [h]
    · have h' : k = k₁ := by
        by_contra h'
        apply hk
        apply clockSplit_packet_block_zero g u k (SplitPacket.color P) _ _ (SplitPacket.leftColumn P)
        intro t
        fin_cases t
        · exact h
        · exact h'
      exact (congrArg f h').trans hOrders.symm
  · obtain ⟨m, U, _, _, hCol⟩ := hS.1 u hu
    refine ⟨f m, clock_order_mul_support V (localLiftA g) f hVRoute u _ ?_⟩
    intro k hk
    have hm : k = m := by
      by_contra h
      apply hk
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [columnBlock, hCol, h]
    rw [hm]

/-- In the strict large-component equatorial regime, an admitted Bob letter
after an admitted Alice split-or-local letter sends each input label to a
single physical order. The comparison uses both the unclocked and clocked
words in the same group. -/
theorem r3_3B3_clock_two_letter_order_deterministic
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1))
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (S T : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (hT : IsR3SplitOrLocal h T) :
    ClockOrderDeterministic (localLiftB h * localLiftA g) := by
  let C := siteBlock h
  have hBlock (k i : Bus B) : columnBlock (localLiftB h) k i =
      (1 : CMatrix Qubit Qubit) ⊗ₖ C k i := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases he : a = c <;>
      simp [columnBlock, HeadlineShadowGQFTExclusion.localLiftB_apply,
        Matrix.kroneckerMap_apply, C, siteBlock, he]
  have hUnit := localLiftA_unitary_left h
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).1
  have hOrth (k i j : Bus B) (hij : i ≠ j) : (C k i)ᴴ * C k j = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    change star (h (c,k) (a,i)) * h (c,k) (b,j) = 0
    by_cases hi : h (c,k) (a,i) = 0
    · rw [hi, star_zero, zero_mul]
    · rw [split_or_local_row_separation h (mul_eq_one_comm.mp hUnit) T hT k i j c a b hij hi,
        mul_zero]
  have hNorm (i : Bus B) : ∑ k, (C k i)ᴴ * C k i = 1 := by
    ext a b
    have he := congrFun (congrFun hUnit (a,i)) (b,i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at he
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)] at he
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, C, siteBlock]
    rw [Finset.sum_comm]
    simpa [Matrix.one_apply] using he
  have hOrders := r3_3B3_clock_siteB_order_deterministic ctx H hH hDiag hNe hKern c₀ hCard
    hEqB h hh T hT
  choose f hf using hOrders
  have hRoute (k i : Bus B) (hk : C k i ≠ 0) : k.1 = f i := by
    by_contra hn
    apply hk
    ext a b
    exact not_not.mp (fun he => hn (hf i a k b he))
  exact clock_order_after_suffix ctx H hH hDiag hNe hKern c₀ hCard hEqA g hg S hS
    (localLiftB h) hh (fun _ => 1) C (by simp) hBlock hOrth hNorm f hRoute

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem clock_block_swap (W : WholeGate B) (k i : Bus B) :
    columnBlock (swapWholeMatrix W) k i = swapPathMatrix (columnBlock W k i) := by
  rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem clock_order_swap (W : WholeGate B) (hW : ClockOrderDeterministic (swapWholeMatrix W)) :
    ClockOrderDeterministic W := by
  intro i
  obtain ⟨o, ho⟩ := hW i
  refine ⟨o, fun k hk => ho k ?_⟩
  rw [clock_block_swap]
  intro hz
  apply hk
  rw [← swapPathMatrix_involutive (columnBlock W k i), hz]
  rfl

/-- The two-letter law with the sites interchanged. -/
theorem r3_3B3_clock_two_letter_order_deterministic_BA
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1))
    (g h : SiteGate B) (hg : localLiftB g ∈ ctx.G) (hh : localLiftA h ∈ ctx.G)
    (S T : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (hT : IsR3SplitOrLocal h T) :
    ClockOrderDeterministic (localLiftA h * localLiftB g) := by
  apply clock_order_swap
  rw [swapWholeMatrix_mul, localLiftA_swap, localLiftB_swap]
  exact r3_3B3_clock_two_letter_order_deterministic ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X)) c₀ hCard
    (fun a d => by simpa [QuantumContext.swap, Density.reindex, swapPathMatrix] using hEqB a d)
    (fun b d => by simpa [QuantumContext.swap, Density.reindex, swapPathMatrix] using hEqA b d)
    g h ((liftA_mem_swap_iff ctx g).mpr hg) (by
      change swapWholeMatrix (localLiftB h) ∈ ctx.G
      rwa [localLiftB_swap]) S T hS hT

/-- A mediator permutation with a product of on-site unitaries at each label.
Such blocks are inherited by compositions of mediator-monomial local letters. -/
def MediatorProductMonomial (W : WholeGate B) : Prop :=
  ∃ (σ : Bus B ≃ Bus B) (A C : Bus B → CMatrix Qubit Qubit),
    (∀ i, (A i)ᴴ * A i = 1) ∧ (∀ i, (C i)ᴴ * C i = 1) ∧
      ∀ k i, columnBlock W k i = if k = σ i then A i ⊗ₖ C i else 0

/-- The clock comparison excludes order splitting after a single Alice
split followed by a mediator-monomial product of local letters, at any depth. -/
theorem r3_3B3_clock_monomial_suffix_order_deterministic
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (V : WholeGate B) (hVG : V ∈ ctx.G) (hMono : MediatorProductMonomial V) :
    ClockOrderDeterministic (V * localLiftA g) := by
  obtain ⟨σ,A,C,hA,hC,hV⟩ := hMono
  let C' : Bus B → Bus B → CMatrix Qubit Qubit := fun k i => if k = σ i then C i else 0
  refine clock_order_after_suffix ctx H hH hDiag hNe hKern c₀ hCard hEq g hg S hS
    V hVG A C' (fun i => ⟨hA i, mul_eq_one_comm.mp (hA i)⟩) ?_ ?_ ?_ (fun i => (σ i).1) ?_
  · intro k i
    by_cases hk : k = σ i <;> simp [C', hV, hk]
  · intro k i j hij
    by_cases hk : k = σ i
    · have hkj : k ≠ σ j := fun e => hij (σ.injective (hk.symm.trans e))
      simp [C', hkj]
    · simp [C', hk]
  · intro i
    rw [Finset.sum_eq_single (σ i)]
    · simp [C', hC]
    · intro k _ hk
      simp [C', hk]
    · simp
  · intro k i hk
    have he : k = σ i := by
      by_contra hn
      exact hk (by simp [C', hn])
    exact congrArg Prod.fst he

omit [Fintype B] [Nonempty B] in
private theorem mediatorProductMonomial_swap (W : WholeGate B) (hW : MediatorProductMonomial W) :
    MediatorProductMonomial (swapWholeMatrix W) := by
  obtain ⟨σ,A,C,hA,hC,h⟩ := hW
  refine ⟨σ,C,A,hC,hA,fun k i => ?_⟩
  rw [clock_block_swap, h]
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases hk : k = σ i <;>
    simp [hk, swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]

/-- The arbitrary-depth monomial-suffix law for a Bob split. -/
theorem r3_3B3_clock_monomial_suffix_order_deterministic_B
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ a d : Qubit, ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1))
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (V : WholeGate B) (hVG : V ∈ ctx.G) (hMono : MediatorProductMonomial V) :
    ClockOrderDeterministic (V * localLiftB g) := by
  apply clock_order_swap
  rw [swapWholeMatrix_mul, localLiftB_swap]
  exact r3_3B3_clock_monomial_suffix_order_deterministic ctx.swap H hH hDiag hNe
    (fun X => (swap_kernel ctx X).trans (hKern X)) c₀ hCard
    (fun a d => by simpa [QuantumContext.swap, Density.reindex, swapPathMatrix] using hEq a d)
    g ((liftA_mem_swap_iff ctx g).mpr hg) S hS
    (swapWholeMatrix V) (by
      change swapWholeMatrix (swapWholeMatrix V) ∈ ctx.G
      rwa [swapWholeMatrix_involutive])
    (mediatorProductMonomial_swap V hMono)

private theorem clock_unitary_mul (A C : CMatrix Qubit Qubit) (hA : Aᴴ * A = 1)
    (hC : Cᴴ * C = 1) : (A * C)ᴴ * (A * C) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hC]

omit [Fintype B] [Nonempty B] in
private theorem mediatorProductMonomial_one : MediatorProductMonomial (1 : WholeGate B) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1, by simp, by simp, fun k i => ?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases hk : k = i <;> by_cases ha : a = c <;> by_cases hb : b = d <;>
    simp [columnBlock, Matrix.kroneckerMap_apply, Matrix.one_apply, hk, ha, hb]

omit [Nonempty B] in
private theorem mediatorProductMonomial_mul (V W : WholeGate B)
    (hV : MediatorProductMonomial V) (hW : MediatorProductMonomial W) :
    MediatorProductMonomial (V * W) := by
  obtain ⟨σ,A,C,hA,hC,hV⟩ := hV
  obtain ⟨τ,P,Q,hP,hQ,hW⟩ := hW
  refine ⟨τ.trans σ, fun i => A (τ i) * P i, fun i => C (τ i) * Q i,
    fun i => clock_unitary_mul _ _ (hA _) (hP i),
    fun i => clock_unitary_mul _ _ (hC _) (hQ i), fun k i => ?_⟩
  rw [clock_block_mul, Finset.sum_eq_single (τ i)]
  · by_cases hk : k = σ (τ i) <;> simp [hV, hW, hk, ← Matrix.mul_kronecker_mul]
  · intro j _ hj
    simp [hW, hj]
  · simp

omit [Fintype B] [Nonempty B] in
private theorem mediatorProductMonomial_adj (W : WholeGate B) (hW : MediatorProductMonomial W) :
    MediatorProductMonomial Wᴴ := by
  obtain ⟨σ,A,C,hA,hC,hW⟩ := hW
  refine ⟨σ.symm, fun i => (A (σ.symm i))ᴴ, fun i => (C (σ.symm i))ᴴ, ?_, ?_, ?_⟩
  · intro i
    simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp (hA (σ.symm i))
  · intro i
    simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp (hC (σ.symm i))
  · intro k i
    rw [clock_block_adj, hW]
    by_cases hk : k = σ.symm i
    · subst k
      simp [Matrix.conjTranspose_kronecker]
    · have hi : i ≠ σ k := fun h => hk ((σ.symm_apply_eq.mpr h).symm)
      simp [hi, hk]

open private monomial_columns_of_empty_split from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private liftA_mediatorEntry liftB_monomial_mediatorEntry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master

private def isMonomialLetter (l : LocalLetter B) : Prop :=
  match l with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅

private theorem site_letter_product_monomial (ctx : QuantumContext B) (l : LocalLetter B)
    (hl : l.toMatrix ∈ ctx.G)
    (hMono : isMonomialLetter l) :
    MediatorProductMonomial l.toMatrix := by
  cases l with
  | siteA g =>
    obtain ⟨σ,A,hA,h⟩ := monomial_columns_of_empty_split g
      (localLiftA_unitary_left g (ctx.hG_unit _ hl).1) hMono
    refine ⟨σ,A,fun _ => 1,hA,by simp,fun k i => ?_⟩
    change mediatorEntry (localLiftA g) k i = _
    rw [liftA_mediatorEntry]
    have hb : siteBlock g k i = if k = σ i then A i else 0 := by
      ext a b
      by_cases hk : k = σ i <;> simp [siteBlock, h, hk]
    rw [hb]
    by_cases hk : k = σ i <;> simp [hk]
  | siteB g =>
    obtain ⟨σ,C,hC,h⟩ := monomial_columns_of_empty_split g
      (localLiftA_unitary_left g
        (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx g).mpr hl)).1) hMono
    exact ⟨σ,fun _ => 1,C,by simp,hC,liftB_monomial_mediatorEntry g σ C h⟩

/-- A word of mediator-monomial letters has a single product-unitary block
per mediator column, with no restriction on the number of letters. -/
theorem r3_3B3_localCircuit_mediator_product_monomial (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ l ∈ word, match l with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) :
    MediatorProductMonomial (localCircuit word) := by
  induction word with
  | nil => exact mediatorProductMonomial_one
  | cons l ls ih =>
    exact mediatorProductMonomial_mul _ _
      (ih (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
          (fun x hx => hMono x (List.mem_cons_of_mem _ hx)))
      (site_letter_product_monomial ctx l (hMem l (List.mem_cons_self ..))
        (hMono l (List.mem_cons_self ..)))

omit [Nonempty B] in
private theorem clock_order_mul_monomial (V W : WholeGate B) (hV : ClockOrderDeterministic V)
    (hW : MediatorProductMonomial W) : ClockOrderDeterministic (V * W) := by
  obtain ⟨σ,A,C,_,_,hW⟩ := hW
  intro i
  obtain ⟨o,ho⟩ := hV (σ i)
  refine ⟨o,fun k hk => ho k ?_⟩
  intro hz
  apply hk
  rw [clock_block_mul, Finset.sum_eq_single (σ i)]
  · rw [hz, Matrix.zero_mul]
  · intro j _ hj
    simp [hW, hj]
  · simp

/-- Order-deterministic columns of the actual terminal adjoint provide the
physical label subset required by the diagonal-B1 collapse theorem. -/
theorem r3_3B3_clock_order_adjoint_implies_diagonalB1 (ctx : QuantumContext B)
    (hT : ClockOrderDeterministic ctx.Tᴴ) : IsDiagonalB1 ctx := by
  choose f hf using hT
  let S := Finset.univ.filter (fun k : Bus B => f k = 0)
  let P := (1 : CMatrix Path Path) ⊗ₖ diagProj S
  let Q := (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0
  have hp : P = Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else 0) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : i = j <;> by_cases he : p = q <;>
      simp [P, diagProj, S, Matrix.kroneckerMap_apply, h, he]
  have hq : Q = Matrix.diagonal (fun i : Whole (Bus B) => if i.2.1 = 0 then 1 else 0) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : i = j <;> by_cases he : p = q <;>
      simp [Q, orderProj, Matrix.kroneckerMap_apply, h, he]
  have he : P * ctx.T = ctx.T * Q := by
    rw [hp,hq]
    ext ⟨p,i⟩ ⟨q,j⟩
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases ht : ctx.T (p,i) (q,j) = 0
    · rw [ht, zero_mul, mul_zero]
    · have hBlock : columnBlock ctx.Tᴴ j i ≠ 0 := by
        intro hz
        have h := congrFun (congrFun hz q) p
        exact (star_ne_zero.mpr ht) h
      simp only [← hf i j hBlock]
      split <;> simp
  apply orderPreserving_implies_diagonalB1 ctx S
  change ctx.Tᴴ * P * ctx.T = Q
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]

private theorem strict_phase_conflicts_with_adjoint_order (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hT : ClockOrderDeterministic ctx.Tᴴ) : False := by
  obtain ⟨m,i,j,hij,hne⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
  exact hne ((isDiagonalB1_iff_effects_diag ctx).mp
    (r3_3B3_clock_order_adjoint_implies_diagonalB1 ctx hT) m i j hij)

/-- A strict large-component equatorial terminal cannot have a word with at most
one split-or-local letter with a nonempty splitting set. The prefix and suffix
may have arbitrary length and may permute physical orders. -/
theorem r3_3B3_at_most_one_split_no_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1))
    (word : List (LocalLetter B)) (hLegal : Is3B3LegalWord ctx word)
    (hTerminal : ctx.T = localCircuit word)
    (hWord : (∀ l ∈ word, match l with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) ∨
      ∃ (pre : List (LocalLetter B)) (l : LocalLetter B) (post : List (LocalLetter B)),
        word = pre ++ l :: post ∧
        ∀ v ∈ pre ++ post, match v with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) : False := by
  apply strict_phase_conflicts_with_adjoint_order ctx H hDiag hNe hKern
  rcases hWord with hMono | ⟨pre,l,post,rfl,hMono⟩
  · obtain ⟨σ,A,C,_,_,hV⟩ := mediatorProductMonomial_adj _
      (r3_3B3_localCircuit_mediator_product_monomial ctx word hLegal.1 hMono)
    rw [hTerminal]
    intro i
    refine ⟨(σ i).1, fun k hk => ?_⟩
    have he : k = σ i := by
      by_contra hn
      exact hk (by simp [hV, hn])
    exact congrArg Prod.fst he
  · have hPre : ∀ v ∈ pre, v.toMatrix ∈ ctx.G := fun v hv =>
      hLegal.1 v (List.mem_append_left _ hv)
    have hPost : ∀ v ∈ post, v.toMatrix ∈ ctx.G := fun v hv =>
      hLegal.1 v (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
    have hl : l ∈ pre ++ l :: post := List.mem_append_right _ (List.mem_cons_self ..)
    let V := (localCircuit pre)ᴴ
    let W := (localCircuit post)ᴴ
    have hV : V ∈ ctx.G := ctx.hG_adj _ (localCircuit_mem_G_of_3B3 ctx pre hPre)
    have hVMono : MediatorProductMonomial V := mediatorProductMonomial_adj _
      (r3_3B3_localCircuit_mediator_product_monomial ctx pre hPre
        (fun v hv => hMono v (List.mem_append_left _ hv)))
    have hWMono : MediatorProductMonomial W := mediatorProductMonomial_adj _
      (r3_3B3_localCircuit_mediator_product_monomial ctx post hPost
        (fun v hv => hMono v (List.mem_append_right _ hv)))
    have hCore : ClockOrderDeterministic (V * l.toMatrixᴴ) := by
      cases l with
      | siteA g =>
        obtain ⟨S,hS⟩ := hLegal.2.1 g hl
        have hg : localLiftA g ∈ ctx.G := hLegal.1 _ hl
        have hgl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        obtain ⟨S',hS'⟩ := isR3SplitOrLocal_conjTranspose g S hS (mul_eq_one_comm.mp hgl)
        have hg' : localLiftA gᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
          exact ctx.hG_adj _ hg
        simpa only [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using
          r3_3B3_clock_monomial_suffix_order_deterministic ctx H hH hDiag hNe hKern c₀ hCard
            hEqA gᴴ hg' S' hS' V hV hVMono
      | siteB g =>
        obtain ⟨S,hS⟩ := hLegal.2.2 g hl
        have hg : localLiftB g ∈ ctx.G := hLegal.1 _ hl
        have hgl := localLiftA_unitary_left g
          (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx g).mpr hg)).1
        obtain ⟨S',hS'⟩ := isR3SplitOrLocal_conjTranspose g S hS (mul_eq_one_comm.mp hgl)
        have hg' : localLiftB gᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
          exact ctx.hG_adj _ hg
        simpa only [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using
          r3_3B3_clock_monomial_suffix_order_deterministic_B ctx H hH hDiag hNe hKern c₀ hCard
            hEqB gᴴ hg' S' hS' V hV hVMono
    have hReturn : ctx.Tᴴ = (V * l.toMatrixᴴ) * W := by
      rw [hTerminal, localCircuit_append, localCircuit, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hReturn]
    exact clock_order_mul_monomial _ W hCore hWMono

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
