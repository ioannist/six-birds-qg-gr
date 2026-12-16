import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

/-! Order-orbit and signed relay exclusions for a strict phase with no cross-order edge. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1MixedMaster HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeComponents

open private strict_phase_not_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private localLiftA_mediator_tensor localLiftB_mediator_tensor liftA_mem_swap from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem tensor_injective :
    Function.Injective (fun D : BusMat B => (1 : Matter) ⊗ₖ D) := by
  intro D E h
  ext i j
  simpa [Matrix.kroneckerMap_apply] using
    congrFun (congrFun h ((0,0),i)) ((0,0),j)

omit [Nonempty B] in
private theorem compress_commute (ω : Matter) (T : Gate B) (k : Label B) (D : BusMat B)
    (h : Commute ((1 : Matter) ⊗ₖ D)
      (Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * T)) :
    Commute D (compressedEffect ω T k) := by
  let P := Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * T
  let C : Gate B → BusMat B := fun X i j => ∑ p : Path, ∑ q : Path, ω p q * X (q,i) (p,j)
  have leftEntry (p q : Path) (i j : Label B) :
      (((1 : Matter) ⊗ₖ D) * P) (q,i) (p,j) =
        ∑ k : Label B, D i k * P (q,k) (p,j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  have rightEntry (p q : Path) (i j : Label B) :
      (P * ((1 : Matter) ⊗ₖ D)) (q,i) (p,j) =
        ∑ k : Label B, P (q,i) (p,k) * D k j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero]
    rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hr; simp [hr]
    · simp
  have hLeft : C (((1 : Matter) ⊗ₖ D) * P) = D * C P := by
    ext i j
    simp only [C, leftEntry, Matrix.mul_apply, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Path))
      (t := (Finset.univ : Finset (Label B)))]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hRight : C (P * ((1 : Matter) ⊗ₖ D)) = C P * D := by
    ext i j
    simp only [C, rightEntry, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Path))
      (t := (Finset.univ : Finset (Label B)))]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  change D * C P = C P * D
  rw [← hLeft, ← hRight, h.eq]

private theorem diagonal_of_commute_effects (ctx : QuantumContext B) (D : BusMat B)
    (hOrder : Commute D (orderProj (B := B) 0))
    (hPop : ∀ k, Commute D (compressedEffect ctx.ω.matrix ctx.T k)) :
    D = Matrix.diagonal (fun i => D i i) := by
  let S : Submodule ℝ (BusMat B) :=
    { carrier := {A | Commute D A}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ => h₁.add_right h₂
      smul_mem' := fun r _ h => h.smul_right r }
  have hs : actualShadowSubspace ctx ≤ S := by
    apply Submodule.span_le.mpr
    rintro A (⟨k,rfl⟩ | h)
    · exact hPop k
    · rcases Set.mem_singleton_iff.mp h with rfl
      exact hOrder
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hmem : Matrix.single j j (1 : ℂ) ∈ diagRealSubspace (Label B) :=
      Submodule.subset_span ⟨j,rfl⟩
    have hc : Commute D (Matrix.single j j (1 : ℂ)) :=
      hs (diagRealSubspace_le_actualShadow ctx hmem)
    have he := congrFun (congrFun hc.eq i) j
    simpa [Matrix.mul_apply, Matrix.single_apply, Ne.symm hij] using he

omit [Nonempty B] in
private theorem phase_commute_order (H : BusMat B)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (D : BusMat B) (hD : InStrictB2LReal H D) : Commute D (orderProj (B := B) 0) := by
  obtain ⟨d,c,rfl⟩ := hD
  change _ * _ = _ * _
  ext i j
  rw [orderProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i.1 = j.1
  · rw [hij, mul_comm]
  · have hne : i ≠ j := fun h => hij (congrArg Prod.fst h)
    rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
      hCross i j hij, smul_zero, add_zero, zero_mul, mul_zero]

private theorem iterate_succ_cycle {α β : Type*} [Finite β]
    (f : α → α) (hf : Function.Injective f) (x : α) (code : ℕ → β)
    (hCode : ∀ i j, code i = code j → f^[i] x = f^[j] x) :
    ∃ n : ℕ, f (f^[n] x) = x := by
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite code
  have hReturn (i j : ℕ) (hlt : i < j) (heq : code i = code j) :
      ∃ n : ℕ, f (f^[n] x) = x := by
    let n := j - i - 1
    have hj : j = i + (n + 1) := by dsimp [n]; omega
    have eqn := hCode i j heq
    rw [hj, Function.iterate_add_apply] at eqn
    refine ⟨n, ?_⟩
    exact (Function.iterate_succ_apply' f n x).symm.trans ((hf.iterate i) eqn).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact hReturn i j h he
  · exact hReturn j i h he.symm

private theorem site_powers_admitted (ctx : QuantumContext B) (g : Gate B)
    (hg : g ∈ ctx.G) (n : ℕ) : gᴴ ^ n ∈ ctx.G := by
  induction n with
  | zero => simpa using ctx.hG_one
  | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ (ctx.hG_adj _ hg)

omit [Nonempty B] in
private theorem liftA_adjoint_pow (g : SiteGate B) (n : ℕ) :
    (localLiftA g)ᴴ ^ n = localLiftA (gᴴ ^ n) := by
  induction n with
  | zero => simp [HeadlineShadowGQFTExclusion.localLiftA_one]
  | succ n ih =>
    rw [pow_succ, ih, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      pow_succ, HeadlineShadowGQFTExclusion.localLiftA_mul]

omit [Nonempty B] in
private theorem liftB_adjoint_pow (g : SiteGate B) (n : ℕ) :
    (localLiftB g)ᴴ ^ n = localLiftB (gᴴ ^ n) := by
  induction n with
  | zero => simp [HeadlineShadowGQFTExclusion.localLiftB_one]
  | succ n ih =>
    rw [pow_succ, ih, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
      pow_succ, HeadlineShadowGQFTExclusion.localLiftB_mul]

/-- A mediator-valued backward order orbit excludes strict B2 whenever the
phase has no cross-order edge. An all-signed mediator-valued orbit supplies
this premise by taking the nonnegative powers of the adjoint terminal. -/
theorem ctx_no_strict_b2_of_mediator_order_history (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hOrbit : ∀ n : ℕ, ∃ D : BusMat B,
      (ctx.Tᴴ ^ n) * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ ^ n)ᴴ =
        (1 : Matter) ⊗ₖ D) : False := by
  let P := (1 : Matter) ⊗ₖ (orderProj (B := B) 0)
  let step (X : Gate B) := ctx.Tᴴ * X * ctx.T
  have hUnit := ctx.hG_unit _ ctx.hT_mem
  have hUndo (X : Gate B) : ctx.T * step X * ctx.Tᴴ = X := by
    dsimp only [step]
    calc
      _ = (ctx.T * ctx.Tᴴ) * X * (ctx.T * ctx.Tᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUnit.2, Matrix.one_mul, Matrix.mul_one]
  have hStep : Function.Injective step := by
    intro X Y h
    rw [← hUndo X, ← hUndo Y, h]
  have hIter (n : ℕ) : step^[n] P = ctx.Tᴴ ^ n * P * (ctx.Tᴴ ^ n)ᴴ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [step, Matrix.mul_assoc]
  choose D hD using hOrbit
  have hLift (n : ℕ) : step^[n] P = (1 : Matter) ⊗ₖ D n := (hIter n).trans (hD n)
  have hD0 : D 0 = orderProj 0 := tensor_injective ((hLift 0).symm.trans rfl)
  have hOrder (n : ℕ) : Commute (D n) (orderProj (B := B) 0) := by
    exact phase_commute_order H hCross _ (ctx_mediator_order_transport_in_phase_line ctx H hH
      hd hn hk _ (site_powers_admitted ctx _ ctx.hT_mem n) 0 _ (hD n))
  have hRel (n : ℕ) : (1 : Matter) ⊗ₖ D (n + 1) = step ((1 : Matter) ⊗ₖ D n) := by
    rw [← hLift, ← hLift, Function.iterate_succ_apply']
  have hDiag (n : ℕ) : D n = Matrix.diagonal (fun i => D n i i) := by
    induction n with
    | zero => rw [hD0, orderProj]; simp
    | succ n ih =>
      apply diagonal_of_commute_effects ctx _ (hOrder (n + 1))
      intro k
      apply compress_commute
      rw [hRel]
      have hC : Commute ((1 : Matter) ⊗ₖ D n)
          ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
        change _ * _ = _ * _
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ih,
          ← Matrix.diagonal_single, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2
        funext i
        exact mul_comm _ _
      change _ * _ = _ * _
      calc
        _ = ctx.Tᴴ * (((1 : Matter) ⊗ₖ D n) * (ctx.T * ctx.Tᴴ) *
            ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) * ctx.T := by
              simp only [step, Matrix.mul_assoc]
        _ = ctx.Tᴴ * (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * (ctx.T * ctx.Tᴴ) *
            ((1 : Matter) ⊗ₖ D n)) * ctx.T := by simp only [hUnit.2, Matrix.mul_one, hC.eq]
        _ = _ := by simp only [step, Matrix.mul_assoc]
  have hProj (n : ℕ) : D n * D n = D n := by
    apply tensor_injective
    change (1 : Matter) ⊗ₖ (D n * D n) = (1 : Matter) ⊗ₖ D n
    rw [← Matrix.one_mul (1 : Matter), Matrix.mul_kronecker_mul, Matrix.one_mul, ← hLift]
    change step^[n] P * step^[n] P = step^[n] P
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, P, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        orderProj, Matrix.diagonal_mul_diagonal]
      congr 2
      funext i
      split <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ = ctx.Tᴴ * ((step^[n] P) * (ctx.T * ctx.Tᴴ) * (step^[n] P)) * ctx.T := by
          simp only [step, Matrix.mul_assoc]
        _ = _ := by rw [hUnit.2, Matrix.mul_one, ih]
  have hEntry (n : ℕ) (i : Label B) : D n i i = 0 ∨ D n i i = 1 := by
    have he := congrFun (congrFun
      (congrArg (fun V : BusMat B => V * V) (hDiag n)) i) i
    dsimp only at he
    rw [hProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at he
    have hz : D n i i * (D n i i - 1) = 0 := by rw [mul_sub, mul_one, ← he, sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  let code (n : ℕ) (i : Label B) : Bool := decide (D n i i = 1)
  let support (n : ℕ) := Finset.univ.filter (fun i : Label B => code n i = true)
  have hSupport (n : ℕ) : D n = diagProj (support n) := by
    rw [hDiag n, diagProj]
    congr 1
    funext i
    rcases hEntry n i with he | he <;> simp [support, code, he]
  obtain ⟨n, hCycle⟩ := iterate_succ_cycle step hStep P support (by
    intro i j he
    rw [hLift, hLift, hSupport, hSupport, he])
  apply strict_phase_not_diagonal ctx H hd hn hk
  apply orderPreserving_implies_diagonalB1 ctx (support n)
  rw [← hSupport, ← hLift, show ctx.Tᴴ * step^[n] P * ctx.T = step (step^[n] P) from rfl,
    hCycle]

omit [Nonempty B] in
private theorem circuit_liftB (word : List (LocalLetter B))
    (hSite : ∀ l ∈ word, ∃ g, l = LocalLetter.siteB g) :
    ∃ g : SiteGate B, localCircuit word = localLiftB g := by
  induction word with
  | nil => exact ⟨1, HeadlineShadowGQFTExclusion.localLiftB_one.symm⟩
  | cons l word ih =>
    obtain ⟨g,rfl⟩ := hSite l List.mem_cons_self
    obtain ⟨h,hh⟩ := ih (fun l hl => hSite l (List.mem_cons_of_mem _ hl))
    exact ⟨h * g, by rw [localCircuit, hh, LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_mul]⟩

/-- Any admitted one-site B terminal is excluded under full cross-order
slices. There is no restriction on the number of bus labels or letters. -/
theorem ctx_no_strict_b2_of_siteB_order_history (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hSite : ∀ l ∈ word, ∃ g, l = LocalLetter.siteB g) : False := by
  obtain ⟨g,hg⟩ := circuit_liftB word hSite
  have hTg : ctx.T = localLiftB g := hT.symm.trans hg
  have hLift (n : ℕ) : ctx.Tᴴ ^ n = localLiftB (gᴴ ^ n) := by
    rw [hTg, liftB_adjoint_pow]
  apply ctx_no_strict_b2_of_mediator_order_history ctx H hH hd hn hk hCross
  intro n
  have hAdm := site_powers_admitted ctx _ ctx.hT_mem n
  rw [hLift] at hAdm
  obtain ⟨D,_,_,hD⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx H hd hk
    hCross hFull _ hAdm 0
  refine ⟨D,?_⟩
  have he := congrArg localLiftB hD
  simpa only [hLift, ← HeadlineShadowGQFTExclusion.localLiftB_mul,
    ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, localLiftB_mediator_tensor] using he

/-- Exchanging the physical sites gives the one-site A exclusion. -/
theorem ctx_no_strict_b2_of_siteA_order_history (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFull : ∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hSite : ∀ l ∈ word, ∃ g, l = LocalLetter.siteA g) : False := by
  apply ctx_no_strict_b2_of_siteB_order_history ctx.swap H hH hd hn
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFull
    (word.map LocalLetter.swap)
  · rw [← localCircuit_swap, hT]
    rfl
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨g,rfl⟩ := hSite a ha
    exact ⟨g,rfl⟩


private theorem mixed_cross_full (ctx : QuantumContext B) (hp : MixedClockProfile ctx) :
    ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤ := by
  intro a b h
  fin_cases a <;> fin_cases b
  · exact (h rfl).elim
  · exact hp.2.1
  · exact hp.2.2
  · exact (h rfl).elim

/-- In either mixed rank-two clock orientation, a one-site terminal
cannot realize the exact nonzero no-cross-order phase. -/
theorem ctx_no_strict_b2_iggi_nocross_of_one_site (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hProfile :
      (MixedClockProfile ctx.swap ∧ (∀ a b, matterClockSliceSubspace ctx a b = ⊤)) ∨
      (MixedClockProfile ctx ∧ (∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)))
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hSite : (∀ l ∈ word, ∃ g, l = LocalLetter.siteA g) ∨
      (∀ l ∈ word, ∃ g, l = LocalLetter.siteB g)) : False := by
  have hFull : (∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤) ∧
      (∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤) := by
    rcases hProfile with ⟨hm, hf⟩ | ⟨hm, hf⟩
    · exact ⟨mixed_cross_full ctx.swap hm, fun a b _ => hf a b⟩
    · exact ⟨fun a b _ => hf a b, mixed_cross_full ctx hm⟩
  rcases hSite with ha | hb
  · exact ctx_no_strict_b2_of_siteA_order_history ctx H hH hd hn hk hCross hFull.1 word hT ha
  · exact ctx_no_strict_b2_of_siteB_order_history ctx H hH hd hn hk hCross hFull.2 word hT hb


omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem common_site_lift_is_mediator (A C : SiteGate B)
    (h : localLiftA A = localLiftB C) :
    ∃ D : BusMat B, localLiftA A = (1 : Matter) ⊗ₖ D := by
  let D : BusMat B := fun i j => C (0,i) (0,j)
  refine ⟨D, ?_⟩
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  by_cases hac : a = c
  · subst c
    have he := congrFun (congrFun h ((a,0),i)) ((a,0),j)
    have hD : A (a,i) (a,j) = D i j := by simpa [D] using he
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hD]
  · by_cases hbd : b = d
    · subst d
      have he := congrFun (congrFun h ((a,0),i)) ((c,0),j)
      have hz : A (a,i) (c,j) = 0 := by simpa [hac] using he
      simp [Matrix.kroneckerMap_apply, hac, hz]
    · simp [Matrix.kroneckerMap_apply, hbd]

/-- Also excludes alternating terminals that factor as two commuting
admitted one-site operators. Each of the two factorizations shows that the
same order iterate belongs to a different one-site algebra. -/
theorem ctx_no_strict_b2_of_commuting_site_factors (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hFullA : ∀ a b, a ≠ b → matterClockSliceSubspace ctx.swap a b = ⊤)
    (hFullB : ∀ a b, a ≠ b → matterClockSliceSubspace ctx a b = ⊤)
    (g h : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hComm : Commute (localLiftA g) (localLiftB h))
    (hT : ctx.T = localLiftA g * localLiftB h) : False := by
  apply ctx_no_strict_b2_of_mediator_order_history ctx H hH hd hn hk hCross
  intro n
  let a := gᴴ ^ n
  let b := hᴴ ^ n
  have ha : localLiftA a ∈ ctx.G := by
    rw [← liftA_adjoint_pow]
    exact site_powers_admitted ctx _ hg n
  have hb : localLiftB b ∈ ctx.G := by
    rw [← liftB_adjoint_pow]
    exact site_powers_admitted ctx _ hh n
  obtain ⟨D,_,_,hD⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx.swap H hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hCross hFullA a
    (liftA_mem_swap ctx a ha) 0
  obtain ⟨E,_,_,hE⟩ := ctx_siteB_transports_order_projector_of_full_cross ctx H hd hk
    hCross hFullB b hb 0
  have hAB : Commute (localLiftB h)ᴴ (localLiftA g)ᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hComm.eq
  have hPowBA : ctx.Tᴴ ^ n = localLiftB b * localLiftA a := by
    rw [hT, Matrix.conjTranspose_mul, hAB.mul_pow, liftA_adjoint_pow, liftB_adjoint_pow]
  have hPowAB : ctx.Tᴴ ^ n = localLiftA a * localLiftB b := by
    rw [hT, hComm.eq, Matrix.conjTranspose_mul, hAB.symm.mul_pow,
      liftA_adjoint_pow, liftB_adjoint_pow]
  let P := (1 : Matter) ⊗ₖ (orderProj (B := B) 0)
  let X := ctx.Tᴴ ^ n * P * (ctx.Tᴴ ^ n)ᴴ
  let U := a * ((1 : QMat) ⊗ₖ E) * aᴴ
  let V := b * ((1 : QMat) ⊗ₖ D) * bᴴ
  have hLeft : X = localLiftA U := by
    have he := congrArg localLiftB hE
    simp only [← HeadlineShadowGQFTExclusion.localLiftB_mul,
      ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, localLiftB_mediator_tensor] at he
    change localLiftB b * P * (localLiftB b)ᴴ = _ at he
    change X = localLiftA (a * ((1 : QMat) ⊗ₖ E) * aᴴ)
    calc
      X = localLiftA a * (localLiftB b * P * (localLiftB b)ᴴ) * (localLiftA a)ᴴ := by
        simp only [X, hPowAB, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [he, ← localLiftA_mediator_tensor,
          HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
          HeadlineShadowGQFTExclusion.localLiftA_mul,
          HeadlineShadowGQFTExclusion.localLiftA_mul]
  have hRight : X = localLiftB V := by
    have he := congrArg localLiftA hD
    simp only [← HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, localLiftA_mediator_tensor] at he
    change localLiftA a * P * (localLiftA a)ᴴ = _ at he
    change X = localLiftB (b * ((1 : QMat) ⊗ₖ D) * bᴴ)
    calc
      X = localLiftB b * (localLiftA a * P * (localLiftA a)ᴴ) * (localLiftB b)ᴴ := by
        simp only [X, hPowBA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [he, ← localLiftB_mediator_tensor,
          HeadlineShadowGQFTExclusion.localLiftB_conjTranspose,
          HeadlineShadowGQFTExclusion.localLiftB_mul,
          HeadlineShadowGQFTExclusion.localLiftB_mul]
  obtain ⟨D,hD⟩ := common_site_lift_is_mediator U V (hLeft.symm.trans hRight)
  exact ⟨D,hLeft.trans hD⟩

section Relay

/-- The direct sum of an active two-label matrix and the identity on all
remaining mediator labels. -/
def relayExtend {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (V : CMatrix (Qubit × Qubit) (Qubit × Qubit)) : CMatrix (Qubit × M) (Qubit × M) :=
  fun p q => if p.2 ∈ Set.range e ∧ q.2 ∈ Set.range e then
    V (p.1, Function.invFun e p.2) (q.1, Function.invFun e q.2)
  else if p = q then 1 else 0

private def relayAliceCore : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then if p.2 = 0 then Complex.I else 1 else 0

private def relayBobCore : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun p q => if p.2 = q.2 ∧ (p.1 = q.1 ↔ q.2 = 0) then 1 else 0

/-- Phased swap of Alice and the selected label bit. -/
def relayAlice {M : Type*} [DecidableEq M] (e : Qubit ↪ M) : CMatrix (Qubit × M) (Qubit × M) :=
  relayExtend e relayAliceCore

/-- Bob flip controlled by the second selected label. -/
def relayBob {M : Type*} [DecidableEq M] (e : Qubit ↪ M) : CMatrix (Qubit × M) (Qubit × M) :=
  relayExtend e relayBobCore

/-- The skew phase probe on the selected two-label summand. -/
def relayProbe {M : Type*} [DecidableEq M] (e : Qubit ↪ M) : CMatrix M M :=
  Matrix.single (e 1) (e 0) 1 - Matrix.single (e 0) (e 1) 1

/-- The Bob transition in the signed relay readout. -/
def relayFlip : QMat := fun a b => if a = b then 0 else 1

private theorem relayExtend_pair {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (V : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (a b i j : Qubit) :
    relayExtend e V (a,e i) (b,e j) = V (a,i) (b,j) := by
  have h := Function.leftInverse_invFun e.injective
  simp [relayExtend, h i, h j]

private theorem relayExtend_off {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (V : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (a b : Qubit) (i : M) (j : Qubit)
    (hi : i ∉ Set.range e) :
    relayExtend e V (a,i) (b,e j) = 0 ∧ relayExtend e V (b,e j) (a,i) = 0 := by
  have hne : i ≠ e j := fun h => hi ⟨j,h.symm⟩
  simp [relayExtend, hi, hne, Ne.symm hne]

/-- The forward or adjoint lift of the phased Alice swap. -/
def relayAliceSigned {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (adj : Bool) : CMatrix (Whole M) (Whole M) :=
  if adj then (localLiftA (relayAlice e))ᴴ else localLiftA (relayAlice e)

private def relayAliceSignedCore (adj : Bool) : CMatrix (Whole Qubit) (Whole Qubit) :=
  if adj then (localLiftA relayAliceCore)ᴴ else localLiftA relayAliceCore

private theorem relayAliceSigned_restrict {M : Type*} [DecidableEq M] (e : Qubit ↪ M) (adj : Bool) :
    componentRestriction e e (relayAliceSigned e adj) = relayAliceSignedCore adj := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  cases adj <;> simp [relayAliceSigned, relayAliceSignedCore, componentRestriction, relayAlice,
    Matrix.conjTranspose_apply, relayExtend_pair]

private theorem relayAliceSigned_off {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (adj : Bool) (p q : Path) (i : M) (j : Qubit) (hi : i ∉ Set.range e) :
    relayAliceSigned e adj (p,i) (q,e j) = 0 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases adj <;> simp [relayAliceSigned, relayAlice, Matrix.conjTranspose_apply,
    (relayExtend_off e relayAliceCore a c i j hi).1,
    (relayExtend_off e relayAliceCore a c i j hi).2]

private theorem relayBob_off {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (p q : Path) (i : M) (j : Qubit) (hi : i ∉ Set.range e) :
    localLiftB (relayBob e) (p,i) (q,e j) = 0 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [relayBob, (relayExtend_off e relayBobCore b d i j hi).1]

private theorem relayProbe_off {M : Type*} [DecidableEq M] (e : Qubit ↪ M)
    (i j : M) (h : i ∉ Set.range e ∨ j ∉ Set.range e) : relayProbe e i j = 0 := by
  rcases h with hi | hj
  · have hn (k : Qubit) : e k ≠ i := fun h => hi ⟨k,h⟩
    simp [relayProbe, hn]
  · have hn (k : Qubit) : e k ≠ j := fun h => hj ⟨k,h⟩
    simp [relayProbe, hn]

private theorem relayProbe_restrict {M : Type*} [DecidableEq M] (e : Qubit ↪ M) :
    (relayProbe e).submatrix e e = relayProbe (Function.Embedding.refl Qubit) := by
  ext i j
  simp [relayProbe, Matrix.submatrix_apply, Matrix.single_apply, e.injective.eq_iff]

private theorem sparse_row_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W X : CMatrix ι ι) (f : ι → ι) (c : ι → ℂ)
    (h : ∀ p q, W p q = if q = f p then c p else 0) (p q : ι) :
    (W * X) p q = c p * X (f p) q := by
  rw [Matrix.mul_apply]
  simp_rw [h p]
  rw [Finset.sum_eq_single (f p)]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private theorem sparse_row_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W X : CMatrix ι ι) (f : ι → ι) (c : ι → ℂ)
    (h : ∀ p q, W p q = if q = f p then c p else 0) (p q : ι) :
    (W * X * Wᴴ) p q = c p * X (f p) (f q) * star (c q) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, h q]
  rw [Finset.sum_eq_single (f q)]
  · simp [sparse_row_mul W X f c h]
  · intro k _ hk; simp [hk]
  · simp

private def aliceIndex (p : Whole Qubit) : Whole Qubit := ((p.2,p.1.2),p.1.1)

private def alicePhase (adj : Bool) (p : Whole Qubit) : ℂ :=
  if adj then star (if p.1.1 = 0 then Complex.I else 1)
  else if p.2 = 0 then Complex.I else 1

private def bobIndex (p : Whole Qubit) : Whole Qubit :=
  ((p.1.1, if p.2 = 0 then p.1.2 else 1 - p.1.2),p.2)

private theorem aliceCore_row (adj : Bool) (p q : Whole Qubit) :
    relayAliceSignedCore adj p q = if q = aliceIndex p then alicePhase adj p else 0 := by
  rcases p with ⟨⟨a,b⟩,i⟩
  rcases q with ⟨⟨c,d⟩,j⟩
  cases adj <;>
    simp [relayAliceSignedCore, relayAliceCore, aliceIndex, alicePhase,
      Matrix.conjTranspose_apply, Prod.mk.injEq, mul_ite, ite_mul] <;>
    aesop

private theorem bobCore_row (p q : Whole Qubit) :
    localLiftB relayBobCore p q = if q = bobIndex p then 1 else 0 := by
  rcases p with ⟨⟨a,b⟩,i⟩
  rcases q with ⟨⟨c,d⟩,j⟩
  by_cases h : c = a
  · subst c
    fin_cases b <;> fin_cases d <;> fin_cases i <;> fin_cases j <;>
      simp [relayBobCore, bobIndex, Prod.mk.injEq]
  · simp [relayBobCore, bobIndex, Prod.mk.injEq, h, Ne.symm h]

private theorem relayCore_row (adj : Bool) (p q : Whole Qubit) :
    (relayAliceSignedCore adj * localLiftB relayBobCore) p q =
      if q = bobIndex (aliceIndex p) then alicePhase adj p else 0 := by
  rw [sparse_row_mul _ _ _ _ (aliceCore_row adj), bobCore_row]
  split <;> simp

private theorem relay_core_readout (ω : Matter) (adj : Bool) :
    let W := relayAliceSignedCore adj * localLiftB relayBobCore
    let R := partialTraceLeftQ ω
    partialTraceRight (W * (ω ⊗ₖ relayProbe (Function.Embedding.refl Qubit)) * Wᴴ) =
      if adj then Complex.I • (((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ (relayFlip * R)) +
        ((Matrix.single 0 1 (1 : ℂ) : QMat) ⊗ₖ (R * relayFlip)))
      else ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ (relayFlip * R)) -
        ((Matrix.single 0 1 (1 : ℂ) : QMat) ⊗ₖ (R * relayFlip)) := by
  intro W R
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [partialTraceRight]
  simp_rw [sparse_row_conj W _ _ _ (relayCore_row adj)]
  cases adj <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [R, aliceIndex, alicePhase, bobIndex, relayFlip, relayProbe,
      partialTraceLeftQ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two,
      smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq]

/-- Exact matter readouts of the two signed relay products, for arbitrary
finite ambient mediator and arbitrary source matrix. -/
theorem relay_signed_readout {M : Type*} [Fintype M] [DecidableEq M]
    (e : Qubit ↪ M) (ω : Matter) (adj : Bool) :
    let W := relayAliceSigned e adj * localLiftB (relayBob e)
    let R := partialTraceLeftQ ω
    partialTraceRight (W * (ω ⊗ₖ relayProbe e) * Wᴴ) =
      if adj then Complex.I • (((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ (relayFlip * R)) +
        ((Matrix.single 0 1 (1 : ℂ) : QMat) ⊗ₖ (R * relayFlip)))
      else ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ (relayFlip * R)) -
        ((Matrix.single 0 1 (1 : ℂ) : QMat) ⊗ₖ (R * relayFlip)) := by
  intro W R
  have hW (p q : Path) (i : M) (j : Qubit) (hi : i ∉ Set.range e) :
      W (p,i) (q,e j) = 0 := by
    simp only [W, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨r,k⟩ _
    by_cases hk : k ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hk
      rw [relayAliceSigned_off e adj p r i k hi, zero_mul]
    · rw [relayBob_off e r q k j hk, mul_zero]
  have hBob : componentRestriction e e (localLiftB (relayBob e)) = localLiftB relayBobCore := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp [componentRestriction, relayBob, relayExtend_pair]
  have hRestrict : componentRestriction e e W = relayAliceSignedCore adj * localLiftB relayBobCore := by
    rw [show W = relayAliceSigned e adj * localLiftB (relayBob e) from rfl,
      componentRestriction_mul e e e _ _ (relayBob_off e), relayAliceSigned_restrict, hBob]
  rw [componentRestriction_partialTrace_eq e e W hW ω _ (relayProbe_off e),
    hRestrict, relayProbe_restrict]
  exact relay_core_readout ω adj

private theorem relayFlip_square : relayFlip * relayFlip = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [relayFlip, Matrix.mul_apply, Fin.sum_univ_two]

/-- A strict kernel containing the skew probe cannot admit the specified
opposite-site relay. The contradiction uses the same source and group
for the forward and the adjoint signed products. -/
theorem ctx_excludes_signed_relay (ctx : QuantumContext B)
    (e : Qubit ↪ Label B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (relayProbe e))
    (hA : localLiftA (relayAlice e) ∈ ctx.G) (hB : localLiftB (relayBob e) ∈ ctx.G)
    (adj : Bool) : False := by
  have hChoose : relayAliceSigned e adj ∈ ctx.G := by
    cases adj
    · exact hA
    · exact ctx.hG_adj _ hA
  have hm := (ctx.hAnn _ (ctx.hG_mul _ hChoose _ hB) _ hX).1
  rw [relay_signed_readout e ctx.ω.matrix adj] at hm
  let R := partialTraceLeftQ ctx.ω.matrix
  have hz : relayFlip * R = 0 := by
    ext b d
    have he := congrFun (congrFun hm ((1 : Qubit),b)) ((0 : Qubit),d)
    cases adj
    · simpa [R, Matrix.kroneckerMap_apply, Matrix.single_apply] using he
    · exact (mul_eq_zero.mp (by
        simpa [R, Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul] using he :
          Complex.I * (relayFlip * R) b d = 0)).resolve_left Complex.I_ne_zero
  have hR : R = 0 := by
    have he := congrArg (fun K : QMat => relayFlip * K) hz
    change relayFlip * (relayFlip * R) = relayFlip * 0 at he
    rwa [← Matrix.mul_assoc, relayFlip_square, Matrix.one_mul, Matrix.mul_zero] at he
  have hTrace : R.trace = 1 := by
    rw [← ctx.ω.trace_one]
    change (∑ b : Qubit, ∑ a : Qubit, ctx.ω.matrix (a,b) (a,b)) = _
    rw [Matrix.trace, Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp [hR] at hTrace

/-- In particular the skew probe belongs to the strict kernel when the phase
has equal matrix coefficients in its two opposing positions. -/
theorem ctx_excludes_signed_relay_of_phase (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Qubit ↪ Label B) (he : H (e 0) (e 1) = H (e 1) (e 0))
    (hA : localLiftA (relayAlice e) ∈ ctx.G) (hB : localLiftB (relayBob e) ∈ ctx.G)
    (adj : Bool) : False := by
  apply ctx_excludes_signed_relay ctx e _ hA hB adj
  apply (hk _).2
  have hn : e 0 ≠ e 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (e.injective h)
  constructor
  · intro i
    have off (a b : Label B) (hab : a ≠ b) :
        Matrix.single a b (1 : ℂ) i i = 0 := by
      simp only [Matrix.single_apply]
      split
      · rename_i h
        exact (hab (h.1.trans h.2.symm)).elim
      · rfl
    simp [relayProbe, off _ _ hn, off _ _ hn.symm]
  · have hs (i j : Label B) : Matrix.single i j (1 : ℂ) = matUnit i j := by
      ext a b
      simp [Matrix.single_apply, matUnit, eq_comm]
    simp only [relayProbe, Matrix.mul_sub, Matrix.trace_sub, hs, trace_mul_matUnit, he, sub_self]

end Relay

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish
