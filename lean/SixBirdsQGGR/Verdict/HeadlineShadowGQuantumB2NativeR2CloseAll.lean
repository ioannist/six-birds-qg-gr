import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12SingleOrderClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedCloseAll

/-!
# Full-site mixing at cross-order strict B2

Rank-one population projections on the phase line force a two-label mixing
block. The two-sided temporal admission law then controls that same block.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1Mixed HeadlineShadowGQuantumB2NativeR1MixedClose
open HeadlineShadowGQuantumB2NativeR1MixedFinish HeadlineShadowGQuantumB2NativeR1MixedMaster
open HeadlineShadowGQuantumB2NativeR1MixedCloseAll

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem phase_columns (ctx : QuantumContext B) (H : BusMat B)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hH0 : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : BusMat B) (U : Label B → QMat) (hU : ∀ i, U i * (U i)ᴴ = 1)
    (hG : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G) :
    ∀ k, ∃ c : ℂ, ∀ i j, i ≠ j → V i k * star (V j k) = c * H i j := by
  intro k
  let g := ((1 : QMat) ⊗ₖ V) * diagControlledA U
  obtain ⟨d,c,hL⟩ := compressedEffect_in_L_real ctx H hH hd hH0 hk
    (localLiftB g)ᴴ (ctx.hG_adj _ hG) k
  rw [ctx_factored_siteB_inverse_population ctx V U hU k] at hL
  refine ⟨c, fun i j hij => ?_⟩
  have he := congrFun (congrFun hL i) j
  have hP (i j : Label B) :
      (V * diagProj ({k} : Finset (Label B)) * Vᴴ) i j = V i k * star (V j k) := by
    rw [Matrix.mul_apply]
    simp [diagProj, Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_ite]
  rw [hP] at he
  simpa [Matrix.diagonal_apply_ne _ hij] using he

omit [Fintype B] [Nonempty B] in
private theorem phase_column_ne_and_support
    (H V : BusMat B) (c : ℂ) (k i j : Label B) (hij : i ≠ j)
    (hi : V i k ≠ 0) (hj : V j k ≠ 0) (hd : ∀ x, H x x = 0)
    (h : ∀ x y, x ≠ y → V x k * star (V y k) = c * H x y) :
    c ≠ 0 ∧ ∀ x, (∃ y, H x y ≠ 0) ↔ V x k ≠ 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hi (star_ne_zero.mpr hj) (by rw [h i j hij, zero_mul])
  refine ⟨hc, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    have hxy : x ≠ y := by rintro rfl; exact hy (hd x)
    exact left_ne_zero_of_mul (by rw [h x y hxy]; exact mul_ne_zero hc hy)
  · intro hx
    by_cases he : x = i
    · subst x
      refine ⟨j, right_ne_zero_of_mul (a := c) ?_⟩
      rw [← h i j hij]
      exact mul_ne_zero hi (star_ne_zero.mpr hj)
    · refine ⟨i, right_ne_zero_of_mul (a := c) ?_⟩
      rw [← h x i he]
      exact mul_ne_zero hx (star_ne_zero.mpr hi)

omit [Nonempty B] in
private theorem second_mixed_column (V : BusMat B) (hV : V * Vᴴ = 1)
    (k i j : Label B) (hij : i ≠ j) (hi : V i k ≠ 0) (hj : V j k ≠ 0) :
    ∃ l, l ≠ k ∧ V i l ≠ 0 ∧ V j l ≠ 0 := by
  have hsum : ∑ l, V i l * star (V j l) = 0 := by
    have he := congrFun (congrFun hV i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hij] using he
  by_contra! h
  rw [Finset.sum_eq_single k] at hsum
  · exact mul_ne_zero hi (star_ne_zero.mpr hj) hsum
  · intro l _ hl
    by_cases hz : V i l = 0
    · rw [hz, zero_mul]
    · rw [h l hl hz, star_zero, mul_zero]
  · simp

omit [Nonempty B] in
private theorem phase_support_pair
    (H V : BusMat B) (hd : ∀ i, H i i = 0)
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hPhase : ∀ k, ∃ c : ℂ, ∀ i j, i ≠ j → V i k * star (V j k) = c * H i j)
    (k i j : Label B) (hij : i ≠ j) (hi : V i k ≠ 0) (hj : V j k ≠ 0) :
    ∀ x, (∃ y, H x y ≠ 0) ↔ x = i ∨ x = j := by
  obtain ⟨l, hlk, hil, hjl⟩ := second_mixed_column V hV.2 k i j hij hi hj
  obtain ⟨c,hc⟩ := hPhase k
  obtain ⟨d,he⟩ := hPhase l
  obtain ⟨hc0,hck⟩ := phase_column_ne_and_support H V c k i j hij hi hj hd hc
  obtain ⟨hd0,hel⟩ := phase_column_ne_and_support H V d l i j hij hil hjl hd he
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · by_contra! hne
    have hThird (a b t : Label B) (hat : a ≠ t) (hbt : b ≠ t)
        (ht : (∃ y, H t y ≠ 0)) :
        V a l * V b k = V b l * V a k := by
      have hEq (p : Label B) (hp : p ≠ t) :
          V p l * (c * star (V t l)) = V p k * (d * star (V t k)) := by
        calc
          _ = c * (V p l * star (V t l)) := by ring
          _ = d * (V p k * star (V t k)) := by rw [he p t hp, hc p t hp]; ring
          _ = _ := by ring
      apply mul_right_cancel₀ (mul_ne_zero hc0 (star_ne_zero.mpr ((hel t).mp ht)))
      calc
        _ = (V a l * (c * star (V t l))) * V b k := by ring
        _ = (V b l * (c * star (V t l))) * V a k := by rw [hEq a hat, hEq b hbt]; ring
        _ = _ := by ring
    have hiS := (hck i).mpr hi
    have hjS := (hck j).mpr hj
    have hIJ := hThird j i x (Ne.symm hne.2) (Ne.symm hne.1) hx
    have hCol (a : Label B) : V a l * V i k = V i l * V a k := by
      by_cases hai : a = i
      · subst a; rfl
      by_cases haj : a = j
      · subst a; exact hIJ
      exact hThird a i j haj hij hjS
    have hOrtho : ∑ a, star (V a k) * V a l = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hlk.symm]
        using congrFun (congrFun hV.1 k) l
    have hNorm : ∑ a, star (V a k) * V a k = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hV.1 k) k
    apply hil
    calc
      V i l = (∑ a, star (V a k) * V a k) * V i l := by rw [hNorm, one_mul]
      _ = (∑ a, star (V a k) * V a l) * V i k := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = star (V a k) * (V i l * V a k) := by ring
          _ = _ := by rw [← hCol a]; ring
      _ = 0 := by rw [hOrtho, zero_mul]
  · rintro (rfl | rfl)
    · exact (hck _).mpr hi
    · exact (hck _).mpr hj

open private diagFactor_apply from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

omit [Nonempty B] in
private theorem unitary_ne_zero (U : QMat) (h : U * Uᴴ = 1) : U ≠ 0 := by
  rintro rfl
  simp at h

omit [Nonempty B] in
private theorem adjoint_factor_support
    (g : SiteGate B) (V W : BusMat B) (U A : Label B → QMat)
    (hg : g = ((1 : QMat) ⊗ₖ V) * diagControlledA U)
    (ha : gᴴ = ((1 : QMat) ⊗ₖ W) * diagControlledA A)
    (hu : ∀ i, U i ≠ 0) (hA : ∀ i, A i ≠ 0) (k i : Label B) :
    W i k ≠ 0 ↔ V k i ≠ 0 := by
  have hBlock : W i k • A k = star (V k i) • (U i)ᴴ := by
    ext a b
    have e := congrFun (congrFun ha (a,i)) (b,k)
    rw [Matrix.conjTranspose_apply, hg, diagFactor_apply, diagFactor_apply, star_mul'] at e
    simpa [mul_comm, Matrix.conjTranspose_apply] using e.symm
  rw [← not_iff_not, not_ne_iff, not_ne_iff]
  constructor
  · intro h
    rw [h, zero_smul, eq_comm, smul_eq_zero] at hBlock
    exact star_eq_zero.mp (hBlock.resolve_right (by simpa using hu i))
  · intro h
    rw [h, star_zero, zero_smul, smul_eq_zero] at hBlock
    exact hBlock.resolve_right (hA k)

private theorem full_site_factor_adjoint
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (ho : x.1 ≠ y.1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      (∃ (W : BusMat B) (A : Label B → QMat),
        (∀ i, A i * (A i)ᴴ = 1) ∧
        gᴴ = ((1 : QMat) ⊗ₖ W) * diagControlledA A) := by
  obtain ⟨V,U,hV,hU,hg'⟩ :=
    ctx_full_siteB_gate_factorization ctx H hH hd hk hFull hr x y ho he g hg
  have ha : localLiftB gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨W,A,_,hA,ha'⟩ :=
    ctx_full_siteB_gate_factorization ctx H hH hd hk hFull hr x y ho he gᴴ ha
  exact ⟨V,U,hV,hU,hg',W,A,fun i => (hA i).2,ha'⟩

/-- For every finite bus, a mixed full-site column forces the entire phase
support to be the two endpoints of the given cross-order edge. The mixing
forms a full two-by-two block at those very labels, with proportional Bob
controls. -/
theorem ctx_IG_full_siteB_single_edge_rigidity
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (ho : x.1 ≠ y.1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ((∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0) ∨
        ((∀ z, (∃ t, H z t ≠ 0) ↔ z = x ∨ z = y) ∧
          (∀ z, V z x ≠ 0 ↔ z = x ∨ z = y) ∧
          (∀ z, V z y ≠ 0 ↔ z = x ∨ z = y) ∧
          ∃ u : ℂ, U y = u • U x)) := by
  obtain ⟨V,U,hV,hU,hg',W,A,hA,ha⟩ :=
    full_site_factor_adjoint ctx H hH hd hk hFull hr x y ho he g hg
  refine ⟨V,U,hV,hU,hg',?_⟩
  by_cases hMono : ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0
  · exact Or.inl hMono
  push_neg at hMono
  obtain ⟨k,i,j,hij,hik,hjk⟩ := hMono
  have hxy : x ≠ y := fun h => ho (congrArg Prod.fst h)
  have hH0 : H ≠ 0 := fun e => he (by rw [e]; rfl)
  have hPhase := phase_columns ctx H hH hd hH0 hk V U (fun i => (hU i).2)
    (hg' ▸ hg)
  have hyx : H y x ≠ 0 := by
    intro hz
    apply he
    have h := congrFun (congrFun hH.eq x) y
    simpa [Matrix.conjTranspose_apply, hz] using h.symm
  have hxS : ∃ z, H x z ≠ 0 := ⟨y,he⟩
  have hyS : ∃ z, H y z ≠ 0 := ⟨x,hyx⟩
  obtain ⟨c,hc⟩ := hPhase k
  have hkS := (phase_column_ne_and_support H V c k i j hij hik hjk hd hc).2
  have hxk := (hkS x).mp hxS
  have hyk := (hkS y).mp hyS
  have hPair := phase_support_pair H V hd hV hPhase k x y hxy hxk hyk
  obtain ⟨l,hlk,hxl,hyl⟩ := second_mixed_column V hV.2 k x y hxy hxk hyk
  have hVSupport (z t : Label B) := adjoint_factor_support g V W U A hg' ha
    (fun i => unitary_ne_zero _ (hU i).2) (fun i => unitary_ne_zero _ (hA i)) z t
  have haMem : localLiftB gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨d,he'⟩ := phase_columns ctx H hH hd hH0 hk W A hA (ha ▸ haMem) x
  have hRow := (phase_column_ne_and_support H W d x k l hlk.symm
    ((hVSupport x k).mpr hxk) ((hVSupport x l).mpr hxl) hd he').2
  have hkl (t : Label B) (ht : V x t ≠ 0) : t = x ∨ t = y :=
    (hPair t).mp ((hRow t).mpr ((hVSupport x t).mpr ht))
  have hCol (t : Label B) (htx : V x t ≠ 0) (hty : V y t ≠ 0) (z : Label B) :
      V z t ≠ 0 ↔ z = x ∨ z = y := by
    obtain ⟨e,hh⟩ := hPhase t
    exact ((phase_column_ne_and_support H V e t x y hxy htx hty hd hh).2 z).symm.trans
      (hPair z)
  have hCols : (∀ z, V z x ≠ 0 ↔ z = x ∨ z = y) ∧
      (∀ z, V z y ≠ 0 ↔ z = x ∨ z = y) := by
    rcases hkl k hxk with rfl | rfl
    · rcases hkl l hxl with rfl | rfl
      · exact (hlk rfl).elim
      · exact ⟨hCol _ hxk hyk,hCol _ hxl hyl⟩
    · rcases hkl l hxl with rfl | rfl
      · exact ⟨hCol _ hxl hyl,hCol _ hxk hyk⟩
      · exact (hlk rfl).elim
  exact Or.inr ⟨hPair,hCols.1,hCols.2,
    proportional_controls_of_adjoint_factorization g V W U A hg' ha x y x
      ((hCols.2 x).mpr (Or.inl rfl)) ((hCols.1 x).mpr (Or.inl rfl))
      (unitary_ne_zero _ (hU x).2)⟩

/-- Three distinct incident labels suffice for monomiality, including clique
phases. The parameters refer to the unchanged terminal kernel. -/
theorem ctx_IG_full_siteB_column_monomial
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y z : Label B) (ho : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : ∃ t, H z t ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0 := by
  obtain ⟨V,U,hV,hU,hg',h⟩ :=
    ctx_IG_full_siteB_single_edge_rigidity ctx H hH hd hk hFull hr x y ho he g hg
  refine ⟨V,U,hV,hU,hg',h.resolve_right ?_⟩
  exact fun h => ((h.1 z).mp hz).elim hzx hzy

open private matterBlock matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private temporal_conj_block temporal_branch_unitary two_qubit_kronecker_pow
  local_power_adjoint_mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private matterBlock_single_conjugation inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private orderMatter temporalInput unitary_relative_commute_of_conjugation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose

/-- The relative local clock at the stated power, with the second order
used as the reference frame. -/
def relativeClock (L : Qubit → QMat) (m : ℕ) : QMat :=
  (L 1 ^ m)ᴴ * L 0 ^ m

/-- The rotated difference of the two cross-order source rectangles. -/
def crossSkew (ctx : QuantumContext B) (U : QMat) (n : ℕ) : Matter :=
  ((1 : QMat) ⊗ₖ U) * (clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n) *
    ((1 : QMat) ⊗ₖ U)ᴴ

private theorem temporal_single (ctx : QuantumContext B) (n : ℕ) (i j : Label B) :
    temporalInput ctx n (Matrix.single i j 1) =
      clockedMatter ctx i.1 j.1 n ⊗ₖ Matrix.single i j 1 := by
  ext ⟨p,k⟩ ⟨q,l⟩
  change matterBlock (temporalInput ctx n (Matrix.single i j 1)) k l p q =
    matterBlock (clockedMatter ctx i.1 j.1 n ⊗ₖ Matrix.single i j 1) k l p q
  have e := temporal_conj_block ctx n (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) k l
  change matterBlock (temporalInput ctx n (Matrix.single i j 1)) k l = _ at e
  rw [e, matterBlock_kronecker, matterBlock_kronecker]
  by_cases h : (k,l) = (i,j)
  · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    simp [clockedMatter]
  · have hz : (Matrix.single i j (1 : ℂ)) k l = 0 :=
      Matrix.single_apply_of_ne i j _ k l (fun e => h (Prod.ext e.1.symm e.2.symm))
    simp [hz]

omit [Nonempty B] in
private theorem factored_matter_block (V : BusMat B) (U : Label B → QMat)
    (k i : Label B) :
    matterBlock (localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U)) k i =
      V k i • ((1 : QMat) ⊗ₖ U i) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ((a,b),k) ((c,d),i) = _
  rw [HeadlineShadowGQFTExclusion.localLiftB_apply, diagFactor_apply]
  by_cases h : a = c <;>
    simp [Matrix.kroneckerMap_apply, h, mul_left_comm]

private theorem phase_pair_probe (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hxy : x ≠ y) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T
      (H x y • Matrix.single x y 1 - H y x • Matrix.single y x 1) := by
  apply (hk _).mpr
  constructor
  · intro i
    simp [show ¬ (x = i ∧ y = i) from fun h => hxy (h.1.trans h.2.symm),
      show ¬ (y = i ∧ x = i) from fun h => hxy (h.2.trans h.1.symm)]
  · rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul]
    have h (i j : Label B) : (H * Matrix.single i j 1).trace = H j i := by
      simp [Matrix.trace_mul_single]
    rw [h, h]
    simp [mul_comm]

/-- An admitted mixing block on a cross-order edge obeys the full-matter
commutant relation for every left and right temporal power. -/
theorem ctx_IG_single_edge_two_sided_clock_commutes
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (V : BusMat B) (U : Label B → QMat)
    (hg : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G)
    (hUnit : (U x)ᴴ * U x = 1) (u : ℂ) (hu : U y = u • U x)
    (hu0 : u ≠ 0) (hxx : V x x ≠ 0) (hxy : V x y ≠ 0)
    (hSupport : ∀ k, V k x ≠ 0 → k = x ∨ k = y)
    (m n : ℕ) :
    Commute (crossSkew ctx (U x) n) (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m) := by
  let W := localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U)
  let X : BusMat B := H x y • Matrix.single x y 1 - H y x • Matrix.single y x 1
  let F : Matter := (1 : QMat) ⊗ₖ U x
  let a (k : Label B) := V k x
  let b (k : Label B) := V k y * u
  let c (k : Label B) := H x y * a k * star (b k)
  let d (k : Label B) := H y x * b k * star (a k)
  let Y (r : ℕ) := W * temporalInput ctx r X * Wᴴ
  have hnxy : x ≠ y := by
    intro e
    have hh : (0 : Qubit) = 1 := hx.symm.trans ((congrArg Prod.fst e).trans hy)
    exact zero_ne_one hh
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    phase_pair_probe ctx H hk x y hnxy
  have hBlock (r : ℕ) (k : Label B) :
      matterBlock (Y r) k k =
        c k • (F * clockedMatter ctx 0 1 r * Fᴴ) -
          d k • (F * clockedMatter ctx 1 0 r * Fᴴ) := by
    have hL (i j : Label B) (r : ℕ) (z : ℂ) :
        temporalInput ctx r (z • Matrix.single i j 1) =
          z • (clockedMatter ctx i.1 j.1 r ⊗ₖ Matrix.single i j 1) := by
      dsimp only [temporalInput]
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, ← temporal_single]
    have hSplit : temporalInput ctx r X =
        H x y • (clockedMatter ctx 0 1 r ⊗ₖ Matrix.single x y 1) -
          H y x • (clockedMatter ctx 1 0 r ⊗ₖ Matrix.single y x 1) := by
      simp only [X, temporalInput, sub_eq_add_neg, ← neg_smul, Matrix.kronecker_add,
        Matrix.mul_add, Matrix.add_mul]
      change temporalInput ctx r (H x y • Matrix.single x y 1) +
        temporalInput ctx r (-H y x • Matrix.single y x 1) = _
      rw [hL, hL, hx, hy, neg_smul]
    have hW₁ : matterBlock W k x = a k • F := factored_matter_block V U k x
    have hW₂ : matterBlock W k y = b k • F := by
      dsimp only [W, b, F]
      rw [factored_matter_block, hu, Matrix.kronecker_smul, smul_smul]
    rw [show Y r = W * temporalInput ctx r X * Wᴴ from rfl, hSplit, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    change H x y • matterBlock (W * (_ ⊗ₖ Matrix.single x y 1) * Wᴴ) k k -
      H y x • matterBlock (W * (_ ⊗ₖ Matrix.single y x 1) * Wᴴ) k k = _
    rw [matterBlock_single_conjugation, matterBlock_single_conjugation, hW₁, hW₂]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      c, d, mul_assoc]
    rw [mul_comm (star (b k)) (a k), mul_comm (star (a k)) (b k)]
  have hcd : c x = d x := by
    have h0 := ctx_right_temporal_label_population_zero ctx W hg X hX 0 x
    change (matterBlock (Y 0) x x).trace = 0 at h0
    have hF : Fᴴ * F = 1 := by
      dsimp only [F]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hUnit, Matrix.one_kronecker_one]
    have ht : (F * ctx.ω.matrix * Fᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hF, Matrix.one_mul, ctx.ω.trace_one]
    simpa only [hBlock, clockedMatter, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, ht, smul_eq_mul, mul_one,
      sub_eq_zero] using h0
  have hFirst : orderMatter (Y n) 0 = c x • crossSkew ctx (U x) n := by
    rw [show orderMatter (Y n) 0 = ∑ j : B, matterBlock (Y n) (0,j) (0,j) from rfl,
      Finset.sum_eq_single x.2]
    · have h : (0,x.2) = x := Prod.ext hx.symm rfl
      rw [h, hBlock, ← hcd, ← smul_sub]
      simp only [crossSkew, F, Matrix.mul_sub, Matrix.sub_mul]
    · intro j _ hj
      have hzero : a (0,j) = 0 := by
        by_contra h
        rcases hSupport (0,j) h with e | e
        · exact hj (congrArg Prod.snd e)
        · exact zero_ne_one ((congrArg Prod.fst e).trans hy)
      rw [hBlock]
      simp [c, d, hzero]
    · simp
  have hFirstNeg := (ctx_two_sided_order_commute ctx W hg X hX m n).1
  have hSum := ctx_two_sided_order_sum ctx W hg X hX m n
  change (∑ t : Qubit, (ctx.LA t ⊗ₖ ctx.LB t) ^ m * orderMatter (Y n) t *
    ((ctx.LA t ⊗ₖ ctx.LB t) ^ m)ᴴ) = 0 at hSum
  change orderMatter (Y n) 1 = -orderMatter (Y n) 0 at hFirstNeg
  rw [Fin.sum_univ_two, hFirstNeg, hFirst, mul_neg, neg_mul, ← sub_eq_add_neg] at hSum
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub] at hSum
  have hc0 : c x ≠ 0 := mul_ne_zero (mul_ne_zero he hxx)
    (star_ne_zero.mpr (mul_ne_zero hxy hu0))
  have hEq := sub_eq_zero.mp ((smul_eq_zero.mp hSum).resolve_left hc0)
  have hComm := unitary_relative_commute_of_conjugation _ _ (crossSkew ctx (U x) n)
    (temporal_branch_unitary ctx 1 m).1 (temporal_branch_unitary ctx 0 m).1 hEq.symm
  simpa only [relativeClock, two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul] using hComm

open private qubit_nonscalar_unitary_eigenbasis from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private frame_eigenvalues_unit siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_spectator siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private theorem qubit_unitary_diagonal_frame (U : QMat) (hU : Uᴴ * U = 1) :
    ∃ (Q : QMat) (eigs : Qubit → ℂ), Qᴴ * Q = 1 ∧
      U = Q * Matrix.diagonal eigs * Qᴴ := by
  by_cases hScalar : ∃ s : ℂ, U = s • (1 : QMat)
  · obtain ⟨s, hs⟩ := hScalar
    refine ⟨1, fun _ => s, by simp, ?_⟩
    rw [hs, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases he : i = j <;> simp [he]
  · push_neg at hScalar
    obtain ⟨u,eigs,hSum,hRay⟩ := qubit_nonscalar_unitary_eigenbasis U hU hScalar
    let Q : QMat := fun i j => u j i
    have hQR : Q * Qᴴ = 1 := by
      ext i j
      have he := congrFun (congrFun hSum i) j
      simpa only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply, Pi.star_apply, Q] using he
    have hV : U * Q = Q * Matrix.diagonal eigs := by
      ext i j
      have he := congrFun (hRay j) i
      rw [Matrix.mul_diagonal]
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Q, mul_comm] using he
    refine ⟨Q,eigs,mul_eq_one_comm.mp hQR,?_⟩
    rw [← hV, Matrix.mul_assoc, hQR, Matrix.mul_one]

private theorem relativeClock_unitary (L : Qubit → QMat)
    (hL : ∀ t, (L t)ᴴ * L t = 1) (m : ℕ) :
    (relativeClock L m)ᴴ * relativeClock L m = 1 := by
  have h₀ := local_power_adjoint_mul _ (hL 0) m
  have h₁ := mul_eq_one_comm.mp (local_power_adjoint_mul _ (hL 1) m)
  simp only [relativeClock, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (L 1 ^ m), h₁, Matrix.one_mul, h₀]

private theorem cross_rank_le_six_of_diagonal_skew
    (ctx : QuantumContext B) (C : QMat) (hC : Cᴴ * C = 1)
    (hDiag : ∀ (n : ℕ) (i j : Qubit),
      (C * (siteBSlice (clockedMatter ctx 0 1 n) i j -
        siteBSlice (clockedMatter ctx 1 0 n) i j) * Cᴴ) 0 1 = 0 ∧
      (C * (siteBSlice (clockedMatter ctx 0 1 n) i j -
        siteBSlice (clockedMatter ctx 1 0 n) i j) * Cᴴ) 1 0 = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let off : QMat →ₗ[ℂ] (Qubit → ℂ) :=
    { toFun := fun A i => if i = 0 then A 0 1 else A 1 0
      map_add' := fun A B => by ext i; fin_cases i <;> simp
      map_smul' := fun a A => by ext i; fin_cases i <;> simp }
  let F : QMat × QMat →ₗ[ℂ] (Qubit → ℂ) :=
    off.comp ((LinearMap.mulRight ℂ Cᴴ).comp ((LinearMap.mulLeft ℂ C).comp
      (LinearMap.fst ℂ QMat QMat - LinearMap.snd ℂ QMat QMat)))
  have hF (M N : QMat) : F (M,N) = off (C * (M - N) * Cᴴ) := rfl
  have hSurj : Function.Surjective F := by
    intro f
    let M : QMat := !![0, f 0; f 1, 0]
    have hC' := mul_eq_one_comm.mp hC
    refine ⟨(Cᴴ * M * C, 0), ?_⟩
    rw [hF, sub_zero, ← Matrix.mul_assoc C, ← Matrix.mul_assoc C, hC', Matrix.one_mul,
      Matrix.mul_assoc M, hC', Matrix.mul_one]
    ext i
    fin_cases i <;> simp [off, M]
  have hRange : Module.finrank ℂ (LinearMap.range F) = 2 := by
    rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hDomain : Module.finrank ℂ (QMat × QMat) = 8 := by
    norm_num [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin]
  have hDim := F.finrank_range_add_finrank_ker
  rw [hRange, hDomain] at hDim
  have hLe : crossRectangleImage ctx ≤ LinearMap.ker F := by
    rw [crossRectangleImage, coupledClockSliceSubspace, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨⟨n,i,j⟩,rfl⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change F (siteBSlice (clockedMatter ctx 0 1 n) i j,
      siteBSlice (clockedMatter ctx 1 0 n) i j) = 0
    rw [hF]
    ext k
    fin_cases k
    · exact (hDiag n i j).1
    · exact (hDiag n i j).2
  have hKer : Module.finrank ℂ (LinearMap.ker F) = 6 :=
    Nat.add_left_cancel (show 2 + Module.finrank ℂ (LinearMap.ker F) = 2 + 6 from hDim)
  exact (Submodule.finrank_mono hLe).trans_eq hKer

private theorem framed_joint_commute (A B : QMat) (a b : Qubit → ℂ)
    (P Q : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (hA : A = P * Matrix.diagonal a * Pᴴ) (hB : B = Q * Matrix.diagonal b * Qᴴ)
    (X : Matter) (h : Commute X (A ⊗ₖ B)) :
    Commute ((P ⊗ₖ Q)ᴴ * X * (P ⊗ₖ Q)) (Matrix.diagonal a ⊗ₖ Matrix.diagonal b) := by
  let E : Matter := P ⊗ₖ Q
  let K : Matter := Matrix.diagonal a ⊗ₖ Matrix.diagonal b
  have hE : Eᴴ * E = 1 := by
    rw [show E = P ⊗ₖ Q from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.one_kronecker_one]
  have hK : A ⊗ₖ B = E * K * Eᴴ := by
    rw [hA, hB, show E = P ⊗ₖ Q from rfl, Matrix.conjTranspose_kronecker]
    simp only [K, Matrix.mul_kronecker_mul]
  have hLeft : (A ⊗ₖ B) * E = E * K := by rw [hK, Matrix.mul_assoc, Matrix.mul_assoc, hE, Matrix.mul_one]
  have hRight : Eᴴ * (A ⊗ₖ B) = K * Eᴴ := by
    rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, Matrix.one_mul]
  show (Eᴴ * X * E) * K = K * (Eᴴ * X * E)
  calc
    _ = Eᴴ * (X * ((A ⊗ₖ B) * E)) := by rw [hLeft]; simp only [Matrix.mul_assoc]
    _ = Eᴴ * (((A ⊗ₖ B) * X) * E) := by rw [← Matrix.mul_assoc X, h.eq]
    _ = (Eᴴ * (A ⊗ₖ B)) * X * E := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hRight]; simp only [Matrix.mul_assoc]

/-- If all two-sided commutators vanish, the nonscalar Bob relative clock
has the same eigenvalue ratio as Alice up to exchange of eigenvalues.
The two possible Alice index orders implement inversion. -/
theorem relative_clock_spectrum_lock
    (ctx : QuantumContext B) (U : QMat) (hU : Uᴴ * U = 1)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx)) (m : ℕ)
    (hComm : ∀ n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hNon : ∀ z : ℂ, relativeClock ctx.LB m ≠ z • (1 : QMat)) :
    ∃ (P Q : QMat) (a b : Qubit → ℂ),
      Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧
      relativeClock ctx.LA m = P * Matrix.diagonal a * Pᴴ ∧
      relativeClock ctx.LB m = Q * Matrix.diagonal b * Qᴴ ∧
      (∀ t, a t ≠ 0 ∧ b t ≠ 0) ∧ b 0 ≠ b 1 ∧
      ∃ i j : Qubit, i ≠ j ∧ a i / a j = b 0 / b 1 := by
  let A := relativeClock ctx.LA m
  let Bc := relativeClock ctx.LB m
  have hAu : Aᴴ * A = 1 := relativeClock_unitary _ (fun t => (ctx.hLA_unit t).1) m
  have hBu : Bcᴴ * Bc = 1 := relativeClock_unitary _ (fun t => (ctx.hLB_unit t).1) m
  obtain ⟨P,a,hP,hA⟩ := qubit_unitary_diagonal_frame A hAu
  obtain ⟨Q,b,hQ,hB⟩ := qubit_unitary_diagonal_frame Bc hBu
  have hAn := frame_eigenvalues_unit _ _ hP (mul_eq_one_comm.mp hAu) _ hA
  have hBn := frame_eigenvalues_unit _ _ hQ (mul_eq_one_comm.mp hBu) _ hB
  have ha0 (t : Qubit) : a t ≠ 0 := fun h => by simpa [h] using hAn t
  have hb0 (t : Qubit) : b t ≠ 0 := fun h => by simpa [h] using hBn t
  have hBne : b 0 ≠ b 1 := by
    intro he
    apply hNon (b 0)
    change Bc = _
    have hD : Matrix.diagonal b = b 0 • (1 : QMat) := by
      ext i j
      by_cases hij : i = j
      · subst j
        fin_cases i <;> simp [he]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hB, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp hQ]
  refine ⟨P,Q,a,b,hP,hQ,hA,hB,fun t => ⟨ha0 t,hb0 t⟩,hBne,?_⟩
  by_contra! hNo
  have hSpect (s t : Qubit) : a s * b 0 ≠ a t * b 1 := by
    intro he
    by_cases hst : s = t
    · subst t
      exact hBne (mul_left_cancel₀ (ha0 s) he)
    have hRatio : a t / a s = b 0 / b 1 := by
      apply (div_eq_div_iff (ha0 s) (hb0 1)).mpr
      simpa only [mul_comm (b 0) (a s)] using he.symm
    exact hNo t s (Ne.symm hst) hRatio
  let C := Qᴴ * U
  have hC : Cᴴ * C = 1 := by
    rw [show C = Qᴴ * U from rfl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Uᴴ * (Q * Qᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.mp hQ, Matrix.mul_one, hU]
  have hDiag (n : ℕ) (i j : Qubit) :
      (C * (siteBSlice (clockedMatter ctx 0 1 n) i j -
        siteBSlice (clockedMatter ctx 1 0 n) i j) * Cᴴ) 0 1 = 0 ∧
      (C * (siteBSlice (clockedMatter ctx 0 1 n) i j -
        siteBSlice (clockedMatter ctx 1 0 n) i j) * Cᴴ) 1 0 = 0 := by
    let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
    let E : Matter := P ⊗ₖ Q
    let M := Eᴴ * crossSkew ctx U n * E
    have hM := framed_joint_commute A Bc a b P Q hP hQ hA hB _ (hComm n)
    change M * (Matrix.diagonal a ⊗ₖ Matrix.diagonal b) =
      (Matrix.diagonal a ⊗ₖ Matrix.diagonal b) * M at hM
    rw [Matrix.diagonal_kronecker_diagonal] at hM
    have hOff (r s l k : Qubit) (hne : a r * b l ≠ a s * b k) :
        M (r,l) (s,k) = 0 := by
      have he := congrFun (congrFun hM (r,l)) (s,k)
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (M (r,l) (s,k))] at he
      by_contra hm
      exact hne (mul_right_cancel₀ hm he).symm
    have hMat : ((1 : QMat) ⊗ₖ C) * Z * (1 ⊗ₖ Cᴴ) =
        (P ⊗ₖ (1 : QMat)) * M * (Pᴴ ⊗ₖ (1 : QMat)) := by
      dsimp only [M, E, crossSkew, Z, C]
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      have hPP := mul_eq_one_comm.mp hP
      simp only [← Matrix.mul_kronecker_mul, hPP, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPP, Matrix.one_mul, Matrix.mul_one]
    have he := congrArg (fun X : Matter => siteBSlice X i j) hMat
    change siteBSlice (((1 : QMat) ⊗ₖ C) * Z * (1 ⊗ₖ Cᴴ)) i j =
      siteBSlice ((P ⊗ₖ (1 : QMat)) * M * (Pᴴ ⊗ₖ (1 : QMat))) i j at he
    rw [siteBSlice_active, siteBSlice_spectator] at he
    change C * (siteBSlice (clockedMatter ctx 0 1 n) i j -
      siteBSlice (clockedMatter ctx 1 0 n) i j) * Cᴴ = _ at he
    rw [he]
    constructor
    · simp [siteBSlice, hOff _ _ _ _ (hSpect _ _)]
    · simp [siteBSlice, hOff _ _ _ _ (Ne.symm (hSpect _ _))]
  have h6 := cross_rank_le_six_of_diagonal_skew ctx C hC hDiag
  omega

/-- The conclusion of the spectrum lock, with a diagonal frame at each site. -/
def RelativeClockSpectraMatch (A B : QMat) : Prop :=
  ∃ (P Q : QMat) (a b : Qubit → ℂ),
    Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧
    A = P * Matrix.diagonal a * Pᴴ ∧ B = Q * Matrix.diagonal b * Qᴴ ∧
    (∀ t, a t ≠ 0 ∧ b t ≠ 0) ∧ b 0 ≠ b 1 ∧
    ∃ i j : Qubit, i ≠ j ∧ a i / a j = b 0 / b 1

/-- The original admitted full-site gate is monomial or has one common
unitary on the cross-order phase edge and satisfies the clock lock
at every power. -/
theorem ctx_IG_full_siteB_monomial_or_clock_locked
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ((∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0) ∨
        ((∀ z, (∃ t, H z t ≠ 0) ↔ z = x ∨ z = y) ∧
          (∀ z, V z x ≠ 0 ↔ z = x ∨ z = y) ∧
          (∀ z, V z y ≠ 0 ↔ z = x ∨ z = y) ∧
          (∃ u : ℂ, star u * u = 1 ∧ U y = u • U x) ∧
          (∀ m n, Commute (crossSkew ctx (U x) n)
            (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m)) ∧
          (∀ m, (∀ z : ℂ, relativeClock ctx.LB m ≠ z • (1 : QMat)) →
            RelativeClockSpectraMatch (relativeClock ctx.LA m) (relativeClock ctx.LB m)))) := by
  have ho : x.1 ≠ y.1 := by rw [hx,hy]; exact zero_ne_one
  obtain ⟨V,U,hV,hU,hg',h⟩ :=
    ctx_IG_full_siteB_single_edge_rigidity ctx H hH hd hk hFull hr x y ho he g hg
  refine ⟨V,U,hV,hU,hg',?_⟩
  rcases h with h | ⟨hPhase,hxV,hyV,u,hu⟩
  · exact Or.inl h
  have hu0 : u ≠ 0 := by
    intro hz
    exact unitary_ne_zero _ (hU y).2 (by rw [hu,hz,zero_smul])
  have hc (m n : ℕ) := ctx_IG_single_edge_two_sided_clock_commutes ctx H hk x y hx hy he
    V U (hg' ▸ hg) (hU x).1 u hu hu0 ((hxV x).mpr (Or.inl rfl))
    ((hyV x).mpr (Or.inl rfl)) (fun k => (hxV k).mp) m n
  have huPhase : star u * u = 1 := by
    have h := (hU y).1
    rw [hu, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (hU x).1] at h
    have he := congrFun (congrFun h (0 : Qubit)) (0 : Qubit)
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using he
  exact Or.inr ⟨hPhase,hxV,hyV,⟨u,huPhase,hu⟩,hc,
    fun m => relative_clock_spectrum_lock ctx (U x) (hU x).1 hr m (hc m)⟩

open private localLiftB_mem_swap from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

/-- Site exchange gives full-site monomiality in GI under the same
three-vertex condition on the original phase support. -/
theorem ctx_GI_full_siteA_column_monomial
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y z : Label B) (ho : x.1 ≠ y.1) (he : H x y ≠ 0)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : ∃ t, H z t ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0 :=
  ctx_IG_full_siteB_column_monomial ctx.swap H hH hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull hr
    x y z ho he hzx hzy hz g (localLiftB_mem_swap ctx g hg)

/-- The GI clock lock is stated in the exchanged matter frame, so its
qubit-unitary factor acts on the original Site A. -/
theorem ctx_GI_full_siteA_monomial_or_clock_locked
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ((∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0) ∨
        ((∀ z, (∃ t, H z t ≠ 0) ↔ z = x ∨ z = y) ∧
          (∀ z, V z x ≠ 0 ↔ z = x ∨ z = y) ∧
          (∀ z, V z y ≠ 0 ↔ z = x ∨ z = y) ∧
          (∃ u : ℂ, star u * u = 1 ∧ U y = u • U x) ∧
          (∀ m n, Commute (crossSkew ctx.swap (U x) n)
            (relativeClock ctx.LB m ⊗ₖ relativeClock ctx.LA m)) ∧
          (∀ m, (∀ z : ℂ, relativeClock ctx.LA m ≠ z • (1 : QMat)) →
            RelativeClockSpectraMatch (relativeClock ctx.LB m) (relativeClock ctx.LA m)))) :=
  ctx_IG_full_siteB_monomial_or_clock_locked ctx.swap H hH hd
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull hr
    x y hx hy he g (localLiftB_mem_swap ctx g hg)

private theorem reduced_joint_conjugation (P U : QMat) (hU : Uᴴ * U = 1) (X : Matter) :
    partialTraceRight ((P ⊗ₖ U) * X * (P ⊗ₖ U)ᴴ) =
      P * partialTraceRight X * Pᴴ := by
  let Z := ((1 : QMat) ⊗ₖ U) * X * (1 ⊗ₖ Uᴴ)
  have hZ : (P ⊗ₖ U) * X * (P ⊗ₖ U)ᴴ =
      (P ⊗ₖ (1 : QMat)) * Z * (Pᴴ ⊗ₖ (1 : QMat)) := by
    simp only [Z, Matrix.conjTranspose_kronecker, ← Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hTr (W : Matter) (i j : Qubit) : partialTraceRight W i j = (siteBSlice W i j).trace := rfl
  ext i j
  rw [hZ, hTr, siteBSlice_spectator]
  simp only [Matrix.trace_sum, Matrix.trace_smul, Z, siteBSlice_active, Matrix.trace_mul_cycle,
    hU, Matrix.one_mul, ← hTr, smul_eq_mul]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- Tracing out Bob gives an Alice commutant test invariant under the
choice of the common Bob unitary, including at matched clock spectra. -/
theorem cross_skew_reduced_clock_commutes
    (ctx : QuantumContext B) (U : QMat) (hU : Uᴴ * U = 1) (m n : ℕ)
    (h : Commute (crossSkew ctx U n) (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m)) :
    Commute (partialTraceRight (clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n))
      (relativeClock ctx.LA m) := by
  let A := relativeClock ctx.LA m
  let C := relativeClock ctx.LB m
  let R : Matter := A ⊗ₖ C
  let Y := crossSkew ctx U n
  let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
  have hC : Cᴴ * C = 1 := relativeClock_unitary _ (fun t => (ctx.hLB_unit t).1) m
  have hA : Aᴴ * A = 1 := relativeClock_unitary _ (fun t => (ctx.hLA_unit t).1) m
  have hR : R * Rᴴ = 1 := by
    apply mul_eq_one_comm.mp
    rw [show R = A ⊗ₖ C from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hA, hC, Matrix.one_kronecker_one]
  have hc : Y * R = R * Y := h.eq
  have hFixed : R * Y * Rᴴ = Y := by rw [← hc, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hReduced : partialTraceRight Y = partialTraceRight Z := by
    change partialTraceRight (((1 : QMat) ⊗ₖ U) * Z * ((1 : QMat) ⊗ₖ U)ᴴ) = _
    rw [reduced_joint_conjugation 1 U hU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have he := congrArg (fun W : Matter => (partialTraceRight W : QMat)) hFixed
  change partialTraceRight ((A ⊗ₖ C) * Y * (A ⊗ₖ C)ᴴ) = partialTraceRight Y at he
  rw [reduced_joint_conjugation A C hC, hReduced] at he
  have hEq : (1 : QMat) * partialTraceRight Z * (1 : QMat)ᴴ =
      A * partialTraceRight Z * Aᴴ := by
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using he.symm
  have hComm := unitary_relative_commute_of_conjugation 1 A (partialTraceRight Z)
    (by simp only [Matrix.conjTranspose_one, Matrix.one_mul]) hA hEq
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul] using hComm

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1Mixed HeadlineShadowGQuantumB2NativeR1MixedClose
open HeadlineShadowGQuantumB2NativeR1MixedFinish HeadlineShadowGQuantumB2NativeR1MixedMaster
open HeadlineShadowGQuantumB2NativeR1MixedCloseAll

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_single_conjugation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private orderMatter temporalInput from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

-- The mixed endpoint population reads a nonzero multiple of the same skew trace.
private theorem ctx_IG_mixed_edge_crossSkew_trace_zero
    (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (V : BusMat B) (U : Label B → QMat)
    (hg : localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) ∈ ctx.G)
    (hUnit : (U x)ᴴ * U x = 1) (u : ℂ) (hu : U y = u • U x)
    (hu0 : u ≠ 0) (hxx : V x x ≠ 0) (hxy : V x y ≠ 0)
    (hSupport : ∀ k, V k x ≠ 0 → k = x ∨ k = y)
    (n : ℕ) : (crossSkew ctx (U x) n).trace = 0 := by
  let W := localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U)
  let X : BusMat B := H x y • Matrix.single x y 1 - H y x • Matrix.single y x 1
  let F : Matter := (1 : QMat) ⊗ₖ U x
  let a (k : Label B) := V k x
  let b (k : Label B) := V k y * u
  let c (k : Label B) := H x y * a k * star (b k)
  let d (k : Label B) := H y x * b k * star (a k)
  let Y (r : ℕ) := W * temporalInput ctx r X * Wᴴ
  have hnxy : x ≠ y := by
    intro e
    have hh : (0 : Qubit) = 1 := hx.symm.trans ((congrArg Prod.fst e).trans hy)
    exact zero_ne_one hh
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    phase_pair_probe ctx H hk x y hnxy
  have hBlock (r : ℕ) (k : Label B) :
      matterBlock (Y r) k k =
        c k • (F * clockedMatter ctx 0 1 r * Fᴴ) -
          d k • (F * clockedMatter ctx 1 0 r * Fᴴ) := by
    have hL (i j : Label B) (r : ℕ) (z : ℂ) :
        temporalInput ctx r (z • Matrix.single i j 1) =
          z • (clockedMatter ctx i.1 j.1 r ⊗ₖ Matrix.single i j 1) := by
      dsimp only [temporalInput]
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, ← temporal_single]
    have hSplit : temporalInput ctx r X =
        H x y • (clockedMatter ctx 0 1 r ⊗ₖ Matrix.single x y 1) -
          H y x • (clockedMatter ctx 1 0 r ⊗ₖ Matrix.single y x 1) := by
      simp only [X, temporalInput, sub_eq_add_neg, ← neg_smul, Matrix.kronecker_add,
        Matrix.mul_add, Matrix.add_mul]
      change temporalInput ctx r (H x y • Matrix.single x y 1) +
        temporalInput ctx r (-H y x • Matrix.single y x 1) = _
      rw [hL, hL, hx, hy, neg_smul]
    have hW₁ : matterBlock W k x = a k • F := factored_matter_block V U k x
    have hW₂ : matterBlock W k y = b k • F := by
      dsimp only [W, b, F]
      rw [factored_matter_block, hu, Matrix.kronecker_smul, smul_smul]
    rw [show Y r = W * temporalInput ctx r X * Wᴴ from rfl, hSplit, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    change H x y • matterBlock (W * (_ ⊗ₖ Matrix.single x y 1) * Wᴴ) k k -
      H y x • matterBlock (W * (_ ⊗ₖ Matrix.single y x 1) * Wᴴ) k k = _
    rw [matterBlock_single_conjugation, matterBlock_single_conjugation, hW₁, hW₂]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      c, d, mul_assoc]
    rw [mul_comm (star (b k)) (a k), mul_comm (star (a k)) (b k)]
  have hcd : c x = d x := by
    have h0 := ctx_right_temporal_label_population_zero ctx W hg X hX 0 x
    change (matterBlock (Y 0) x x).trace = 0 at h0
    have hF : Fᴴ * F = 1 := by
      dsimp only [F]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hUnit, Matrix.one_kronecker_one]
    have ht : (F * ctx.ω.matrix * Fᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hF, Matrix.one_mul, ctx.ω.trace_one]
    simpa only [hBlock, clockedMatter, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, ht, smul_eq_mul, mul_one,
      sub_eq_zero] using h0
  have hFirst : orderMatter (Y n) 0 = c x • crossSkew ctx (U x) n := by
    rw [show orderMatter (Y n) 0 = ∑ j : B, matterBlock (Y n) (0,j) (0,j) from rfl,
      Finset.sum_eq_single x.2]
    · have h : (0,x.2) = x := Prod.ext hx.symm rfl
      rw [h, hBlock, ← hcd, ← smul_sub]
      simp only [crossSkew, F, Matrix.mul_sub, Matrix.sub_mul]
    · intro j _ hj
      have hzero : a (0,j) = 0 := by
        by_contra h
        rcases hSupport (0,j) h with e | e
        · exact hj (congrArg Prod.snd e)
        · exact zero_ne_one ((congrArg Prod.fst e).trans hy)
      rw [hBlock]
      simp [c, d, hzero]
    · simp
  have h0 := ctx_two_sided_order_trace ctx W hg X hX n 0
  change (orderMatter (Y n) 0).trace = 0 at h0
  rw [hFirst, Matrix.trace_smul] at h0
  have hc0 : c x ≠ 0 := mul_ne_zero (mul_ne_zero he hxx)
    (star_ne_zero.mpr (mul_ne_zero hxy hu0))
  exact (smul_eq_zero.mp h0).resolve_left hc0

-- Difference of the two rectangles has kernel contained in the diagonal pair space.
private theorem paired_cross_rank_le_six
    (ctx : QuantumContext B) (S : Submodule ℂ QMat)
    (hS : Module.finrank ℂ S ≤ 2)
    (hs : ∀ (n : ℕ) (i j : Qubit),
      siteBSlice (clockedMatter ctx 0 1 n) i j -
        siteBSlice (clockedMatter ctx 1 0 n) i j ∈ S) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let d : QMat × QMat →ₗ[ℂ] QMat :=
    LinearMap.fst ℂ QMat QMat - LinearMap.snd ℂ QMat QMat
  let M := crossRectangleImage ctx
  have hm : M ≤ S.comap d := by
    change crossRectangleImage ctx ≤ S.comap d
    rw [crossRectangleImage, coupledClockSliceSubspace, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨⟨n,i,j⟩,rfl⟩,rfl⟩
    exact hs n i j
  let r : M →ₗ[ℂ] S := d.restrict hm
  have hRange : Module.finrank ℂ (LinearMap.range r) ≤ 2 :=
    (Submodule.finrank_le _).trans hS
  let first : LinearMap.ker r →ₗ[ℂ] QMat :=
    (LinearMap.fst ℂ QMat QMat).comp (M.subtype.comp (LinearMap.ker r).subtype)
  have hfirst : Function.Injective first := by
    intro a b hab
    have ha : (a.1.1 : QMat × QMat).1 = a.1.1.2 :=
      sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp a.2))
    have hb : (b.1.1 : QMat × QMat).1 = b.1.1.2 :=
      sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp b.2))
    change a.1.1.1 = b.1.1.1 at hab
    exact Subtype.ext (Subtype.ext (Prod.ext hab (ha.symm.trans (hab.trans hb))))
  have hKer := LinearMap.finrank_le_finrank_of_injective hfirst
  have hQM : Module.finrank ℂ QMat = 4 := by
    norm_num [Module.finrank_matrix, Fintype.card_fin]
  have hDim := r.finrank_range_add_finrank_ker
  rw [hQM] at hKer
  change Module.finrank ℂ M ≤ 6
  omega

-- The left-right clock map is injective, so its forward orbit span contains the inverse orbit.
private theorem commute_inverse_relative_power (L R Z : Matter)
    (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1)
    (h : ∀ m : ℕ, Commute Z ((R ^ m)ᴴ * L ^ m)) (m : ℕ) :
    Commute Z (R ^ m * (L ^ m)ᴴ) := by
  let T : Matter →ₗ[ℂ] Matter :=
    (LinearMap.mulRight ℂ L).comp (LinearMap.mulLeft ℂ Rᴴ)
  let K : Matter →ₗ[ℂ] Matter :=
    LinearMap.mulLeft ℂ Z - LinearMap.mulRight ℂ Z
  have hR' := mul_eq_one_comm.mp hR
  have hL' := mul_eq_one_comm.mp hL
  have hT : Function.Injective T := by
    intro X Y hXY
    have h' := congrArg (fun W : Matter => R * W * Lᴴ) hXY
    change R * ((Rᴴ * X) * L) * Lᴴ = R * ((Rᴴ * Y) * L) * Lᴴ at h'
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc R Rᴴ, ← Matrix.mul_assoc X L,
      ← Matrix.mul_assoc Y L, hR', hL', Matrix.mul_one, Matrix.one_mul] using h'
  have hstep (j : ℕ) :
      T (R ^ (j+1) * (L ^ (j+1))ᴴ) = R ^ j * (L ^ j)ᴴ := by
    change Rᴴ * (R ^ (j+1) * (L ^ (j+1))ᴴ) * L = _
    rw [pow_succ' R, pow_succ' L, Matrix.conjTranspose_mul]
    calc
      _ = (Rᴴ * R) * (R ^ j * (L ^ j)ᴴ) * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR, hL, Matrix.one_mul, Matrix.mul_one]
  have hpos (k : ℕ) : (T ^ k) 1 = (R ^ k)ᴴ * L ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ R, pow_succ L,
        Matrix.conjTranspose_mul]
      change (Rᴴ * ((R ^ k)ᴴ * L ^ k)) * L = _
      simp only [Matrix.mul_assoc]
  have hall : ∀ j k : ℕ, K ((T ^ k) (R ^ j * (L ^ j)ᴴ)) = 0 := by
    intro j
    induction j with
    | zero =>
      intro k
      rw [pow_zero, pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, hpos]
      exact sub_eq_zero.mpr (h k).eq
    | succ j ih =>
      intro k
      have hkill : ∀ p : ℕ, K ((T ^ (p+1)) (R ^ (j+1) * (L ^ (j+1))ᴴ)) = 0 := by
        intro p
        rw [pow_succ T, Module.End.mul_apply, hstep j]
        exact ih p
      cases k with
      | zero =>
        simp only [pow_zero, Module.End.one_apply]
        exact linear_vanish_of_pos_powers T hT K _ hkill
      | succ k => exact hkill k
  apply sub_eq_zero.mp
  simpa only [pow_zero, Module.End.one_apply] using hall m 0


private theorem determinant_one_clock_adjoint (A : QMat)
    (hA : Aᴴ * A = 1) (hdA : A.det = 1) :
    Aᴴ = A.trace • (1 : QMat) - A := by
  have hAdj : Aᴴ = A.adjugate := by
    calc
      Aᴴ = Aᴴ * (A * A.adjugate) := by
        rw [Matrix.mul_adjugate, hdA, one_smul, Matrix.mul_one]
      _ = A.adjugate := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  rw [hAdj, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_two]

private theorem determinant_one_clock_trace_real (A : QMat)
    (hA : Aᴴ * A = 1) (hdA : A.det = 1) :
    star A.trace = A.trace := by
  rw [← Matrix.trace_conjTranspose, determinant_one_clock_adjoint A hA hdA,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  change A.trace * (2 : ℂ) - A.trace = A.trace
  ring

private theorem determinant_one_clock_powers (A : QMat)
    (hA : Aᴴ * A = 1) (hdA : A.det = 1) :
    A ^ 2 = A.trace • A - 1 ∧
    A ^ 3 = (A.trace ^ 2 - 1) • A - A.trace • (1 : QMat) := by
  have h := hA
  rw [determinant_one_clock_adjoint A hA hdA, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, ← pow_two] at h
  have h2 := (sub_eq_iff_eq_add.mp h).symm
  constructor
  · exact eq_sub_of_add_eq (by simpa only [add_comm] using h2)
  · have h2' : A ^ 2 = A.trace • A - 1 :=
      eq_sub_of_add_eq (by simpa only [add_comm] using h2)
    rw [pow_succ, h2', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← pow_two,
      h2', smul_sub, smul_smul, sub_smul, one_smul, pow_two]
    abel

private theorem relative_clock_trace_affine (A C : QMat) (a b : ℂ)
    (hTrace : A.trace = C.trace) (hReal : star A.trace = A.trace)
    (ha : star a = a) (hb : star b = b) :
    (((a • C - b • (1 : QMat))ᴴ) * (a • A - b • (1 : QMat))).trace =
      a ^ 2 * (Cᴴ * A).trace - 2 * a * b * A.trace + 2 * b ^ 2 := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_conjTranspose, hTrace.symm, hReal, Matrix.trace_one, ha, hb, smul_eq_mul]
  rw [show Fintype.card Qubit = 2 from Fintype.card_fin 2]
  push_cast
  ring

-- For a trace-zero first relative power, these are twice the scalar Pauli coordinates.
private theorem traceless_relative_clock_powers (A C : QMat)
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (hdA : A.det = 1) (hdC : C.det = 1)
    (hTrace : A.trace = C.trace) (h₁ : (Cᴴ * A).trace = 0) :
    (((C ^ 2)ᴴ) * A ^ 2).trace = 2 * (1 - A.trace ^ 2) ∧
    (((C ^ 3)ᴴ) * A ^ 3).trace = 2 * A.trace ^ 2 * (2 - A.trace ^ 2) := by
  have hReal := determinant_one_clock_trace_real A hA hdA
  obtain ⟨hA₂, hA₃⟩ := determinant_one_clock_powers A hA hdA
  obtain ⟨hC₂, hC₃⟩ := determinant_one_clock_powers C hC hdC
  rw [← hTrace] at hC₂ hC₃
  constructor
  · rw [hA₂, hC₂, ← one_smul ℂ (1 : QMat),
      relative_clock_trace_affine A C A.trace 1 hTrace hReal hReal (star_one ℂ), h₁]
    ring
  · have hs : star (A.trace ^ 2 - 1) = A.trace ^ 2 - 1 := by simp [hReal]
    rw [hA₃, hC₃,
      relative_clock_trace_affine A C (A.trace ^ 2 - 1) A.trace hTrace hReal hs hReal, h₁]
    ring

private def clockPauli (i : Fin 3) : QMat :=
  if i = 0 then !![0, 1; 1, 0]
  else if i = 1 then !![0, -Complex.I; Complex.I, 0]
  else !![1, 0; 0, -1]

private def cycleClock (first : Bool) : QMat :=
  if first then
    !![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩; ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩]
  else
    !![⟨1/2, -1/2⟩, ⟨-1/2, 1/2⟩; ⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩]

private def cyclePowerClock (first secondPower : Bool) : QMat :=
  if secondPower then cycleClock first ^ 2 else cycleClock first

private theorem cycleClock_second (first : Bool) :
    cycleClock first ^ 2 = - (cycleClock first)ᴴ := by
  cases first <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [pow_two, cycleClock, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.ext_iff, Fin.val_add, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im]

private def transportedCyclePauli (secondPower : Bool) (i : Fin 3) : QMat :=
  if secondPower then
    if i = 0 then clockPauli 0 else if i = 1 then -clockPauli 2
    else (-Complex.I) • (1 : QMat)
  else
    if i = 0 then clockPauli 0 else if i = 1 then Complex.I • (1 : QMat)
    else -clockPauli 1

set_option maxHeartbeats 2000000 in
private theorem cycleClock_pauli_transport (secondPower : Bool) (i : Fin 3) :
    (cyclePowerClock false secondPower)ᴴ * clockPauli i *
      cyclePowerClock true secondPower = transportedCyclePauli secondPower i := by
  cases secondPower <;>
    simp only [cyclePowerClock, Bool.false_eq_true, if_false, if_true, cycleClock_second] <;>
    fin_cases i <;>
    ext r s <;>
    fin_cases r <;> fin_cases s <;>
    apply Complex.ext <;>
    norm_num [cycleClock, clockPauli, transportedCyclePauli,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.ext_iff, Fin.val_add,
      Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im]

set_option maxHeartbeats 2000000 in
private theorem cycleClock_rotate_pauli (inverse : Bool) (i : Fin 3) :
    let U := if inverse then (cycleClock true)ᴴ else cycleClock true
    Uᴴ * clockPauli i * U =
      clockPauli (i + (if inverse then 2 else 1)) := by
  cases inverse <;>
    fin_cases i <;>
    ext r s <;>
    fin_cases r <;> fin_cases s <;>
    apply Complex.ext <;>
    norm_num [cycleClock, clockPauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.ext_iff, Fin.val_add, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im]

private def cycleSkew (inverse secondPower : Bool) (ω : Matter) : Matter :=
  let U := if inverse then (cycleClock true)ᴴ else cycleClock true
  let A := cyclePowerClock true secondPower
  let B := cyclePowerClock false secondPower
  let F := (1 : QMat) ⊗ₖ U
  F * ((A ⊗ₖ A) * ω * (B ⊗ₖ B)ᴴ - (B ⊗ₖ B) * ω * (A ⊗ₖ A)ᴴ) * Fᴴ

private def cycleSkewCoefficient (inverse secondPower : Bool) (i j : Fin 3)
    (ω : Matter) : ℂ :=
  ((clockPauli i ⊗ₖ clockPauli j) * cycleSkew inverse secondPower ω).trace / 4

private theorem cycleSkewCoefficient_formula (inverse secondPower : Bool) (i j : Fin 3)
    (ω : Matter) :
    cycleSkewCoefficient inverse secondPower i j ω =
      let P := transportedCyclePauli secondPower i
      let Q := transportedCyclePauli secondPower
        (j + (if inverse then 2 else 1))
      (((P ⊗ₖ Q) - (P ⊗ₖ Q)ᴴ) * ω).trace / 4 := by
  let U := if inverse then (cycleClock true)ᴴ else cycleClock true
  let A := cyclePowerClock true secondPower
  let B := cyclePowerClock false secondPower
  let F := (1 : QMat) ⊗ₖ U
  let D := clockPauli i ⊗ₖ clockPauli j
  let P := transportedCyclePauli secondPower i
  let Q := transportedCyclePauli secondPower
    (j + (if inverse then 2 else 1))
  have hPauli (k : Fin 3) : (clockPauli k)ᴴ = clockPauli k := by
    fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [clockPauli, Matrix.conjTranspose_apply]
  have hD : Dᴴ = D := by simp only [D, Matrix.conjTranspose_kronecker, hPauli]
  have hF : Fᴴ * D * F =
      clockPauli i ⊗ₖ clockPauli (j + (if inverse then 2 else 1)) := by
    simp only [F, D, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hRot := cycleClock_rotate_pauli inverse j
    change Uᴴ * clockPauli j * U = _ at hRot
    rw [hRot]
  have hAB : (B ⊗ₖ B)ᴴ * (Fᴴ * D * F) * (A ⊗ₖ A) = P ⊗ₖ Q := by
    rw [hF, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, cycleClock_pauli_transport, cycleClock_pauli_transport]
  have hBA : (A ⊗ₖ A)ᴴ * (Fᴴ * D * F) * (B ⊗ₖ B) = (P ⊗ₖ Q)ᴴ := by
    rw [← hAB]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
      Matrix.mul_assoc]
  change (D * (F * ((A ⊗ₖ A) * ω * (B ⊗ₖ B)ᴴ -
      (B ⊗ₖ B) * ω * (A ⊗ₖ A)ᴴ) * Fᴴ)).trace / 4 =
    (((P ⊗ₖ Q) - (P ⊗ₖ Q)ᴴ) * ω).trace / 4
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hc (L R : Matter) :
      (D * (F * (L * ω * Rᴴ) * Fᴴ)).trace =
        ((Rᴴ * (Fᴴ * D * F) * L) * ω).trace := by
    have h₁ := Matrix.trace_mul_comm (D * F * L * ω * Rᴴ) Fᴴ
    have h₂ := Matrix.trace_mul_comm (Fᴴ * D * F * L * ω) Rᴴ
    simp only [Matrix.mul_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  rw [hc, hc, hAB, hBA]


private def cycleCoefficientMatrix (inverse secondPower : Bool) (i j : Fin 3) : Matter :=
  let P := transportedCyclePauli secondPower i
  let Q := transportedCyclePauli secondPower
    (j + (if inverse then 2 else 1))
  (P ⊗ₖ Q) - (P ⊗ₖ Q)ᴴ

set_option maxHeartbeats 2000000 in
private theorem cycleCoefficientMatrix_forward :
    cycleCoefficientMatrix false false 2 2 = 0 ∧
    cycleCoefficientMatrix false true 0 0 = 0 ∧
    cycleCoefficientMatrix false false 0 0 = -cycleCoefficientMatrix false true 0 1 ∧
    cycleCoefficientMatrix false true 2 2 = -cycleCoefficientMatrix false false 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext ⟨a,b⟩ ⟨c,d⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [cycleCoefficientMatrix, transportedCyclePauli, clockPauli,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
      Fin.ext_iff, Fin.val_add, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]

set_option maxHeartbeats 2000000 in
private theorem cycleCoefficientMatrix_reverse :
    cycleCoefficientMatrix true false 0 0 = 0 ∧
    cycleCoefficientMatrix true true 1 1 = 0 ∧
    cycleCoefficientMatrix true false 1 1 = -cycleCoefficientMatrix true true 2 1 ∧
    cycleCoefficientMatrix true true 0 0 = -cycleCoefficientMatrix true false 0 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext ⟨a,b⟩ ⟨c,d⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [cycleCoefficientMatrix, transportedCyclePauli, clockPauli,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
      Fin.ext_iff, Fin.val_add, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]

private theorem cycleSkewCoefficient_forward (ω : Matter) :
    cycleSkewCoefficient false false 2 2 ω = 0 ∧
    cycleSkewCoefficient false true 0 0 ω = 0 ∧
    cycleSkewCoefficient false false 0 0 ω = -cycleSkewCoefficient false true 0 1 ω ∧
    cycleSkewCoefficient false true 2 2 ω = -cycleSkewCoefficient false false 1 2 ω := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cycleCoefficientMatrix_forward
  simp only [cycleSkewCoefficient_formula]
  change ((cycleCoefficientMatrix false false 2 2 * ω).trace / 4 = 0) ∧
    ((cycleCoefficientMatrix false true 0 0 * ω).trace / 4 = 0) ∧
    ((cycleCoefficientMatrix false false 0 0 * ω).trace / 4 =
      -((cycleCoefficientMatrix false true 0 1 * ω).trace / 4)) ∧
    ((cycleCoefficientMatrix false true 2 2 * ω).trace / 4 =
      -((cycleCoefficientMatrix false false 1 2 * ω).trace / 4))
  rw [h₁, h₂, h₃, h₄]
  simp [neg_div]

private theorem cycleSkewCoefficient_reverse (ω : Matter) :
    cycleSkewCoefficient true false 0 0 ω = 0 ∧
    cycleSkewCoefficient true true 1 1 ω = 0 ∧
    cycleSkewCoefficient true false 1 1 ω = -cycleSkewCoefficient true true 2 1 ω ∧
    cycleSkewCoefficient true true 0 0 ω = -cycleSkewCoefficient true false 0 2 ω := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cycleCoefficientMatrix_reverse
  simp only [cycleSkewCoefficient_formula]
  change ((cycleCoefficientMatrix true false 0 0 * ω).trace / 4 = 0) ∧
    ((cycleCoefficientMatrix true true 1 1 * ω).trace / 4 = 0) ∧
    ((cycleCoefficientMatrix true false 1 1 * ω).trace / 4 =
      -((cycleCoefficientMatrix true true 2 1 * ω).trace / 4)) ∧
    ((cycleCoefficientMatrix true true 0 0 * ω).trace / 4 =
      -((cycleCoefficientMatrix true false 0 2 * ω).trace / 4))
  rw [h₁, h₂, h₃, h₄]
  simp [neg_div]

private def jointClockPauli (i : Fin 3) : Matter := clockPauli i ⊗ₖ clockPauli i

private def clockPauliCoefficient (i j : Fin 3) (M : Matter) : ℂ :=
  ((clockPauli i ⊗ₖ clockPauli j) * M).trace / 4

private theorem jointClockPauli_Z_diagonal :
    jointClockPauli 2 = Matrix.diagonal (fun i : Path => if i.1 = i.2 then 1 else -1) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [jointClockPauli, clockPauli, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Fin.ext_iff]

set_option maxHeartbeats 3000000 in
private theorem jointClockPauli_commutant (M : Matter)
    (hY : Commute M (jointClockPauli 1)) (hZ : Commute M (jointClockPauli 2)) :
    M = (M.trace / 4) • (1 : Matter) +
      clockPauliCoefficient 0 0 M • jointClockPauli 0 +
      clockPauliCoefficient 1 1 M • jointClockPauli 1 +
      clockPauliCoefficient 2 2 M • jointClockPauli 2 := by
  have hOff (a b : Path) (h : ¬ ((a.1 = a.2) ↔ (b.1 = b.2))) : M a b = 0 := by
    rw [jointClockPauli_Z_diagonal] at hZ
    have he := congrFun (congrFun hZ.eq a) b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    by_contra hn
    have he' : (if b.1 = b.2 then (1 : ℂ) else -1) =
        (if a.1 = a.2 then 1 else -1) :=
      mul_left_cancel₀ hn (he.trans (mul_comm _ _))
    by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2
    · exact (h (iff_of_true ha hb)).elim
    · norm_num [ha, hb] at he'
    · norm_num [ha, hb] at he'
    · exact (h (iff_of_false ha hb)).elim
  have hYAt (a b : Path) :=
    congrFun (congrFun hY.eq a) b
  have h00 : M (1,1) (1,1) = M (0,0) (0,0) := by
    have h := hYAt (0,0) (1,1)
    simpa [jointClockPauli, clockPauli, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, Complex.I_mul_I] using h.symm
  have h01 : M (1,0) (1,0) = M (0,1) (0,1) := by
    have h := hYAt (0,1) (1,0)
    simpa [jointClockPauli, clockPauli, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, Complex.I_mul_I] using h.symm
  have h10 : M (1,1) (0,0) = M (0,0) (1,1) := by
    have h := hYAt (0,0) (0,0)
    simpa [jointClockPauli, clockPauli, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, Complex.I_mul_I] using h.symm
  have h11 : M (1,0) (0,1) = M (0,1) (1,0) := by
    have h := hYAt (0,1) (0,1)
    simpa [jointClockPauli, clockPauli, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, Complex.I_mul_I] using h.symm
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [clockPauliCoefficient, jointClockPauli, clockPauli, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Fin.ext_iff, Complex.I_mul_I, h00, h01, h10, h11] <;>
    first | (apply hOff; decide) | ring

private theorem clockPauli_trace_mul (i j : Fin 3) :
    (clockPauli i * clockPauli j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, clockPauli,
      Fin.ext_iff, Complex.I_mul_I]

private theorem clockPauliCoefficient_off (M : Matter)
    (hY : Commute M (jointClockPauli 1)) (hZ : Commute M (jointClockPauli 2))
    (htr : M.trace = 0) (i j : Fin 3) (hij : i ≠ j) :
    clockPauliCoefficient i j M = 0 := by
  have hM := jointClockPauli_commutant M hY hZ
  rw [htr, zero_div, zero_smul, zero_add] at hM
  have h (k : Fin 3) :
      ((clockPauli i ⊗ₖ clockPauli j) * jointClockPauli k).trace = 0 := by
    rw [jointClockPauli, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      clockPauli_trace_mul, clockPauli_trace_mul]
    by_cases hi : i = k
    · have hj : j ≠ k := fun hk => hij (hi.trans hk.symm)
      simp [hi,hj]
    · simp [hi]
  unfold clockPauliCoefficient
  rw [hM]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    h, smul_zero, zero_add, zero_div]

private theorem paired_cycle_skew_support (inverse : Bool) (ω : Matter)
    (hY : ∀ p, Commute (cycleSkew inverse p ω) (jointClockPauli 1))
    (hZ : ∀ p, Commute (cycleSkew inverse p ω) (jointClockPauli 2))
    (htr : ∀ p, (cycleSkew inverse p ω).trace = 0)
    (p : Bool) :
    ∃ c : ℂ, cycleSkew inverse p ω = c • jointClockPauli (if inverse then 2 else 1) := by
  have hexpand (p : Bool) := jointClockPauli_commutant _ (hY p) (hZ p)
  have hoff (p : Bool) (i j : Fin 3) (hij : i ≠ j) :
      cycleSkewCoefficient inverse p i j ω = 0 :=
    clockPauliCoefficient_off _ (hY p) (hZ p) (htr p) i j hij
  have hD (p : Bool) : cycleSkew inverse p ω =
      cycleSkewCoefficient inverse p 0 0 ω • jointClockPauli 0 +
      cycleSkewCoefficient inverse p 1 1 ω • jointClockPauli 1 +
      cycleSkewCoefficient inverse p 2 2 ω • jointClockPauli 2 := by
    simpa only [htr p, zero_div, zero_smul, zero_add] using hexpand p
  cases inverse
  · obtain ⟨h12,h20,h10,h22⟩ := cycleSkewCoefficient_forward ω
    rw [hoff true 0 1 (by decide), neg_zero] at h10
    rw [hoff false 1 2 (by decide), neg_zero] at h22
    refine ⟨cycleSkewCoefficient false p 1 1 ω, ?_⟩
    cases p
    · rw [hD false, h10, h12]
      simp
    · rw [hD true, h20, h22]
      simp
  · obtain ⟨h10,h21,h11,h20⟩ := cycleSkewCoefficient_reverse ω
    rw [hoff true 2 1 (by decide), neg_zero] at h11
    rw [hoff false 0 2 (by decide), neg_zero] at h20
    refine ⟨cycleSkewCoefficient true p 2 2 ω, ?_⟩
    cases p
    · rw [hD false, h10, h11]
      simp
    · rw [hD true, h20, h21]
      simp

private theorem cycleClock_unitary (first : Bool) :
    (cycleClock first)ᴴ * cycleClock first = 1 := by
  cases first <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [cycleClock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private theorem cycleClock_adj_mul (p : Bool) :
    (cyclePowerClock false p)ᴴ * cyclePowerClock true p =
      (if p then -Complex.I else Complex.I) • clockPauli (if p then 1 else 2) := by
  cases p <;>
    simp only [cyclePowerClock, Bool.false_eq_true, if_false, if_true, cycleClock_second] <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [cycleClock, clockPauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.ext_iff, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im]

open private two_qubit_kronecker_pow from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private theorem cycleClockJoint_cube (first : Bool) :
    (cycleClock first ⊗ₖ cycleClock first) ^ 3 = (1 : Matter) := by
  have hCube : cycleClock first ^ 3 = -(1 : QMat) := by
    rw [pow_succ, cycleClock_second, neg_mul, cycleClock_unitary]
  rw [two_qubit_kronecker_pow, hCube]
  rw [show -(1 : QMat) = (-1 : ℂ) • (1 : QMat) from (neg_one_smul ℂ _).symm]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, neg_mul_neg,
    one_mul, one_smul, Matrix.one_kronecker_one]

private theorem cycleClockJoint_mod (first : Bool) (n : ℕ) :
    (cycleClock first ⊗ₖ cycleClock first) ^ n =
      (cycleClock first ⊗ₖ cycleClock first) ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, cycleClockJoint_cube,
    one_pow, Matrix.mul_one]

-- In each canonical rotation, both nonzero time classes use a single common Pauli axis.
private theorem canonical_cycle_pair_rank (ctx : QuantumContext B)
    (hLA : ∀ a, ctx.LA a = cycleClock (decide (a = 0)))
    (hLB : ∀ a, ctx.LB a = cycleClock (decide (a = 0)))
    (inverse : Bool)
    (U : QMat) (hU : U = if inverse then (cycleClock true)ᴴ else cycleClock true)
    (hComm : ∀ m n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hTrace : ∀ n, (crossSkew ctx U n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  have hEq (p : Bool) :
      crossSkew ctx U (if p then 2 else 1) = cycleSkew inverse p ctx.ω.matrix := by
    cases p <;>
      simp [crossSkew, clockedMatter, cycleSkew, cyclePowerClock, hLA, hLB, hU,
        two_qubit_kronecker_pow]
  have hR (p : Bool) : relativeClock ctx.LA (if p then 2 else 1) ⊗ₖ
      relativeClock ctx.LB (if p then 2 else 1) =
      -(jointClockPauli (if p then 1 else 2)) := by
    have hA : relativeClock ctx.LA (if p then 2 else 1) =
        (cyclePowerClock false p)ᴴ * cyclePowerClock true p := by
      cases p <;> simp [relativeClock, cyclePowerClock, hLA]
    have hB : relativeClock ctx.LB (if p then 2 else 1) =
        (cyclePowerClock false p)ᴴ * cyclePowerClock true p := by
      cases p <;> simp [relativeClock, cyclePowerClock, hLB]
    rw [hA, hB, cycleClock_adj_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    cases p <;> simp [jointClockPauli, Complex.I_mul_I]
  have hc (p q : Bool) : Commute (cycleSkew inverse p ctx.ω.matrix)
      (jointClockPauli (if q then 1 else 2)) := by
    have h := hComm (if q then 2 else 1) (if p then 2 else 1)
    rw [hEq, hR] at h
    simpa only [Commute, SemiconjBy, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h
  have htr (p : Bool) : (cycleSkew inverse p ctx.ω.matrix).trace = 0 := by
    rw [← hEq]
    exact hTrace _
  let axis : Fin 3 := if inverse then 2 else 1
  have hPowers (n : ℕ) : crossSkew ctx U n = crossSkew ctx U (n % 3) := by
    unfold crossSkew clockedMatter
    simp only [hLA, hLB]
    simp only [cycleClockJoint_mod _ n]
  have hOnAxis (n : ℕ) : ∃ c : ℂ, crossSkew ctx U n = c • jointClockPauli axis := by
    rw [hPowers]
    have hn := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases h : n % 3
    · refine ⟨0, ?_⟩
      simp [crossSkew, clockedMatter]
    · rw [show (1 : ℕ) = (if false then 2 else 1) from rfl, hEq]
      exact paired_cycle_skew_support inverse ctx.ω.matrix
        (fun p => hc p true) (fun p => hc p false) htr false
    · rw [show (2 : ℕ) = (if true then 2 else 1) from rfl, hEq]
      exact paired_cycle_skew_support inverse ctx.ω.matrix
        (fun p => hc p true) (fun p => hc p false) htr true
  have hUunit : Uᴴ * U = 1 := by
    cases inverse
    · simpa only [hU, Bool.false_eq_true, if_false] using cycleClock_unitary true
    · simpa only [hU, if_true, Matrix.conjTranspose_conjTranspose] using
        mul_eq_one_comm.mp (cycleClock_unitary true)
  let P := Uᴴ * clockPauli axis * U
  let S := Submodule.span ℂ ({P} : Set QMat)
  have hS : Module.finrank ℂ S ≤ 2 :=
    (finrank_span_le_card ({P} : Set QMat)).trans (by simp)
  apply paired_cross_rank_le_six ctx S hS
  intro n i j
  obtain ⟨c,hc⟩ := hOnAxis n
  let F := (1 : QMat) ⊗ₖ U
  have hF : Fᴴ * F = 1 := by
    rw [show F = (1 : QMat) ⊗ₖ U from rfl, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hUunit, Matrix.one_kronecker_one]
  have hEqZ : clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n =
      Fᴴ * crossSkew ctx U n * F := by
    change _ = Fᴴ * (F * (_ - _) * Fᴴ) * F
    let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
    change Z = Fᴴ * (F * Z * Fᴴ) * F
    symm
    calc
      _ = (Fᴴ * F) * Z * (Fᴴ * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hF, Matrix.one_mul, Matrix.mul_one]
  have hTensor : Fᴴ * crossSkew ctx U n * F = c • (clockPauli axis ⊗ₖ P) := by
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, jointClockPauli]
    simp only [F, P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hSlice := congrArg (fun X => siteBSlice X i j) (hEqZ.trans hTensor)
  change siteBSlice (clockedMatter ctx 0 1 n) i j -
      siteBSlice (clockedMatter ctx 1 0 n) i j = c • (clockPauli axis i j • P) at hSlice
  rw [hSlice, smul_smul]
  exact S.smul_mem _ (Submodule.subset_span (Set.mem_singleton P))
end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private two_qubit_kronecker_pow from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem clock_frame_mul (P U : QMat) :
    ((1 : QMat) ⊗ₖ (P * U)) =
      ((1 : QMat) ⊗ₖ P) * ((1 : QMat) ⊗ₖ U) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem clock_frame_unitary (U : QMat) (hU : Uᴴ * U = 1) :
    (((1 : QMat) ⊗ₖ U) : Matter)ᴴ * ((1 : QMat) ⊗ₖ U) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, Matrix.one_kronecker_one]

private theorem clock_frame_pull_commute (M R W : Matter)
    (hW : Wᴴ * W = 1) (c : ℂ) (hc : c ≠ 0)
    (hR : Wᴴ * R * W = c • R)
    (h : Commute (W * M * Wᴴ) R) : Commute M R := by
  have e := congrArg (fun X : Matter => Wᴴ * X * W) h.eq
  have he : M * (Wᴴ * R * W) = (Wᴴ * R * W) * M := calc
    _ = (Wᴴ * W) * M * (Wᴴ * R * W) := by rw [hW, Matrix.one_mul]
    _ = Wᴴ * ((W * M * Wᴴ) * R) * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (R * (W * M * Wᴴ)) * W := e
    _ = (Wᴴ * R * W) * M * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]
  rw [hR, Matrix.mul_smul, Matrix.smul_mul] at he
  exact smul_right_injective Matter hc he

private theorem cycle_relative_joint_mod
    (L M : Qubit → QMat)
    (hL : ∀ a, L a = cycleClock (decide (a = 0)))
    (hM : ∀ a, M a = cycleClock (decide (a = 0))) (n : ℕ) :
    relativeClock L n ⊗ₖ relativeClock M n =
      relativeClock L (n % 3) ⊗ₖ relativeClock M (n % 3) := by
  have e (k : ℕ) :
      relativeClock L k ⊗ₖ relativeClock M k =
        ((cycleClock false ⊗ₖ cycleClock false) ^ k)ᴴ *
          (cycleClock true ⊗ₖ cycleClock true) ^ k := by
    rw [relativeClock, relativeClock, Matrix.mul_kronecker_mul,
      ← Matrix.conjTranspose_kronecker, two_qubit_kronecker_pow, two_qubit_kronecker_pow,
      hL 0, hL 1, hM 0, hM 1]
    rfl
  rw [e, e, cycleClockJoint_mod false n, cycleClockJoint_mod true n]

private theorem cycle_relative_joint_axis
    (L M : Qubit → QMat)
    (hL : ∀ a, L a = cycleClock (decide (a = 0)))
    (hM : ∀ a, M a = cycleClock (decide (a = 0))) (p : Bool) :
    relativeClock L (if p then 2 else 1) ⊗ₖ relativeClock M (if p then 2 else 1) =
      -jointClockPauli (if p then 1 else 2) := by
  have e (K : Qubit → QMat) (hK : ∀ a, K a = cycleClock (decide (a = 0))) :
      relativeClock K (if p then 2 else 1) =
        (cyclePowerClock false p)ᴴ * cyclePowerClock true p := by
    cases p <;> simp [relativeClock, cyclePowerClock, hK]
  rw [e L hL, e M hM, cycleClock_adj_mul, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]
  cases p <;> simp [jointClockPauli, Complex.I_mul_I]

-- Removing a unitary that changes only the Pauli signs preserves the commutant.
private theorem cycle_pair_rank_signed_frame (ctx : QuantumContext B)
    (hLA : ∀ a, ctx.LA a = cycleClock (decide (a = 0)))
    (hLB : ∀ a, ctx.LB a = cycleClock (decide (a = 0)))
    (inverse : Bool) (P : QMat) (hP : Pᴴ * P = 1)
    (hAxes : ∀ i : Fin 3, ∃ ε : ℂ, ε ≠ 0 ∧
      Pᴴ * clockPauli i * P = ε • clockPauli i)
    (hComm : ∀ m n, Commute
      (crossSkew ctx (P * (if inverse then (cycleClock true)ᴴ else cycleClock true)) n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hTrace : ∀ n, (crossSkew ctx
      (P * (if inverse then (cycleClock true)ᴴ else cycleClock true)) n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let U : QMat := if inverse then (cycleClock true)ᴴ else cycleClock true
  let W : Matter := (1 : QMat) ⊗ₖ P
  have hW := clock_frame_unitary P hP
  have he (n : ℕ) : crossSkew ctx (P * U) n = W * crossSkew ctx U n * Wᴴ := by
    simp only [crossSkew, clock_frame_mul, Matrix.conjTranspose_mul, W, Matrix.mul_assoc]
  have hTr (n : ℕ) : (crossSkew ctx U n).trace = 0 := by
    have ht := hTrace n
    change (crossSkew ctx (P * U) n).trace = 0 at ht
    rw [he, Matrix.trace_mul_cycle, hW, Matrix.one_mul] at ht
    exact ht
  have hAxisComm (p : Bool) (n : ℕ) : Commute (crossSkew ctx U n)
      (relativeClock ctx.LA (if p then 2 else 1) ⊗ₖ
        relativeClock ctx.LB (if p then 2 else 1)) := by
    have hc := hComm (if p then 2 else 1) n
    change Commute (crossSkew ctx (P * U) n) _ at hc
    rw [he] at hc
    obtain ⟨ε, hε, hAxis⟩ := hAxes (if p then 1 else 2)
    refine clock_frame_pull_commute _ _ W hW ε hε ?_ hc
    rw [cycle_relative_joint_axis _ _ hLA hLB]
    simp only [jointClockPauli, Matrix.mul_neg, Matrix.neg_mul, W,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hAxis,
      Matrix.kronecker_smul, smul_neg]
  apply canonical_cycle_pair_rank ctx hLA hLB inverse U rfl _ hTr
  intro m n
  rw [cycle_relative_joint_mod _ _ hLA hLB]
  have hb := Nat.mod_lt m (by decide : 0 < 3)
  interval_cases hm : m % 3
  · simp [relativeClock]
  · exact hAxisComm false n
  · exact hAxisComm true n

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem clockPauli_adj (i : Fin 3) : (clockPauli i)ᴴ = clockPauli i := by
  fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    norm_num [clockPauli, Matrix.conjTranspose_apply, Fin.ext_iff]

private theorem clockPauli_sq (i : Fin 3) : clockPauli i * clockPauli i = 1 := by
  fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    norm_num [clockPauli, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.ext_iff, Complex.I_mul_I]

private theorem clockPauli_tr (i : Fin 3) : (clockPauli i).trace = 0 := by
  fin_cases i <;>
    norm_num [clockPauli, Matrix.trace, Fin.sum_univ_two, Fin.ext_iff]

private theorem clockPauli_conjugate (i j : Fin 3) :
    clockPauli i * clockPauli j * clockPauli i =
      (if i = j then 1 else -1 : ℂ) • clockPauli j := by
  fin_cases i <;> fin_cases j <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    norm_num [clockPauli, Matrix.mul_apply, Fin.sum_univ_two, Fin.ext_iff, Complex.I_mul_I]

set_option maxHeartbeats 1500000 in
private theorem clockPauli_even_part (M : QMat) (i : Fin 3) :
    M + clockPauli i * M * clockPauli i =
      M.trace • (1 : QMat) + (clockPauli i * M).trace • clockPauli i := by
  fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    norm_num [clockPauli, Matrix.mul_apply, Matrix.one_apply,
      Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.ext_iff] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem clockPauli_twirl (M : QMat) :
    M + clockPauli 0 * M * clockPauli 0 +
        clockPauli 1 * M * clockPauli 1 + clockPauli 2 * M * clockPauli 2 =
      (2 * M.trace) • (1 : QMat) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    norm_num [clockPauli, Matrix.mul_apply, Matrix.one_apply,
      Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.ext_iff] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem clockPauli_even_axis (M : QMat) (i : Fin 3)
    (htr : M.trace = 0) (hne : M ≠ 0) (h : clockPauli i * M * clockPauli i = M) :
    ∃ c : ℂ, c ≠ 0 ∧ M = c • clockPauli i := by
  have e := clockPauli_even_part M i
  rw [h, htr, zero_smul, zero_add, ← two_smul ℂ M] at e
  let c : ℂ := (clockPauli i * M).trace / 2
  have hM : M = c • clockPauli i := by
    have e' := congrArg (fun K : QMat => (2 : ℂ)⁻¹ • K) e
    simpa [c, smul_smul, div_eq_mul_inv, mul_comm] using e'
  exact ⟨c, fun hc => hne (by simp [hM, hc]), hM⟩

private theorem clockPauli_third_axis
    (M : QMat) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (htr : M.trace = 0) (hne : M ≠ 0)
    (hi : clockPauli i * M * clockPauli i = -M)
    (hj : clockPauli j * M * clockPauli j = -M) :
    ∃ c : ℂ, c ≠ 0 ∧ M = c • clockPauli k := by
  apply clockPauli_even_axis M k htr hne
  have e := clockPauli_twirl M
  rw [htr, mul_zero, zero_smul] at e
  have cases3 (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases cases3 i with rfl | rfl | rfl <;>
    rcases cases3 j with rfl | rfl | rfl <;>
    rcases cases3 k with rfl | rfl | rfl <;>
    first | contradiction | (
      rw [hi, hj] at e
      apply sub_eq_zero.mp
      convert e using 1; abel)

private def clockRotatedAxis (U : QMat) (i : Fin 3) : QMat :=
  Uᴴ * clockPauli i * U

private theorem clockRotatedAxis_trace (U : QMat) (hU : Uᴴ * U = 1) (i : Fin 3) :
    (clockRotatedAxis U i).trace = 0 := by
  rw [clockRotatedAxis, Matrix.trace_mul_cycle, mul_eq_one_comm.mp hU, Matrix.one_mul,
    clockPauli_tr]

private theorem clockRotatedAxis_conjugate (U : QMat) (hU : Uᴴ * U = 1) (i j : Fin 3) :
    clockRotatedAxis U i * clockRotatedAxis U j * clockRotatedAxis U i =
      (if i = j then 1 else -1 : ℂ) • clockRotatedAxis U j := by
  have hUU := mul_eq_one_comm.mp hU
  calc
    _ = Uᴴ * (clockPauli i * (U * Uᴴ) * clockPauli j *
        (U * Uᴴ) * clockPauli i) * U := by simp only [clockRotatedAxis, Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.mul_one, Matrix.mul_one, clockPauli_conjugate,
      Matrix.mul_smul, Matrix.smul_mul, clockRotatedAxis]

private theorem clockRotatedAxis_sq (U : QMat) (hU : Uᴴ * U = 1) (i : Fin 3) :
    clockRotatedAxis U i * clockRotatedAxis U i = 1 := by
  unfold clockRotatedAxis
  calc
    _ = Uᴴ * (clockPauli i * (U * Uᴴ) * clockPauli i) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_eq_one_comm.mp hU, Matrix.mul_one, clockPauli_sq, Matrix.mul_one, hU]

private theorem clockRotatedAxis_ne_zero (U : QMat) (hU : Uᴴ * U = 1) (i : Fin 3) :
    clockRotatedAxis U i ≠ 0 := by
  intro e
  have h := clockRotatedAxis_sq U hU i
  rw [e, Matrix.zero_mul] at h
  exact zero_ne_one h

private def clockAliceComponent (i : Fin 3) (M : Matter) : QMat :=
  fun b d => (clockPauli i * Matrix.of (fun a c => M (a,b) (c,d))).trace

private theorem clockAliceComponent_sum (i : Fin 3) (C : Fin 3 → QMat) :
    clockAliceComponent i (∑ j : Fin 3, clockPauli j ⊗ₖ C j) = (2 : ℂ) • C i := by
  ext b d
  have e (j : Fin 3) : (fun a c => (clockPauli j ⊗ₖ C j : Matter) (a,b) (c,d) : QMat) =
      C j b d • clockPauli j := by
    ext a c
    simp [Matrix.kroneckerMap_apply, mul_comm]
  have es : (Matrix.of (fun a c => (∑ j : Fin 3, clockPauli j ⊗ₖ C j : Matter) (a,b) (c,d))) =
      ∑ j : Fin 3, C j b d • clockPauli j := by
    ext a c
    simp only [Matrix.of_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (congrFun (e j) a) c
  change (_ * (Matrix.of (fun a c => (∑ j : Fin 3, clockPauli j ⊗ₖ C j : Matter) (a,b) (c,d)))).trace =
    (2 : ℂ) * C i b d
  rw [es, Matrix.mul_sum, Matrix.trace_sum]
  simp [Matrix.trace_smul, clockPauli_trace_mul, mul_comm]

private theorem clockPauli_anticommute_support
    (U : QMat) (i : Fin 3) (c : Fin 3 → ℂ)
    (M : Matter) (hM : M = ∑ j : Fin 3, clockPauli j ⊗ₖ (c j • clockRotatedAxis U j))
    (hAnti : jointClockPauli i * M * jointClockPauli i = -M)
    (j : Fin 3) (hj : c j ≠ 0) :
    clockPauli i * clockRotatedAxis U j * clockPauli i =
      (if i = j then -1 else 1 : ℂ) • clockRotatedAxis U j := by
  let σ (k : Fin 3) : ℂ := if i = k then 1 else -1
  let D (k : Fin 3) : QMat :=
    (σ k * c k) • (clockPauli i * clockRotatedAxis U k * clockPauli i)
  have e : jointClockPauli i * M * jointClockPauli i =
      ∑ k : Fin 3, clockPauli k ⊗ₖ D k := by
    rw [hM, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [jointClockPauli, ← Matrix.mul_kronecker_mul, clockPauli_conjugate,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, ← Matrix.kronecker_smul,
      smul_smul, D, σ]
  have f : -M = ∑ k : Fin 3, clockPauli k ⊗ₖ (-c k • clockRotatedAxis U k) := by
    rw [hM, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ext ⟨a,b⟩ ⟨c',d⟩
    simp [Matrix.kroneckerMap_apply]
  have eq := congrArg (clockAliceComponent j) (e.symm.trans (hAnti.trans f))
  rw [clockAliceComponent_sum, clockAliceComponent_sum] at eq
  have hd := smul_right_injective QMat (by norm_num : (2 : ℂ) ≠ 0) eq
  by_cases hij : i = j
  · simp only [D, σ, hij, if_true, one_mul] at hd
    simp only [hij, if_true, neg_one_smul]
    apply smul_right_injective QMat hj
    simpa only [smul_neg, neg_smul] using hd
  · simp only [D, σ, hij, if_false, neg_one_mul] at hd
    simp only [hij, if_false, one_smul]
    exact smul_right_injective QMat (neg_ne_zero.mpr hj) hd

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem clockRotatedAxis_flip (U : QMat) (hU : Uᴴ * U = 1)
    (i j k : Fin 3) (hij : i ≠ j) (c : ℂ)
    (h : clockRotatedAxis U i = c • clockPauli k) :
    clockPauli k * clockRotatedAxis U j * clockPauli k = -clockRotatedAxis U j := by
  have hsq := clockRotatedAxis_sq U hU i
  rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, clockPauli_sq] at hsq
  have hcc : c * c = 1 := by
    have e := congrFun (congrFun hsq (0 : Qubit)) (0 : Qubit)
    simpa using e
  have hf := clockRotatedAxis_conjugate U hU i j
  simpa only [h, hij, if_false, neg_one_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hcc, one_smul] using hf

private theorem cycle_pair_rank_parallel_axes (ctx : QuantumContext B)
    (hLA : ∀ a, ctx.LA a = cycleClock (decide (a = 0)))
    (hLB : ∀ a, ctx.LB a = cycleClock (decide (a = 0)))
    (U : QMat) (hU : Uᴴ * U = 1) (inverse : Bool)
    (hAxes : ∀ i : Fin 3, ∃ ε : ℂ, ε ≠ 0 ∧
      clockRotatedAxis U i = ε • clockPauli (i + (if inverse then 2 else 1)))
    (hComm : ∀ m n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hTrace : ∀ n, (crossSkew ctx U n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let U₀ : QMat := if inverse then (cycleClock true)ᴴ else cycleClock true
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    cases inverse
    · exact cycleClock_unitary true
    · simpa only [U₀, if_true, Matrix.conjTranspose_conjTranspose] using
        mul_eq_one_comm.mp (cycleClock_unitary true)
  have hU₀' := mul_eq_one_comm.mp hU₀
  let P := U * U₀ᴴ
  have hP : Pᴴ * P = 1 := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, hU₀']
  have hUP : P * U₀ = U := by
    rw [show P = U * U₀ᴴ from rfl, Matrix.mul_assoc, hU₀, Matrix.mul_one]
  have hSigns (i : Fin 3) : ∃ ε : ℂ, ε ≠ 0 ∧
      Pᴴ * clockPauli i * P = ε • clockPauli i := by
    obtain ⟨ε,hε,e⟩ := hAxes i
    refine ⟨ε,hε,?_⟩
    have e₀ := cycleClock_rotate_pauli inverse i
    change U₀ᴴ * clockPauli i * U₀ = _ at e₀
    rw [← e₀] at e
    calc
      _ = U₀ * clockRotatedAxis U i * U₀ᴴ := by
        simp only [clockRotatedAxis, P, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by
        rw [e, Matrix.mul_smul, Matrix.smul_mul]
        simp only [← Matrix.mul_assoc U₀, hU₀', Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_one]
  apply cycle_pair_rank_signed_frame ctx hLA hLB inverse P hP hSigns
  · intro m n
    change Commute (crossSkew ctx (P * U₀) n) _
    rw [hUP]
    exact hComm m n
  · intro n
    change (crossSkew ctx (P * U₀) n).trace = 0
    rw [hUP]
    exact hTrace n

-- If all three Pauli coefficients occur, the two left-axis tests force a cycle.
private theorem clockThreeAxes_cycle (U : QMat) (hU : Uᴴ * U = 1)
    (c d : Fin 3 → ℂ)
    (h₁ : ∀ j, c j ≠ 0 →
      clockPauli 1 * clockRotatedAxis U j * clockPauli 1 =
        (if (1 : Fin 3) = j then -1 else 1 : ℂ) • clockRotatedAxis U j)
    (h₂ : ∀ j, d j ≠ 0 →
      clockPauli 2 * clockRotatedAxis U j * clockPauli 2 =
        (if (2 : Fin 3) = j then -1 else 1 : ℂ) • clockRotatedAxis U j)
    (hAll : ∀ j, c j ≠ 0 ∨ d j ≠ 0) :
    ∃ inverse : Bool, ∀ i : Fin 3, ∃ ε : ℂ, ε ≠ 0 ∧
      clockRotatedAxis U i = ε • clockPauli (i + (if inverse then 2 else 1)) := by
  let Q := clockRotatedAxis U
  let Even (i j : Fin 3) : Prop := clockPauli i * Q j * clockPauli i = Q j
  let Odd (i j : Fin 3) : Prop := clockPauli i * Q j * clockPauli i = -(Q j)
  let Parallel (i j : Fin 3) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Q j = c • clockPauli i
  have hEven (i j : Fin 3) (h : Even i j) : Parallel i j :=
    clockPauli_even_axis _ _ (clockRotatedAxis_trace U hU j)
      (clockRotatedAxis_ne_zero U hU j) h
  have hFlip (i j k : Fin 3) (h : Parallel i j) (hj : j ≠ k) : Odd i k := by
    obtain ⟨r,_,e⟩ := h
    exact clockRotatedAxis_flip U hU j k i hj r e
  have hNo (i j : Fin 3) (h : Even i j) (h' : Odd i j) : False := by
    have e : Q j = -(Q j) := h.symm.trans h'
    have e' : (2 : ℂ) • Q j = 0 := by
      rw [two_smul ℂ]
      calc
        Q j + Q j = Q j + -(Q j) := congrArg (fun M => Q j + M) e
        _ = 0 := add_neg_cancel _
    exact clockRotatedAxis_ne_zero U hU j ((smul_eq_zero.mp e').resolve_left (by norm_num))
  have e₀₁ (h : c 0 ≠ 0) : Even 1 0 := by simpa [Even, Q, Fin.ext_iff] using h₁ 0 h
  have e₀₂ (h : d 0 ≠ 0) : Even 2 0 := by simpa [Even, Q, Fin.ext_iff] using h₂ 0 h
  rcases hAll 0 with h0 | h0
  · have h01 : Parallel 1 0 := hEven _ _ (e₀₁ h0)
    have h12 : Odd 1 2 := hFlip _ _ _ h01 (by decide)
    have h2 : d 2 ≠ 0 := (hAll 2).resolve_left (fun h => hNo 1 2
      (by simpa [Even, Q, Fin.ext_iff] using h₁ 2 h) h12)
    have h20 : Parallel 0 2 := by
      have h22 : Odd 2 2 := by simpa [Odd, Q] using h₂ 2 h2
      exact clockPauli_third_axis _ 1 2 0 (by decide) (by decide) (by decide)
        (clockRotatedAxis_trace U hU 2) (clockRotatedAxis_ne_zero U hU 2) h12 h22
    have h12' : Parallel 2 1 :=
      clockPauli_third_axis _ 1 0 2 (by decide) (by decide) (by decide)
        (clockRotatedAxis_trace U hU 1) (clockRotatedAxis_ne_zero U hU 1)
        (hFlip _ _ _ h01 (by decide)) (hFlip _ _ _ h20 (by decide))
    refine ⟨false, ?_⟩
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact h01
    · exact h12'
    · exact h20
  · have h02 : Parallel 2 0 := hEven _ _ (e₀₂ h0)
    have h21 : Odd 2 1 := hFlip _ _ _ h02 (by decide)
    have h1 : c 1 ≠ 0 := (hAll 1).resolve_right (fun h => hNo 2 1
      (by simpa [Even, Q, Fin.ext_iff] using h₂ 1 h) h21)
    have h10 : Parallel 0 1 := by
      have h11 : Odd 1 1 := by simpa [Odd, Q] using h₁ 1 h1
      exact clockPauli_third_axis _ 2 1 0 (by decide) (by decide) (by decide)
        (clockRotatedAxis_trace U hU 1) (clockRotatedAxis_ne_zero U hU 1) h21 h11
    have h21' : Parallel 1 2 :=
      clockPauli_third_axis _ 2 0 1 (by decide) (by decide) (by decide)
        (clockRotatedAxis_trace U hU 2) (clockRotatedAxis_ne_zero U hU 2)
        (hFlip _ _ _ h02 (by decide)) (hFlip _ _ _ h10 (by decide))
    refine ⟨true, ?_⟩
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact h02
    · exact h10
    · exact h21'

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private two_qubit_kronecker_pow from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem cycleClock_mul_adj (p : Bool) :
    cyclePowerClock true p * (cyclePowerClock false p)ᴴ =
      (if p then -Complex.I else Complex.I) • clockPauli (if p then 2 else 1) := by
  cases p <;>
    simp only [cyclePowerClock, Bool.false_eq_true, if_false, if_true, cycleClock_second] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [cycleClock, clockPauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.ext_iff, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im]

private theorem cyclePowerClock_unitary (a p : Bool) :
    (cyclePowerClock a p)ᴴ * cyclePowerClock a p = 1 := by
  cases p
  · exact cycleClock_unitary a
  · simp only [cyclePowerClock, if_true, cycleClock_second, Matrix.conjTranspose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (cycleClock_unitary a)

private theorem cycle_left_axis_skew (ctx : QuantumContext B)
    (hLA : ∀ a, ctx.LA a = cycleClock (decide (a = 0)))
    (hLB : ∀ a, ctx.LB a = cycleClock (decide (a = 0))) (p : Bool) :
    let J := jointClockPauli (if p then 2 else 1)
    let Z := clockedMatter ctx 0 1 (if p then 2 else 1) -
      clockedMatter ctx 1 0 (if p then 2 else 1)
    J * Z * J = -Z := by
  let J := jointClockPauli (if p then 2 else 1)
  let L : Matter := cyclePowerClock true p ⊗ₖ cyclePowerClock true p
  let R : Matter := cyclePowerClock false p ⊗ₖ cyclePowerClock false p
  have hZ : clockedMatter ctx 0 1 (if p then 2 else 1) -
      clockedMatter ctx 1 0 (if p then 2 else 1) =
        L * ctx.ω.matrix * Rᴴ - R * ctx.ω.matrix * Lᴴ := by
    cases p <;> simp [clockedMatter, hLA, hLB, L, R, cyclePowerClock,
      two_qubit_kronecker_pow]
  have hR : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      cyclePowerClock_unitary, Matrix.one_kronecker_one]
  have hK : L * Rᴴ = -J := by
    rw [show R = cyclePowerClock false p ⊗ₖ cyclePowerClock false p from rfl]
    simp only [L, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      cycleClock_mul_adj, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    cases p <;> simp [J, jointClockPauli, Complex.I_mul_I]
  have hL : L = -J * R := by
    rw [← hK, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hAdj : Jᴴ = J := by
    simp only [J, jointClockPauli, Matrix.conjTranspose_kronecker, clockPauli_adj]
  have hSq : J * J = 1 := by
    simp only [J, jointClockPauli, ← Matrix.mul_kronecker_mul,
      clockPauli_sq, Matrix.one_kronecker_one]
  let Z := clockedMatter ctx 0 1 (if p then 2 else 1) -
    clockedMatter ctx 1 0 (if p then 2 else 1)
  let W := R * ctx.ω.matrix * Rᴴ
  have hZW : Z = W * J - J * W := by
    change _ - _ = _
    rw [hZ, hL, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hAdj]
    simp only [W, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg,
      neg_neg, add_comm]
  change J * Z * J = -Z
  rw [hZW, Matrix.mul_sub, Matrix.sub_mul]
  have h : J * (W * J) * J = J * W := by
    calc
      _ = (J * W) * (J * J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSq, Matrix.mul_one]
  rw [h, ← Matrix.mul_assoc J J, hSq, Matrix.one_mul, neg_sub]

private theorem clockSkew_unrotate (ctx : QuantumContext B) (U : QMat)
    (hU : Uᴴ * U = 1) (n : ℕ) :
    clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n =
      ((1 : QMat) ⊗ₖ U)ᴴ * crossSkew ctx U n * ((1 : QMat) ⊗ₖ U) := by
  let F : Matter := (1 : QMat) ⊗ₖ U
  let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
  change Z = Fᴴ * (F * Z * Fᴴ) * F
  rw [show Fᴴ * (F * Z * Fᴴ) * F = (Fᴴ * F) * Z * (Fᴴ * F) by
    simp only [Matrix.mul_assoc], clock_frame_unitary U hU, Matrix.one_mul, Matrix.mul_one]

private theorem clockPauli_slices_rank (ctx : QuantumContext B) (U : QMat)
    (c : ℕ → Fin 3 → ℂ) (k : Fin 3) (hk : ∀ n, c n k = 0)
    (hs : ∀ n, clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n =
      ∑ j : Fin 3, clockPauli j ⊗ₖ (c n j • clockRotatedAxis U j)) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let v (i : Fin 2) := clockRotatedAxis U (if i = 0 then k + 1 else k + 2)
  let S := Submodule.span ℂ (Set.range v)
  have hS : Module.finrank ℂ S ≤ 2 := by
    refine (finrank_span_le_card (Set.range v)).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le v).trans_eq (Fintype.card_fin 2)
  apply paired_cross_rank_le_six ctx S hS
  intro n a b
  have e := congrArg (fun M => siteBSlice M a b) (hs n)
  have e' : siteBSlice (clockedMatter ctx 0 1 n) a b -
      siteBSlice (clockedMatter ctx 1 0 n) a b =
        ∑ j : Fin 3, (clockPauli j a b * c n j) • clockRotatedAxis U j := by
    ext i j
    have h := congrFun (congrFun e i) j
    simpa [siteBSlice, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_assoc] using h
  rw [e']
  apply Submodule.sum_mem S
  intro j _
  by_cases e : j = k
  · simp [e, hk]
  have hChoice : j = k + 1 ∨ j = k + 2 := by
    fin_cases k <;> fin_cases j <;> first | contradiction | (left; decide) | (right; decide)
  apply S.smul_mem
  apply Submodule.subset_span
  rcases hChoice with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

-- The arbitrary Bob unitary either omits an axis at both nonzero times, or
-- its signed cycle transports the same source to the checked cycle calculation.
private theorem canonical_cycle_arbitrary_bob_rank (ctx : QuantumContext B)
    (hLA : ∀ a, ctx.LA a = cycleClock (decide (a = 0)))
    (hLB : ∀ a, ctx.LB a = cycleClock (decide (a = 0)))
    (U : QMat) (hU : Uᴴ * U = 1)
    (hComm : ∀ m n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hTrace : ∀ n, (crossSkew ctx U n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let c (n : ℕ) (j : Fin 3) := clockPauliCoefficient j j (crossSkew ctx U n)
  have hJoint (p : Bool) (n : ℕ) :
      Commute (crossSkew ctx U n) (jointClockPauli (if p then 1 else 2)) := by
    have h := hComm (if p then 2 else 1) n
    rw [cycle_relative_joint_axis _ _ hLA hLB] at h
    simpa only [Commute, SemiconjBy, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h
  have hExpand (n : ℕ) : crossSkew ctx U n = ∑ j : Fin 3, c n j • jointClockPauli j := by
    have h := jointClockPauli_commutant _ (hJoint true n) (hJoint false n)
    simpa [Fin.sum_univ_three, c, hTrace n, add_assoc] using h
  have hs (n : ℕ) : clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n =
      ∑ j : Fin 3, clockPauli j ⊗ₖ (c n j • clockRotatedAxis U j) := by
    rw [clockSkew_unrotate ctx U hU, hExpand, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_smul, Matrix.smul_mul, jointClockPauli, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, clockRotatedAxis, Matrix.kronecker_smul]
  by_cases hMissing : ∃ j, c 1 j = 0 ∧ c 2 j = 0
  · obtain ⟨j,h1,h2⟩ := hMissing
    apply clockPauli_slices_rank ctx U c j _ hs
    intro n
    have hp : crossSkew ctx U n = crossSkew ctx U (n % 3) := by
      unfold crossSkew clockedMatter
      simp only [hLA, hLB]
      simp only [cycleClockJoint_mod _ n]
    dsimp only [c]
    rw [hp]
    have hb := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases h : n % 3
    · simp [crossSkew, clockedMatter, clockPauliCoefficient]
    · exact h1
    · exact h2
  have hAll (j : Fin 3) : c 1 j ≠ 0 ∨ c 2 j ≠ 0 := by
    by_contra! h
    exact hMissing ⟨j,h⟩
  have hAnti (p : Bool) (j : Fin 3) (hj : c (if p then 2 else 1) j ≠ 0) :=
    clockPauli_anticommute_support U (if p then 2 else 1) _ _
      (hs (if p then 2 else 1)) (cycle_left_axis_skew ctx hLA hLB p) j hj
  obtain ⟨inv,hAxes⟩ := clockThreeAxes_cycle U hU (c 1) (c 2)
    (hAnti false) (hAnti true) hAll
  exact cycle_pair_rank_parallel_axes ctx hLA hLB U hU inv hAxes hComm hTrace

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private two_qubit_kronecker_pow local_power_adjoint_mul temporal_branch_unitary from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private siteBSlice frame_eigenvalues_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_spectator siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private def leftRelativeClock (L : Qubit → QMat) (n : ℕ) : QMat :=
  L 0 ^ n * (L 1 ^ n)ᴴ

-- A common relative eigenframe controls the left-clock powers used by the skew.
private def FixedRelativeAxis (L : Qubit → QMat) : Prop :=
  ∀ n, Commute (leftRelativeClock L n) (relativeClock L 1)

private theorem diagonal_commute_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (e : ι → ℂ) (hc : Commute M (Matrix.diagonal e))
    (i j : ι) (hij : e i ≠ e j) : M i j = 0 := by
  have h := congrFun (congrFun hc.eq i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (M i j)] at h
  by_contra hne
  exact hij (mul_right_cancel₀ hne h).symm

private theorem clock_conj_pull_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (P A C : Matrix ι ι ℂ) (hP : P * Pᴴ = 1) :
    Pᴴ * (A * C) * P = (Pᴴ * A * P) * (Pᴴ * C * P) := by
  symm
  calc
    _ = Pᴴ * A * (P * Pᴴ) * C * P := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, Matrix.mul_one, Matrix.mul_assoc Pᴴ A, Matrix.mul_assoc]

private theorem clock_conj_push_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (P A C : Matrix ι ι ℂ) (hP : Pᴴ * P = 1) :
    P * (A * C) * Pᴴ = (P * A * Pᴴ) * (P * C * Pᴴ) := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    clock_conj_pull_product Pᴴ A C (by simpa only [Matrix.conjTranspose_conjTranspose] using hP)

private theorem leftRelativeClock_fixed_frame
    (L : Qubit → QMat) (hL : ∀ t, (L t)ᴴ * L t = 1)
    (hDet : (L 1).det = (L 0).det) (hFixed : FixedRelativeAxis L)
    (P : QMat) (hP : Pᴴ * P = 1) (e : Qubit → ℂ) (he : e 0 ≠ e 1)
    (hR : relativeClock L 1 = P * Matrix.diagonal e * Pᴴ) (n : ℕ) :
    ∃ k : Qubit → ℂ,
      leftRelativeClock L n = P * Matrix.diagonal k * Pᴴ ∧
      ∀ i, k (1 - i) = star (k i) := by
  let K := leftRelativeClock L n
  let M := Pᴴ * K * P
  let k : Qubit → ℂ := fun i => M i i
  have hP' := mul_eq_one_comm.mp hP
  have eR : Pᴴ * relativeClock L 1 * P = Matrix.diagonal e := by
    rw [hR]
    calc
      _ = (Pᴴ * P) * Matrix.diagonal e * (Pᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP, Matrix.one_mul, Matrix.mul_one]
  have hc : Commute M (Matrix.diagonal e) := by
    rw [← eR]
    change (Pᴴ * K * P) * _ = _ * (Pᴴ * K * P)
    rw [← clock_conj_pull_product _ _ _ hP', ← clock_conj_pull_product _ _ _ hP',
      (hFixed n).eq]
  have hM : M = Matrix.diagonal k := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [k]
    · simpa using diagonal_commute_entry M e hc 0 1 he
    · simpa using diagonal_commute_entry M e hc 1 0 he.symm
    · simp [k]
  have hK : K = P * Matrix.diagonal k * Pᴴ := by
    rw [← hM]
    change _ = P * (Pᴴ * K * P) * Pᴴ
    calc
      _ = (P * Pᴴ) * K * (P * Pᴴ) := by rw [hP', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hu₀ := mul_eq_one_comm.mp (local_power_adjoint_mul (L 0) (hL 0) n)
  have hu₁ := local_power_adjoint_mul (L 1) (hL 1) n
  have hu : K * Kᴴ = 1 := by
    simp only [K, leftRelativeClock, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((L 1 ^ n)ᴴ), hu₁, Matrix.one_mul, hu₀]
  have hD : K.det = 1 := by
    have h₀ := congrArg Matrix.det hu₀
    simpa only [K, leftRelativeClock, Matrix.det_mul, Matrix.det_conjTranspose,
      Matrix.det_pow, hDet, Matrix.det_one] using h₀
  have hud (i : Qubit) : k i * star (k i) = 1 :=
    frame_eigenvalues_unit K P hP hu k hK i
  have heD : k 0 * k 1 = 1 := by
    have hh := congrArg Matrix.det hP
    have hh' : P.det * Pᴴ.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_one, mul_comm] using hh
    have e' := hD
    rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
      mul_right_comm, hh', one_mul] at e'
    exact e'
  refine ⟨k,hK,?_⟩
  intro i
  fin_cases i
  · exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hud 0)) (heD.trans (hud 0).symm)
  · exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hud 1))
      ((mul_comm _ _).trans (heD.trans (hud 1).symm))

private theorem clock_skew_left_product (ctx : QuantumContext B) (n : ℕ) :
    let K := leftRelativeClock ctx.LA n ⊗ₖ leftRelativeClock ctx.LB n
    let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1) ^ n
    let W := R * ctx.ω.matrix * Rᴴ
    clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n = K * W - W * Kᴴ := by
  let L : Matter := (ctx.LA 0 ⊗ₖ ctx.LB 0) ^ n
  let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1) ^ n
  let W := R * ctx.ω.matrix * Rᴴ
  have hR := (temporal_branch_unitary ctx 1 n).1
  have hK : leftRelativeClock ctx.LA n ⊗ₖ leftRelativeClock ctx.LB n = L * Rᴴ := by
    rw [leftRelativeClock, leftRelativeClock, Matrix.mul_kronecker_mul,
      ← Matrix.conjTranspose_kronecker, ← two_qubit_kronecker_pow, ← two_qubit_kronecker_pow]
  change L * ctx.ω.matrix * Rᴴ - R * ctx.ω.matrix * Lᴴ = _ * W - W * _ᴴ
  rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h₁ : (L * Rᴴ) * W = L * ctx.ω.matrix * Rᴴ := by
    calc
      _ = L * (Rᴴ * R) * ctx.ω.matrix * Rᴴ := by simp only [W, Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.mul_one]
  have h₂ : W * (R * Lᴴ) = R * ctx.ω.matrix * Lᴴ := by
    calc
      _ = R * ctx.ω.matrix * (Rᴴ * R) * Lᴴ := by simp only [W, Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.mul_one]
  rw [h₁,h₂]

private theorem clock_similar_det (L : Qubit → QMat)
    (h : ∃ P : QMat, Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧ L 1 = P * L 0 * Pᴴ) :
    (L 1).det = (L 0).det := by
  obtain ⟨P,_,hP,hL⟩ := h
  have hd : P.det * Pᴴ.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hP
  rw [hL, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd, one_mul]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private siteBSlice frame_eigenvalues_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_spectator siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem clockFrame_conj_diagonal_normal (U : QMat) (hU : Uᴴ * U = 1)
    (d : Qubit → ℂ) :
    Commute (U * Matrix.diagonal d * Uᴴ) (U * Matrix.diagonal d * Uᴴ)ᴴ := by
  let D := Matrix.diagonal d
  have hAdj : (U * D * Uᴴ)ᴴ = U * Dᴴ * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  change _ * (U * D * Uᴴ)ᴴ = (U * D * Uᴴ)ᴴ * _
  rw [hAdj, ← clock_conj_push_product _ _ _ hU, ← clock_conj_push_product _ _ _ hU]
  simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_apply]
  have h : (fun i : Qubit => d i * star (d i)) = fun i => star (d i) * d i :=
    funext fun i => mul_comm _ _
  rw [h]

private theorem clock_normal_single_offdiag_zero (M : QMat) (hM : Commute M Mᴴ)
    (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h01 : M 0 1 = 0 ∨ M 1 0 = 0) :
    M = 0 := by
  have h := congrFun (congrFun hM.eq (0 : Qubit)) (0 : Qubit)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00,
    star_zero, mul_zero, zero_add] at h
  have hz : M 0 1 = 0 ∧ M 1 0 = 0 := by
    rcases h01 with e | e
    · rw [e, zero_mul, eq_comm] at h
      exact ⟨e, (mul_eq_zero.mp h).elim (fun he => star_eq_zero.mp he) id⟩
    · rw [e, mul_zero] at h
      exact ⟨(mul_eq_zero.mp h).elim id (fun he => star_eq_zero.mp he),e⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h11 | exact hz.1 | exact hz.2

private theorem clock_trace_diagonal_frame (D P : QMat) (hP : Pᴴ * P = 1)
    (e : Qubit → ℂ) (hD : D = P * Matrix.diagonal e * Pᴴ) :
    D.trace = e 0 + e 1 := by
  rw [hD, Matrix.trace_mul_cycle, hP, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two]

private theorem fixed_clock_pair_nonzero_trace_rank (ctx : QuantumContext B)
    (U : QMat) (hU : Uᴴ * U = 1)
    (hFixedA : FixedRelativeAxis ctx.LA) (hFixedB : FixedRelativeAxis ctx.LB)
    (hBtrace : (relativeClock ctx.LB 1).trace ≠ 0)
    (hLock : RelativeClockSpectraMatch (relativeClock ctx.LA 1) (relativeClock ctx.LB 1))
    (hComm : ∀ n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA 1 ⊗ₖ relativeClock ctx.LB 1)) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  obtain ⟨P,Q,a,b,hP,hQ,hA,hB,hne,hb,i,j,hij,hRatio⟩ := hLock
  have ha : a 0 ≠ a 1 := by
    intro ha
    apply hb
    have hsame (s t : Qubit) : a s = a t := by
      fin_cases s <;> fin_cases t <;> simp [ha]
    rw [hsame i j, div_self (hne j).1, eq_comm, div_eq_iff (hne 1).2, one_mul] at hRatio
    exact hRatio
  have hbOpp : b 0 + b 1 ≠ 0 := by
    rwa [clock_trace_diagonal_frame _ _ hQ b hB] at hBtrace
  let C := Qᴴ * U
  let V := C * Q
  have hC : Cᴴ * C = 1 := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᴴ, mul_eq_one_comm.mp hQ, Matrix.one_mul, hU]
  have hV : Vᴴ * V = 1 := by
    rw [show V = C * Q from rfl, Matrix.conjTranspose_mul]
    calc
      _ = Qᴴ * (Cᴴ * C) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hC, Matrix.mul_one, hQ]
  apply cross_rank_le_six_of_diagonal_skew ctx C hC
  intro n u v
  let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
  let E : Matter := P ⊗ₖ Q
  let M := Eᴴ * crossSkew ctx U n * E
  let N := Eᴴ * Z * E
  have hE : Eᴴ * E = 1 := by
    simp only [E, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP, hQ,
      Matrix.one_kronecker_one]
  have hMComm : Commute M (Matrix.diagonal a ⊗ₖ Matrix.diagonal b) :=
    framed_joint_commute _ _ a b P Q hP hQ hA hB _ (hComm n)
  have hMentry (s t k l : Qubit) (h : a s * b k ≠ a t * b l) :
      M (s,k) (t,l) = 0 := by
    rw [Matrix.diagonal_kronecker_diagonal] at hMComm
    exact diagonal_commute_entry _ _ hMComm _ _ h
  have hNDiag (s t k l : Qubit) (hst : s ≠ t) (hkl : k ≠ l) : N (s,k) (t,l) = 0 := by
    obtain ⟨α,hα,hαConj⟩ := leftRelativeClock_fixed_frame ctx.LA
      (fun c => (ctx.hLA_unit c).1) (clock_similar_det _ ctx.hLA_sim)
      hFixedA P hP a ha hA n
    obtain ⟨β,hβ,hβConj⟩ := leftRelativeClock_fixed_frame ctx.LB
      (fun c => (ctx.hLB_unit c).1) (clock_similar_det _ ctx.hLB_sim)
      hFixedB Q hQ b hb hB n
    let D : Matter := Matrix.diagonal α ⊗ₖ Matrix.diagonal β
    let K : Matter := leftRelativeClock ctx.LA n ⊗ₖ leftRelativeClock ctx.LB n
    let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1) ^ n
    let W := R * ctx.ω.matrix * Rᴴ
    have hK : K = E * D * Eᴴ := by
      simp only [K, hα, hβ, E, D, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul]
    have hEK : Eᴴ * K * E = D := by
      rw [hK]
      calc
        _ = (Eᴴ * E) * D * (Eᴴ * E) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, Matrix.one_mul, Matrix.mul_one]
    have hEK' : Eᴴ * Kᴴ * E = Dᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose hEK
    have hZW : Z = K * W - W * Kᴴ := clock_skew_left_product ctx n
    have hN : N = D * (Eᴴ * W * E) - (Eᴴ * W * E) * Dᴴ := by
      simp only [N, hZW, Matrix.mul_sub, Matrix.sub_mul,
        clock_conj_pull_product E _ _ (mul_eq_one_comm.mp hE), hEK, hEK']
    have ht : t = 1 - s := by
      fin_cases s <;> fin_cases t <;> first | contradiction | rfl
    have hl : l = 1 - k := by
      fin_cases k <;> fin_cases l <;> first | contradiction | rfl
    simp only [hN, D, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, Pi.star_apply,
      ht, hl, hαConj, hβConj, star_mul', star_star]
    ring
  have hFrame : M = (Pᴴ ⊗ₖ C) * Z * (P ⊗ₖ Cᴴ) := by
    let F : Matter := (1 : QMat) ⊗ₖ U
    calc
      _ = (Eᴴ * F) * Z * (Fᴴ * E) := by
        change Eᴴ * (F * Z * Fᴴ) * E = _
        simp only [Matrix.mul_assoc]
      _ = _ := by
        simp only [E, F, C, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hMN : M = ((1 : QMat) ⊗ₖ V) * N * (1 ⊗ₖ Vᴴ) := by
    have hVQ : V * Qᴴ = C := by
      rw [show V = C * Q from rfl, Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.mul_one]
    have hQV : Q * Vᴴ = Cᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose hVQ
    let F : Matter := (1 : QMat) ⊗ₖ V
    calc
      _ = (F * Eᴴ) * Z * (E * ((1 : QMat) ⊗ₖ Vᴴ)) := by
        rw [hFrame]
        simp only [F, E, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, hVQ, hQV]
      _ = _ := by
        change _ = F * (Eᴴ * Z * E) * _
        simp only [Matrix.mul_assoc]
  have hDiag (s t : Qubit) : siteBSlice M s t 0 1 = 0 ∧ siteBSlice M s t 1 0 = 0 := by
    by_cases hst : s = t
    · subst t
      exact ⟨hMentry s s 0 1 (fun e => hb (mul_left_cancel₀ (hne s).1 e)),
        hMentry s s 1 0 (fun e => hb.symm (mul_left_cancel₀ (hne s).1 e))⟩
    have hane : a s ≠ a t := by
      fin_cases s <;> fin_cases t <;> first | contradiction | exact ha | exact ha.symm
    have hMD (b' : Qubit) : siteBSlice M s t b' b' = 0 :=
      hMentry s t b' b' (fun e => hane (mul_right_cancel₀ (hne b').2 e))
    have hMoff : siteBSlice M s t 0 1 = 0 ∨ siteBSlice M s t 1 0 = 0 := by
      by_contra! e
      have e₁ := not_ne_iff.mp (fun h => e.1 (hMentry s t 0 1 h))
      have e₂ := not_ne_iff.mp (fun h => e.2 (hMentry s t 1 0 h))
      have hex : b 0 * b 0 = b 1 * b 1 := by
        apply mul_left_cancel₀ (hne s).1
        calc
          _ = (a s * b 0) * b 0 := by ring
          _ = (a t * b 1) * b 0 := by rw [e₁]
          _ = (a t * b 0) * b 1 := by ring
          _ = _ := by rw [← e₂]; ring
      have hex' : (b 0 - b 1) * (b 0 + b 1) = 0 := by linear_combination hex
      exact (mul_ne_zero (sub_ne_zero.mpr hb) hbOpp) hex'
    have hNN : siteBSlice N s t = Matrix.diagonal (fun k => siteBSlice N s t k k) := by
      ext k l
      by_cases h : k = l
      · subst l
        simp
      · simpa only [Matrix.diagonal_apply_ne _ h] using hNDiag s t k l hst h
    have hNormal : Commute (siteBSlice M s t) (siteBSlice M s t)ᴴ := by
      rw [hMN, siteBSlice_active, hNN]
      exact clockFrame_conj_diagonal_normal V hV _
    have hz := clock_normal_single_offdiag_zero _ hNormal (hMD 0) (hMD 1) hMoff
    simp [hz]
  have hPull : ((1 : QMat) ⊗ₖ C) * Z * (1 ⊗ₖ Cᴴ) =
      (P ⊗ₖ (1 : QMat)) * M * (Pᴴ ⊗ₖ (1 : QMat)) := by
    rw [hFrame]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (P ⊗ₖ (1 : QMat)),
      ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hP,
      Matrix.mul_one, Matrix.one_mul]
  have e := congrArg (fun X => siteBSlice X u v) hPull
  change siteBSlice (((1 : QMat) ⊗ₖ C) * Z * (1 ⊗ₖ Cᴴ)) u v =
    siteBSlice ((P ⊗ₖ (1 : QMat)) * M * (Pᴴ ⊗ₖ (1 : QMat))) u v at e
  rw [siteBSlice_active, siteBSlice_spectator] at e
  change C * (siteBSlice (clockedMatter ctx 0 1 n) u v -
    siteBSlice (clockedMatter ctx 1 0 n) u v) * Cᴴ = _ at e
  rw [e]
  constructor
  · simp [Matrix.sum_apply, (hDiag _ _).1]
  · simp [Matrix.sum_apply, (hDiag _ _).2]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private local_power_adjoint_mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

private theorem clock_star_commute (A C : QMat) (hC : Cᴴ * C = 1)
    (h : Commute A C) : Commute A Cᴴ := by
  have he := congrArg (fun M : QMat => Cᴴ * M * Cᴴ) h.eq
  have hC' := mul_eq_one_comm.mp hC
  change A * Cᴴ = Cᴴ * A
  calc
    _ = (Cᴴ * C) * A * Cᴴ := by rw [hC, Matrix.one_mul]
    _ = Cᴴ * (C * A) * Cᴴ := by simp only [Matrix.mul_assoc]
    _ = Cᴴ * (A * C) * Cᴴ := he.symm
    _ = Cᴴ * A * (C * Cᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hC', Matrix.mul_one]

private theorem leftRelativeClock_commuting (L : Qubit → QMat) (hL : (L 1)ᴴ * L 1 = 1)
    (h : Commute (L 0) (L 1)) (n : ℕ) :
    leftRelativeClock L n = relativeClock L 1 ^ n := by
  have hc := clock_star_commute _ _ hL h
  simp only [leftRelativeClock, relativeClock, pow_one, Matrix.conjTranspose_pow,
    hc.symm.mul_pow]
  exact (hc.pow_pow n n).eq

private theorem relativeClock_det_one (L : Qubit → QMat) (hL : (L 0)ᴴ * L 0 = 1)
    (hd : (L 1).det = (L 0).det) :
    (relativeClock L 1).det = 1 := by
  simpa only [relativeClock, pow_one, Matrix.det_mul, Matrix.det_conjTranspose, hd,
    Matrix.det_one] using congrArg Matrix.det hL

private theorem clock_trace_zero_square (A : QMat) (h : A.trace = 0) :
    A ^ 2 = (-A.det) • (1 : QMat) := by
  have ha : A 1 1 = -(A 0 0) := by
    have he : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    exact eq_neg_of_add_eq_zero_right he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, ha] <;> ring

private theorem leftRelativeClock_traceless_branches
    (L : Qubit → QMat) (hL : ∀ t, (L t)ᴴ * L t = 1)
    (hDet : (L 1).det = (L 0).det) (hT₀ : (L 0).trace = 0) (hT₁ : (L 1).trace = 0)
    (n : ℕ) :
    leftRelativeClock L n = if n % 2 = 0 then 1 else (relativeClock L 1)ᴴ := by
  let c : ℂ := -(L 0).det
  have hsq (i : Qubit) : L i ^ 2 = c • (1 : QMat) := by
    fin_cases i
    · exact clock_trace_zero_square _ hT₀
    · simpa only [hDet, c] using clock_trace_zero_square (L 1) hT₁
  have hc : c * star c = 1 := by
    have he := congrArg Matrix.det (hL 0)
    simpa only [c, star_neg, neg_mul_neg, Matrix.det_mul, Matrix.det_conjTranspose,
      Matrix.det_one, mul_comm] using he
  have hpow (i : Qubit) : L i ^ n = c ^ (n / 2) • L i ^ (n % 2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, hsq, smul_pow, one_pow,
      Matrix.mul_smul, Matrix.mul_one]
  have he : leftRelativeClock L n = leftRelativeClock L (n % 2) := by
    rw [leftRelativeClock, hpow 0, hpow 1, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, star_pow, ← mul_pow, hc, one_pow, one_smul]
    rfl
  rw [he]
  have hh := Nat.mod_lt n (by decide : 0 < 2)
  interval_cases h : n % 2
  · simp [leftRelativeClock]
  · have hAdj (i : Qubit) : L i = c • (L i)ᴴ := by
      calc
        _ = (L i ^ 2) * (L i)ᴴ := by
          rw [pow_two, Matrix.mul_assoc, mul_eq_one_comm.mp (hL i), Matrix.mul_one]
        _ = _ := by rw [hsq, Matrix.smul_mul, Matrix.one_mul]
    simp only [leftRelativeClock, relativeClock, pow_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Nat.one_ne_zero, if_false]
    calc
      _ = (c • (L 0)ᴴ) * (L 1)ᴴ := by rw [← hAdj 0]
      _ = (L 0)ᴴ * (c • (L 1)ᴴ) := by rw [Matrix.smul_mul, Matrix.mul_smul]
      _ = _ := by rw [← hAdj 1]

private def ClockPairFixed (L : Qubit → QMat) : Prop :=
  Commute (L 0) (L 1) ∨ (L 0).trace = 0

private theorem clock_fixed_left_axis
    (L : Qubit → QMat) (hL : ∀ t, (L t)ᴴ * L t = 1)
    (hSim : ∃ P : QMat, Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧ L 1 = P * L 0 * Pᴴ)
    (hFixed : ClockPairFixed L) : FixedRelativeAxis L := by
  intro n
  rcases hFixed with hc | htr
  · rw [leftRelativeClock_commuting L (hL 1) hc]
    exact (Commute.refl _).pow_left n
  · have hT₁ : (L 1).trace = 0 := by
      obtain ⟨P,hP,_,e⟩ := hSim
      rw [e, Matrix.trace_mul_cycle, hP, Matrix.one_mul, htr]
    rw [leftRelativeClock_traceless_branches L hL (clock_similar_det L hSim) htr hT₁]
    split
    · exact Commute.one_left _
    · exact (relativeClock_unitary L hL 1).trans
        (mul_eq_one_comm.mp (relativeClock_unitary L hL 1)).symm

private theorem clock_fixed_traceless_parity
    (L : Qubit → QMat) (hL : ∀ t, (L t)ᴴ * L t = 1)
    (hSim : ∃ P : QMat, Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧ L 1 = P * L 0 * Pᴴ)
    (hFixed : ClockPairFixed L) (hTrace : (relativeClock L 1).trace = 0) (n : ℕ) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      leftRelativeClock L n = ε • (if n % 2 = 0 then 1 else relativeClock L 1) := by
  have hDet := clock_similar_det L hSim
  have hRDet := relativeClock_det_one L (hL 0) hDet
  have hUnit := relativeClock_unitary L hL 1
  let R := relativeClock L 1
  change R.trace = 0 at hTrace
  have hAdj : Rᴴ = -R := by
    simpa only [hTrace, zero_smul, zero_sub] using
      determinant_one_clock_adjoint R hUnit hRDet
  rcases hFixed with hc | htr
  · have hSq : R ^ 2 = -1 := by
      simpa only [hTrace, zero_smul, zero_sub] using
        (determinant_one_clock_powers R hUnit hRDet).1
    refine ⟨(-1 : ℂ) ^ (n / 2), (neg_one_pow_eq_or ℂ (n / 2)), ?_⟩
    rw [leftRelativeClock_commuting L (hL 1) hc]
    change R ^ n = _
    have e : R ^ n = ((-1 : ℂ) ^ (n / 2)) • R ^ (n % 2) := by
      conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, hSq,
        ← neg_one_smul ℂ (1 : QMat), smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one]
    rw [e]
    have hh := Nat.mod_lt n (by decide : 0 < 2)
    interval_cases h : n % 2 <;> simp [R]
  · have hT₁ : (L 1).trace = 0 := by
      obtain ⟨P,hP,_,e⟩ := hSim
      rw [e, Matrix.trace_mul_cycle, hP, Matrix.one_mul, htr]
    rw [leftRelativeClock_traceless_branches L hL hDet htr hT₁]
    by_cases e : n % 2 = 0
    · exact ⟨1,Or.inl rfl,by simp [e]⟩
    · exact ⟨-1,Or.inr rfl,by simpa [e] using hAdj⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_spectator siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem clockPauli_Z_diagonal :
    clockPauli 2 = Matrix.diagonal (fun i : Qubit => if i = 0 then (1 : ℂ) else -1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem clock_traceless_frame_axis (M P : QMat) (hP : Pᴴ * P = 1)
    (e : Qubit → ℂ) (he : M = P * Matrix.diagonal e * Pᴴ) (htr : M.trace = 0) :
    M = e 0 • (P * clockPauli 2 * Pᴴ) := by
  have hs := clock_trace_diagonal_frame M P hP e he
  rw [htr, eq_comm] at hs
  have ht : e 1 = -e 0 := eq_neg_of_add_eq_zero_right hs
  have hD : Matrix.diagonal e = e 0 • clockPauli 2 := by
    rw [clockPauli_Z_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl
      · rw [if_pos rfl, mul_one]
      · rw [if_neg one_ne_zero, mul_neg, mul_one, ht]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul, mul_zero]
  rw [he, hD, Matrix.mul_smul, Matrix.smul_mul]

private theorem clock_pauli_frame (P : QMat) (hP : Pᴴ * P = 1)
    (X : QMat) (hX : (P * clockPauli 2 * Pᴴ) * X * (P * clockPauli 2 * Pᴴ) = X)
    (ht : X.trace = 0) :
    ∃ z : ℂ, X = z • (P * clockPauli 2 * Pᴴ) := by
  let Y := Pᴴ * X * P
  have hy : X = P * Y * Pᴴ := by
    calc
      _ = (P * Pᴴ) * X * (P * Pᴴ) := by
        rw [mul_eq_one_comm.mp hP, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Y, Matrix.mul_assoc]
  by_cases hY : Y = 0
  · exact ⟨0, by simp [hy, hY]⟩
  have htr : Y.trace = 0 := by
    rw [show Y = Pᴴ * X * P from rfl, Matrix.trace_mul_cycle, mul_eq_one_comm.mp hP,
      Matrix.one_mul, ht]
  have hYP : clockPauli 2 * Y * clockPauli 2 = Y := by
    calc
      _ = Pᴴ * ((P * clockPauli 2 * Pᴴ) * X * (P * clockPauli 2 * Pᴴ)) * P := by
        simp only [Y, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP,
          Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hX]
  obtain ⟨c,_,hc⟩ := clockPauli_even_axis Y 2 htr hY hYP
  exact ⟨c, by rw [hy, hc, Matrix.mul_smul, Matrix.smul_mul]⟩

private theorem clockPauli_Z_slice (D : QMat) (M : Matter) (i j : Qubit) :
    siteBSlice ((clockPauli 2 ⊗ₖ D) * M * (clockPauli 2 ⊗ₖ D)) i j =
      (if i = j then 1 else -1 : ℂ) • (D * siteBSlice M i j * D) := by
  have hFac : clockPauli 2 ⊗ₖ D =
      (clockPauli 2 ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ D) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hFac' : clockPauli 2 ⊗ₖ D =
      ((1 : QMat) ⊗ₖ D) * (clockPauli 2 ⊗ₖ (1 : QMat)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h := siteBSlice_spectator (clockPauli 2) (clockPauli 2)
    (((1 : QMat) ⊗ₖ D) * M * (1 ⊗ₖ D)) i j
  have he : (clockPauli 2 ⊗ₖ D) * M * (clockPauli 2 ⊗ₖ D) =
      (clockPauli 2 ⊗ₖ (1 : QMat)) * (((1 : QMat) ⊗ₖ D) * M * (1 ⊗ₖ D)) *
        (clockPauli 2 ⊗ₖ (1 : QMat)) := by
    nth_rw 1 [hFac]
    rw [hFac']
    simp only [Matrix.mul_assoc]
  rw [he, h]
  simp only [siteBSlice_active, clockPauli_Z_diagonal, Matrix.diagonal_apply, Fin.sum_univ_two]
  have cases₂ (k : Qubit) : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hi := cases₂ i
  have hj := cases₂ j
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [if_true, if_neg (zero_ne_one : (0 : Qubit) ≠ 1),
      if_neg (one_ne_zero : (1 : Qubit) ≠ 0), one_mul, mul_one, mul_zero,
      zero_mul, neg_mul_neg, one_smul, zero_smul, zero_add, add_zero]

private theorem clock_axis_involution (P : QMat) (hP : Pᴴ * P = 1) :
    let Z := P * clockPauli 2 * Pᴴ
    Z * Z = 1 := by
  dsimp
  rw [← clock_conj_push_product _ _ _ hP, clockPauli_sq, Matrix.mul_one,
    mul_eq_one_comm.mp hP]

private theorem clock_axis_frame_trace (P X : QMat) (hP : Pᴴ * P = 1)
    (hAnti : (P * clockPauli 2 * Pᴴ) * X * (P * clockPauli 2 * Pᴴ) = -X) :
    X.trace = 0 := by
  have e := congrArg Matrix.trace hAnti
  rw [Matrix.trace_mul_cycle, clock_axis_involution P hP, Matrix.one_mul, Matrix.trace_neg] at e
  linear_combination (1 / 2 : ℂ) * e

private theorem fixed_clock_traceless_slices_rank (ctx : QuantumContext B)
    (P Q V : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (hV : Vᴴ * V = 1)
    (hOddEven : ∀ n,
      let L := P * clockPauli 2 * Pᴴ
      let R := Q * clockPauli 2 * Qᴴ
      let R' := V * clockPauli 2 * Vᴴ
      let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
      (L ⊗ₖ R) * Z * (L ⊗ₖ R) = -Z ∧ (L ⊗ₖ R') * Z * (L ⊗ₖ R') = Z) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let L := P * clockPauli 2 * Pᴴ
  let R := Q * clockPauli 2 * Qᴴ
  let R' := V * clockPauli 2 * Vᴴ
  let v (i : Fin 2) := if i = 0 then R else R'
  let S := Submodule.span ℂ (Set.range v)
  have hS : Module.finrank ℂ S ≤ 2 := by
    refine (finrank_span_le_card (Set.range v)).trans ?_
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le v).trans_eq (Fintype.card_fin 2)
  apply paired_cross_rank_le_six ctx S hS
  intro n i j
  let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
  let E : Matter := P ⊗ₖ (1 : QMat)
  let M := Eᴴ * Z * E
  have hE : Eᴴ * E = 1 := by
    simp only [E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hP, Matrix.one_kronecker_one]
  have hRot (W : QMat) : Eᴴ * (L ⊗ₖ W) * E = clockPauli 2 ⊗ₖ W := by
    simp only [E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, L, ← Matrix.mul_assoc Pᴴ,
      hP, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_one]
  obtain ⟨hA,hC⟩ := hOddEven n
  change (L ⊗ₖ R) * Z * (L ⊗ₖ R) = -Z at hA
  change (L ⊗ₖ R') * Z * (L ⊗ₖ R') = Z at hC
  have hTransport (W : QMat) (Y : Matter) (h : (L ⊗ₖ W) * Z * (L ⊗ₖ W) = Y) :
      (clockPauli 2 ⊗ₖ W) * M * (clockPauli 2 ⊗ₖ W) = Eᴴ * Y * E := by
    have he := congrArg (fun X : Matter => Eᴴ * X * E) h
    change Eᴴ * ((L ⊗ₖ W) * Z * (L ⊗ₖ W)) * E = Eᴴ * Y * E at he
    rw [clock_conj_pull_product _ _ _ (mul_eq_one_comm.mp hE),
      clock_conj_pull_product _ _ _ (mul_eq_one_comm.mp hE), hRot] at he
    exact he
  have hM (s t : Qubit) : siteBSlice M s t ∈ S := by
    let X := siteBSlice M s t
    have hm := hTransport R (-Z) hA
    rw [Matrix.mul_neg, Matrix.neg_mul] at hm
    have h := congrArg (fun N => siteBSlice N s t) hm
    have h' := congrArg (fun N => siteBSlice N s t) (hTransport R' Z hC)
    change siteBSlice ((clockPauli 2 ⊗ₖ R) * M * (clockPauli 2 ⊗ₖ R)) s t =
      siteBSlice (-(M)) s t at h
    change siteBSlice ((clockPauli 2 ⊗ₖ R') * M * (clockPauli 2 ⊗ₖ R')) s t =
      X at h'
    rw [clockPauli_Z_slice] at h h'
    change (if s = t then 1 else -1 : ℂ) • (R * X * R) = -X at h
    change (if s = t then 1 else -1 : ℂ) • (R' * X * R') = X at h'
    by_cases he : s = t
    · simp only [he, if_true, one_smul] at h h'
      obtain ⟨z,hz⟩ := clock_pauli_frame V hV X h' (clock_axis_frame_trace Q X hQ h)
      change X ∈ S
      rw [hz]
      exact S.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩)
    · simp only [he, if_false, neg_one_smul, neg_inj] at h h'
      have hh : R' * X * R' = -X := by
        simpa only [neg_neg] using congrArg Neg.neg h'
      obtain ⟨z,hz⟩ := clock_pauli_frame Q hQ X h (clock_axis_frame_trace V X hV hh)
      change X ∈ S
      rw [hz]
      exact S.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩)
  have hz : Z = E * M * Eᴴ := by
    calc
      _ = (E * Eᴴ) * Z * (E * Eᴴ) := by rw [mul_eq_one_comm.mp hE, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [M, Matrix.mul_assoc]
  change siteBSlice Z i j ∈ S
  rw [hz, show E = P ⊗ₖ (1 : QMat) from rfl, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, siteBSlice_spectator]
  exact S.sum_mem fun s _ => S.sum_mem fun t _ => S.smul_mem _ (hM s t)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

set_option maxHeartbeats 1600000 in
private theorem fixed_clock_pair_zero_trace_rank (ctx : QuantumContext B)
    (U : QMat) (hU : Uᴴ * U = 1)
    (hFixedA : ClockPairFixed ctx.LA) (hFixedB : ClockPairFixed ctx.LB)
    (hBtrace : (relativeClock ctx.LB 1).trace = 0)
    (hLock : RelativeClockSpectraMatch (relativeClock ctx.LA 1) (relativeClock ctx.LB 1))
    (hComm : ∀ n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA 1 ⊗ₖ relativeClock ctx.LB 1)) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  obtain ⟨P,Q,a,b,hP,hQ,hA,hB,hne,hb,i,j,hij,hRatio⟩ := hLock
  have hbt : b 0 + b 1 = 0 := (clock_trace_diagonal_frame _ _ hQ b hB).symm.trans hBtrace
  have hOpp : b 0 = -b 1 := eq_neg_of_add_eq_zero_left hbt
  have haij : a i = -(a j) := by
    rw [hOpp, neg_div, div_self (hne 1).2, div_eq_iff (hne j).1, neg_one_mul] at hRatio
    exact hRatio
  have hAt : (relativeClock ctx.LA 1).trace = 0 := by
    rw [clock_trace_diagonal_frame _ _ hP a hA]
    fin_cases i <;> fin_cases j <;>
      first | contradiction | (change a 0 = -a 1 at haij; rw [haij]; abel) |
        (change a 1 = -a 0 at haij; rw [haij]; abel)
  let V := Uᴴ * Q
  have hV : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hU, Matrix.one_mul, hQ]
  let A := P * clockPauli 2 * Pᴴ
  let D := Q * clockPauli 2 * Qᴴ
  let D' := V * clockPauli 2 * Vᴴ
  let J : Matter := A ⊗ₖ D
  let J' : Matter := A ⊗ₖ D'
  let R_A := relativeClock ctx.LA 1
  let R_B := relativeClock ctx.LB 1
  have hAx : R_A = a 0 • A := clock_traceless_frame_axis _ _ hP a hA hAt
  have hBx : R_B = b 0 • D := clock_traceless_frame_axis _ _ hQ b hB hBtrace
  let r := a 0 * b 0
  have hr : r ≠ 0 := mul_ne_zero (hne 0).1 (hne 0).2
  have hJ : R_A ⊗ₖ R_B = r • J := by
    rw [hAx, hBx, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have hJ_sq : J * J = 1 := by
    simp only [J, ← Matrix.mul_kronecker_mul, A, D, clock_axis_involution _ hP,
      clock_axis_involution _ hQ, Matrix.one_kronecker_one]
  have hJ'_sq : J' * J' = 1 := by
    simp only [J', ← Matrix.mul_kronecker_mul, A, D', clock_axis_involution _ hP,
      clock_axis_involution _ hV, Matrix.one_kronecker_one]
  let F : Matter := (1 : QMat) ⊗ₖ U
  have hF := clock_frame_unitary U hU
  have hFJ : Fᴴ * J * F = J' := by
    simp only [F, J, J', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, D, D', V,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  apply fixed_clock_traceless_slices_rank ctx P Q V hP hQ hV
  intro n
  let Z := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
  change J * Z * J = -Z ∧ J' * Z * J' = Z
  have hC := (hComm n).eq
  change (F * Z * Fᴴ) * (R_A ⊗ₖ R_B) = (R_A ⊗ₖ R_B) * (F * Z * Fᴴ) at hC
  rw [hJ, Matrix.mul_smul, Matrix.smul_mul] at hC
  have hC' := congrArg (fun X : Matter => Fᴴ * X * F)
    (smul_right_injective Matter hr hC)
  have hRight : J' * Z * J' = Z := by
    have he : Z * J' = J' * Z := calc
      _ = (Fᴴ * F) * Z * (Fᴴ * J * F) := by rw [hFJ, hF, Matrix.one_mul]
      _ = Fᴴ * ((F * Z * Fᴴ) * J) * F := by simp only [Matrix.mul_assoc]
      _ = Fᴴ * (J * (F * Z * Fᴴ)) * F := hC'
      _ = (Fᴴ * J * F) * Z * (Fᴴ * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFJ, hF, Matrix.mul_one]
    rw [← he, Matrix.mul_assoc, hJ'_sq, Matrix.mul_one]
  refine ⟨?_,hRight⟩
  obtain ⟨x,hx,hleftA⟩ := clock_fixed_traceless_parity ctx.LA (fun t => (ctx.hLA_unit t).1)
    ctx.hLA_sim hFixedA hAt n
  obtain ⟨y,hy,hleftB⟩ := clock_fixed_traceless_parity ctx.LB (fun t => (ctx.hLB_unit t).1)
    ctx.hLB_sim hFixedB hBtrace n
  have hs : star (x * y) = x * y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  let K : Matter := leftRelativeClock ctx.LA n ⊗ₖ leftRelativeClock ctx.LB n
  let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1) ^ n
  let W := R * ctx.ω.matrix * Rᴴ
  have hZ : Z = K * W - W * Kᴴ := clock_skew_left_product ctx n
  by_cases hEven : n % 2 = 0
  · have hK : K = (x * y) • (1 : Matter) := by
      simp only [K, hleftA, hleftB, hEven, if_true, Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one, mul_comm y x]
    have hz : Z = 0 := by
      rw [hZ, hK, Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
    simp [hz]
  have hKA : K = (x * y) • (R_A ⊗ₖ R_B) := by
    simp only [K, hleftA, hleftB, hEven, if_false, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, R_A, R_B, mul_comm y x]
  have hAdj (L : Qubit → QMat) (hu : ∀ t, (L t)ᴴ * L t = 1)
      (hd : (L 1).det = (L 0).det) (ht : (relativeClock L 1).trace = 0) :
      (relativeClock L 1)ᴴ = -relativeClock L 1 := by
    rw [determinant_one_clock_adjoint _ (relativeClock_unitary L hu 1)
      (relativeClock_det_one L (hu 0) hd), ht, zero_smul, zero_sub]
  have hAdA := hAdj ctx.LA (fun t => (ctx.hLA_unit t).1) (clock_similar_det _ ctx.hLA_sim) hAt
  have hAdB := hAdj ctx.LB (fun t => (ctx.hLB_unit t).1) (clock_similar_det _ ctx.hLB_sim) hBtrace
  change R_Aᴴ = -R_A at hAdA
  change R_Bᴴ = -R_B at hAdB
  have hK' : Kᴴ = K := by
    rw [hKA, Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_kronecker, hAdA, hAdB]
    ext s t
    simp [Matrix.kroneckerMap_apply]
  have hk : K = ((x * y) * r) • J := by rw [hKA, hJ, smul_smul]
  rw [hZ, hK', hk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  have hJZ : J * (J * W - W * J) * J = -(J * W - W * J) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc J J, hJ_sq, Matrix.one_mul, neg_sub]
    congr 1
    calc
      _ = (J * W) * (J * J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ_sq, Matrix.mul_one]
  rw [hJZ, smul_neg]

-- Both fixed-axis cases return into the same paired rectangle rank bound.
private theorem fixed_clock_pair_rank (ctx : QuantumContext B)
    (U : QMat) (hU : Uᴴ * U = 1)
    (hFixedA : ClockPairFixed ctx.LA) (hFixedB : ClockPairFixed ctx.LB)
    (hLock : RelativeClockSpectraMatch (relativeClock ctx.LA 1) (relativeClock ctx.LB 1))
    (hComm : ∀ n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA 1 ⊗ₖ relativeClock ctx.LB 1)) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  by_cases hTrace : (relativeClock ctx.LB 1).trace = 0
  · exact fixed_clock_pair_zero_trace_rank ctx U hU hFixedA hFixedB hTrace hLock hComm
  · exact fixed_clock_pair_nonzero_trace_rank ctx U hU
      (clock_fixed_left_axis ctx.LA (fun c => (ctx.hLA_unit c).1) ctx.hLA_sim hFixedA)
      (clock_fixed_left_axis ctx.LB (fun c => (ctx.hLB_unit c).1) ctx.hLB_sim hFixedB)
      hTrace hLock hComm

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll

open ConcreteSemantics Mediation Process HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open private siteBSlice frame_eigenvalues_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private siteBSlice_spectator siteBSlice_active inQuantumShadowKernel_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private two_qubit_kronecker_pow local_power_adjoint_mul temporal_branch_unitary from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private localLiftB_mem_swap from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

set_option maxHeartbeats 400000

private theorem clock_norm_factor (d : ℂ) (hd : star d * d = 1) :
    ∃ z : ℂ, star z * z = 1 ∧ z ^ 2 * d = 1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (star d) (by decide : 0 < 2)
  refine ⟨z,?_,by rw [hz,hd]⟩
  have h : (star z * z) ^ 2 = 1 := by
    rw [mul_pow, ← star_pow, hz, star_star, mul_comm, hd]
  have hn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg _
  have hh : Complex.normSq z ^ 2 = 1 := by
    rw [mul_comm (star z) z, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow] at h
    exact Complex.ofReal_injective h
  have h1 : Complex.normSq z = 1 := by nlinarith
  rw [mul_comm, Complex.star_def, Complex.mul_conj, h1, Complex.ofReal_one]

private theorem clock_pair_normalize (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1) (hD : (L 1).det = (L 0).det) :
    ∃ z : ℂ, star z * z = 1 ∧
      (∀ a, (z • L a)ᴴ * (z • L a) = 1 ∧ (z • L a).det = 1) := by
  have hd : star (L 0).det * (L 0).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] using
      congrArg Matrix.det (hU 0)
  obtain ⟨z,hz,hdz⟩ := clock_norm_factor _ hd
  refine ⟨z,hz,fun a => ⟨?_,?_⟩⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz,
      one_smul, hU]
  · rw [Matrix.det_smul, show Fintype.card Qubit = 2 from Fintype.card_fin 2]
    fin_cases a
    · exact hdz
    · change z ^ 2 * (L 1).det = 1
      rwa [hD]

private theorem clock_relative_phase (L : Qubit → QMat) (z : ℂ) (hz : star z * z = 1)
    (n : ℕ) : relativeClock (fun a => z • L a) n = relativeClock L n := by
  simp only [relativeClock, smul_pow, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [star_pow, ← mul_pow, mul_eq_one_comm.mp hz, one_pow, one_smul]

private theorem clock_similar_trace (L : Qubit → QMat)
    (h : ∃ P : QMat, Pᴴ * P = 1 ∧ P * Pᴴ = 1 ∧ L 1 = P * L 0 * Pᴴ) :
    (L 1).trace = (L 0).trace := by
  obtain ⟨P,hP,_,he⟩ := h
  rw [he, Matrix.trace_mul_cycle, hP, Matrix.one_mul]

private theorem clock_unitary_det_frame (R P : QMat) (e : Qubit → ℂ)
    (hP : Pᴴ * P = 1) (hR : Rᴴ * R = 1) (hd : R.det = 1)
    (he : R = P * Matrix.diagonal e * Pᴴ) :
    e 1 = star (e 0) ∧ star (e 0) * e 0 = 1 := by
  have hp : Pᴴ.det * P.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hP
  have hn := frame_eigenvalues_unit _ _ hP (mul_eq_one_comm.mp hR) _ he 0
  have hh := hd
  rw [he, Matrix.det_mul, Matrix.det_mul, mul_comm _ Pᴴ.det, ← mul_assoc,
      hp, one_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hh
  exact ⟨mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hh) (hh.trans hn.symm), mul_eq_one_comm.mp hn⟩

private theorem clock_traceless_relative_frame (R : QMat)
    (hR : Rᴴ * R = 1) (hd : R.det = 1) (ht : R.trace = 0) :
    ∃ P : QMat, Pᴴ * P = 1 ∧
      Pᴴ * R * P = Matrix.diagonal (fun k : Qubit => if k = 0 then Complex.I else -Complex.I) := by
  obtain ⟨P,e,hP,he⟩ := qubit_unitary_diagonal_frame R hR
  have hsum := clock_trace_diagonal_frame R P hP e he
  have hneg : e 1 = -e 0 := by rw [ht] at hsum; exact eq_neg_of_add_eq_zero_right hsum.symm
  obtain ⟨hstar,hunit⟩ := clock_unitary_det_frame R P e hP hR hd he
  have hsq : e 0 ^ 2 = -1 := by rw [← hstar, hneg] at hunit; linear_combination -hunit
  have hsign : e 0 = Complex.I ∨ e 0 = -Complex.I := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [Complex.I_sq, hsq]
  let D : QMat := Matrix.diagonal (fun k : Qubit => if k = 0 then Complex.I else -Complex.I)
  rcases hsign with h | h
  · refine ⟨P,hP,?_⟩
    simp only [he, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, hneg]
  · let X : QMat := !![0, 1; 1, 0]
    have hX : Xᴴ * X = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨P * X, ?_, ?_⟩
    · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P,
        hP, Matrix.one_mul, hX]
    · rw [he, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul]
      change Xᴴ * (Matrix.diagonal e * X) = D
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, X, Matrix.mul_apply, Fin.sum_univ_two, h, hneg]

private theorem clock_frame_push_pull {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P M : CMatrix ι ι) (hP : Pᴴ * P = 1) : P * (Pᴴ * M * P) * Pᴴ = M := by
  have hp := mul_eq_one_comm.mp hP
  calc
    _ = (P * Pᴴ) * M * (P * Pᴴ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hp, Matrix.one_mul, Matrix.mul_one]

-- In the relative eigenframe, the traces fix both diagonal entries. The remaining
-- unitary freedom is the phase of the off-diagonal entry.
private theorem clock_trace_one_relative_canonical (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1) (hD : ∀ a, (L a).det = 1)
    (hT : ∀ a, (L a).trace = 1) (hR : (relativeClock L 1).trace = 0) :
    ∃ P : QMat, Pᴴ * P = 1 ∧ ∀ a, Pᴴ * L a * P = cycleClock (decide (a = 0)) := by
  let R := relativeClock L 1
  obtain ⟨P,hP,hPR⟩ := clock_traceless_relative_frame R
    (relativeClock_unitary _ hU 1) (relativeClock_det_one _ (hU 0) (by rw [hD,hD])) hR
  let A := Pᴴ * L 0 * P
  let C := Pᴴ * L 1 * P
  have hp := mul_eq_one_comm.mp hP
  have hCA : L 0 = L 1 * R := by
    simp only [R, relativeClock, pow_one, ← Matrix.mul_assoc, mul_eq_one_comm.mp (hU 1),
      Matrix.one_mul]
  have hAC : A = C * Matrix.diagonal (fun k : Qubit => if k = 0 then Complex.I else -Complex.I) := by
    change Pᴴ * L 0 * P = _
    rw [hCA, clock_conj_pull_product _ _ _ hp, hPR]
  have hCt : C.trace = 1 := by
    dsimp only [C]
    rw [Matrix.trace_mul_cycle, hp, Matrix.one_mul, hT]
  have hAt : A.trace = 1 := by
    dsimp only [A]
    rw [Matrix.trace_mul_cycle, hp, Matrix.one_mul, hT]
  have hCu : Cᴴ * C = 1 := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ, hp, Matrix.one_mul,
      ← Matrix.mul_assoc (L 1)ᴴ (L 1), hU, hP]
  have hCd : C.det = 1 := by
    dsimp only [C]
    rw [Matrix.det_mul, Matrix.det_mul, hD, mul_one]
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hP
  have hCdiag : C 0 0 = ⟨1/2, -1/2⟩ ∧ C 1 1 = ⟨1/2, 1/2⟩ := by
    rw [hAC] at hAt
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_diagonal,
      if_true, if_false, one_ne_zero] at hCt hAt
    have hi : (⟨1/2, -1/2⟩ : ℂ) = (1 - Complex.I) / 2 := by
      apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im]
    have hj : (⟨1/2, 1/2⟩ : ℂ) = (1 + Complex.I) / 2 := by
      apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im]
    rw [hi,hj]
    constructor
    · linear_combination hCt / 2 - Complex.I / 2 * hAt + (C 0 0 - C 1 1) / 2 * Complex.I_sq
    · linear_combination hCt / 2 + Complex.I / 2 * hAt - (C 0 0 - C 1 1) / 2 * Complex.I_sq
  have hOff : C 1 0 = -star (C 0 1) := by
    have e := congrFun (congrFun (determinant_one_clock_adjoint C hCu hCd) (1 : Qubit)) (0 : Qubit)
    simpa only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne one_ne_zero, smul_zero, zero_sub, ← neg_eq_iff_eq_neg] using e.symm
  let q : ℂ := (cycleClock false) 0 1
  have hq : q = ⟨-1/2, 1/2⟩ := rfl
  have hqn : star q * q = (1/2 : ℂ) := by
    rw [hq]
    apply Complex.ext <;> norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im]
  have hnorm : star (C 0 1) * C 0 1 = (1/2 : ℂ) := by
    have e := congrFun (congrFun hCu (1 : Qubit)) (1 : Qubit)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, hCdiag.2] at e
    have h : star (⟨1/2, 1/2⟩ : ℂ) * ⟨1/2, 1/2⟩ = (1/2 : ℂ) := by
      apply Complex.ext <;> norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im]
    rw [h] at e
    linear_combination e
  let f := C 0 1 / q
  have hq0 : q ≠ 0 := by intro h; norm_num [h] at hqn
  have hf : star f * f = 1 := by
    rw [show star f = star (C 0 1) / star q by simp [f]]
    rw [div_mul_div_comm, hnorm, hqn, div_self (by norm_num : (1/2 : ℂ) ≠ 0)]
  let E : QMat := Matrix.diagonal (fun i : Qubit => if i = 0 then f else 1)
  have hE : Eᴴ * E = 1 := by
    dsimp only [E]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> try simp
    exact hf
  have hC : Eᴴ * C * E = cycleClock false := by
    have h0 : C 0 1 = f * q := by dsimp only [f]; exact (div_mul_cancel₀ _ hq0).symm
    have h1 : star f * C 0 1 = q := by rw [h0, ← mul_assoc, hf, one_mul]
    have h2 : C 1 0 * f = -star q := by
      rw [hOff,h0,star_mul,neg_mul,mul_assoc,hf,mul_one]
    have hDiag : ∀ z : ℂ, star f * (z * f) = z := by
      intro z
      rw [mul_comm z f, ← mul_assoc, hf, one_mul]
    ext i j
    dsimp only [E]
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j
    · simpa [cycleClock, hCdiag.1] using (mul_assoc (star f) (C 0 0) f).trans (hDiag (C 0 0))
    · simpa using h1
    · have h10 : (cycleClock false) 1 0 = -star q := by
        apply Complex.ext <;> norm_num [q, cycleClock, Complex.star_def]
      simpa using h2.trans h10.symm
    · simpa [cycleClock] using hCdiag.2
  have hA : Eᴴ * A * E = cycleClock true := by
    rw [hAC, clock_conj_pull_product _ _ _ (mul_eq_one_comm.mp hE), hC]
    have hED : Eᴴ * Matrix.diagonal (fun k : Qubit => if k = 0 then Complex.I else -Complex.I) *
        E = Matrix.diagonal (fun k : Qubit => if k = 0 then Complex.I else -Complex.I) := by
      dsimp only [E]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> try simp [mul_right_comm _ Complex.I]
      exact hf
    rw [hED]
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> norm_num [Matrix.mul_diagonal, cycleClock, Complex.mul_re, Complex.mul_im]
  refine ⟨P * E,?_,fun a => ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P,
      hP, Matrix.one_mul, hE]
  · have h (i : Qubit) : (P * E)ᴴ * L i * (P * E) = Eᴴ * (Pᴴ * L i * P) * E := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h]
    fin_cases a
    · exact hA
    · exact hC


private theorem clock_joint_frame_unitary (P Q : QMat) (hP : Pᴴ * P = 1)
    (hQ : Qᴴ * Q = 1) : (P ⊗ₖ Q : Matter)ᴴ * (P ⊗ₖ Q) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP, hQ,
    Matrix.one_kronecker_one]

private theorem clock_frame_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P M : CMatrix ι ι) (hP : Pᴴ * P = 1) (n : ℕ) :
    (P * M * Pᴴ) ^ n = P * M ^ n * Pᴴ := by
  induction n with
  | zero => simp [mul_eq_one_comm.mp hP]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP, Matrix.one_mul]

private def clockCenteredRay {ι : Type*} [DecidableEq ι] (v : ι → ℂ) :
    CMatrix ι ι := 1 - (4 : ℂ) • Matrix.vecMulVec v (star v)

private theorem clockCenteredRay_det (v : Qubit → ℂ) :
    (clockCenteredRay v).det =
      1 - 4 * (v 0 * star (v 0) + v 1 * star (v 1)) := by
  simp only [clockCenteredRay, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero]
  ring

private theorem clockCenteredRay_ne_zero (v : Qubit → ℂ) : clockCenteredRay v ≠ 0 := by
  intro h
  have htr := congrArg Matrix.trace h
  have hd := clockCenteredRay_det v
  rw [h] at hd
  have hz : (0 : QMat).det = 0 := by simp [Matrix.det_fin_two]
  rw [hz] at hd
  change (clockCenteredRay v).trace = (0 : QMat).trace at htr
  rw [clockCenteredRay, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
    Matrix.trace_zero, show Fintype.card Qubit = 2 from Fintype.card_fin 2,
    Matrix.trace, Fin.sum_univ_two] at htr
  change (2 : ℂ) - 4 * (v 0 * star (v 0) + v 1 * star (v 1)) = 0 at htr
  have hn : (1 : ℂ) = 0 := by linear_combination htr + hd
  exact one_ne_zero hn

private theorem clockCenteredRay_adj {ι : Type*} [DecidableEq ι] (v : ι → ℂ) :
    (clockCenteredRay v)ᴴ = clockCenteredRay v := by
  simp [clockCenteredRay, Matrix.conjTranspose_vecMulVec]

private theorem clockCenteredRay_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : Pᴴ * P = 1) (v : ι → ℂ) :
    P * clockCenteredRay v * Pᴴ = clockCenteredRay (P.mulVec v) := by
  simp only [clockCenteredRay, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    mul_eq_one_comm.mp hP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem clockCenteredRay_compression (v : Path → ℂ) (e : Qubit → Path)
    (he : Function.Injective e) :
    (clockCenteredRay v).submatrix e e = clockCenteredRay (v ∘ e) := by
  ext i j
  simp only [clockCenteredRay, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Function.comp_apply,
    he.eq_iff]

private theorem clock_compression_det_obstruction (M : QMat) (hM : M.PosSemidef)
    (v : Qubit → ℂ) (hw : 1 / 4 < Complex.normSq (v 0) + Complex.normSq (v 1))
    (a c : ℂ) (h : a • clockCenteredRay v = c • M) : a = 0 := by
  by_contra ha
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at h
    exact clockCenteredRay_ne_zero v ((smul_eq_zero.mp h).resolve_left ha)
  let b := a / c
  have hb : b ≠ 0 := div_ne_zero ha hc
  have he : M = b • clockCenteredRay v := by
    calc
      _ = c⁻¹ • (c • M) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = b • clockCenteredRay v := by rw [← h, smul_smul]; change _ = (a / c) • _; rw [div_eq_inv_mul]
  have hbstar : star b = b := by
    have hh := congrArg Matrix.conjTranspose he
    rw [hM.isHermitian.eq, Matrix.conjTranspose_smul, clockCenteredRay_adj, he] at hh
    exact ((smul_left_injective ℂ (clockCenteredRay_ne_zero v)) hh).symm
  have hbi : b.im = 0 := by
    have e := congrArg Complex.im hbstar
    change -b.im = b.im at e
    linarith
  have hbr : b.re ≠ 0 := by
    intro hz
    apply hb
    exact Complex.ext hz hbi
  have hdet := Matrix.PosSemidef.det_nonneg hM
  rw [he, Matrix.det_smul, clockCenteredRay_det,
    show Fintype.card Qubit = 2 from Fintype.card_fin 2] at hdet
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj] at hdet
  have hd := (Complex.nonneg_iff.mp hdet).1
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.add_re, hbi] at hd
  exact (not_lt_of_ge hd) (mul_neg_of_pos_of_neg (mul_self_pos.mpr hbr) (by linarith))

private theorem clock_diagonal_skew_compress (K W : Matter) (d : Path → ℂ)
    (hK : K = Matrix.diagonal d) (e : Qubit → Path) (lam : ℂ)
    (he : ∀ i, d (e i) = lam) :
    (K * W - W * Kᴴ).submatrix e e = (lam - star lam) • W.submatrix e e := by
  ext i j
  simp only [hK, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, he, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

private theorem clockCenteredRay_unitary_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : Pᴴ * P = 1) (v : ι → ℂ) :
    ∑ i, Complex.normSq ((P.mulVec v) i) = ∑ i, Complex.normSq (v i) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj]
  change (P.mulVec v) ⬝ᵥ star (P.mulVec v) = v ⬝ᵥ star v
  rw [dotProduct_comm (P.mulVec v), dotProduct_comm v, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP, Matrix.vecMul_one]

-- A real double eigenvalue gives a vanishing compression. For two double
-- eigenvalues, one compression of the centered ray has negative determinant.
private theorem clock_centered_ray_skew_zero
    (V K W : Matter) (d : Path → ℂ) (hV : Vᴴ * V = 1)
    (hK : K = V * Matrix.diagonal d * Vᴴ) (hW : W.PosSemidef)
    (v : Path → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (a : ℂ) (h : K * W - W * Kᴴ = a • clockCenteredRay v)
    (hPlane :
      (∃ e : Qubit → Path, Function.Injective e ∧
        ∃ lam : ℂ, star lam = lam ∧ ∀ i, d (e i) = lam) ∨
      (∃ e : Qubit × Qubit ≃ Path, ∀ i j, d (e (i,j)) = d (e (i,0)))) :
    a = 0 := by
  let D : Matter := Matrix.diagonal d
  let W' : Matter := Vᴴ * W * V
  let v' := Vᴴ.mulVec v
  have hVo : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hD : Vᴴ * K * V = D := by
    simp only [hK, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
      Matrix.mul_one, D]
  have hDa : Vᴴ * Kᴴ * V = Dᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose hD
  have hnone : ∑ i, Complex.normSq (v' i) = 1 := by
    simpa only [v', clockCenteredRay_unitary_norm Vᴴ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hVo)] using hv
  have hw' : W'.PosSemidef := by
    simpa only [W', Matrix.conjTranspose_conjTranspose] using hW.mul_mul_conjTranspose_same Vᴴ
  have hn : D * W' - W' * Dᴴ = a • clockCenteredRay v' := by
    have hh := congrArg (fun M : Matter => Vᴴ * M * V) h
    dsimp only at hh
    rw [Matrix.mul_sub, Matrix.sub_mul, clock_conj_pull_product _ _ _ hVo,
      clock_conj_pull_product _ _ _ hVo, hD, hDa, Matrix.mul_smul, Matrix.smul_mul] at hh
    change D * W' - W' * Dᴴ = _ at hh
    have hv' := clockCenteredRay_conj Vᴴ (by simpa using hVo) v
    rw [Matrix.conjTranspose_conjTranspose] at hv'
    rwa [hv'] at hh
  have hComp (e : Qubit → Path) (he : Function.Injective e) (lam : ℂ)
      (hel : ∀ i, d (e i) = lam) :
      a • clockCenteredRay (v' ∘ e) = (lam - star lam) • W'.submatrix e e := by
    have hh := congrArg (fun M : Matter => M.submatrix e e) hn
    dsimp only at hh
    rw [clock_diagonal_skew_compress _ _ _ rfl e lam hel] at hh
    have hsm : (a • clockCenteredRay v').submatrix e e =
        a • (clockCenteredRay v').submatrix e e := rfl
    rwa [hsm, clockCenteredRay_compression _ _ he, eq_comm] at hh
  rcases hPlane with ⟨e,he,lam,hreal,hel⟩ | ⟨e,he⟩
  · have hh := hComp e he lam hel
    rw [hreal, sub_self, zero_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_right (clockCenteredRay_ne_zero _)
  · let f (i : Qubit) (j : Qubit) := e (i,j)
    let w (i : Qubit) := Complex.normSq (v' (f i 0)) + Complex.normSq (v' (f i 1))
    have hw : w 0 + w 1 = 1 := by
      rw [← e.sum_comp (fun j => Complex.normSq (v' j)), Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hnone
      exact hnone
    have hi : ∃ i : Qubit, 1 / 4 < w i := by
      by_contra! hle
      linarith [hle 0, hle 1]
    obtain ⟨i,hi⟩ := hi
    have hfi : Function.Injective (f i) := fun j k h => congrArg Prod.snd (e.injective h)
    exact clock_compression_det_obstruction _ (hw'.submatrix (f i)) _ hi a _
      (hComp (f i) hfi _ (he i))


private theorem clock_conj_ray {ι : Type*} [Fintype ι] (P : CMatrix ι ι) (v : ι → ℂ) :
    P * Matrix.vecMulVec v (star v) * Pᴴ =
      Matrix.vecMulVec (P.mulVec v) (star (P.mulVec v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem clock_phase_conjugation {ι : Type*} [Fintype ι]
    (W A : CMatrix ι ι) (z : ℂ) (hz : star z * z = 1) :
    (z • W) * A * (z • W)ᴴ = W * A * Wᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hz, one_smul]

private theorem clock_phase_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : CMatrix ι ι) (z : ℂ) (hz : star z * z = 1) :
    (z • W)ᴴ * (z • W) = Wᴴ * W := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul]

private theorem clock_conj_pull_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P M : CMatrix ι ι) (hP : Pᴴ * P = 1) :
    (Pᴴ * M * P)ᴴ * (Pᴴ * M * P) = Pᴴ * (Mᴴ * M) * P := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᴴ, mul_eq_one_comm.mp hP, Matrix.one_mul]

private theorem clock_local_frame_similar (P : QMat) (hP : Pᴴ * P = 1)
    (L : Qubit → QMat) (z : ℂ)
    (h : ∃ V : QMat, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ L 1 = V * L 0 * Vᴴ) :
    ∃ V : QMat, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      z • (Pᴴ * L 1 * P) = V * (z • (Pᴴ * L 0 * P)) * Vᴴ := by
  obtain ⟨V,hV,_,he⟩ := h
  have hU : (Pᴴ * V * P)ᴴ * (Pᴴ * V * P) = 1 := by
    rw [clock_conj_pull_unitary _ _ hP, hV, Matrix.mul_one, hP]
  refine ⟨_,hU,mul_eq_one_comm.mp hU,?_⟩
  rw [he, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [clock_conj_pull_product _ _ _ (mul_eq_one_comm.mp hP),
    clock_conj_pull_product _ _ _ (mul_eq_one_comm.mp hP)]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem clock_local_frame_not_prop (P : QMat) (hP : Pᴴ * P = 1)
    (L : Qubit → QMat) (z : ℂ) (hz : z ≠ 0) (h : ∀ μ : ℂ, L 0 ≠ μ • L 1)
    (μ : ℂ) : z • (Pᴴ * L 0 * P) ≠ μ • (z • (Pᴴ * L 1 * P)) := by
  intro e
  have he := congrArg (fun M : QMat => P * M * Pᴴ) e
  simp only [Matrix.mul_smul, Matrix.smul_mul, clock_frame_push_pull _ _ hP] at he
  apply h μ
  apply smul_right_injective QMat hz
  change z • L 0 = z • (μ • L 1)
  rwa [smul_comm z μ]

private theorem clock_local_frame_ray (P : QMat) (hP : Pᴴ * P = 1)
    (L : Qubit → QMat) (z : ℂ) (hz : z ≠ 0) (v : Qubit → ℂ) (μ : ℂ)
    (h : (z • (Pᴴ * L 0 * P)).mulVec v = μ • (z • (Pᴴ * L 1 * P)).mulVec v) :
    (L 0).mulVec (P.mulVec v) = μ • (L 1).mulVec (P.mulVec v) := by
  have he := congrArg P.mulVec h
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᴴ, mul_eq_one_comm.mp hP, Matrix.one_mul] at he
  rw [smul_comm μ z] at he
  exact smul_right_injective _ hz
    (by simpa only [Matrix.mulVec_mulVec] using he)

open private matterBlock matterBlock_mul matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

omit [Nonempty B] in
private theorem clock_frame_population (P : Matter) (hP : Pᴴ * P = 1)
    (R : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (j : (Qubit × B)) :
    ∑ p : Path, ((P ⊗ₖ (1 : BusMat B)) * R * (P ⊗ₖ (1 : BusMat B))ᴴ) (p,j) (p,j) =
      ∑ p : Path, R (p,j) (p,j) := by
  let F : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := P ⊗ₖ (1 : BusMat B)
  change (matterBlock (F * R * Fᴴ) j j).trace = (matterBlock R j j).trace
  have hl (i k : (Qubit × B)) : matterBlock F i k = (if i = k then 1 else 0 : ℂ) • P := by
    rw [matterBlock_kronecker, Matrix.one_apply]
  have hr (i k : (Qubit × B)) : matterBlock Fᴴ i k = (if i = k then 1 else 0 : ℂ) • Pᴴ := by
    rw [show Fᴴ = Pᴴ ⊗ₖ (1 : BusMat B) by
      rw [show F = _ from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]]
    rw [matterBlock_kronecker, Matrix.one_apply]
  have he : matterBlock (F * R * Fᴴ) j j = P * matterBlock R j j * Pᴴ := by
    rw [matterBlock_mul]
    simp only [hr, apply_ite (fun c : ℂ => c • Pᴴ), one_smul, zero_smul,
      mul_ite, Matrix.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [matterBlock_mul]
    simp only [hl, apply_ite (fun c : ℂ => c • P), one_smul, zero_smul,
      ite_mul, Matrix.zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [he, Matrix.trace_mul_cycle, hP, Matrix.one_mul]

-- Changing local matter frames and common scalar phases leaves the signed
-- readouts intact. Phase closure supplies admission of the rephased clock.
private theorem clock_frame_context (ctx : QuantumContext B) (P Q : QMat)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (x y : ℂ)
    (hx : star x * x = 1) (hy : star y * y = 1) :
    ∃ c : QuantumContext B,
      (∀ a, c.LA a = x • (Pᴴ * ctx.LA a * P)) ∧
      (∀ a, c.LB a = y • (Qᴴ * ctx.LB a * Q)) ∧
      c.ω.matrix = (P ⊗ₖ Q : Matter)ᴴ * ctx.ω.matrix * (P ⊗ₖ Q) := by
  let E : Matter := P ⊗ₖ Q
  have hE : Eᴴ * E = 1 := clock_joint_frame_unitary P Q hP hQ
  have hE' := mul_eq_one_comm.mp hE
  let F : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := E ⊗ₖ (1 : BusMat B)
  have hF : Fᴴ * F = 1 := by
    dsimp only [F]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hE, Matrix.mul_one, Matrix.one_kronecker_one]
  have hF' := mul_eq_one_comm.mp hF
  have hx0 := right_ne_zero_of_mul_eq_one hx
  have hy0 := right_ne_zero_of_mul_eq_one hy
  let LA := fun a => x • (Pᴴ * ctx.LA a * P)
  let LB := fun a => y • (Qᴴ * ctx.LB a * Q)
  let G : Set (CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) :=
    {W | ∃ c : ℂ, star c * c = 1 ∧ c • (F * W * Fᴴ) ∈ ctx.G}
  let T := Fᴴ * ctx.T * F
  let ρ := ctx.ω.encode Eᴴ (by simpa only [IsEncoding, Matrix.conjTranspose_conjTranspose] using hE')
  have hρ : ρ.matrix = Eᴴ * ctx.ω.matrix * E := by
    simp only [ρ, Density.encode, Matrix.conjTranspose_conjTranspose]
  have hInput (X : BusMat B) : ρ.matrix ⊗ₖ X = Fᴴ * (ctx.ω.matrix ⊗ₖ X) * F := by
    rw [hρ]
    change (Eᴴ * ctx.ω.matrix * E) ⊗ₖ X =
      (E ⊗ₖ (1 : BusMat B))ᴴ * (ctx.ω.matrix ⊗ₖ X) * (E ⊗ₖ (1 : BusMat B))
    have he : (E ⊗ₖ (1 : BusMat B))ᴴ = Eᴴ ⊗ₖ (1 : BusMat B) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [he, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hOutput (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (X : BusMat B) :
      W * (ρ.matrix ⊗ₖ X) * Wᴴ =
        Fᴴ * ((F * W * Fᴴ) * (ctx.ω.matrix ⊗ₖ X) * (F * W * Fᴴ)ᴴ) * F := by
    rw [hInput, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul, Matrix.mul_one]
  have hPop (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (X : BusMat B) (j : (Qubit × B)) :
      (compressedEffect ρ.matrix W j * X).trace =
        (compressedEffect ctx.ω.matrix (F * W * Fᴴ) j * X).trace := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum, hOutput]
    have he : Fᴴ = Eᴴ ⊗ₖ (1 : BusMat B) := by
      dsimp only [F]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [he]
    change (∑ p : Path, _) = _
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using clock_frame_population Eᴴ
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hE') _ j
  refine ⟨{
    ω := ρ
    hSep := ?_
    LA := LA
    LB := LB
    hLA_unit := ?_
    hLB_unit := ?_
    hLA_sim := clock_local_frame_similar P hP ctx.LA x ctx.hLA_sim
    hLB_sim := clock_local_frame_similar Q hQ ctx.LB y ctx.hLB_sim
    hTO_not_prop := ⟨clock_local_frame_not_prop P hP ctx.LA x hx0 ctx.hTO_not_prop.1,
      clock_local_frame_not_prop Q hQ ctx.LB y hy0 ctx.hTO_not_prop.2⟩
    hTO_not_same_ray_A := ?_
    hTO_not_same_ray_B := ?_
    G := G
    hG_unit := ?_
    hG_one := ?_
    hG_mul := ?_
    hG_adj := ?_
    hD_mem := ?_
    T := T
    hT_mem := ?_
    hAnn := ?_
  }, fun _ => rfl, fun _ => rfl, hρ⟩
  · obtain ⟨n,p,α,β,hp,hs,hω⟩ := ctx.hSep
    refine ⟨n,p,fun i => (α i).encode Pᴴ (by simpa [IsEncoding] using mul_eq_one_comm.mp hP),
      fun i => (β i).encode Qᴴ (by simpa [IsEncoding] using mul_eq_one_comm.mp hQ),hp,hs,?_⟩
    rw [hρ, hω, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Density.encode, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, E, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  · intro a
    have h : (LA a)ᴴ * LA a = 1 := by
      dsimp only [LA]
      rw [clock_phase_unitary _ _ hx, clock_conj_pull_unitary _ _ hP,
        (ctx.hLA_unit a).1, Matrix.mul_one, hP]
    exact ⟨h,mul_eq_one_comm.mp h⟩
  · intro a
    have h : (LB a)ᴴ * LB a = 1 := by
      dsimp only [LB]
      rw [clock_phase_unitary _ _ hy, clock_conj_pull_unitary _ _ hQ,
        (ctx.hLB_unit a).1, Matrix.mul_one, hQ]
    exact ⟨h,mul_eq_one_comm.mp h⟩
  · intro u τ hτ hω hSame
    apply ctx.hTO_not_same_ray_A (fun i => P.mulVec (u i)) (fun i => Q * τ i * Qᴴ)
      (fun i => (hτ i).mul_mul_conjTranspose_same Q)
    · have e := congrArg (fun M : Matter => E * M * Eᴴ) hω
      dsimp only at e
      rw [hρ, clock_frame_push_pull _ _ hE, Matrix.mul_sum, Matrix.sum_mul] at e
      rw [e]
      apply Finset.sum_congr rfl
      intro i _
      simp only [E, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        clock_conj_ray]
    · intro i
      obtain ⟨μ,hμ⟩ := hSame i
      exact ⟨μ,clock_local_frame_ray P hP ctx.LA x hx0 (u i) μ hμ⟩
  · intro σ v hσ hω hSame
    apply ctx.hTO_not_same_ray_B (fun i => P * σ i * Pᴴ) (fun i => Q.mulVec (v i))
      (fun i => (hσ i).mul_mul_conjTranspose_same P)
    · have e := congrArg (fun M : Matter => E * M * Eᴴ) hω
      dsimp only at e
      rw [hρ, clock_frame_push_pull _ _ hE, Matrix.mul_sum, Matrix.sum_mul] at e
      rw [e]
      apply Finset.sum_congr rfl
      intro i _
      simp only [E, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        clock_conj_ray]
    · intro i
      obtain ⟨μ,hμ⟩ := hSame i
      exact ⟨μ,clock_local_frame_ray Q hQ ctx.LB y hy0 (v i) μ hμ⟩
  · intro W hW
    obtain ⟨c,hc,hm⟩ := hW
    have h := (ctx.hG_unit _ hm).1
    rw [clock_phase_unitary _ _ hc] at h
    have hpull : (Fᴴ)ᴴ * Fᴴ = 1 := by simpa using hF'
    have he := clock_conj_pull_unitary Fᴴ W hpull
    rw [Matrix.conjTranspose_conjTranspose, h] at he
    have e := congrArg (fun M : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) =>
      Fᴴ * M * F) he.symm
    dsimp only at e
    have h := clock_frame_push_pull Fᴴ (Wᴴ * W) hpull
    rw [Matrix.conjTranspose_conjTranspose] at h
    rw [h, Matrix.mul_one, hF] at e
    exact ⟨e,mul_eq_one_comm.mp e⟩
  · refine ⟨1,by simp,?_⟩
    simpa only [one_smul, Matrix.mul_one, hF'] using ctx.hG_one
  · intro V hV W hW
    obtain ⟨c,hc,hcG⟩ := hV
    obtain ⟨d,hd,hdG⟩ := hW
    refine ⟨c*d, ?_, ?_⟩
    · rw [star_mul]
      calc
        _ = (star c * c) * (star d * d) := by ring
        _ = 1 := by rw [hc,hd,one_mul]
    · change (c*d) • (F * (V * W) * Fᴴ) ∈ ctx.G
      rw [clock_conj_push_product _ _ _ hF]
      have he := ctx.hG_mul _ hcG _ hdG
      simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm d c] using he
  · intro W hW
    obtain ⟨c,hc,hcG⟩ := hW
    refine ⟨star c,by rw [star_star, mul_eq_one_comm.mp hc],?_⟩
    simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using ctx.hG_adj _ hcG
  · have hxy : star (x*y) * (x*y) = 1 := by
      rw [star_mul]
      calc
        _ = (star x * x) * (star y * y) := by ring
        _ = 1 := by rw [hx,hy,one_mul]
    refine ⟨star (x*y), by rw [star_star, mul_eq_one_comm.mp hxy], ?_⟩
    have hD : sharedTemporalOp (B := B) LA LB = (x*y) •
        (Fᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB * F) := by
      simp only [sharedTemporalOp, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [LA, LB, E, F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_smul, mul_comm x y]
    change star (x*y) • (F * sharedTemporalOp LA LB * Fᴴ) ∈ ctx.G
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hxy,
      one_smul, clock_frame_push_pull _ _ hF]
    exact ctx.hD_mem
  · refine ⟨1,by simp,?_⟩
    simpa only [T, one_smul, clock_frame_push_pull _ _ hF] using ctx.hT_mem
  · intro W hW X hX
    obtain ⟨c,hc,hm⟩ := hW
    have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine ⟨fun j => ?_,hX.2⟩
      have he : (compressedEffect ρ.matrix T j * X).trace = 0 := hX.1 j
      rw [hPop, show F * T * Fᴴ = ctx.T from clock_frame_push_pull F _ hF] at he
      exact he
    obtain ⟨hmatter,hpop⟩ := ctx.hAnn _ hm X hk
    have hphase := clock_phase_conjugation (F * W * Fᴴ) (ctx.ω.matrix ⊗ₖ X) c hc
    rw [hphase] at hmatter
    refine ⟨?_,fun j => ?_⟩
    · change partialTraceRight (W * (ρ.matrix ⊗ₖ X) * Wᴴ) = 0
      rw [hOutput]
      let R := (F * W * Fᴴ) * (ctx.ω.matrix ⊗ₖ X) * (F * W * Fᴴ)ᴴ
      have hFadj : Fᴴ = Eᴴ ⊗ₖ (1 : BusMat B) := by
        dsimp only [F]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      change partialTraceRight (Fᴴ * R * F) = 0
      rw [hFadj]
      change partialTraceRight ((Eᴴ ⊗ₖ (1 : BusMat B)) * R * (E ⊗ₖ (1 : BusMat B))) = 0
      rw [HeadlineShadowGQFTExclusion.partialTraceRight_conj_left]
      have hR : partialTraceRight R = 0 := hmatter
      rw [hR, Matrix.mul_zero, Matrix.zero_mul]
    · rw [hPop, compressedEffect_trace_eq_diag_sum]
      have he := hpop j
      rw [compressedEffect_trace_eq_diag_sum, hphase] at he
      exact he


private theorem clock_frame_joint_mul (P Q A C : QMat) :
    (Pᴴ * A * P) ⊗ₖ (Qᴴ * C * Q) =
      (P ⊗ₖ Q : Matter)ᴴ * (A ⊗ₖ C) * (P ⊗ₖ Q) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

private theorem clock_joint_frame_power (P Q A C : QMat) (x y : ℂ)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (n : ℕ) :
    ((x • (Pᴴ * A * P)) ⊗ₖ (y • (Qᴴ * C * Q)))^n =
      (x*y)^n • ((P ⊗ₖ Q : Matter)ᴴ * (A ⊗ₖ C)^n * (P ⊗ₖ Q)) := by
  let E : Matter := P ⊗ₖ Q
  have hE : (Eᴴ)ᴴ * Eᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      mul_eq_one_comm.mp (clock_joint_frame_unitary P Q hP hQ)
  have h := clock_frame_pow Eᴴ (A ⊗ₖ C) hE n
  simp only [Matrix.conjTranspose_conjTranspose] at h
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    clock_frame_joint_mul, smul_pow]
  change (y*x)^n • ((Eᴴ * (A ⊗ₖ C) * E)^n) = _
  rw [h,mul_comm y x]

private theorem clock_frame_pull_sandwich (E A X C : Matter) (hE : E * Eᴴ = 1) :
    (Eᴴ * A * E) * (Eᴴ * X * E) * (Eᴴ * C * E)ᴴ =
      Eᴴ * (A * X * Cᴴ) * E := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc E Eᴴ, hE, Matrix.one_mul]

private theorem clock_pair_phase_sandwich (X W Y : Matter) (z : ℂ) (hz : star z * z = 1) :
    (z • X) * W * (z • Y)ᴴ = X * W * Yᴴ := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,hz,one_smul]

private theorem clock_frame_clocked (ctx c : QuantumContext B) (P Q : QMat)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (x y : ℂ)
    (hx : star x * x = 1) (hy : star y * y = 1)
    (hLA : ∀ a, c.LA a = x • (Pᴴ * ctx.LA a * P))
    (hLB : ∀ a, c.LB a = y • (Qᴴ * ctx.LB a * Q))
    (hω : c.ω.matrix = (P ⊗ₖ Q : Matter)ᴴ * ctx.ω.matrix * (P ⊗ₖ Q))
    (a b : Qubit) (n : ℕ) :
    clockedMatter c a b n =
      (P ⊗ₖ Q : Matter)ᴴ * clockedMatter ctx a b n * (P ⊗ₖ Q) := by
  have hxy : star (x*y) * (x*y) = 1 := by
    rw [star_mul]
    calc
      _ = (star x * x) * (star y * y) := by ring
      _ = 1 := by rw [hx,hy,one_mul]
  have hxn : star ((x*y)^n) * (x*y)^n = 1 := by
    rw [star_pow, ← mul_pow, hxy, one_pow]
  have h (t : Qubit) := clock_joint_frame_power P Q (ctx.LA t) (ctx.LB t) x y hP hQ n
  simp only [clockedMatter, hLA, hLB, hω, h, clock_pair_phase_sandwich _ _ _ _ hxn]
  exact clock_frame_pull_sandwich _ _ _ _
    (mul_eq_one_comm.mp (clock_joint_frame_unitary P Q hP hQ))

private theorem clock_frame_relative (P : QMat) (hP : Pᴴ * P = 1) (L : Qubit → QMat)
    (z : ℂ) (hz : star z * z = 1) (n : ℕ) :
    relativeClock (fun a => z • (Pᴴ * L a * P)) n = Pᴴ * relativeClock L n * P := by
  rw [clock_relative_phase _ _ hz]
  have hP' : (Pᴴ)ᴴ * Pᴴ = 1 := by simpa using mul_eq_one_comm.mp hP
  have h (M : QMat) : (Pᴴ * M * P)^n = Pᴴ * M^n * P := by
    simpa only [Matrix.conjTranspose_conjTranspose] using clock_frame_pow Pᴴ M hP' n
  simp only [relativeClock, h]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᴴ, mul_eq_one_comm.mp hP, Matrix.one_mul]

private theorem clock_frame_pair_rank (ctx c : QuantumContext B) (P Q : QMat)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (hc : ∀ a b n, clockedMatter c a b n =
      (P ⊗ₖ Q : Matter)ᴴ * clockedMatter ctx a b n * (P ⊗ₖ Q)) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ Module.finrank ℂ (crossRectangleImage c) := by
  let L : QMat →ₗ[ℂ] QMat := (LinearMap.mulRight ℂ Qᴴ).comp (LinearMap.mulLeft ℂ Q)
  let f : QMat × QMat →ₗ[ℂ] QMat × QMat := L.prodMap L
  let E : Matter := P ⊗ₖ Q
  have hE := clock_joint_frame_unitary P Q hP hQ
  have he (a b : Qubit) (n : ℕ) :
      clockedMatter ctx a b n = E * clockedMatter c a b n * Eᴴ := by
    rw [hc, clock_frame_push_pull _ _ hE]
  have he' (a b i j : Qubit) (n : ℕ) :
      siteBSlice (clockedMatter ctx a b n) i j =
        ∑ r : Qubit, ∑ s : Qubit, (P i r * star (P j s)) •
          L (siteBSlice (clockedMatter c a b n) r s) := by
    nth_rw 1 [he a b n]
    have hc : E * clockedMatter c a b n * Eᴴ =
        ((1 : QMat) ⊗ₖ Q) * (((P ⊗ₖ (1 : QMat)) * clockedMatter c a b n) *
          (Pᴴ ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ Qᴴ) := by
      simp only [E, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Q), ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
    rw [hc, siteBSlice_active, siteBSlice_spectator]
    simp only [L, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      Matrix.mul_assoc]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_apply]
  have hsub : crossRectangleImage ctx ≤ (crossRectangleImage c).map f := by
    rw [crossRectangleImage, coupledClockSliceSubspace, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨n,i,j⟩,rfl⟩,rfl⟩
    have hp : (siteBSlice (clockedMatter ctx 0 1 n) i j,
        siteBSlice (clockedMatter ctx 1 0 n) i j) =
        ∑ r : Qubit, ∑ s : Qubit, (P i r * star (P j s)) •
        f (siteBSlice (clockedMatter c 0 1 n) r s, siteBSlice (clockedMatter c 1 0 n) r s) := by
      apply Prod.ext
      · simp only [he', Prod.fst_sum, Prod.smul_fst, LinearMap.prodMap_apply, f]
      · simp only [he', Prod.snd_sum, Prod.smul_snd, LinearMap.prodMap_apply, f]
    change (siteBSlice (clockedMatter ctx 0 1 n) i j,
        siteBSlice (clockedMatter ctx 1 0 n) i j) ∈ (crossRectangleImage c).map f
    rw [hp]
    refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
    apply Submodule.smul_mem
    apply Submodule.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    rw [crossRectangleImage, coupledClockSliceSubspace, Submodule.map_span]
    exact Submodule.subset_span ⟨_,⟨(n,r,s),rfl⟩,rfl⟩
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)

private theorem clock_general_canonical_rank (ctx : QuantumContext B) (U : QMat)
    (hU : Uᴴ * U = 1) (P Q : QMat) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (x y : ℂ) (hx : star x * x = 1) (hy : star y * y = 1)
    (hLA : ∀ a, x • (Pᴴ * ctx.LA a * P) = cycleClock (decide (a = 0)))
    (hLB : ∀ a, y • (Qᴴ * ctx.LB a * Q) = cycleClock (decide (a = 0)))
    (hComm : ∀ m n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hTrace : ∀ n, (crossSkew ctx U n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  obtain ⟨c,hcA,hcB,hcω⟩ := clock_frame_context ctx P Q hP hQ x y hx hy
  have hCl := clock_frame_clocked ctx c P Q hP hQ x y hx hy hcA hcB hcω
  let E : Matter := P ⊗ₖ Q
  let U' := Qᴴ * U * Q
  have hE := clock_joint_frame_unitary P Q hP hQ
  have hE' := mul_eq_one_comm.mp hE
  have hU' : U'ᴴ * U' = 1 := by
    dsimp only [U']
    rw [clock_conj_pull_unitary _ _ hQ, hU, Matrix.mul_one, hQ]
  have hF : ((1 : QMat) ⊗ₖ U' : Matter) = Eᴴ * ((1 : QMat) ⊗ₖ U) * E := by
    rw [show E = _ from rfl, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hP]
  have hZ (n : ℕ) : crossSkew c U' n = Eᴴ * crossSkew ctx U n * E := by
    let J : Matter := (1 : QMat) ⊗ₖ U
    let A := clockedMatter ctx 0 1 n
    let C := clockedMatter ctx 1 0 n
    unfold crossSkew
    rw [hCl, hCl, hF]
    change (Eᴴ * J * E) * (Eᴴ * A * E - Eᴴ * C * E) * (Eᴴ * J * E)ᴴ =
      Eᴴ * (J * (A - C) * Jᴴ) * E
    have hS : Eᴴ * A * E - Eᴴ * C * E = Eᴴ * (A - C) * E := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hS]
    exact clock_frame_pull_sandwich E J (A - C) J hE'
  have hR (m : ℕ) : relativeClock c.LA m ⊗ₖ relativeClock c.LB m =
      Eᴴ * (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m) * E := by
    rw [show c.LA = _ from funext hcA, show c.LB = _ from funext hcB,
      clock_frame_relative _ hP _ _ hx, clock_frame_relative _ hQ _ _ hy,
      clock_frame_joint_mul]
  apply (clock_frame_pair_rank ctx c P Q hP hQ hCl).trans
  apply canonical_cycle_arbitrary_bob_rank c (fun a => (hcA a).trans (hLA a))
    (fun a => (hcB a).trans (hLB a)) U' hU'
  · intro m n
    rw [hZ, hR]
    change _ * _ = _ * _
    rw [← clock_conj_pull_product _ _ _ hE', ← clock_conj_pull_product _ _ _ hE',
      (hComm m n).eq]
  · intro n
    rw [hZ, Matrix.trace_mul_cycle, hE', Matrix.one_mul, hTrace]

private theorem clock_relative_det_one_all (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1) (hD : (L 1).det = (L 0).det) (n : ℕ) :
    (relativeClock L n).det = 1 := by
  simp only [relativeClock, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_pow,
    star_pow, hD, ← mul_pow]
  have hh : star (L 0).det * (L 0).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] using
      congrArg Matrix.det (hU 0)
  rw [hh, one_pow]

private theorem clock_swap_eigenframe (P : QMat) (hP : Pᴴ * P = 1) (a : Qubit → ℂ) :
    ∃ Q : QMat, Qᴴ * Q = 1 ∧
      P * Matrix.diagonal a * Pᴴ = Q * Matrix.diagonal ![a 1, a 0] * Qᴴ := by
  let X : QMat := !![0, 1; 1, 0]
  have hX : Xᴴ * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hDiag : X * Matrix.diagonal ![a 1,a 0] * Xᴴ = Matrix.diagonal a := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.mul_diagonal, X]
  refine ⟨P*X,?_,?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P,
      hP, Matrix.one_mul, hX]
  · rw [Matrix.conjTranspose_mul, ← hDiag]
    simp only [Matrix.mul_assoc]

private theorem clock_matched_eigenframes (A C : QMat)
    (h : RelativeClockSpectraMatch A C) :
    ∃ (P Q : QMat) (a b : Qubit → ℂ),
      Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧
      A = P * Matrix.diagonal a * Pᴴ ∧ C = Q * Matrix.diagonal b * Qᴴ ∧
      a 0 * b 1 = a 1 * b 0 ∧ b 0 ≠ b 1 ∧
      (∀ i, a i ≠ 0 ∧ b i ≠ 0) := by
  obtain ⟨P,Q,a,b,hP,hQ,hA,hC,hn,hb,i,j,hij,h⟩ := h
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨P,Q,a,b,hP,hQ,hA,hC,
      (by simpa only [mul_comm (b 0)] using (div_eq_div_iff (hn 1).1 (hn 1).2).mp h),hb,hn⟩
  · obtain ⟨P',hP',he⟩ := clock_swap_eigenframe P hP a
    refine ⟨P',Q,![a 1,a 0],b,hP',hQ,hA.trans he,hC,?_,hb,?_⟩
    · simpa only [mul_comm (b 0)] using (div_eq_div_iff (hn 0).1 (hn 1).2).mp h
    · intro k
      fin_cases k
      · exact ⟨(hn 1).1,(hn 0).2⟩
      · exact ⟨(hn 0).1,(hn 1).2⟩
  · exact (hij rfl).elim


private theorem clock_left_relative_as_push (L : Qubit → QMat)
    (hU : (L 1)ᴴ * L 1 = 1) (n : ℕ) :
    leftRelativeClock L n = L 1 ^ n * relativeClock L n * (L 1 ^ n)ᴴ := by
  have h := mul_eq_one_comm.mp (local_power_adjoint_mul _ hU n)
  simp only [leftRelativeClock, relativeClock, ← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem clock_negative_relative_as_push (L : Qubit → QMat)
    (hU : (L 1)ᴴ * L 1 = 1) (n : ℕ) :
    L 1 ^ n * (L 0 ^ n)ᴴ = L 1 ^ n * (relativeClock L n)ᴴ * (L 1 ^ n)ᴴ := by
  have h := mul_eq_one_comm.mp (local_power_adjoint_mul _ hU n)
  simp only [relativeClock, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, h, Matrix.mul_one]


private theorem clock_matched_frame_sign (a b : Qubit → ℂ) (h : a 0 * b 1 = a 1 * b 0)
    (ha : a 1 = star (a 0)) (hb : b 1 = star (b 0))
    (ha' : star (a 0) * a 0 = 1) (hb' : star (b 0) * b 0 = 1) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ∀ i, a i = c * b i := by
  have he : a 0 ^ 2 = b 0 ^ 2 := by
    rw [← ha] at ha'
    rw [← hb] at hb'
    linear_combination a 0 * b 0 * h - a 0 ^ 2 * hb' + b 0 ^ 2 * ha'
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with hs | hs
  · refine ⟨1,Or.inl rfl,fun i => ?_⟩
    fin_cases i
    · simpa using hs
    · change a 1 = 1 * b 1
      simpa only [ha, hb, one_mul] using congrArg star hs
  · refine ⟨-1,Or.inr rfl,fun i => ?_⟩
    fin_cases i
    · simpa using hs
    · change a 1 = -1 * b 1
      simpa only [ha, hb, neg_mul, one_mul, star_neg] using congrArg star hs

private theorem clock_matched_trace_square (A C : QMat) (hA : Aᴴ * A = 1)
    (hC : Cᴴ * C = 1) (hAd : A.det = 1) (hCd : C.det = 1)
    (h : RelativeClockSpectraMatch A C) : A.trace ^ 2 = C.trace ^ 2 := by
  obtain ⟨P,Q,a,b,hP,hQ,hAf,hCf,he,_,_⟩ := clock_matched_eigenframes A C h
  obtain ⟨ha,ha'⟩ := clock_unitary_det_frame A P a hP hA hAd hAf
  obtain ⟨hb,hb'⟩ := clock_unitary_det_frame C Q b hQ hC hCd hCf
  obtain ⟨c,hc,h⟩ := clock_matched_frame_sign a b he ha hb ha' hb'
  rw [clock_trace_diagonal_frame A P hP a hAf, clock_trace_diagonal_frame C Q hQ b hCf, h, h]
  rcases hc with rfl | rfl <;> ring

private theorem clock_relative_one_nonscalar (L : Qubit → QMat)
    (hU : (L 1)ᴴ * L 1 = 1) (hN : ∀ z : ℂ, L 0 ≠ z • L 1) :
    ∀ z : ℂ, relativeClock L 1 ≠ z • (1 : QMat) := by
  intro z h
  apply hN z
  have he := congrArg (fun M : QMat => L 1 * M) h
  simpa only [relativeClock, pow_one, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using he

private theorem clock_left_relative_eigenframe (L : Qubit → QMat)
    (hL : (L 1)ᴴ * L 1 = 1) (n : ℕ) (P : QMat) (hP : Pᴴ * P = 1)
    (e : Qubit → ℂ) (he : relativeClock L n = P * Matrix.diagonal e * Pᴴ) :
    ((L 1 ^ n) * P)ᴴ * ((L 1 ^ n) * P) = 1 ∧
      leftRelativeClock L n = ((L 1 ^ n) * P) * Matrix.diagonal e * ((L 1 ^ n) * P)ᴴ := by
  refine ⟨?_,?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L 1 ^ n)ᴴ
      (L 1 ^ n), local_power_adjoint_mul _ hL n, Matrix.one_mul, hP]
  · rw [clock_left_relative_as_push _ hL, he, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private theorem clock_joint_diagonal (P Q : QMat) (a b : Qubit → ℂ) :
    (P * Matrix.diagonal a * Pᴴ) ⊗ₖ (Q * Matrix.diagonal b * Qᴴ) =
      (P ⊗ₖ Q : Matter) * Matrix.diagonal (fun i : Path => a i.1 * b i.2) * (P ⊗ₖ Q)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.diagonal_kronecker_diagonal,
    Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

private theorem clock_left_joint_compression_data (ctx : QuantumContext B)
    (hLock : ∀ m, (∀ z : ℂ, relativeClock ctx.LB m ≠ z • (1 : QMat)) →
      RelativeClockSpectraMatch (relativeClock ctx.LA m) (relativeClock ctx.LB m))
    (n : ℕ) :
    ∃ (V : Matter) (d : Path → ℂ), Vᴴ * V = 1 ∧
      leftRelativeClock ctx.LA n ⊗ₖ leftRelativeClock ctx.LB n = V * Matrix.diagonal d * Vᴴ ∧
      ((∃ e : Qubit → Path, Function.Injective e ∧
        ∃ lam : ℂ, star lam = lam ∧ ∀ i, d (e i) = lam) ∨
      (∃ e : Qubit × Qubit ≃ Path, ∀ i j, d (e (i,j)) = d (e (i,0)))) := by
  let A := relativeClock ctx.LA n
  let C := relativeClock ctx.LB n
  have hA := relativeClock_unitary ctx.LA (fun a => (ctx.hLA_unit a).1) n
  have hC := relativeClock_unitary ctx.LB (fun a => (ctx.hLB_unit a).1) n
  have hAd := clock_relative_det_one_all ctx.LA (fun a => (ctx.hLA_unit a).1)
    (clock_similar_det _ ctx.hLA_sim) n
  have hCd := clock_relative_det_one_all ctx.LB (fun a => (ctx.hLB_unit a).1)
    (clock_similar_det _ ctx.hLB_sim) n
  suffices ∃ (P Q : QMat) (a b : Qubit → ℂ), Pᴴ * P = 1 ∧ Qᴴ * Q = 1 ∧
      A = P * Matrix.diagonal a * Pᴴ ∧ C = Q * Matrix.diagonal b * Qᴴ ∧
      (b 0 = b 1 ∨ a 0 * b 1 = a 1 * b 0) by
    obtain ⟨P,Q,a,b,hP,hQ,hAf,hCf,hAlt⟩ := this
    obtain ⟨hR,hR'⟩ := clock_left_relative_eigenframe ctx.LA (ctx.hLA_unit 1).1 n P hP a hAf
    obtain ⟨hS,hS'⟩ := clock_left_relative_eigenframe ctx.LB (ctx.hLB_unit 1).1 n Q hQ b hCf
    refine ⟨(ctx.LA 1 ^ n * P) ⊗ₖ (ctx.LB 1 ^ n * Q),fun i => a i.1 * b i.2,
      clock_joint_frame_unitary _ _ hR hS,?_,?_⟩
    · rw [hR',hS']
      exact clock_joint_diagonal _ _ _ _
    · rcases hAlt with he | he
      · right
        refine ⟨Equiv.refl _,fun i j => ?_⟩
        fin_cases j
        · rfl
        · change a i * b 1 = a i * b 0
          rw [he]
      · left
        obtain ⟨ha,_⟩ := clock_unitary_det_frame A P a hP hA hAd hAf
        obtain ⟨hb,_⟩ := clock_unitary_det_frame C Q b hQ hC hCd hCf
        let e (i : Qubit) : Path := (i, if i = 0 then 1 else 0)
        refine ⟨e, fun _ _ h => congrArg Prod.fst h, a 0 * b 1, ?_, fun i => ?_⟩
        · rw [star_mul, ← ha, hb, star_star, ← hb, mul_comm (b 0), ← he]
        · fin_cases i
          · rfl
          · exact he.symm
  by_cases hs : ∃ z : ℂ, C = z • (1 : QMat)
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨P,a,hP,hAf⟩ := qubit_unitary_diagonal_frame A hA
    refine ⟨P,1,a,fun _ => z,hP,by simp,hAf,?_,Or.inl rfl⟩
    rw [hz, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases e : i = j <;> simp [e]
  · obtain ⟨P,Q,a,b,hP,hQ,hAf,hCf,he,_,_⟩ := clock_matched_eigenframes A C
      (hLock n (by simpa only [not_exists] using hs))
    exact ⟨P,Q,a,b,hP,hQ,hAf,hCf,Or.inr he⟩


private theorem clock_diagonal_frame_scalar_iff (A : QMat)
    (hA : Aᴴ * A = 1) (hD : A.det = 1) :
    (∃ z : ℂ, A = z • (1 : QMat)) ↔ A.trace ^ 2 = 4 := by
  obtain ⟨P,e,hP,h⟩ := qubit_unitary_diagonal_frame A hA
  obtain ⟨he,hu⟩ := clock_unitary_det_frame A P e hP hA hD h
  have hep : e 0 * e 1 = 1 := by rw [he, mul_comm, hu]
  have ht := clock_trace_diagonal_frame A P hP e h
  constructor
  · rintro ⟨z,hz⟩
    have hdet := hD
    rw [hz, Matrix.det_smul, Matrix.det_one, mul_one,
      show Fintype.card Qubit = 2 from Fintype.card_fin 2] at hdet
    rw [hz, Matrix.trace_smul, Matrix.trace_one,
      show Fintype.card Qubit = 2 from Fintype.card_fin 2]
    change (z * 2) ^ 2 = 4
    linear_combination 4 * hdet
  · intro hsq
    rw [ht] at hsq
    have hh : (e 0 - e 1) ^ 2 = 0 := by
      linear_combination hsq - 4 * hep
    have heq : e 0 = e 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)
    refine ⟨e 0,?_⟩
    have he' : Matrix.diagonal e = e 0 • (1 : QMat) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [heq]
    rw [h, he', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_comm.mp hP]

private theorem clock_offdiag_norm_eq (M : QMat) (hM : Mᴴ * M = 1) :
    Complex.normSq (M 0 1) = Complex.normSq (M 1 0) ∧
    Complex.normSq (M 0 0) = Complex.normSq (M 1 1) := by
  have hr := mul_eq_one_comm.mp hM
  have a := congrFun (congrFun hM (0 : Qubit)) (0 : Qubit)
  have b := congrFun (congrFun hM (1 : Qubit)) (1 : Qubit)
  have c := congrFun (congrFun hr (0 : Qubit)) (0 : Qubit)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at a b c
  have h (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj]
  rw [h,h] at a b
  rw [Complex.star_def,Complex.mul_conj,Complex.mul_conj] at c
  constructor <;> apply Complex.ofReal_injective
  · linear_combination c - a
  · linear_combination c - b

private theorem clock_full_frame_entries (L : Qubit → QMat) (m : ℕ)
    (hL : ∀ a, (L a)ᴴ * L a = 1) (P : QMat) (hP : Pᴴ * P = 1)
    (e : Qubit → ℂ) (he : relativeClock L m = P * Matrix.diagonal e * Pᴴ)
    (hT : (L 1 ^ m).trace ≠ 0) (hC : ¬Commute (L 0 ^ m) (L 1 ^ m)) :
    ∀ i j, (Pᴴ * (L 1 ^ m) * P) i j ≠ 0 := by
  let C := Pᴴ * L 1 ^ m * P
  let R := relativeClock L m
  have hp := mul_eq_one_comm.mp hP
  have hCunit : Cᴴ * C = 1 := by
    dsimp only [C]
    rw [clock_conj_pull_unitary _ _ hP, local_power_adjoint_mul _ (hL 1),
      Matrix.mul_one, hP]
  have hCtrace : C.trace ≠ 0 := by
    dsimp only [C]
    rwa [Matrix.trace_mul_cycle, hp, Matrix.one_mul]
  obtain ⟨hOff,hDiag⟩ := clock_offdiag_norm_eq C hCunit
  have hd0 : C 0 0 ≠ 0 := by
    intro e0
    have e1 := Complex.normSq_eq_zero.mp (hDiag.symm.trans
      (Complex.normSq_eq_zero.mpr e0))
    apply hCtrace
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, e0,e1,add_zero]
  have hd1 : C 1 1 ≠ 0 := by
    intro e1
    exact hd0 (Complex.normSq_eq_zero.mp (hDiag.trans (Complex.normSq_eq_zero.mpr e1)))
  have hoff0 : C 0 1 ≠ 0 := by
    intro e0
    have e1 := Complex.normSq_eq_zero.mp (hOff.symm.trans (Complex.normSq_eq_zero.mpr e0))
    have hCdiag : C = Matrix.diagonal (fun i => C i i) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e0,e1]
    have hcomm : Commute R (L 1 ^ m) := by
      have h := clock_frame_push_pull P (L 1 ^ m) hP
      change P * C * Pᴴ = L 1 ^ m at h
      rw [← h, show R = _ from he, hCdiag]
      apply show (P * Matrix.diagonal e * Pᴴ) * (P * Matrix.diagonal (fun i => C i i) * Pᴴ) =
        (P * Matrix.diagonal (fun i => C i i) * Pᴴ) * (P * Matrix.diagonal e * Pᴴ) from ?_
      rw [← clock_conj_push_product _ _ _ hP, ← clock_conj_push_product _ _ _ hP,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      rw [show (fun i => e i * C i i) = (fun i => C i i * e i) from funext fun _ => mul_comm _ _]
    have hL0 : L 0 ^ m = L 1 ^ m * R := by
      simp only [R, relativeClock, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp (local_power_adjoint_mul _ (hL 1) m), Matrix.one_mul]
    apply hC
    rw [hL0]
    exact (Commute.refl _).mul_left hcomm
  have hoff1 : C 1 0 ≠ 0 := by
    intro e1
    exact hoff0 (Complex.normSq_eq_zero.mp (hOff.trans (Complex.normSq_eq_zero.mpr e1)))
  intro i j
  fin_cases i <;> fin_cases j
  · exact hd0
  · exact hoff0
  · exact hoff1
  · exact hd1

private theorem clock_half_trace_zero_bounds (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1) (hD : ∀ a, (L a).det = 1)
    (hT : (L 1).trace = (L 0).trace) (hR : (relativeClock L 1).trace = 0) :
    let t := (L 0).trace
    0 ≤ t.re ^ 2 ∧ t.re ^ 2 ≤ 2 ∧
      (ClockPairFixed L ↔ t.re ^ 2 = 0 ∨ t.re ^ 2 = 2) := by
  let t := (L 0).trace
  have hti : t.im = 0 := by
    have e := congrArg Complex.im (determinant_one_clock_trace_real _ (hU 0) (hD 0))
    change -t.im = t.im at e
    linarith
  let R := relativeClock L 1
  obtain ⟨P,hP,hPR⟩ := clock_traceless_relative_frame R (relativeClock_unitary L hU 1)
    (relativeClock_det_one _ (hU 0) (by rw [hD,hD])) hR
  let C := Pᴴ * L 1 * P
  let A := Pᴴ * L 0 * P
  let D : QMat := Matrix.diagonal (fun k : Qubit => if k = 0 then Complex.I else -Complex.I)
  have hp := mul_eq_one_comm.mp hP
  have hCA : L 0 = L 1 * R := by
    simp only [R, relativeClock, pow_one, ← Matrix.mul_assoc, mul_eq_one_comm.mp (hU 1),
      Matrix.one_mul]
  have hAC : A = C * D := by
    change Pᴴ * L 0 * P = _
    rw [hCA, clock_conj_pull_product _ _ _ hp, hPR]
  have hCt : C.trace = t := by
    change (Pᴴ * L 1 * P).trace = _
    rw [Matrix.trace_mul_cycle, hp, Matrix.one_mul, hT]
  have hAt : A.trace = t := by
    change (Pᴴ * L 0 * P).trace = _
    rw [Matrix.trace_mul_cycle, hp, Matrix.one_mul]
  have hCu : Cᴴ * C = 1 := by
    change (Pᴴ * L 1 * P)ᴴ * (Pᴴ * L 1 * P) = 1
    rw [clock_conj_pull_unitary _ _ hP, hU, Matrix.mul_one, hP]
  have hCdiag : C 1 1 = t * ((1 + Complex.I) / 2) := by
    rw [hAC] at hAt
    simp only [D, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_diagonal,
      if_true, if_false, one_ne_zero] at hCt hAt
    linear_combination hCt / 2 + Complex.I / 2 * hAt - (C 0 0 - C 1 1) / 2 * Complex.I_sq
  have hnorm : Complex.normSq (C 0 1) + t.re ^ 2 / 2 = 1 := by
    have e := congrFun (congrFun hCu (1 : Qubit)) (1 : Qubit)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq] at e
    have h (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj]
    rw [h,h] at e
    have he := congrArg Complex.re e
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at he
    rw [hCdiag, Complex.normSq_mul, Complex.normSq_apply t, hti] at he
    have hn : Complex.normSq ((1 + Complex.I) / 2) = 1/2 := by
      norm_num [Complex.normSq_div, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    rw [hn] at he
    nlinarith
  have hcomm : Commute (L 0) (L 1) ↔ C 0 1 = 0 := by
    have he : Commute (L 0) (L 1) ↔ Commute A C := by
      constructor
      · intro hc
        change A * C = C * A
        dsimp only [A,C]
        rw [← clock_conj_pull_product _ _ _ hp, ← clock_conj_pull_product _ _ _ hp, hc.eq]
      · intro hc
        change (Pᴴ * L 0 * P) * (Pᴴ * L 1 * P) =
          (Pᴴ * L 1 * P) * (Pᴴ * L 0 * P) at hc
        rw [← clock_conj_pull_product _ _ _ hp, ← clock_conj_pull_product _ _ _ hp] at hc
        have h := congrArg (fun M : QMat => P * M * Pᴴ) hc
        simpa only [clock_frame_push_pull _ _ hP] using h
    rw [he,hAC]
    have he' : Commute (C * D) C ↔ Commute C D := by
      constructor
      · intro h
        have h' := congrArg (fun M : QMat => Cᴴ * M) h.eq
        change Cᴴ * (C * D * C) = Cᴴ * (C * (C * D)) at h'
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ C, hCu, Matrix.one_mul] at h'
        exact h'.symm
      · intro h
        exact (Commute.refl _).mul_left h.symm
    rw [he']
    constructor
    · intro hc
      have hne : (if (0 : Qubit) = 0 then Complex.I else -Complex.I) ≠
          (if (1 : Qubit) = 0 then Complex.I else -Complex.I) := by
        simp only [if_true, one_ne_zero, if_false]
        intro h
        have he := congrArg Complex.im h
        norm_num at he
      exact diagonal_commute_entry C _ hc 0 1 hne
    · intro h
      have hh := (clock_offdiag_norm_eq C hCu).1
      have h' := Complex.normSq_eq_zero.mp (hh.symm.trans (Complex.normSq_eq_zero.mpr h))
      have he : C = Matrix.diagonal (fun i => C i i) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h,h']
      change Commute C (Matrix.diagonal _)
      rw [he]
      exact Matrix.commute_diagonal _ _
  have hzero : t = 0 ↔ t.re ^ 2 = 0 := by
    constructor
    · intro h; simp [h]
    · intro h
      exact Complex.ext (eq_zero_of_pow_eq_zero h) hti
  change 0 ≤ t.re ^ 2 ∧ t.re ^ 2 ≤ 2 ∧ (ClockPairFixed L ↔ _)
  refine ⟨sq_nonneg _,by linarith [Complex.normSq_nonneg (C 0 1)],?_⟩
  rw [ClockPairFixed, hcomm, hzero, or_comm]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [Complex.normSq_eq_zero.mpr h,zero_add] at hnorm
      linarith
  · rintro (h | h)
    · exact Or.inl h
    · right
      apply Complex.normSq_eq_zero.mp
      linarith


private def clockMiddle (i : Qubit) : Path := (i, if i = 0 then 1 else 0)

private theorem clockMiddle_injective : Function.Injective clockMiddle :=
  fun _ _ h => congrArg Prod.fst h

private theorem clockMiddleComplement (i : Path) :
    i = (0,0) ∨ i = (1,1) ∨ i = clockMiddle 0 ∨ i = clockMiddle 1 := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

private def ClockSimpleLines (M : Matter) : Prop :=
  ∀ (i j : Path), i ≠ j → (i.1 = i.2 ∨ j.1 = j.2) → M i j = 0

private theorem clock_simple_lines_diag (M : Matter) (hM : ClockSimpleLines M)
    (v : Path → ℂ) (a : ℂ) (hv : M.mulVec v = a • v) :
    (M (0,0) (0,0) * v (0,0) = a * v (0,0)) ∧
    (M (1,1) (1,1) * v (1,1) = a * v (1,1)) := by
  have hh (i : Path) (hi : i.1 = i.2) : M i i * v i = a * v i := by
    have e := congrFun hv i
    change ∑ j : Path, M i j * v j = a * v i at e
    rw [Finset.sum_eq_single i] at e
    · exact e
    · intro j _ hj
      rw [hM i j hj.symm (Or.inl hi),zero_mul]
    · simp
  exact ⟨hh (0,0) rfl, hh (1,1) rfl⟩

private theorem clock_simple_lines_middle (M : Matter) (hM : ClockSimpleLines M)
    (v : Path → ℂ) (a : ℂ) (hv : M.mulVec v = a • v) :
    (M.submatrix clockMiddle clockMiddle).mulVec (v ∘ clockMiddle) = a • (v ∘ clockMiddle) := by
  have h00 (i : Qubit) : M (clockMiddle i) (0,0) = 0 := by
    apply hM _ _ _ (Or.inr rfl)
    fin_cases i <;> decide
  have h11 (i : Qubit) : M (clockMiddle i) (1,1) = 0 := by
    apply hM _ _ _ (Or.inr rfl)
    fin_cases i <;> decide
  ext i
  have e := congrFun hv (clockMiddle i)
  change (∑ j : Path, M (clockMiddle i) j * v j) = a * v (clockMiddle i) at e
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, h00,h11,zero_mul,zero_add,add_zero] at e
  change (∑ j : Qubit, M (clockMiddle i) (clockMiddle j) * v (clockMiddle j)) = _
  simpa only [Fin.sum_univ_two, show clockMiddle 0 = (0,1) from rfl,
    show clockMiddle 1 = (1,0) from rfl] using e

private theorem clock_simple_lines_one_middle (M : Matter) (hM : ClockSimpleLines M)
    (hK : Mᴴ = -M) (v : Path → ℂ) (a : ℂ) (hv : M.mulVec v = a • v)
    (hV : (v (clockMiddle 0) = 0 ∧ v (clockMiddle 1) ≠ 0) ∨
      (v (clockMiddle 0) ≠ 0 ∧ v (clockMiddle 1) = 0)) :
    ∀ i j, i ≠ j → M i j = 0 := by
  have he := clock_simple_lines_middle M hM v a hv
  have hK' (i j : Path) : star (M j i) = -M i j := congrFun (congrFun hK i) j
  have hh : M (clockMiddle 0) (clockMiddle 1) = 0 ∧
      M (clockMiddle 1) (clockMiddle 0) = 0 := by
    rcases hV with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · have h := congrFun he 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.submatrix_apply,
        Function.comp_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, zero_add] at h
      have hz := (mul_eq_zero.mp h).resolve_right h1
      exact ⟨hz,by simpa [hz] using (hK' (clockMiddle 1) (clockMiddle 0)).symm⟩
    · have h := congrFun he 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.submatrix_apply,
        Function.comp_apply, Pi.smul_apply, smul_eq_mul, h1, mul_zero, add_zero] at h
      have hz := (mul_eq_zero.mp h).resolve_right h0
      exact ⟨by simpa [hz] using (hK' (clockMiddle 0) (clockMiddle 1)).symm,hz⟩
  intro i j hij
  rcases clockMiddleComplement i with rfl | rfl | rfl | rfl
  · exact hM _ _ hij (Or.inl rfl)
  · exact hM _ _ hij (Or.inl rfl)
  · rcases clockMiddleComplement j with rfl | rfl | rfl | rfl
    · exact hM _ _ hij (Or.inr rfl)
    · exact hM _ _ hij (Or.inr rfl)
    · exact (hij rfl).elim
    · exact hh.1
  · rcases clockMiddleComplement j with rfl | rfl | rfl | rfl
    · exact hM _ _ hij (Or.inr rfl)
    · exact hM _ _ hij (Or.inr rfl)
    · exact hh.2
    · exact (hij rfl).elim

private theorem clock_two_by_two_skew_kernel (N : QMat) (hN : Nᴴ = -N)
    (v : Qubit → ℂ) (hv : v ≠ 0) (hNv : N.mulVec v = 0) :
    ∃ u : Qubit → ℂ, (∑ i, Complex.normSq (u i)) = 1 ∧
      N = N.trace • Matrix.vecMulVec u (star u) := by
  let w : Qubit → ℂ := ![-star (v 1),star (v 0)]
  let s : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
  have hs : 0 < s := by
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    by_contra! h
    change Complex.normSq (v 0) + Complex.normSq (v 1) ≤ 0 at h
    apply hv
    ext i
    fin_cases i
    · change v 0 = 0
      exact Complex.normSq_eq_zero.mp (by linarith)
    · change v 1 = 0
      exact Complex.normSq_eq_zero.mp (by linarith)
  let d : ℂ := (Real.sqrt s : ℂ)
  have hd : star d = d := by simp [d]
  have hd2 : d * d = (s : ℂ) := by
    dsimp only [d]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  have hd0 : d ≠ 0 := by
    have h := Real.sqrt_pos.2 hs
    exact Complex.ofReal_ne_zero.mpr h.ne'
  let V := Matrix.vecMulVec v (star v)
  let W := Matrix.vecMulVec w (star w)
  have hsum : V + W = (s : ℂ) • (1 : QMat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V,W,w,s,Matrix.vecMulVec_apply, ← Complex.mul_conj] <;> ring
  have hV : N * V = 0 := by
    simp only [V, Matrix.mul_vecMulVec, hNv, Matrix.zero_vecMulVec]
  have hVh : Vᴴ = V := by simp [V, Matrix.conjTranspose_vecMulVec]
  have hV' : V * N = 0 := by
    have e := congrArg Matrix.conjTranspose hV
    rw [Matrix.conjTranspose_mul, hVh, hN, Matrix.mul_neg, Matrix.conjTranspose_zero,
      neg_eq_zero] at e
    exact e
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hNW : N * W = (s : ℂ) • N := by
    have e := congrArg (fun A : QMat => N * A) hsum
    change N * (V + W) = N * ((s : ℂ) • 1) at e
    rwa [Matrix.mul_add,hV,zero_add,Matrix.mul_smul,Matrix.mul_one] at e
  have hWN : W * N = (s : ℂ) • N := by
    have e := congrArg (fun A : QMat => A * N) hsum
    change (V + W) * N = ((s : ℂ) • 1) * N at e
    rwa [Matrix.add_mul,hV',zero_add,Matrix.smul_mul,Matrix.one_mul] at e
  have he : N = ((s : ℂ)⁻¹ ^ 2 * ((star w) ⬝ᵥ (N.mulVec w))) • W := by
    have h : W * (N * W) = ((s : ℂ) ^ 2) • N := by
      rw [hNW, Matrix.mul_smul, hWN, smul_smul, pow_two]
    rw [show W * (N * W) = ((star w) ⬝ᵥ (N.mulVec w)) • W by
      dsimp only [W]
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]] at h
    have h' := congrArg (fun A : QMat => ((s : ℂ)⁻¹ ^ 2) • A) h
    change _ • (_ • W) = _ • (_ • N) at h'
    have hz : (s : ℂ)⁻¹ ^ 2 * (s : ℂ)^2 = 1 := by rw [← mul_pow,inv_mul_cancel₀ hs0,one_pow]
    simpa only [smul_smul,hz,one_smul] using h'.symm
  let u : Qubit → ℂ := d⁻¹ • w
  have huray : Matrix.vecMulVec u (star u) = (s : ℂ)⁻¹ • W := by
    have he : star d⁻¹ * d⁻¹ = (s : ℂ)⁻¹ := by
      rw [star_inv₀, hd, ← mul_inv, hd2]
    ext i j
    change (d⁻¹ * w i) * star (d⁻¹ * w j) = (s : ℂ)⁻¹ * (w i * star (w j))
    rw [star_mul, ← he]
    ring
  have hu : ∑ i, Complex.normSq (u i) = 1 := by
    have hW : W.trace = (s : ℂ) := by
      rw [show W.trace = w 0 * star (w 0) + w 1 * star (w 1) by
        simp only [W,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Matrix.vecMulVec_apply,Pi.star_apply]]
      simp [w,s,← Complex.mul_conj,mul_comm,add_comm]
    have h := congrArg Matrix.trace huray
    rw [Matrix.trace_smul,hW,smul_eq_mul,inv_mul_cancel₀ hs0] at h
    apply Complex.ofReal_injective
    push_cast
    simpa only [Matrix.trace, Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_one] using h
  refine ⟨u,hu,?_⟩
  obtain ⟨b,hb⟩ : ∃ b : ℂ, N = b • Matrix.vecMulVec u (star u) := by
    refine ⟨((s : ℂ)⁻¹ ^ 2 * ((star w) ⬝ᵥ (N.mulVec w))) * s,?_⟩
    nth_rw 1 [he]
    rw [huray,smul_smul,mul_assoc,mul_inv_cancel₀ hs0,mul_one]
  have hnorm : (Matrix.vecMulVec u (star u)).trace = 1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Complex.star_def,Complex.mul_conj,Complex.ofReal_sum,Complex.ofReal_one] using
      congrArg Complex.ofReal hu
  have htr := congrArg Matrix.trace hb
  rw [Matrix.trace_smul,hnorm,smul_eq_mul,mul_one] at htr
  rwa [htr]

private theorem clock_simple_lines_centered (M : Matter) (hM : ClockSimpleLines M)
    (hK : Mᴴ = -M) (ht : M.trace = 0) (v : Path → ℂ) (a : ℂ)
    (hv : M.mulVec v = a • v) (hV : ∀ i, v i ≠ 0) :
    ∃ u : Path → ℂ, (∑ i, Complex.normSq (u i)) = 1 ∧ M = a • clockCenteredRay u := by
  let P := M.submatrix clockMiddle clockMiddle
  let N := P - a • (1 : QMat)
  have hdiag := clock_simple_lines_diag M hM v a hv
  have h00 := mul_right_cancel₀ (hV (0,0)) hdiag.1
  have h11 := mul_right_cancel₀ (hV (1,1)) hdiag.2
  have ha : star a = -a := by
    have e := congrFun (congrFun hK (0,0)) (0,0)
    change star (M (0,0) (0,0)) = -M (0,0) (0,0) at e
    rwa [h00] at e
  have hP : Pᴴ = -P := by
    change (M.submatrix clockMiddle clockMiddle)ᴴ = -(M.submatrix clockMiddle clockMiddle)
    rw [Matrix.conjTranspose_submatrix, hK]
    rfl
  have hN : Nᴴ = -N := by
    simp only [N, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hP,ha,neg_smul, neg_sub]
    abel
  let w := v ∘ clockMiddle
  have hNw : N.mulVec w = 0 := by
    have h := clock_simple_lines_middle M hM v a hv
    change P.mulVec w = a • w at h
    dsimp only [N]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]
  obtain ⟨u,hu,hN'⟩ := clock_two_by_two_skew_kernel N hN w
    (fun h => hV (clockMiddle 0) (congrFun h 0)) hNw
  have htrace : N.trace = -4 * a := by
    dsimp only [N]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      show Fintype.card Qubit = 2 from Fintype.card_fin 2]
    have he : P.trace = M (0,1) (0,1) + M (1,0) (1,0) := by
      simp only [P,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Fin.sum_univ_two]
      rfl
    rw [he]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      h00,h11] at ht
    change _ - a * 2 = _
    linear_combination ht
  let U (i : Path) := if i.1 = i.2 then 0 else u i.1
  have hU (i : Qubit) : U (clockMiddle i) = u i := by
    fin_cases i <;> simp [U,clockMiddle]
  refine ⟨U,?_,?_⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, U, if_true, zero_ne_one,one_ne_zero,
      if_false, Complex.normSq_zero,zero_add,add_zero]
    simpa only [Fin.sum_univ_two] using hu
  · have hmid (i j : Qubit) : M (clockMiddle i) (clockMiddle j) =
        (a • clockCenteredRay U) (clockMiddle i) (clockMiddle j) := by
      have e := congrFun (congrFun hN' i) j
      simp only [N,P,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
        smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply,htrace] at e
      simp only [clockCenteredRay,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
        Matrix.vecMulVec_apply,Pi.star_apply,hU,Matrix.one_apply,clockMiddle_injective.eq_iff]
      simp only [Matrix.one_apply] at e
      linear_combination e
    have hsimple (i j : Path) (h : i.1 = i.2 ∨ j.1 = j.2) (hij : i ≠ j) :
        M i j = (a • clockCenteredRay U) i j := by
      rw [hM i j hij h]
      rcases h with h | h <;> simp [clockCenteredRay, U, h, Matrix.one_apply_ne hij,
        Matrix.vecMulVec_apply, Matrix.sub_apply]
    ext i j
    rcases clockMiddleComplement i with rfl | rfl | rfl | rfl <;>
      rcases clockMiddleComplement j with rfl | rfl | rfl | rfl
    all_goals first
      | apply hmid
      | apply hsimple <;> decide
      | simp [clockCenteredRay, U, h00, h11, Matrix.one_apply_eq,
          Matrix.vecMulVec_apply, Matrix.sub_apply]


private theorem clock_simple_product_spectrum (a b : Qubit → ℂ)
    (ha : a 1 = star (a 0)) (hb : b 1 = star (b 0))
    (ha' : star (a 0) * a 0 = 1) (hb' : star (b 0) * b 0 = 1)
    (hmatch : a 0 * b 1 = a 1 * b 0) (hbne : b 0 ≠ b 1)
    (hbt : b 0 + b 1 ≠ 0) :
    ∀ i j : Path, i ≠ j → (i.1 = i.2 ∨ j.1 = j.2) →
      a i.1 * b i.2 ≠ a j.1 * b j.2 := by
  obtain ⟨c,hc,he⟩ := clock_matched_frame_sign a b hmatch ha hb ha' hb'
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hu : b 0 * b 1 = 1 := by rw [hb, mul_comm, hb']
  have hx : b 0 * b 0 ≠ b 1 * b 1 := by
    intro h
    have hz : (b 0 - b 1) * (b 0 + b 1) = 0 := by linear_combination h
    exact hbne (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hbt))
  have h0 : b 0 * b 0 ≠ 1 := by
    intro h
    exact hbne (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (h.trans hu.symm))
  have h1 : b 1 * b 1 ≠ 1 := by
    intro h
    exact hbne (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hu) (hu.trans h.symm))
  rintro ⟨i,k⟩ ⟨j,l⟩ hne hS h
  simp only [he, mul_assoc] at h
  have h := mul_left_cancel₀ hc0 h
  have hu' : b 1 * b 0 = 1 := by rwa [mul_comm]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact hne rfl
    | exact hx h
    | exact hx h.symm
    | exact h0 (h.trans hu)
    | exact h0 (h.trans hu')
    | exact h0 (h.symm.trans hu)
    | exact h0 (h.symm.trans hu')
    | exact h1 (h.trans hu)
    | exact h1 (h.trans hu')
    | exact h1 (h.symm.trans hu)
    | exact h1 (h.symm.trans hu')
    | rcases hS with hS | hS <;> contradiction

private theorem clock_simple_lines_of_commute (M : Matter) (d : Path → ℂ)
    (h : Commute M (Matrix.diagonal d))
    (hd : ∀ i j : Path, i ≠ j → (i.1 = i.2 ∨ j.1 = j.2) → d i ≠ d j) :
    ClockSimpleLines M :=
  fun i j hij hS => diagonal_commute_entry M d h i j (hd i j hij hS)

private theorem clock_negative_simple_line (M V : Matter) (hV : Vᴴ * V = 1)
    (hM : ClockSimpleLines (Vᴴ * M * V)) :
    ∃ c : ℂ, M.mulVec (fun i => V i (0,0)) = c • (fun i => V i (0,0)) := by
  let R := Vᴴ * M * V
  refine ⟨R (0,0) (0,0),?_⟩
  have he : M * V = V * R := by
    simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ,
      mul_eq_one_comm.mp hV, Matrix.one_mul]
  ext i
  have hh := congrFun (congrFun he i) (0,0)
  change (M * V) i (0,0) = (V * R) i (0,0) at hh
  rw [Matrix.mul_apply, Matrix.mul_apply] at hh
  have hr : (∑ k : Path, V i k * R k (0,0)) = V i (0,0) * R (0,0) (0,0) := by
    rw [Finset.sum_eq_single (0,0)]
    · intro k _ hk
      change V i k * (Vᴴ * M * V) k (0,0) = 0
      rw [hM k (0,0) hk (Or.inr rfl), mul_zero]
    · simp
  rw [hr] at hh
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hh

private theorem clock_unitary_col_nonzero (M : QMat) (hM : Mᴴ * M = 1) (j : Qubit) :
    M 0 j ≠ 0 ∨ M 1 j ≠ 0 := by
  by_contra! h
  have e := congrFun (congrFun hM j) j
  have he : (0 : ℂ) = 1 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
      Matrix.one_apply_eq,h.1,h.2,mul_zero,add_zero] using e
  exact zero_ne_one he

private theorem clock_local_product_line (A C : QMat)
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (hV : (∀ i, A i 0 ≠ 0) ∨ (∀ i, C i 0 ≠ 0)) :
    let v : Path → ℂ := fun i => (A ⊗ₖ C : Matter) i (0,0)
    (∀ i, v i ≠ 0) ∨ (v (clockMiddle 0) = 0 ∧ v (clockMiddle 1) ≠ 0) ∨
      (v (clockMiddle 0) ≠ 0 ∧ v (clockMiddle 1) = 0) := by
  rcases hV with h | h
  · by_cases h0 : C 0 0 = 0
    · refine Or.inr (Or.inr ⟨?_,?_⟩)
      · exact mul_ne_zero (h 0) ((clock_unitary_col_nonzero C hC 0).resolve_left (not_not_intro h0))
      · exact mul_eq_zero.mpr (Or.inr h0)
    · by_cases h1 : C 1 0 = 0
      · exact Or.inr (Or.inl ⟨mul_eq_zero.mpr (Or.inr h1),mul_ne_zero (h 1) h0⟩)
      · left
        rintro ⟨i,j⟩
        fin_cases j
        · exact mul_ne_zero (h i) h0
        · exact mul_ne_zero (h i) h1
  · by_cases h0 : A 0 0 = 0
    · refine Or.inr (Or.inl ⟨mul_eq_zero.mpr (Or.inl h0),?_⟩)
      exact mul_ne_zero ((clock_unitary_col_nonzero A hA 0).resolve_left (not_not_intro h0)) (h 0)
    · by_cases h1 : A 1 0 = 0
      · exact Or.inr (Or.inr ⟨mul_ne_zero h0 (h 1),mul_eq_zero.mpr (Or.inl h1)⟩)
      · left
        rintro ⟨i,j⟩
        fin_cases i
        · exact mul_ne_zero h0 (h j)
        · exact mul_ne_zero h1 (h j)

-- The opposite relative powers constrain the same source skew. Their simple
-- eigenlines leave only diagonal slices or a centered rank-one direction.
private theorem clock_varying_power_rank (ctx : QuantumContext B) (U : QMat)
    (hU : Uᴴ * U = 1) (m : ℕ)
    (hBtrace : (relativeClock ctx.LB m).trace ≠ 0)
    (hVar :
      ((ctx.LA 1 ^ m).trace ≠ 0 ∧ ¬Commute (ctx.LA 0 ^ m) (ctx.LA 1 ^ m)) ∨
      ((ctx.LB 1 ^ m).trace ≠ 0 ∧ ¬Commute (ctx.LB 0 ^ m) (ctx.LB 1 ^ m)))
    (hMatch : RelativeClockSpectraMatch (relativeClock ctx.LA m) (relativeClock ctx.LB m))
    (hLock : ∀ k, (∀ z : ℂ, relativeClock ctx.LB k ≠ z • (1 : QMat)) →
      RelativeClockSpectraMatch (relativeClock ctx.LA k) (relativeClock ctx.LB k))
    (hComm : ∀ k n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA k ⊗ₖ relativeClock ctx.LB k))
    (hTrace : ∀ n, (crossSkew ctx U n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let A := relativeClock ctx.LA m
  let C := relativeClock ctx.LB m
  obtain ⟨P,Q,a,b,hP,hQ,hA,hC,hMatch,hbn,_⟩ := clock_matched_eigenframes A C hMatch
  obtain ⟨ha,hau⟩ := clock_unitary_det_frame A P a hP
    (relativeClock_unitary _ (fun j => (ctx.hLA_unit j).1) m)
    (clock_relative_det_one_all _ (fun j => (ctx.hLA_unit j).1)
      (clock_similar_det _ ctx.hLA_sim) m) hA
  obtain ⟨hb,hbu⟩ := clock_unitary_det_frame C Q b hQ
    (relativeClock_unitary _ (fun j => (ctx.hLB_unit j).1) m)
    (clock_relative_det_one_all _ (fun j => (ctx.hLB_unit j).1)
      (clock_similar_det _ ctx.hLB_sim) m) hC
  let d (i : Path) := a i.1 * b i.2
  have hd := clock_simple_product_spectrum a b ha hb hau hbu hMatch hbn
    (by rwa [← clock_trace_diagonal_frame C Q hQ b hC])
  let F : Matter := (1 : QMat) ⊗ₖ U
  let E : Matter := P ⊗ₖ Q
  have hE : Eᴴ * E = 1 := clock_joint_frame_unitary _ _ hP hQ
  have hF : Fᴴ * F = 1 := clock_joint_frame_unitary _ _ (by simp) hU
  let S := Pᴴ * ctx.LA 1 ^ m * P
  let T := Qᴴ * ctx.LB 1 ^ m * Q
  have hS : Sᴴ * S = 1 := by
    dsimp only [S]
    rw [clock_conj_pull_unitary _ _ hP, local_power_adjoint_mul _ (ctx.hLA_unit 1).1,
      Matrix.mul_one, hP]
  have hT : Tᴴ * T = 1 := by
    dsimp only [T]
    rw [clock_conj_pull_unitary _ _ hQ, local_power_adjoint_mul _ (ctx.hLB_unit 1).1,
      Matrix.mul_one, hQ]
  let V : Matter := S ⊗ₖ T
  have hV : Vᴴ * V = 1 := clock_joint_frame_unitary _ _ hS hT
  let M (n : ℕ) := Eᴴ * crossSkew ctx U n * E
  have hM (n : ℕ) : ClockSimpleLines (M n) := by
    have h := framed_joint_commute A C a b P Q hP hQ hA hC _ (hComm m n)
    rw [Matrix.diagonal_kronecker_diagonal] at h
    exact clock_simple_lines_of_commute _ _ h hd
  have hK (n : ℕ) : (M n)ᴴ = -M n := by
    have hz : (crossSkew ctx U n)ᴴ = -crossSkew ctx U n := by
      simp only [crossSkew,clockedMatter,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose,ctx.ω.positive.isHermitian.eq,
        Matrix.mul_assoc]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    simp only [M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hz,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have htr (n : ℕ) : (M n).trace = 0 := by
    dsimp only [M]
    rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hE, Matrix.one_mul,hTrace]
  have hMinus (n : ℕ) : Commute (crossSkew ctx U n)
      ((ctx.LA 1 ^ m * (ctx.LA 0 ^ m)ᴴ) ⊗ₖ (ctx.LB 1 ^ m * (ctx.LB 0 ^ m)ᴴ)) := by
    have h := commute_inverse_relative_power (ctx.LA 0 ⊗ₖ ctx.LB 0)
      (ctx.LA 1 ⊗ₖ ctx.LB 1) (crossSkew ctx U n)
      (clock_joint_frame_unitary _ _ (ctx.hLA_unit 0).1 (ctx.hLB_unit 0).1)
      (clock_joint_frame_unitary _ _ (ctx.hLA_unit 1).1 (ctx.hLB_unit 1).1)
      (fun k => by
        simpa only [two_qubit_kronecker_pow, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, relativeClock] using hComm k n) m
    simpa only [two_qubit_kronecker_pow,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul] using h
  have hN (n : ℕ) : ClockSimpleLines (Vᴴ * M n * V) := by
    have hA' : ctx.LA 1 ^ m * (ctx.LA 0 ^ m)ᴴ =
        (P * S) * Matrix.diagonal (star a) * (P * S)ᴴ := by
      rw [clock_negative_relative_as_push _ (ctx.hLA_unit 1).1 m, show relativeClock ctx.LA m = _ from hA,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose]
      simp only [S, Matrix.conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc P Pᴴ, mul_eq_one_comm.mp hP, Matrix.one_mul]
    have hC' : ctx.LB 1 ^ m * (ctx.LB 0 ^ m)ᴴ =
        (Q * T) * Matrix.diagonal (star b) * (Q * T)ᴴ := by
      rw [clock_negative_relative_as_push _ (ctx.hLB_unit 1).1 m, show relativeClock ctx.LB m = _ from hC,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose]
      simp only [T, Matrix.conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Q Qᴴ, mul_eq_one_comm.mp hQ, Matrix.one_mul]
    have hPS : (P*S)ᴴ * (P*S) = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P,
        hP,Matrix.one_mul,hS]
    have hQT : (Q*T)ᴴ * (Q*T) = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q,
        hQ,Matrix.one_mul,hT]
    have h := framed_joint_commute _ _ (star a) (star b) (P*S) (Q*T) hPS hQT
      hA' hC' _ (hMinus n)
    rw [Matrix.diagonal_kronecker_diagonal,Matrix.mul_kronecker_mul] at h
    change Commute ((E*V)ᴴ * crossSkew ctx U n * (E*V)) _ at h
    have hh : (E*V)ᴴ * crossSkew ctx U n * (E*V) = Vᴴ * M n * V := by
      simp only [M, Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [hh] at h
    apply clock_simple_lines_of_commute _ _ h
    intro i j hij hS
    change star (a i.1) * star (b i.2) ≠ star (a j.1) * star (b j.2)
    rw [← star_mul, ← star_mul]
    exact fun h => hd i j hij hS (by simpa only [mul_comm (b i.2),mul_comm (b j.2)] using star_injective h)
  have hv := clock_local_product_line S T hS hT (by
    rcases hVar with h | h
    · exact Or.inl (fun i => clock_full_frame_entries ctx.LA m (fun j => (ctx.hLA_unit j).1)
        P hP a hA h.1 h.2 i 0)
    · exact Or.inr (fun i => clock_full_frame_entries ctx.LB m (fun j => (ctx.hLB_unit j).1)
        Q hQ b hC h.1 h.2 i 0))
  let Z (n : ℕ) := clockedMatter ctx 0 1 n - clockedMatter ctx 1 0 n
  let E' : Matter := Fᴴ * E
  have hE' : E'ᴴ * E' = 1 := by
    simp only [E', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc F Fᴴ, mul_eq_one_comm.mp hF, Matrix.one_mul, hE]
  have hBack (n : ℕ) : Z n = E' * M n * E'ᴴ := by
    change _ = (Fᴴ * E) * (Eᴴ * (F * Z n * Fᴴ) * E) * (Fᴴ * E)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc E Eᴴ, mul_eq_one_comm.mp hE, ← Matrix.mul_assoc Fᴴ F, hF,
      Matrix.mul_one, Matrix.one_mul]
  rcases hv with hv | hv
  · apply paired_cross_rank_le_six ctx ⊥ (by simp)
    intro n i j
    obtain ⟨c,hc⟩ := clock_negative_simple_line (M n) V hV (hN n)
    obtain ⟨v,hvnorm,hvM⟩ := clock_simple_lines_centered (M n) (hM n) (hK n) (htr n) _ c hc hv
    have hz : Z n = c • clockCenteredRay (E'.mulVec v) := by
      rw [hBack, hvM, Matrix.mul_smul, Matrix.smul_mul, clockCenteredRay_conj _ hE']
    obtain ⟨K,d,hKunit,hKdiag,hKD⟩ := clock_left_joint_compression_data ctx hLock n
    let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1)^n
    have hW : (R * ctx.ω.matrix * Rᴴ).PosSemidef := ctx.ω.positive.mul_mul_conjTranspose_same R
    have hs := clock_skew_left_product ctx n
    change Z n = _ at hs
    have hz' := hs.symm.trans hz
    have hzero := clock_centered_ray_skew_zero K _ _ d hKunit hKdiag hW _
      ((clockCenteredRay_unitary_norm E' hE' v).trans hvnorm) c hz' hKD
    rw [hzero, zero_smul] at hz
    change siteBSlice (Z n) i j ∈ (⊥ : Submodule ℂ QMat)
    rw [hz]
    apply (Submodule.mem_bot ℂ).mpr
    rfl
  · let W := Uᴴ * Q
    have hW : Wᴴ * W = 1 := by
      simp only [W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hU,Matrix.one_mul,hQ]
    apply cross_rank_le_six_of_diagonal_skew ctx Wᴴ (by simpa using mul_eq_one_comm.mp hW)
    intro n i j
    obtain ⟨c,hc⟩ := clock_negative_simple_line (M n) V hV (hN n)
    have hdiag := clock_simple_lines_one_middle (M n) (hM n) (hK n) _ c hc hv
    have hEW : E' = P ⊗ₖ W := by
      dsimp only [E',F,E,W]
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul,Matrix.one_mul]
    have he : ((1 : QMat) ⊗ₖ Wᴴ) * Z n * (1 ⊗ₖ W) =
        (P ⊗ₖ (1 : QMat)) * M n * (Pᴴ ⊗ₖ (1 : QMat)) := by
      rw [hBack,hEW,Matrix.conjTranspose_kronecker,← Matrix.mul_assoc,
        ← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,hW,
        Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_kronecker_mul,
        Matrix.mul_one,hW,Matrix.mul_assoc]
      simp only [M,Matrix.mul_assoc]
    have hh := congrArg (fun X : Matter => siteBSlice X i j) he
    change siteBSlice (((1 : QMat) ⊗ₖ Wᴴ) * Z n * (1 ⊗ₖ W)) i j =
      siteBSlice ((P ⊗ₖ (1 : QMat)) * M n * (Pᴴ ⊗ₖ (1 : QMat))) i j at hh
    rw [siteBSlice_active,siteBSlice_spectator] at hh
    simp only [Matrix.conjTranspose_conjTranspose]
    change (Wᴴ * siteBSlice (Z n) i j * W) 0 1 = 0 ∧
      (Wᴴ * siteBSlice (Z n) i j * W) 1 0 = 0
    rw [hh]
    have h0 (a b : Qubit) : (a ≠ b) →
        (∑ r : Qubit, ∑ s : Qubit, (P i r * star (P j s)) • siteBSlice (M n) r s) a b = 0 := by
      intro hab
      simp only [Matrix.sum_apply,Matrix.smul_apply,siteBSlice,smul_eq_mul]
      have e (r s : Qubit) : (r,a) ≠ (s,b) := fun h => hab (congrArg Prod.snd h)
      simp [fun r s => hdiag (r,a) (s,b) (e r s)]
    exact ⟨h0 0 1 zero_ne_one,h0 1 0 one_ne_zero⟩


private theorem clock_phase_fixed (L : Qubit → QMat) (z : ℂ) (hz : z ≠ 0) :
    ClockPairFixed (fun a => z • L a) ↔ ClockPairFixed L := by
  have hc : Commute (z • L 0) (z • L 1) ↔ Commute (L 0) (L 1) := by
    simp only [Commute,SemiconjBy,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    exact (smul_right_injective _ (mul_ne_zero hz hz)).eq_iff
  have ht : (z • L 0).trace = 0 ↔ (L 0).trace = 0 := by
    simp [Matrix.trace_smul,smul_eq_mul,hz]
  exact or_congr hc ht

private theorem clock_trace_one_choice (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1) (hD : ∀ a, (L a).det = 1)
    (hT : (L 1).trace = (L 0).trace)
    (hR : (relativeClock L 1).trace = 0) (hsq : (L 0).trace ^ 2 = 1) :
    ∃ (z : ℂ) (P : QMat), star z * z = 1 ∧ Pᴴ * P = 1 ∧
      ∀ a, z • (Pᴴ * L a * P) = cycleClock (decide (a = 0)) := by
  have h : (L 0).trace = 1 ∨ (L 0).trace = -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa using hsq)
  obtain ⟨z,hz,htrace⟩ : ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ z * (L 0).trace = 1 := by
    rcases h with h | h
    · exact ⟨1,Or.inl rfl,by rw [h,one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rw [h]; norm_num⟩
  have hzu : star z * z = 1 := by rcases hz with rfl | rfl <;> simp
  have hN (a : Qubit) : (z • L a)ᴴ * (z • L a) = 1 := by
    rw [clock_phase_unitary _ _ hzu,hU]
  have hND (a : Qubit) : (z • L a).det = 1 := by
    rw [Matrix.det_smul, hD, mul_one, show Fintype.card Qubit = 2 from Fintype.card_fin 2]
    rcases hz with rfl | rfl <;> norm_num
  have hNt (a : Qubit) : (z • L a).trace = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul]
    fin_cases a
    · exact htrace
    · change z * (L 1).trace = 1
      rwa [hT]
  obtain ⟨P,hP,h⟩ := clock_trace_one_relative_canonical (fun a => z • L a) hN hND hNt
    (by rwa [clock_relative_phase _ _ hzu])
  refine ⟨z,P,hzu,hP,fun a => ?_⟩
  simpa only [Matrix.mul_smul,Matrix.smul_mul] using h a

private theorem clock_trace_zero_power_two_vary (L : Qubit → QMat)
    (hU : ∀ a, (L a)ᴴ * L a = 1) (hD : ∀ a, (L a).det = 1)
    (hT : (L 1).trace = (L 0).trace) (hR : (relativeClock L 1).trace = 0)
    (hf : ¬ClockPairFixed L) :
    (L 1 ^ 2).trace ≠ 0 ∧ ¬Commute (L 0 ^ 2) (L 1 ^ 2) := by
  let t := (L 0).trace
  obtain ⟨hle,hbd,hf'⟩ := clock_half_trace_zero_bounds L hU hD hT hR
  have hne : t.re ^ 2 ≠ 2 := fun h => hf (hf'.2 (Or.inr h))
  have ht : t ≠ 0 := fun h => hf (Or.inr h)
  have hti : t.im = 0 := by
    have e := congrArg Complex.im (determinant_one_clock_trace_real _ (hU 0) (hD 0))
    change -t.im = t.im at e
    linarith
  have ha := (determinant_one_clock_powers _ (hU 0) (hD 0)).1
  have hb := (determinant_one_clock_powers _ (hU 1) (hD 1)).1
  rw [hT] at hb
  change L 0 ^ 2 = t • L 0 - 1 at ha
  change L 1 ^ 2 = t • L 1 - 1 at hb
  constructor
  · rw [hb,Matrix.trace_sub,Matrix.trace_smul,hT,Matrix.trace_one,
      show Fintype.card Qubit = 2 from Fintype.card_fin 2, smul_eq_mul]
    intro he
    have h := congrArg Complex.re he
    change (t * t - 2).re = (0 : ℂ).re at h
    apply hne
    norm_num [Complex.sub_re,Complex.mul_re,hti,pow_two] at h ⊢
    linarith
  · intro hc
    apply hf
    left
    rw [ha,hb] at hc
    have h : Commute (t • L 0) (t • L 1) := by
      simpa only [sub_add_cancel] using
        (hc.add_left (Commute.one_left _)).add_right (Commute.one_right _)
    change (t • L 0) * (t • L 1) = (t • L 1) * (t • L 0) at h
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at h
    exact smul_right_injective _ (mul_ne_zero ht ht) h

-- At zero first trace, the normalized trace square selects either power two
-- or the canonical period-three pair.
private theorem clock_varying_pair_rank_return (ctx : QuantumContext B) (U : QMat)
    (hU : Uᴴ * U = 1)
    (hLock : ∀ m, (∀ z : ℂ, relativeClock ctx.LB m ≠ z • (1 : QMat)) →
      RelativeClockSpectraMatch (relativeClock ctx.LA m) (relativeClock ctx.LB m))
    (hComm : ∀ m n, Commute (crossSkew ctx U n)
      (relativeClock ctx.LA m ⊗ₖ relativeClock ctx.LB m))
    (hTrace : ∀ n, (crossSkew ctx U n).trace = 0) :
    Module.finrank ℂ (crossRectangleImage ctx) ≤ 6 := by
  let la := ctx.LA
  let lb := ctx.LB
  have hlau (a : Qubit) := (ctx.hLA_unit a).1
  have hlbu (a : Qubit) := (ctx.hLB_unit a).1
  have hlad := clock_similar_det la ctx.hLA_sim
  have hlbd := clock_similar_det lb ctx.hLB_sim
  have htA := clock_similar_trace la ctx.hLA_sim
  have htB := clock_similar_trace lb ctx.hLB_sim
  have hlock1 := hLock 1 (clock_relative_one_nonscalar lb (hlbu 1) ctx.hTO_not_prop.2)
  by_cases hfix : ClockPairFixed la ∧ ClockPairFixed lb
  · exact fixed_clock_pair_rank ctx U hU hfix.1 hfix.2 hlock1 (hComm 1)
  have hvar : ¬ClockPairFixed la ∨ ¬ClockPairFixed lb := not_and_or.mp hfix
  by_cases h1 : (relativeClock lb 1).trace = 0
  swap
  · apply clock_varying_power_rank ctx U hU 1 h1 _ hlock1 hLock hComm hTrace
    simp only [pow_one]
    change (la 1).trace = (la 0).trace at htA
    change (lb 1).trace = (lb 0).trace at htB
    change ((la 1).trace ≠ 0 ∧ ¬Commute (la 0) (la 1)) ∨
      ((lb 1).trace ≠ 0 ∧ ¬Commute (lb 0) (lb 1))
    simpa only [ClockPairFixed, not_or, htA, htB, and_comm] using hvar
  have hdetA (n : ℕ) := clock_relative_det_one_all la hlau hlad n
  have hdetB (n : ℕ) := clock_relative_det_one_all lb hlbu hlbd n
  have huniA (n : ℕ) := relativeClock_unitary la hlau n
  have huniB (n : ℕ) := relativeClock_unitary lb hlbu n
  have hA1 : (relativeClock la 1).trace = 0 := by
    have h := clock_matched_trace_square _ _ (huniA 1) (huniB 1) (hdetA 1) (hdetB 1) hlock1
    rw [h1,zero_pow (by decide : 2 ≠ 0)] at h
    exact eq_zero_of_pow_eq_zero h
  obtain ⟨x,hx,ha⟩ := clock_pair_normalize la hlau hlad
  obtain ⟨y,hy,hb⟩ := clock_pair_normalize lb hlbu hlbd
  let A (a : Qubit) := x • la a
  let C (a : Qubit) := y • lb a
  let a := (A 0).trace
  let b := (C 0).trace
  let ra := a.re ^ 2
  let rb := b.re ^ 2
  have hAT : (A 1).trace = (A 0).trace := by simp only [A,Matrix.trace_smul,htA]
  have hBT : (C 1).trace = (C 0).trace := by simp only [C,Matrix.trace_smul,htB]
  have hAR (n : ℕ) : relativeClock A n = relativeClock la n := clock_relative_phase la x hx n
  have hBR (n : ℕ) : relativeClock C n = relativeClock lb n := clock_relative_phase lb y hy n
  have hA1' : (relativeClock A 1).trace = 0 := by rw [hAR,hA1]
  have hB1' : (relativeClock C 1).trace = 0 := by rw [hBR,h1]
  have hreal (t : ℂ) (h : star t = t) : t = (t.re : ℂ) := by
    apply Complex.ext
    · rfl
    · have e := congrArg Complex.im h
      change -t.im = t.im at e
      simp only [Complex.ofReal_im]
      linarith
  have hare : a = (a.re : ℂ) := hreal _
    (determinant_one_clock_trace_real _ (ha 0).1 (ha 0).2)
  have hbre : b = (b.re : ℂ) := hreal _
    (determinant_one_clock_trace_real _ (hb 0).1 (hb 0).2)
  have hra : a ^ 2 = (ra : ℂ) := by
    rw [Complex.ofReal_pow]
    exact congrArg (fun t : ℂ => t ^ 2) hare
  have hrb : b ^ 2 = (rb : ℂ) := by
    rw [Complex.ofReal_pow]
    exact congrArg (fun t : ℂ => t ^ 2) hbre
  obtain ⟨_,_,haf⟩ := clock_half_trace_zero_bounds A
    (fun i => (ha i).1) (fun i => (ha i).2) hAT hA1'
  obtain ⟨_,_,hbf⟩ := clock_half_trace_zero_bounds C
    (fun i => (hb i).1) (fun i => (hb i).2) hBT hB1'
  have hfixA : ClockPairFixed la ↔ ra = 0 ∨ ra = 2 :=
    (clock_phase_fixed la x (right_ne_zero_of_mul_eq_one hx)).symm.trans haf
  have hfixB : ClockPairFixed lb ↔ rb = 0 ∨ rb = 2 :=
    (clock_phase_fixed lb y (right_ne_zero_of_mul_eq_one hy)).symm.trans hbf
  obtain ⟨ha₂,ha₃⟩ := traceless_relative_clock_powers (A 0) (A 1)
    (ha 0).1 (ha 1).1 (ha 0).2 (ha 1).2 hAT.symm (by simpa only [relativeClock,pow_one] using hA1')
  obtain ⟨hb₂,hb₃⟩ := traceless_relative_clock_powers (C 0) (C 1)
    (hb 0).1 (hb 1).1 (hb 0).2 (hb 1).2 hBT.symm (by simpa only [relativeClock,pow_one] using hB1')
  have hA2 : (relativeClock la 2).trace = 2 * (1 - (ra : ℂ)) := by
    rw [← hAR]
    change ((A 1 ^ 2)ᴴ * A 0 ^ 2).trace = _
    rw [ha₂, show (A 0).trace ^ 2 = (ra : ℂ) from hra]
  have hB2 : (relativeClock lb 2).trace = 2 * (1 - (rb : ℂ)) := by
    rw [← hBR]
    change ((C 1 ^ 2)ᴴ * C 0 ^ 2).trace = _
    rw [hb₂, show (C 0).trace ^ 2 = (rb : ℂ) from hrb]
  have hA3 : (relativeClock la 3).trace = 2 * (ra : ℂ) * (2 - (ra : ℂ)) := by
    rw [← hAR]
    change ((A 1 ^ 3)ᴴ * A 0 ^ 3).trace = _
    rw [ha₃, show (A 0).trace ^ 2 = (ra : ℂ) from hra]
  have hB3 : (relativeClock lb 3).trace = 2 * (rb : ℂ) * (2 - (rb : ℂ)) := by
    rw [← hBR]
    change ((C 1 ^ 3)ᴴ * C 0 ^ 3).trace = _
    rw [hb₃, show (C 0).trace ^ 2 = (rb : ℂ) from hrb]
  have hn2 (h : ¬ClockPairFixed lb) : ∀ z : ℂ, relativeClock lb 2 ≠ z • (1 : QMat) := by
    intro z hz
    have hs := (clock_diagonal_frame_scalar_iff _ (huniB 2) (hdetB 2)).mp ⟨z,hz⟩
    rw [hB2] at hs
    apply h
    apply hfixB.mpr
    have h' : (2 * (1 - rb)) ^ 2 = (4 : ℝ) := by exact_mod_cast hs
    have he : rb * (rb - 2) = 0 := by nlinarith
    exact (mul_eq_zero.mp he).imp id sub_eq_zero.mp
  have hbvar : ¬ClockPairFixed lb := by
    intro hfB
    have hfA : ¬ClockPairFixed la := fun ha => hfix ⟨ha,hfB⟩
    have rB := hfixB.mp hfB
    have hBzero : (relativeClock lb 3).trace = 0 := by
      rw [hB3]
      rcases rB with h | h <;> norm_num [h]
    have hn : ∀ z : ℂ, relativeClock lb 3 ≠ z • (1 : QMat) := by
      intro z hz
      have hs := (clock_diagonal_frame_scalar_iff _ (huniB 3) (hdetB 3)).mp ⟨z,hz⟩
      rw [hBzero] at hs
      norm_num at hs
    have ht := clock_matched_trace_square _ _ (huniA 3) (huniB 3)
      (hdetA 3) (hdetB 3) (hLock 3 hn)
    rw [hBzero,hA3] at ht
    have h : (2 * ra * (2 - ra)) ^ 2 = (0 : ℝ)^2 := by exact_mod_cast ht
    apply hfA
    apply hfixA.mpr
    have h' : 2 * ra * (2 - ra) = 0 := eq_zero_of_pow_eq_zero (by simpa only [zero_pow (by decide : 2 ≠ 0)] using h)
    have he : ra * (2 - ra) = 0 := by nlinarith [h']
    exact (mul_eq_zero.mp he).imp id (fun h => (sub_eq_zero.mp h).symm)
  have hlock2 := hLock 2 (hn2 hbvar)
  have hm2 := clock_matched_trace_square _ _ (huniA 2) (huniB 2)
    (hdetA 2) (hdetB 2) hlock2
  have havar : ¬ClockPairFixed la := by
    intro hfA
    have hA : (relativeClock la 2).trace ^ 2 = 4 := by
      rw [hA2]
      rcases hfixA.mp hfA with h | h <;> norm_num [h]
    have hB := (clock_diagonal_frame_scalar_iff _ (huniB 2) (hdetB 2)).mpr (hm2.symm.trans hA)
    obtain ⟨z,hz⟩ := hB
    exact hn2 hbvar z hz
  by_cases hv2 : (relativeClock lb 2).trace = 0
  · have hVA : (relativeClock la 2).trace = 0 := by
      rw [hv2,zero_pow (by decide : 2 ≠ 0)] at hm2
      exact eq_zero_of_pow_eq_zero hm2
    have hqa : a ^ 2 = 1 := by
      rw [hA2] at hVA
      rw [hra]
      linear_combination -hVA / 2
    have hqb : b ^ 2 = 1 := by
      rw [hB2] at hv2
      rw [hrb]
      linear_combination -hv2 / 2
    obtain ⟨s,P,hs,hP,hP'⟩ := clock_trace_one_choice A
      (fun i => (ha i).1) (fun i => (ha i).2) hAT hA1' hqa
    obtain ⟨t,Q,ht,hQ,hQ'⟩ := clock_trace_one_choice C
      (fun i => (hb i).1) (fun i => (hb i).2) hBT hB1' hqb
    have hsx : star (s*x) * (s*x) = 1 := by
      rw [star_mul]
      calc
        _ = (star s * s) * (star x * x) := by ring
        _ = 1 := by rw [hs,hx,one_mul]
    have hty : star (t*y) * (t*y) = 1 := by
      rw [star_mul]
      calc
        _ = (star t * t) * (star y * y) := by ring
        _ = 1 := by rw [ht,hy,one_mul]
    apply clock_general_canonical_rank ctx U hU P Q hP hQ (s*x) (t*y) hsx hty _ _ hComm hTrace
    · intro i
      simpa only [A, la, Matrix.mul_smul,Matrix.smul_mul,smul_smul] using hP' i
    · intro i
      simpa only [C, lb, Matrix.mul_smul,Matrix.smul_mul,smul_smul] using hQ' i
  · apply clock_varying_power_rank ctx U hU 2 hv2 _ hlock2 hLock hComm hTrace
    left
    have hfv : ¬ClockPairFixed A := fun h => havar
      ((clock_phase_fixed la x (right_ne_zero_of_mul_eq_one hx)).mp h)
    have hp := clock_trace_zero_power_two_vary A (fun i => (ha i).1) (fun i => (ha i).2)
      hAT hA1' hfv
    refine ⟨?_,?_⟩
    · intro h
      apply hp.1
      simp [A,la,smul_pow,Matrix.trace_smul,h]
    · intro h
      apply hp.2
      change Commute ((x • la 0)^2) ((x • la 1)^2)
      simpa only [Commute,SemiconjBy,smul_pow,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
        using congrArg (fun M : QMat => (x^2*x^2) • M) h.eq

/-- In the strict IG setting, every admitted full Site B control is
mediator-monomial on every finite nonempty bus. -/
theorem ctx_IG_full_siteB_monomial
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Qubit × B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Qubit × B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ∀ k i j : Qubit × B, i ≠ j → V i k = 0 ∨ V j k = 0 := by
  obtain ⟨V,U,hV,hU,hg',h | ⟨_,hxV,hyV,⟨u,hu,huU⟩,hComm,hLock⟩⟩ :=
    ctx_IG_full_siteB_monomial_or_clock_locked ctx H hH hd hk hFull hr x y hx hy he g hg
  · exact ⟨V,U,hV,hU,hg',h⟩
  have ht := ctx_IG_mixed_edge_crossSkew_trace_zero ctx H hk x y hx hy he V U (hg' ▸ hg)
    (hU x).1 u huU (right_ne_zero_of_mul_eq_one hu) ((hxV x).mpr (Or.inl rfl))
    ((hyV x).mpr (Or.inl rfl)) (fun k => (hxV k).mp)
  have h6 := clock_varying_pair_rank_return ctx (U x) (hU x).1 hLock hComm ht
  omega

/-- Exchanging matter sites gives the all-bus strict GI monomiality theorem. -/
theorem ctx_GI_full_siteA_monomial
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Qubit × B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Qubit × B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      g = ((1 : QMat) ⊗ₖ V) * diagControlledA U ∧
      ∀ k i j : Qubit × B, i ≠ j → V i k = 0 ∨ V j k = 0 := by
  obtain ⟨V,U,hV,hU,hg',h | ⟨_,hxV,hyV,⟨u,hu,huU⟩,hComm,hLock⟩⟩ :=
    ctx_GI_full_siteA_monomial_or_clock_locked ctx H hH hd hk hFull hr x y hx hy he g hg
  · exact ⟨V,U,hV,hU,hg',h⟩
  have hmem := localLiftB_mem_swap ctx g hg
  have ht := ctx_IG_mixed_edge_crossSkew_trace_zero ctx.swap H
    (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) x y hx hy he V U
    (hg' ▸ hmem) (hU x).1 u huU (right_ne_zero_of_mul_eq_one hu) ((hxV x).mpr (Or.inl rfl))
    ((hyV x).mpr (Or.inl rfl)) (fun k => (hxV k).mp)
  have h6 := clock_varying_pair_rank_return ctx.swap (U x) (hU x).1 hLock hComm ht
  omega

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll
