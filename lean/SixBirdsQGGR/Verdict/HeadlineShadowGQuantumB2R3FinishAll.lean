import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll

/-! # Rank-three split crossings

The strict matter comparison on a mediator matrix unit is a scalar
multiple of a Hermitian matrix. A single overlap between orthogonal
supports therefore contributes zero, even if the two mediator supports
intersect. The proofs below use this comparison before counting neighbors.

Exterior paired-B routing has a separate eight-label control with the
same source. Use signed B pairs (0,1), (2,3), (4,5), (6,7) for
the prefix, and A pairs (0,2), (3,5), (4,6), (7,1) with first-input
output colors 0, 1, 0, 1. The append passes all three comparisons.
The two partners of the first old tile lie in different old tiles.
Only two input columns have its new four-label support, whereas a
Type 4 table requires four. The adjoint of the reverse product has
a one-way matter response, so strict admission excludes this control.


Replaying the eight-label example with a relabeling of the A output
labels gives a limit on the three short group tests. Use the permutation
(0,3,2,1,4,7,6,5) on the output rows. Both matter comparisons of each
of W g, g W g, and Wᴴ g W then vanish. The forward response of
g W g² on E_(0,3) is -1/2 at (00,11) with zero reverse entry.
The split routes therefore require further group information in
general. An independent six-label control with an A tile (0,1) and
B tiles (2,3), (4,5), crossed in A by (0,2), (1,4), (3,5), has only
input 0 in common at outputs 0 and 1. Its adjoint response there is
a rank-two matrix with entries 1/4 at (00,10) and (01,11).

-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll

open HeadlineShadowGQFTExclusion HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3Uncond HeadlineShadowGQuantumB2R3Master
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open private forward_readout adjoint_readout columnBlock_eq_zero_of_entries
  siteA_split_selected_entry pair_leg_coisometries finrank_of_equatorial_slice t4_saturated_rows
  component_incident tile_contains_frame_pair forward_pinch_of_orthogonal_incident_B
  columnBlock_product pair_word_row_selectors
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master

open private columnBlock_adjoint phase_nonzero
  colorFrame colorFrame_compression pairRayEmbedding_mul pairRayEmbedding_isometry siteA_boundary_nonzero scaled_coisometry
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

private theorem matrix_eq_zero_of_square_zero_of_smul_hermitian
    (T C : CMatrix Path Path) (z : ℂ) (hC : C.IsHermitian)
    (hT : T = z • C) (hTT : T * T = 0) : T = 0 := by
  by_cases hz : z = 0
  · simp [hT,hz]
  have hCC : C * C = 0 := by
    rw [hT,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hTT
    exact (smul_eq_zero.mp hTT).resolve_left (mul_ne_zero hz hz)
  have hcc : Cᴴ * C = 0 := by rw [hC.eq,hCC]
  have hzero := Matrix.conjTranspose_mul_self_eq_zero.mp hcc
  simp [hT,hzero]

omit [Nonempty B] in
private theorem sole_overlap_response (ω : CMatrix Path Path)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u v k : Qubit × B)
    (hAway : ∀ l ≠ k, columnBlock V l u = 0 ∨ columnBlock V l v = 0)
    (hOrth : (columnBlock V k v)ᴴ * columnBlock V k u = 0)
    (C : CMatrix Path Path) (z : ℂ) (hC : C.IsHermitian)
    (hCoeff : partialTraceRight (V * (ω ⊗ₖ Matrix.single u v 1) * Vᴴ) = z • C) :
    partialTraceRight (V * (ω ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0 := by
  let A := columnBlock V k u
  let D := columnBlock V k v
  have hTerm : partialTraceRight (V * (ω ⊗ₖ Matrix.single u v 1) * Vᴴ) = A * ω * Dᴴ := by
    rw [forward_readout,Finset.sum_eq_single k]
    · intro l _ hl
      rcases hAway l hl with he | he <;> simp [he]
    · simp
  rw [hTerm] at hCoeff ⊢
  apply matrix_eq_zero_of_square_zero_of_smul_hermitian _ _ _ hC hCoeff
  calc
    (A * ω * Dᴴ) * (A * ω * Dᴴ) = (A * ω) * (Dᴴ * A) * ω * Dᴴ := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by simp [A,D,hOrth]

/-- If both support degrees are at most two, a nonzero strict matter response
requires both outputs to be shared by the same pair of inputs. Orthogonality
of the two contributors kills the comparison when there is one shared output. -/
theorem r3_3B3_pinch_of_two_slot_support (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (hColumns : ∀ u, ∃ k l, ∀ m, columnBlock V m u ≠ 0 → m = k ∨ m = l)
    (hRows : ∀ k, ∃ u v, ∀ t, columnBlock V k t ≠ 0 → t = u ∨ t = v)
    (hOrth : ∀ k u v, u ≠ v → (columnBlock V k v)ᴴ * columnBlock V k u = 0) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  apply (r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hCard V hV ?_).1
  intro C hC hCN hCoeff u
  obtain ⟨k,l,hCol⟩ := hColumns u
  by_cases hk : columnBlock V k u = 0
  · refine ⟨u,fun v hv _ => ?_⟩
    have hz := sole_overlap_response ctx.ω.matrix V u v l
      (fun m hm => Or.inl (by
        by_contra h
        exact (hCol m h).elim (fun he => h (he.symm ▸ hk)) hm))
      (hOrth l u v hv.symm) C (H v u) hC (hCoeff u v hv.symm)
    rw [hCoeff u v hv.symm] at hz
    exact (smul_eq_zero.mp hz).resolve_right hCN
  · obtain ⟨x,y,hRow⟩ := hRows k
    have hs : ∃ t, ∀ v, v ≠ u → v ≠ t → columnBlock V k v = 0 := by
      rcases hRow u hk with h | h
      · exact ⟨y,fun v hv hy => by
          by_contra hn
          exact (hRow v hn).elim (fun he => hv (he.trans h.symm)) hy⟩
      · exact ⟨x,fun v hv hx => by
          by_contra hn
          exact (hRow v hn).elim hx (fun he => hv (he.trans h.symm))⟩
    obtain ⟨t,ht⟩ := hs
    refine ⟨t,fun v hv hv' => ?_⟩
    have hz := sole_overlap_response ctx.ω.matrix V u v l
      (fun m hm => by
        by_cases h : columnBlock V m u = 0
        · exact Or.inl h
        · rcases hCol m h with he | he
          · exact Or.inr (he.symm ▸ ht v hv hv')
          · exact (hm he).elim)
      (hOrth l u v hv.symm) C (H v u) hC (hCoeff u v hv.symm)
    rw [hCoeff u v hv.symm] at hz
    exact (smul_eq_zero.mp hz).resolve_right hCN

/-- The same support count applies to the adjoint using orthogonality
of the row spaces at the distinct outputs of each input. -/
theorem r3_3B3_adjoint_pinch_of_two_slot_support (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (hColumns : ∀ u, ∃ k l, ∀ m, columnBlock V m u ≠ 0 → m = k ∨ m = l)
    (hRows : ∀ k, ∃ u v, ∀ t, columnBlock V k t ≠ 0 → t = u ∨ t = v)
    (hOrth : ∀ u k l, k ≠ l → columnBlock V l u * (columnBlock V k u)ᴴ = 0) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0 := by
  have hBlock (k u : Qubit × B) : columnBlock Vᴴ k u ≠ 0 ↔ columnBlock V u k ≠ 0 := by
    rw [columnBlock_adjoint]
    simp
  intro i j hij
  have h := r3_3B3_pinch_of_two_slot_support ctx H hH hDiag hNe hKern c₀ hCard
    Vᴴ (ctx.hG_adj _ hV)
    (fun u => by simpa only [hBlock] using hRows u)
    (fun k => by simpa only [hBlock] using hColumns k)
    (by
      intro k u v huv
      simpa only [columnBlock_adjoint,Matrix.conjTranspose_conjTranspose] using hOrth k u v huv) i j hij
  simpa only [Matrix.conjTranspose_conjTranspose] using h

private structure SplitPacket
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (m : Qubit × B) where
  partner : Qubit × B
  different : partner ≠ m
  color : Qubit
  target : Qubit → Qubit × B
  distinct : Function.Injective target
  leftPhase : Qubit → ℂ
  rightPhase : Qubit → ℂ
  leftUnit : ∀ d, leftPhase d * star (leftPhase d) = 1
  rightUnit : ∀ d, rightPhase d * star (rightPhase d) = 1
  opposite : star (rightPhase 1) * leftPhase 1 = -(star (rightPhase 0) * leftPhase 0)
  leftColumn : ∀ a k d, g (a,k) (d,m) =
    if a = color ∧ k = target d then leftPhase d else 0
  rightColumn : ∀ a k d, g (a,k) (d,partner) =
    if a = 1-color ∧ k = target d then rightPhase d else 0
  row : ∀ d, Is3B3ASplitOutput g (target d) m partner color d (leftPhase d) (rightPhase d)

omit [Nonempty B] in
private theorem split_packet
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S) (m : Qubit × B) (hm : m ∈ S) :
    Nonempty (SplitPacket g m) := by
  obtain ⟨j,c,n₀,n₁,φ₀,φ₁,ψ₀,ψ₁,hjm,_,hn,hφ₀,hφ₁,hψ₀,hψ₁,hOpp,h₀,h₁,h'₀,h'₁⟩ :=
    hS.2 m hm
  let n (d : Qubit) := if d = 0 then n₀ else n₁
  let φ (d : Qubit) := if d = 0 then φ₀ else φ₁
  let ψ (d : Qubit) := if d = 0 then ψ₀ else ψ₁
  have hni : Function.Injective n := by
    intro d d' he
    fin_cases d <;> fin_cases d' <;> simp_all [n,hn.symm]
  have hd (a : Qubit) : a = 1-c ↔ a ≠ c := by fin_cases a <;> fin_cases c <;> decide
  have hSat := (r3_3B2_g_row_sat g hgr S hS).2 m hm j c n₀ n₁ φ₀ φ₁ ψ₀ ψ₁
    hjm hn hφ₀ hφ₁ hψ₀ hψ₁ h₀ h₁ h'₀ h'₁
  refine ⟨⟨j,hjm,c,n,hni,φ,ψ,?_,?_,?_,?_,?_,?_⟩⟩
  · intro d
    fin_cases d <;> simpa [φ]
  · intro d
    fin_cases d <;> simpa [ψ]
  · simpa [φ,ψ] using hOpp
  · intro a k d
    fin_cases d
    · simpa [φ,n] using h₀ a k
    · simpa [φ,n] using h₁ a k
  · intro a k d
    fin_cases d
    · simpa [ψ,n] using h'₀ a k
    · simpa [ψ,n] using h'₁ a k
  · intro d a x r
    by_cases hr : r = m
    · subst r
      fin_cases d <;> fin_cases x <;> simp [n,φ,ψ,h₀,h₁,hn,hn.symm,hjm.symm]
    · by_cases hr' : r = j
      · subst r
        fin_cases d <;> fin_cases x <;> simp [n,φ,ψ,h'₀,h'₁,hd,hn,hn.symm,hjm]
      · have hDest : n d = n₀ ∨ n d = n₁ := by fin_cases d <;> simp [n]
        rw [hSat a x (n d) r hDest hr hr']
        simp [hr,hr']

omit [Fintype B] [Nonempty B] in
private theorem SplitPacket.shares_target
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} {m : Qubit × B}
    (P : SplitPacket g m) :
    ∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',P.partner) ≠ 0 := by
  exact ⟨P.target 0,P.color,1-P.color,0,0,
    by simpa [P.leftColumn] using phase_nonzero (P.leftUnit 0),
    by simpa [P.rightColumn] using phase_nonzero (P.rightUnit 0)⟩

omit [Fintype B] [Nonempty B] in
private theorem packet_partner_outside
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u : Qubit × B)
    (hExterior : ∀ m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock W m u = 0 ∨ columnBlock W j u = 0)
    (m : Qubit × B) (P : SplitPacket g m) (hHit : columnBlock W m u ≠ 0) :
    ∀ a b p, W ((a,b),P.partner) (p,u) = 0 := by
  have hz := (hExterior m P.partner P.different.symm P.shares_target).resolve_left hHit
  intro a b p
  exact congrFun (congrFun hz (a,b)) p

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem pair_leg_nonzero
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (L : CMatrix Qubit Path)
    (hL : L * Lᴴ = 1) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (m u : Qubit × B) (h : ∀ a b p, W ((a,b),m) (p,u) = U a 0 * L b p) :
    columnBlock W m u ≠ 0 := by
  have he : columnBlock W m u = pairRayEmbedding U 0 * L :=
    Matrix.ext fun ⟨a,b⟩ p => (h a b p).trans (pairRayEmbedding_mul U 0 L a b p).symm
  intro hz
  have hE := congrArg (fun K : CMatrix Path Path => K * Lᴴ) (he.symm.trans hz)
  change (pairRayEmbedding U 0 * L) * Lᴴ = 0 * Lᴴ at hE
  rw [Matrix.mul_assoc,hL,Matrix.mul_one,Matrix.zero_mul] at hE
  have hI := pairRayEmbedding_isometry U 0 hU
  rw [hE,Matrix.mul_zero] at hI
  exact zero_ne_one hI

omit [Nonempty B] in
private theorem selected_pair_source
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWr : W * Wᴴ = 1)
    (u v m : Qubit × B) (hvu : v ≠ u)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1) (hZ : IsZNorm2 U)
    (L : CMatrix Qubit Path) (hL : L * Lᴴ = 1) (z : ℂ) (hz : z * star z = 1)
    (hu : ∀ a b p, W ((a,b),m) (p,u) = U a 0 * L b p)
    (hv : ∀ a b p, W ((a,b),m) (p,v) = z * (U a 1 * (J * L) b p)) :
    ∀ d, ∃ (t : Qubit × B) (K : CMatrix Qubit Path), K * Kᴴ = 1 ∧
      ∀ b p s, W ((d,b),m) (p,s) = if s = t then K b p else 0 := by
  intro d
  have hSat (s : Qubit × B) (hsu : s ≠ u) (hsv : s ≠ v) (b : Qubit) (p : Path) :
      W ((d,b),m) (p,s) = 0 :=
    r3_3B3_T2A_row_sat W hWr u v m hvu U J (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ)
      L hL z hz hu hv d b p s hsu hsv
  have hPhase (e : Qubit) (he : U (1-d) e = 0) : U d e * star (U d e) = 1 := by
    have hn := congrFun (congrFun hU e) e
    fin_cases d
    · have hz : U 1 e = 0 := he
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hz,mul_comm] using hn
    · have hz : U 0 e = 0 := he
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hz,mul_comm] using hn
  have hd : (U d 0 = 0 ∧ U (1-d) 1 = 0) ∨ (U d 1 = 0 ∧ U (1-d) 0 = 0) := by
    rcases hZ with he | he <;> fin_cases d
    · exact Or.inl ⟨he.1,he.2⟩
    · exact Or.inr ⟨he.2,he.1⟩
    · exact Or.inr ⟨he.1,he.2⟩
    · exact Or.inl ⟨he.2,he.1⟩
  rcases hd with ⟨hd,he⟩ | ⟨hd,he⟩
  · have hJL : J * L * (J * L)ᴴ = 1 := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc L Lᴴ,
        hL,Matrix.one_mul,mul_eq_one_comm.mp hJ]
    have hp : (z * U d 1) * star (z * U d 1) = 1 := by
      rw [star_mul,show (z * U d 1) * (star (U d 1) * star z) =
        (z * star z) * (U d 1 * star (U d 1)) by ring,hz,hPhase 1 he,one_mul]
    refine ⟨v,(z * U d 1) • (J * L),scaled_coisometry _ hJL _ hp,fun b p s => ?_⟩
    by_cases hs : s = v
    · subst s
      simp [hv,Matrix.smul_apply,mul_assoc]
    · by_cases hsu : s = u
      · subst s
        simp [hu,hd,hs]
      · rw [hSat s hsu hs b p,if_neg hs]
  · refine ⟨u,U d 0 • L,scaled_coisometry _ hL _ (hPhase 0 he),fun b p s => ?_⟩
    by_cases hs : s = u
    · subst s
      simp [hu,Matrix.smul_apply]
    · by_cases hsv : s = v
      · subst s
        simp [hv,hd,hs]
      · rw [hSat s hs hsv b p,if_neg hs]

private theorem exterior_pair_frame
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G) (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (u : Qubit × B)
    (hExterior : ∀ m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0)
    (m : Qubit × B) (P : SplitPacket g m)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (L : CMatrix Qubit Path)
    (hL : L * Lᴴ = 1) (h : ∀ a b p, localCircuit w ((a,b),m) (p,u) = U a 0 * L b p) :
    IsZNorm2 U :=
  r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEq
    w hMem hPair g hg S hS u m P.partner P.color P.target
    (fun he => zero_ne_one (P.distinct he)) P.leftPhase P.rightPhase
    (fun d => phase_nonzero (P.leftUnit d)) P.row U hU L hL h
    (packet_partner_outside (localCircuit w) g u hExterior m P (pair_leg_nonzero U hU L hL _ m u h))

private theorem pair_frame_column_color (U : CMatrix Qubit Qubit) (hZ : IsZNorm2 U) :
    ∃ d, ∀ a, U a 0 = if a = d then U d 0 else 0 := by
  rcases hZ with h | h
  · exact ⟨1,fun a => by fin_cases a <;> simp [h.1]⟩
  · exact ⟨0,fun a => by fin_cases a <;> simp [h.2]⟩

omit [Nonempty B] in
private theorem exterior_column_entry
    (w : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u m : Qubit × B) (P : SplitPacket g m)
    (U : CMatrix Qubit Qubit) (L : CMatrix Qubit Path)
    (hOld : ∀ a b p, localCircuit w ((a,b),m) (p,u) = U a 0 * L b p)
    (hOther : ∀ a b p, localCircuit w ((a,b),P.partner) (p,u) = 0) (d : Qubit) :
    columnBlock (localLiftA g * localCircuit w) (P.target d) u =
      (P.leftPhase d * U d 0) • (pairRayEmbedding (colorFrame P.color) 0 * L) := by
  ext ⟨a,b⟩ p
  change (localLiftA g * localCircuit w) ((a,b),P.target d) (p,u) = _
  rw [siteA_split_selected_entry _ g (P.target d) m P.partner P.color d
    (P.leftPhase d) (P.rightPhase d) (P.row d)]
  by_cases ha : a = P.color <;>
    simp [ha,hOld,hOther,colorFrame,pairRayEmbedding_mul,Matrix.smul_apply,mul_assoc]

omit [Nonempty B] in
private theorem exterior_column_support
    (w : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u m l : Qubit × B) (P : SplitPacket g m) (Q : SplitPacket g l)
    (U : CMatrix Qubit Qubit) (L K : CMatrix Qubit Path)
    (hOld : ∀ a b k p, localCircuit w ((a,b),k) (p,u) = if k = m then U a 0 * L b p
      else if k = l then U a 0 * K b p else 0)
    (d : Qubit) (hd : ∀ a, U a 0 = if a = d then U d 0 else 0) :
    ∀ k, columnBlock (localLiftA g * localCircuit w) k u ≠ 0 →
      k = P.target d ∨ k = Q.target d := by
  intro k hk
  by_contra! hz
  apply hk
  apply columnBlock_eq_zero_of_entries
  rintro ⟨a,b⟩ p
  by_contra he
  obtain ⟨x,j,hG,hW⟩ := siteA_boundary_nonzero g (localCircuit w) he
  have hx : x = d := by
    by_contra hn
    exact hW (by simp [hOld,hd x,hn])
  subst x
  by_cases hjm : j = m
  · subst j
    exact hG (by simp [P.leftColumn,hz.1])
  · by_cases hjl : j = l
    · subst j
      exact hG (by simp [Q.leftColumn,hz.2])
    · exact hW (by simp [hOld,hjm,hjl])

private theorem split_old_row_selects_source
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hA : ∀ u, Is3B3PairFixedA ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (hExterior : ∀ u m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0)
    (m : Qubit × B) (P : SplitPacket g m) (d : Qubit) :
    ∃ (t : Qubit × B) (K : CMatrix Qubit Path), K * Kᴴ = 1 ∧
      ∀ b p s, localCircuit w ((d,b),m) (p,s) = if s = t then K b p else 0 := by
  have hPair : Is3B3PairWord ctx w := fun t => Or.inr (Or.inl (hA t))
  have hWr := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  obtain ⟨u,a,b,p,h⟩ : ∃ u a b p, localCircuit w ((a,b),m) (p,u) ≠ 0 := by
    by_contra! hz
    have h := congrFun (congrFun hWr ((0,0),m)) ((0,0),m)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hz] at h
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hA u
  have hReach : m = m₀ ∨ m = m₁ := by
    by_contra! hn
    exact h (by simp [hu,hn.1,hn.2])
  obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  rcases hReach with h | h
  · subst m
    have hOld (a b : Qubit) (p : Path) : localCircuit w ((a,b),m₀) (p,u) = U a 0 * L₀ b p :=
      by simpa only [if_pos rfl] using hu a b m₀ p
    have hZ := exterior_pair_frame ctx H hH hDiag hNe hKern c₀ hCard hEq
      w hMem hPair g hg S hS u (hExterior u) m₀ P U hU L₀ hL₀ hOld
    exact selected_pair_source _ hWr u v m₀ hvu U J hU hJ hZ L₀ hL₀ 1 (by simp)
      hOld (fun a b p => by simp [hv]) d
  · subst m
    have hOld (a b : Qubit) (p : Path) : localCircuit w ((a,b),m₁) (p,u) = U a 0 * L₁ b p :=
      by simp [hu,hm.symm]
    have hZ := exterior_pair_frame ctx H hH hDiag hNe hKern c₀ hCard hEq
      w hMem hPair g hg S hS u (hExterior u) m₁ P U hU L₁ hL₁ hOld
    exact selected_pair_source _ hWr u v m₁ hvu U J hU hJ hZ L₁ hL₁ (-1) (by simp)
      hOld (fun a b p => by simp [hv,hm.symm]) d

private theorem exterior_pair_column_slots
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G) (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (u : Qubit × B)
    (hExterior : ∀ m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0)
    (hA : Is3B3PairFixedA ctx w u)
    (hSplit : ∀ k, columnBlock (localCircuit w) k u ≠ 0 → k ∈ S) :
    let V := localLiftA g * localCircuit w
    (∃ k l, ∀ m, columnBlock V m u ≠ 0 → m = k ∨ m = l) ∧
    (∀ k l, k ≠ l → columnBlock V l u * (columnBlock V k u)ᴴ = 0) := by
  let W := localCircuit w
  let V := localLiftA g * W
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hA
  obtain ⟨hL₀,hL₁,hCross,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hOld₀ (a b : Qubit) (p : Path) : W ((a,b),m₀) (p,u) = U a 0 * L₀ b p :=
    by simp [W,hu]
  have hOld₁ (a b : Qubit) (p : Path) : W ((a,b),m₁) (p,u) = U a 0 * L₁ b p :=
    by simp [W,hu,hm.symm]
  have hHit₀ := pair_leg_nonzero U hU L₀ hL₀ W m₀ u hOld₀
  have hHit₁ := pair_leg_nonzero U hU L₁ hL₁ W m₁ u hOld₁
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨P⟩ := split_packet g hGr S hS m₀ (hSplit _ hHit₀)
  obtain ⟨Q⟩ := split_packet g hGr S hS m₁ (hSplit _ hHit₁)
  have hZ := exterior_pair_frame ctx H hH hDiag hNe hKern c₀ hCard hEq
    w hMem hPair g hg S hS u hExterior m₀ P U hU L₀ hL₀ hOld₀
  obtain ⟨d,hd⟩ := pair_frame_column_color U hZ
  have hSupp := exterior_column_support w g u m₀ m₁ P Q U L₀ L₁ hu d hd
  refine ⟨⟨P.target d,Q.target d,hSupp⟩,?_⟩
  have hb₀ := exterior_column_entry w g u m₀ P U L₀ hOld₀
    (packet_partner_outside W g u hExterior m₀ P hHit₀) d
  have hb₁ := exterior_column_entry w g u m₁ Q U L₁ hOld₁
    (packet_partner_outside W g u hExterior m₁ Q hHit₁) d
  have hCross' : L₁ * L₀ᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hCross
  intro k l hkl
  by_cases hk : columnBlock V k u = 0
  · rw [hk,Matrix.conjTranspose_zero,Matrix.mul_zero]
  by_cases hl : columnBlock V l u = 0
  · rw [hl,Matrix.zero_mul]
  rcases hSupp k hk with rfl | rfl <;> rcases hSupp l hl with he | he
  · exact (hkl he.symm).elim
  · rw [he,hb₀,hb₁]
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,
      ← Matrix.mul_assoc L₁ L₀ᴴ,hCross',Matrix.zero_mul,Matrix.mul_zero,smul_zero,Matrix.mul_assoc]
  · rw [he,hb₀,hb₁]
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,
      ← Matrix.mul_assoc L₀ L₁ᴴ,hCross,Matrix.zero_mul,Matrix.mul_zero,smul_zero,Matrix.mul_assoc]
  · exact (hkl he.symm).elim

/-- For an all-paired-A prefix whose reached rows all split to exterior
partners, each output color comes from a single input. The computational
frames and the two complementary path spaces give pinching in both directions. -/
theorem r3_3B3_siteA_pinching_of_pairedA_exterior
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hA : ∀ u, Is3B3PairFixedA ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S) (hSplit : ∀ k, k ∈ S)
    (hExterior : ∀ u m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0) :
    let V := localLiftA g * localCircuit w
    (∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) ∧
    (∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hPair : Is3B3PairWord ctx w := fun t => Or.inr (Or.inl (hA t))
  have hV := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hColor (n : Qubit × B) (a : Qubit) :
      ∃ t, ∀ s ≠ t, ∀ b p, V ((a,b),n) (p,s) = 0 := by
    obtain ⟨m,d',h⟩ : ∃ (m : Qubit × B) (d' : Qubit), g (0,n) (d',m) ≠ 0 := by
      by_contra! hz
      have he := congrFun (congrFun hGr (0,n)) (0,n)
      have hzero (p : Qubit × (Qubit × B)) : g (0,n) p = 0 := hz p.2 p.1
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hzero] at he
    obtain ⟨P⟩ := split_packet g hGr S hS m (hSplit m)
    have hn : n = P.target d' := by
      by_contra he
      exact h (by simp [P.leftColumn,he])
    subst n
    obtain ⟨Q⟩ := split_packet g hGr S hS P.partner (hSplit P.partner)
    have hRow (s : Qubit × B) (b : Qubit) (p : Path) :
        V ((a,b),P.target d') (p,s) =
          if a = P.color then P.leftPhase d' * W ((d',b),m) (p,s)
          else P.rightPhase d' * W ((d',b),P.partner) (p,s) :=
      siteA_split_selected_entry W g (P.target d') m P.partner P.color d'
        (P.leftPhase d') (P.rightPhase d') (P.row d') a b s p
    by_cases ha : a = P.color
    · obtain ⟨t,K,_,ht⟩ := split_old_row_selects_source ctx H hH hDiag hNe hKern c₀ hCard hEq
        w hMem hA g hg S hS hExterior m P d'
      refine ⟨t,fun s hs b p => ?_⟩
      have hz : W ((d',b),m) (p,s) = 0 := (ht b p s).trans (if_neg hs)
      rw [hRow,if_pos ha,hz,mul_zero]
    · obtain ⟨t,K,_,ht⟩ := split_old_row_selects_source ctx H hH hDiag hNe hKern c₀ hCard hEq
        w hMem hA g hg S hS hExterior P.partner Q d'
      refine ⟨t,fun s hs b p => ?_⟩
      have hz : W ((d',b),P.partner) (p,s) = 0 := (ht b p s).trans (if_neg hs)
      rw [hRow,if_neg ha,hz,mul_zero]
  have hRows (n : Qubit × B) : ∃ u v, ∀ t, columnBlock V n t ≠ 0 → t = u ∨ t = v := by
    obtain ⟨u,hu⟩ := hColor n 0
    obtain ⟨v,hv⟩ := hColor n 1
    refine ⟨u,v,fun t ht => ?_⟩
    by_contra! h
    apply ht
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a,b⟩ p
    fin_cases a
    · exact hu t h.1 b p
    · exact hv t h.2 b p
  have hOrth (k u v : Qubit × B) (huv : u ≠ v) :
      (columnBlock V k v)ᴴ * columnBlock V k u = 0 := by
    ext p q
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    obtain ⟨t,ht⟩ := hColor k a
    by_cases hu : u = t
    · have hv : v ≠ t := fun he => huv (hu.trans he.symm)
      simp [Matrix.conjTranspose_apply,columnBlock,ht v hv]
    · simp [Matrix.conjTranspose_apply,columnBlock,ht u hu]
  have hColumns (u : Qubit × B) := exterior_pair_column_slots ctx H hH hDiag hNe hKern
    c₀ hCard hEq w hMem hPair g hg S hS u (hExterior u) (hA u) (fun k _ => hSplit k)
  exact ⟨r3_3B3_pinch_of_two_slot_support ctx H hH hDiag hNe hKern c₀ hCard
      V hV (fun u => (hColumns u).1) hRows hOrth,
    r3_3B3_adjoint_pinch_of_two_slot_support ctx H hH hDiag hNe hKern c₀ hCard
      V hV (fun u => (hColumns u).1) hRows (fun u => (hColumns u).2)⟩

/-- The embedding of the B path at a fixed computational A color. -/
abbrev computationalRay (c : Qubit) : CMatrix Path Qubit :=
  pairRayEmbedding (1 : CMatrix Qubit Qubit) c

private theorem computationalRay_cross (c d : Qubit) (h : c ≠ d) :
    (computationalRay c)ᴴ * computationalRay d = 0 := by
  ext b b'
  simp [computationalRay,pairRayEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.one_apply,h.symm]

private theorem computationalRay_isometry (c : Qubit) :
    (computationalRay c)ᴴ * computationalRay c = 1 :=
  pairRayEmbedding_isometry 1 c (by simp)

private theorem computationalRay_offdiag_nonzero
    (ctx : QuantumContext B)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c d : Qubit) (hcd : c ≠ d) :
    (computationalRay c)ᴴ * ctx.ω.matrix * computationalRay d ≠ 0 := by
  intro hz
  have hentry (b b' : Qubit) : ctx.ω.matrix (c,b) (d,b') = 0 := by
    have he := congrFun (congrFun hz b) b'
    fin_cases c <;> fin_cases d <;> fin_cases b <;> fin_cases b' <;>
      simpa [computationalRay,pairRayEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply] using he
  have hm : Matrix.single c d (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    apply (hSlice _).mpr
    fin_cases c <;> fin_cases d <;> simp_all
  obtain ⟨Y,hY⟩ := hm
  change sliceA_r3 ctx.ω.matrix Y = Matrix.single c d 1 at hY
  have he := congrFun (congrFun hY c) d
  simp [sliceA_r3,hentry] at he

omit [Nonempty B] in
private theorem forward_comparison_at_opposite_colors
    (ω : CMatrix Path Path)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u t n₀ n₁ : Qubit × B)
    (c₀ c₁ : Qubit) (hc : c₀ ≠ c₁)
    (L₀ L₁ M : CMatrix Qubit Path)
    (hu₀ : columnBlock V n₀ u = computationalRay c₀ * L₀)
    (hu₁ : columnBlock V n₁ u = computationalRay c₁ * L₁)
    (ht : columnBlock V n₀ t = computationalRay (1-c₀) * M)
    (hOut : ∀ n, n ≠ n₀ → n ≠ n₁ → columnBlock V n u = 0)
    (hF : partialTraceRight (V * (ω ⊗ₖ Matrix.single u t 1) * Vᴴ) = 0) :
    L₀ * ω * Mᴴ = 0 := by
  have h := congrArg (fun X : CMatrix Path Path =>
    (computationalRay c₀)ᴴ * X * computationalRay (1-c₀)) hF
  change (computationalRay c₀)ᴴ *
    partialTraceRight (V * (ω ⊗ₖ Matrix.single u t 1) * Vᴴ) * computationalRay (1-c₀) = _ at h
  rw [forward_readout,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_eq_single n₀] at h
  · rw [hu₀,ht] at h
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (computationalRay c₀)ᴴ (computationalRay c₀),
      ← Matrix.mul_assoc (computationalRay (1-c₀))ᴴ (computationalRay (1-c₀)),
      computationalRay_isometry,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] using h
  · intro n _ hne
    by_cases he : n = n₁
    · subst n
      simp only [hu₁,Matrix.mul_assoc,
        ← Matrix.mul_assoc (computationalRay c₀)ᴴ (computationalRay c₁),
        computationalRay_cross c₀ c₁ hc,Matrix.zero_mul]
    · simp [hOut n hne he]
  · simp

/-- A routed coisometric column must use the same computational color
on both legs. Each opposite-color forward comparison isolates one rival
row. The corresponding adjoint comparison then isolates the source
cross block, regardless of the number or type of rivals. -/
theorem r3_3B3_pairFixedA_routes_common_color
    (ctx : QuantumContext B)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u n₀ n₁ : Qubit × B)
    (c₀ c₁ : Qubit) (L₀ L₁ : CMatrix Qubit Path)
    (hL₁ : L₁ * L₁ᴴ = 1)
    (hD : IsUnit (L₀ * ctx.ω.matrix * L₀ᴴ).det)
    (hu₀ : columnBlock V n₀ u = computationalRay c₀ * L₀)
    (hu₁ : columnBlock V n₁ u = computationalRay c₁ * L₁)
    (hOut : ∀ n, n ≠ n₀ → n ≠ n₁ → columnBlock V n u = 0)
    (hRival : ∀ t ≠ u, ∃ M : CMatrix Qubit Path,
      columnBlock V n₀ t = computationalRay (1-c₀) * M)
    (hFwd : ∀ t ≠ u,
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u t 1) * Vᴴ) = 0)
    (hAdj : partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    c₀ = c₁ := by
  by_contra hc
  have hz : partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * Vᴴᴴ) = 0 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hAdj
  have h := congrArg (fun X : CMatrix Path Path => L₀ * ctx.ω.matrix * X * L₁ᴴ) hz
  change L₀ * ctx.ω.matrix *
    partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * Vᴴᴴ) * L₁ᴴ = _ at h
  rw [adjoint_readout,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_eq_single u] at h
  · let D := L₀ * ctx.ω.matrix * L₀ᴴ
    let R := (computationalRay c₀)ᴴ * ctx.ω.matrix * computationalRay c₁
    have hDR : D * R = 0 := by
      rw [hu₀,hu₁] at h
      simpa only [D,R,Matrix.conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc L₁ L₁ᴴ,hL₁,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] using h
    have hR : R = 0 := by
      have hh := congrArg (fun X : CMatrix Qubit Qubit => D⁻¹ * X) hDR
      change D⁻¹ * (D * R) = D⁻¹ * 0 at hh
      rwa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hD,
        Matrix.one_mul,Matrix.mul_zero] at hh
    exact computationalRay_offdiag_nonzero ctx hSlice c₀ c₁ hc hR
  · intro t _ ht
    obtain ⟨M,hM⟩ := hRival t ht
    have hzero : L₀ * ctx.ω.matrix * Mᴴ = 0 :=
      forward_comparison_at_opposite_colors ctx.ω.matrix V u t n₀ n₁ c₀ c₁ hc
        L₀ L₁ M hu₀ hu₁ hM hOut (hFwd t ht)
    simp only [hM,Matrix.conjTranspose_mul,← Matrix.mul_assoc,hzero,Matrix.zero_mul]
  · simp

private theorem computationalRay_mul_entry (c a b : Qubit)
    (K : CMatrix Qubit Path) (p : Path) :
    (computationalRay c * K) (a,b) p = if a = c then K b p else 0 := by
  rw [pairRayEmbedding_mul]
  simp [Matrix.one_apply,eq_comm]

omit [Nonempty B] in
private theorem split_packet_exclusive_blocks
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (m u : Qubit × B) (P : SplitPacket g m) (d : Qubit)
    (K : CMatrix Qubit Path)
    (hOld : ∀ b p s, W ((d,b),m) (p,s) = if s = u then K b p else 0)
    (hOther : ∀ b p, W ((d,b),P.partner) (p,u) = 0) :
    let V := localLiftA g * W
    columnBlock V (P.target d) u = computationalRay P.color * (P.leftPhase d • K) ∧
    ∀ t ≠ u, ∃ M : CMatrix Qubit Path,
      columnBlock V (P.target d) t = computationalRay (1-P.color) * M := by
  constructor
  · ext ⟨a,b⟩ p
    change (localLiftA g * W) ((a,b),P.target d) (p,u) = _
    rw [siteA_split_selected_entry _ g (P.target d) m P.partner P.color d
      (P.leftPhase d) (P.rightPhase d) (P.row d),computationalRay_mul_entry]
    simp [hOld,hOther,Matrix.smul_apply]
  · intro t ht
    refine ⟨Matrix.of fun b p => P.rightPhase d * W ((d,b),P.partner) (p,t),?_⟩
    ext ⟨a,b⟩ p
    change (localLiftA g * W) ((a,b),P.target d) (p,t) = _
    rw [siteA_split_selected_entry _ g (P.target d) m P.partner P.color d
      (P.leftPhase d) (P.rightPhase d) (P.row d),computationalRay_mul_entry]
    have hc : a = 1-P.color ↔ a ≠ P.color := by
      generalize P.color = c
      fin_cases a <;> fin_cases c <;> decide
    by_cases ha : a = P.color
    · have hh : a ≠ 1-P.color := fun he => (hc.mp he) ha
      rw [if_pos ha,if_neg hh,hOld,if_neg ht,mul_zero]
    · rw [if_neg ha,if_pos (hc.mpr ha)]
      rfl

/-- The all-exterior paired-A branch is closed under the admitted split.
Population pinching makes the old rays computational, the two support
bounds give matter pinching, and the comparisons identify the output
color and new partner. -/
theorem r3_3B3_siteA_step_pairedA_exterior
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hA : ∀ u, Is3B3PairFixedA ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S) (hSplit : ∀ k, k ∈ S)
    (hExterior : ∀ u m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0) :
    ∀ u, Is3B3PairFixedA ctx (w ++ [.siteA g]) u := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hPair : Is3B3PairWord ctx w := fun t => Or.inr (Or.inl (hA t))
  obtain ⟨hFwd,hAdj⟩ := r3_3B3_siteA_pinching_of_pairedA_exterior ctx H hH hDiag hNe hKern
    c₀ hCard hEqA w hMem hA g hg S hS hSplit hExterior
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  intro u
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,hEq,hu,hv⟩ := hA u
  obtain ⟨hL₀,hL₁,hCross,hStack⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hOld₀ (a b : Qubit) (p : Path) : W ((a,b),m₀) (p,u) = U a 0 * L₀ b p :=
    by simp [W,hu]
  have hOld₁ (a b : Qubit) (p : Path) : W ((a,b),m₁) (p,u) = U a 0 * L₁ b p :=
    by simp [W,hu,hm.symm]
  have hHit₀ := pair_leg_nonzero U hU L₀ hL₀ W m₀ u hOld₀
  have hHit₁ := pair_leg_nonzero U hU L₁ hL₁ W m₁ u hOld₁
  obtain ⟨P⟩ := split_packet g hGr S hS m₀ (hSplit m₀)
  obtain ⟨Q⟩ := split_packet g hGr S hS m₁ (hSplit m₁)
  have hOther₀ := packet_partner_outside W g u (hExterior u) m₀ P hHit₀
  have hOther₁ := packet_partner_outside W g u (hExterior u) m₁ Q hHit₁
  have hZ := exterior_pair_frame ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hPair g hg S hS u (hExterior u) m₀ P U hU L₀ hL₀ hOld₀
  obtain ⟨d,A₀,A₁,hA₀,hA₁,hm₀,hm₁⟩ := r3_3B3_pairFixedA_computational_rows ctx w hMem
    u m₀ m₁ v hm hvu U J hU hJ hZ L₀ L₁ hComp hu hv
  have hA₀e : A₀ = U d 0 • L₀ := by
    ext b p
    change A₀ b p = U d 0 * L₀ b p
    exact (by simpa [W] using (hm₀ b p u).symm : A₀ b p = W ((d,b),m₀) (p,u)).trans (hOld₀ d b p)
  have hdu : U d 0 ≠ 0 := by
    intro hz
    have h := hA₀
    rw [hA₀e,hz,zero_smul,Matrix.zero_mul] at h
    exact zero_ne_one h
  have hd : ∀ a, U a 0 = if a = d then U d 0 else 0 := by
    obtain ⟨d', hd'⟩ := pair_frame_column_color U hZ
    have he : d = d' := by
      by_contra he
      exact hdu ((hd' d).trans (if_neg he))
    simpa only [he] using hd'
  have hOut : ∀ n, n ≠ P.target d → n ≠ Q.target d → columnBlock V n u = 0 := by
    intro n hp hq
    by_contra h
    exact (exterior_column_support w g u m₀ m₁ P Q U L₀ L₁ hu d hd n h).elim hp hq
  have hn : P.target d ≠ Q.target d := by
    intro he
    have hw : g (P.color,P.target d) (d,m₀) ≠ 0 := by
      simpa [P.leftColumn] using phase_nonzero (P.leftUnit d)
    have hz : g (Q.color,P.target d) (d,m₁) ≠ 0 := by
      simpa [he,Q.leftColumn] using phase_nonzero (Q.leftUnit d)
    exact (hExterior u m₀ m₁ hm ⟨P.target d,P.color,Q.color,d,d,hw,hz⟩).elim hHit₀ hHit₁
  have hD : IsUnit ((P.leftPhase d • A₀) * ctx.ω.matrix * (P.leftPhase d • A₀)ᴴ).det := by
    have hN := (r3_3B3_eq_omega_det_B_and_off_ne_zero ctx.ω.matrix ctx.ω.positive
      ctx.ω.trace_one (finrank_of_equatorial_slice _ hSliceA) hEqA hEqB
      L₀ L₁ hL₀ hL₁ hCross hStack hEq).1
    rw [hA₀e,smul_smul,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,Matrix.det_smul]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr
        (mul_ne_zero (phase_nonzero (P.leftUnit d)) hdu))
          (mul_ne_zero (phase_nonzero (P.leftUnit d)) hdu))).pow _
    · exact isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_fin_two] using hN)
  obtain ⟨hb₀,hRival⟩ := split_packet_exclusive_blocks W g m₀ u P d A₀ hm₀
    (fun b p => hOther₀ d b p)
  obtain ⟨hb₁,_⟩ := split_packet_exclusive_blocks W g m₁ u Q d A₁ hm₁
    (fun b p => hOther₁ d b p)
  have hColor := r3_3B3_pairFixedA_routes_common_color ctx hSliceA V u
    (P.target d) (Q.target d) P.color Q.color _ _
    (scaled_coisometry A₁ hA₁ _ (Q.leftUnit d)) hD hb₀ hb₁ hOut hRival
    (fun t ht => hFwd u t ht.symm) (hAdj _ _ hn)
  obtain ⟨P'⟩ := split_packet g hGr S hS P.partner (hSplit P.partner)
  obtain ⟨Q'⟩ := split_packet g hGr S hS Q.partner (hSplit Q.partner)
  obtain ⟨v₀,K₀,hK₀,hK₀'⟩ := split_old_row_selects_source ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hA g hg S hS hExterior P.partner P' d
  obtain ⟨v₁,K₁,hK₁,hK₁'⟩ := split_old_row_selects_source ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hA g hg S hS hExterior Q.partner Q' d
  have hrival_ne (j t : Qubit × B) (K : CMatrix Qubit Path) (hK : K * Kᴴ = 1)
      (ht : ∀ b p s, W ((d,b),j) (p,s) = if s = t then K b p else 0)
      (hz : ∀ b p, W ((d,b),j) (p,u) = 0) : t ≠ u := by
    rintro rfl
    have hzero : K = 0 := by
      ext b p
      simpa only [if_pos rfl,Matrix.zero_apply,hz] using (ht b p t).symm
    rw [hzero,Matrix.zero_mul] at hK
    exact zero_ne_one hK
  have hv₀ := hrival_ne P.partner v₀ K₀ hK₀ hK₀' (fun b p => hOther₀ d b p)
  have hv₁ := hrival_ne Q.partner v₁ K₁ hK₁ hK₁' (fun b p => hOther₁ d b p)
  exact r3_3B3_pairFixedA_step_siteA_exterior ctx H hH hDiag hNe hKern hEqA hSliceB w hMem g hg
    u v₀ v₁ (P.target d) (Q.target d) m₀ m₁ P.partner Q.partner hv₀ hv₁ hn P.color d
    (P.leftPhase d) (Q.leftPhase d) (P.rightPhase d) (Q.rightPhase d)
    (P.leftUnit d) (Q.leftUnit d) (P.rightUnit d) (Q.rightUnit d)
    (P.row d) (by rw [hColor]; exact Q.row d) A₀ A₁ K₀ K₁ hA₀ hA₁ hK₀ hK₁
    hm₀ hm₁ hK₀' hK₁' (hFwd u v₀ hv₀.symm) (fun _ => hAdj _ _ hn)


/-- The exterior paired-A transition gives PPT for every positive mediator
input, including inputs with coherence between distinct mediator labels. -/
theorem r3_3B3_siteA_ppt_of_pairedA_exterior
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hA : ∀ u, Is3B3PairFixedA ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S) (hSplit : ∀ k, k ∈ S)
    (hExterior : ∀ u m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit (w ++ [.siteA g]) * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit (w ++ [.siteA g]))ᴴ))).PosSemidef := by
  apply r3_3B3_pairWord_ppt ctx H hH hDiag hNe hKern
  · intro l hl
    rcases List.mem_append.mp hl with hw | hg'
    · exact hMem l hw
    · rw [List.mem_singleton.mp hg']
      exact hg
  · intro u
    exact Or.inr (Or.inl (r3_3B3_siteA_step_pairedA_exterior ctx H hH hDiag hNe hKern
      c₀ hCard hEqA hEqB hSliceA hSliceB w hMem hA g hg S hS hSplit hExterior u))
  · exact hρ


omit [Nonempty B] in
private theorem adjoint_cross_excludes_rank_one_rivals
    (ω : CMatrix Path Path)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u n₀ n₁ : Qubit × B) (E : CMatrix Path Qubit)
    (L₀ L₁ : CMatrix Qubit Path) (h₀ : L₀ * L₀ᴴ = 1) (h₁ : L₁ * L₁ᴴ = 1)
    (hD : IsUnit (Eᴴ * ω * E).det)
    (hu₀ : columnBlock V n₀ u = E * L₀) (hu₁ : columnBlock V n₁ u = E * L₁)
    (P : CMatrix Unit Path)
    (hRival : ∀ t ≠ u, ∃ A : CMatrix Path Unit, columnBlock V n₀ t = A * P)
    (hAdj : partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    False := by
  let T : Finset (Qubit × B) := Finset.univ.erase u
  have hSelect (t : {t // t ∈ T}) : ∃ A : CMatrix Path Unit, columnBlock V n₀ t.val = A * P :=
    hRival t.val (Finset.mem_erase.mp t.property).1
  choose A hA using hSelect
  let S (t : Qubit × B) : CMatrix Unit Path :=
    if ht : t ∈ T then (A ⟨t,ht⟩)ᴴ * ω * columnBlock V n₁ t else 0
  let f (t : Qubit × B) := (columnBlock V n₀ t)ᴴ * ω * columnBlock V n₁ t
  have hSum : ∑ t ∈ T, f t = Pᴴ * ∑ t ∈ T, S t := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [f,S,dif_pos ht,hA ⟨t,ht⟩,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hz : partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single n₀ n₁ 1) * Vᴴᴴ) = 0 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hAdj
  rw [adjoint_readout,← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hz
  change f u + (∑ t ∈ T, f t) = 0 at hz
  rw [hSum] at hz
  have hEq : L₀ᴴ * (Eᴴ * ω * E) * L₁ = -(Pᴴ * ∑ t ∈ T, S t) := by
    simpa only [f,hu₀,hu₁,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      using eq_neg_of_add_eq_zero_left hz
  have hCompress := congrArg (fun M : CMatrix Path Path => L₀ * M * L₁ᴴ) hEq
  let C : CMatrix Qubit Unit := -(L₀ * Pᴴ)
  let D : CMatrix Unit Qubit := (∑ t ∈ T, S t) * L₁ᴴ
  have hCD : Eᴴ * ω * E = C * D := by
    change L₀ * (L₀ᴴ * (Eᴴ * ω * E) * L₁) * L₁ᴴ =
      L₀ * -(Pᴴ * ∑ t ∈ T, S t) * L₁ᴴ at hCompress
    simpa only [C,D,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,
      ← Matrix.mul_assoc L₀ L₀ᴴ,h₀,h₁,Matrix.one_mul,Matrix.mul_one] using hCompress
  have hRank : C * D = Matrix.vecMulVec (fun b => C b ()) (fun b => D () b) := by
    ext i j
    simp [Matrix.mul_apply,Matrix.vecMulVec]
  exact (isUnit_iff_ne_zero.mp hD) (by rw [hCD,hRank,Matrix.det_vecMulVec])

private theorem t4_row_factors_through_line
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (j t : Qubit × B)
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (hT4 : Is3B3T4AGen ctx w t)
    (hTouch : columnBlock (localCircuit w) j t ≠ 0) :
    ∃ P : CMatrix Unit Path, ∀ s, ∃ A : CMatrix Path Unit,
      columnBlock (localCircuit w) j s = A * P := by
  obtain ⟨m,Q,U,F,Ψ,φ,_,hQ,hQt,_,hUr,hF,_,hΨ,hφ,_,_,hIn,hOut⟩ := hT4
  obtain ⟨p,rfl⟩ : ∃ p, j = m p := by
    by_contra! hn
    apply hTouch
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a,b⟩ r
    rw [← hQt]
    exact hOut (0,0) j hn a b r
  let P : CMatrix Unit Path := Matrix.of fun _ r => Ψ p r
  refine ⟨P,fun s => ?_⟩
  by_cases hs : ∃ q, s = Q q
  · obtain ⟨q,rfl⟩ := hs
    refine ⟨Matrix.of (fun ab _ => U ab.1 q.1 * F q.1 ab.2 q.2 * φ q p),?_⟩
    ext ⟨a,b⟩ r
    simpa [columnBlock,P,Matrix.mul_apply] using hIn q p a b r
  · push_neg at hs
    refine ⟨0,?_⟩
    simpa only [Matrix.zero_mul] using
      t4_saturated_rows _ hWr m Q hQ U F hUr (fun a => (hF a).2) Ψ hΨ φ hφ hIn p s hs

private theorem t4_row_factors_through_line_swap
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (j t : Qubit × B)
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (hT4 : Is3B3T4AGen ctx.swap (w.map LocalLetter.swap) t)
    (hTouch : columnBlock (localCircuit w) j t ≠ 0) :
    ∃ P : CMatrix Unit Path, ∀ s, ∃ A : CMatrix Path Unit,
      columnBlock (localCircuit w) j s = A * P := by
  let W := localCircuit w
  let W' := localCircuit (w.map LocalLetter.swap)
  have hWr' : W' * W'ᴴ = 1 := by
    rw [show W' = swapWholeMatrix W from (localCircuit_swap w).symm,
      ← swapWholeMatrix_conjTranspose,← swapWholeMatrix_mul,hWr,swapWholeMatrix_one]
  let e := Equiv.prodComm Qubit Qubit
  have hBlock (s : Qubit × B) : columnBlock W' j s = (columnBlock W j s).submatrix e e := by
    rw [show W' = swapWholeMatrix W from (localCircuit_swap w).symm]
    rfl
  have hTouch' : columnBlock W' j t ≠ 0 := by
    rw [hBlock]
    intro h
    apply hTouch
    exact Matrix.ext fun p q => congrFun (congrFun h (e p)) (e q)
  obtain ⟨P,hP⟩ := t4_row_factors_through_line ctx.swap _ j t hWr' hT4 hTouch'
  refine ⟨P.submatrix id e,fun s => ?_⟩
  obtain ⟨A,hA⟩ := hP s
  rw [hBlock] at hA
  refine ⟨A.submatrix e id,?_⟩
  ext p q
  have he := congrFun (congrFun hA (e p)) (e q)
  simpa [Matrix.mul_apply] using he

/-- An exterior split hitting a reconstructed coisometric leg cannot
take its rival row from a Type 4 tile in either orientation. The
Type 4 row supplies only one common path direction to the adjoint cross
comparison, while the selected source contributes an invertible
two-dimensional compression. -/
theorem r3_3B3_exterior_pairA_excludes_T4_competitor
    (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u t n₀ n₁ m j : Qubit × B) (c d : Qubit) (φ ψ : ℂ)
    (hRow : Is3B3ASplitOutput g n₀ m j c d φ ψ)
    (hExclusive : ∀ s ≠ u, ∀ b p, localCircuit w ((d,b),m) (p,s) = 0)
    (hTouch : columnBlock (localCircuit w) j t ≠ 0)
    (E : CMatrix Path Qubit) (L₀ L₁ : CMatrix Qubit Path)
    (h₀ : L₀ * L₀ᴴ = 1) (h₁ : L₁ * L₁ᴴ = 1)
    (hD : IsUnit (Eᴴ * ctx.ω.matrix * E).det)
    (hu₀ : columnBlock (localLiftA g * localCircuit w) n₀ u = E * L₀)
    (hu₁ : columnBlock (localLiftA g * localCircuit w) n₁ u = E * L₁)
    (hAdj : let V := localLiftA g * localCircuit w
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    ¬ (Is3B3T4AGen ctx w t ∨ Is3B3T4AGen ctx.swap (w.map LocalLetter.swap) t) := by
  intro hT
  let W := localCircuit w
  let V := localLiftA g * W
  have hLine : ∃ P : CMatrix Unit Path, ∀ s, ∃ A : CMatrix Path Unit, columnBlock W j s = A * P := by
    rcases hT with h | h
    · exact t4_row_factors_through_line ctx w j t hWr h hTouch
    · exact t4_row_factors_through_line_swap ctx w j t hWr h hTouch
  obtain ⟨P,hP⟩ := hLine
  apply adjoint_cross_excludes_rank_one_rivals ctx.ω.matrix V u n₀ n₁ E L₀ L₁
    h₀ h₁ hD hu₀ hu₁ P ?_ hAdj
  intro s hs
  obtain ⟨A,hA⟩ := hP s
  let F : CMatrix Path Unit := Matrix.of fun ab i => if ab.1 = c then 0 else ψ * A (d,ab.2) i
  refine ⟨F,?_⟩
  ext ⟨a,b⟩ p
  change (localLiftA g * W) ((a,b),n₀) (p,s) = _
  rw [siteA_split_selected_entry W g n₀ m j c d φ ψ hRow a b s p]
  have he := congrFun (congrFun hA (d,b)) p
  change W ((d,b),j) (p,s) = (A * P) (d,b) p at he
  have hh : W ((d,b),m) (p,s) = 0 := hExclusive s hs b p
  by_cases ha : a = c <;> simp [F,ha,hh,he,Matrix.mul_apply,mul_assoc]

open private siteA_mul_fixed_B from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close

/-- An admitted A append preserves the two orthogonal B rays of a paired-B
tile. A phase-incident column on each ray forces the forward coefficient
to vanish, even when their phase edges have different opposite vertices. -/
theorem r3_3B3_siteA_forward_pinch_of_pairedB_edges (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (u v x y m₀ m₁ : Qubit × B) (hx : H x u ≠ 0) (hy : H y v ≠ 0)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (L₀ L₁ : CMatrix Qubit Path)
    (hu : ∀ a b k p, localCircuit (w.map LocalLetter.swap) ((a,b),k) (p,u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit (w.map LocalLetter.swap) ((a,b),k) (p,v) =
      if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  let F₀ (k : Qubit × B) : CMatrix Qubit Path := Matrix.of fun a r =>
    if k = m₀ then L₀ a (r.2,r.1) else if k = m₁ then L₁ a (r.2,r.1) else 0
  let F₁ (k : Qubit × B) : CMatrix Qubit Path := Matrix.of fun a r =>
    if k = m₀ then (J * L₀) a (r.2,r.1) else if k = m₁ then -(J * L₁) a (r.2,r.1) else 0
  have h₀ (a b : Qubit) (k : Qubit × B) (p : Path) : W ((a,b),k) (p,u) = F₀ k a p * U b 0 := by
    have he := hu b a k (p.2,p.1)
    rw [← localCircuit_swap] at he
    change W ((a,b),k) (p,u) = _ at he
    rw [he]
    by_cases h : k = m₀ <;> by_cases h' : k = m₁ <;> simp [F₀,h,h',mul_comm]
  have h₁ (a b : Qubit) (k : Qubit × B) (p : Path) : W ((a,b),k) (p,v) = F₁ k a p * U b 1 := by
    have he := hv b a k (p.2,p.1)
    rw [← localCircuit_swap] at he
    change W ((a,b),k) (p,v) = _ at he
    rw [he]
    by_cases h : k = m₀ <;> by_cases h' : k = m₁ <;> simp [F₁,h,h',mul_comm]
  obtain ⟨K₀,hK₀⟩ := siteA_mul_fixed_B g W u (fun b => U b 0) F₀ h₀
  obtain ⟨K₁,hK₁⟩ := siteA_mul_fixed_B g W v (fun b => U b 1) F₁ h₁
  exact forward_pinch_of_orthogonal_incident_B ctx H hH hDiag hNe hKern V
    (ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)) u v x y hx hy U hU K₀ K₁ hK₀ hK₁

/-- If one old Type 4B tile contains the large phase component, an A
append has zero forward off-diagonal matter comparisons. Pigeonholing
the four columns gives two incident columns from the two B rays. -/
theorem r3_3B3_siteA_forward_pinch_of_T4B_component (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (m Q : Path → Qubit × B) (hm : Function.Injective m) (hQ : Function.Injective Q)
    (hCover : ∀ t ∈ compSet H hH c₀, ∃ q, t = Q q)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (F : Qubit → CMatrix Qubit Qubit) (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((a,b),m p) (r,Q q) =
        U a q.1 * F q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Qubit × B), (∀ p, k ≠ m p) → ∀ a b r,
      localCircuit (w.map LocalLetter.swap) ((a,b),k) (r,Q q) = 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let Q' := Q ∘ Equiv.prodComm Qubit Qubit
  obtain ⟨f,h₀,h₁⟩ := tile_contains_frame_pair Q'
    (hQ.comp (Equiv.prodComm Qubit Qubit).injective) _ hCard
    (fun t ht => by
      obtain ⟨q,hq⟩ := hCover t ht
      exact ⟨(q.2,q.1),hq⟩)
  obtain ⟨x,hx⟩ := component_incident H hH c₀ (by omega) _ h₀
  obtain ⟨y,hy⟩ := component_incident H hH c₀ (by omega) _ h₁
  let W := localCircuit w
  let V := localLiftA g * W
  have hPreserve (e : Qubit) : ∃ K : (Qubit × B) → CMatrix Qubit Path,
      ∀ a b k p, V ((a,b),k) (p,Q (e,f)) = K k a p * U b e := by
    let L (k : Qubit × B) : CMatrix Qubit Path := Matrix.of fun a r =>
      ∑ p : Path, if k = m p then F e a f * φ (e,f) p * Ψ p (r.2,r.1) else 0
    apply siteA_mul_fixed_B g W (Q (e,f)) (fun b => U b e) L
    intro a b k r
    by_cases hk : ∃ p, k = m p
    · obtain ⟨p,rfl⟩ := hk
      have he := hIn (e,f) p b a (r.2,r.1)
      rw [← localCircuit_swap] at he
      change W ((a,b),m p) (r,Q (e,f)) = _ at he
      rw [he]
      change _ = (∑ q : Path, if m p = m q then
        F e a f * φ (e,f) q * Ψ q (r.2,r.1) else 0) * U b e
      rw [Finset.sum_eq_single p]
      · simp
        ring
      · intro q _ hqp
        simp [Ne.symm hqp,hm.eq_iff]
      · simp
    · push_neg at hk
      have he := hOut (e,f) k hk b a (r.2,r.1)
      rw [← localCircuit_swap] at he
      change W ((a,b),k) (r,Q (e,f)) = 0 at he
      rw [he]
      simp [L,hk]
  obtain ⟨K₀,hK₀⟩ := hPreserve 0
  obtain ⟨K₁,hK₁⟩ := hPreserve 1
  exact forward_pinch_of_orthogonal_incident_B ctx H hH hDiag hNe hKern V
    (ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)) (Q (0,f)) (Q (1,f))
    x y hx hy U hU K₀ K₁ hK₀ hK₁

/-- The coordinate row selecting one qubit input color. -/
abbrev selectedRow (d : Qubit) : CMatrix Unit Qubit :=
  Matrix.of fun _ a => if a = d then 1 else 0

private theorem selectedRow_cross
    (F : CMatrix Path Unit) (ω : CMatrix Path Path) (d e : Qubit) :
    (selectedRow d)ᴴ * (Fᴴ * ω * F) * selectedRow e =
      (Fᴴ * ω * F) () () • Matrix.single d e 1 := by
  let A : CMatrix Unit Unit := Fᴴ * ω * F
  change (selectedRow d)ᴴ * A * selectedRow e = A () () • Matrix.single d e 1
  ext i j
  fin_cases d <;> fin_cases e <;> fin_cases i <;> fin_cases j <;>
    simp [selectedRow,Matrix.mul_apply,Matrix.conjTranspose_apply]

private theorem pairedB_cross_det_zero
    (J : CMatrix Qubit Qubit) (x y : ℂ) (hx : x ≠ 0)
    (d e : Qubit) (hde : d ≠ e)
    (hMix : x • Matrix.single d e 1 - y • (Jᴴ * Matrix.single d e 1 * J) = 0) :
    (x • Matrix.single d d 1 - y • (Jᴴ * Matrix.single d d 1 * J)).det = 0 := by
  have hAt (d e i j : Qubit) :
      (Jᴴ * Matrix.single d e (1 : ℂ) * J) i j = star (J d i) * J e j := by
    rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single d]
    · simp [Matrix.conjTranspose_apply,Matrix.single_mul_apply_same]
    · intro a _ ha
      rw [Matrix.single_mul_apply_of_ne (1 : ℂ) d e a j ha J,mul_zero]
    · simp
  have hVal (i j : Qubit) : x * Matrix.single d e 1 i j = y * (star (J d i) * J e j) := by
    have hh := congrFun (congrFun (sub_eq_zero.mp hMix) i) j
    simpa only [Matrix.smul_apply,smul_eq_mul,hAt d e] using hh
  have he := hVal d e
  rw [Matrix.single_apply,if_pos ⟨rfl,rfl⟩,mul_one] at he
  have ht : y * (star (J d d) * J e e) ≠ 0 := he ▸ hx
  have hY := left_ne_zero_of_mul ht
  have hJee := right_ne_zero_of_mul (right_ne_zero_of_mul ht)
  have hJde : J d e = 0 := by
    have h := hVal e e
    rw [Matrix.single_apply,if_neg (fun h => hde h.1),mul_zero] at h
    exact star_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hY)).resolve_right hJee)
  have hZero (i : Qubit) :
      ((x • Matrix.single d d (1 : ℂ) - y • (Jᴴ * Matrix.single d d (1 : ℂ) * J)) :
        CMatrix Qubit Qubit) i e = 0 := by
    simp [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hAt,hJde,hde]
  exact Matrix.det_eq_zero_of_column_eq_zero e hZero

omit [Nonempty B] in
private theorem adjoint_readout_three_sources
    (ω : CMatrix Path Path) (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (n k u v t : Qubit × B) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (hSat : ∀ s, s ≠ u → s ≠ v → s ≠ t → columnBlock V n s = 0) :
    partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single n k 1) * V) =
      (columnBlock V n u)ᴴ * ω * columnBlock V k u +
      ((columnBlock V n v)ᴴ * ω * columnBlock V k v +
        (columnBlock V n t)ᴴ * ω * columnBlock V k t) := by
  have he := adjoint_readout ω V n k
  rw [Matrix.conjTranspose_conjTranspose] at he
  rw [he,← Finset.sum_subset (Finset.subset_univ ({u,v,t} : Finset (Qubit × B)))]
  · rw [Finset.sum_insert (by simp [huv,hut]),Finset.sum_insert (by simp [hvt]),Finset.sum_singleton]
  · intro s _ hs
    have hz : s ≠ u ∧ s ≠ v ∧ s ≠ t := by simpa using hs
    simp [hSat s hz.1 hz.2.1 hz.2.2]

omit [Nonempty B] in
/-- A paired-B rival using the two parallel split packets cannot match a
coisometric paired-A leg. The mixed-input-color adjoint comparison forces
the rival's same-color coefficient to have rank at most one. -/
theorem r3_3B3_exterior_pairA_excludes_aligned_pairedB_competitor
    (ω : CMatrix Path Path) (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (n k : Qubit → Qubit × B) (d e : Qubit) (hde : d ≠ e)
    (u v t : Qubit × B) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t)
    (E : CMatrix Path Qubit) (F₀ F₁ : CMatrix Path Unit)
    (L₀ L₁ K₀ K₁ : CMatrix Qubit Path) (J : CMatrix Qubit Qubit)
    (hL₀ : L₀ * L₀ᴴ = 1) (hL₁ : L₁ * L₁ᴴ = 1)
    (hK₀ : K₀ * K₀ᴴ = 1) (hK₁ : K₁ * K₁ᴴ = 1)
    (hD : IsUnit (Eᴴ * ω * E).det) (hx : (F₀ᴴ * ω * F₀) () () ≠ 0)
    (φ : ℂ) (ψ : Qubit → ℂ) (hφ : φ ≠ 0) (hψ : ψ e ≠ 0)
    (hu₀ : columnBlock V (n d) u = E * L₀) (hu₁ : columnBlock V (k d) u = E * L₁)
    (huMix : columnBlock V (k e) u = 0)
    (hv₀ : columnBlock V (n d) v = φ • (F₀ * (selectedRow d * K₀)))
    (ht₀ : columnBlock V (n d) t = φ • (F₁ * (selectedRow d * J * K₀)))
    (hv₁ : ∀ a, columnBlock V (k a) v = ψ a • (F₀ * (selectedRow a * K₁)))
    (ht₁ : ∀ a, columnBlock V (k a) t = - (ψ a • (F₁ * (selectedRow a * J * K₁))))
    (hSat : ∀ s, s ≠ u → s ≠ v → s ≠ t → columnBlock V (n d) s = 0)
    (hAdjD : partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single (n d) (k d) 1) * V) = 0)
    (hAdjE : partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single (n d) (k e) 1) * V) = 0) :
    False := by
  let x := (F₀ᴴ * ω * F₀) () ()
  let y := (F₁ᴴ * ω * F₁) () ()
  let R (a : Qubit) := x • Matrix.single d a 1 - y • (Jᴴ * Matrix.single d a 1 * J)
  have hSum (a : Qubit) :
      (columnBlock V (n d) v)ᴴ * ω * columnBlock V (k a) v +
      (columnBlock V (n d) t)ᴴ * ω * columnBlock V (k a) t =
        (star φ * ψ a) • (K₀ᴴ * R a * K₁) := by
    rw [hv₀,ht₀,hv₁,ht₁]
    have h₀ : (F₀ * (selectedRow d * K₀))ᴴ * ω * (F₀ * (selectedRow a * K₁)) =
        K₀ᴴ * (x • Matrix.single d a (1 : ℂ)) * K₁ := by
      rw [← selectedRow_cross F₀ ω d a]
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have h₁ : (F₁ * (selectedRow d * J * K₀))ᴴ * ω * (F₁ * (selectedRow a * J * K₁)) =
        K₀ᴴ * (y • (Jᴴ * Matrix.single d a 1 * J)) * K₁ := by
      rw [show y • (Jᴴ * Matrix.single d a 1 * J) = Jᴴ * (y • Matrix.single d a 1) * J by
        simp only [Matrix.mul_smul,Matrix.smul_mul],← selectedRow_cross F₁ ω d a]
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,
      smul_smul,h₀,h₁,R,Matrix.mul_add,Matrix.add_mul,smul_add,sub_eq_add_neg,smul_neg,
      mul_assoc,mul_left_comm (ψ a)]
  have hp := adjoint_readout_three_sources ω V (n d) (k e) u v t huv hut hvt hSat
  rw [hAdjE,huMix,Matrix.mul_zero,zero_add,hSum] at hp
  have hm : K₀ᴴ * R e * K₁ = 0 :=
    (smul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero (star_ne_zero.mpr hφ) hψ)
  have hr : R e = 0 := by
    have h := congrArg (fun M : CMatrix Path Path => K₀ * M * K₁ᴴ) hm
    simpa only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,← Matrix.mul_assoc K₀ K₀ᴴ,
      ← Matrix.mul_assoc K₁ K₁ᴴ,hK₀,hK₁,Matrix.one_mul,Matrix.mul_one] using h
  have hRank := pairedB_cross_det_zero J x y hx d e hde hr
  have hp := adjoint_readout_three_sources ω V (n d) (k d) u v t huv hut hvt hSat
  rw [hAdjD,hu₀,hu₁,hSum] at hp
  have hSrc : L₀ᴴ * (Eᴴ * ω * E) * L₁ = -((star φ * ψ d) • (K₀ᴴ * R d * K₁)) := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using eq_neg_of_add_eq_zero_left hp.symm
  have h := congrArg (fun M : CMatrix Path Path => L₀ * M * L₁ᴴ) hSrc
  have hR : Eᴴ * ω * E =
      (-(star φ * ψ d)) • ((L₀ * K₀ᴴ) * R d * (K₁ * L₁ᴴ)) := by
    simpa only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul,neg_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc L₀ L₀ᴴ,← Matrix.mul_assoc L₁ L₁ᴴ,
      hL₀,hL₁,Matrix.one_mul,Matrix.mul_one] using h
  apply (isUnit_iff_ne_zero.mp hD)
  change (R d).det = 0 at hRank
  rw [hR,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,hRank,mul_zero,zero_mul,mul_zero]

omit [Fintype B] [Nonempty B] in
private theorem split_packet_targets_disjoint
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))}
    {m l : Qubit × B} (P : SplitPacket g m) (Q : SplitPacket g l)
    (hml : l ≠ m) (hl : l ≠ P.partner) :
    (∀ d e, P.target d ≠ Q.target e) ∧ P.partner ≠ Q.partner := by
  have h (d e : Qubit) : P.target d ≠ Q.target e := by
    intro he
    have hQ : g (Q.color,Q.target e) (e,l) ≠ 0 := by
      simpa [Q.leftColumn] using phase_nonzero (Q.leftUnit e)
    rw [← he,P.row] at hQ
    simp [hml,hl] at hQ
  refine ⟨h,fun he => ?_⟩
  have hp : g (1-P.color,P.target 0) (0,P.partner) ≠ 0 := by
    simpa [P.rightColumn] using phase_nonzero (P.rightUnit 0)
  rw [he,Q.rightColumn] at hp
  simp [h 0 0] at hp

omit [Nonempty B] in
private theorem adjoint_cross_has_common_rival
    (ω : CMatrix Path Path)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u n₀ n₁ : Qubit × B) (E F : CMatrix Path Qubit)
    (L₀ L₁ : CMatrix Qubit Path) (h₀ : L₀ * L₀ᴴ = 1) (h₁ : L₁ * L₁ᴴ = 1)
    (hD : Eᴴ * ω * F ≠ 0)
    (hu₀ : columnBlock V n₀ u = E * L₀) (hu₁ : columnBlock V n₁ u = F * L₁)
    (hAdj : partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    ∃ t, t ≠ u ∧ columnBlock V n₀ t ≠ 0 ∧ columnBlock V n₁ t ≠ 0 := by
  by_contra! h
  have hRead := adjoint_readout ω V n₀ n₁
  rw [Matrix.conjTranspose_conjTranspose,hAdj,Finset.sum_eq_single u] at hRead
  · rw [hu₀,hu₁] at hRead
    have he := congrArg (fun X : CMatrix Path Path => L₀ * X * L₁ᴴ) hRead.symm
    have hZ : Eᴴ * ω * F = 0 := by
      simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc L₀ L₀ᴴ,
        ← Matrix.mul_assoc L₁ L₁ᴴ,h₀,h₁,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
        Matrix.zero_mul] using he
    exact hD hZ
  · intro t _ htu
    by_cases hz : columnBlock V n₀ t = 0
    · simp [hz]
    · simp [h t htu hz]
  · simp

private theorem paired_on_symm
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (u m₀ m₁ : Qubit × B)
    (h : Is3B3PairFixedAOn ctx w u m₀ m₁) :
    Is3B3PairFixedAOn ctx w u m₁ m₀ := by
  obtain ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hc,he,hu,hv⟩ := h
  refine ⟨v,U,-J,L₁,L₀,hm.symm,hvu,hU,by simp [hJ],by rwa [add_comm],he.symm,?_,?_⟩
  · intro a b k p
    rw [hu]
    by_cases h : k = m₀ <;> by_cases h' : k = m₁ <;> simp [h,h',hm,hm.symm]
  · intro a b k p
    rw [hv]
    by_cases h : k = m₀ <;> by_cases h' : k = m₁ <;>
      simp [h,h',hm,hm.symm,Matrix.neg_mul,Matrix.neg_apply]

private theorem paired_on_touched_row
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (u j : Qubit × B)
    (hPair : Is3B3PairFixedA ctx w u) (hTouch : columnBlock (localCircuit w) j u ≠ 0) :
    ∃ l, Is3B3PairFixedAOn ctx w u j l := by
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hc,he,hu,hv⟩ := hPair
  have hr : j = m₀ ∨ j = m₁ := by
    by_contra! hz
    exact hTouch (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => by simp [hu,hz.1,hz.2])
  rcases hr with h | h
  · subst j
    exact ⟨m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hc,he,hu,hv⟩
  · subst j
    exact ⟨m₀,paired_on_symm ctx w u m₀ m₁ ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hc,he,hu,hv⟩⟩

omit [Nonempty B] in
private theorem paired_on_row_saturation
    (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (j t v : Qubit × B) (htv : v ≠ t)
    (U J : CMatrix Qubit Qubit) (K : CMatrix Qubit Path)
    (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1) (hK : K * Kᴴ = 1)
    (ht : ∀ a b p, localCircuit w ((a,b),j) (p,t) = U a 0 * K b p)
    (hv : ∀ a b p, localCircuit w ((a,b),j) (p,v) = U a 1 * (J * K) b p) :
    ∀ s, s ≠ t → s ≠ v → columnBlock (localCircuit w) j s = 0 := by
  intro s hst hsv
  apply columnBlock_eq_zero_of_entries
  rintro ⟨a,b⟩ p
  exact r3_3B3_T2A_row_sat _ hWr t v j htv U J (mul_eq_one_comm.mp hU)
    (mul_eq_one_comm.mp hJ) K hK 1 (by simp) ht (by simp [hv]) a b p s hst hsv

omit [Nonempty B] in
private theorem split_packet_block_eq_zero
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))}
    {m : Qubit × B} (P : SplitPacket g m) (d : Qubit) (t : Qubit × B)
    (hLeft : ∀ b p, W ((d,b),m) (p,t) = 0)
    (hRight : columnBlock W P.partner t = 0) :
    columnBlock (localLiftA g * W) (P.target d) t = 0 := by
  apply columnBlock_eq_zero_of_entries
  rintro ⟨a,b⟩ p
  rw [siteA_split_selected_entry W g (P.target d) m P.partner P.color d
    (P.leftPhase d) (P.rightPhase d) (P.row d)]
  have he : W ((d,b),P.partner) (p,t) = 0 := congrFun (congrFun hRight (d,b)) p
  simp [hLeft,he]

private theorem computationalRay_compression_unit (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (c : Qubit) : IsUnit ((computationalRay c)ᴴ * ctx.ω.matrix * computationalRay c).det := by
  have hE : computationalRay c = pairRayEmbedding (colorFrame c) 0 := by
    fin_cases c <;> ext ⟨a,b⟩ p <;> fin_cases a <;>
      simp [computationalRay,pairRayEmbedding,colorFrame,Matrix.one_apply]
  rw [hE]
  rw [colorFrame_compression _ c 0 hEq]
  exact r3_3B3_equatorial_block_isUnit ctx hEq hSlice

open private admitted_word_swap unitary_column_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private exterior_rectangle_weights from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master

omit [Fintype B] [Nonempty B] in
private def SplitPacket.flip
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))}
    {m : Qubit × B} (P : SplitPacket g m) : SplitPacket g P.partner where
  partner := m
  different := P.different.symm
  color := 1-P.color
  target := P.target
  distinct := P.distinct
  leftPhase := P.rightPhase
  rightPhase := P.leftPhase
  leftUnit := P.rightUnit
  rightUnit := P.leftUnit
  opposite := by
    simpa only [star_mul,star_star,star_neg,mul_comm] using congrArg star P.opposite
  leftColumn := P.rightColumn
  rightColumn := by
    intro a k d
    have hc : 1-(1-P.color) = P.color := by
      generalize P.color = c
      fin_cases c <;> decide
    rw [hc,P.leftColumn]
  row := by
    intro d a x r
    have hc : a = 1-P.color ↔ a ≠ P.color := by
      generalize P.color = c
      fin_cases c <;> fin_cases a <;> decide
    have hr := P.row d a x r
    by_cases h : a = P.color
    · have hn : a ≠ 1-P.color := fun he => (hc.mp he) h
      simpa only [if_pos h,if_neg hn] using hr
    · have he := hc.mpr h
      simpa only [if_neg h,if_pos he] using hr

private theorem selected_pair_rival_row
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (m t : Qubit × B) (P : SplitPacket g m)
    (hA : Is3B3PairFixedA ctx w t) (hHit : columnBlock (localCircuit w) P.partner t ≠ 0)
    (hAway : columnBlock (localCircuit w) m t = 0) (d : Qubit) :
    ∃ (v : Qubit × B) (K : CMatrix Qubit Path), K * Kᴴ = 1 ∧
      ∀ b p s, localCircuit w ((d,b),P.partner) (p,s) = if s = v then K b p else 0 := by
  obtain ⟨j,s,U,J,L,K,hj,hst,hU,hJ,hComp,_,ht,hs⟩ :=
    paired_on_touched_row ctx w t P.partner hA hHit
  obtain ⟨hL,_,_,_⟩ := pair_leg_coisometries L K hComp
  let Q := P.flip
  have hOld (a b : Qubit) (p : Path) : localCircuit w ((a,b),P.partner) (p,t) = U a 0 * L b p :=
    by simp [ht]
  have hZ := r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEq
    w hMem hPair g hg S hS t P.partner m Q.color Q.target
    (fun he => zero_ne_one (Q.distinct he)) Q.leftPhase Q.rightPhase
    (fun a => phase_nonzero (Q.leftUnit a)) Q.row U hU L hL hOld
    (fun a b p => congrFun (congrFun hAway (a,b)) p)
  have hWr := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  exact selected_pair_source _ hWr t s P.partner hst U J hU hJ hZ L hL 1 (by simp)
    hOld (fun a b p => by simp [hs]) d

private def coloredSpectator (c : Qubit) (x : Qubit → ℂ) : CMatrix Path Unit :=
  Matrix.of fun ab _ => if ab.1 = c then x ab.2 else 0

private theorem coloredSpectator_weight_nonzero (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (c : Qubit) (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) :
    let F := coloredSpectator c (fun b => U b 0)
    (Fᴴ * ctx.ω.matrix * F) () () ≠ 0 := by
  obtain ⟨weight,hwgt,_,hW⟩ := exterior_rectangle_weights ctx hEq hSlice c (fun _ => U)
    (fun _ => ⟨hU,mul_eq_one_comm.mp hU⟩)
  have hc (i : Qubit) : colorFrame c i 0 = if i = c then 1 else 0 := by
    fin_cases c <;> fin_cases i <;> simp [colorFrame]
  have he := hW (0,0)
  simp only [hc] at he
  have hF : ((coloredSpectator c (fun b => U b 0))ᴴ * ctx.ω.matrix *
      coloredSpectator c (fun b => U b 0)) () () = (weight (0,0) : ℂ) := by
    rw [← he]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coloredSpectator,
      Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  dsimp only
  rw [hF]
  exact_mod_cast (hwgt (0,0)).ne'

omit [Nonempty B] in
private theorem split_rival_pairedB_block
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))}
    {m : Qubit × B} (P : SplitPacket g m) (d : Qubit) (t : Qubit × B)
    (x : Qubit → ℂ) (K : CMatrix Qubit Path) (z : ℂ)
    (hLeft : ∀ b p, W ((d,b),m) (p,t) = 0)
    (hRight : ∀ b p, W ((d,b),P.partner) (p,t) = z * (x b * K d p)) :
    columnBlock (localLiftA g * W) (P.target d) t =
      z • (P.rightPhase d • (coloredSpectator (1-P.color) x * (selectedRow d * K))) := by
  ext ⟨a,b⟩ p
  change (localLiftA g * W) ((a,b),P.target d) (p,t) = _
  rw [siteA_split_selected_entry W g (P.target d) m P.partner P.color d
    (P.leftPhase d) (P.rightPhase d) (P.row d)]
  have hs : (selectedRow d * K) () p = K d p := by
    rw [Matrix.mul_apply,Finset.sum_eq_single d]
    · simp [selectedRow]
    · intro j _ hj
      simp [selectedRow,hj]
    · simp
  have hc : a = 1-P.color ↔ a ≠ P.color := by
    generalize P.color = c
    fin_cases c <;> fin_cases a <;> decide
  by_cases ha : a = P.color
  · have hn : a ≠ 1-P.color := fun he => (hc.mp he) ha
    simp only [if_pos ha,hLeft,mul_zero,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Fintype.sum_unique,coloredSpectator,Matrix.of_apply,if_neg hn,zero_mul]
  · simp only [if_neg ha,hRight,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Fintype.sum_unique,coloredSpectator,Matrix.of_apply,if_pos (hc.mpr ha)]
    change P.rightPhase d * (z * (x b * K d p)) =
      z * (P.rightPhase d * (x b * (selectedRow d * K) () p))
    rw [hs]
    ring

private theorem shared_pairedB_rival_impossible
    (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (m₀ m₁ u t : Qubit × B) (htu : t ≠ u)
    (P : SplitPacket g m₀) (Q : SplitPacket g m₁)
    (hJne : P.partner ≠ Q.partner) (hC : P.color = Q.color)
    (hVne : ∀ d e, P.target d ≠ Q.target e)
    (hB : Is3B3PairFixedB ctx w t)
    (hTouch₀ : columnBlock (localCircuit w) P.partner t ≠ 0)
    (hTouch₁ : columnBlock (localCircuit w) Q.partner t ≠ 0)
    (d : Qubit) (L₀ L₁ : CMatrix Qubit Path) (hL₀ : L₀ * L₀ᴴ = 1) (hL₁ : L₁ * L₁ᴴ = 1)
    (h₀ : columnBlock (localLiftA g * localCircuit w) (P.target d) u = computationalRay P.color * L₀)
    (h₁ : columnBlock (localLiftA g * localCircuit w) (Q.target d) u = computationalRay P.color * L₁)
    (hMix : ∀ e ≠ d, columnBlock (localLiftA g * localCircuit w) (Q.target e) u = 0)
    (hExcl₀ : ∀ s ≠ u, ∀ b p, localCircuit w ((d,b),m₀) (p,s) = 0)
    (hExcl₁ : ∀ s, columnBlock (localCircuit w) Q.partner s ≠ 0 →
      ∀ e b p, localCircuit w ((e,b),m₁) (p,s) = 0)
    (hAway₀ : columnBlock (localCircuit w) P.partner u = 0)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ i j, i ≠ j → partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) :
    False := by
  let W := localCircuit w
  let W' := localCircuit (w.map LocalLetter.swap)
  let V := localLiftA g * W
  let σ := Equiv.prodComm Qubit Qubit
  have hs (k r : Qubit × B) (a b : Qubit) (p : Path) :
      W' ((b,a),k) (σ p,r) = W ((a,b),k) (p,r) := by
    rw [show W' = swapWholeMatrix W from (localCircuit_swap w).symm]
    rfl
  have hBlock (k r : Qubit × B) :
      columnBlock W' k r = (columnBlock W k r).submatrix σ σ := by
    rw [show W' = swapWholeMatrix W from (localCircuit_swap w).symm]
    rfl
  have hNZ (k r : Qubit × B) : columnBlock W k r ≠ 0 → columnBlock W' k r ≠ 0 := by
    intro h hz
    apply h
    rw [hBlock] at hz
    exact Matrix.ext fun a b => congrFun (congrFun hz (σ a)) (σ b)
  obtain ⟨l,s,U,J,K₀,K₁,hl,hst,hU,hJ,hComp,_,ht0,hs0⟩ :=
    paired_on_touched_row ctx.swap _ t P.partner hB (hNZ _ _ hTouch₀)
  have hj : Q.partner = l := by
    by_contra h
    exact hNZ _ _ hTouch₁ (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => by
      simp [W',ht0,hJne.symm,h])
  have hUnit := (ctx.swap.hG_unit _
    (localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx _ hMem))).2
  obtain ⟨hK₀,hK₁,_,_⟩ := pair_leg_coisometries K₀ K₁ hComp
  have hKt (a b : Qubit) (p : Path) : W' ((a,b),P.partner) (p,t) = U a 0 * K₀ b p := by
    simp [W',ht0]
  have hKs (a b : Qubit) (p : Path) : W' ((a,b),P.partner) (p,s) = U a 1 * (J * K₀) b p := by
    simp [W',hs0]
  have hOldSat := paired_on_row_saturation _ hUnit P.partner t s hst U J K₀ hU hJ hK₀ hKt hKs
  have hs' : s ≠ u := by
    intro he
    subst s
    have hz : columnBlock W' P.partner u = 0 := by
      rw [hBlock,hAway₀]
      rfl
    have hC₁ : columnBlock W' P.partner u = pairRayEmbedding U 1 * (J * K₀) :=
      Matrix.ext fun ⟨a,b⟩ p => (hKs a b p).trans (pairRayEmbedding_mul U 1 (J * K₀) a b p).symm
    have hw := pairRayEmbedding_isometry U 1 hU
    have hJU : (J * K₀) * (J * K₀)ᴴ = 1 := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc K₀ K₀ᴴ,
        hK₀,Matrix.one_mul,mul_eq_one_comm.mp hJ]
    have he : pairRayEmbedding U 1 = 0 := by
      have hh := congrArg (fun X : CMatrix Path Path => X * (J * K₀)ᴴ) (hC₁.symm.trans hz)
      simpa only [Matrix.mul_assoc,hJU,Matrix.mul_one,Matrix.zero_mul] using hh
    rw [he,Matrix.mul_zero] at hw
    exact zero_ne_one hw
  let leg (K : CMatrix Qubit Path) := K.submatrix id σ
  have hLeg (K : CMatrix Qubit Path) (hK : K * Kᴴ = 1) : leg K * (leg K)ᴴ = 1 := by
    change K.submatrix id σ * (K.submatrix id σ)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hK]
    rfl
  have hQhit (r : Qubit × B) (h : r = t ∨ r = s) : columnBlock W Q.partner r ≠ 0 := by
    rcases h with he | he
    · rwa [he]
    · rw [he]
      intro hz
      have hz' (a b : Qubit) (p : Path) : W' ((a,b),l) (p,s) = 0 := by
        have hh := congrFun (congrFun hz (b,a)) (σ p)
        rw [hj] at hh
        simpa [σ] using (hs l s b a (σ p)).trans hh
      have hun : (J * K₁) * (J * K₁)ᴴ = 1 := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc K₁ K₁ᴴ,
          hK₁,Matrix.one_mul,mul_eq_one_comm.mp hJ]
      obtain ⟨a,ha⟩ : ∃ a, U a 1 ≠ 0 := by
        by_contra! h
        exact unitary_column_ne_zero U hU 1 (funext h)
      have hm : J * K₁ = 0 := by
        ext b p
        have he := hz' a b p
        dsimp only [W'] at he
        rw [hs0,if_neg hl.symm,if_pos rfl,neg_eq_zero] at he
        exact (mul_eq_zero.mp he).resolve_left ha
      rw [hm,Matrix.zero_mul] at hun
      exact zero_ne_one hun
  let F (i : Qubit) := coloredSpectator (1-P.color) (fun b => U b i)
  have hKmul (K : CMatrix Qubit Path) (a : Qubit) (p : Path) :
      (J * leg K) a p = (J * K) a (σ p) := by rfl
  have hSat (r : Qubit × B) (hru : r ≠ u) (hrt : r ≠ t) (hrs : r ≠ s) :
      columnBlock V (P.target d) r = 0 := by
    apply split_packet_block_eq_zero W P d r (hExcl₀ r hru)
    by_contra h
    exact hNZ _ _ h (hOldSat r hrt hrs)
  have hd : d ≠ 1-d := by fin_cases d <;> decide
  refine r3_3B3_exterior_pairA_excludes_aligned_pairedB_competitor ctx.ω.matrix V P.target Q.target
    d (1-d) hd u t s htu.symm hs'.symm hst.symm (computationalRay P.color) (F 0) (F 1)
    L₀ L₁ (leg K₀) (leg K₁) J hL₀ hL₁ (hLeg _ hK₀) (hLeg _ hK₁)
    (computationalRay_compression_unit ctx hEq hSlice P.color)
    (coloredSpectator_weight_nonzero ctx hEq hSlice _ U hU)
    (P.rightPhase d) Q.rightPhase (phase_nonzero (P.rightUnit d))
    (phase_nonzero (Q.rightUnit (1-d))) h₀ h₁ (hMix _ hd.symm) ?_ ?_ ?_ ?_ hSat
    (hAdj _ _ (hVne _ _)) (hAdj _ _ (hVne _ _))
  · simpa only [one_smul] using split_rival_pairedB_block W P d t (fun b => U b 0) (leg K₀) 1
      (hExcl₀ t htu) (fun b p => by rw [← hs]; simpa [leg] using hKt b d (σ p))
  · simpa only [one_smul,Matrix.mul_assoc] using split_rival_pairedB_block W P d s (fun b => U b 1) (J * leg K₀) 1
      (hExcl₀ s hs') (fun b p => by rw [← hs,hKmul,one_mul]; exact hKs b d (σ p))
  · intro e
    simpa only [one_smul,← hC] using split_rival_pairedB_block W Q e t (fun b => U b 0) (leg K₁) 1
      (hExcl₁ t (hQhit t (Or.inl rfl)) e)
      (fun b p => by rw [← hs,hj]; simp [W',ht0,hl.symm,leg])
  · intro e
    simpa only [neg_one_smul,← hC,Matrix.mul_assoc] using split_rival_pairedB_block W Q e s (fun b => U b 1) (J * leg K₁) (-1)
      (hExcl₁ s (hQhit s (Or.inr rfl)) e)
      (fun b p => by rw [← hs,hj,hKmul]; simp [W',hs0,hl.symm])

/-- A paired-A column with two exterior split legs stays paired-A in a
mixed prefix once both matter comparisons pinch. The equal-color adjoint
comparison supplies one rival that reaches both outputs. This identifies
the two legs of any paired-B candidate before the cross-color comparison
excludes it. -/
theorem r3_3B3_siteA_step_pairFixedA_exterior_of_pinches
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (u m₀ m₁ : Qubit × B) (hA : Is3B3PairFixedAOn ctx w u m₀ m₁)
    (hm₀S : m₀ ∈ S) (hm₁S : m₁ ∈ S)
    (hExterior : ∀ k a a' d e, g (a,k) (d,m₀) ≠ 0 → g (a',k) (e,m₁) = 0)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ i j, i ≠ j → partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ i j, i ≠ j → partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) :
    Is3B3PairFixedA ctx (w ++ [.siteA g]) u := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hWr := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,hEq,hu,hv⟩ := hA
  obtain ⟨hL₀,hL₁,hCross,hStack⟩ := pair_leg_coisometries L₀ L₁ hComp
  obtain ⟨P⟩ := split_packet g hGr S hS m₀ hm₀S
  obtain ⟨Q⟩ := split_packet g hGr S hS m₁ hm₁S
  have hP₁ : P.partner ≠ m₁ := by
    intro he
    obtain ⟨k,a,b,d,e,hp,hq⟩ := P.shares_target
    rw [he] at hq
    exact hq (hExterior k a b d e hp)
  have hQ₀ : Q.partner ≠ m₀ := by
    intro he
    obtain ⟨k,a,b,d,e,hp,hq⟩ := Q.shares_target
    rw [he] at hq
    exact hp (hExterior k b a e d hq)
  obtain ⟨hTargets,hPartners⟩ := split_packet_targets_disjoint P Q hm.symm hP₁.symm
  have hAway (k : Qubit × B) (h₀ : k ≠ m₀) (h₁ : k ≠ m₁) :
      columnBlock W k u = 0 ∧ columnBlock W k v = 0 := by
    constructor <;> apply columnBlock_eq_zero_of_entries <;> rintro ⟨a,b⟩ p
    · simp [W,hu,h₀,h₁]
    · simp [W,hv,h₀,h₁]
  have hPaway := hAway P.partner P.different hP₁
  have hQaway := hAway Q.partner hQ₀ Q.different
  have hZ := r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hPair g hg S hS u m₀ P.partner P.color P.target
    (fun h => zero_ne_one (P.distinct h)) P.leftPhase P.rightPhase
    (fun e => phase_nonzero (P.leftUnit e)) P.row U hU L₀ hL₀
    (fun a b p => by simp [hu]) (fun a b p => congrFun (congrFun hPaway.1 (a,b)) p)
  obtain ⟨d,A₀,A₁,hA₀,hA₁,hRow₀,hRow₁⟩ := r3_3B3_pairFixedA_computational_rows ctx w hMem
    u m₀ m₁ v hm hvu U J hU hJ hZ L₀ L₁ hComp hu hv
  have hA₀e : A₀ = U d 0 • L₀ := by
    ext b p
    have he := hRow₀ b p u
    simpa [hu,Matrix.smul_apply] using he.symm
  have hdu : U d 0 ≠ 0 := by
    intro hz
    rw [hA₀e,hz,zero_smul,Matrix.zero_mul] at hA₀
    exact zero_ne_one hA₀
  have hd : ∀ a, U a 0 = if a = d then U d 0 else 0 := by
    obtain ⟨d', hd'⟩ := pair_frame_column_color U hZ
    have he : d = d' := by
      by_contra he
      exact hdu ((hd' d).trans (if_neg he))
    simpa only [he] using hd'
  have hOut : ∀ n, n ≠ P.target d → n ≠ Q.target d → columnBlock V n u = 0 := by
    intro n h₀ h₁
    by_contra h
    exact (exterior_column_support w g u m₀ m₁ P Q U L₀ L₁ hu d hd n h).elim h₀ h₁
  have hD : IsUnit ((P.leftPhase d • A₀) * ctx.ω.matrix * (P.leftPhase d • A₀)ᴴ).det := by
    have hN := (r3_3B3_eq_omega_det_B_and_off_ne_zero ctx.ω.matrix ctx.ω.positive
      ctx.ω.trace_one (finrank_of_equatorial_slice _ hSliceA) hEqA hEqB
      L₀ L₁ hL₀ hL₁ hCross hStack hEq).1
    rw [hA₀e,smul_smul,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,Matrix.det_smul]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr
        (mul_ne_zero (phase_nonzero (P.leftUnit d)) hdu))
          (mul_ne_zero (phase_nonzero (P.leftUnit d)) hdu))).pow _
    · exact isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_fin_two] using hN)
  obtain ⟨hb₀,hRival⟩ := split_packet_exclusive_blocks W g m₀ u P d A₀ hRow₀
    (fun b p => congrFun (congrFun hPaway.1 (d,b)) p)
  obtain ⟨hb₁,_⟩ := split_packet_exclusive_blocks W g m₁ u Q d A₁ hRow₁
    (fun b p => congrFun (congrFun hQaway.1 (d,b)) p)
  have hLeg₀ := scaled_coisometry A₀ hA₀ _ (P.leftUnit d)
  have hLeg₁ := scaled_coisometry A₁ hA₁ _ (Q.leftUnit d)
  have hn := hTargets d d
  have hColor := r3_3B3_pairFixedA_routes_common_color ctx hSliceA V u
    (P.target d) (Q.target d) P.color Q.color _ _ hLeg₁ hD hb₀ hb₁ hOut hRival
    (fun t ht => hFwd u t ht.symm) (hAdj _ _ hn)
  have hb₁' := hb₁
  rw [← hColor] at hb₁'
  obtain ⟨t,htu,ht₀,ht₁⟩ := adjoint_cross_has_common_rival ctx.ω.matrix V u
    (P.target d) (Q.target d) (computationalRay P.color) (computationalRay P.color) _ _ hLeg₀ hLeg₁
    (fun hz => (computationalRay_compression_unit ctx hEqA hSliceB P.color).ne_zero
      (by rw [hz,Matrix.det_fin_two]; simp)) hb₀ hb₁'  (hAdj _ _ hn)
  have hit₀ : columnBlock W P.partner t ≠ 0 := fun h =>
    ht₀ (split_packet_block_eq_zero W P d t (fun b p => by simp [W,hRow₀,htu]) h)
  have hit₁ : columnBlock W Q.partner t ≠ 0 := fun h =>
    ht₁ (split_packet_block_eq_zero W Q d t (fun b p => by simp [W,hRow₁,htu]) h)
  have hSat₀ := paired_on_row_saturation w hWr m₀ u v hvu U J L₀ hU hJ hL₀
    (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
  have hSat₁ := paired_on_row_saturation w hWr m₁ u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
    (fun a b p => by simp [hu,hm.symm])
    (fun a b p => by simp [hv,hm.symm,Matrix.neg_mul,Matrix.neg_apply])
  have htv : t ≠ v := fun h => hit₀ (h.symm ▸ hPaway.2)
  have hTypeA : Is3B3PairFixedA ctx w t := by
    rcases hPair t with h | h | h | h | h
    · obtain ⟨k,U',_,_,_,hcol⟩ := h
      have honly (j : Qubit × B) (hj : columnBlock W j t ≠ 0) : j = k := by
        by_contra he
        exact hj (columnBlock_eq_zero_of_entries fun p q => by simp [W,hcol,he])
      exact (hPartners ((honly _ hit₀).trans (honly _ hit₁).symm)).elim
    · exact h
    · exact (shared_pairedB_rival_impossible ctx hEqA hSliceB w hMem g m₀ m₁ u t htu
        P Q hPartners hColor hTargets h hit₀ hit₁ d _ _ hLeg₀ hLeg₁ hb₀ hb₁'
        (fun e he => hOut _ (hTargets _ _).symm (fun hz => he (Q.distinct hz)))
        (fun s hs b p => by simp [hRow₀,hs])
        (fun s hs e b p => by
          have hsu : s ≠ u := fun he => hs (he.symm ▸ hQaway.1)
          have hsv : s ≠ v := fun he => hs (he.symm ▸ hQaway.2)
          exact congrFun (congrFun (hSat₁ s hsu hsv) (e,b)) p)
        hPaway.1 hAdj).elim
    · exact (r3_3B3_exterior_pairA_excludes_T4_competitor ctx w hWr g u t
        (P.target d) (Q.target d) m₀ P.partner P.color d (P.leftPhase d) (P.rightPhase d)
        (P.row d) (fun s hs b p => by simp [hRow₀,hs]) hit₀ (computationalRay P.color)
        _ _ hLeg₀ hLeg₁ (computationalRay_compression_unit ctx hEqA hSliceB P.color)
        hb₀ hb₁' (hAdj _ _ hn) (Or.inl h)).elim
    · exact (r3_3B3_exterior_pairA_excludes_T4_competitor ctx w hWr g u t
        (P.target d) (Q.target d) m₀ P.partner P.color d (P.leftPhase d) (P.rightPhase d)
        (P.row d) (fun s hs b p => by simp [hRow₀,hs]) hit₀ (computationalRay P.color)
        _ _ hLeg₀ hLeg₁ (computationalRay_compression_unit ctx hEqA hSliceB P.color)
        hb₀ hb₁' (hAdj _ _ hn) (Or.inr h)).elim
  obtain ⟨v₀,K₀,hK₀,hv₀⟩ := selected_pair_rival_row ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hPair g hg S hS m₀ t P hTypeA hit₀ (hSat₀ t htu htv) d
  obtain ⟨v₁,K₁,hK₁,hv₁⟩ := selected_pair_rival_row ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hPair g hg S hS m₁ t Q hTypeA hit₁ (hSat₁ t htu htv) d
  have hne (m t : Qubit × B) (K : CMatrix Qubit Path) (hK : K * Kᴴ = 1)
      (h : ∀ b p s, W ((d,b),m) (p,s) = if s = t then K b p else 0)
      (hz : columnBlock W m u = 0) : t ≠ u := by
    intro he
    subst t
    have h0 : K = 0 := by
      ext b p
      rw [← show W ((d,b),m) (p,u) = K b p by simp [h]]
      exact congrFun (congrFun hz (d,b)) p
    rw [h0,Matrix.zero_mul] at hK
    exact zero_ne_one hK
  exact r3_3B3_pairFixedA_step_siteA_exterior ctx H hH hDiag hNe hKern hEqA hSliceB w hMem g hg
    u v₀ v₁ (P.target d) (Q.target d) m₀ m₁ P.partner Q.partner
    (hne _ _ _ hK₀ hv₀ hPaway.1) (hne _ _ _ hK₁ hv₁ hQaway.1)
    hn P.color d (P.leftPhase d) (Q.leftPhase d) (P.rightPhase d) (Q.rightPhase d)
    (P.leftUnit d) (Q.leftUnit d) (P.rightUnit d) (Q.rightUnit d)
    (P.row d) (by rw [hColor]; exact Q.row d) A₀ A₁ K₀ K₁ hA₀ hA₁ hK₀ hK₁
    hRow₀ hRow₁ hv₀ hv₁ (hFwd u v₀ (hne _ _ _ hK₀ hv₀ hPaway.1).symm) (fun _ => hAdj _ _ hn)

private theorem pinch_of_zero_phase_edge (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (u v : Qubit × B) (huv : u ≠ v) (he : H v u ≠ 0)
    (hz : partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0) :
    ∀ i j, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  obtain ⟨C,_,hOff,_⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern V hV
  rw [hOff u v huv] at hz
  have hC : C = 0 := (smul_eq_zero.mp hz).resolve_left he
  intro i j hij
  rw [hOff i j hij,hC,smul_zero]

/-- A phase edge between columns whose common outputs all use the same
oriented color crossing suffices for forward pinching. The rule concerns
only the two columns on that edge and allows arbitrary other tiles. -/
theorem r3_3B3_siteA_forward_pinch_of_crossing_edge (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (u v : Qubit × B) (huv : u ≠ v) (he : H v u ≠ 0) (c : Qubit)
    (hCross : ∀ k m l a a' d d', columnBlock W m u ≠ 0 → columnBlock W l v ≠ 0 →
      g (a,k) (d,m) ≠ 0 → g (a',k) (d',l) ≠ 0 → a = c ∧ a' = 1-c) :
    let V := localLiftA g * W
    ∀ i j, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let V := localLiftA g * W
  have hV := ctx.hG_mul _ hg _ hW
  apply pinch_of_zero_phase_edge ctx H hH hDiag hNe hKern V hV u v huv he
  obtain ⟨P,hP,hL,hR⟩ := r3_3B2_offdiag_proj_of_supp ctx.ω.matrix V u v c (by
    intro k a b x y a' b' x' y' h₀ h₁
    obtain ⟨d,m,hg₀,hw₀⟩ := siteA_boundary_nonzero g W h₀
    obtain ⟨d',l,hg₁,hw₁⟩ := siteA_boundary_nonzero g W h₁
    exact hCross k m l a a' d d'
      (fun h => hw₀ (congrFun (congrFun h (d,b)) (x,y)))
      (fun h => hw₁ (congrFun (congrFun h (d',b')) (x',y'))) hg₀ hg₁)
  exact r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern
    V hV u v huv P hP hL hR

/-- An adjoint phase edge can receive a common input through one old
row, with no return to that row from the other output. The old row
selector separates both sides of the comparison even when the other
output receives several old rows. -/
theorem r3_3B3_siteA_adjoint_pinch_of_single_old_row_edge (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (i j m : Qubit × B) (hij : i ≠ j) (he : H j i ≠ 0)
    (hAway : columnBlock (localLiftA g) j m = 0)
    (hCross : ∀ r, r ≠ m → ∀ s t, columnBlock (localLiftA g) i r ≠ 0 →
      columnBlock (localLiftA g) j s ≠ 0 → columnBlock (localCircuit w) r t ≠ 0 →
      columnBlock (localCircuit w) s t = 0) :
    let V := localLiftA g * localCircuit w
    ∀ a b, a ≠ b →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single a b 1) * V) = 0 := by
  let W := localCircuit w
  let G := localLiftA g
  let V := G * W
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hV := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
  obtain ⟨P,hP,hPick,hOther⟩ := pair_word_row_selectors ctx w (ctx.hG_unit _ hW).2 hPair m
  have hLeft (t : Qubit × B) (ht : columnBlock V j t ≠ 0) :
      columnBlock V i t = columnBlock G i m * columnBlock W m t := by
    have hex : ∃ s, columnBlock G j s ≠ 0 ∧ columnBlock W s t ≠ 0 := by
      by_contra! hz
      apply ht
      change columnBlock (G * W) j t = 0
      rw [columnBlock_product]
      apply Finset.sum_eq_zero
      intro s _
      by_cases he : columnBlock G j s = 0
      · rw [he,Matrix.zero_mul]
      · rw [hz s he,Matrix.mul_zero]
    obtain ⟨s,hg',hw'⟩ := hex
    change columnBlock (G * W) i t = _
    rw [columnBlock_product,Finset.sum_eq_single m]
    · intro r _ hr
      by_cases he : columnBlock G i r = 0
      · rw [he,Matrix.zero_mul]
      · by_cases hw : columnBlock W r t = 0
        · rw [hw,Matrix.mul_zero]
        · exact (hw' (hCross r hr s t he hg' hw)).elim
    · simp
  have hRight (t : Qubit × B) (ht : columnBlock W m t ≠ 0) :
      columnBlock V j t * P = 0 := by
    change columnBlock (G * W) j t * P = 0
    rw [columnBlock_product,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro s _
    by_cases he : s = m
    · subst s
      rw [hAway,Matrix.zero_mul,Matrix.zero_mul]
    · rw [Matrix.mul_assoc,(hOther s he t).resolve_left ht,Matrix.mul_zero]
  have hz : partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴᴴ) = 0 := by
    apply r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern Vᴴ hV i j hij P hP
    · rw [adjoint_readout,Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : columnBlock V j t = 0
      · simp [ht]
      · have hp : columnBlock V i t * P = columnBlock V i t := by
          rw [hLeft t ht,Matrix.mul_assoc,hPick t]
        have hp' := congrArg Matrix.conjTranspose hp
        simp only [Matrix.conjTranspose_mul,hP.eq] at hp'
        rw [← Matrix.mul_assoc P,← Matrix.mul_assoc P,hp']
    · rw [adjoint_readout,Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro t _
      by_cases hj : columnBlock V j t = 0
      · simp [hj]
      · by_cases hm : columnBlock W m t = 0
        · rw [hLeft t hj,hm,Matrix.mul_zero]
          simp
        · rw [Matrix.mul_assoc _ _ P,hRight t hm,Matrix.mul_zero]
  change ∀ a b : Qubit × B, a ≠ b →
    partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single a b 1) * V) = 0
  intro a b hab
  simpa only [Matrix.conjTranspose_conjTranspose] using
    pinch_of_zero_phase_edge ctx H hH hDiag hNe hKern Vᴴ hV i j hij he hz a b hab

open private split_or_local_disjoint from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private mul_at_local_column splitOrLocal_single_output from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close
open private isZNorm2_of_column_product_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master

omit [Nonempty B] in
private theorem split_or_local_row_separation
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (k i j : Qubit × B) (c d e : Qubit) (hij : i ≠ j)
    (hi : g (c,k) (d,i) ≠ 0) : g (c,k) (e,j) = 0 := by
  by_cases h : i ∈ S
  · obtain ⟨P⟩ := split_packet g hgr S hS i h
    have hc : c = P.color ∧ k = P.target d := by
      by_contra hz
      exact hi (by rw [P.leftColumn,if_neg hz])
    rw [hc.1,hc.2,P.row]
    simp [hij.symm]
  · obtain ⟨n,D,_,hD,hL⟩ := hS.1 i h
    have hk : k = n := by
      by_contra hz
      exact hi (by rw [hL,if_neg hz])
    subst k
    exact (r3_3B2_g_row_sat g hgr S hS).1 i h n D hD hL c e j hij.symm

omit [DecidableEq B] [Nonempty B] in
private theorem phase_neighbor_mem
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (c₀ : GraphComp H hH) (u v : Qubit × B) (hu : u ∈ compSet H hH c₀)
    (hvu : v ≠ u) (he : H v u ≠ 0) : v ∈ compSet H hH c₀ := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ v,((compOf_eq_iff H hH v u).mpr
    (Relation.ReflTransGen.single ⟨hvu,he⟩)).trans (Finset.mem_filter.mp hu).2⟩

omit [Nonempty B] in
private theorem phase_component_not_matching
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hDeg : ∀ i ∈ compSet H hH c₀, ∃ y, ∀ j, j ≠ i → j ≠ y → H j i = 0) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (compSet H hH c₀).card by omega)
  obtain ⟨j,hji⟩ := component_incident H hH c₀ (by omega) i hi
  have hij : i ≠ j := fun e => hji (by rw [← e,hDiag])
  have hj := phase_neighbor_mem H hH c₀ i j hi hij.symm hji
  obtain ⟨y,hy⟩ := hDeg i hi
  obtain ⟨z,hz⟩ := hDeg j hj
  have hjy : j = y := by
    by_contra h
    exact hji (hy j hij.symm h)
  have hij' := graphAdj_symm H hH (show graphAdj H j i from ⟨hij.symm,hji⟩)
  have hiz : i = z := by
    by_contra h
    exact hij'.2 (hz i hij h)
  have reach (k : Qubit × B) (hr : graphReach H i k) : k = i ∨ k = j := by
    induction hr with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      have he := (graphAdj_symm H hH hab).2
      rcases ih with rfl | rfl
      · right
        by_contra hn
        exact he (hy b hab.1.symm (fun h => hn (h.trans hjy.symm)))
      · left
        by_contra hn
        exact he (hz b hab.1.symm (fun h => hn (h.trans hiz.symm)))
  have hSub : compSet H hH c₀ ⊆ ({i,j} : Finset (Qubit × B)) := by
    intro k hk
    have hr := (compOf_eq_iff H hH i k).mp
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
    simpa using reach k hr
  have hLe := (Finset.card_le_card hSub).trans Finset.card_le_two
  omega

/-- Admitted split-or-local gates are closed under same-site
multiplication in the large-component equatorial regime. The conjugated
Z of the product can cross mediator labels only within the right factor's
split matching. The G16 structure would put the entire large phase graph
inside that matching. -/
theorem r3_3B3_split_or_local_mul (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (g R : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hR : localLiftA R ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (T : Set (Qubit × B)) (hT : IsR3SplitOrLocal R T) :
    ∃ S', IsR3SplitOrLocal (g * R) S' := by
  let A := g * R
  have hA : localLiftA A ∈ ctx.G := by
    rw [show A = g * R from rfl,← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ hR
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hRr := mul_eq_one_comm.mp (localLiftA_unitary_left R (ctx.hG_unit _ hR).1)
  let Z : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
    pauliZ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hZ : Z = Matrix.diagonal (fun p => pauliZ p.1 p.1) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;> simp [Z,pauliZ,Matrix.kroneckerMap_apply]
    · have hp : (a,i) ≠ (b,j) := fun h => hij (congrArg Prod.snd h)
      simp [Z,Matrix.kroneckerMap_apply,hij,hp]
  let C := gᴴ * Z * g
  have hZSep (i j : Qubit × B) (a b : Qubit) (hij : i ≠ j) :
      C (a,i) (b,j) = 0 := by
    dsimp only [C]
    rw [hZ,Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨c,k⟩ _
    rw [Matrix.diagonal_mul,Matrix.conjTranspose_apply]
    by_cases he : g (c,k) (a,i) = 0
    · simp [he]
    · simp [split_or_local_row_separation g hGr S hS k i j c a b hij he]
  have hForm : Aᴴ * Z * A = Rᴴ * (C * R) := by
    simp only [A,C,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hSupport (i : Qubit × B) : ∃ p, ∀ j, j ≠ i → j ≠ p →
      ∀ a b, (Aᴴ * Z * A) (a,i) (b,j) = 0 := by
    obtain ⟨p,hp⟩ := split_or_local_disjoint R hRr T hT i
    refine ⟨p,fun j hji hjp a b => ?_⟩
    rw [hForm,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨c,m⟩ _
    rcases hp j hji hjp m with hi | hj
    · simp [Matrix.conjTranspose_apply,hi]
    · have he : (C * R) (c,m) (b,j) = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        rintro ⟨d,n⟩ _
        by_cases hmn : m = n
        · subst n
          rw [hj,mul_zero]
        · rw [hZSep m n c d hmn,zero_mul]
      rw [he,mul_zero]
  have hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by
    rw [finrank_of_equatorial_slice _ hSlice]
    decide
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c₀ hCard A hA with hD | hG
  · exact ⟨_,(r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice
      c₀ hCard A hA (fun t => (hD t).1) (fun t => (hD t).2)).1⟩
  · obtain ⟨_,_,α,β,ε,δ,S',J,hα,_,_,hε,_,_,_,_,_,_,_,hLeft,_⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c₀ hCard A hA hG
    have hε' : (ε : ℂ) ≠ 0 := by rcases hε with h | h <;> simp [h]
    have hα' : ((α / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hα (by norm_num)
    exfalso
    apply phase_component_not_matching H hH hDiag c₀ hCard
    intro i hi
    obtain ⟨p,hp⟩ := hSupport i
    refine ⟨p,fun j hji hjp => ?_⟩
    by_contra he
    have hj := phase_neighbor_mem H hH c₀ i j hi hji he
    have he' := (graphAdj_symm H hH (show graphAdj H j i from ⟨hji,he⟩)).2
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    let Pc : CMatrix (Qubit × B) (Qubit × B) :=
      Matrix.diagonal fun x => if compOf H hH x = c₀ then (1 : ℂ) else 0
    have hPc : (1 : CMatrix Qubit Qubit) ⊗ₖ Pc =
        Matrix.diagonal (fun p => if compOf H hH p.2 = c₀ then (1 : ℂ) else 0) := by
      ext ⟨a,k⟩ ⟨b,l⟩
      by_cases hkl : k = l
      · subst l
        by_cases hab : a = b
        · subst b; simp [Pc,Matrix.kroneckerMap_apply]
        · have hz : (a,k) ≠ (b,k) := fun e => hab (congrArg Prod.fst e)
          simp [Pc,Matrix.kroneckerMap_apply,hab,hz]
      · have hz : (a,k) ≠ (b,l) := fun e => hkl (congrArg Prod.snd e)
        simp [Pc,Matrix.kroneckerMap_apply,hkl,hz]
    have hz := congrFun (congrFun hLeft (0,i)) (0,j)
    change (((1 : CMatrix Qubit Qubit) ⊗ₖ Pc) * (Aᴴ * Z * A)) (0,i) (0,j) = _ at hz
    rw [hPc,Matrix.diagonal_mul,hp j hji hjp 0 0,mul_zero] at hz
    have hz' : (ε : ℂ) * (((α / 2 : ℝ) : ℂ) * H i j) = 0 := by
      simpa [Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,hi',hj'] using hz.symm
    exact mul_ne_zero hε' (mul_ne_zero hα' he') hz'

/-- Any admitted label-local A transport whose destination is split by
the next admitted A letter has a computational qubit frame there. -/
theorem r3_3B3_siteA_local_before_split_ZNorm (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (g R : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hR : localLiftA R ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (T : Set (Qubit × B)) (hT : IsR3SplitOrLocal R T)
    (u m : Qubit × B) (hm : m ∈ S)
    (D : CMatrix Qubit Qubit) (hD : Dᴴ * D = 1)
    (hRow : ∀ b k a, R (b,k) (a,u) = if k = m then D b a else 0) :
    IsZNorm2 D := by
  obtain ⟨S',hS'⟩ := r3_3B3_split_or_local_mul ctx H hH hDiag hNe hKern hSlice
    c₀ hCard g R hg hR S hS T hT
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨P⟩ := split_packet g hGr S hS m hm
  apply isZNorm2_of_column_product_zero D hD
  by_cases h₀ : D 0 0 = 0
  · simp [h₀]
  by_cases h₁ : D 1 0 = 0
  · simp [h₁]
  have eval (d : Qubit) : (g * R) (P.color,P.target d) (0,u) = P.leftPhase d * D d 0 := by
    rw [mul_at_local_column g R u m D hRow]
    rw [Finset.sum_eq_single d]
    · simp [P.leftColumn]
    · intro e _ he
      have hn : P.target d ≠ P.target e := fun h => he (P.distinct h).symm
      simp [P.leftColumn,hn]
    · simp
  have he := splitOrLocal_single_output hS'
    (by rw [eval]; exact mul_ne_zero (phase_nonzero (P.leftUnit 0)) h₀)
    (by rw [eval]; exact mul_ne_zero (phase_nonzero (P.leftUnit 1)) h₁)
  exact (zero_ne_one (P.distinct he)).elim

open private siteA_product_entry from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private transport_two_local_columns localCircuit_append_siteA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

private theorem computational_to_unitary_ray_nonzero (ctx : QuantumContext B)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c : Qubit) (D : CMatrix Qubit Qubit) (hD : Dᴴ * D = 1) :
    (computationalRay c)ᴴ * ctx.ω.matrix * pairRayEmbedding D 0 ≠ 0 := by
  intro hz
  have hAt (b b' : Qubit) :
      ∑ a, ctx.ω.matrix (c,b) (a,b') * D a 0 = 0 := by
    have h := congrFun (congrFun hz b) b'
    fin_cases c <;> fin_cases b <;> fin_cases b' <;>
      simpa [computationalRay,pairRayEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply] using h
  have hEval (O : CMatrix Qubit Qubit) : ∑ a, sliceA_r3 ctx.ω.matrix O c a * D a 0 = 0 := by
    have h₀₀ := hAt 0 0
    have h₀₁ := hAt 0 1
    have h₁₀ := hAt 1 0
    have h₁₁ := hAt 1 1
    simp only [Fin.sum_univ_two] at h₀₀ h₀₁ h₁₀ h₁₁
    simp only [sliceA_r3,Fin.sum_univ_two]
    linear_combination O 0 0 * h₀₀ + O 1 0 * h₀₁ + O 0 1 * h₁₀ + O 1 1 * h₁₁
  have hKill (Y : CMatrix Qubit Qubit) (hY : Y ∈ sliceSubspaceA_r3 ctx.ω.matrix) :
      ∑ a, Y c a * D a 0 = 0 := by
    obtain ⟨O,hO⟩ := hY
    change sliceA_r3 ctx.ω.matrix O = Y at hO
    rw [← hO]
    exact hEval O
  have hd : D c 0 = 0 := by
    have h := hKill 1 ((hSlice 1).mpr (by simp))
    rw [Finset.sum_eq_single c] at h
    · simpa using h
    · intro a _ ha
      simp [ha.symm]
    · simp
  have hc : c ≠ 1-c := by fin_cases c <;> decide
  have he : D (1-c) 0 = 0 := by
    have h := hKill (Matrix.single c (1-c) 1) ((hSlice _).mpr (by
      fin_cases c <;> simp))
    rw [Finset.sum_eq_single (1-c)] at h
    · simpa using h
    · intro a _ ha
      simp [ha.symm]
    · simp
  apply unitary_column_ne_zero D hD 0
  funext a
  fin_cases c <;> fin_cases a <;> assumption

/-- With adjoint pinching, a paired-A tile cannot have one old leg split
to an exterior partner while its other leg stays local. Its two new
outputs would share just the source column, and the equatorial slice
detects a nonzero comparison between a computational and a local ray. -/
theorem r3_3B3_pairFixedA_no_mixed_split_local_of_adjoint
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (u m₀ m₁ : Qubit × B) (hA : Is3B3PairFixedAOn ctx w u m₀ m₁)
    (hm₀ : m₀ ∈ S) (hm₁ : m₁ ∉ S)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ i j, i ≠ j → partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) :
    False := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hWr := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hA
  obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  obtain ⟨P⟩ := split_packet g hGr S hS m₀ hm₀
  obtain ⟨n,D,hD,hDr,hLoc⟩ := hS.1 m₁ hm₁
  have hPn : P.partner ≠ m₁ := by
    intro he
    have h (e : Qubit) : P.target e = n := by
      by_contra hz
      have hp : g (1-P.color,P.target e) (e,P.partner) ≠ 0 := by
        simpa [P.rightColumn] using phase_nonzero (P.rightUnit e)
      exact hp (by rw [he,hLoc,if_neg hz])
    exact zero_ne_one (P.distinct ((h 0).trans (h 1).symm))
  have hAway (s : Qubit × B) (hs : s = u ∨ s = v) : columnBlock W P.partner s = 0 := by
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a,b⟩ p
    rcases hs with rfl | rfl
    · simp [W,hu,P.different,hPn]
    · simp [W,hv,P.different,hPn]
  have hZ := r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hPair g hg S hS u m₀ P.partner P.color P.target
    (fun he => zero_ne_one (P.distinct he)) P.leftPhase P.rightPhase
    (fun d => phase_nonzero (P.leftUnit d)) P.row U hU L₀ hL₀
    (fun a b p => by simp [hu]) (fun a b p => congrFun (congrFun (hAway u (Or.inl rfl)) (a,b)) p)
  obtain ⟨d,A₀,_,hA₀,_,hRow₀,_⟩ := r3_3B3_pairFixedA_computational_rows ctx w hMem
    u m₀ m₁ v hm hvu U J hU hJ hZ L₀ L₁ hComp hu hv
  have hb₀ := (split_packet_exclusive_blocks W g m₀ u P d A₀ hRow₀
    (fun b p => congrFun (congrFun (hAway u (Or.inl rfl)) (d,b)) p)).1
  have hNoV : columnBlock V (P.target d) v = 0 :=
    split_packet_block_eq_zero W P d v (fun b p => by simp [W,hRow₀,hvu]) (hAway v (Or.inr rfl))
  have hSat := (r3_3B2_g_row_sat g hGr S hS).1 m₁ hm₁ n D hDr hLoc
  have hn : P.target d ≠ n := by
    intro h
    have hp : g (P.color,P.target d) (d,m₀) ≠ 0 := by
      simpa [P.leftColumn] using phase_nonzero (P.leftUnit d)
    exact hp (h.symm ▸ hSat P.color d m₀ hm)
  have hEntry (a b : Qubit) (p : Path) (s : Qubit × B) :
      V ((a,b),n) (p,s) = ∑ e, D a e * W ((e,b),m₁) (p,s) := by
    change (localLiftA g * W) ((a,b),n) (p,s) = _
    rw [siteA_product_entry]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single m₁]
    · simp [hLoc]
    · intro k _ hk
      rw [hSat a e k hk,zero_mul]
    · simp
  have hb₁ : columnBlock V n u = pairRayEmbedding (D * U) 0 * L₁ := by
    ext ⟨a,b⟩ p
    change V ((a,b),n) (p,u) = _
    rw [hEntry,pairRayEmbedding_mul,Matrix.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by simp [W,hu,hm.symm,mul_assoc]
  have hUnit : (D * U)ᴴ * (D * U) = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,hD,
      Matrix.one_mul,hU]
  have hOldSat := paired_on_row_saturation w hWr m₁ u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
    (fun a b p => by simp [hu,hm.symm])
    (fun a b p => by simp [hv,hm.symm,Matrix.neg_mul,Matrix.neg_apply])
  obtain ⟨t,htu,ht₀,ht₁⟩ := adjoint_cross_has_common_rival ctx.ω.matrix V u (P.target d) n
    (computationalRay P.color) (pairRayEmbedding (D * U) 0) _ _
    (scaled_coisometry A₀ hA₀ _ (P.leftUnit d)) hL₁
    (computational_to_unitary_ray_nonzero ctx hSlice P.color _ hUnit) hb₀ hb₁ (hAdj _ _ hn)
  have htv : t ≠ v := fun he => ht₀ (he.symm ▸ hNoV)
  apply ht₁
  apply columnBlock_eq_zero_of_entries
  rintro ⟨a,b⟩ p
  rw [hEntry]
  apply Finset.sum_eq_zero
  intro e _
  rw [show W ((e,b),m₁) (p,t) = 0 from congrFun (congrFun (hOldSat t htu htv) (e,b)) p,mul_zero]

/-- Every paired-A column in a mixed prefix lands in Type 1 or paired-A
under an admitted A append once the forward and adjoint matter readouts
pinch. The statement includes local legs within a gate that splits other
tiles, a pair re-merged by one splitter, and two exterior split legs. -/
theorem r3_3B3_siteA_step_pairFixedA_of_pinches
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hA : Is3B3PairFixedA ctx w u)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ i j, i ≠ j → partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ i j, i ≠ j → partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) :
    Is3B3T1 ctx (w ++ [.siteA g]) u ∨ Is3B3PairFixedA ctx (w ++ [.siteA g]) u := by
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,hEq,hu,hv⟩ := hA
  have hOn : Is3B3PairFixedAOn ctx w u m₀ m₁ :=
    ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,hEq,hu,hv⟩
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hMixed (m l : Qubit × B) (h : Is3B3PairFixedAOn ctx w u m l) (hm : m ∈ S) (hl : l ∉ S) :
      False := r3_3B3_pairFixedA_no_mixed_split_local_of_adjoint ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hSliceA w hMem hPair g hg S hS u m l h hm hl hAdj
  by_cases hm₀ : m₀ ∈ S
  · by_cases hm₁ : m₁ ∈ S
    · obtain ⟨P⟩ := split_packet g hGr S hS m₀ hm₀
      by_cases hj : P.partner = m₁
      · left
        have hMem' (l : LocalLetter B) (hl : l ∈ w ++ [.siteA g]) : l.toMatrix ∈ ctx.G := by
          rcases List.mem_append.mp hl with h | h
          · exact hMem l h
          · rw [List.mem_singleton.mp h]
            exact hg
        exact r3_3B3_internal_split_type1_of_forward ctx
          (finrank_of_equatorial_slice _ hSliceA) hEqA hEqB w g hMem' u v m₀ m₁ hm U J hU hJ
          L₀ L₁ hComp hEq hu hv P.color P.target P.distinct P.leftPhase P.rightPhase
          P.leftUnit P.rightUnit P.opposite P.leftColumn
          (by simpa only [hj] using P.rightColumn) (hFwd u v hvu.symm)
      · right
        apply r3_3B3_siteA_step_pairFixedA_exterior_of_pinches ctx H hH hDiag hNe hKern c₀ hCard
          hEqA hEqB hSliceA hSliceB w hMem hPair g hg S hS u m₀ m₁ hOn hm₀ hm₁ _ hFwd hAdj
        intro k a a' d e hk
        have ht : k = P.target d := by
          by_contra h
          exact hk (by simp [P.leftColumn,h])
        rw [ht,P.row]
        have hrev : m₁ ≠ P.partner := fun e => hj e.symm
        simp [hm.symm,hrev]
    · exact (hMixed m₀ m₁ hOn hm₀ hm₁).elim
  · by_cases hm₁ : m₁ ∈ S
    · exact (hMixed m₁ m₀ (paired_on_symm ctx w u m₀ m₁ hOn) hm₁ hm₀).elim
    · right
      obtain ⟨n₀,D₀,hD₀,hD₀r,hLoc₀⟩ := hS.1 m₀ hm₀
      obtain ⟨n₁,D₁,hD₁,_,hLoc₁⟩ := hS.1 m₁ hm₁
      have hn : n₀ ≠ n₁ := by
        intro he
        have h0 (a d : Qubit) : D₁ a d = 0 := by
          have hh := (r3_3B2_g_row_sat g hGr S hS).1 m₀ hm₀ n₀ D₀ hD₀r hLoc₀ a d m₁ hm.symm
          rw [he,hLoc₁,if_pos rfl] at hh
          exact hh
        rw [show D₁ = 0 from Matrix.ext h0,Matrix.mul_zero] at hD₁
        exact zero_ne_one hD₁
      have hUnit (D : CMatrix Qubit Qubit) (hD : Dᴴ * D = 1) : (D * U)ᴴ * (D * U) = 1 := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,hD,Matrix.one_mul,hU]
      have hu' := transport_two_local_columns w u m₀ m₁ n₀ n₁ hm hn g D₀ D₁ U 0 L₀ L₁ hLoc₀ hLoc₁ hu
      have hv' := transport_two_local_columns w v m₀ m₁ n₀ n₁ hm hn g D₀ D₁ U 1 (J * L₀) (-(J * L₁))
        hLoc₀ hLoc₁ (by simpa only [Matrix.neg_apply,mul_neg] using hv)
      exact r3_3B3_pairFixedA_of_local_transport ctx _ u v n₀ n₁ hn hvu (D₀ * U) (D₁ * U)
        J (hUnit _ hD₀) (hUnit _ hD₁) hJ L₀ L₁ hComp hEq hu'
        (by simpa only [Matrix.neg_apply,mul_neg] using hv')
        (by rw [localCircuit_append_siteA]; exact hFwd u v hvu.symm)

/-- The remaining mixed split columns after the paired-A transition is
discharged. On the paired prefix these columns lie in the paired-B or
Type 4 alternatives, with internal paired splits already covered. -/
def Is3B3ResidualSplitColumnsExceptPairA (ctx : QuantumContext B) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let V := localLiftA g * localCircuit w
      (∀ i j : Qubit × B, i ≠ j →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) →
      (∀ i j : Qubit × B, i ≠ j →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) →
      ∀ u, ¬ Is3B3T1 ctx w u → ¬ Is3B3PairFixedA ctx w u →
        ¬ Is3B3InternalSplitColumnA ctx w g u →
        Is3B3T1 ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedA ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedB ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx.swap ((w ++ [LocalLetter.siteA g]).map LocalLetter.swap) u

private theorem residual_split_columns_of_remaining_tiles
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hRemaining : Is3B3ResidualSplitColumnsExceptPairA ctx) :
    Is3B3ResidualSplitColumnsA ctx := by
  intro w hw hPair hMixed g hg hGenuine S hS
  dsimp only
  intro hF hA u hu hInternal
  by_cases h : Is3B3PairFixedA ctx w u
  · rcases r3_3B3_siteA_step_pairFixedA_of_pinches ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB hSliceA hSliceB w hw.1 hPair g hg S hS u h hF hA with hT | hP
    · exact Or.inl hT
    · exact Or.inr (Or.inl hP)
  · exact hRemaining w hw hPair hMixed g hg hGenuine S hS hF hA u hu h hInternal

/-- The full Class 3B PPT return with the paired-A transition discharged
on both orientations. The two pinching and two remaining-tile premises
are the open inputs to this dispatch. -/
theorem r3_3B_full_word_ppt_of_pinching_and_remaining_tiles
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hPinchA : Is3B3MixedSplitPinchingA ctx) (hPinchB : Is3B3MixedSplitPinchingA ctx.swap)
    (hRemainingA : Is3B3ResidualSplitColumnsExceptPairA ctx)
    (hRemainingB : Is3B3ResidualSplitColumnsExceptPairA ctx.swap)
    (w : List (LocalLetter B)) (hLegal : Is3B3LegalWord ctx w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit w * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit w)ᴴ))).PosSemidef := by
  have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
  apply r3_3B_full_word_ppt_of_pinching_and_residual ctx H hH hDiag hNe hKern c₀ hCard
    hEqA hEqB hSliceA hSliceB hPinchA hPinchB
  · exact residual_split_columns_of_remaining_tiles ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB hSliceA ((hSliceB 1).mpr (by simp)) hRemainingA
  · exact residual_split_columns_of_remaining_tiles ctx.swap H hH hDiag hNe
      (fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)) c₀ hCard
      hEqB hEqA hSliceB (by rw [hSwap]; exact (hSliceA 1).mpr (by simp)) hRemainingB
  · exact hLegal
  · exact hρ

/-- The two-slot pinching argument can be confined to one large phase
component. Row capacity and orthogonality need only hold among
contributors whose input labels belong to that component. -/
theorem r3_3B3_pinch_of_two_slot_support_on_component (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (hColumns : ∀ u ∈ compSet H hH c₀, ∃ k l, ∀ m, columnBlock V m u ≠ 0 → m = k ∨ m = l)
    (hRows : ∀ k, ∃ u v, ∀ t ∈ compSet H hH c₀, columnBlock V k t ≠ 0 → t = u ∨ t = v)
    (hOrth : ∀ k u v, u ∈ compSet H hH c₀ → v ∈ compSet H hH c₀ → u ≠ v →
      (columnBlock V k v)ᴴ * columnBlock V k u = 0) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  obtain ⟨C,hC,hOff,_⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern V hV
  have hC₀ : C = 0 := by
    by_contra hc
    apply phase_component_not_matching H hH hDiag c₀ hCard
    intro u hu
    obtain ⟨k,l,hCol⟩ := hColumns u hu
    have hSlot : ∃ t, ∀ v ∈ compSet H hH c₀, v ≠ u → v ≠ t →
        columnBlock V k u = 0 ∨ columnBlock V k v = 0 := by
      by_cases hk : columnBlock V k u = 0
      · exact ⟨u,fun _ _ _ _ => Or.inl hk⟩
      obtain ⟨x,y,hRow⟩ := hRows k
      rcases hRow u hu hk with hx | hy
      · refine ⟨y,fun v hv hne hv' => Or.inr ?_⟩
        by_contra hz
        exact (hRow v hv hz).elim (fun he => hne (he.trans hx.symm)) hv'
      · refine ⟨x,fun v hv hne hv' => Or.inr ?_⟩
        by_contra hz
        exact (hRow v hv hz).elim hv' (fun he => hne (he.trans hy.symm))
    obtain ⟨t,ht⟩ := hSlot
    refine ⟨t,fun v hne hvt => ?_⟩
    by_contra he
    have hv := phase_neighbor_mem H hH c₀ u v hu hne he
    have hAway (m : Qubit × B) (hm : m ≠ l) :
        columnBlock V m u = 0 ∨ columnBlock V m v = 0 := by
      by_cases hz : columnBlock V m u = 0
      · exact Or.inl hz
      have hm' := (hCol m hz).resolve_right hm
      rw [hm']
      exact ht v hv hne hvt
    have hz := sole_overlap_response ctx.ω.matrix V u v l hAway
      (hOrth l u v hu hv hne.symm) C (H v u) hC (hOff u v hne.symm)
    rw [hOff u v hne.symm] at hz
    exact he ((smul_eq_zero.mp hz).resolve_right hc)
  intro i j hij
  rw [hOff i j hij,hC₀,smul_zero]

/-- Forward pinching when the large phase component is supported by
paired-A columns whose reached rows split exteriorly. Columns outside
the phase component may have other types. -/
theorem r3_3B3_siteA_forward_pinch_of_pairedA_phase_component
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (hA : ∀ u ∈ compSet H hH c₀, Is3B3PairFixedA ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S)
    (hSplit : ∀ u ∈ compSet H hH c₀, ∀ k,
      columnBlock (localCircuit w) k u ≠ 0 → k ∈ S)
    (hExterior : ∀ u ∈ compSet H hH c₀, ∀ m j, m ≠ j →
      (∃ k a a' d d', g (a,k) (d,m) ≠ 0 ∧ g (a',k) (d',j) ≠ 0) →
      columnBlock (localCircuit w) m u = 0 ∨ columnBlock (localCircuit w) j u = 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hV := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hColor (n : Qubit × B) (a : Qubit) :
      ∃ t, ∀ s ∈ compSet H hH c₀, s ≠ t → ∀ b p, V ((a,b),n) (p,s) = 0 := by
    by_cases h : ∃ s ∈ compSet H hH c₀, ∃ b p, V ((a,b),n) (p,s) ≠ 0
    · obtain ⟨s,hs,b,p,he⟩ := h
      obtain ⟨d,m,hg',hw⟩ := siteA_boundary_nonzero g W he
      have hHit : columnBlock W m s ≠ 0 := fun hz => hw (congrFun (congrFun hz (d,b)) p)
      obtain ⟨P⟩ := split_packet g hGr S hS m (hSplit s hs m hHit)
      have hc : a = P.color ∧ n = P.target d := by
        by_contra hn
        exact hg' (by rw [P.leftColumn,if_neg hn])
      obtain ⟨t,K,_,ht⟩ := selected_pair_rival_row ctx H hH hDiag hNe hKern c₀ hCard hEq
        w hMem hPair g hg S hS P.partner s P.flip (hA s hs) hHit
        ((hExterior s hs m P.partner P.different.symm P.shares_target).resolve_left hHit) d
      refine ⟨t,fun r _ hr b' p' => ?_⟩
      change (localLiftA g * W) ((a,b'),n) (p',r) = 0
      rw [hc.2,siteA_split_selected_entry W g (P.target d) m P.partner P.color d
        (P.leftPhase d) (P.rightPhase d) (P.row d),if_pos hc.1]
      have hz : W ((d,b'),m) (p',r) = 0 := (ht b' p' r).trans (if_neg hr)
      rw [hz,mul_zero]
    · exact ⟨n,fun s hs _ b p => by_contra fun he => h ⟨s,hs,b,p,he⟩⟩
  apply r3_3B3_pinch_of_two_slot_support_on_component ctx H hH hDiag hNe hKern c₀ hCard V hV
  · intro u hu
    exact (exterior_pair_column_slots ctx H hH hDiag hNe hKern c₀ hCard hEq
      w hMem hPair g hg S hS u (hExterior u hu) (hA u hu) (hSplit u hu)).1
  · intro n
    obtain ⟨u,hu⟩ := hColor n 0
    obtain ⟨v,hv⟩ := hColor n 1
    refine ⟨u,v,fun t ht hnt => ?_⟩
    by_contra! h
    apply hnt
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a,b⟩ p
    fin_cases a
    · exact hu t ht h.1 b p
    · exact hv t ht h.2 b p
  · intro k u v hu hv huv
    ext p q
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    obtain ⟨t,ht⟩ := hColor k a
    by_cases h : u = t
    · have he : v ≠ t := fun he => huv (h.trans he.symm)
      simp [Matrix.conjTranspose_apply,columnBlock,ht v hv he]
    · simp [Matrix.conjTranspose_apply,columnBlock,ht u hu h]

omit [Fintype B] [Nonempty B] in
private theorem split_packet_cross_labels
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))}
    {m : Qubit × B} (P : SplitPacket g m) (k j : Qubit × B)
    (a a' d e : Qubit) (hj : j ≠ m)
    (h₀ : g (a,k) (d,m) ≠ 0) (h₁ : g (a',k) (e,j) ≠ 0) :
    a = P.color ∧ a' = 1-P.color ∧ j = P.partner := by
  have hc : a = P.color ∧ k = P.target d := by
    by_contra h
    exact h₀ (by rw [P.leftColumn,if_neg h])
  refine ⟨hc.1,?_⟩
  have hh : a' ≠ P.color ∧ j = P.partner := by
    by_contra h
    apply h₁
    rw [hc.2,P.row]
    by_cases ha : a' = P.color
    · simp [ha,hj]
    · have hz : j ≠ P.partner := fun he => h ⟨ha,he⟩
      simp [ha,hz]
  refine ⟨?_,hh.2⟩
  generalize P.color = c at hh ⊢
  fin_cases c <;> fin_cases a' <;> simp_all

/-- The forward coefficient vanishes for a prefix made of paired-B
tiles, even with exterior split routes. A nonzero phase edge between
different tiles must use both old legs of its first tile. The rival
at one leg has two orthogonal B rays, of which at most one can carry
a phase edge while the strict coefficient is nonzero. -/
theorem r3_3B3_siteA_forward_pinch_of_pairedB_prefix (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hB : ∀ u, Is3B3PairFixedB ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hS : IsR3SplitOrLocal g S) :
    let V := localLiftA g * localCircuit w
    ∀ i j, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  let W' := localCircuit (w.map LocalLetter.swap)
  let V := localLiftA g * W
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hV := ctx.hG_mul _ hg _ hW
  have hWr := (ctx.hG_unit _ hW).2
  have hWr' := (ctx.swap.hG_unit _
    (localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx _ hMem))).2
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hBlock (k r : Qubit × B) :
      columnBlock W' k r = (columnBlock W k r).submatrix
        (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit) := by
    rw [show W' = swapWholeMatrix W from (localCircuit_swap w).symm]
    rfl
  have hZero (k r : Qubit × B) (h : columnBlock W' k r = 0) : columnBlock W k r = 0 := by
    rw [hBlock] at h
    exact Matrix.ext fun p q => congrFun (congrFun h (p.2,p.1)) (q.2,q.1)
  have hOne (m j k : Qubit × B) (a b d e : Qubit)
      (hNot : m ∉ S) (hjm : j ≠ m)
      (h₀ : g (a,k) (d,m) ≠ 0) (h₁ : g (b,k) (e,j) ≠ 0) : False := by
    obtain ⟨n,D,_,hD,hLoc⟩ := hS.1 m hNot
    have hk : k = n := by
      by_contra he
      exact h₀ (by simp [hLoc,he])
    subst k
    exact h₁ ((r3_3B2_g_row_sat g hGr S hS).1 m hNot n D hD hLoc b e j hjm)
  apply (r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hCard V hV ?_).1
  intro C _ hC hOff
  have hInc (a b : Qubit × B) (he : H b a ≠ 0) : a ≠ b :=
    fun h => he (by rw [← h,hDiag])
  have hBreak (a b : Qubit × B) (he : H b a ≠ 0)
      (hz : ∀ i j, i ≠ j → partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) :
      False := by
    have ht := hz a b (hInc a b he)
    rw [hOff a b (hInc a b he)] at ht
    exact he ((smul_eq_zero.mp ht).resolve_right hC)
  have hBundle (u : Qubit × B) :
      ∃ m l v, v ≠ u ∧
        (∀ k, columnBlock W k u ≠ 0 → k = m ∨ k = l) ∧
        (∀ k, (k = m ∨ k = l) → ∀ r, r ≠ u → r ≠ v → columnBlock W k r = 0) ∧
        (∀ a b, H a u ≠ 0 → H b v ≠ 0 → False) := by
    obtain ⟨m,l,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hB u
    obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
    refine ⟨m,l,v,hvu,?_,?_,?_⟩
    · intro k hk
      by_contra! h
      exact hk (hZero k u (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => by simp [W',hu,h.1,h.2]))
    · intro k hk r hru hrv
      rcases hk with he | he
      · subst k
        exact hZero m r (paired_on_row_saturation _ hWr' m u v hvu U J L₀ hU hJ hL₀
          (fun a b p => by simp [hu]) (fun a b p => by simp [hv]) r hru hrv)
      · subst k
        exact hZero l r (paired_on_row_saturation _ hWr' l u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
          (fun a b p => by simp [hu,hm.symm])
          (fun a b p => by simp [hv,hm.symm,Matrix.neg_mul,Matrix.neg_apply]) r hru hrv)
    · intro a b ha hb
      exact hBreak u a ha (r3_3B3_siteA_forward_pinch_of_pairedB_edges ctx H hH hDiag hNe hKern
        w hMem g hg u v a b m l ha hb U J hU L₀ L₁ hu hv)
  intro u
  obtain ⟨m,l,v,hvu,hRoute,hSat,hPairEdge⟩ := hBundle u
  have hKill (r : Qubit × B) (hru : r ≠ u) (he : H r u ≠ 0)
      (hSkip : ∀ k j a b d e, columnBlock W j r ≠ 0 →
        g (a,k) (d,m) ≠ 0 → g (b,k) (e,j) ≠ 0 → False) : False := by
    have hrv : r ≠ v := by
      intro hn
      subst r
      exact hPairEdge v u he (graphAdj_symm H hH (show graphAdj H v u from ⟨hvu,he⟩)).2
    have hOut (k j : Qubit × B) (hk : columnBlock W k u ≠ 0)
        (hj : columnBlock W j r ≠ 0) : j ≠ k := by
      rintro rfl
      exact hj (hSat j (hRoute j hk) r hru hrv)
    have rule (c : Qubit)
        (hl : ∀ k j a b d e, j ≠ l →
          g (a,k) (d,l) ≠ 0 → g (b,k) (e,j) ≠ 0 → a = c ∧ b = 1-c) :
        False := by
      apply hBreak u r he
      apply r3_3B3_siteA_forward_pinch_of_crossing_edge ctx H hH hDiag hNe hKern W hW g hg
        u r hru.symm he c
      intro k x y a b d e hu hr h₀ h₁
      have hx := hOut x y hu hr
      rcases hRoute x hu with rfl | rfl
      · exact (hSkip k y a b d e hr h₀ h₁).elim
      · exact hl k y a b d e hx h₀ h₁
    by_cases hlS : l ∈ S
    · obtain ⟨P⟩ := split_packet g hGr S hS l hlS
      exact rule P.color (fun k j a b d e hj h₀ h₁ =>
        let h := split_packet_cross_labels P k j a b d e hj h₀ h₁
        ⟨h.1,h.2.1⟩)
    · exact rule 0 (fun k j a b d e hj h₀ h₁ => (hOne l j k a b d e hlS hj h₀ h₁).elim)
  by_cases hmS : m ∈ S
  · obtain ⟨P⟩ := split_packet g hGr S hS m hmS
    obtain ⟨t,a,b,p,ht⟩ : ∃ t a b p, W ((a,b),P.partner) (p,t) ≠ 0 := by
      by_contra! hz
      have he := congrFun (congrFun hWr ((0,0),P.partner)) ((0,0),P.partner)
      have hz' (x : Whole (Qubit × B)) : localCircuit w ((0,0),P.partner) x = 0 :=
        hz x.2 0 0 x.1
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hz'] at he
    obtain ⟨k₀,k₁,t',htt',hRoute',hSat',hPairEdge'⟩ := hBundle t
    have htHit : columnBlock W P.partner t ≠ 0 := fun hz => ht (congrFun (congrFun hz (a,b)) p)
    let inc := ∃ x, H x t ≠ 0
    refine ⟨if inc then t else t',fun r hru hrt => ?_⟩
    by_contra he
    apply hKill r hru he
    intro k j a b d e hr h₀ h₁
    have hj : j ≠ m := by
      intro h
      subst j
      by_cases hr' : r = v
      · exact hPairEdge r u he
          (hr'.symm ▸ (graphAdj_symm H hH (show graphAdj H r u from ⟨hru,he⟩)).2)
      · exact hr (hSat m (Or.inl rfl) r hru hr')
    have hj' := (split_packet_cross_labels P k j a b d e hj h₀ h₁).2.2
    subst j
    have hBack := (graphAdj_symm H hH (show graphAdj H r u from ⟨hru,he⟩)).2
    by_cases h : inc
    · have hn : r ≠ t := by simpa [h] using hrt
      by_cases he' : r = t'
      · obtain ⟨x,hx⟩ := h
        exact hPairEdge' x u hx (by simpa only [he'] using hBack)
      · exact hr (hSat' P.partner (hRoute' P.partner htHit) r hn he')
    · have hn : r ≠ t' := by simpa [h] using hrt
      by_cases he' : r = t
      · exact h ⟨u,by simpa only [he'] using hBack⟩
      · exact hr (hSat' P.partner (hRoute' P.partner htHit) r he' hn)
  · refine ⟨u,fun r hru _ => ?_⟩
    by_contra he
    apply hKill r hru he
    intro k j a b d e hr h₀ h₁
    have hj : j ≠ m := by
      intro h
      subst j
      by_cases hr' : r = v
      · exact hPairEdge r u he
          (hr'.symm ▸ (graphAdj_symm H hH (show graphAdj H r u from ⟨hru,he⟩)).2)
      · exact hr (hSat m (Or.inl rfl) r hru hr')
    exact hOne m j k a b d e hmS hj h₀ h₁

/-- Restricted support on the outputs of one large phase component
suffices to kill the adjoint coefficient by the same matching argument. -/
theorem r3_3B3_adjoint_pinch_of_two_slot_support_on_component (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (hRows : ∀ k ∈ compSet H hH c₀, ∃ u v, ∀ t, columnBlock V k t ≠ 0 → t = u ∨ t = v)
    (hColumns : ∀ u, ∃ k l, ∀ m ∈ compSet H hH c₀, columnBlock V m u ≠ 0 → m = k ∨ m = l)
    (hOrth : ∀ u k l, k ∈ compSet H hH c₀ → l ∈ compSet H hH c₀ → k ≠ l →
      columnBlock V l u * (columnBlock V k u)ᴴ = 0) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0 := by
  have hBlock (k u : Qubit × B) : columnBlock Vᴴ k u ≠ 0 ↔ columnBlock V u k ≠ 0 := by
    rw [columnBlock_adjoint]
    simp
  intro i j hij
  have h := r3_3B3_pinch_of_two_slot_support_on_component ctx H hH hDiag hNe hKern c₀ hCard
    Vᴴ (ctx.hG_adj _ hV)
    (fun k hk => by simpa only [hBlock] using hRows k hk)
    (fun u => by simpa only [hBlock] using hColumns u)
    (by
      intro u k l hk hl hkl
      simpa only [columnBlock_adjoint,Matrix.conjTranspose_conjTranspose] using hOrth u k l hk hl hkl)
    i j hij
  simpa only [Matrix.conjTranspose_conjTranspose] using h

/-- Every legal run of letters on the same site is represented by one
admitted split-or-local gate. This includes runs with a mixture of local
letters and genuine splits. -/
theorem r3_3B3_siteA_run_split_or_local (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hLegal : Is3B3LegalWord ctx w)
    (hSite : ∀ l ∈ w, ∃ g, l = LocalLetter.siteA g) :
    ∃ g S, localCircuit w = localLiftA g ∧ localLiftA g ∈ ctx.G ∧ IsR3SplitOrLocal g S := by
  induction w with
  | nil =>
    refine ⟨1,∅,?_,?_,?_,?_⟩
    · rw [localLiftA_one]
      rfl
    · rw [localLiftA_one]
      exact ctx.hG_one
    · intro m _
      refine ⟨m,1,by simp,by simp,?_⟩
      intro b k a
      by_cases hk : k = m <;> simp [Matrix.one_apply,hk,Prod.ext_iff]
    · intro m hm
      exact (Set.notMem_empty m hm).elim
  | cons l w ih =>
    have hTail : Is3B3LegalWord ctx w := ⟨
      fun l' h => hLegal.1 l' (List.mem_cons_of_mem _ h),
      fun g h => hLegal.2.1 g (List.mem_cons_of_mem _ h),
      fun g h => hLegal.2.2 g (List.mem_cons_of_mem _ h)⟩
    obtain ⟨A,S,hA,hAG,hS⟩ := ih hTail (fun l' h => hSite l' (List.mem_cons_of_mem _ h))
    obtain ⟨g,rfl⟩ := hSite l (List.mem_cons_self ..)
    obtain ⟨T,hT⟩ := hLegal.2.1 g (List.mem_cons_self ..)
    have hg := hLegal.1 _ (List.mem_cons_self ..)
    obtain ⟨U,hU⟩ := r3_3B3_split_or_local_mul ctx H hH hDiag hNe hKern hSlice c₀ hCard
      A g hAG hg S hS T hT
    refine ⟨A * g,U,?_,?_,hU⟩
    · change localCircuit w * localLiftA g = _
      rw [hA,HeadlineShadowGQFTExclusion.localLiftA_mul]
    · rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hAG _ hg

section ComputationalSupport

/-- A matrix with at most one nonzero entry in each computational row
has diagonal compressed populations for every matter matrix. -/
theorem signedPerm_compressedEffect_diagonal {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M))
    (hRow : ∀ r i j, i ≠ j → W r i = 0 ∨ W r j = 0)
    (k i j : M) (hij : i ≠ j) : compressedEffect ω W k i j = 0 := by
  have hProj : (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ) =
      Matrix.diagonal (fun r : Whole M => (Pi.single k (1 : ℂ) : M → ℂ) r.2) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_single, Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul]
  unfold compressedEffect
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [hProj, Matrix.mul_assoc, Matrix.mul_apply]
  suffices hs : ∑ r : Whole M, Wᴴ (q, i) r *
      (Matrix.diagonal (fun x : Whole M => (Pi.single k (1 : ℂ) : M → ℂ) x.2) * W) r (p, j) = 0 by
    rw [hs, mul_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  rcases hRow r (q, i) (p, j) (fun h => hij (congrArg Prod.snd h)) with h | h
  · simp only [h, star_zero, zero_mul]
  · simp only [h, mul_zero]

/-- In the split-or-local form, the split columns already have a single
computational destination. Only the unsplit two-dimensional blocks need
the diagonal or anti-diagonal condition. -/
def IsR3ZNormGate {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ S : Set M, IsR3SplitOrLocal g S ∧
    ∀ u ∉ S, ∃ (v : M) (U : CMatrix Qubit Qubit), IsZNorm2 U ∧
      ∀ b k a, g (b, k) (a, u) = if k = v then U b a else 0

private theorem r3_zNormGate_column_support {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : IsR3ZNormGate g) :
    ∀ x, ∃ y, ∀ z, z ≠ y → g z x = 0 := by
  obtain ⟨S, hS, hZ⟩ := hg
  rintro ⟨a, u⟩
  by_cases hu : u ∈ S
  · obtain ⟨_, c, v₀, v₁, _, _, _, _, _, _, _, _, _, _, _, _, h₀, h₁, _, _⟩ := hS.2 u hu
    fin_cases a
    · refine ⟨(c, v₀), fun ⟨b, k⟩ h => ?_⟩
      change g (b, k) (0, u) = 0
      rw [h₀, if_neg (fun e => h (Prod.ext e.1 e.2))]
    · refine ⟨(c, v₁), fun ⟨b, k⟩ h => ?_⟩
      change g (b, k) (1, u) = 0
      rw [h₁, if_neg (fun e => h (Prod.ext e.1 e.2))]
  · obtain ⟨v, U, hU, h⟩ := hZ u hu
    rcases hU with ⟨h₀₀, h₁₁⟩ | ⟨h₀₁, h₁₀⟩
    · refine ⟨(1 - a, v), ?_⟩
      rintro ⟨b, k⟩ hne
      by_cases hk : k = v
      · subst k
        fin_cases a <;> fin_cases b <;> simp_all
      · simp [h, hk]
    · refine ⟨(a, v), ?_⟩
      rintro ⟨b, k⟩ hne
      by_cases hk : k = v
      · subst k
        fin_cases a <;> fin_cases b <;> simp_all
      · simp [h, hk]

omit [Nonempty B] in
private theorem r3_zNormLetter_column_support (l : LocalLetter B)
    (hl : match l with | .siteA g | .siteB g => IsR3ZNormGate g) :
    ∀ x, ∃ y, ∀ z, z ≠ y → l.toMatrix z x = 0 := by
  rintro ⟨⟨a, b⟩, k⟩
  cases l with
  | siteA g =>
    obtain ⟨⟨c, m⟩, hm⟩ := r3_zNormGate_column_support g hl (a, k)
    refine ⟨((c, b), m), ?_⟩
    rintro ⟨⟨d, e⟩, n⟩ hne
    by_cases he : e = b
    · subst e
      exact by simpa [LocalLetter.toMatrix] using hm (d, n) (by
        intro h; cases h; exact hne rfl)
    · simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply, he]
  | siteB g =>
    obtain ⟨⟨c, m⟩, hm⟩ := r3_zNormGate_column_support g hl (b, k)
    refine ⟨((a, c), m), ?_⟩
    rintro ⟨⟨d, e⟩, n⟩ hne
    by_cases hd : d = a
    · subst d
      exact by simpa [LocalLetter.toMatrix] using hm (e, n) (by
        intro h; cases h; exact hne rfl)
    · simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_apply, hd]

/-- A realized terminal in the nonzero strict phase case cannot consist
entirely of computationally monomial split-or-local letters. -/
theorem r3_3B3_all_ZNorm_no_terminal_word
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (terminal : List (LocalLetter B)) (hTerminal : localCircuit terminal = ctx.T)
    (hZ : ∀ l ∈ terminal, match l with | .siteA g | .siteB g => IsR3ZNormGate g) : False := by
  have hCol : ∀ j, ∃ r, ∀ i, i ≠ r → localCircuit terminal i j = 0 := by
    clear hTerminal
    induction terminal with
    | nil =>
      intro j
      exact ⟨j, fun i hi => Matrix.one_apply_ne hi⟩
    | cons l w ih =>
      intro j
      obtain ⟨p, hp⟩ := r3_zNormLetter_column_support l (hZ l (List.mem_cons_self ..)) j
      obtain ⟨r, hr⟩ := ih (fun x hx => hZ x (List.mem_cons_of_mem _ hx)) p
      refine ⟨r, fun i hi => ?_⟩
      rw [localCircuit, Matrix.mul_apply, Finset.sum_eq_single p, hr i hi, zero_mul]
      · intro x _ hx
        rw [hp x hx, mul_zero]
      · simp
  rw [hTerminal] at hCol
  have hUnit := (ctx.hG_unit _ ctx.hT_mem).1
  have hRow (r i j : Whole (Qubit × B)) (hij : i ≠ j) : ctx.T r i = 0 ∨ ctx.T r j = 0 := by
    by_cases hi : ctx.T r i = 0
    · exact Or.inl hi
    right
    obtain ⟨p, hp⟩ := hCol i
    have hr : r = p := by by_contra h; exact hi (hp r h)
    subst p
    have h := congrFun (congrFun hUnit i) j
    rw [Matrix.one_apply_ne hij, Matrix.mul_apply, Finset.sum_eq_single r] at h
    · exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hi)
    · intro x _ hx
      rw [Matrix.conjTranspose_apply, hp x hx, star_zero, zero_mul]
    · simp
  obtain ⟨k, i, j, hij, hPop⟩ :=
    HeadlineShadowGQuantumB2R3Le2FinishAll.r3_terminal_has_nondiagonal_population
      ctx H hDiag hNe hKern
  exact hPop (signedPerm_compressedEffect_diagonal ctx.ω.matrix ctx.T hRow k i j hij)

end ComputationalSupport

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
