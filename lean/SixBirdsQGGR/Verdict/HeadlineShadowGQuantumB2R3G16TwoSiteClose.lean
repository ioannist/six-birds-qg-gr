import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16LeafClose

/-! Endpoint contractions for the two-site G16 words. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TwoSiteClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16LeafClose

open private weightedBusEffect from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private localLiftB_pullback_on_disjoint_columns signed_probe_row_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WholeGate" => CMatrix (Whole M) (Whole M)

private theorem monomial_columns_pull_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (U Y : CMatrix ι ι) (i j k l : ι) (u v : ℂ)
    (hi : ∀ x, U x i = if x = k then u else 0)
    (hj : ∀ x, U x j = if x = l then v else 0) :
    (Uᴴ * Y * U) i j = star u * Y k l * v := by
  have hRight (x : ι) : (Y * U) x j = Y x l * v := by
    simp [Matrix.mul_apply, hj, mul_ite]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, hi, apply_ite star, ite_mul, hRight, mul_assoc]

omit [Fintype B] [Nonempty B] in
private theorem split_lift_column (b : Gate) (S : Set M) {Packet : Type}
    (chart : ActiveSplitPacketChart b S Packet) (p : Packet) (a r x : Qubit)
    (y : Whole M) :
    localLiftB b y ((x,r),(chart.input (p,a)).val) =
      if y = ((x,a),chart.output (p,r)) then chart.weight p a r else 0 := by
  rcases y with ⟨⟨u,v⟩,j⟩
  rw [HeadlineShadowGQFTExclusion.localLiftB_apply, chart.column]
  by_cases hu : u = x <;> by_cases hv : v = a <;> by_cases hj : j = chart.output (p,r) <;>
    simp [hu, hv, hj]

omit [Nonempty B] in
/-- The two split columns determine the whole pullback before contraction
against the preparation. (Y) may represent a matter or population probe. -/
theorem split_ab_pull_entry (g b : Gate) (S : Set M) {Packet : Type}
    (chart : ActiveSplitPacketChart b S Packet) (Y : WholeGate)
    (p q : Packet) (a d r s x y : Qubit) :
    ( (localLiftA g * localLiftB b)ᴴ * Y * (localLiftA g * localLiftB b) )
        ((x,r),(chart.input (p,a)).val) ((y,s),(chart.input (q,d)).val) =
      star (chart.weight p a r) *
        ((localLiftA g)ᴴ * Y * localLiftA g)
          ((x,a),chart.output (p,r)) ((y,d),chart.output (q,s)) *
        chart.weight q d s := by
  have he := monomial_columns_pull_entry (localLiftB b) ((localLiftA g)ᴴ * Y * localLiftA g)
    ((x,r),(chart.input (p,a)).val) ((y,s),(chart.input (q,d)).val)
    ((x,a),chart.output (p,r)) ((y,d),chart.output (q,s))
    (chart.weight p a r) (chart.weight q d s)
    (split_lift_column b S chart p a r x) (split_lift_column b S chart q d s y)
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using he

omit [Nonempty B] in
/-- Exact weighted split effect, with both Bob wires retained. -/
theorem split_ab_weighted_effect (ω : CMatrix Path Path) (g b : Gate) (S : Set M)
    {Packet : Type} (chart : ActiveSplitPacketChart b S Packet) (Y : WholeGate)
    (p q : Packet) (a d : Qubit) :
    weightedBusEffect ω ((localLiftA g * localLiftB b)ᴴ * Y * (localLiftA g * localLiftB b))
        (chart.input (p,a)).val (chart.input (q,d)).val =
      ∑ u : Path, ∑ v : Path, ω u v *
        (star (chart.weight p a v.2) *
          ((localLiftA g)ᴴ * Y * localLiftA g)
            ((v.1,a),chart.output (p,v.2)) ((u.1,d),chart.output (q,u.2)) *
          chart.weight q d u.2) := by
  unfold weightedBusEffect
  refine Finset.sum_congr rfl fun ⟨y,s⟩ _ => Finset.sum_congr rfl fun ⟨x,r⟩ _ => ?_
  rw [split_ab_pull_entry]

omit [Nonempty B] in
/-- Switching both packet colours keeps both wire signs. In particular
the sign on a same-wire term is positive. -/
theorem split_ab_companion_phase (b : Gate) (S : Set M) (hSplit : IsR3SplitOrLocal b S)
    {Packet : Type} (chart : ActiveSplitPacketChart b S Packet) (p q : Packet) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ r s : Qubit,
      star (chart.weight p 1 r) * chart.weight q 1 s =
        χ * (if r = s then 1 else -1) *
          (star (chart.weight p 0 r) * chart.weight q 0 s) := by
  obtain ⟨α,hα,hA⟩ := r3_g16_active_split_chart_signed_weights b S hSplit chart p
  obtain ⟨β,hβ,hB⟩ := r3_g16_active_split_chart_signed_weights b S hSplit chart q
  refine ⟨star α * β, mul_ne_zero (star_ne_zero.mpr (left_ne_zero_of_mul
    (by rw [hα]; exact one_ne_zero))) (left_ne_zero_of_mul
      (by rw [hβ]; exact one_ne_zero)), ?_⟩
  intro r s
  rw [hA, hB]
  fin_cases r <;> fin_cases s <;>
    simp [star_mul] <;> ring


omit [Nonempty B] in
/-- Contract two local Bob columns against the complete Alice pullback.
This includes the diagonal mediator blocks needed in the sandwich. -/
theorem local_ab_pull_entry (g b : Gate) (Y : WholeGate) (i j k l : M)
    (U V : QMat) (hi : LocalColumn b i k U) (hj : LocalColumn b j l V)
    (a r d s : Qubit) :
    ((localLiftA g * localLiftB b)ᴴ * Y * (localLiftA g * localLiftB b))
        ((a,r),i) ((d,s),j) =
      ∑ u : Qubit, ∑ v : Qubit,
        star (U u r) * (((localLiftA g)ᴴ * Y * localLiftA g)
          ((a,u),k) ((d,v),l) * V v s) := by
  let A := localLiftA g
  let K := Aᴴ * Y * A
  have he := localLiftB_pullback_on_disjoint_columns b K i j {k} {l}
    (by intro x t m hm; rw [hi, if_neg (by simpa using hm)])
    (by intro x t m hm; rw [hj, if_neg (by simpa using hm)]) a r d s
  have hiAt (u : Qubit) : b (u,k) (r,i) = U u r := (hi u k r).trans (if_pos rfl)
  have hjAt (v : Qubit) : b (v,l) (s,j) = V v s := (hj v l s).trans (if_pos rfl)
  simpa only [K, A, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    Finset.sum_singleton, hiAt, hjAt] using he

omit [Nonempty B] in
/-- The sandwich sums the local Bob pullbacks over the exact support of
the inner Alice columns. The probe can select matter or population. -/
theorem local_aba_pull_entry (g b a : Gate) (Y : WholeGate)
    (i j : M) (S : Finset M) (π : M ≃ M) (U : M → QMat)
    (hLocal : ∀ k ∈ S, LocalColumn b k (π k) (U k))
    (hi : ∀ p q : Path, ∀ k ∉ S, localLiftA a (p,k) (q,i) = 0)
    (hj : ∀ p q : Path, ∀ k ∉ S, localLiftA a (p,k) (q,j) = 0)
    (p q : Path) :
    let G := localLiftA g
    let B₀ := localLiftB b
    let A := localLiftA a
    let W := (G * B₀) * A
    (Wᴴ * Y * W) (p,i) (q,j) =
      ∑ x ∈ (Finset.univ : Finset Path) ×ˢ S, ∑ y ∈ (Finset.univ : Finset Path) ×ˢ S,
        star (A x (p,i)) *
          ((∑ u : Qubit, ∑ v : Qubit,
            star (U x.2 u x.1.2) *
              ((Gᴴ * Y * G) ((x.1.1,u),π x.2) ((y.1.1,v),π y.2) *
                U y.2 v y.1.2)) * A y (q,j)) := by
  let A := localLiftA a
  let F := localLiftA g * localLiftB b
  let V := Fᴴ * Y * F
  let R : Finset (Whole M) := (Finset.univ : Finset Path) ×ˢ S
  have hRight (x : Whole M) :
      (V * A) x (q,j) = ∑ y ∈ R, V x y * A y (q,j) := by
    rw [Matrix.mul_apply]
    apply (Finset.sum_subset (Finset.subset_univ R) ?_).symm
    rintro ⟨z,k⟩ _ hk
    have hk' : k ∉ S := by simpa [R] using hk
    rw [show A (z,k) (q,j) = 0 from hj z q k hk', mul_zero]
  dsimp only
  change (((F * A)ᴴ * Y) * (F * A)) (p,i) (q,j) = _
  rw [show (F * A)ᴴ * Y * (F * A) = Aᴴ * (V * A) by
    simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ R)]
  · refine Finset.sum_congr rfl ?_
    rintro ⟨⟨a₀,r⟩,k⟩ hx
    rw [Matrix.conjTranspose_apply, hRight, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨⟨d,s⟩,l⟩ hy
    rw [show V ((a₀,r),k) ((d,s),l) = _ from
      local_ab_pull_entry g b Y k l (π k) (π l) (U k) (U l)
        (hLocal k (by simpa [R] using hx)) (hLocal l (by simpa [R] using hy)) a₀ r d s]
  · rintro ⟨z,k⟩ _ hk
    have hk' : k ∉ S := by simpa [R] using hk
    rw [Matrix.conjTranspose_apply, show A (z,k) (p,i) = 0 from hi z p k hk',
      star_zero, zero_mul]

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)

include hDiag hNe hKern in
/-- If an active split column has the chosen colour, an AB observable
omitting that Bob row has zero effect at every off-diagonal input pair. -/
theorem split_ab_offdiag_of_missing_row (g b : Gate)
    (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (S : Set M) {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (p : Packet) (a : Qubit) (j : M) (he : H (chart.input (p,a)).val j ≠ 0)
    (P O : QMat) (hO : ∀ s, O a s = 0) :
    ∀ x y : M, x ≠ y →
      weightedBusEffect ctx.ω.matrix
        ((localLiftA g * localLiftB b)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
          (localLiftA g * localLiftB b)) x y = 0 := by
  apply signed_probe_row_zero ctx H hDiag hNe hKern g b hg hb P O _ j he a _ hO
  intro r v k hv
  rw [chart.column, if_neg (fun h => hv h.1)]


include hDiag hNe hKern in
/-- Adjoining the same inner Alice word gives the matter and population
phase-line constraints on the same sandwich. -/
theorem aba_readout_lines (a b g : Gate)
    (ha : localLiftA a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G) (hg : localLiftA g ∈ ctx.G) :
    let A := localLiftA a
    let W := (localLiftA g * localLiftB b) * A
    (∀ O : CMatrix Path Path, InStrictB2L H
      (weightedBusEffect ctx.ω.matrix (Aᴴ *
        ((localLiftA g * localLiftB b)ᴴ * (O ⊗ₖ (1 : CMatrix M M)) *
          (localLiftA g * localLiftB b)) * A))) ∧
    ∀ k : M, InStrictB2L H (compressedEffect ctx.ω.matrix W k) := by
  dsimp only
  let W := (localLiftA g * localLiftB b) * localLiftA a
  have hW : W ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hg _ hb) _ ha
  constructor
  · intro O
    have h := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW O
    change InStrictB2L H (weightedBusEffect ctx.ω.matrix
      (Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W)) at h
    simpa only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  · intro k
    exact mem_L_complex_of_ann_kern H hDiag hNe _ fun X hD hT =>
      (ctx.hAnn W hW X ((hKern X).mpr ⟨hD,hT⟩)).2 k

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TwoSiteClose
