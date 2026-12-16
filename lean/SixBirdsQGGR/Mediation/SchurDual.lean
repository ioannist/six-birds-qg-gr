import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Mediation.IndexedFragments
import SixBirdsQGGR.Foundation.BasisStates
import SixBirdsQGGR.Foundation.PositiveGramFactor
import SixBirdsQGGR.Foundation.MatrixRank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! P517 SOURCE ONLY. Complex Hilbert--Schmidt dual and genuine finite pure
preparations of correlation matrices. All vector and matrix coordinates remain
complex; the HS carrier is not restricted to Hermitian matrices. A normalized
column is extended to an orthonormal basis, then to an actual square unitary.
No target realization, Gram positivity or unitary extension is an input field.
The original uniform family is (1-r)I+r vv-adjoint, with r in [0,1]. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.SchurDual

universe u v
variable {X : Type u} [Fintype X] [DecidableEq X]
variable {M : Type v} [Fintype M] [DecidableEq M]

abbrev ComplexHS (X : Type u) : Type u := EuclideanSpace ℂ (X × X)

def hsMatrix (A : ComplexHS X) : CMatrix X X := fun x y => A (x,y)

def hsVector (A : CMatrix X X) : ComplexHS X := WithLp.toLp 2 (fun p => A p.1 p.2)

theorem hsMatrix_hsVector (A : CMatrix X X) : hsMatrix (hsVector A) = A := rfl

theorem complex_HS_trace_pairing (A B : CMatrix X X) :
    inner ℂ (hsVector A) (hsVector B) = Matrix.trace (Aᴴ * B) := by
  simpa [hsVector, PiLp.inner_apply, Complex.inner, Matrix.trace,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_comm] using
    (Finset.sum_comm : (∑ i : X, ∑ j : X, B i j * star (A i j)) =
      ∑ j : X, ∑ i : X, B i j * star (A i j))

def conjugateKernel (G : CMatrix X X) : CMatrix X X := fun x y => star (G x y)

theorem conjugateKernel_twice (G : CMatrix X X) :
    conjugateKernel (conjugateKernel G) = G := by
  ext x y
  simp [conjugateKernel]

def schurLinear (G : CMatrix X X) : ComplexHS X →ₗ[ℂ] ComplexHS X where
  toFun A := WithLp.toLp 2 (fun p => G p.1 p.2 * A p)
  map_add' (A B : ComplexHS X) := by
    apply PiLp.ext
    intro p
    simp only [WithLp.equiv, WithLp.ofLp_toLp, PiLp.add_apply]
    ring
  map_smul' (c : ℂ) (A : ComplexHS X) := by
    apply PiLp.ext
    intro p
    simp only [WithLp.equiv, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

def schurHS (G : CMatrix X X) : ComplexHS X →L[ℂ] ComplexHS X :=
  (schurLinear G).toContinuousLinearMap

theorem hsMatrix_schurHS (G A : CMatrix X X) :
    hsMatrix (schurHS G (hsVector A)) = ControlledSchur.schur G A := rfl

theorem inner_schur (G : CMatrix X X) (A B : ComplexHS X) :
    inner ℂ (schurHS G A) B = inner ℂ A (schurHS (conjugateKernel G) B) := by
  simp [schurHS, schurLinear, conjugateKernel, PiLp.inner_apply, Complex.inner,
    mul_comm, mul_left_comm, mul_assoc]

theorem schurHS_adjoint (G : CMatrix X X) :
    (schurHS G).adjoint = schurHS (conjugateKernel G) := by
  have h : schurHS (conjugateKernel G) = (schurHS G).adjoint := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro A B
    simpa only [conjugateKernel_twice] using inner_schur (conjugateKernel G) A B
  exact h.symm

def matrixUnit (x y : X) : ComplexHS X := hsVector (Matrix.single x y 1)

theorem matrixUnit_ne_zero (x y : X) : matrixUnit x y ≠ 0 := by
  intro h
  have hxy := congrArg (fun A : ComplexHS X => A (x,y)) h
  simpa [matrixUnit, hsVector, Matrix.single_apply] using hxy

theorem schurHS_matrixUnit (G : CMatrix X X) (x y : X) :
    schurHS G (matrixUnit x y) = G x y • matrixUnit x y := by
  ext p
  rcases p with ⟨a,b⟩
  by_cases hx : x = a
  · subst a
    by_cases hy : y = b
    · subst b
      simp [schurHS, schurLinear, matrixUnit, hsVector, Matrix.single_apply]
    · simp [schurHS, schurLinear, matrixUnit, hsVector, Matrix.single_apply, hy]
  · simp [schurHS, schurLinear, matrixUnit, hsVector, Matrix.single_apply, hx]

theorem adjoint_matrixUnit (G : CMatrix X X) (x y : X) :
    (schurHS G).adjoint (matrixUnit x y) = star (G x y) • matrixUnit x y := by
  rw [schurHS_adjoint, schurHS_matrixUnit]
  rfl

theorem matrixUnit_eigenvalue_iff (G : CMatrix X X) (x y : X) (μ : ℂ) :
    (schurHS G).adjoint (matrixUnit x y) = μ • matrixUnit x y ↔ μ = star (G x y) := by
  rw [adjoint_matrixUnit]
  constructor
  · intro h
    have hxy := congrArg (fun A : ComplexHS X => A (x,y)) h
    simpa [matrixUnit, hsVector, Matrix.single_apply] using hxy.symm
  · intro h
    rw [h]

theorem adjoint_eigenmatrix_iff (G A : CMatrix X X) (μ : ℂ) :
    (schurHS G).adjoint (hsVector A) = μ • hsVector A ↔
      ∀ x y, A x y = 0 ∨ star (G x y) = μ := by
  rw [schurHS_adjoint]
  constructor
  · intro h x y
    have hc := congrArg (fun B : ComplexHS X => B (x,y)) h
    change star (G x y) * A x y = μ * A x y at hc
    have hz : (star (G x y)-μ) * A x y = 0 := by rw [sub_mul, hc, sub_self]
    rcases mul_eq_zero.mp hz with hg | ha
    · exact Or.inr (sub_eq_zero.mp hg)
    · exact Or.inl ha
  · intro h
    ext p
    rcases p with ⟨x,y⟩
    change star (G x y) * A x y = μ * A x y
    rcases h x y with ha | hg
    · rw [ha]; simp
    · rw [hg]

theorem matrixUnit_fixed_iff (G : CMatrix X X) (x y : X) :
    (schurHS G).adjoint (matrixUnit x y) = matrixUnit x y ↔ G x y = 1 := by
  constructor
  · intro h
    have hc := (matrixUnit_eigenvalue_iff G x y 1).mp (by simpa using h)
    have hs := congrArg star hc
    simpa using hs.symm
  · intro h
    rw [adjoint_matrixUnit, h, star_one, one_smul]

theorem matrixUnit_peripheral_iff (G : CMatrix X X) (x y : X) :
    (∃ μ : ℂ, ‖μ‖ = 1 ∧ (schurHS G).adjoint (matrixUnit x y) = μ • matrixUnit x y) ↔
      ‖G x y‖ = 1 := by
  constructor
  · rintro ⟨μ,hμ,h⟩
    rw [(matrixUnit_eigenvalue_iff G x y μ).mp h, norm_star] at hμ
    exact hμ
  · intro h
    exact ⟨star (G x y), by simpa using h, adjoint_matrixUnit G x y⟩

theorem controlled_channel_HS_dictionary (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (A : CMatrix X X) :
    hsMatrix (schurHS (ControlledSchur.gram σ.matrix U) (hsVector A)) =
      krausMap (ControlledSchur.channel σ U hU).operator A := by
  rw [hsMatrix_schurHS, ControlledSchur.channel_on_all_matrices]

theorem controlled_adjoint_matrixUnit (σ : Density M) (U : X → CMatrix M M) (x y : X) :
    (schurHS (ControlledSchur.gram σ.matrix U)).adjoint (matrixUnit x y) =
      star (Matrix.trace (σ.matrix * (U y)ᴴ * U x)) • matrixUnit x y :=
  adjoint_matrixUnit _ x y

/-- Unit length is data about a column, not a supplied unitary completion. -/
theorem exists_unitary_preparation (m0 : M) (ψ : M → ℂ)
    (hψ : ∑ i, ψ i * star (ψ i) = 1) :
    ∃ U : CMatrix M M, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i, U i m0 = ψ i := by
  let v : EuclideanSpace ℂ M := WithLp.toLp 2 ψ
  have hv : Orthonormal ℂ (({m0} : Set M).restrict (fun _ : M => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = m0 := Set.mem_singleton_iff.mp i.property
    have hj : j.val = m0 := Set.mem_singleton_iff.mp j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp only [ite_true]
    change inner ℂ v v = 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, ψ i * star (ψ i)) = 1
    exact hψ
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ M) (ι := M) (by simp) hv
  let a := EuclideanSpace.basisFun M ℂ
  let U : CMatrix M M := a.toBasis.toMatrix b
  refine ⟨U, a.toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    a.toMatrix_orthonormalBasis_self_mul_conjTranspose b, ?_⟩
  intro i
  change (a.toBasis.repr (b m0)) i = ψ i
  rw [hb m0 (by simp)]
  rfl

theorem unit_norm_forces_nonempty (ψ : M → ℂ) (hψ : ∑ i, ψ i * star (ψ i) = 1) :
    Nonempty M := by
  by_contra h
  letI : IsEmpty M := ⟨fun m => h ⟨m⟩⟩
  have hz : (0 : ℂ) = 1 := by simpa using hψ
  exact zero_ne_one hz

def preparedRows (m0 : M) (U : X → CMatrix M M) : CMatrix X M := fun x a => U x a m0

theorem pure_basis_gram (m0 : M) (U : X → CMatrix M M) :
    ControlledSchur.gram (Density.basis m0).matrix U = preparedRows m0 U * (preparedRows m0 U)ᴴ := by
  ext x y
  simp [ControlledSchur.gram, Density.basis_matrix, Matrix.mul_assoc,
    Matrix.trace_single_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    preparedRows, mul_comm]

theorem pure_mediator_dimension_bound (m0 : M) (U : X → CMatrix M M) :
    (ControlledSchur.gram (Density.basis m0).matrix U).rank ≤ Fintype.card M := by
  rw [pure_basis_gram]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Actual branch vectors from an arbitrary normalized pure input. This
prevents the minimum-dimension statement from silently assuming a basis input. -/
def purePreparedRows (v : M → ℂ) (U : X → CMatrix M M) : CMatrix X M :=
  fun x a => (U x *ᵥ v) a

theorem pure_state_gram (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1)
    (U : X → CMatrix M M) :
    ControlledSchur.gram (Density.pure v hv).matrix U = purePreparedRows v U * (purePreparedRows v U)ᴴ := by
  ext x y
  rw [← ControlledSchur.trace_dressed_eq_gram]
  change Matrix.trace (U x * Matrix.vecMulVec v (star v) * (U y)ᴴ) = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, ← Matrix.star_mulVec]
  rfl

theorem pure_state_branch_unit (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1)
    (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (x : X) :
    ∑ a, purePreparedRows v U x a * star (purePreparedRows v U x a) = 1 := by
  have h := ControlledSchur.gram_diagonal (Density.pure v hv) U hU x
  rw [pure_state_gram] at h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem pure_state_dimension_bound (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1)
    (U : X → CMatrix M M) :
    (ControlledSchur.gram (Density.pure v hv).matrix U).rank ≤ Fintype.card M := by
  rw [pure_state_gram]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

def factorRows (G : CMatrix X X) (hG : G.PosSemidef) :
    CMatrix X (PositiveGramFactor.Support G hG) := (PositiveGramFactor.factor G hG)ᴴ

theorem factorRows_gram (G : CMatrix X X) (hG : G.PosSemidef) :
    factorRows G hG * (factorRows G hG)ᴴ = G := by
  simpa only [factorRows, Matrix.conjTranspose_conjTranspose] using PositiveGramFactor.factor_gram G hG

theorem factorRows_unit (G : CMatrix X X) (hG : G.PosSemidef) (hd : ∀ x, G x x = 1) (x : X) :
    ∑ a, factorRows G hG x a * star (factorRows G hG x a) = 1 := by
  have h := congrArg (fun B : CMatrix X X => B x x) (factorRows_gram G hG)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h.trans (hd x)

theorem positive_support_nonempty [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) : Nonempty (PositiveGramFactor.Support G hG) :=
  unit_norm_forces_nonempty _ (factorRows_unit G hG hd (Classical.choice inferInstance))

theorem correlation_rank_pos [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) : 0 < G.rank := by
  letI := positive_support_nonempty G hG hd
  have h : 0 < Fintype.card (PositiveGramFactor.Support G hG) := Fintype.card_pos
  simpa only [PositiveGramFactor.support_card_eq_rank] using h

/-- Actual pure preparation on exactly rank(G) coordinates, with both unitary
identities derived from orthonormal extension. No minimal-rank premise. -/
theorem pure_unitary_realization [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) :
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : X → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        (∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) ∧
        ControlledSchur.gram (Density.basis m0).matrix U = G ∧
        Fintype.card (PositiveGramFactor.Support G hG) = G.rank := by
  letI := positive_support_nonempty G hG hd
  let m0 : PositiveGramFactor.Support G hG := Classical.choice inferInstance
  have hp (x : X) := exists_unitary_preparation m0 (factorRows G hG x) (factorRows_unit G hG hd x)
  choose U hU using hp
  refine ⟨m0,U,fun x => ⟨(hU x).1,(hU x).2.1⟩,?_,PositiveGramFactor.support_card_eq_rank G hG⟩
  rw [pure_basis_gram]
  have hr : preparedRows m0 U = factorRows G hG := by
    ext x a
    exact (hU x).2.2 a
  rw [hr, factorRows_gram]

/-- The constructed pure realization returns to the original all-matrix
controlled dilation and the actual complete Kraus channel. -/
theorem pure_realization_native_channel [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) :
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : X → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        ∃ hU : ∀ x, IsEncoding (U x),
          ControlledSchur.gram (Density.basis m0).matrix U = G ∧
          Fintype.card (PositiveGramFactor.Support G hG) = G.rank ∧
          ∀ A : CMatrix X X,
            krausMap (ControlledSchur.channel (Density.basis m0) U hU).operator A = ControlledSchur.schur G A ∧
            partialTraceRight (ControlledSchur.controlled U *
              (A ⊗ₖ (Density.basis m0).matrix) * (ControlledSchur.controlled U)ᴴ) = ControlledSchur.schur G A := by
  obtain ⟨m0,U,hunit,hGram,hcard⟩ := pure_unitary_realization G hG hd
  let hU : ∀ x, IsEncoding (U x) := fun x => (hunit x).1
  refine ⟨m0,U,hU,hGram,hcard,?_⟩
  intro A
  constructor
  · rw [ControlledSchur.channel_on_all_matrices, hGram]
  · rw [ControlledSchur.partial_trace_schur, hGram]

end SixBirdsQGGR.Mediation.SchurDual

namespace SixBirdsQGGR.Mediation.SchurDual
open scoped BigOperators InnerProductSpace Matrix Kronecker ComplexOrder Classical
universe u v
variable {X : Type u} [Fintype X] [DecidableEq X]
variable {M : Type v} [Fintype M] [DecidableEq M]

def uniformGram (r : ℝ) (z : X → ℂ) : CMatrix X X :=
  (1-r) • (1 : CMatrix X X) + r • Matrix.vecMulVec z (star z)

theorem uniformGram_positive (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (z : X → ℂ) :
    (uniformGram r z).PosSemidef :=
  ((Matrix.PosSemidef.one : (1 : CMatrix X X).PosSemidef).smul (sub_nonneg.mpr h1)).add
    ((Matrix.posSemidef_vecMulVec_self_star z).smul h0)

theorem uniformGram_diagonal (r : ℝ) (z : X → ℂ) (hz : ∀ x, z x * star (z x) = 1) (x : X) :
    uniformGram r z x x = 1 := by
  simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, if_pos rfl, ite_true, Matrix.vecMulVec_apply, Pi.star_apply, hz x,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem uniformGram_zero (z : X → ℂ) : uniformGram 0 z = 1 := by simp [uniformGram]

theorem uniformGram_one (z : X → ℂ) :
    uniformGram 1 z = Matrix.vecMulVec z (star z) := by simp [uniformGram]

theorem uniformGram_posDef (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (z : X → ℂ) :
    (uniformGram r z).PosDef :=
  ((Matrix.PosDef.one : (1 : CMatrix X X).PosDef).smul (sub_pos.mpr h1)).add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star z).smul h0)

theorem uniformGram_rank (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (z : X → ℂ) :
    (uniformGram r z).rank = Fintype.card X :=
  Matrix.rank_of_isUnit _ (uniformGram_posDef r h0 h1 z).isUnit

theorem uniformGram_one_rank [Nonempty X] (z : X → ℂ) (hz : ∀ x, z x * star (z x) = 1) :
    (uniformGram 1 z).rank = 1 := by
  have hlo := correlation_rank_pos (uniformGram 1 z) (uniformGram_positive 1 zero_le_one le_rfl z)
    (uniformGram_diagonal 1 z hz)
  have hup : (uniformGram 1 z).rank ≤ 1 := by
    rw [uniformGram_one]
    exact Matrix.rank_vecMulVec_le _ _
  omega

theorem uniformGram_unphased_entry (r : ℝ) (x y : X) :
    uniformGram r (fun _ => 1) x y = if x = y then 1 else (r : ℂ) := by
  by_cases h : x = y
  · subst y
    rw [uniformGram_diagonal r _ (by intro i; simp)]
    simp
  · simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, if_neg h, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, mul_one, Complex.real_smul, mul_zero, zero_add]

theorem uniformGram_phase_dictionary (r : ℝ) (z : X → ℂ)
    (hz : ∀ x, z x * star (z x) = 1) (x y : X) :
    uniformGram r z x y = z x * star (z y) * uniformGram r (fun _ => 1) x y := by
  by_cases h : x = y
  · subst y
    rw [uniformGram_diagonal r z hz, uniformGram_diagonal r _ (by intro i; simp), hz x]
    simp
  · simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, if_neg h, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, mul_one, Complex.real_smul, mul_zero, zero_add]
    ring

theorem uniform_pure_mediator_minimum (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (z : X → ℂ)
    (m0 : M) (U : X → CMatrix M M)
    (hGram : ControlledSchur.gram (Density.basis m0).matrix U = uniformGram r z) :
    Fintype.card X ≤ Fintype.card M := by
  have h := pure_mediator_dimension_bound m0 U
  rw [hGram, uniformGram_rank r h0 h1 z] at h
  exact h

theorem uniform_one_pure_mediator_minimum [Nonempty X] (z : X → ℂ)
    (hz : ∀ x, z x * star (z x) = 1) (m0 : M) (U : X → CMatrix M M)
    (hGram : ControlledSchur.gram (Density.basis m0).matrix U = uniformGram 1 z) :
    1 ≤ Fintype.card M := by
  have h := pure_mediator_dimension_bound m0 U
  rw [hGram, uniformGram_one_rank z hz] at h
  exact h

theorem uniform_arbitrary_pure_state_minimum [Nonempty X] (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (z : X → ℂ) (hz : ∀ x, z x * star (z x) = 1)
    (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1) (U : X → CMatrix M M)
    (hGram : ControlledSchur.gram (Density.pure v hv).matrix U = uniformGram r z) :
    (if r < 1 then Fintype.card X else 1) ≤ Fintype.card M := by
  have h := pure_state_dimension_bound v hv U
  rw [hGram] at h
  by_cases hr : r < 1
  · rw [if_pos hr]
    simpa only [uniformGram_rank r h0 hr z] using h
  · have he : r = 1 := le_antisymm h1 (le_of_not_gt hr)
    subst r
    rw [if_neg (lt_irrefl 1)]
    simpa only [uniformGram_one_rank z hz] using h

/-- The exact four-path family in the proposal, not an assumed list of
preparations. The arbitrary real phase includes both 0 and pi endpoints. -/
def fourPhase (φ : ℝ) : Fin 4 → ℂ := ![1,1,1,IndexedFragments.phase φ]

theorem fourPhase_unit (φ : ℝ) (x : Fin 4) : fourPhase φ x * star (fourPhase φ x) = 1 := by
  fin_cases x
  · simp [fourPhase]
  · simp [fourPhase]
  · simp [fourPhase]
  · change IndexedFragments.phase φ * star (IndexedFragments.phase φ) = 1
    calc
      _ = star (IndexedFragments.phase φ) * IndexedFragments.phase φ := mul_comm _ _
      _ = 1 := IndexedFragments.phase_unit φ

theorem fourPhase_zero : fourPhase 0 = fun _ => 1 := by
  ext x
  fin_cases x <;> simp [fourPhase, IndexedFragments.phase_zero]

theorem fourPhase_pi : fourPhase Real.pi = ![1,1,1,-1] := by
  ext x
  fin_cases x <;> simp [fourPhase, IndexedFragments.phase, Complex.exp_pi_mul_I]

theorem uniform_four_rank_below_one (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (φ : ℝ) :
    (uniformGram r (fourPhase φ)).rank = 4 := by
  simpa using uniformGram_rank r h0 h1 (fourPhase φ)

theorem uniform_four_rank_at_one (φ : ℝ) : (uniformGram 1 (fourPhase φ)).rank = 1 :=
  uniformGram_one_rank _ (fourPhase_unit φ)

theorem uniform_four_rank_at_zero (φ : ℝ) : (uniformGram 0 (fourPhase φ)).rank = 4 :=
  uniform_four_rank_below_one 0 le_rfl zero_lt_one φ

theorem uniform_four_forbids_qubit_pure_fragment (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (φ : ℝ)
    (m0 : Fin 2) (U : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    ControlledSchur.gram (Density.basis m0).matrix U ≠ uniformGram r (fourPhase φ) := by
  intro h
  have hn := uniform_pure_mediator_minimum r h0 h1 (fourPhase φ) m0 U h
  norm_num at hn

/-- Every four-path uniform correlation matrix has a pure mediator on the
minimum possible dimension: four for r<1 (including r=0), one for r=1. -/
theorem uniform_four_minimal_realization (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (z : Fin 4 → ℂ) (hz : ∀ x, z x * star (z x) = 1) :
    let G := uniformGram r z
    let hG := uniformGram_positive r h0 h1 z
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : Fin 4 → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        (∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) ∧
        ControlledSchur.gram (Density.basis m0).matrix U = G ∧
        Fintype.card (PositiveGramFactor.Support G hG) = if r < 1 then 4 else 1 := by
  dsimp only
  obtain ⟨m0,U,hU,hGram,hcard⟩ := pure_unitary_realization (uniformGram r z)
    (uniformGram_positive r h0 h1 z) (uniformGram_diagonal r z hz)
  refine ⟨m0,U,hU,hGram,hcard.trans ?_⟩
  by_cases h : r < 1
  · rw [if_pos h]
    simpa using uniformGram_rank r h0 h z
  · have he : r = 1 := le_antisymm h1 (le_of_not_gt h)
    subst r
    rw [if_neg (lt_irrefl 1)]
    exact uniformGram_one_rank z hz

theorem uniform_four_phase_realization (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (φ : ℝ) :
    let G := uniformGram r (fourPhase φ)
    let hG := uniformGram_positive r h0 h1 (fourPhase φ)
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : Fin 4 → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        (∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) ∧
        ControlledSchur.gram (Density.basis m0).matrix U = G ∧
        Fintype.card (PositiveGramFactor.Support G hG) = if r < 1 then 4 else 1 :=
  uniform_four_minimal_realization r h0 h1 _ (fourPhase_unit φ)

section FragmentFamilies
variable {K : Type*} [Fintype K] [DecidableEq K]
variable {N : K → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]

theorem uniform_product_parameter (r : K → ℝ) (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1) :
    0 ≤ (∏ k, r k) ∧ (∏ k, r k) ≤ 1 :=
  ⟨Finset.prod_nonneg (fun k _ => h0 k), Finset.prod_le_one (fun k _ => h0 k) (fun k _ => h1 k)⟩

/-- Same native indexed mediator and actual trace; local Gram equalities feed
an established tensor/product law, rather than assuming the total kernel. -/
theorem uniform_family_kernel (r : K → ℝ) (θ : X → ℝ) (σ : ∀ k, Density (N k))
    (U : ∀ k, X → CMatrix (N k) (N k))
    (hlocal : ∀ k, ControlledSchur.gram (σ k).matrix (U k) = uniformGram (r k) (fun _ => 1)) :
    IndexedFragments.kernel σ θ U = uniformGram (∏ k, r k) (fun x => IndexedFragments.phase (θ x)) := by
  ext x y
  rw [IndexedFragments.kernel_product]
  simp only [IndexedFragments.fragmentGram, hlocal]
  rw [uniformGram_phase_dictionary _ _ (fun x => by simpa [mul_comm] using IndexedFragments.phase_unit (θ x))]
  simp only [uniformGram_unphased_entry]
  rw [IndexedFragments.phase_relative]
  by_cases h : x = y
  · simp [h]
  · simp only [if_neg h, Complex.ofReal_prod]

/-- Arbitrarily many heterogeneous minimal pure fragments, including an empty
family. All local unitaries/reference states are actually constructed. -/
theorem pure_uniform_fragment_family (r : K → ℝ) (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1)
    (θ : Fin 4 → ℝ) :
    let G := fun k => uniformGram (r k) (fun _ : Fin 4 => (1 : ℂ))
    let hG := fun k => uniformGram_positive (r k) (h0 k) (h1 k) (fun _ : Fin 4 => (1 : ℂ))
    let N := fun k => PositiveGramFactor.Support (G k) (hG k)
    ∃ m0 : ∀ k, N k, ∃ U : ∀ k, Fin 4 → CMatrix (N k) (N k),
      (∀ k x, (U k x)ᴴ * U k x = 1 ∧ U k x * (U k x)ᴴ = 1) ∧
      (∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) = G k) ∧
      (∀ k, Fintype.card (N k) = if r k < 1 then 4 else 1) ∧
      IndexedFragments.kernel (fun k => Density.basis (m0 k)) θ U =
        uniformGram (∏ k, r k) (fun x => IndexedFragments.phase (θ x)) := by
  dsimp only
  have H (k : K) := uniform_four_minimal_realization (r k) (h0 k) (h1 k)
    (fun _ : Fin 4 => (1 : ℂ)) (by intro x; simp)
  choose m0 U h using H
  refine ⟨m0,U,fun k => (h k).1,fun k => (h k).2.1,fun k => (h k).2.2,?_⟩
  exact uniform_family_kernel r θ (fun k => Density.basis (m0 k)) U (fun k => (h k).2.1)

end FragmentFamilies

/-- A genuinely nonreal coefficient separates HS dual from the Schrödinger
multiplier. It is not a real/Hermitian-only convention check. -/
def nonrealKernel : CMatrix (Fin 2) (Fin 2) := !![1,Complex.I; -Complex.I,1]

theorem nonreal_dual_control :
    (schurHS nonrealKernel).adjoint (matrixUnit 0 1) = -Complex.I • matrixUnit 0 1 := by
  rw [adjoint_matrixUnit]
  simp [nonrealKernel]

theorem nonrealKernel_diagonal (x : Fin 2) : nonrealKernel x x = 1 := by
  fin_cases x <;> simp [nonrealKernel]

theorem nonrealKernel_outer : nonrealKernel = Matrix.vecMulVec ![1,-Complex.I] (star ![1,-Complex.I]) := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [nonrealKernel, Matrix.vecMulVec_apply]

theorem nonrealKernel_positive : nonrealKernel.PosSemidef := by
  rw [nonrealKernel_outer]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem unconjugated_dual_rejected :
    (schurHS nonrealKernel).adjoint (matrixUnit 0 1) ≠ Complex.I • matrixUnit 0 1 := by
  intro h
  have he := (matrixUnit_eigenvalue_iff nonrealKernel 0 1 Complex.I).mp h
  norm_num [nonrealKernel, Complex.ext_iff] at he

end SixBirdsQGGR.Mediation.SchurDual
