import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.PPT2x2
import SixBirdsQGGR.Mediation.SeparableOperation

-- P2477 scientific body: ProductKraus.lean

/-! SOURCE ONLY. These qualified producers must first have REAL accepted full
sources/objects/contracts. No dummy provider, axiom, or short-name alias is supplied.
Native complex Pair, ordinary trace, finite product Kraus operators. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker Classical
open Matrix
namespace SixBirdsQGGR.P598
open P523 Mediation

def productOperator (L R : CMatrix Qubit Qubit) : CMatrix Pair Pair := L ⊗ₖ R

def productMap {α : Type*} [Fintype α]
    (L R : α → CMatrix Qubit Qubit) (A : CMatrix Pair Pair) : CMatrix Pair Pair :=
  krausMap (fun k => productOperator (L k) (R k)) A

def ProductComplete {α : Type*} [Fintype α]
    (L R : α → CMatrix Qubit Qubit) : Prop :=
  ∑ k, (productOperator (L k) (R k))ᴴ * productOperator (L k) (R k) = 1

/-- An existential operational target, not a record assumed by the final theorem. -/
def SeparableOperation (G : CMatrix Pair Pair) : Prop :=
  ∃ n : ℕ, ∃ L R : Fin n → CMatrix Qubit Qubit,
    ProductComplete L R ∧ ∀ A : CMatrix Pair Pair,
      productMap L R A = ControlledSchur.schur G A

/-- Legacy pure-ensemble predicate, explicitly distinguished from the full
Classification mixed-density Nonentangling predicate in OperationalSEP. -/
def PureNonentangling (G : CMatrix Pair Pair) : Prop :=
  ∀ A : CMatrix Pair Pair, FiniteSeparable A →
    FiniteSeparable (ControlledSchur.schur G A)

theorem productMap_positive {α : Type*} [Fintype α]
    (L R : α → CMatrix Qubit Qubit) (A : CMatrix Pair Pair)
    (hA : A.PosSemidef) : (productMap L R A).PosSemidef :=
  krausMap_positive _ A hA

theorem productMap_trace {α : Type*} [Fintype α]
    (L R : α → CMatrix Qubit Qubit) (hc : ProductComplete L R)
    (A : CMatrix Pair Pair) : Matrix.trace (productMap L R A) = Matrix.trace A :=
  trace_krausMap _ hc A

/-- No unit, invertibility or nonzero-vector premise: PT conjugates R entrywise. -/
theorem productMap_ppt {α : Type*} [Fintype α]
    (L R : α → CMatrix Qubit Qubit) (A : CMatrix Pair Pair)
    (hA : (ptRight A).PosSemidef) : (ptRight (productMap L R A)).PosSemidef := by
  have hs : ptRight (∑ k, P560.sandwich A (L k) (R k)) =
      ∑ k, ptRight (P560.sandwich A (L k) (R k)) := by
    ext i j
    simp only [ptRight, Matrix.sum_apply]
  change (ptRight (∑ k, P560.sandwich A (L k) (R k))).PosSemidef
  rw [hs]
  simp_rw [P560.ptRight_sandwich]
  exact Matrix.posSemidef_sum _ (fun k _ =>
    P560.sandwich_positive _ hA (L k) (P560.conjugateLocal (R k)))

def ensembleScale {α : Type*} [Fintype α] (E : ProductEnsemble α) (k : α) : ℝ :=
  2 * Real.sqrt (E.weight k)

def ensembleLeft {α : Type*} [Fintype α] (E : ProductEnsemble α) (k : α) :
    CMatrix Qubit Qubit :=
  Matrix.diagonal (fun a => (ensembleScale E k : ℂ) * E.left k a)

def ensembleRight {α : Type*} [Fintype α] (E : ProductEnsemble α) (k : α) :
    CMatrix Qubit Qubit := Matrix.diagonal (E.right k)

def ensembleAmplitude {α : Type*} [Fintype α] (E : ProductEnsemble α)
    (k : α) (i : Pair) : ℂ :=
  (ensembleScale E k : ℂ) * E.left k i.1 * E.right k i.2

theorem ensembleScale_sq {α : Type*} [Fintype α] (E : ProductEnsemble α) (k : α) :
    ensembleScale E k ^ 2 = 4 * E.weight k := by
  unfold ensembleScale
  nlinarith [Real.sq_sqrt (E.weight_nonneg k)]

theorem ensemble_operator_diagonal {α : Type*} [Fintype α]
    (E : ProductEnsemble α) (k : α) :
    productOperator (ensembleLeft E k) (ensembleRight E k) =
      Matrix.diagonal (ensembleAmplitude E k) := by
  exact P577.localFilter_diagonal
    (fun a => (ensembleScale E k : ℂ) * E.left k a) (E.right k)

theorem ensemble_amplitude_pair {α : Type*} [Fintype α]
    (E : ProductEnsemble α) (k : α) (i j : Pair) :
    ensembleAmplitude E k i * star (ensembleAmplitude E k j) =
      (4 : ℂ) * (E.weight k : ℂ) *
        (E.left k i.1 * star (E.left k j.1) *
          (E.right k i.2 * star (E.right k j.2))) := by
  have hs : (ensembleScale E k : ℂ) ^ 2 = (4 : ℂ) * (E.weight k : ℂ) := by
    exact_mod_cast ensembleScale_sq E k
  calc
    _ = (ensembleScale E k : ℂ) ^ 2 *
        (E.left k i.1 * star (E.left k j.1) *
          (E.right k i.2 * star (E.right k j.2))) := by
      simp only [ensembleAmplitude, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = _ := by rw [hs]

theorem ensemble_coefficient {α : Type*} [Fintype α]
    (E : ProductEnsemble α) (i j : Pair) :
    (∑ k, ensembleAmplitude E k i * star (ensembleAmplitude E k j)) =
      (4 : ℂ) * E.matrix i j := by
  simp only [ProductEnsemble.matrix, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, projector, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ensemble_amplitude_pair]
  ring

/-- Full action on ALL complex matrices, not merely positive or Hermitian inputs. -/
theorem ensemble_channel {α : Type*} [Fintype α]
    (E : ProductEnsemble α) (A : CMatrix Pair Pair) :
    productMap (ensembleLeft E) (ensembleRight E) A =
      ControlledSchur.schur ((4 : ℝ) • E.matrix) A := by
  ext i j
  calc
    _ = (∑ k, ensembleAmplitude E k i * star (ensembleAmplitude E k j)) * A i j := by
      simp only [productMap, krausMap, Matrix.sum_apply, ensemble_operator_diagonal,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.star_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [ensemble_coefficient]
      simp only [ControlledSchur.schur, Matrix.smul_apply, Complex.real_smul]
      norm_num

theorem ensemble_complete {α : Type*} [Fintype α]
    (G : CMatrix Pair Pair) (hd : ∀ i, G i i = 1)
    (E : ProductEnsemble α) (hE : E.matrix = (1 / 4 : ℝ) • G) :
    ProductComplete (ensembleLeft E) (ensembleRight E) := by
  unfold ProductComplete
  simp_rw [ensemble_operator_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Pi.mul_apply,
      Pi.star_apply, Matrix.one_apply, if_pos rfl]
    calc
      _ = ∑ k, ensembleAmplitude E k i * star (ensembleAmplitude E k i) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (4 : ℂ) * E.matrix i i := ensemble_coefficient E i i
      _ = 1 := by rw [hE]; norm_num [Matrix.smul_apply, Complex.real_smul, hd]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]

theorem quarter_trace (G : CMatrix Pair Pair) (hd : ∀ i, G i i = 1) :
    Matrix.trace ((1 / 4 : ℝ) • G) = 1 := by
  have ht : Matrix.trace G = 4 := by
    norm_num [Matrix.trace, Matrix.diag_apply, hd, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Matrix.trace_smul, ht]
  norm_num

theorem ppt_ensemble (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (hpt : (ptRight G).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = (1 / 4 : ℝ) • G := by
  apply P567.ppt_ten_terms _ (hG.smul (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (quarter_trace G hd)
  rw [P560.ptRight_smul]
  exact hpt.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)

/-- The exact ten product Kraus operators are constructed from the returned ensemble. -/
theorem ppt_product_kraus_ten (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (hpt : (ptRight G).PosSemidef) :
    ∃ L R : Fin 10 → CMatrix Qubit Qubit,
      ProductComplete L R ∧ ∀ A : CMatrix Pair Pair,
        productMap L R A = ControlledSchur.schur G A := by
  obtain ⟨E, hE⟩ := ppt_ensemble G hG hd hpt
  refine ⟨ensembleLeft E, ensembleRight E, ensemble_complete G hd E hE, ?_⟩
  intro A
  rw [ensemble_channel, hE, smul_smul]
  norm_num

theorem ppt_separableOperation (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (hpt : (ptRight G).PosSemidef) : SeparableOperation G := by
  obtain ⟨L,R,hc,hr⟩ := ppt_product_kraus_ten G hG hd hpt
  exact ⟨10,L,R,hc,hr⟩

theorem zero_weight_left {α : Type*} [Fintype α]
    (E : ProductEnsemble α) (k : α) (hk : E.weight k = 0) : ensembleLeft E k = 0 := by
  ext i j
  simp [ensembleLeft, ensembleScale, hk, Matrix.diagonal_apply]

theorem zero_weight_operator {α : Type*} [Fintype α]
    (E : ProductEnsemble α) (k : α) (hk : E.weight k = 0) :
    productOperator (ensembleLeft E k) (ensembleRight E k) = 0 := by
  rw [zero_weight_left E k hk]
  simp [productOperator]

end SixBirdsQGGR.P598

end

-- P2477 scientific body: OperationalSEP.lean

/-! SOURCE ONLY. Actual operational equivalence on the full complex two-qubit
carrier, using the independently constructed full native PPT return. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker Classical
open Matrix
namespace SixBirdsQGGR.P598
open P523 Mediation

theorem ensemble_finiteSeparable {α : Type*} [Fintype α] (E : ProductEnsemble α) :
    FiniteSeparable E.matrix := by
  refine ⟨Fintype.card α, E.reindex (Fintype.equivFin α).symm, ?_⟩
  exact ProductEnsemble.reindex_matrix E (Fintype.equivFin α).symm

/-- General finite local operations preserve PPT; completeness supplies actual trace1.
Full two-qubit PPT then constructs a normalized finite ensemble of the output.
No local filtered vector is divided by its norm, even at a zero-weight label. -/
theorem separableOperation_nonentangling (G : CMatrix Pair Pair)
    (h : SeparableOperation G) : PureNonentangling G := by
  obtain ⟨n,L,R,hc,hr⟩ := h
  intro A hA
  obtain ⟨m,E,rfl⟩ := hA
  rw [← hr]
  apply (P567.native_ppt_iff_finiteSeparable _
    (productMap_positive L R E.matrix E.positive)
    ((productMap_trace L R hc E.matrix).trans E.trace_one)).mp
  exact productMap_ppt L R E.matrix E.ppt

theorem separableOperation_preserves_ensemble {α : Type*} [Fintype α]
    (G : CMatrix Pair Pair) (h : SeparableOperation G) (E : ProductEnsemble α) :
    FiniteSeparable (ControlledSchur.schur G E.matrix) :=
  separableOperation_nonentangling G h E.matrix (ensemble_finiteSeparable E)

/-- The actual normalized x-axis spinors, not a supplied separable G/4 input. -/
def plusEnsemble : ProductEnsemble (Fin 1) where
  weight := fun _ => 1
  left := fun _ => spinor (standardAxis 0)
  right := fun _ => spinor (standardAxis 0)
  weight_nonneg _ := by norm_num
  weight_sum := by simp
  left_unit _ := spinor_normalized _ (standardAxis_unit 0)
  right_unit _ := spinor_normalized _ (standardAxis_unit 0)

theorem plusEnsemble_matrix : plusEnsemble.matrix = P577.projector P577.plusPair := by
  change (∑ k : Fin 1, (1 : ℝ) •
    (projector (spinor (standardAxis 0)) ⊗ₖ projector (spinor (standardAxis 0)))) = _
  simp only [Fin.sum_univ_one, one_smul,
    spinor_projector _ (standardAxis_unit 0)]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [bloch, standardAxis, Fin.ext_iff, P577.projector, P577.plusPair,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]

theorem plusEnsemble_output (G : CMatrix Pair Pair) :
    ControlledSchur.schur G plusEnsemble.matrix = (1 / 4 : ℝ) • G := by
  rw [plusEnsemble_matrix]
  exact P577.plus_output G

theorem nonentangling_quarter_separable (G : CMatrix Pair Pair) (h : PureNonentangling G) :
    FiniteSeparable ((1 / 4 : ℝ) • G) := by
  rw [← plusEnsemble_output G]
  exact h plusEnsemble.matrix ⟨1,plusEnsemble,rfl⟩

theorem nonentangling_ppt (G : CMatrix Pair Pair) (h : PureNonentangling G) :
    (ptRight G).PosSemidef := by
  have hp := (finiteSeparable_ppt (nonentangling_quarter_separable G h)).smul
    (by norm_num : (0 : ℝ) ≤ 4)
  rw [P560.ptRight_smul, smul_smul] at hp
  norm_num at hp
  exact hp

theorem separableOperation_iff_ppt (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) : SeparableOperation G ↔ (ptRight G).PosSemidef :=
  ⟨fun h => nonentangling_ppt G (separableOperation_nonentangling G h),
    ppt_separableOperation G hG hd⟩

theorem nonentangling_iff_ppt (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) : PureNonentangling G ↔ (ptRight G).PosSemidef :=
  ⟨nonentangling_ppt G, fun h =>
    separableOperation_nonentangling G (ppt_separableOperation G hG hd h)⟩

theorem separableOperation_iff_nonentangling (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    SeparableOperation G ↔ PureNonentangling G :=
  (separableOperation_iff_ppt G hG hd).trans (nonentangling_iff_ppt G hG hd).symm

/-- Every finite normalized product ensemble, not a selected fixed input family.
The separate universe-polymorphic preservation theorem covers arbitrary finite α. -/
theorem every_ensemble_iff_nonentangling (G : CMatrix Pair Pair) :
    (∀ (α : Type) [Fintype α] (E : ProductEnsemble α),
      FiniteSeparable (ControlledSchur.schur G E.matrix)) ↔ PureNonentangling G := by
  constructor
  · intro h A hA
    obtain ⟨n,E,rfl⟩ := hA
    exact h (Fin n) E
  · intro h α _ E
    exact h E.matrix (ensemble_finiteSeparable E)

theorem separableOperation_iff_every_ensemble (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    SeparableOperation G ↔
      ∀ (α : Type) [Fintype α] (E : ProductEnsemble α),
        FiniteSeparable (ControlledSchur.schur G E.matrix) :=
  (separableOperation_iff_nonentangling G hG hd).trans
    (every_ensemble_iff_nonentangling G).symm

theorem operational_triple_equivalence (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    (SeparableOperation G ↔ PureNonentangling G) ∧
      (PureNonentangling G ↔ (ptRight G).PosSemidef) :=
  ⟨separableOperation_iff_nonentangling G hG hd, nonentangling_iff_ppt G hG hd⟩

/-! Original T9.SEP semantics: ALL normalized mixed-density separable inputs.
Legacy P614 results above keep the explicitly narrower PureNonentangling name.
The operational target and every all-complex-matrix product-Kraus proof remain.
-/

def Nonentangling (G : CMatrix Pair Pair) : Prop :=
  ∀ A : CMatrix Pair Pair, Classification.SeparableMatrix A →
    Classification.SeparableMatrix (ControlledSchur.schur G A)

/-- Full mixed separability of the same G/4 supplies native two-qubit PPT.
No PPT sufficiency theorem is applied to the enlarged Choi cut. -/
theorem quarter_mixed_separable_ppt (G : CMatrix Pair Pair)
    (h : Classification.SeparableMatrix ((1 / 4 : ℝ) • G)) :
    (ptRight G).PosSemidef := by
  have hp := Classification.separable_partialTranspose_positive _ h
  change (ptRight ((1 / 4 : ℝ) • G)).PosSemidef at hp
  have hs := hp.smul (by norm_num : (0 : ℝ) ≤ 4)
  rw [P560.ptRight_smul, smul_smul] at hs
  norm_num at hs
  exact hs

/-- The product input and its full mixed separability are the authentic owning
Classification preparation, independently constructed before this SEP theorem. -/
theorem full_nonentangling_quarter_separable (G : CMatrix Pair Pair)
    (h : Nonentangling G) : Classification.SeparableMatrix ((1 / 4 : ℝ) • G) := by
  have hout := h Classification.productInput.matrix Classification.productInput_separable
  have heq : ControlledSchur.schur G Classification.productInput.matrix = (1 / 4 : ℝ) • G := by
    rw [Classification.productInput_matrix]
    ext i j
    simp only [ControlledSchur.schur, Matrix.smul_apply, Complex.real_smul]
    norm_num [Complex.ofReal_div] <;> ring
  rw [heq] at hout
  exact hout

theorem full_nonentangling_ppt (G : CMatrix Pair Pair) (h : Nonentangling G) :
    (ptRight G).PosSemidef :=
  quarter_mixed_separable_ppt G (full_nonentangling_quarter_separable G h)

/-- The native full PPT construction supplies the SAME G/4, then the actual
Choi core transports every finite mixed-density separable input at unit diagonal.
-/
theorem ppt_full_nonentangling (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) (hpt : (ptRight G).PosSemidef) : Nonentangling G := by
  obtain ⟨E, hE⟩ := ppt_ensemble G hG hd hpt
  have hquarter : Classification.SeparableMatrix ((1 / 4 : ℝ) • G) :=
    PPT2x2.finite_separable_owner_return _ ⟨10, E, hE⟩
  intro A hA
  exact Mediation.SeparableOperation.separable_input_output G A hd hquarter hA

theorem full_nonentangling_iff_ppt (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) : Nonentangling G ↔ (ptRight G).PosSemidef :=
  ⟨full_nonentangling_ppt G, ppt_full_nonentangling G hG hd⟩

theorem separableOperation_iff_full_nonentangling (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    SeparableOperation G ↔ Nonentangling G :=
  (separableOperation_iff_ppt G hG hd).trans (full_nonentangling_iff_ppt G hG hd).symm

/-- The public original-target equivalence uses the FULL mixed predicate.
No state-class, singularity or zero-weight restriction is added. -/
theorem full_operational_triple_equivalence (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    (SeparableOperation G ↔ Nonentangling G) ∧
      (Nonentangling G ↔ (ptRight G).PosSemidef) :=
  ⟨separableOperation_iff_full_nonentangling G hG hd, full_nonentangling_iff_ppt G hG hd⟩

/-- Explicit Choi-to-product-Kraus construction. Full mixed separability on
AA'|BB' first returns G/4 through the proved local copy embedding. Native
two-qubit PPT then constructs exactly ten local operator pairs, including zeros.
-/
theorem choi_product_kraus_ten (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1)
    (hchoi : Classification.SeparableMatrix (P577.normalizedChoi G)) :
    ∃ L R : Fin 10 → CMatrix Qubit Qubit,
      ProductComplete L R ∧ ∀ A : CMatrix Pair Pair,
        productMap L R A = ControlledSchur.schur G A := by
  have hquarter := (Mediation.SeparableOperation.normalizedChoi_separable_iff G).mp hchoi
  exact ppt_product_kraus_ten G hG hd (quarter_mixed_separable_ppt G hquarter)

/-- Converse for the actual finite complete product-Kraus operation. It uses
the independently prepared plus input and the full mixed owning return. -/
theorem separableOperation_choi (G : CMatrix Pair Pair) (h : SeparableOperation G) :
    Classification.SeparableMatrix (P577.normalizedChoi G) := by
  apply (Mediation.SeparableOperation.normalizedChoi_separable_iff G).mpr
  exact PPT2x2.finite_separable_owner_return _
    (nonentangling_quarter_separable G (separableOperation_nonentangling G h))

theorem product_kraus_choi (G : CMatrix Pair Pair) (n : ℕ)
    (L R : Fin n → CMatrix Qubit Qubit) (hc : ProductComplete L R)
    (hreturn : ∀ A : CMatrix Pair Pair, productMap L R A = ControlledSchur.schur G A) :
    Classification.SeparableMatrix (P577.normalizedChoi G) :=
  separableOperation_choi G ⟨n, L, R, hc, hreturn⟩

theorem separableOperation_iff_choi (G : CMatrix Pair Pair) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1) :
    SeparableOperation G ↔ Classification.SeparableMatrix (P577.normalizedChoi G) := by
  constructor
  · exact separableOperation_choi G
  · intro h
    obtain ⟨L, R, hc, hr⟩ := choi_product_kraus_ten G hG hd h
    exact ⟨10, L, R, hc, hr⟩

end SixBirdsQGGR.P598

#print axioms SixBirdsQGGR.P598.full_operational_triple_equivalence
#print axioms SixBirdsQGGR.P598.choi_product_kraus_ten
#print axioms SixBirdsQGGR.P598.product_kraus_choi
#print axioms SixBirdsQGGR.P598.separableOperation_iff_choi

end

-- P2477 scientific body: PartialTranspose.lean

/-! SOURCE ONLY. The six UPPER-triangular complex coordinates reconstruct every
Hermitian unit-diagonal G. Full16-coordinate PT, using row-major00,01,10,11. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker Classical
open Matrix
namespace SixBirdsQGGR.P598
open P523

def sixMatrix (a b c d e f : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  !![1,a,b,c; star a,1,d,e; star b,star d,1,f; star c,star e,star f,1]

def sixPTMatrix (a b c d e f : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  !![1,star a,b,d; a,1,c,e; star b,star c,1,star f; star d,star e,f,1]

def nativeSix (a b c d e f : ℂ) : CMatrix Pair Pair :=
  P567.pairNative (sixMatrix a b c d e f)

def nativeSixPT (a b c d e f : ℂ) : CMatrix Pair Pair :=
  P567.pairNative (sixPTMatrix a b c d e f)

theorem sixMatrix_hermitian (a b c d e f : ℂ) :
    (sixMatrix a b c d e f).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sixMatrix]

theorem sixMatrix_diagonal (a b c d e f : ℂ) (i : Fin 4) :
    sixMatrix a b c d e f i i = 1 := by
  fin_cases i <;> rfl

theorem sixMatrix_pt (a b c d e f : ℂ) :
    TwoQubit.partialTranspose (sixMatrix a b c d e f) = sixPTMatrix a b c d e f := by
  delta TwoQubit.partialTranspose TwoQubit.first TwoQubit.second TwoQubit.index finProdFinEquiv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sixMatrix, sixPTMatrix,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

theorem nativeSix_pt (a b c d e f : ℂ) :
    ptRight (nativeSix a b c d e f) = nativeSixPT a b c d e f := by
  unfold nativeSix nativeSixPT
  rw [P567.pt_pairNative, sixMatrix_pt]

theorem nativeSix_hermitian (a b c d e f : ℂ) :
    (nativeSix a b c d e f).IsHermitian :=
  (sixMatrix_hermitian a b c d e f).submatrix _

theorem nativeSix_diagonal (a b c d e f : ℂ) (i : Pair) :
    nativeSix a b c d e f i i = 1 :=
  sixMatrix_diagonal a b c d e f _

/-- Inverse dictionary for arbitrary Hermitian unit-diagonal Fin4 matrices. -/
theorem sixMatrix_reconstruct (G : CMatrix (Fin 4) (Fin 4)) (hG : G.IsHermitian)
    (hd : ∀ i, G i i = 1) :
    sixMatrix (G 0 1) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (G 2 3) = G := by
  have hh (i j : Fin 4) : star (G i j) = G j i := hG.apply j i
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sixMatrix, hd, hh]

/-- Inverse dictionary on the native complex Pair carrier, with no positivity needed. -/
theorem nativeSix_reconstruct (G : CMatrix Pair Pair) (hG : G.IsHermitian)
    (hd : ∀ i, G i i = 1) :
    nativeSix (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
      (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1)) = G := by
  have hh (i j : Pair) : star (G i j) = G j i := hG.apply j i
  delta nativeSix P567.pairNative finProdFinEquiv
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [sixMatrix,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hd, hh]

theorem nativeSixPT_reconstruct (G : CMatrix Pair Pair) (hG : G.IsHermitian)
    (hd : ∀ i, G i i = 1) :
    nativeSixPT (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
      (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1)) = ptRight G := by
  rw [← nativeSix_pt, nativeSix_reconstruct G hG hd]

theorem sixPTMatrix_reconstruct (G : CMatrix (Fin 4) (Fin 4)) (hG : G.IsHermitian)
    (hd : ∀ i, G i i = 1) :
    TwoQubit.partialTranspose G =
      sixPTMatrix (G 0 1) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (G 2 3) := by
  calc
    _ = TwoQubit.partialTranspose
        (sixMatrix (G 0 1) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (G 2 3)) :=
      congrArg TwoQubit.partialTranspose (sixMatrix_reconstruct G hG hd).symm
    _ = _ := sixMatrix_pt _ _ _ _ _ _

theorem nativeSix_criterion (a b c d e f : ℂ)
    (hG : (nativeSix a b c d e f).PosSemidef) :
    SeparableOperation (nativeSix a b c d e f) ↔
      (nativeSixPT a b c d e f).PosSemidef := by
  rw [← nativeSix_pt]
  exact separableOperation_iff_ppt _ hG (nativeSix_diagonal a b c d e f)

theorem arbitrary_six_entry_criterion (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    SeparableOperation G ↔
      (nativeSixPT (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
        (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1))).PosSemidef := by
  rw [nativeSixPT_reconstruct G hG.isHermitian hd]
  exact separableOperation_iff_ppt G hG hd

theorem finFour_six_entry_criterion (G : CMatrix (Fin 4) (Fin 4))
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    SeparableOperation (P567.pairNative G) ↔
      (sixPTMatrix (G 0 1) (G 0 2) (G 0 3) (G 1 2) (G 1 3) (G 2 3)).PosSemidef := by
  have hp : (P567.pairNative G).PosSemidef :=
    hG.submatrix (finProdFinEquiv (m := 2) (n := 2))
  have hd' (i : Pair) : P567.pairNative G i i = 1 := hd _
  constructor
  · intro hs
    have hpt := (separableOperation_iff_ppt _ hp hd').mp hs
    rw [P567.pt_pairNative] at hpt
    have hf := hpt.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
    change (P567.flattenNative (P567.pairNative (TwoQubit.partialTranspose G))).PosSemidef at hf
    rw [P567.flatten_pairNative, sixPTMatrix_reconstruct G hG.isHermitian hd] at hf
    exact hf
  · intro hs
    apply (separableOperation_iff_ppt _ hp hd').mpr
    rw [P567.pt_pairNative, sixPTMatrix_reconstruct G hG.isHermitian hd]
    exact hs.submatrix (finProdFinEquiv (m := 2) (n := 2))

/-- Same exact six-entry dictionary with ALL normalized mixed separable input
semantics; the original PSD/unit-diagonal Gram hypotheses remain explicit. -/
theorem arbitrary_six_entry_full_nonentangling (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    Nonentangling G ↔
      (nativeSixPT (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
        (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1))).PosSemidef := by
  rw [nativeSixPT_reconstruct G hG.isHermitian hd]
  exact full_nonentangling_iff_ppt G hG hd

end SixBirdsQGGR.P598

#print axioms SixBirdsQGGR.P598.arbitrary_six_entry_criterion
#print axioms SixBirdsQGGR.P598.arbitrary_six_entry_full_nonentangling
#print axioms SixBirdsQGGR.P598.finFour_six_entry_criterion

end

-- P2477 scientific body: SEPControls.lean

/-! SOURCE ONLY. Constructive coherent endpoint and genuine support-loss control.
No general LOCC result is inferred from a product-Kraus implementation. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker Classical
open Matrix
namespace SixBirdsQGGR.P598
open P523 Mediation

theorem coherent_identity_operation : SeparableOperation (fun _ _ : Pair => (1 : ℂ)) := by
  refine ⟨1, (fun _ => 1), (fun _ => 1), ?_, ?_⟩
  · simp [ProductComplete, productOperator, Matrix.one_kronecker_one]
  · intro A
    ext i j
    simp [productMap, krausMap, productOperator, Matrix.one_kronecker_one,
      ControlledSchur.schur]

theorem zero_weight_term {α : Type*} [Fintype α] (E : ProductEnsemble α)
    (k : α) (hk : E.weight k = 0) (A : CMatrix Pair Pair) :
    productOperator (ensembleLeft E k) (ensembleRight E k) * A *
      (productOperator (ensembleLeft E k) (ensembleRight E k))ᴴ = 0 := by
  rw [zero_weight_operator E k hk]
  simp

theorem phaseGram_not_separableOperation : ¬ SeparableOperation P577.phaseGram := by
  intro h
  apply P577.phaseGram_not_ppt
  exact nonentangling_ppt _ (separableOperation_nonentangling _ h)

theorem phaseGram_not_nonentangling : ¬ PureNonentangling P577.phaseGram := by
  intro h
  exact P577.phaseGram_not_ppt (nonentangling_ppt _ h)

theorem phaseGram_not_full_nonentangling : ¬ Nonentangling P577.phaseGram := by
  intro h
  exact P577.phaseGram_not_ppt (full_nonentangling_ppt _ h)

/-- A single basis-product PPT output cannot replace ALL-input non-entangling. -/
theorem basis_test_is_insufficient :
    ¬ SeparableOperation P577.phaseGram ∧
      (ptRight (ControlledSchur.schur P577.phaseGram
        (projector P577.basisZero ⊗ₖ projector P577.basisZero))).PosSemidef := by
  refine ⟨phaseGram_not_separableOperation, ?_⟩
  exact P577.support_loss_ppt_control.2

end SixBirdsQGGR.P598

end
