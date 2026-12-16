import Lean.Util.CollectAxioms
import SixBirdsQGGR.Tensors.FiniteProduct
import SixBirdsQGGR.Process.TraceProbability

/-! SOURCE ONLY. A binary product measurement on the actual dependent product
basis. Owning provider reuse requires the selected current operational closure
to match its genuine accepted provenance before any consumer compilation.
No measurement optimum, error cap, physical ancestry or runtime authority. -/
noncomputable section
open scoped BigOperators ComplexOrder

namespace SixBirdsQGGR.P768ProductBinaryBorn

universe u v
variable {K : Type u} [Fintype K] [DecidableEq K]
variable {H : K → Type v} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Local effects are genuine operators; positivity and completeness are hypotheses. -/
def productEffect (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool) :
    CMatrix (∀ i, H i) (∀ i, H i) := FiniteTensor.matrix (fun i => E i (y i))

/-- Effect-first ordinary Born trace, permitting general mixed local densities. -/
def localComplexBorn (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (i : K) (b : Bool) : ℂ :=
  Matrix.trace (E i b * (ρ i).matrix)

def localMass (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (i : K) (b : Bool) : ℝ :=
  (localComplexBorn ρ E i b).re

/-- Actual product effect paired with the constructed owning product density. -/
def complexBorn (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool) : ℂ :=
  Matrix.trace (productEffect E y * (FiniteTensor.density ρ).matrix)

def bornMass (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool) : ℝ :=
  (complexBorn ρ E y).re

theorem localEffect_sum (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hcomplete : ∀ i, E i false + E i true = 1) (i : K) :
    (∑ b, E i b) = 1 := by
  rw [Fintype.sum_bool, add_comm]
  exact hcomplete i

theorem productEffect_posSemidef (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (y : K → Bool) :
    (productEffect E y).PosSemidef :=
  FiniteTensor.matrix_posSemidef _ (fun i => hE i (y i))

/-- Completeness is derived entrywise, including the empty index family. -/
theorem productEffect_sum (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hcomplete : ∀ i, E i false + E i true = 1) :
    (∑ y : K → Bool, productEffect E y) = 1 := by
  have hs : (∑ y : K → Bool, productEffect E y) =
      FiniteTensor.matrix (fun i => ∑ b, E i b) := by
    ext p q
    simp only [Matrix.sum_apply, productEffect, FiniteTensor.matrix_apply]
    exact (Fintype.prod_sum (fun i b => E i b (p i) (q i))).symm
  rw [hs]
  have he : (fun i => ∑ b, E i b) = (fun i => (1 : CMatrix (H i) (H i))) :=
    funext (localEffect_sum E hcomplete)
  rw [he]
  exact FiniteTensor.matrix_one

/-- Full COMPLEX factorization is proved before taking real parts. -/
theorem complexBorn_factor (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool) :
    complexBorn ρ E y = ∏ i, localComplexBorn ρ E i (y i) := by
  change Matrix.trace (FiniteTensor.matrix (fun i => E i (y i)) *
    FiniteTensor.matrix (fun i => (ρ i).matrix)) = _
  rw [← FiniteTensor.matrix_mul]
  exact FiniteTensor.trace_matrix _

theorem localComplexBorn_nonneg (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (i : K) (b : Bool) :
    0 ≤ localComplexBorn ρ E i b :=
  Process.trace_psd_pairing _ _ (hE i b) (ρ i).positive

theorem localMass_nonneg (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (i : K) (b : Bool) :
    0 ≤ localMass ρ E i b :=
  (Complex.nonneg_iff.mp (localComplexBorn_nonneg ρ E hE i b)).1

/-- ComplexOrder positivity forces the imaginary part to vanish. -/
theorem localComplexBorn_im (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (i : K) (b : Bool) :
    (localComplexBorn ρ E i b).im = 0 :=
  (Complex.nonneg_iff.mp (localComplexBorn_nonneg ρ E hE i b)).2.symm

theorem localComplexBorn_eq_real (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (i : K) (b : Bool) :
    localComplexBorn ρ E i b = (localMass ρ E i b : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using localComplexBorn_im ρ E hE i b

/-- Real product factorization uses proved reality, never re(product)=product(re). -/
theorem bornMass_factor (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (y : K → Bool) :
    bornMass ρ E y = ∏ i, localMass ρ E i (y i) := by
  unfold bornMass
  rw [complexBorn_factor]
  calc
    (∏ i, localComplexBorn ρ E i (y i)).re =
        (∏ i, (localMass ρ E i (y i) : ℂ)).re := by
      congr 1
      exact Finset.prod_congr rfl (fun i _ => localComplexBorn_eq_real ρ E hE i (y i))
    _ = ∏ i, localMass ρ E i (y i) :=
      congrArg Complex.re (Complex.ofReal_prod Finset.univ
        (fun i => localMass ρ E i (y i))).symm

theorem complexBorn_nonneg (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (y : K → Bool) :
    0 ≤ complexBorn ρ E y :=
  Process.trace_psd_pairing _ _ (productEffect_posSemidef E hE y)
    (FiniteTensor.density ρ).positive

theorem bornMass_nonneg (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (y : K → Bool) :
    0 ≤ bornMass ρ E y :=
  (Complex.nonneg_iff.mp (complexBorn_nonneg ρ E hE y)).1

theorem complexBorn_im (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (y : K → Bool) :
    (complexBorn ρ E y).im = 0 :=
  (Complex.nonneg_iff.mp (complexBorn_nonneg ρ E hE y)).2.symm

theorem localComplexBorn_sum_one (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hcomplete : ∀ i, E i false + E i true = 1) (i : K) :
    (∑ b, localComplexBorn ρ E i b) = 1 := by
  calc
    _ = Matrix.trace ((∑ b, E i b) * (ρ i).matrix) := by
      simp only [localComplexBorn, Finset.sum_mul, Matrix.trace_sum]
    _ = 1 := by rw [localEffect_sum E hcomplete, Matrix.one_mul, (ρ i).trace_one]

theorem localMass_sum_one (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hcomplete : ∀ i, E i false + E i true = 1) (i : K) :
    (∑ b, localMass ρ E i b) = 1 := by
  calc
    _ = (∑ b, localComplexBorn ρ E i b).re := (Complex.re_sum _ _).symm
    _ = 1 := congrArg Complex.re (localComplexBorn_sum_one ρ E hcomplete i)

theorem complexBorn_sum_one (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hcomplete : ∀ i, E i false + E i true = 1) :
    (∑ y : K → Bool, complexBorn ρ E y) = 1 := by
  calc
    _ = Matrix.trace ((∑ y : K → Bool, productEffect E y) *
        (FiniteTensor.density ρ).matrix) := by
      simp only [complexBorn, Finset.sum_mul, Matrix.trace_sum]
    _ = 1 := by rw [productEffect_sum E hcomplete, Matrix.one_mul,
      (FiniteTensor.density ρ).trace_one]

theorem bornMass_sum_one (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hcomplete : ∀ i, E i false + E i true = 1) :
    (∑ y : K → Bool, bornMass ρ E y) = 1 := by
  calc
    _ = (∑ y : K → Bool, complexBorn ρ E y).re := (Complex.re_sum _ _).symm
    _ = 1 := congrArg Complex.re (complexBorn_sum_one ρ E hcomplete)

theorem localMass_le_one (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1) (i : K) (b : Bool) :
    localMass ρ E i b ≤ 1 := by
  calc
    _ ≤ ∑ c, localMass ρ E i c := Finset.single_le_sum
      (fun c _ => localMass_nonneg ρ E hE i c) (Finset.mem_univ b)
    _ = 1 := localMass_sum_one ρ E hcomplete i

theorem bornMass_le_one (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1) (y : K → Bool) :
    bornMass ρ E y ≤ 1 := by
  calc
    _ ≤ ∑ z, bornMass ρ E z := Finset.single_le_sum
      (fun z _ => bornMass_nonneg ρ E hE z) (Finset.mem_univ y)
    _ = 1 := bornMass_sum_one ρ E hcomplete

/-- Actual event mass, defined by summing the Born law, not by a product formula. -/
def eventMass (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (A : K → Finset Bool) : ℝ :=
  ∑ y : K → Bool, if ∀ i, y i ∈ A i then bornMass ρ E y else 0

theorem eventMass_factor (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (A : K → Finset Bool) :
    eventMass ρ E A = ∏ i, ∑ b ∈ A i, localMass ρ E i b := by
  classical
  unfold eventMass
  calc
    _ = ∑ y : K → Bool, ∏ i,
        if y i ∈ A i then localMass ρ E i (y i) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : ∀ i, y i ∈ A i
      · rw [if_pos hy, bornMass_factor ρ E hE]
        exact Finset.prod_congr rfl (fun i _ => (if_pos (hy i)).symm)
      · rw [if_neg hy]
        obtain ⟨i, hi⟩ := not_forall.mp hy
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    _ = ∏ i, ∑ b : Bool, if b ∈ A i then localMass ρ E i b else 0 :=
      (Fintype.prod_sum (fun (i : K) (b : Bool) => if b ∈ A i then localMass ρ E i b else 0)).symm
    _ = ∏ i, ∑ b ∈ A i, localMass ρ E i b :=
      Finset.prod_congr rfl (fun i _ => Finset.sum_ite_mem_eq (A i) _)

def marginalMass (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (S : Finset K) (z : K → Bool) : ℝ :=
  ∑ y : K → Bool, if ∀ i ∈ S, y i = z i then bornMass ρ E y else 0

/-- Every coordinate cylinder is computed by an actual finite Born sum. -/
theorem marginalMass_factor (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1) (S : Finset K) (z : K → Bool) :
    marginalMass ρ E S z = ∏ i ∈ S, localMass ρ E i (z i) := by
  classical
  let A : K → Finset Bool := fun i => if i ∈ S then {z i} else Finset.univ
  have hc (y : K → Bool) : (∀ i, y i ∈ A i) ↔ (∀ i ∈ S, y i = z i) := by
    constructor
    · intro h i hi
      simpa [A, hi] using h i
    · intro h i
      by_cases hi : i ∈ S
      · simpa [A, hi] using h i hi
      · simp [A, hi]
  calc
    _ = eventMass ρ E A := by
      unfold marginalMass eventMass
      apply Finset.sum_congr rfl
      intro y _
      simp only [hc y]
    _ = ∏ i, ∑ b ∈ A i, localMass ρ E i b := eventMass_factor ρ E hE A
    _ = ∏ i, if i ∈ S then localMass ρ E i (z i) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [A, hi]
      · simpa [A, hi] using localMass_sum_one ρ E hcomplete i
    _ = ∏ i ∈ S, localMass ρ E i (z i) := Finset.prod_ite_mem_eq S _

theorem marginalMass_singleton (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1) (i : K) (z : K → Bool) :
    marginalMass ρ E {i} z = localMass ρ E i (z i) := by
  rw [marginalMass_factor ρ E hE hcomplete]
  simp

/-- Finite cylinder factorization only; no Measure or iIndepFun adapter is asserted. -/
theorem marginalMass_disjoint (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1)
    (S T : Finset K) (hST : Disjoint S T) (z : K → Bool) :
    marginalMass ρ E (S ∪ T) z = marginalMass ρ E S z * marginalMass ρ E T z := by
  rw [marginalMass_factor ρ E hE hcomplete, marginalMass_factor ρ E hE hcomplete,
    marginalMass_factor ρ E hE hcomplete]
  exact Finset.prod_union hST

theorem productEffect_empty_entry [IsEmpty K]
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool)
    (p q : ∀ i, H i) : productEffect E y p q = 1 := by
  simp [productEffect, FiniteTensor.matrix]

theorem complexBorn_empty [IsEmpty K] (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool) : complexBorn ρ E y = 1 := by
  rw [complexBorn_factor]
  simp

theorem bornMass_empty [IsEmpty K] (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i)) (y : K → Bool) : bornMass ρ E y = 1 := by
  simp [bornMass, complexBorn_empty]

theorem density_empty_local_false (ρ : ∀ i, Density (H i)) (i : K) [IsEmpty (H i)] :
    False := by
  have hz : Matrix.trace (ρ i).matrix = 0 := by simp [Matrix.trace]
  exact (zero_ne_one : (0 : ℂ) ≠ 1) (hz.symm.trans (ρ i).trace_one)

/-- The actual measured report law, with every probability property derived. -/
theorem product_binary_born_law (ρ : ∀ i, Density (H i))
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef)
    (hcomplete : ∀ i, E i false + E i true = 1) :
    (∀ y, 0 ≤ bornMass ρ E y ∧ bornMass ρ E y ≤ 1) ∧
    (∑ y : K → Bool, bornMass ρ E y) = 1 ∧
    (∀ y, bornMass ρ E y = ∏ i, localMass ρ E i (y i)) := by
  exact ⟨fun y => ⟨bornMass_nonneg ρ E hE y, bornMass_le_one ρ E hE hcomplete y⟩,
    bornMass_sum_one ρ E hcomplete, bornMass_factor ρ E hE⟩

theorem pure_bornMass_factor (a : ∀ i, H i → ℂ)
    (ha : ∀ i, ∑ x, a i x * star (a i x) = 1)
    (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (y : K → Bool) :
    bornMass (fun i => Density.pure (a i) (ha i)) E y =
      ∏ i, (Matrix.trace (E i (y i) * Matrix.vecMulVec (a i) (star (a i)))).re := by
  exact bornMass_factor (fun i => Density.pure (a i) (ha i)) E hE y

end SixBirdsQGGR.P768ProductBinaryBorn

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `ProductBinaryBorn do throwError "P772 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.P768ProductBinaryBorn.productEffect, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localComplexBorn, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localMass, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.complexBorn, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.bornMass, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localEffect_sum, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.productEffect_posSemidef, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.productEffect_sum, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.complexBorn_factor, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localComplexBorn_nonneg, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localMass_nonneg, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localComplexBorn_im, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localComplexBorn_eq_real, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.bornMass_factor, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.complexBorn_nonneg, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.bornMass_nonneg, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.complexBorn_im, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localComplexBorn_sum_one, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localMass_sum_one, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.complexBorn_sum_one, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.bornMass_sum_one, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.localMass_le_one, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.bornMass_le_one, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.eventMass, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.eventMass_factor, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.marginalMass, "DEFINITION"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.marginalMass_factor, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.marginalMass_singleton, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.marginalMass_disjoint, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.productEffect_empty_entry, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.complexBorn_empty, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.bornMass_empty, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.density_empty_local_false, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.product_binary_born_law, "THEOREM"),
    (`SixBirdsQGGR.P768ProductBinaryBorn.pure_bornMass_factor, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P772 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P772 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P772 unsafe/partial {n}"
    logInfo m!"P772_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P772 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P772 unexpected axiom {n}"
  logInfo m!"P772_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P772_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"


#print axioms SixBirdsQGGR.P768ProductBinaryBorn.productEffect_sum
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.complexBorn_factor
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.localComplexBorn_eq_real
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.bornMass_factor
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.eventMass_factor
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.marginalMass_factor
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.product_binary_born_law
#print axioms SixBirdsQGGR.P768ProductBinaryBorn.pure_bornMass_factor
