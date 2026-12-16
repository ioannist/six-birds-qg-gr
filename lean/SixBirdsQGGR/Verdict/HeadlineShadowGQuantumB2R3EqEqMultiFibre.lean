import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqZControl
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchZControl

/-! Two-fibre cancellation for the doubly-equatorial matching alphabet. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMultiFibre

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqZControl
open HeadlineShadowGQuantumB2R3 (pauliZ)
open HeadlineShadowGQuantumB1 (swapWholeMatrix_localLiftA)
open ConcreteSemantics Mediation Process

open private det_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqZControl
open private swapMatching from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

private def matrixUnit (a b : Qubit) : QMat := Matrix.single a b 1

private theorem conjTranspose_matrixUnit_mul_apply (M N : QMat) (s t p q : Qubit) :
    (Mᴴ * matrixUnit s t * N) p q = star (M s p) * N t q := by
  fin_cases s <;> fin_cases t <;>
    simp [matrixUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem det_zero_of_proportional_rows (A : QMat) (c : Qubit → ℂ) (v : Qubit → ℂ)
    (h : ∀ a b, A a b = c a * v b) : A.det = 0 := by
  simp only [Matrix.det_fin_two, h]
  ring

/-- With two terms, every nonzero matrix-unit image in the Z line factors
through an invertible matrix on the two summand indices. Its two factors
then force all four blocks to have rank at most one, and the zero image of
the identity holds in each summand separately. -/
private theorem two_kraus_terms (A B C D : QMat) (z : QMat →ₗ[ℂ] ℂ)
    (hIdentity : z 1 = 0)
    (hLine : ∀ O, Aᴴ * O * B + Cᴴ * O * D = z O • pauliZ)
    (hNonzero : ∃ O, z O ≠ 0) :
    A.det = 0 ∧ B.det = 0 ∧ C.det = 0 ∧ D.det = 0 ∧ Aᴴ * B = 0 ∧ Cᴴ * D = 0 := by
  have hUnits (O : QMat) : O = ∑ a : Qubit, ∑ b : Qubit, O a b • matrixUnit a b := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [matrixUnit, Fin.sum_univ_two]
  obtain ⟨a, b, hab⟩ : ∃ a b, z (matrixUnit a b) ≠ 0 := by
    by_contra! hz
    obtain ⟨O,hO⟩ := hNonzero
    apply hO
    conv_lhs => rw [hUnits O]
    simp [hz]
  let L (s : Qubit) : QMat := fun p k => if k = 0 then star (A s p) else star (C s p)
  let R (t : Qubit) : QMat := fun k q => if k = 0 then B t q else D t q
  have hFactor (s t : Qubit) : L s * R t = z (matrixUnit s t) • pauliZ := by
    rw [← hLine]
    ext p q
    rw [Matrix.add_apply, conjTranspose_matrixUnit_mul_apply, conjTranspose_matrixUnit_mul_apply,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [L, R]
  have hDet : (L a * R b).det ≠ 0 := by
    rw [hFactor, Matrix.det_smul, det_pauliZ]
    exact mul_ne_zero (pow_ne_zero _ hab) (by norm_num)
  rw [Matrix.det_mul] at hDet
  have hLUnit : IsUnit (L a).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hDet)
  have hRUnit : IsUnit (R b).det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hDet)
  let α (s : Qubit) := z (matrixUnit s b) / z (matrixUnit a b)
  let β (t : Qubit) := z (matrixUnit a t) / z (matrixUnit a b)
  have hL (s : Qubit) : L s = α s • L a := by
    have he : L s * R b = (α s • L a) * R b := by
      rw [Matrix.smul_mul, hFactor, hFactor, smul_smul]
      simp [α, div_mul_cancel₀ _ hab]
    simpa only [Matrix.mul_nonsing_inv_cancel_right (R b) _ hRUnit] using
      congrArg (fun P : QMat => P * (R b)⁻¹) he
  have hR (t : Qubit) : R t = β t • R b := by
    have he : L a * R t = L a * (β t • R b) := by
      rw [Matrix.mul_smul, hFactor, hFactor, smul_smul]
      simp [β, div_mul_cancel₀ _ hab]
    simpa only [Matrix.nonsing_inv_mul_cancel_left (L a) _ hLUnit] using
      congrArg (fun P : QMat => (L a)⁻¹ * P) he
  have hScalar (s t : Qubit) : z (matrixUnit s t) = (α s * β t) * z (matrixUnit a b) := by
    have he := hFactor s t
    rw [hL s, hR t, Matrix.smul_mul, Matrix.mul_smul, hFactor, smul_smul, smul_smul] at he
    have he₀ := congrFun (congrFun he 0) 0
    simpa [pauliZ, mul_assoc] using he₀.symm
  have hSplit : (∑ s : Qubit, α s * β s) = 0 := by
    have he : (∑ s : Qubit, matrixUnit s s) = (1 : QMat) := by
      ext p q
      fin_cases p <;> fin_cases q <;>
        simp [matrixUnit, Fin.sum_univ_two]
    apply mul_right_cancel₀ hab
    rw [Finset.sum_mul, ← Finset.sum_congr rfl (fun s _ => hScalar s s), ← map_sum, he,
      hIdentity, zero_mul]
  have hAG (s p : Qubit) : star (A s p) = α s * star (A a p) := by
    simpa [L] using congrFun (congrFun (hL s) p) 0
  have hCG (s p : Qubit) : star (C s p) = α s * star (C a p) := by
    simpa [L] using congrFun (congrFun (hL s) p) 1
  have hBG (t q : Qubit) : B t q = β t * B b q := by
    simpa [R] using congrFun (congrFun (hR t) 0) q
  have hDG (t q : Qubit) : D t q = β t * D b q := by
    simpa [R] using congrFun (congrFun (hR t) 1) q
  have hGram (M N : QMat)
      (hM : ∀ s p, star (M s p) = α s * star (M a p))
      (hN : ∀ t q, N t q = β t * N b q) : Mᴴ * N = 0 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    calc
      _ = ∑ s : Qubit, (α s * β s) * (star (M a p) * N b q) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hM s p, hN s q]
        ring
      _ = 0 := by rw [← Finset.sum_mul, hSplit, zero_mul]
  have hStarRows (M : QMat)
      (hM : ∀ s p, star (M s p) = α s * star (M a p)) : M.det = 0 := by
    apply det_zero_of_proportional_rows M (fun s => star (α s)) (M a)
    intro s p
    simpa only [star_mul', star_star] using congrArg star (hM s p)
  exact ⟨hStarRows A hAG, det_zero_of_proportional_rows B β (B b) hBG,
    hStarRows C hCG, det_zero_of_proportional_rows D β (D b) hDG,
    hGram A B hAG hBG, hGram C D hCG hDG⟩

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem two_shared_fibre_consequences (g : SiteGate B) (i j k l : Bus B)
    (hkl : k ≠ l)
    (hShared : ∀ m : Bus B, m ≠ k → m ≠ l → siteFiber g m i = 0 ∨ siteFiber g m j = 0)
    (z : QMat →ₗ[ℂ] ℂ) (hIdentity : z 1 = 0)
    (hLine : ∀ O, (∑ m : Bus B, (siteFiber g m i)ᴴ * O * siteFiber g m j) = z O • pauliZ)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∀ m : Bus B, (siteFiber g m i)ᴴ * siteFiber g m j = 0 ∧
      (siteFiber g m i ≠ 0 → siteFiber g m j ≠ 0 →
        (siteFiber g m i).det = 0 ∧ (siteFiber g m j).det = 0) := by
  let f (P : QMat) (m : Bus B) := (siteFiber g m i)ᴴ * P * siteFiber g m j
  have hTwo (P : QMat) : f P k + f P l = z P • pauliZ := by
    rw [← hLine]
    change f P k + f P l = ∑ m : Bus B, f P m
    symm
    calc
      _ = ∑ m ∈ ({k, l} : Finset (Bus B)), f P m := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        have hk : m ≠ k := fun he => hm (by simp [he])
        have hl : m ≠ l := fun he => hm (by simp [he])
        rcases hShared m hk hl with he | he <;> simp [f, he]
      _ = _ := Finset.sum_pair hkl
  have hNonzero : z O ≠ 0 := by
    intro hz
    apply hBlock
    rw [siteHeisenbergBlock_eq_sum, hLine, hz, zero_smul]
  obtain ⟨hki,hkj,hli,hlj,hk,hl⟩ := two_kraus_terms _ _ _ _ z hIdentity hTwo ⟨O,hNonzero⟩
  intro m
  by_cases hm : m = k
  · subst m
    exact ⟨hk,fun _ _ => ⟨hki,hkj⟩⟩
  by_cases hn : m = l
  · subst m
    exact ⟨hl,fun _ _ => ⟨hli,hlj⟩⟩
  rcases hShared m hm hn with he | he
  · exact ⟨by simp [he], fun hi _ => (hi he).elim⟩
  · exact ⟨by simp [he], fun _ hj => (hj he).elim⟩

/-- A surviving two-fibre Alice cancellation has zero unweighted Gram
product on each output fibre, and both blocks of each common fibre are singular. -/
theorem eqeq_localA_two_shared_fibre_consequences (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j k l : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hShared : ∀ m : Bus B, m ≠ k → m ≠ l → siteFiber g m i = 0 ∨ siteFiber g m j = 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∀ m : Bus B, (siteFiber g m i)ᴴ * siteFiber g m j = 0 ∧
      (siteFiber g m i ≠ 0 → siteFiber g m j ≠ 0 →
        (siteFiber g m i).det = 0 ∧ (siteFiber g m j).det = 0) := by
  obtain ⟨z,hIdentity,hLine⟩ := eqeq_localA_off_phase_kraus_line ctx h g hg i j hij hOff
  exact two_shared_fibre_consequences g i j k l hkl hShared z hIdentity hLine O hBlock

/-- The two-fibre law applies independently to Bob's entire admitted alphabet. -/
theorem eqeq_localB_two_shared_fibre_consequences (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (i j k l : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hShared : ∀ m : Bus B, m ≠ k → m ≠ l → siteFiber g m i = 0 ∨ siteFiber g m j = 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∀ m : Bus B, (siteFiber g m i)ᴴ * siteFiber g m j = 0 ∧
      (siteFiber g m i ≠ 0 → siteFiber g m j ≠ 0 →
        (siteFiber g m i).det = 0 ∧ (siteFiber g m j).det = 0) := by
  obtain ⟨z,hIdentity,hLine⟩ := eqeq_localB_off_phase_kraus_line ctx h g hg i j hij hOff
  exact two_shared_fibre_consequences g i j k l hkl hShared z hIdentity hLine O hBlock

/-- A nonzero Alice cancellation cannot have a nonsingular summand block
on any common fibre when there are at most two such fibres. -/
theorem eqeq_localA_two_shared_fibre_false_of_nonsingular
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (i j k l m : Bus B)
    (hij : i ≠ j) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hShared : ∀ r : Bus B, r ≠ k → r ≠ l → siteFiber g r i = 0 ∨ siteFiber g r j = 0)
    (hi : siteFiber g m i ≠ 0) (hj : siteFiber g m j ≠ 0)
    (hDet : (siteFiber g m i).det ≠ 0 ∨ (siteFiber g m j).det ≠ 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) : False := by
  obtain ⟨hl,hr⟩ :=
    (eqeq_localA_two_shared_fibre_consequences ctx h g hg i j k l hij hOff hkl hShared O hBlock m).2 hi hj
  exact hDet.elim (fun h => h hl) (fun h => h hr)

/-- The nonsingular common-fibre exclusion also holds throughout Bob's alphabet. -/
theorem eqeq_localB_two_shared_fibre_false_of_nonsingular
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (i j k l m : Bus B)
    (hij : i ≠ j) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hShared : ∀ r : Bus B, r ≠ k → r ≠ l → siteFiber g r i = 0 ∨ siteFiber g r j = 0)
    (hi : siteFiber g m i ≠ 0) (hj : siteFiber g m j ≠ 0)
    (hDet : (siteFiber g m i).det ≠ 0 ∨ (siteFiber g m j).det ≠ 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) : False := by
  obtain ⟨hl,hr⟩ :=
    (eqeq_localB_two_shared_fibre_consequences ctx h g hg i j k l hij hOff hkl hShared O hBlock m).2 hi hj
  exact hDet.elim (fun h => h hl) (fun h => h hr)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem siteFiber_adjoint (g : SiteGate B) (k i : Bus B) :
    siteFiber gᴴ k i = (siteFiber g i k)ᴴ := rfl

omit [Nonempty B] in
private theorem adjoint_block_nonzero_of_reciprocal_support (g : SiteGate B) (i j k l : Bus B)
    (hij : i ≠ j) (hki : siteFiber g k i ≠ 0) (hli : siteFiber g l i ≠ 0)
    (hGram : (siteFiber g k i)ᴴ * siteFiber g k j = 0)
    (hBack : ∀ m : Bus B, m ≠ i → m ≠ j → siteFiber g k m = 0 ∨ siteFiber g l m = 0) :
    ∃ O : QMat, siteHeisenbergBlock gᴴ k l O ≠ 0 := by
  let A := siteFiber g k i
  let C := siteFiber g l i
  have hTwo (O : QMat) : siteHeisenbergBlock gᴴ k l O =
      A * O * Cᴴ + siteFiber g k j * O * (siteFiber g l j)ᴴ := by
    rw [siteHeisenbergBlock_eq_sum gᴴ k l O]
    calc
      _ = ∑ m : Bus B, siteFiber g k m * O * (siteFiber g l m)ᴴ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [siteFiber_adjoint g m k, siteFiber_adjoint g m l, Matrix.conjTranspose_conjTranspose]
      _ = ∑ m ∈ ({i,j} : Finset (Bus B)), siteFiber g k m * O * (siteFiber g l m)ᴴ := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        have hi : m ≠ i := fun he => hm (by simp [he])
        have hj : m ≠ j := fun he => hm (by simp [he])
        rcases hBack m hi hj with he | he <;> simp [he]
      _ = _ := Finset.sum_pair hij
  obtain ⟨p,s,hA⟩ : ∃ p s, A p s ≠ 0 := by
    by_contra! hz
    exact hki (Matrix.ext hz)
  obtain ⟨q,t,hC⟩ : ∃ q t, C q t ≠ 0 := by
    by_contra! hz
    exact hli (Matrix.ext hz)
  let O := matrixUnit s t
  refine ⟨O, fun hz => ?_⟩
  rw [hTwo] at hz
  have he : Aᴴ * (A * O * Cᴴ + siteFiber g k j * O * (siteFiber g l j)ᴴ) = Aᴴ * 0 :=
    congrArg (Aᴴ * ·) hz
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, show Aᴴ * siteFiber g k j = 0 from hGram,
    Matrix.zero_mul, add_zero, Matrix.mul_zero] at he
  have hn := (Matrix.conjTranspose_mul_self_mul_eq_zero A (O * Cᴴ)).mp
    (by simpa only [← Matrix.mul_assoc] using he)
  rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_conjTranspose A] at hn
  have hc := congrFun (congrFun hn p) q
  rw [show O = matrixUnit s t from rfl, conjTranspose_matrixUnit_mul_apply,
    Matrix.conjTranspose_apply, star_star, Matrix.conjTranspose_apply, Matrix.zero_apply] at hc
  exact mul_ne_zero hA (star_ne_zero.mpr hC) hc

/-- A cross-order Alice cancellation cannot have exactly two common output
fibres forming a same-order off-phase pair whose reciprocal overlap is confined
to the original two input labels. Unshared support is allowed at both ends. -/
theorem eqeq_localA_cross_order_two_shared_fibre_reciprocal_false
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (i j k l : Bus B)
    (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hSame : k.1 = l.1) (hOff' : h.H k l = 0)
    (hShared : ∀ m : Bus B, m ≠ k → m ≠ l → siteFiber g m i = 0 ∨ siteFiber g m j = 0)
    (hBack : ∀ m : Bus B, m ≠ i → m ≠ j → siteFiber g k m = 0 ∨ siteFiber g l m = 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) : False := by
  have hij : i ≠ j := fun he => hCross (congrArg Prod.fst he)
  have hki : siteFiber g k i ≠ 0 := by
    intro hk
    apply hBlock
    exact eqeq_localA_off_phase_zero_of_at_most_one_shared_fiber ctx h g hg i j l hij hOff
      (fun m hm => if he : m = k then Or.inl (he.symm ▸ hk) else hShared m he hm) O
  have hli : siteFiber g l i ≠ 0 := by
    intro hl
    apply hBlock
    exact eqeq_localA_off_phase_zero_of_at_most_one_shared_fiber ctx h g hg i j k hij hOff
      (fun m hm => if he : m = l then Or.inl (he.symm ▸ hl) else hShared m hm he) O
  have hGram := (eqeq_localA_two_shared_fibre_consequences ctx h g hg i j k l hij hOff hkl
    hShared O hBlock k).1
  obtain ⟨P,hP⟩ := adjoint_block_nonzero_of_reciprocal_support g i j k l hij hki hli hGram hBack
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨t,_,ht⟩ := eqeq_localA_off_phase_clock_transport ctx h gᴴ hAdj P k l hkl hOff' hP
  rw [← hSame] at ht
  obtain ⟨_,_,_,hn⟩ := eqeq_localA_cross_order_z_control ctx h g hg O i j hCross hOff hBlock
  exact hn _ t ht

/-- The reciprocal two-fibre cross-order exclusion applies to Bob as well. -/
theorem eqeq_localB_cross_order_two_shared_fibre_reciprocal_false
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) (i j k l : Bus B)
    (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hSame : k.1 = l.1) (hOff' : h.H k l = 0)
    (hShared : ∀ m : Bus B, m ≠ k → m ≠ l → siteFiber g m i = 0 ∨ siteFiber g m j = 0)
    (hBack : ∀ m : Bus B, m ≠ i → m ≠ j → siteFiber g k m = 0 ∨ siteFiber g l m = 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) : False := by
  have hm : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact eqeq_localA_cross_order_two_shared_fibre_reciprocal_false ctx.swap (swapMatching ctx h)
    g hm i j k l hCross hOff hkl hSame hOff' hShared hBack O hBlock

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMultiFibre
