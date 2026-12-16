import SixBirdsQGGR.Mediation.NativeFullPreparationRecord
import SixBirdsQGGR.Mediation.UnitarySquareRoot

/-! P2697 UNEXECUTED SOURCE. Arbitrary four-branch unitary synthesis on the
SAME finite M carrying an ACTUAL qubit tensor factor. Rest and correlated
preparations are unrestricted. A borrowed-bit AB-CNOT is derived from four
local gates; it is never an opcode. The 13-gate existence endpoint consumes
the independently constructed unitary-square-root law. No extra register,
phase restriction, target-shaped input field or full-D2 claim. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis
open FixedMediatorWords ProcessEmbedding NativeFullPreparationRecord

universe u v
variable {M : Type u} {Rest : Type v}
  [Fintype M] [DecidableEq M] [Fintype Rest] [DecidableEq Rest]

def localCoordinates (e : M ≃ Qubit × Rest) :
    (Qubit × M) ≃ (Qubit × Qubit) × Rest where
  toFun p := ((p.1, (e p.2).1), (e p.2).2)
  invFun p := (p.1.1, e.symm (p.1.2, p.2))
  left_inv := by
    rintro ⟨a,m⟩
    change (a, e.symm (e m)) = (a,m)
    rw [e.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨a,q⟩,r⟩
    change ((a, (e (e.symm (q,r))).1), (e (e.symm (q,r))).2) = ((a,q),r)
    rw [e.apply_symm_apply]

def localPermutation (e : M ≃ Qubit × Rest) (p : Equiv.Perm (Qubit × Qubit)) :
    Equiv.Perm (Qubit × M) :=
  ((localCoordinates e).trans (Equiv.prodCongr p (Equiv.refl Rest))).trans (localCoordinates e).symm

def spectatorPermutation (j : Whole M ≃ Qubit × (Qubit × M))
    (p : Equiv.Perm (Qubit × M)) : Equiv.Perm (Whole M) :=
  (j.trans (Equiv.prodCongr (Equiv.refl Qubit) p)).trans j.symm

theorem spectator_matrix (j : Whole M ≃ Qubit × (Qubit × M))
    (p : Equiv.Perm (Qubit × M)) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ perm p).submatrix j j = perm (spectatorPermutation j p) := by
  ext i k
  have ht : i = spectatorPermutation j p k ↔ j i = ((j k).1, p (j k).2) := by
    change i = j.symm ((j k).1, p (j k).2) ↔ j i = ((j k).1, p (j k).2)
    constructor
    · intro h
      rw [h, j.apply_symm_apply]
    · intro h
      apply j.injective
      rw [h, j.apply_symm_apply]
  by_cases hs : (j i).1 = (j k).1 <;>
    by_cases hl : (j i).2 = p (j k).2 <;>
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      perm_entry, ht, Prod.ext_iff, hs, hl]

def amPermutation (e : M ≃ Qubit × Rest) : Equiv.Perm (Whole M) :=
  spectatorPermutation agLayout (localPermutation e pathCnot)

def mbPermutation (e : M ≃ Qubit × Rest) : Equiv.Perm (Whole M) :=
  spectatorPermutation bgLayout (localPermutation e reverseCnot)

def abPermutation : Equiv.Perm (Whole M) := Equiv.prodCongr pathCnot (Equiv.refl M)

theorem am_apply (e : M ≃ Qubit × Rest) (a b : Qubit) (m : M) :
    amPermutation e ((a,b),m) =
      ((a,b), e.symm (NativeFullPreparationRecord.xor a (e m).1, (e m).2)) := rfl

theorem mb_apply (e : M ≃ Qubit × Rest) (a b : Qubit) (m : M) :
    mbPermutation e ((a,b),m) = ((a, NativeFullPreparationRecord.xor (e m).1 b),m) := by
  change ((a, NativeFullPreparationRecord.xor (e m).1 b), e.symm (e m)) = _
  rw [e.symm_apply_apply]

/-- Eight active-bit cases, with the entire remainder retained symbolically. -/
theorem bridge_permutation (e : M ≃ Qubit × Rest) :
    mbPermutation e * amPermutation e * mbPermutation e * amPermutation e = abPermutation := by
  apply Equiv.ext
  rintro ⟨⟨a,b⟩,m⟩
  change (mbPermutation e * amPermutation e * mbPermutation e * amPermutation e) ((a,b),m) =
    ((a, NativeFullPreparationRecord.xor a b),m)
  simp only [Equiv.Perm.mul_apply, am_apply, mb_apply, e.apply_symm_apply]
  have hm : e.symm ((e m).1, (e m).2) = m := e.symm_apply_apply m
  generalize hq : (e m).1 = q at *
  delta NativeFullPreparationRecord.xor
  fin_cases a <;> fin_cases b <;> fin_cases q <;> norm_num [hm]
  all_goals exact hm

def baseW (U : Path → CMatrix M M) (a : Qubit) : CMatrix M M := U (a,0)
def baseV (U : Path → CMatrix M M) (b : Qubit) : CMatrix M M :=
  if b=0 then 1 else U (0,1) * (U (0,0))ᴴ
def baseTable (U : Path → CMatrix M M) (x : Path) : CMatrix M M := baseV U x.2 * baseW U x.1
def residual (U : Path → CMatrix M M) : CMatrix M M := U (1,1) * (baseTable U (1,1))ᴴ

theorem baseW_valid (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (a : Qubit) :
    IsEncoding (baseW U a) := hU (a,0)

theorem baseV_valid (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (b : Qubit) :
    IsEncoding (baseV U b) := by
  fin_cases b
  · change (1 : CMatrix M M)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact encoding_mul _ _ (hU (0,1)) (encoding_adjoint _ (hU (0,0)))

theorem baseTable_valid (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (x : Path) :
    IsEncoding (baseTable U x) := encoding_mul _ _ (baseV_valid U hU x.2) (baseW_valid U hU x.1)

theorem residual_valid (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    IsEncoding (residual U) :=
  encoding_mul _ _ (hU (1,1)) (encoding_adjoint _ (baseTable_valid U hU (1,1)))

def correction (C : CMatrix M M) (x : Path) : CMatrix M M := if x=(1,1) then C else 1

theorem residual_corrects (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (x : Path) :
    correction (residual U) x * baseTable U x = U x := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · change (1 : CMatrix M M) * (1 * U (0,0)) = U (0,0)
    simp only [Matrix.one_mul]
  · change (1 : CMatrix M M) * ((U (0,1) * (U (0,0))ᴴ) * U (0,0)) = U (0,1)
    rw [Matrix.one_mul, Matrix.mul_assoc, show (U (0,0))ᴴ * U (0,0) = 1 from hU (0,0), Matrix.mul_one]
  · change (1 : CMatrix M M) * (1 * U (1,0)) = U (1,0)
    simp only [Matrix.one_mul]
  · change (U (1,1) * (baseTable U (1,1))ᴴ) * baseTable U (1,1) = U (1,1)
    rw [Matrix.mul_assoc,
      show (baseTable U (1,1))ᴴ * baseTable U (1,1) = 1 from baseTable_valid U hU (1,1), Matrix.mul_one]

def rootSwitch (S : CMatrix M M) (b : Qubit) : CMatrix M M := if b=0 then 1 else S
def rootDaggerSwitch (S : CMatrix M M) (b : Qubit) : CMatrix M M := if b=0 then 1 else Sᴴ

theorem rootSwitch_valid (S : CMatrix M M) (hS : IsEncoding S) (b : Qubit) : IsEncoding (rootSwitch S b) := by
  fin_cases b
  · change (1 : CMatrix M M)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact hS

theorem rootDaggerSwitch_valid (S : CMatrix M M) (hS : IsEncoding S) (b : Qubit) :
    IsEncoding (rootDaggerSwitch S b) := by
  fin_cases b
  · change (1 : CMatrix M M)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact encoding_adjoint _ hS

theorem root_toffoli_branch (C S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S=C) (a b : Qubit) :
    rootSwitch S a * rootDaggerSwitch S (NativeFullPreparationRecord.xor a b) * rootSwitch S b = correction C (a,b) := by
  have hl : Sᴴ * S = 1 := hS
  have hr : S * Sᴴ = 1 := mul_eq_one_comm.mp hS
  delta NativeFullPreparationRecord.xor
  fin_cases a <;> fin_cases b <;>
    norm_num [rootSwitch, rootDaggerSwitch, correction, hl, hr, hSq]

inductive Code where
  | ba | bb | am | mb | rootA | rootB | rootBadj
  deriving DecidableEq

def lab : Code → Lab
  | .ba | .am | .rootA => .a
  | .bb | .mb | .rootB | .rootBadj => .b

def localOperation (e : M ≃ Qubit × Rest) (U : Path → CMatrix M M) (S : CMatrix M M) :
    Code → CMatrix (Qubit × M) (Qubit × M)
  | .ba => ControlledSchur.controlled (baseW U)
  | .bb => ControlledSchur.controlled (baseV U)
  | .am => perm (localPermutation e pathCnot)
  | .mb => perm (localPermutation e reverseCnot)
  | .rootA | .rootB => ControlledSchur.controlled (rootSwitch S)
  | .rootBadj => ControlledSchur.controlled (rootDaggerSwitch S)

theorem localOperation_valid (e : M ≃ Qubit × Rest) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) (c : Code) :
    IsEncoding (localOperation e U S c) := by
  cases c
  · exact ControlledSchur.controlled_isometry _ (baseW_valid U hU)
  · exact ControlledSchur.controlled_isometry _ (baseV_valid U hU)
  · exact perm_valid (localPermutation e pathCnot)
  · exact perm_valid (localPermutation e reverseCnot)
  · exact ControlledSchur.controlled_isometry _ (rootSwitch_valid S hS)
  · exact ControlledSchur.controlled_isometry _ (rootSwitch_valid S hS)
  · exact ControlledSchur.controlled_isometry _ (rootDaggerSwitch_valid S hS)

def alphabet (e : M ≃ Qubit × Rest) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) : NativeAlphabet Code M :=
  ⟨lab, localOperation e U S, localOperation_valid e U hU S hS⟩

def bridgeSchedule : List Code := [.am, .mb, .am, .mb]
def baseSchedule : List Code := [.ba, .bb]
def correctionSchedule : List Code := [.rootB] ++ bridgeSchedule ++ [.rootBadj] ++ bridgeSchedule ++ [.rootA]
def fullSchedule : List Code := baseSchedule ++ correctionSchedule

theorem fullSchedule_length : fullSchedule.length = 13 := rfl

section Construction
variable (e : M ≃ Qubit × Rest) (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
  (S : CMatrix M M) (hS : IsEncoding S)

theorem primitive_local (c : Code) :
    globalOperation (alphabet e U hU S hS) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation e U S c).submatrix agLayout agLayout ∨
    globalOperation (alphabet e U hU S hS) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation e U S c).submatrix bgLayout bgLayout :=
  globalOperation_local (alphabet e U hU S hS) c

theorem primitive_valid (c : Code) : IsEncoding (globalOperation (alphabet e U hU S hS) c) :=
  globalOperation_valid (alphabet e U hU S hS) c

theorem am_dictionary : globalOperation (alphabet e U hU S hS) .am = perm (amPermutation e) :=
  spectator_matrix agLayout (localPermutation e pathCnot)

theorem mb_dictionary : globalOperation (alphabet e U hU S hS) .mb = perm (mbPermutation e) :=
  spectator_matrix bgLayout (localPermutation e reverseCnot)

theorem ba_dictionary : globalOperation (alphabet e U hU S hS) .ba =
    ControlledSchur.controlled (fun x : Path => baseW U x.1) := ag_dictionary (baseW U)
theorem bb_dictionary : globalOperation (alphabet e U hU S hS) .bb =
    ControlledSchur.controlled (fun x : Path => baseV U x.2) := bg_dictionary (baseV U)
theorem as_dictionary : globalOperation (alphabet e U hU S hS) .rootA =
    ControlledSchur.controlled (fun x : Path => rootSwitch S x.1) := ag_dictionary (rootSwitch S)
theorem bs_dictionary : globalOperation (alphabet e U hU S hS) .rootB =
    ControlledSchur.controlled (fun x : Path => rootSwitch S x.2) := bg_dictionary (rootSwitch S)
theorem bsd_dictionary : globalOperation (alphabet e U hU S hS) .rootBadj =
    ControlledSchur.controlled (fun x : Path => rootDaggerSwitch S x.2) := bg_dictionary (rootDaggerSwitch S)

theorem circuit_append (s t : List Code) : circuit (alphabet e U hU S hS) (s++t) =
    circuit (alphabet e U hU S hS) t * circuit (alphabet e U hU S hS) s := by
  induction s with
  | nil =>
    change circuit (alphabet e U hU S hS) t = circuit (alphabet e U hU S hS) t * 1
    exact (Matrix.mul_one _).symm
  | cons c s ih =>
    change circuit (alphabet e U hU S hS) (s++t) * globalOperation (alphabet e U hU S hS) c =
      circuit (alphabet e U hU S hS) t * (circuit (alphabet e U hU S hS) s * globalOperation (alphabet e U hU S hS) c)
    rw [ih, Matrix.mul_assoc]

theorem circuit_single (c : Code) : circuit (alphabet e U hU S hS) [c] = globalOperation (alphabet e U hU S hS) c := by
  change (1 : CMatrix (Whole M) (Whole M)) * globalOperation (alphabet e U hU S hS) c = _
  exact Matrix.one_mul _

theorem bridge_dictionary : circuit (alphabet e U hU S hS) bridgeSchedule = perm abPermutation := by
  change (((1 * globalOperation (alphabet e U hU S hS) .mb) * globalOperation (alphabet e U hU S hS) .am) *
    globalOperation (alphabet e U hU S hS) .mb) * globalOperation (alphabet e U hU S hS) .am = _
  rw [Matrix.one_mul, am_dictionary, mb_dictionary, perm_mul, perm_mul, perm_mul, bridge_permutation]

theorem base_dictionary : circuit (alphabet e U hU S hS) baseSchedule = ControlledSchur.controlled (baseTable U) := by
  change (1 * globalOperation (alphabet e U hU S hS) .bb) * globalOperation (alphabet e U hU S hS) .ba = _
  rw [Matrix.one_mul, ba_dictionary, bb_dictionary]
  exact ControlledSchur.controlled_mul _ _
end Construction

theorem ab_self_adjoint : (perm (abPermutation (M := M)))ᴴ = perm abPermutation := by
  rw [perm_adjoint]
  apply congrArg perm
  apply Equiv.ext
  rintro ⟨⟨a,b⟩,m⟩
  rfl

theorem ab_controlled_conjugation (T : Path → CMatrix M M) :
    perm abPermutation * ControlledSchur.controlled T * perm abPermutation =
      ControlledSchur.controlled (fun x => T (pathCnot x)) := by
  calc
    _ = perm abPermutation * ControlledSchur.controlled T * (perm abPermutation)ᴴ := by rw [ab_self_adjoint]
    _ = _ := by
      rw [perm_conjugation]
      ext ⟨x,m⟩ ⟨y,n⟩
      change (if pathCnot x=pathCnot y then T (pathCnot x) m n else 0) =
        (if x=y then T (pathCnot x) m n else 0)
      by_cases h : x=y
      · subst y
        simp only [if_pos rfl]
      · have hp : pathCnot x ≠ pathCnot y := fun hp => h (pathCnot.injective hp)
        simp only [if_neg hp, if_neg h]

section RootConstruction
variable (e : M ≃ Qubit × Rest) (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
  (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S=residual U)

theorem correction_native_product : circuit (alphabet e U hU S hS) correctionSchedule =
    globalOperation (alphabet e U hU S hS) .rootA * circuit (alphabet e U hU S hS) bridgeSchedule *
      globalOperation (alphabet e U hU S hS) .rootBadj * circuit (alphabet e U hU S hS) bridgeSchedule *
        globalOperation (alphabet e U hU S hS) .rootB := by
  simp only [correctionSchedule, circuit_append, circuit_single, Matrix.mul_assoc]

include hSq

theorem correction_dictionary : circuit (alphabet e U hU S hS) correctionSchedule =
    ControlledSchur.controlled (correction (residual U)) := by
  rw [correction_native_product, as_dictionary, bsd_dictionary, bs_dictionary, bridge_dictionary]
  calc
    _ = ControlledSchur.controlled (fun x : Path => rootSwitch S x.1) *
      (perm abPermutation * ControlledSchur.controlled (fun x : Path => rootDaggerSwitch S x.2) * perm abPermutation) *
        ControlledSchur.controlled (fun x : Path => rootSwitch S x.2) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ab_controlled_conjugation, ControlledSchur.controlled_mul, ControlledSchur.controlled_mul]
      apply congrArg ControlledSchur.controlled
      funext x
      rcases x with ⟨a,b⟩
      exact root_toffoli_branch _ S hS hSq a b

theorem circuit_dictionary : circuit (alphabet e U hU S hS) fullSchedule = ControlledSchur.controlled U := by
  rw [fullSchedule, circuit_append, correction_dictionary e U hU S hS hSq, base_dictionary, ControlledSchur.controlled_mul]
  apply congrArg ControlledSchur.controlled
  funext x
  exact residual_corrects U hU x

theorem all_joint_matrix_return (T : CMatrix (Whole M) (Whole M)) :
    circuit (alphabet e U hU S hS) fullSchedule * T *
      (circuit (alphabet e U hU S hS) fullSchedule)ᴴ =
      ControlledSchur.controlled U * T * (ControlledSchur.controlled U)ᴴ := by
  rw [circuit_dictionary e U hU S hS hSq]

theorem all_matrix_full_return (A : CMatrix Path Path) (B : CMatrix M M) :
    circuit (alphabet e U hU S hS) fullSchedule * (A ⊗ₖ B) *
      (circuit (alphabet e U hU S hS) fullSchedule)ᴴ =
    ControlledSchur.controlled U * (A ⊗ₖ B) * (ControlledSchur.controlled U)ᴴ := by
  rw [circuit_dictionary e U hU S hS hSq]

theorem all_matrix_schur_return (A : CMatrix Path Path) (B : CMatrix M M) :
    partialTraceRight (circuit (alphabet e U hU S hS) fullSchedule * (A ⊗ₖ B) *
      (circuit (alphabet e U hU S hS) fullSchedule)ᴴ) = ControlledSchur.schur (ControlledSchur.gram B U) A := by
  rw [circuit_dictionary e U hU S hS hSq]
  exact ControlledSchur.partial_trace_schur _ _ _

theorem native_density_return (ρ : Density Path) (σ : Density M) :
    ((nativeState (alphabet e U hU S hS) fullSchedule (ρ.tensor σ)).marginalRight).matrix =
      (ControlledSchur.dilationDensity σ U hU ρ).matrix :=
  congrArg partialTraceRight (all_matrix_full_return e U hU S hS hSq ρ.matrix σ.matrix)

theorem native_conditional_return (σ : Density M) (x : Path) :
    pathBlock (nativeState (alphabet e U hU S hS) fullSchedule ((pathDensity x).tensor σ)).matrix x =
      (σ.encode (U x) (hU x)).matrix := by
  change pathBlock (circuit (alphabet e U hU S hS) fullSchedule * ((pathDensity x).matrix ⊗ₖ σ.matrix) *
    (circuit (alphabet e U hU S hS) fullSchedule)ᴴ) x = _
  rw [circuit_dictionary e U hU S hS hSq]
  ext m n
  change (ControlledSchur.controlled U * ((pathDensity x).matrix ⊗ₖ σ.matrix) *
    (ControlledSchur.controlled U)ᴴ) (x,m) (x,n) = _
  rw [ControlledSchur.controlled_conjugation_entry]
  change ((if x=x then (1 : ℂ) else 0) * star (if x=x then (1 : ℂ) else 0)) *
    (U x * σ.matrix * (U x)ᴴ) m n = (U x * σ.matrix * (U x)ᴴ) m n
  simp only [if_pos rfl, ite_true, star_one, one_mul]

theorem every_original_effect (σ : Density M) (x : Path) (E : CMatrix M M) :
    (Matrix.trace (E * pathBlock (nativeState (alphabet e U hU S hS) fullSchedule
      ((pathDensity x).tensor σ)).matrix x)).re = Classification.born (σ.encode (U x) (hU x)) E :=
  congrArg (fun T : CMatrix M M => (Matrix.trace (E*T)).re) (native_conditional_return e U hU S hS hSq σ x)

theorem same_original_POVM {O : Type*} [Fintype O] (σ : Density M)
    (E : O → CMatrix M M) (hE : Classification.LegalPOVM E) :
    Classification.LegalPOVM E ∧ ∀ x o,
      (Matrix.trace (E o * pathBlock (nativeState (alphabet e U hU S hS) fullSchedule
        ((pathDensity x).tensor σ)).matrix x)).re =
          Classification.born (σ.encode (U x) (hU x)) (E o) :=
  ⟨hE, fun x o => every_original_effect e U hU S hS hSq σ x (E o)⟩
end RootConstruction

/-- The actual independently constructed root law discharges the root input.
The witness is operation data; table equality is a proved OUTPUT, not a field. -/
theorem exists_native_realizer (e : M ≃ Qubit × Rest) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) :
    ∃ (S : CMatrix M M) (hS : IsEncoding S), S*S=residual U ∧
      circuit (alphabet e U hU S hS) fullSchedule = ControlledSchur.controlled U ∧
      ∀ (ρ : Density Path) (σ : Density M),
        ((nativeState (alphabet e U hU S hS) fullSchedule (ρ.tensor σ)).marginalRight).matrix =
          (ControlledSchur.dilationDensity σ U hU ρ).matrix := by
  obtain ⟨S,hS,hSq⟩ := UnitarySquareRoot.exists_unitary_sqrt (residual U) (residual_valid U hU)
  exact ⟨S,hS,hSq,circuit_dictionary e U hU S hS hSq,native_density_return e U hU S hS hSq⟩

end SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis

#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.spectator_matrix
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.bridge_permutation
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.residual_valid
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.residual_corrects
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.root_toffoli_branch
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.localOperation_valid
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.primitive_local
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.primitive_valid
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.bridge_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.correction_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.all_joint_matrix_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.all_matrix_schur_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.native_density_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.native_conditional_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.every_original_effect
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.same_original_POVM
#print axioms SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis.exists_native_realizer
end
