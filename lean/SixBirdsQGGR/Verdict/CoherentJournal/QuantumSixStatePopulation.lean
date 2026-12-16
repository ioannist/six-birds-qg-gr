import SixBirdsQGGR.Verdict.OriginalTOPlusCore
import SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis

/-! The actual six-coordinate source pair and receiver suffix of the
permutation-effect headline model. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1500
open scoped Matrix Kronecker ComplexOrder Classical BigOperators

namespace SixBirdsQGGR.Verdict.QuantumSixStatePopulation
open Process Mediation FixedMediatorWords ProcessEmbedding
open NativeFullPreparationRecord (perm perm_adjoint perm_mul perm_valid)
open ArbitraryBranchNativeSynthesis (spectatorPermutation spectator_matrix)

abbrev M := Fin 6
abbrev Local := Process.Qubit × M

def layout : M ≃ Process.Qubit × Fin 3 :=
  (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2 * 3)).symm

private def pairVector (sign : Bool) (i : M) : ℂ :=
  if i = 0 then 1 else if i = 1 then (if sign then 1 else -1) else 0

private def extraDiagonal (i : M) : ℂ :=
  if i = 0 ∨ i = 1 then 0 else 1

/-- The exact original source matrices I/6 ± (E₀₁+E₁₀)/12, presented
as positive combinations on the same six-state carrier. -/
def sourceMatrix (sign : Bool) : CMatrix M M :=
  (1 / 12 : ℝ) • (1 : CMatrix M M) +
  (1 / 12 : ℝ) • Matrix.vecMulVec (pairVector sign) (star (pairVector sign)) +
  (1 / 12 : ℝ) • Matrix.diagonal extraDiagonal

theorem sourceMatrix_positive (sign : Bool) : (sourceMatrix sign).PosSemidef := by
  have ha : (0 : ℝ) ≤ 1 / 12 := by norm_num
  have hd : 0 ≤ extraDiagonal := by
    intro i
    by_cases h : i = 0 ∨ i = 1 <;> simp [extraDiagonal, h]
  exact ((Matrix.PosSemidef.one.smul ha).add
    ((Matrix.posSemidef_vecMulVec_self_star (pairVector sign)).smul ha)).add
      ((Matrix.PosSemidef.diagonal hd).smul ha)

theorem sourceMatrix_diagonal (sign : Bool) (i : M) : sourceMatrix sign i i = 1/6 := by
  cases sign <;> fin_cases i <;>
    norm_num [sourceMatrix, pairVector, extraDiagonal, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.vecMulVec, Complex.real_smul, smul_eq_mul]

theorem sourceMatrix_trace (sign : Bool) : Matrix.trace (sourceMatrix sign) = 1 := by
  simp [Matrix.trace, sourceMatrix_diagonal]

def source (sign : Bool) : Density M :=
  ⟨sourceMatrix sign, sourceMatrix_positive sign, sourceMatrix_trace sign⟩

theorem source_exact (sign : Bool) :
    (source sign).matrix = (1/6 : ℂ) • (1 : CMatrix M M) +
      (if sign then (1/12 : ℂ) else -(1/12 : ℂ)) •
        (Matrix.single 0 1 1 + Matrix.single 1 0 1) := by
  ext i j
  cases sign <;> fin_cases i <;> fin_cases j <;>
    norm_num [source, sourceMatrix, pairVector, extraDiagonal, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply, Matrix.vecMulVec,
      Complex.real_smul, smul_eq_mul]

theorem source_original_weights (sign : Bool) (c : Process.Qubit) :
    ((source sign).reindex layout).marginalRight.matrix c c = 1/2 := by
  change (∑ s : Fin 3, sourceMatrix sign (layout.symm (c,s)) (layout.symm (c,s))) = _
  simp only [sourceMatrix_diagonal]
  norm_num

private theorem sum_six {R : Type*} [AddCommMonoid R] (f : Fin 6 → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def givens : CMatrix M M := fun i j =>
  if i = 0 ∧ j = 0 then 3/5 else if i = 0 ∧ j = 1 then -4/5
  else if i = 1 ∧ j = 0 then 4/5 else if i = 1 ∧ j = 1 then 3/5
  else if i = j then 1 else 0

theorem givens_unitary : IsEncoding givens := by
  change givensᴴ * givens = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [givens, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, sum_six] <;>
    norm_num [map_div₀, map_ofNat, map_neg, map_one, map_zero]

def busFlip : Equiv.Perm M := Equiv.swap 1 4

def receiver : CMatrix M M := givens * perm busFlip

theorem receiver_unitary : IsEncoding receiver :=
  encoding_mul _ _ givens_unitary (perm_valid busFlip)

theorem receiver_unflip : receiver * (perm busFlip)ᴴ = givens := by
  have valid : perm busFlip * (perm busFlip)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (show (perm busFlip)ᴴᴴ * (perm busFlip)ᴴ = 1 from encoding_adjoint _ (perm_valid busFlip))
  rw [receiver, Matrix.mul_assoc, valid, Matrix.mul_one]

theorem actual_givens_population_zero (sign : Bool) :
    ((source sign).encode givens givens_unitary).matrix 0 0 =
      if sign then 13/150 else 37/150 := by
  change (givens * (source sign).matrix * givensᴴ) 0 0 = _
  rw [source_exact]
  cases sign <;>
    simp (config := { decide := true }) only [givens, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, sum_six, if_false, if_true] <;>
    norm_num [map_div₀, map_ofNat, map_neg, map_one, map_zero]

theorem actual_population_gap :
    (((source true).encode givens givens_unitary).matrix 0 0).re -
    (((source false).encode givens givens_unitary).matrix 0 0).re = -(4 / 25 : ℝ) := by
  rw [actual_givens_population_zero, actual_givens_population_zero]
  norm_num [Complex.div_re, Complex.sub_re]


/-- The already declared A-site portion of the original six-state alphabet,
with its eleven adjacent permutations and receiver and reverse receiver. -/
inductive Letter
  | adjacent (index : Fin 11)
  | receiver
  | receiverInverse
  deriving DecidableEq

def localBasis : Local ≃ Fin 12 := finProdFinEquiv

def adjacent (index : Fin 11) : Equiv.Perm Local :=
  localBasis.trans ((Equiv.swap index.castSucc index.succ).trans localBasis.symm)

def receiverLocal (X : CMatrix M M) : CMatrix Local Local :=
  (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ X

theorem receiverLocal_unitary (X : CMatrix M M) (valid : IsEncoding X) :
    IsEncoding (receiverLocal X) := by
  change ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ X)ᴴ * ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ X) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, show Xᴴ * X = 1 from valid, Matrix.one_kronecker_one]

def alphabet : NativeAlphabet Letter M where
  lab _ := .a
  operation
    | .adjacent i => perm (adjacent i)
    | .receiver => receiverLocal receiver
    | .receiverInverse => receiverLocal receiverᴴ
  unitary
    | .adjacent i => perm_valid (adjacent i)
    | .receiver => receiverLocal_unitary _ receiver_unitary
    | .receiverInverse => receiverLocal_unitary _ (encoding_adjoint _ receiver_unitary)

theorem global_adjacent (i : Fin 11) :
    globalOperation alphabet (.adjacent i) = perm (spectatorPermutation agLayout (adjacent i)) :=
  spectator_matrix agLayout (adjacent i)

private theorem embed_mediator (X : CMatrix M M) :
    ((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ receiverLocal X).submatrix agLayout agLayout =
      (1 : CMatrix Path Path) ⊗ₖ X := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨x,y⟩,n⟩
  change (1 : CMatrix Process.Qubit Process.Qubit) b y * ((1 : CMatrix Process.Qubit Process.Qubit) a x * X m n) =
    (1 : CMatrix Path Path) (a,b) (x,y) * X m n
  by_cases ha : a = x <;> by_cases hb : b = y <;> simp [Matrix.one_apply, Prod.mk.injEq, ha, hb]

theorem global_receiver :
    globalOperation alphabet .receiver = (1 : CMatrix Path Path) ⊗ₖ receiver :=
  embed_mediator receiver

theorem global_receiver_inverse :
    globalOperation alphabet .receiverInverse = (1 : CMatrix Path Path) ⊗ₖ receiverᴴ :=
  embed_mediator receiverᴴ

private theorem lift_bus_permutation (p : Equiv.Perm M) :
    (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ perm p =
      perm (Equiv.prodCongr (Equiv.refl Process.Qubit) p) := by
  ext ⟨a,m⟩ ⟨b,n⟩
  by_cases h : a = b <;>
    by_cases k : m = p n <;>
      simp [Matrix.kroneckerMap_apply, NativeFullPreparationRecord.perm_entry,
        Prod.mk.injEq, h, k]

/-- Bus relabeling uses ten of the original adjacency letters. There is
no mediator relabeling opcode in this word. -/
def busRelabelWord : List Letter :=
  [.adjacent 1, .adjacent 2, .adjacent 3, .adjacent 2, .adjacent 1,
   .adjacent 7, .adjacent 8, .adjacent 9, .adjacent 8, .adjacent 7]

theorem busRelabelWord_return :
    circuit alphabet busRelabelWord = (1 : CMatrix Path Path) ⊗ₖ (perm busFlip)ᴴ := by
  rw [perm_adjoint, ← embed_mediator, receiverLocal, lift_bus_permutation, spectator_matrix]
  simp only [busRelabelWord, circuit, global_adjacent, Matrix.one_mul, perm_mul]
  apply congrArg perm
  apply Equiv.ext
  rintro ⟨⟨a,b⟩,m⟩
  fin_cases a <;> fin_cases b <;> fin_cases m <;> decide

def suffix : List Letter := busRelabelWord ++ [.receiver]

private theorem circuit_append (s t : List Letter) :
    circuit alphabet (s ++ t) = circuit alphabet t * circuit alphabet s := by
  induction s with
  | nil => simp [circuit]
  | cons a s step =>
    simp only [List.cons_append, circuit, step, Matrix.mul_assoc]

theorem suffix_return : circuit alphabet suffix = (1 : CMatrix Path Path) ⊗ₖ givens := by
  rw [suffix, circuit_append, busRelabelWord_return]
  simp only [circuit, Matrix.one_mul, global_receiver]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, receiver_unflip]

/-- This is the exact original mixed matter on the two attached qubits. -/
def matter : Density Path :=
  (Density.mix (49/50) (by norm_num) (by norm_num)
    Classification.plusDensity Classification.mixedEnvironment).tensor
  (Density.mix (99/100) (by norm_num) (by norm_num)
    (Density.basis 0) (Density.basis 1))

/-- The literal mediator population of a full native output density. -/
def population (d : Density (Whole M)) (m : M) : ℝ :=
  ((d.reindex (Equiv.prodComm Path M)).marginalRight.matrix m m).re

theorem suffix_population (sign : Bool) :
    population (nativeState alphabet suffix (matter.tensor (source sign))) 0 =
      (((source sign).encode givens givens_unitary).matrix 0 0).re := by
  have matrix : (nativeState alphabet suffix (matter.tensor (source sign))).matrix =
      matter.matrix ⊗ₖ ((source sign).encode givens givens_unitary).matrix := by
    change circuit alphabet suffix * (matter.matrix ⊗ₖ (source sign).matrix) *
      (circuit alphabet suffix)ᴴ = _
    rw [suffix_return, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  unfold population
  congr 1
  change (∑ a : Path, (nativeState alphabet suffix (matter.tensor (source sign))).matrix (a,0) (a,0)) = _
  rw [matrix]
  simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]
  rw [show (∑ a : Path, matter.matrix a a) = 1 from matter.trace_one, one_mul]

theorem actual_suffix_population_gap :
    population (nativeState alphabet suffix (matter.tensor (source true))) 0 -
    population (nativeState alphabet suffix (matter.tensor (source false))) 0 = -(4/25 : ℝ) := by
  rw [suffix_population, suffix_population]
  exact actual_population_gap

#print axioms source_exact
#print axioms source_original_weights
#print axioms givens_unitary
#print axioms receiver_unflip
#print axioms actual_population_gap
#print axioms busRelabelWord_return
#print axioms suffix_return
#print axioms actual_suffix_population_gap

end SixBirdsQGGR.Verdict.QuantumSixStatePopulation
end
