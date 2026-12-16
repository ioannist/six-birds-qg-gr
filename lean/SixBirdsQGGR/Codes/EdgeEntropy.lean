import SixBirdsQGGR.Codes.Code8
import SixBirdsQGGR.Codes.Code16
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Entropy.VonNeumann

noncomputable section
open scoped BigOperators
open Matrix
namespace SixBirdsQGGR.EdgeEntropy

/-- The rank-one product edge has exactly the source's one-dimensional factors. -/
def productVector : Fin 1 × Fin 1 → ℂ := fun _ => 1

theorem productVector_normalized : ∑ i, productVector i*star (productVector i)=1 := by
  simp [productVector, Fintype.sum_prod_type, Fin.sum_univ_succ]

def productEdge : Density (Fin 1 × Fin 1) := Density.pure productVector productVector_normalized

def bellVector : Fin 2 × Fin 2 → ℂ :=
  fun i => if i.1=i.2 then Code8.edgeCoefficient else 0

theorem bellVector_normalized : ∑ i, bellVector i*star (bellVector i)=1 := by
  have hr : (starRingEnd ℂ) Code8.edgeCoefficient*Code8.edgeCoefficient=(1/2 : ℂ) :=
    Code8.edgeCoefficient_norm
  norm_num [bellVector, Fintype.sum_prod_type, Fin.sum_univ_succ]
  linear_combination 2*hr

def bellEdge : Density (Fin 2 × Fin 2) := Density.pure bellVector bellVector_normalized

theorem product_reduction : productEdge.marginalRight.matrix=1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [productEdge, Density.marginalRight, partialTraceRight, Density.pure, productVector,
    Matrix.vecMulVec, Fin.sum_univ_succ]

theorem bell_reduction : bellEdge.marginalRight.matrix=
    Matrix.diagonal (fun _ : Fin 2 => (1/2 : ℂ)) := by
  have hr : (starRingEnd ℂ) Code8.edgeCoefficient*Code8.edgeCoefficient=(1/2 : ℂ) :=
    Code8.edgeCoefficient_norm
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellEdge, Density.marginalRight, partialTraceRight, Density.pure, bellVector,
      Matrix.vecMulVec, Fin.sum_univ_succ] <;> exact (mul_comm _ _).trans hr

theorem product_entropy : vonNeumannEntropy productEdge.marginalRight.matrix=0 := by
  rw [product_reduction, ← Matrix.diagonal_one]
  simpa using (vonNeumannEntropy_diagonal (fun _ : Fin 1 => (1 : ℝ)))

theorem bell_entropy : vonNeumannEntropy bellEdge.marginalRight.matrix=Real.log 2 := by
  rw [bell_reduction]
  have hd : (fun _ : Fin 2 => (1/2 : ℂ))=(fun _ : Fin 2 => ((1/2 : ℝ) : ℂ)) := by
    funext i
    norm_num
  rw [hd, vonNeumannEntropy_diagonal]
  norm_num [Fin.sum_univ_succ, Real.log_div] <;> ring

def logicalZero (a b : Fin 2) : Fin 8 := ⟨2*a.val+b.val, by omega⟩
def logicalOne (a b : Fin 2) : Fin 8 := ⟨4+2*a.val+b.val, by omega⟩

def productPlacement (a b : Fin 2) (_ : Fin 1 × Fin 1) : Fin 36 :=
  ⟨6*a.val+b.val, by omega⟩

def bellPlacement (a b : Fin 2) (e : Fin 2 × Fin 2) : Fin 36 :=
  ⟨6*(2+2*a.val+e.1.val)+(2+2*b.val+e.2.val), by omega⟩

theorem productPlacement_injective (a b : Fin 2) :
    Function.Injective (productPlacement a b) := fun _ _ _ => Subsingleton.elim _ _

theorem bellPlacement_injective (a b : Fin 2) : Function.Injective (bellPlacement a b) := by
  rintro ⟨e,f⟩ ⟨g,h⟩ he
  have hv : 6*(2+2*a.val+e.val)+(2+2*b.val+f.val)=
      6*(2+2*a.val+g.val)+(2+2*b.val+h.val) := congrArg Fin.val he
  apply Prod.ext
  · apply Fin.ext
    change e.val=g.val
    omega
  · apply Fin.ext
    change f.val=h.val
    omega

set_option maxHeartbeats 3000000 in
/-- Every sector-zero encoded basis column is exactly the placed source product edge. -/
theorem product_column (a b : Fin 2) :
    (fun p => Code8.encoding Code8.edgeCoefficient p (logicalZero a b)) =
      (basisEncoding (productPlacement a b)) *ᵥ productVector := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
  fin_cases a <;> fin_cases b <;>
    simp [Code8.encoding, Code8.firstRow, Code8.secondRow, logicalZero,
      basisEncoding, productPlacement, productVector]

set_option maxHeartbeats 3000000 in
/-- Every sector-one encoded basis column is exactly the placed source Bell edge. -/
theorem bell_column (a b : Fin 2) :
    (fun p => Code8.encoding Code8.edgeCoefficient p (logicalOne a b)) =
      (basisEncoding (bellPlacement a b)) *ᵥ bellVector := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
  fin_cases a <;> fin_cases b <;>
    simp [Code8.encoding, Code8.firstRow, Code8.secondRow, logicalOne,
      basisEncoding, bellPlacement, bellVector, ite_mul, mul_ite]

private theorem encoded_outer {ι κ : Type*} [Fintype ι]
    (V : CMatrix κ ι) (v : ι → ℂ) :
    V*Matrix.vecMulVec v (star v)*V.conjTranspose=
      Matrix.vecMulVec (V *ᵥ v) (star (V *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  ext i j
  simp [Matrix.vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, mul_comm]

def placedProduct (a b : Fin 2) : Density (Fin 36) :=
  productEdge.encode (basisEncoding (productPlacement a b))
    (basisEncoding_isometry _ (productPlacement_injective a b))

def placedBell (a b : Fin 2) : Density (Fin 36) :=
  bellEdge.encode (basisEncoding (bellPlacement a b))
    (basisEncoding_isometry _ (bellPlacement_injective a b))

theorem product_column_density (a b : Fin 2) :
    (placedProduct a b).matrix=Matrix.vecMulVec
      (fun p => Code8.encoding Code8.edgeCoefficient p (logicalZero a b))
      (star (fun p => Code8.encoding Code8.edgeCoefficient p (logicalZero a b))) := by
  change (basisEncoding (productPlacement a b))*Matrix.vecMulVec productVector (star productVector)*
    (basisEncoding (productPlacement a b)).conjTranspose=_
  rw [encoded_outer, ← product_column]

theorem bell_column_density (a b : Fin 2) :
    (placedBell a b).matrix=Matrix.vecMulVec
      (fun p => Code8.encoding Code8.edgeCoefficient p (logicalOne a b))
      (star (fun p => Code8.encoding Code8.edgeCoefficient p (logicalOne a b))) := by
  change (basisEncoding (bellPlacement a b))*Matrix.vecMulVec bellVector (star bellVector)*
    (basisEncoding (bellPlacement a b)).conjTranspose=_
  rw [encoded_outer, ← bell_column]

/-- All Code16 sectors have the same one-dimensional product edge resource. -/
def code16Edge (_ : Fin 4) : Density (Fin 1 × Fin 1) := productEdge

def copyPlacement (x : Fin 4 × (Fin 2 × Fin 2)) (_ : Fin 1 × Fin 1) := CopyCode.indices x

theorem copyPlacement_injective (x : Fin 4 × (Fin 2 × Fin 2)) :
    Function.Injective (copyPlacement x) := fun _ _ _ => Subsingleton.elim _ _

theorem copy_column (x : Fin 4 × (Fin 2 × Fin 2)) :
    (fun p => CopyCode.code16 p x)=(basisEncoding (copyPlacement x)) *ᵥ productVector := by
  funext p
  by_cases he : p=CopyCode.indices x <;>
    simp [CopyCode.code16, CopyCode.encoding, basisEncoding, copyPlacement, he,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, productVector]

def placedCopy (x : Fin 4 × (Fin 2 × Fin 2)) : Density ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :=
  productEdge.encode (basisEncoding (copyPlacement x))
    (basisEncoding_isometry _ (copyPlacement_injective x))

theorem copy_column_density (x : Fin 4 × (Fin 2 × Fin 2)) :
    (placedCopy x).matrix=Matrix.vecMulVec (fun p => CopyCode.code16 p x) (star (fun p => CopyCode.code16 p x)) := by
  change (basisEncoding (copyPlacement x))*Matrix.vecMulVec productVector (star productVector)*
    (basisEncoding (copyPlacement x)).conjTranspose=_
  rw [encoded_outer, ← copy_column]

theorem code16_edge_entropy (g : Fin 4) :
    vonNeumannEntropy (code16Edge g).marginalRight.matrix=0 := product_entropy

/-- The area weights are the intrinsic entropies of the actual source edge reductions. -/
def code8Area : CMatrix (Fin 8) (Fin 8) := Matrix.diagonal (fun j =>
  ((if j.val<4 then vonNeumannEntropy productEdge.marginalRight.matrix
    else vonNeumannEntropy bellEdge.marginalRight.matrix) : ℂ))

theorem code8Area_matrix : code8Area=Matrix.diagonal (fun j : Fin 8 =>
    if j.val<4 then 0 else (Real.log 2 : ℂ)) := by
  simp [code8Area, product_entropy, bell_entropy]

def sectorOneWeight (A : CMatrix (Fin 8) (Fin 8)) : ℂ :=
  ∑ j, if 4 ≤ j.val then A j j else 0

theorem code8_area_expectation (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (A*code8Area)=sectorOneWeight A*(Real.log 2 : ℂ) := by
  rw [code8Area_matrix]
  simp [Matrix.trace, Matrix.mul_diagonal, sectorOneWeight, Fin.sum_univ_succ]
  ring

theorem code8Area_hermitian : code8Area.IsHermitian := by
  rw [code8Area_matrix]
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  change star (if i.val<4 then (0 : ℂ) else (Real.log 2 : ℂ))=
    if i.val<4 then 0 else (Real.log 2 : ℂ)
  by_cases h : i.val<4
  · simp only [if_pos h, star_zero]
  · simp only [if_neg h, Complex.star_def, Complex.conj_ofReal]

def code16Area : CMatrix (Fin 16) (Fin 16) := Matrix.diagonal (fun _ =>
  (vonNeumannEntropy (code16Edge 0).marginalRight.matrix : ℂ))

theorem code16Area_zero : code16Area=0 := by
  simp [code16Area, code16_edge_entropy]

end SixBirdsQGGR.EdgeEntropy
