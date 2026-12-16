import SixBirdsQGGR.Process.WitnessBlockData

/-! Explicit six-bit/64-coordinate/block indices. All finite index contracts
and all later entry comparisons use kernel reduction, not native compilation. -/
namespace SixBirdsQGGR.Process.WitnessIndices
open WitnessBlockData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def flat (i : Wire) : Fin 64 := ⟨32*i.1.val + 16*i.2.1.val + 8*i.2.2.1.val +
    4*i.2.2.2.1.val + 2*i.2.2.2.2.1.val + i.2.2.2.2.2.val, by
  have h0 := i.1.isLt
  have h1 := i.2.1.isLt
  have h2 := i.2.2.1.isLt
  have h3 := i.2.2.2.1.isLt
  have h4 := i.2.2.2.2.1.isLt
  have h5 := i.2.2.2.2.2.isLt
  omega⟩

theorem blockAB_bound : ∀ k : Fin 64, blockAB k.val < 51 := by
  intro k
  fin_cases k <;> decide +kernel
theorem blockBA_bound : ∀ k : Fin 64, blockBA k.val < 51 := by
  intro k
  fin_cases k <;> decide +kernel

def blockIndexAB (k : Fin 64) : Fin 51 := ⟨blockAB k.val, blockAB_bound k⟩
def blockIndexBA (k : Fin 64) : Fin 51 := ⟨blockBA k.val, blockBA_bound k⟩

theorem offsetAB_bound : ∀ k : Fin 64, offsetAB k.val < size (blockIndexAB k) := by
  intro k
  fin_cases k <;> decide +kernel
theorem offsetBA_bound : ∀ k : Fin 64, offsetBA k.val < size (blockIndexBA k) := by
  intro k
  fin_cases k <;> decide +kernel

def indexAB (i : Wire) : Index := ⟨blockIndexAB (flat i), ⟨offsetAB (flat i).val, offsetAB_bound (flat i)⟩⟩
def indexBA (i : Wire) : Index := ⟨blockIndexBA (flat i), ⟨offsetBA (flat i).val, offsetBA_bound (flat i)⟩⟩


def rawBlockAB (b i j : ℕ) : ℚ :=
  if b=0 then bigAB i j else if b<6 then small i j else if i=j then scalarAB b else 0
def rawBlockBA (b i j : ℕ) : ℚ :=
  if b=0 then bigBA i j else if b<6 then small i j else if i=j then scalarBA b else 0

def assembledAB (i j : Wire) : ℚ :=
  if blockAB (flat i).val = blockAB (flat j).val then
    rawBlockAB (blockAB (flat i).val) (offsetAB (flat i).val) (offsetAB (flat j).val) else 0

def assembledBA (i j : Wire) : ℚ :=
  if blockBA (flat i).val = blockBA (flat j).val then
    rawBlockBA (blockBA (flat i).val) (offsetBA (flat i).val) (offsetBA (flat j).val) else 0

theorem block_entryAB (p q : Index) : Matrix.blockDiagonal' matrixAB p q =
    if p.1=q.1 then rawBlockAB p.1.val p.2.val q.2.val else 0 := by
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  by_cases h : b=c
  · subst c
    simp only [Matrix.blockDiagonal'_apply_eq, matrixAB, rawBlockAB, Fin.ext_iff, ite_true]
  · simp only [Matrix.blockDiagonal'_apply, h, dite_false, ite_false]

theorem block_entryBA (p q : Index) : Matrix.blockDiagonal' matrixBA p q =
    if p.1=q.1 then rawBlockBA p.1.val p.2.val q.2.val else 0 := by
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  by_cases h : b=c
  · subst c
    simp only [Matrix.blockDiagonal'_apply_eq, matrixBA, rawBlockBA, Fin.ext_iff, ite_true]
  · simp only [Matrix.blockDiagonal'_apply, h, dite_false, ite_false]

theorem assembledAB_blocks : assembledAB = (Matrix.blockDiagonal' matrixAB).submatrix indexAB indexAB := by
  ext i j
  simp only [Matrix.submatrix_apply, block_entryAB]
  simp only [Fin.ext_iff]
  rfl

theorem assembledBA_blocks : assembledBA = (Matrix.blockDiagonal' matrixBA).submatrix indexBA indexBA := by
  ext i j
  simp only [Matrix.submatrix_apply, block_entryBA]
  simp only [Fin.ext_iff]
  rfl

end SixBirdsQGGR.Process.WitnessIndices
