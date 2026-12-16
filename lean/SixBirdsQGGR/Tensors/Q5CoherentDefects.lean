import SixBirdsQGGR.Tensors.Q5CoherentCuts

/-! Actual flat terminal-cut factorization and a nonzero Gram-defect entry.
The canonical opposite wedge is determined by the original regional ket and
the four actual normalized flat edge kets, rather than by an entropy proxy. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

def quadToHalf : PairCopy ≃ HalfBoundary where
  toFun a := (![a.1.1,a.1.2,a.2.1],a.2.2)
  invFun b := ((b.1 0,b.1 1),(b.1 2,b.2))
  left_inv a := by rcases a with ⟨⟨i,j⟩,k,p⟩; rfl
  right_inv b := by
    rcases b with ⟨u,p⟩
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

def flatTerminalBond : CMatrix PairCopy PairCopy :=
  fourLegTransfer.submatrix quadToHalf quadToHalf

def sixCoherentCutEdge (j : Fin 3) (opposite : Bool) : Fin 4 → Graph.Edge :=
  if opposite then ![![2,3,12,13],![1,3,11,13],![0,3,10,13]] j
  else ![![0,1,10,11],![0,2,10,12],![1,2,11,12]] j

theorem sixCoherentCutEdge_injective (j : Fin 3) (opposite : Bool) :
    Function.Injective (sixCoherentCutEdge j opposite) := by
  fin_cases j <;> cases opposite <;> decide

theorem sixCoherentCutEdge_covers (j : Fin 3) (opposite : Bool) (e : Graph.Edge) :
    (Graph.cutOfBits (sixCoherentTerminals j opposite) (fun _ => false)).val (Graph.graph.source e)≠
      (Graph.cutOfBits (sixCoherentTerminals j opposite) (fun _ => false)).val (Graph.graph.target e) ↔
        ∃ k, sixCoherentCutEdge j opposite k=e := by
  fin_cases j <;> cases opposite <;> fin_cases e <;> decide

theorem sixCoherentCutEdge_bond (j : Fin 3) (opposite : Bool) (k : Fin 4) (t : ℝ) :
    edgeBond t (sixCoherentCutEdge j opposite k)=flatHalf := by
  fin_cases j <;> cases opposite <;> fin_cases k <;> rfl

def quadCoordinates (a : PairCopy) : Fin 4 → Fin 3 := ![a.1.1,a.1.2,a.2.1,a.2.2]

theorem sixCoherent_actual_cut_bond (j : Fin 3) (opposite : Bool) (t : ℝ) (a b : PairCopy) :
    (∏ k,edgeBond t (sixCoherentCutEdge j opposite k) (quadCoordinates a k) (quadCoordinates b k))=
      flatTerminalBond a b := by
  simp only [sixCoherentCutEdge_bond]
  simp [quadCoordinates,flatTerminalBond,quadToHalf,fourLegTransfer,Fin.prod_univ_succ]
  ring

theorem flatTerminalBond_eq : flatTerminalBond=(1/9 : ℝ) • (1 : CMatrix PairCopy PairCopy) := by
  have h4 : (Real.sqrt (3 : ℝ))^4=9 := by
    calc
      _ = ((Real.sqrt (3 : ℝ))^2)^2 := by ring
      _ = 9 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ)≤3)]; norm_num
  have hc : ((Real.sqrt (3 : ℝ))⁻¹)^4=(1/9 : ℝ) := by rw [inv_pow,h4]; norm_num
  ext a b
  simp [flatTerminalBond,fourLegTransfer_eq,boundaryTransfer,hc,Matrix.smul_apply,
    Matrix.one_apply,Equiv.apply_eq_iff_eq]

def terminalWedge (Z : CMatrix PairCopy PairCopy) : CMatrix PairCopy PairCopy := (9 : ℝ) • Zᵀ

theorem flat_terminal_cut_return (Z : CMatrix PairCopy PairCopy) :
    (1 : CMatrix PairCopy PairCopy)*flatTerminalBond*(terminalWedge Z)ᵀ=Z := by
  rw [flatTerminalBond_eq]
  norm_num [terminalWedge,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

def forbiddenPair : PairCopy := ((0,0),(1,0))

theorem pairColumns_forbidden (lam : Fin 3 → Fin 3 → ℂ) (h : Fin 3) : pairColumns lam forbiddenPair h=0 := by
  norm_num [pairColumns,forbiddenPair,Fin.ext_iff]

theorem parityColumns_forbidden (lam : Fin 3 → Fin 3 → ℂ) (h : Fin 3) : parityColumns lam forbiddenPair h=0 := by
  norm_num [parityColumns,forbiddenPair,Fin.ext_iff]

theorem sixCoherent_forbidden_row (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) (b : PairCopy) :
    regionalKet (sixCoherentRegion j opposite) lam forbiddenPair b=0 := by
  cases opposite
  · rw [show sixCoherentRegion j false=coherentRegion (pairPermutation j) from rfl,coherent_factorization]
    simp [Matrix.mul_apply,pairColumns_forbidden]
  · rw [show sixCoherentRegion j true=coherentComplement (pairPermutation j) from rfl,
      coherentComplement_regionalKet,coherent_factorization,Matrix.transpose_mul,Matrix.transpose_transpose]
    simp [Matrix.mul_apply,parityColumns_forbidden]

def sixCoherentTerminalWedge (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) : CMatrix PairCopy PairCopy :=
  terminalWedge (regionalKet (sixCoherentRegion j opposite) lam)

theorem sixCoherent_original_cut_factorization (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    (IsometricCut.pureMatrix (ket (diagonalBonds lam))).submatrix
      (sixCoherentRegion j opposite).symm (sixCoherentRegion j opposite).symm=
    IsometricCut.pureMatrix ((1 : CMatrix PairCopy PairCopy)*flatTerminalBond*
      (sixCoherentTerminalWedge j opposite lam)ᵀ) := by
  rw [regional_pure_return,sixCoherentTerminalWedge,flat_terminal_cut_return]

theorem sixCoherent_terminal_wedge_gram_entry (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    ((sixCoherentTerminalWedge j opposite lam)ᴴ*sixCoherentTerminalWedge j opposite lam)
      forbiddenPair forbiddenPair=0 := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,sixCoherentTerminalWedge,
    terminalWedge,Matrix.smul_apply,Matrix.transpose_apply,sixCoherent_forbidden_row]

theorem sixCoherent_terminal_wedge_defect (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    (((sixCoherentTerminalWedge j opposite lam)ᴴ*sixCoherentTerminalWedge j opposite lam)-1)
      forbiddenPair forbiddenPair= -1 := by
  simp [Matrix.sub_apply,sixCoherent_terminal_wedge_gram_entry]

theorem sixCoherent_terminal_wedge_not_isometry (j : Fin 3) (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    ¬IsEncoding (sixCoherentTerminalWedge j opposite lam) := by
  intro he
  have hh := congrFun (congrFun he forbiddenPair) forbiddenPair
  simp [sixCoherent_terminal_wedge_gram_entry] at hh

end SixBirdsQGGR.Q5
