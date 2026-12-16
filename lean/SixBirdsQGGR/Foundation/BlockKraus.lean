import SixBirdsQGGR.Join.Invariant

/-! A concrete non-recombining alphabet: every Kraus operator retains the
declared sectors. Its actual operator map and HS adjoint preserve pinching. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.BlockKraus
variable {ι X α : Type*} [Fintype ι] [DecidableEq X] [Fintype α]

def BlockDiagonal (labels : ι → X) (K : CMatrix ι ι) : Prop :=
  ∀ i j, labels i ≠ labels j → K i j = 0

theorem adjoint_block (labels : ι → X) (K : CMatrix ι ι) (hK : BlockDiagonal labels K) :
    BlockDiagonal labels K.conjTranspose := by
  intro i j hij
  simp [Matrix.conjTranspose_apply,hK j i (Ne.symm hij)]

theorem block_term (labels : ι → X) (K W : CMatrix ι ι)
    (hK : BlockDiagonal labels K) (i j u v : ι) :
    (if labels i=labels j then K i u * W u v * star (K j v) else 0) =
      K i u * (if labels u=labels v then W u v else 0) * star (K j v) := by
  by_cases hi : labels i=labels u
  · by_cases hj : labels j=labels v
    · rw [← hi,← hj]
      split_ifs <;> simp
    · simp [hK j v hj]
  · simp [hK i u hi]

theorem pinch_kraus (labels : ι → X) (K : α → CMatrix ι ι)
    (hK : ∀ r, BlockDiagonal labels (K r)) (W : CMatrix ι ι) :
    pinching labels (krausMap K W) = krausMap K (pinching labels W) := by
  ext i j
  by_cases hij : labels i=labels j
  · change (if labels i=labels j then krausMap K W i j else 0) = _
    rw [if_pos hij]
    simp only [krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    simpa only [hij,ite_true] using block_term labels (K r) W (hK r) i j u v
  · change (if labels i=labels j then krausMap K W i j else 0) = _
    rw [if_neg hij]
    simp only [krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Finset.sum_mul]
    symm
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro u _
    have ht := block_term labels (K r) W (hK r) i j u v
    simpa only [hij,ite_false] using ht.symm

theorem hs_pinch_kraus (labels : ι → X) (K : α → CMatrix ι ι)
    (hK : ∀ r, BlockDiagonal labels (K r)) (W : HS.HermitianSpace ι) :
    HS.pinch labels (HS.kraus K W) = HS.kraus K (HS.pinch labels W) := by
  apply HS.toMatrix_injective
  simpa only [HS.toMatrix_pinch,HS.toMatrix_kraus] using pinch_kraus labels K hK (HS.toMatrix W)

theorem heisenberg_invariant {U : Type*} [DecidableEq ι]
    (C : U → KrausChannel ι) (labels : ι → X)
    (hC : ∀ u r, BlockDiagonal labels ((C u).operator r)) :
    Observability.Invariant (QuantumObservability.heisenberg (fun u => (C u).onHS))
      (LinearMap.range (HS.pinch labels)) := by
  intro u x hx
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨z,rfl⟩ := hy
  refine ⟨HS.kraus (fun r => ((C u).operator r).conjTranspose) z,?_⟩
  change HS.pinch labels (HS.kraus (fun r => ((C u).operator r).conjTranspose) z) =
    (C u).onHS.adjoint (HS.pinch labels z)
  rw [(C u).heisenberg_formula]
  exact hs_pinch_kraus labels _ (fun r => adjoint_block labels _ (hC u r)) z

theorem closure_eq_native {U : Type*} [DecidableEq ι]
    (C : U → KrausChannel ι) (labels : ι → X)
    (hC : ∀ u r, BlockDiagonal labels ((C u).operator r)) :
    Observability.closure (QuantumObservability.heisenberg (fun u => (C u).onHS))
      (LinearMap.range (HS.pinch labels)) = LinearMap.range (HS.pinch labels) :=
  QuantumObservability.closure_eq_initial_of_invariant _ labels (heisenberg_invariant C labels hC)

end SixBirdsQGGR.BlockKraus
