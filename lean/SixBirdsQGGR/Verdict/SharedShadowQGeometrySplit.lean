import SixBirdsQGGR.Verdict.SharedShadowQCertificate

/-! The actual quantum shadow of the positive headline loses the bus
populations in its geometry. The two witnessed preparations are both legal. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1200
open scoped BigOperators Matrix Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQGeometrySplit
open ConcreteSemantics Mediation Process SharedShadowQNative

private def spectator (i : M) : M := layout.symm (order i, 0)

private theorem embedding_entry (a : Classification.Path) (g i : M) :
    outputEmbedding (a,g) i = if g = spectator i then encodedBasis a i else 0 := rfl

private theorem column_contraction (g i j : M) :
    (∑ a : Classification.Path, outputEmbedding (a,g) i * star (outputEmbedding (a,g) j)) =
      if i = j then if g = spectator i then 1 else 0 else 0 := by
  by_cases hi : g = spectator i
  · by_cases hj : g = spectator j
    · have gram := congrArg (fun R : CMatrix M M => R j i) encoded_basis_isometry
      change (encodedBasisᴴ * encodedBasis) j i = (1 : CMatrix M M) j i at gram
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at gram
      simpa only [embedding_entry, if_pos hi, if_pos hj, mul_comm, Matrix.one_apply, eq_comm] using gram
    · have hn : i ≠ j := fun h => hj (h ▸ hi)
      simp [embedding_entry, hj, hn]
  · simp [embedding_entry, hi]

/-- Only the sector sums of the original source diagonal survive in the
actual reached native geometry. No bus off-diagonal or population split is read. -/
theorem actual_native_geometry (p : Preparation model) (g : M) :
    (∑ a : Classification.Path, (FrozenCarrier.nativeOutput core p.val).matrix (a,g) (a,g)) =
      ∑ i : M, if g = spectator i then p.val.mediator.matrix i i else 0 := by
  rw [actual_native_matrix p.val p.property.1]
  calc
    _ = ∑ j : M, ∑ i : M, p.val.mediator.matrix i j *
        (∑ a : Classification.Path, outputEmbedding (a,g) i * star (outputEmbedding (a,g) j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [column_contraction, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]

private def source (b : Qubit) : Density M :=
  Density.mix (1/2) (by norm_num) (by norm_num)
    (Density.basis (Fin.castLE (by decide) b : M)) (Density.basis 2)

private def input (b : Qubit) : FrozenCarrier.Preparation core := { rawPoint with mediator := source b }

private theorem order_half (b c : Qubit) :
    (FrozenCarrier.orderControl core (input b)).matrix c c = (1/2 : ℂ) := by
  rw [actual_order_control]
  have l00 : layout.symm ((0 : Qubit), (0 : Qubit)) = (0 : M) := rfl
  have l01 : layout.symm ((0 : Qubit), (1 : Qubit)) = (1 : M) := rfl
  have l10 : layout.symm ((1 : Qubit), (0 : Qubit)) = (2 : M) := rfl
  have l11 : layout.symm ((1 : Qubit), (1 : Qubit)) = (3 : M) := rfl
  fin_cases b <;> fin_cases c <;>
    norm_num [input, source, Density.mix, Density.basis_matrix, Matrix.single_apply,
      Fin.sum_univ_two, l00, l01, l10, l11, Matrix.smul_apply, Matrix.add_apply,
      Fin.ext_iff, Fin.castLE, Complex.real_smul, smul_eq_mul]

private def preparation (b : Qubit) : Preparation model := by
  refine ⟨input b, rfl, rfl, trivial, trivial, ?_⟩
  intro _ c
  change 0 < ((FrozenCarrier.orderControl core (input b)).matrix c c).re
  rw [order_half]
  norm_num [Complex.div_re]

set_option maxHeartbeats 650000 in
private theorem geometry_equal :
    geometry model (actualState model (preparation 0)) = geometry model (actualState model (preparation 1)) := by
  apply Prod.ext
  · change Sum.inl (fun g : M => (∑ a : Classification.Path,
        (FrozenCarrier.nativeOutput core (input 0)).matrix (a,g) (a,g)).re) =
      Sum.inl (fun g : M => (∑ a : Classification.Path,
        (FrozenCarrier.nativeOutput core (input 1)).matrix (a,g) (a,g)).re)
    congr 1
    funext g
    change (∑ a : Classification.Path,
      (FrozenCarrier.nativeOutput core (preparation 0).val).matrix (a,g) (a,g)).re =
      (∑ a : Classification.Path,
        (FrozenCarrier.nativeOutput core (preparation 1).val).matrix (a,g) (a,g)).re
    rw [actual_native_geometry (preparation 0) g, actual_native_geometry (preparation 1) g]
    have s0 : spectator (0 : M) = 0 := rfl
    have s1 : spectator (1 : M) = 0 := rfl
    have s2 : spectator (2 : M) = 2 := rfl
    have s3 : spectator (3 : M) = 2 := rfl
    change (∑ i : M, if g = spectator i then (source 0).matrix i i else 0).re =
      (∑ i : M, if g = spectator i then (source 1).matrix i i else 0).re
    fin_cases g <;>
      norm_num [Fin.sum_univ_four, s0, s1, s2, s3, source, Density.mix,
        Density.basis_matrix, Matrix.single_apply, Matrix.smul_apply, Matrix.add_apply,
        Fin.ext_iff, Fin.castLE, Complex.real_smul, smul_eq_mul]
  · apply Prod.ext
    · change sectorWeight (switch (input 0).target (FrozenCarrier.orderControl core (input 0)).matrix) =
        sectorWeight (switch (input 1).target (FrozenCarrier.orderControl core (input 1)).matrix)
      funext c
      rw [sectorWeight_switch _ (input 0).target_normalized,
        sectorWeight_switch _ (input 1).target_normalized, order_half, order_half]
    · rfl

/-- The actual geometry fibre is split by the full native matter parent. -/
theorem actual_split : Packages.SplitPair (geometry model) (quantum model) := by
  refine ⟨actualState model (preparation 0), actualState model (preparation 1), geometry_equal, ?_⟩
  intro same
  have block := congrArg (fun q : QValue => encodedBasisᴴ * q.1 * encodedBasis) same
  change encodedBasisᴴ * (quantum model (actualState model (preparation 0))).1 * encodedBasis =
    encodedBasisᴴ * (quantum model (actualState model (preparation 1))).1 * encodedBasis at block
  rw [actual_quantum_block_decode, actual_quantum_block_decode] at block
  have entry := congrArg (fun R : CMatrix M M => R 0 0) block
  change pinching order (source 0).matrix 0 0 = pinching order (source 1).matrix 0 0 at entry
  norm_num [Sbtq.recordPinch, source, Density.mix, Density.basis_matrix, Matrix.single_apply,
    Matrix.smul_apply, Matrix.add_apply, Fin.ext_iff, Fin.castLE, Complex.real_smul, smul_eq_mul] at entry

theorem actual_no_shadowG : ¬ ShadowGPredicate model := by
  intro certificate
  exact (Packages.not_factorsOnImage_iff_split _ _).mpr actual_split certificate.1

end SixBirdsQGGR.Verdict.SharedShadowQGeometrySplit
