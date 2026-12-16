import SixBirdsQGGR.Process.TraceProbability

/-! The full output behind a finite tester contraction. The weighted partial
 trace is positive by an actual Gram/Kraus factorization, including singular
 and zero testers. Trace equality is not substituted for the output matrix. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.WeightedOutput

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def output (T : CMatrix ι ι) (W : CMatrix (ι × κ) (ι × κ)) : CMatrix κ κ :=
  fun f g => ∑ i, ∑ j, T i j * W (j,f) (i,g)

theorem pairing (T : CMatrix ι ι) (W : CMatrix (ι × κ) (ι × κ)) (E : CMatrix κ κ) :
    Matrix.trace (E * output T W) = Matrix.trace ((T ⊗ₖ E) * W) := by
  simp only [output,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Finset.mul_sum]
  have hs (f : κ → κ → ι → ι → ℂ) :
      (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := by
    calc
      _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
  rw [hs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- Contract a tester Gram row while retaining the entire other subsystem. -/
def compression [DecidableEq κ] (v : ι → ℂ) : CMatrix κ (ι × κ) :=
  fun f p => if p.2 = f then v p.1 else 0

theorem compression_entry [DecidableEq κ] (v : ι → ℂ)
    (W : CMatrix (ι × κ) (ι × κ)) (f g : κ) :
    (compression (κ := κ) v * W * (compression (κ := κ) v).conjTranspose) f g =
      ∑ i, ∑ j, v i * W (i,f) (j,g) * star (v j) := by
  simp [compression,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Finset.sum_mul,apply_ite]
  exact Finset.sum_comm

theorem gram_return {α : Type*} [Fintype α] [DecidableEq κ]
    (B : CMatrix α ι) (W : CMatrix (ι × κ) (ι × κ)) :
    output (B.conjTranspose * B) W = krausMap (fun r => compression (κ := κ) (B r)) W := by
  ext f g
  simp only [output,krausMap,Matrix.sum_apply]
  simp_rw [compression_entry]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ r, ∑ j, star (B r i) * B r j * W (j,f) (i,g) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, star (B r i) * B r j * W (j,f) (i,g) := Finset.sum_comm
    _ = ∑ r, ∑ j, ∑ i, star (B r i) * B r j * W (j,f) (i,g) := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem positive (T : CMatrix ι ι) (W : CMatrix (ι × κ) (ι × κ))
    (hT : T.PosSemidef) (hW : W.PosSemidef) : (output T W).PosSemidef := by
  classical
  rw [← PositiveGramFactor.factor_gram T hT,gram_return]
  exact krausMap_positive _ W hW

end SixBirdsQGGR.WeightedOutput
