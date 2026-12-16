import SixBirdsQGGR.Process.FinalReduction
import SixBirdsQGGR.Foundation.KrausAmplification

/-! Arbitrary finite final-party Kraus operations on the full six-wire process.
Only complete nonselective families have normalized-validity preservation;
individual outcome maps retain their unnormalized branch. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
universe ua ub uc va vb vc
namespace SixBirdsQGGR.Process.FinalOperations
open Process

def finalFirst : Wire ≃ Final × Lab where
  toFun i := (finalIndex i,labIndex i)
  invFun p := attach p.2 p.1
  left_inv := by rintro ⟨a,b,c,d,t,g⟩; rfl
  right_inv := by rintro ⟨⟨t,g⟩,⟨a,b,c,d⟩⟩; rfl

def lift (K : CMatrix Final Final) : CMatrix Wire Wire :=
  (K ⊗ₖ (1 : CMatrix Lab Lab)).submatrix finalFirst finalFirst

def block (W : CMatrix Wire Wire) (i j : Lab) : CMatrix Final Final :=
  fun f g => W (attach i f) (attach j g)

def apply {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  fun i j => krausMap K (block W (labIndex i) (labIndex j)) (finalIndex i) (finalIndex j)

theorem apply_entry {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (W : CMatrix Wire Wire) (i j : Lab) (f g : Final) :
    apply K W (attach i f) (attach j g) = krausMap K (block W i j) f g := rfl

theorem reindex_kraus {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (K : α → CMatrix κ κ) (W : CMatrix κ κ) :
    (krausMap K W).submatrix e e =
      krausMap (fun r => (K r).submatrix e e) (W.submatrix e e) := by
  have hs (T : α → CMatrix κ κ) :
      (∑ r, T r).submatrix e e = ∑ r, (T r).submatrix e e := by
    ext i j
    simp [Matrix.submatrix_apply,Matrix.sum_apply]
  simp only [krausMap,hs,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]

theorem apply_amplification {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (W : CMatrix Wire Wire) :
    apply K W =
      (matrixAmplification (krausMap K) (W.submatrix finalFirst.symm finalFirst.symm)).submatrix
        finalFirst finalFirst := rfl

theorem apply_lift {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (W : CMatrix Wire Wire) : apply K W = krausMap (fun r => lift (K r)) W := by
  rw [apply_amplification,matrixAmplification_kraus,reindex_kraus]
  simp only [lift,Matrix.submatrix_submatrix,Function.comp_def,Equiv.symm_apply_apply,
    Matrix.submatrix_id_id]
  rfl

theorem lift_conjTranspose (K : CMatrix Final Final) :
    (lift K).conjTranspose = lift K.conjTranspose := by
  simp [lift,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker]

theorem lift_mul (K L : CMatrix Final Final) : lift K * lift L = lift (K*L) := by
  simp only [lift,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem lift_one : lift (1 : CMatrix Final Final) = 1 := by
  simp [lift,Matrix.one_kronecker_one]

theorem lift_sum {α : Type*} [Fintype α] (K : α → CMatrix Final Final) :
    lift (∑ r, K r) = ∑ r, lift (K r) := by
  ext i j
  simp [lift,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

theorem lift_complete {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) :
    (∑ r, (lift (K r)).conjTranspose*lift (K r))=1 := by
  simp_rw [lift_conjTranspose,lift_mul]
  rw [← lift_sum,hK,lift_one]

theorem apply_positive {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (W : CMatrix Wire Wire) (hW : W.PosSemidef) : (apply K W).PosSemidef := by
  rw [apply_lift]
  exact krausMap_positive _ _ hW

theorem apply_trace {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) (W : CMatrix Wire Wire) :
    Matrix.trace (apply K W)=Matrix.trace W := by
  rw [apply_lift]
  exact trace_krausMap _ (lift_complete K hK) W

theorem discard_apply {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) (W : CMatrix Wire Wire) :
    discardFinal (apply K W)=discardFinal W := by
  ext i j
  have ht := trace_krausMap K hK (block W i j)
  simpa only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,block,discardFinal,
    apply_entry] using ht

theorem apply_full_constraints {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) (W : CMatrix Wire Wire) (hW : FullConstraints W) :
    FullConstraints (apply K W) := by
  rw [fullConstraints_iff,discard_apply K hK]
  exact (fullConstraints_iff W).mp hW

theorem apply_projector_valid {α : Type*} [Fintype α] (K : α → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) (W : CMatrix Wire Wire) (hW : ProjectorValid W) :
    ProjectorValid (apply K W) :=
  ⟨apply_positive K W hW.1,(apply_trace K hK W).trans hW.2.1,
    apply_full_constraints K hK W hW.2.2⟩

/-- Shared-ancilla validity is preserved by a complete nonselective final map.
Normalization follows from the unchanged final partial trace; positivity is
proved separately on every actual retested outcome. -/
theorem apply_probability_valid {δ : Type*} [Fintype δ] (K : δ → CMatrix Final Final)
    (hK : ∑ r, (K r).conjTranspose*K r=1) (W : CMatrix Wire Wire)
    (hpW : W.PosSemidef) (hW : ProbabilityValid.{ua,ub,uc,va,vb,vc} W) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (apply K W) := by
  intro α β γ A B C _ _ _ _ _ _ _ σ M N E hpM hpN hpE hM hN hE
  classical
  have old := (hW α β γ A B C σ M N E hpM hpN hpE hM hN hE).1
  have total (V : CMatrix Wire Wire) :
      (∑ a, ∑ b, ∑ c, outcomeProbability (M a) (N b) (E c) σ.matrix V) =
        ancBornLab (∑ a, M a) (∑ b, N b) (partialTraceRight σ.matrix) (discardFinal V) := by
    simp_rw [← outcomeProbability_sum_final,← outcomeProbability_sum_right]
    rw [← outcomeProbability_sum_left,hE,outcomeProbability_identity]
  have hs : (∑ a, ∑ b, ∑ c,
      outcomeProbability (M a) (N b) (E c) σ.matrix (apply K W)) = 1 := by
    rw [total,discard_apply K hK,← total W]
    exact old
  have hp (i : A × B × C) :
      0 ≤ outcomeProbability (M i.1) (N i.2.1) (E i.2.2) σ.matrix (apply K W) :=
    outcomeProbability_nonnegative _ _ _ _ _ (hpM _) (hpN _) (hpE _) σ.positive
      (apply_positive K W hpW)
  refine ⟨hs,?_⟩
  intro a b c
  refine ⟨hp (a,b,c),?_⟩
  have hle := Finset.single_le_sum (s:=Finset.univ) (fun i _ => hp i)
    (Finset.mem_univ (a,b,c))
  simpa only [Fintype.sum_prod_type,hs] using hle

def liftChannel (C : KrausChannel Final) : KrausChannel Wire where
  count := C.count
  operator r := lift (C.operator r)
  complete := lift_complete C.operator C.complete

theorem lift_channel_matrix (C : KrausChannel Final) (W : HS.HermitianSpace Wire) :
    HS.toMatrix ((liftChannel C).onHS W) = apply C.operator (HS.toMatrix W) := by
  rw [KrausChannel.onHS,HS.toMatrix_kraus,apply_lift]
  rfl

end SixBirdsQGGR.Process.FinalOperations
