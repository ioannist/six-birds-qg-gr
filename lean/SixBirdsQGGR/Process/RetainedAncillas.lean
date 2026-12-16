import SixBirdsQGGR.Process.PhysicalAncillas

/-! Retained quantum outputs of both unknown local maps. Bending is an
algebraic representation identity using an unnormalized lifted input; no
postselected physical implementation or normalization of that lift is asserted.
Native Kraus operators retain both output indices coherently. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.UnitaryPorts.RetainedAncillas
open PhysicalAncillas

variable {α β γ δ ε A B : Type}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype A] [Fintype B]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

def sliceOutput (G : A → CMatrix (δ × Qubit) (α × Qubit)) (d : δ) (k : A) :
    CMatrix Qubit (α × Qubit) := fun q p => G k (d,q) p

def bend (G : A → CMatrix (δ × Qubit) (α × Qubit)) (k : A) :
    CMatrix Qubit ((δ × α) × Qubit) := fun q p => G k (p.1.1,q) (p.1.2,p.2)

/-- Matching dual wires on each matrix index separately; δ/ε are not dephased. -/
def liftInput (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    CMatrix (((δ × α) × (ε × β)) × ((δ × ε) × γ))
      (((δ × α) × (ε × β)) × ((δ × ε) × γ)) := fun x y =>
  if x.1.1.1 = x.2.1.1 ∧ x.1.2.1 = x.2.1.2 ∧
      y.1.1.1 = y.2.1.1 ∧ y.1.2.1 = y.2.1.2 then
    σ ((x.1.1.2,x.1.2.2),x.2.2) ((y.1.1.2,y.1.2.2),y.2.2) else 0

def flatten (G : A → CMatrix (δ × Qubit) (α × Qubit)) (p : δ × A) :
    CMatrix Qubit (α × Qubit) := sliceOutput G p.1 p.2

theorem flatten_effect (G : A → CMatrix (δ × Qubit) (α × Qubit)) :
    (∑ p : δ × A, (flatten G p).conjTranspose * flatten G p) =
      ∑ k : A, (G k).conjTranspose * G k := by
  ext i j
  simp only [flatten,sliceOutput,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]
  (C : Context A₀ A₁ B₀ B₁ F E D)

/-- One hidden local label k/l is shared across all retained output entries. -/
def retainedOperator (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count) (k : A) (l : B) :
    CMatrix (((δ × ε) × γ) × F) ((α × β) × γ) := fun x q =>
  if q.2 = x.1.2 then
    physicalAmplitude C (sliceOutput G x.1.1.1 k) (sliceOutput H x.1.1.2 l) r u v q.1 x.2 else 0

def retainedOutput (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (((δ × ε) × γ) × F) (((δ × ε) × γ) × F) :=
  ∑ r : SourceLabels C, ∑ u : Fin C.link.count, ∑ v : Fin C.last.count, ∑ k, ∑ l,
    retainedOperator (γ:=γ) C G H r u v k l * σ * (retainedOperator (γ:=γ) C G H r u v k l).conjTranspose

theorem amplitude_bend (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count)
    (k : A) (l : B) (d : δ) (e : ε) (a : α) (b : β) :
    physicalAmplitude C (bend G k) (bend H l) r u v ((d,a),(e,b)) =
      physicalAmplitude C (sliceOutput G d k) (sliceOutput H e l) r u v (a,b) := by
  simp only [physicalAmplitude,coupled_slice]
  rfl

theorem operator_bending (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count) (k : A) (l : B)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    retainedOperator (γ:=γ) C G H r u v k l * σ * (retainedOperator (γ:=γ) C G H r u v k l).conjTranspose =
      physicalNativeOperator (γ:=(δ × ε) × γ) C (bend G k) (bend H l) r u v * liftInput (δ:=δ) (ε:=ε) σ *
        (physicalNativeOperator (γ:=(δ × ε) × γ) C (bend G k) (bend H l) r u v).conjTranspose := by
  ext ⟨⟨⟨d,e⟩,g⟩,f⟩ ⟨⟨⟨d',e'⟩,g'⟩,f'⟩
  simp [retainedOperator,physicalNativeOperator,liftInput,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,amplitude_bend,ite_and,
    ite_mul,mul_ite,apply_ite,Finset.sum_mul]

/-- Full retained state, including off-diagonal δ/δ' and ε/ε' coherences. -/
theorem retained_bending_return (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    retainedOutput C G H σ = PhysicalAncillas.physicalOutput C (bend G) (bend H) (liftInput (δ:=δ) (ε:=ε) σ) := by
  simp only [retainedOutput]
  simp_rw [operator_bending]
  rfl

theorem retained_tester_return (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (Frame.tensorLeft ((δ × ε) × γ) C.finalPort).action (retainedOutput C G H σ) =
      Comb.testerOutput (UnitaryPorts.matrix C) (sourceChoi (bend G)) (sourceChoi (bend H)) (liftInput (δ:=δ) (ε:=ε) σ) := by
  rw [retained_bending_return]
  exact PhysicalAncillas.physical_tester_return C _ _ _

def retainedFamily (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (p : SourceLabels C × Fin C.link.count × Fin C.last.count × A × B) :
    CMatrix (((δ × ε) × γ) × F) ((α × β) × γ) :=
  retainedOperator (γ:=γ) C G H p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem retained_family_output (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    krausMap (retainedFamily C G H) σ = retainedOutput C G H σ := by
  simp only [retainedFamily,krausMap,Fintype.sum_prod_type,retainedOutput]

theorem retained_output_positive (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (hσ : σ.PosSemidef) :
    (retainedOutput C G H σ).PosSemidef := by
  rw [← retained_family_output]
  exact krausMap_positive _ σ hσ

/-- Diagonal output blocks are used only for erasure/trace, not the full return. -/
theorem diagonal_block_return (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (d : δ) (e : ε) :
    (retainedOutput C G H σ).submatrix (fun x : γ × F => (((d,e),x.1),x.2))
      (fun x : γ × F => (((d,e),x.1),x.2)) =
      PhysicalAncillas.physicalOutput C (sliceOutput G d) (sliceOutput H e) σ := by
  ext x y
  simp only [Matrix.submatrix_apply,retainedOutput,PhysicalAncillas.physicalOutput,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,retainedOperator,physicalNativeOperator]

theorem flatten_output_sum (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    PhysicalAncillas.physicalOutput C (flatten G) (flatten H) σ =
      ∑ d : δ, ∑ e : ε, PhysicalAncillas.physicalOutput C (sliceOutput G d) (sliceOutput H e) σ := by
  ext i j
  simp only [PhysicalAncillas.physicalOutput,flatten,Fintype.sum_prod_type,Matrix.sum_apply]
  let t (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count)
      (d : δ) (e : ε) (k : A) (l : B) : ℂ :=
    (physicalNativeOperator (γ:=γ) C (sliceOutput G d k) (sliceOutput H e l) r u v * σ *
      (physicalNativeOperator (γ:=γ) C (sliceOutput G d k) (sliceOutput H e l) r u v).conjTranspose) i j
  change (∑ r, ∑ u, ∑ v, ∑ d, ∑ k, ∑ e, ∑ l, t r u v d e k l) =
    ∑ d, ∑ e, ∑ r, ∑ u, ∑ v, ∑ k, ∑ l, t r u v d e k l
  calc
    _ = ∑ r, ∑ u, ∑ v, ∑ d, ∑ e, ∑ k, ∑ l, t r u v d e k l := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = _ := (Comb.sum_two_three (fun d e r u v => ∑ k, ∑ l, t r u v d e k l)).symm

theorem retained_trace_flatten (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (retainedOutput C G H σ) =
      Matrix.trace (PhysicalAncillas.physicalOutput C (flatten G) (flatten H) σ) := by
  rw [flatten_output_sum]
  simp only [Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  have h := congrArg Matrix.trace (diagonal_block_return C G H σ d e)
  simpa only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Matrix.submatrix_apply] using h

/-- Actual native normalization follows from G/H completeness, independently of bending. -/
theorem retained_trace_preserved (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (hG : ∑ k, (G k).conjTranspose * G k = 1) (hH : ∑ l, (H l).conjTranspose * H l = 1)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (retainedOutput C G H σ) = Matrix.trace σ := by
  rw [retained_trace_flatten]
  exact PhysicalAncillas.physical_trace_preserved C _ _
    ((flatten_effect G).trans hG) ((flatten_effect H).trans hH) σ

theorem retained_family_complete (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (hG : ∑ k, (G k).conjTranspose * G k = 1) (hH : ∑ l, (H l).conjTranspose * H l = 1) :
    (∑ p, (retainedFamily (γ:=γ) C G H p).conjTranspose * retainedFamily (γ:=γ) C G H p) = 1 := by
  let J := retainedFamily (γ:=γ) C G H
  have hp (X : CMatrix ((α × β) × γ) ((α × β) × γ)) :
      Matrix.trace (krausMap J X) = Matrix.trace ((∑ p, (J p).conjTranspose * J p) * X) := by
    simp only [krausMap,Matrix.trace_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    exact Matrix.trace_mul_cycle _ _ _
  ext i j
  have h := retained_trace_preserved C G H hG hH (Matrix.single j i 1)
  rw [← retained_family_output,hp] at h
  have ht : Matrix.trace (Matrix.single j i (1:ℂ)) =
      (1 : CMatrix ((α × β) × γ) ((α × β) × γ)) i j := by
    by_cases hij : i = j
    · subst j; simp
    · rw [Matrix.trace_single_eq_of_ne j i 1 (Ne.symm hij)]
      simp [Matrix.one_apply,hij]
  simpa [Matrix.trace_mul_single,ht] using h

/-- Convert chronological ε,δ outputs to the declared global δ,ε output order. -/
def swapOutput {Z : Type} (x : (((δ × ε) × γ) × Z)) : (((ε × δ) × γ) × Z) :=
  (((x.1.1.2,x.1.1.1),x.1.2),x.2)

def retainedOutputBA (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (((δ × ε) × γ) × F) (((δ × ε) × γ) × F) :=
  (retainedOutput C H G (Comb.swapAncillas σ)).submatrix
    (swapOutput (δ:=δ) (ε:=ε) (γ:=γ)) (swapOutput (δ:=δ) (ε:=ε) (γ:=γ))

set_option maxHeartbeats 1000000 in
theorem retained_bending_BA_return (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    retainedOutputBA C G H σ = PhysicalAncillas.physicalOutput C (bend H) (bend G)
      (Comb.swapAncillas (liftInput (δ:=δ) (ε:=ε) σ)) := by
  ext x y
  simp only [retainedOutputBA,retainedOutput,PhysicalAncillas.physicalOutput,
    Matrix.submatrix_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  rcases x with ⟨⟨⟨d,e⟩,g⟩,f⟩
  rcases y with ⟨⟨⟨d',e'⟩,g'⟩,f'⟩
  simp [swapOutput,retainedOperator,physicalNativeOperator,Comb.swapAncillas,Comb.swapInput,liftInput,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    amplitude_bend,ite_and,ite_mul,mul_ite,apply_ite,Finset.sum_mul]

theorem retained_tester_BA_return (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (Frame.tensorLeft ((δ × ε) × γ) C.finalPort).action (retainedOutputBA C G H σ) =
      Comb.testerOutput (Comb.exchange (UnitaryPorts.matrix C))
        (sourceChoi (bend G)) (sourceChoi (bend H)) (liftInput (δ:=δ) (ε:=ε) σ) := by
  rw [retained_bending_BA_return]
  exact PhysicalAncillas.physical_tester_BA_return C _ _ _

theorem retained_BA_positive (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (hσ : σ.PosSemidef) :
    (retainedOutputBA C G H σ).PosSemidef :=
  (retained_output_positive C H G _ (hσ.submatrix Comb.swapInput)).submatrix _

theorem output_swap_trace (X : CMatrix (((ε × δ) × γ) × F) (((ε × δ) × γ) × F)) :
    Matrix.trace (X.submatrix (swapOutput (δ:=δ) (ε:=ε) (γ:=γ)) swapOutput) = Matrix.trace X := by
  let e : (((δ × ε) × γ) × F) ≃ (((ε × δ) × γ) × F) :=
    ⟨swapOutput,swapOutput,fun _ => rfl,fun _ => rfl⟩
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,e] using
    e.sum_comp (fun p => X p p)

theorem retained_BA_trace_preserved (G : A → CMatrix (δ × Qubit) (α × Qubit))
    (H : B → CMatrix (ε × Qubit) (β × Qubit))
    (hG : ∑ k, (G k).conjTranspose * G k = 1) (hH : ∑ l, (H l).conjTranspose * H l = 1)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (retainedOutputBA C G H σ) = Matrix.trace σ := by
  rw [retainedOutputBA,output_swap_trace,retained_trace_preserved C H G hH hG,Comb.swap_ancillas_trace]

end SixBirdsQGGR.Process.UnitaryPorts.RetainedAncillas
