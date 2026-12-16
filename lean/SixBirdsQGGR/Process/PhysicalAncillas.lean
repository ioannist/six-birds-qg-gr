import SixBirdsQGGR.Process.UnitaryWitness
import SixBirdsQGGR.Process.ControllerCoverage
import SixBirdsQGGR.Process.CombExchangeOutput
import SixBirdsQGGR.Process.CombNativeNormalization

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.UnitaryPorts
open LocalOperation

/-- Actual identity extension, including both inverse equations. -/
def Frame.tensorLeft (α : Type) [Fintype α] [DecidableEq α]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U : Frame I J) : Frame (α × I) (α × J) where
  matrix := (1 : CMatrix α α) ⊗ₖ U.matrix
  left_inverse := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
    simp [U.left_inverse]
  right_inverse := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
    simp [U.right_inverse]

namespace PhysicalAncillas
variable {I O E PI PO α : Type}
  [Fintype I] [Fintype O] [Fintype E] [Fintype PI] [Fintype PO] [Fintype α]
  [DecidableEq I] [DecidableEq O] [DecidableEq E]
  [DecidableEq PI] [DecidableEq PO] [DecidableEq α]

/-- Rectangular local operation consumes α, keeps the whole memory E. -/
def consumeMemory (K : CMatrix O (α × I)) : CMatrix (O × E) (α × (I × E)) :=
  (K ⊗ₖ (1 : CMatrix E E)).submatrix id (fun p => ((p.1,p.2.1),p.2.2))

def coupledOperator (pin : Frame PI (I × E)) (pout : Frame PO (O × E))
    (K : CMatrix O (α × I)) : CMatrix PO (α × PI) :=
  pout.matrix.conjTranspose * consumeMemory (E:=E) K * (Frame.tensorLeft α pin).matrix

def slice (K : CMatrix O (α × I)) (a : α) : CMatrix O I := fun o i => K o (a,i)

theorem coupled_slice (pin : Frame PI (I × E)) (pout : Frame PO (O × E))
    (K : CMatrix O (α × I)) (a : α) :
    slice (coupledOperator pin pout K) a =
      pout.matrix.conjTranspose * (slice K a ⊗ₖ (1 : CMatrix E E)) * pin.matrix := by
  ext o i
  simp [coupledOperator,consumeMemory,Frame.tensorLeft,slice,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type]

theorem coupled_slice_square (pin : Frame PI (I × E)) (pout : Frame PO (O × E))
    (K : CMatrix O (α × I)) (a : α) :
    pout.matrix * slice (coupledOperator pin pout K) a =
      (slice K a ⊗ₖ (1 : CMatrix E E)) * pin.matrix := by
  rw [coupled_slice,← Matrix.mul_assoc,← Matrix.mul_assoc,pout.right_inverse,Matrix.one_mul]

theorem coupled_vector_forward (pin : Frame PI (I × E)) (pout : Frame PO (O × E))
    (K : CMatrix O (α × I)) (a : α) (v : PI → ℂ) :
    (slice K a ⊗ₖ (1 : CMatrix E E)).mulVec (pin.matrix.mulVec v) =
      pout.matrix.mulVec ((slice (coupledOperator pin pout K) a).mulVec v) := by
  simp only [Matrix.mulVec_mulVec]
  rw [coupled_slice_square]

theorem transport_vector_forward
    {J P : Type} [Fintype J] [Fintype P] [DecidableEq J] [DecidableEq P]
    (Ui : Frame I J) (Uo : Frame O P) (M : CMatrix O I) (v : I → ℂ) :
    (Uo.matrix * M * Ui.matrix.conjTranspose).mulVec (Ui.matrix.mulVec v) =
      Uo.matrix.mulVec (M.mulVec v) := by
  simp only [Matrix.mulVec_mulVec]
  congr 1
  calc
    _ = Uo.matrix * M * (Ui.matrix.conjTranspose * Ui.matrix) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [Ui.left_inverse,Matrix.mul_one]

section Context
variable {A₀ A₁ B₀ B₁ F D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁]
  [DecidableEq F] [DecidableEq D]
  (C : Context A₀ A₁ B₀ B₁ F E D)

abbrev SourceLabels := PositiveGramFactor.Support C.source.matrix C.source.positive

def sourceVector (r : SourceLabels C) : A₀ → ℂ :=
  fun i => star (PositiveGramFactor.factor C.source.matrix C.source.positive r i)

theorem source_gram (i j : A₀) :
    (∑ r : SourceLabels C, sourceVector C r i * star (sourceVector C r j)) = C.source.matrix i j := by
  have h := congrArg (fun M : CMatrix A₀ A₀ => M i j)
    (PositiveGramFactor.factor_gram C.source.matrix C.source.positive)
  simpa [sourceVector,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

theorem source_outer : (∑ r : SourceLabels C,
    Matrix.vecMulVec (sourceVector C r) (star (sourceVector C r))) = C.source.matrix := by
  ext i j
  simpa only [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply] using source_gram C i j

def canonicalSource (r : SourceLabels C) : Qubit × E → ℂ := C.aIn.matrix.mulVec (sourceVector C r)

theorem canonical_source_outer : (∑ r : SourceLabels C,
    Matrix.vecMulVec (canonicalSource C r) (star (canonicalSource C r))) =
      (density C.source C.aIn).matrix := by
  have ho (r : SourceLabels C) :
      Matrix.vecMulVec (canonicalSource C r) (star (canonicalSource C r)) =
        C.aIn.matrix * Matrix.vecMulVec (sourceVector C r) (star (sourceVector C r)) *
          C.aIn.matrix.conjTranspose := by
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_conjTranspose,star_star]
    rfl
  simp_rw [ho]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,source_outer]
  rfl

def canonicalCircuit : Comb.Circuit (SourceLabels C) E D (Fin C.link.count) (Fin C.last.count) where
  source := canonicalSource C
  source_normalized := by
    have h := (density C.source C.aIn).trace_one
    rw [← canonical_source_outer C,Matrix.trace_sum] at h
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Fintype.sum_prod_type] using h
  link u := C.bIn.matrix * C.link.operator u * C.aOut.matrix.conjTranspose
  link_complete := by
    have h := transport_complete C.link C.aOut C.bIn C.link_complete
    change (transport C.link C.aOut C.bIn).effect = 1 at h
    rw [transport,ofFamily_effect] at h
    exact h
  last v := C.finalPort.matrix * C.last.operator v * C.bOut.matrix.conjTranspose
  last_complete := by
    have h := transport_complete C.last C.bOut C.finalPort C.last_complete
    change (transport C.last C.bOut C.finalPort).effect = 1 at h
    rw [transport,ofFamily_effect] at h
    exact h

variable {β γ A B : Type} [Fintype β] [Fintype γ] [Fintype A] [Fintype B]
  [DecidableEq β] [DecidableEq γ]

/-- Independent physical source → Alice → link → Bob → final chronology.
Each α/β input is consumed once. Hidden source/channel/Kraus labels stay summed. -/
def physicalAmplitude (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count) (ab : α × β) : F → ℂ :=
  (C.last.operator v).mulVec
    ((slice (coupledOperator C.bIn C.bOut L) ab.2).mulVec
      ((C.link.operator u).mulVec
        ((slice (coupledOperator C.aIn C.aOut K) ab.1).mulVec (sourceVector C r))))

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Coordinate expansion of the existing independent chronological evaluator. -/
theorem final_amplitude_mulVec {R E' D' U V : Type}
    [Fintype R] [Fintype E'] [Fintype D'] [Fintype U] [Fintype V]
    [DecidableEq E'] [DecidableEq D']
    (N : Comb.Circuit R E' D' U V)
    (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : R) (u : U) (v : V) (f : Final) (ab : α × β) :
    Comb.finalAmplitude N K L r u v f ab =
      (N.last v).mulVec ((slice L ab.2 ⊗ₖ (1 : CMatrix D' D')).mulVec
        ((N.link u).mulVec ((slice K ab.1 ⊗ₖ (1 : CMatrix E' E')).mulVec (N.source r)))) f := by
  have hA : (slice K ab.1 ⊗ₖ (1 : CMatrix E' E')).mulVec (N.source r) =
      Comb.afterA N K r ab.1 := by
    ext ⟨o,e⟩
    simp [Matrix.mulVec,dotProduct,slice,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Comb.afterA]
  have hB (w : Qubit × D' → ℂ) :
      (slice L ab.2 ⊗ₖ (1 : CMatrix D' D')).mulVec w =
        fun p => ∑ i : Qubit, L p.1 (ab.2,i) * w (i,p.2) := by
    ext ⟨o,d⟩
    simp [Matrix.mulVec,dotProduct,slice,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type]
  rw [hA,hB]
  rfl

theorem physical_amplitude_return
    (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count) (f : Final) (ab : α × β) :
    C.finalPort.matrix.mulVec (physicalAmplitude C K L r u v ab) f =
      Comb.finalAmplitude (canonicalCircuit C) K L r u v f ab := by
  rw [final_amplitude_mulVec]
  change _ = (C.finalPort.matrix * C.last.operator v * C.bOut.matrix.conjTranspose).mulVec
    ((slice L ab.2 ⊗ₖ (1 : CMatrix D D)).mulVec
      ((C.bIn.matrix * C.link.operator u * C.aOut.matrix.conjTranspose).mulVec
        ((slice K ab.1 ⊗ₖ (1 : CMatrix E E)).mulVec
          (C.aIn.matrix.mulVec (sourceVector C r))))) f
  rw [coupled_vector_forward C.aIn C.aOut,
    transport_vector_forward C.aOut C.bIn,coupled_vector_forward C.bIn C.bOut,
    transport_vector_forward C.bOut C.finalPort]
  rfl

/-- γ is retained coherently. This is an operator from the shared tester input. -/
def physicalNativeOperator (K : CMatrix Qubit (α × Qubit)) (L : CMatrix Qubit (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count) :
    CMatrix (γ × F) ((α × β) × γ) :=
  fun f q => if q.2 = f.1 then physicalAmplitude C K L r u v q.1 f.2 else 0

def physicalOutput (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (γ × F) (γ × F) :=
  ∑ r : SourceLabels C, ∑ u : Fin C.link.count, ∑ v : Fin C.last.count, ∑ a, ∑ b,
    physicalNativeOperator (γ:=γ) C (K a) (L b) r u v * σ *
      (physicalNativeOperator (γ:=γ) C (K a) (L b) r u v).conjTranspose

theorem physical_operator_return (K : CMatrix Qubit (α × Qubit))
    (L : CMatrix Qubit (β × Qubit))
    (r : SourceLabels C) (u : Fin C.link.count) (v : Fin C.last.count) :
    (Frame.tensorLeft γ C.finalPort).matrix * physicalNativeOperator (γ:=γ) C K L r u v =
      Comb.nativeOperator (γ:=γ) (canonicalCircuit C) K L r u v := by
  ext ⟨g,f⟩ ⟨ab,h⟩
  by_cases he : h = g
  · subst h
    simpa [Frame.tensorLeft,Matrix.mul_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type,physicalNativeOperator,Comb.nativeOperator,Matrix.mulVec,dotProduct] using
      physical_amplitude_return C K L r u v f ab
  · simp [Frame.tensorLeft,Matrix.mul_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type,physicalNativeOperator,Comb.nativeOperator,he,Ne.symm he]

theorem physical_native_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (Frame.tensorLeft γ C.finalPort).action (physicalOutput C K L σ) =
      Comb.nativeOutput (canonicalCircuit C) K L σ := by
  simp only [Frame.action,physicalOutput,Comb.nativeOutput,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ((Frame.tensorLeft γ C.finalPort).matrix * physicalNativeOperator (γ:=γ) C (K a) (L b) r u v) * σ *
        ((Frame.tensorLeft γ C.finalPort).matrix * physicalNativeOperator (γ:=γ) C (K a) (L b) r u v).conjTranspose := by
      simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [physical_operator_return]

/-- The actual source injection prepares the independent product σ ⊗ ρ. -/
def sourceInjection {T : Type} [DecidableEq T] (r : SourceLabels C) : CMatrix (T × A₀) T :=
  fun p t => if p.1 = t then sourceVector C r p.2 else 0

theorem source_product {T : Type} [Fintype T] [DecidableEq T]
    (σ : CMatrix T T) :
    (∑ r : SourceLabels C, sourceInjection (T:=T) C r * σ * (sourceInjection (T:=T) C r).conjTranspose) =
      σ ⊗ₖ C.source.matrix := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,sourceInjection,
    Matrix.kroneckerMap_apply]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    apply_ite,star_zero,mul_zero]
  calc
    _ = σ i j * (∑ r : SourceLabels C, sourceVector C r x * star (sourceVector C r y)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by rw [source_gram]

/-- Transported primitive source and channel Grams give the existing Context matrix. -/
theorem canonical_process_return : Comb.process (canonicalCircuit C) = UnitaryPorts.matrix C := by
  unfold UnitaryPorts.matrix ControllerNetwork.matrix
  apply Comb.circuit_network_return
  · intro i j
    have h := congrArg (fun M : CMatrix (Qubit × E) (Qubit × E) => M i j) (canonical_source_outer C)
    simpa only [canonicalCircuit,ControllerNetwork.network,AssignedPorts.compiled,UnitaryPorts.canonical,
      AssignedPorts.density,Equiv.refl_symm,Equiv.coe_refl,Matrix.submatrix_id_id,
      Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply] using h
  · change sourceChoi (fun u => C.bIn.matrix * C.link.operator u * C.aOut.matrix.conjTranspose) =
      (Operational.Controller.total (.halt
        (AssignedPorts.changeBasis (transport C.link C.aOut C.bIn) (Equiv.refl _) (Equiv.refl _)) _)).signature.val
    rw [ControllerNetwork.halt_total_signature]
    have h : (AssignedPorts.changeBasis (transport C.link C.aOut C.bIn)
        (Equiv.refl _) (Equiv.refl _)).signature = (transport C.link C.aOut C.bIn).signature := by
      apply (signature_eq_iff_output _ _).mpr
      intro X
      exact reindex_refl_output _ X
    rw [h,transport,ofFamily_choi]
  · change sourceChoi (fun v => C.finalPort.matrix * C.last.operator v * C.bOut.matrix.conjTranspose) =
      (Operational.Controller.total (.halt
        (AssignedPorts.changeBasis (transport C.last C.bOut C.finalPort) (Equiv.refl _) (Equiv.refl _)) _)).signature.val
    rw [ControllerNetwork.halt_total_signature]
    have h : (AssignedPorts.changeBasis (transport C.last C.bOut C.finalPort)
        (Equiv.refl _) (Equiv.refl _)).signature = (transport C.last C.bOut C.finalPort).signature := by
      apply (signature_eq_iff_output _ _).mpr
      intro X
      exact reindex_refl_output _ X
    rw [h,transport,ofFamily_choi]

theorem physical_tester_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (Frame.tensorLeft γ C.finalPort).action (physicalOutput C K L σ) =
      Comb.testerOutput (UnitaryPorts.matrix C) (sourceChoi K) (sourceChoi L) σ := by
  rw [physical_native_return,Comb.native_output_return,canonical_process_return]

/-- BA swaps the two tester factors and local families, preserving γ and F. -/
theorem physical_tester_BA_return (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    (Frame.tensorLeft γ C.finalPort).action (physicalOutput C L K (Comb.swapAncillas σ)) =
      Comb.testerOutput (Comb.exchange (UnitaryPorts.matrix C)) (sourceChoi K) (sourceChoi L) σ := by
  rw [physical_native_return]
  change Comb.nativeOutputBA (canonicalCircuit C) K L σ = _
  rw [Comb.native_output_BA_return,Comb.processBA,canonical_process_return]

/-- Positivity is a separate physical law, not a premise of the complex return. -/
theorem physical_output_positive (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (hσ : σ.PosSemidef) :
    (physicalOutput C K L σ).PosSemidef := by
  unfold physicalOutput
  apply Matrix.posSemidef_sum
  intro r _
  apply Matrix.posSemidef_sum
  intro u _
  apply Matrix.posSemidef_sum
  intro v _
  apply Matrix.posSemidef_sum
  intro a _
  exact Matrix.posSemidef_sum _ (fun b _ => hσ.mul_mul_conjTranspose_same
    (physicalNativeOperator (γ:=γ) C (K a) (L b) r u v))

/-- One genuine finite Kraus family for the complete independently evaluated experiment. -/
def physicalFamily (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (p : SourceLabels C × Fin C.link.count × Fin C.last.count × A × B) :
    CMatrix (γ × F) ((α × β) × γ) :=
  physicalNativeOperator (γ:=γ) C (K p.2.2.2.1) (L p.2.2.2.2) p.1 p.2.1 p.2.2.1

theorem physical_family_output (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    krausMap (physicalFamily C K L) σ = physicalOutput C K L σ := by
  simp only [physicalFamily,krausMap,Fintype.sum_prod_type,physicalOutput]

/-- Actual rectangular block amplification, retaining both new spectator indices. -/
def physicalAmplification {δ : Type}
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (X : CMatrix ((((α × β) × γ) × δ)) ((((α × β) × γ) × δ))) :
    CMatrix ((γ × F) × δ) ((γ × F) × δ) :=
  fun p q => physicalOutput C K L (fun i j => X (i,p.2) (j,q.2)) p.1 q.1

theorem physical_amplification_return {δ : Type} [Fintype δ] [DecidableEq δ]
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (X : CMatrix ((((α × β) × γ) × δ)) ((((α × β) × γ) × δ))) :
    physicalAmplification C K L X =
      krausMap (fun r => physicalFamily (γ:=γ) C K L r ⊗ₖ (1 : CMatrix δ δ)) X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [physicalAmplification,← physical_family_output,krausMap,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite,Finset.sum_mul]

/-- The actual rectangular physical experiment is CP at every finite amplification. -/
theorem physical_completely_positive {δ : Type} [Fintype δ] [DecidableEq δ]
    (K : A → CMatrix Qubit (α × Qubit)) (L : B → CMatrix Qubit (β × Qubit))
    (X : CMatrix ((((α × β) × γ) × δ)) ((((α × β) × γ) × δ)))
    (hX : X.PosSemidef) : (physicalAmplification C K L X).PosSemidef := by
  rw [physical_amplification_return]
  exact krausMap_positive _ X hX

theorem physical_trace_preserved (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (hK : ∑ a, (K a).conjTranspose * K a = 1)
    (hL : ∑ b, (L b).conjTranspose * L b = 1)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (physicalOutput C K L σ) = Matrix.trace σ := by
  rw [← action_trace (Frame.tensorLeft γ C.finalPort),physical_native_return]
  exact Comb.native_trace_preserved (canonicalCircuit C) K L hK hL σ

theorem physical_family_complete (K : A → CMatrix Qubit (α × Qubit))
    (L : B → CMatrix Qubit (β × Qubit))
    (hK : ∑ a, (K a).conjTranspose * K a = 1)
    (hL : ∑ b, (L b).conjTranspose * L b = 1) :
    (∑ p, (physicalFamily (γ:=γ) C K L p).conjTranspose * physicalFamily (γ:=γ) C K L p) = 1 := by
  rw [← Comb.native_complete (γ:=γ) (canonicalCircuit C) K L hK hL]
  simp only [physicalFamily,Fintype.sum_prod_type,Comb.nativeEffect]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← physical_operator_return C (K a) (L b) r u v]
  symm
  calc
    _ = (physicalNativeOperator (γ:=γ) C (K a) (L b) r u v).conjTranspose *
        ((Frame.tensorLeft γ C.finalPort).matrix.conjTranspose * (Frame.tensorLeft γ C.finalPort).matrix) *
          physicalNativeOperator (γ:=γ) C (K a) (L b) r u v := by
      simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [(Frame.tensorLeft γ C.finalPort).left_inverse,Matrix.mul_one]

end Context
end PhysicalAncillas
end SixBirdsQGGR.Process.UnitaryPorts
