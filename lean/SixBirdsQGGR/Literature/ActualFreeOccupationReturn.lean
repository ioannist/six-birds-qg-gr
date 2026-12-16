import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.SourceModeFockIsometry
import SixBirdsQGGR.Literature.CompleteStationaryExchange
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Actual source free Fock/permanent/binomial/conditional readout return. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry

def freePhase (gamma T : ℝ) (xi : Kernel.E) : ℂ :=
  Complex.exp (((T*Kernel.massiveFrequency gamma xi:ℝ):ℂ)*Complex.I)

theorem free_phase_continuous (gamma T : ℝ) : Continuous (freePhase gamma T) := by
  have he := Kernel.continuous_massiveFrequency gamma
  unfold freePhase
  fun_prop

theorem free_phase_norm (gamma T : ℝ) (xi : Kernel.E) : ‖freePhase gamma T xi‖=1 := by
  simp [freePhase,Complex.norm_exp]

theorem free_phase_add (gamma T S : ℝ) (xi : Kernel.E) :
    freePhase gamma T xi*freePhase gamma S xi=freePhase gamma (T+S) xi := by
  unfold freePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem free_phase_inverse (gamma T : ℝ) (xi : Kernel.E) :
    freePhase gamma (-T) xi*freePhase gamma T xi=1 := by
  rw [free_phase_add]
  simp [freePhase]

theorem free_phase_star (gamma T : ℝ) (xi : Kernel.E) :
    star (freePhase gamma T xi)=freePhase gamma (-T) xi := by
  unfold freePhase
  simp only [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

def phaseMemLp (gamma T : ℝ) (u : OneParticle) :
    MemLp (fun xi =>freePhase gamma T xi*u xi) 2 volume := by
  refine (Lp.memLp u).of_le_mul (c:=1)
    ((free_phase_continuous gamma T).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  exact ae_of_all _ fun xi =>by
    simpa only [norm_mul,free_phase_norm,one_mul] using (le_rfl : ‖u xi‖ ≤ ‖u xi‖)

def phaseProduct (gamma T : ℝ) (u : OneParticle) : OneParticle :=
  (phaseMemLp gamma T u).toLp _

theorem phase_product_ae (gamma T : ℝ) (u : OneParticle) :
    phaseProduct gamma T u =ᵐ[volume] fun xi =>freePhase gamma T xi*u xi :=
  (phaseMemLp gamma T u).coeFn_toLp

def phaseLinear (gamma T : ℝ) : OneParticle →ₗ[ℂ] OneParticle where
  toFun := phaseProduct gamma T
  map_add' u v := by
    apply Lp.ext
    filter_upwards [phase_product_ae gamma T (u+v),phase_product_ae gamma T u,
      phase_product_ae gamma T v,Lp.coeFn_add u v,Lp.coeFn_add (phaseProduct gamma T u)
        (phaseProduct gamma T v)] with xi huv hu hv hs ht
    rw [huv,hs,ht]
    simp only [Pi.add_apply]
    rw [hu,hv]
    ring
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [phase_product_ae gamma T (z • u),phase_product_ae gamma T u,
      Lp.coeFn_smul z u,Lp.coeFn_smul z (phaseProduct gamma T u)] with xi hzu hu hs ht
    change phaseProduct gamma T (z • u) xi=(z • phaseProduct gamma T u) xi
    rw [hzu,hs,ht]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hu]
    ring

theorem phase_linear_inner (gamma T : ℝ) (u v : OneParticle) :
    inner ℂ (phaseLinear gamma T u) (phaseLinear gamma T v)=inner ℂ u v := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [phase_product_ae gamma T u,phase_product_ae gamma T v] with xi hu hv
  change inner ℂ (phaseProduct gamma T u xi) (phaseProduct gamma T v xi)=_
  rw [hu,hv]
  simp only [RCLike.inner_apply',← Complex.star_def]
  change star (freePhase gamma T xi*u xi)*(freePhase gamma T xi*v xi)=star (u xi)*v xi
  rw [star_mul,free_phase_star]
  calc
    _ = (freePhase gamma (-T) xi*freePhase gamma T xi)*(star (u xi)*v xi) := by ring
    _ = _ := by rw [free_phase_inverse,one_mul]

theorem phase_linear_inverse (gamma T : ℝ) (u : OneParticle) :
    phaseLinear gamma (-T) (phaseLinear gamma T u)=u := by
  apply Lp.ext
  filter_upwards [phase_product_ae gamma (-T) (phaseLinear gamma T u),
    phase_product_ae gamma T u] with xi hi hu
  change phaseProduct gamma (-T) (phaseLinear gamma T u) xi=u xi
  rw [hi]
  change freePhase gamma (-T) xi*phaseProduct gamma T u xi=u xi
  rw [hu,← mul_assoc,free_phase_inverse,one_mul]

def phaseUnitary (gamma T : ℝ) : OneParticle ≃ₗᵢ[ℂ] OneParticle :=
  LinearEquiv.isometryOfInner
    { toLinearMap := phaseLinear gamma T
      invFun := phaseLinear gamma (-T)
      left_inv := phase_linear_inverse gamma T
      right_inv := by intro u; simpa using phase_linear_inverse gamma (-T) u }
    (phase_linear_inner gamma T)

/-- Actual U_T=F^-1 exp(+i*T*sqrt((2pi)^2|xi|^2+gamma^2))F.
Its unitary existence uses no sharp-packet energy-domain assumption. -/
def freeUnitary (gamma T : ℝ) : OneParticle ≃ₗᵢ[ℂ] OneParticle :=
  Kernel.fourier.trans ((phaseUnitary gamma T).trans Kernel.fourier.symm)

theorem free_unitary_fourier (gamma T : ℝ) (u : OneParticle) :
    (Kernel.fourier (freeUnitary gamma T u):Kernel.E → ℂ) =ᵐ[volume]
      fun xi =>freePhase gamma T xi*Kernel.fourier u xi := by
  change (Kernel.fourier (Kernel.fourier.symm (phaseProduct gamma T (Kernel.fourier u))):
    Kernel.E → ℂ)=ᵐ[volume] _
  rw [Kernel.fourier.apply_symm_apply]
  exact phase_product_ae gamma T _

theorem free_unitary_symm (gamma T : ℝ) :
    (freeUnitary gamma T).symm=freeUnitary gamma (-T) := by
  ext u
  rfl

theorem free_unitary_zero (gamma : ℝ) :
    freeUnitary gamma 0=LinearIsometryEquiv.refl ℂ OneParticle := by
  apply LinearIsometryEquiv.ext
  intro u
  apply Kernel.fourier.injective
  apply Lp.ext
  filter_upwards [free_unitary_fourier gamma 0 u] with xi hxi
  simpa only [freePhase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul] using hxi

theorem actual_free_pairing (gamma T : ℝ) (u v : OneParticle) :
    inner ℂ v (freeUnitary gamma T u)=
      ∫ xi,freePhase gamma T xi*inner ℂ (Kernel.fourier v xi) (Kernel.fourier u xi) := by
  rw [← Kernel.fourier.inner_map_map v (freeUnitary gamma T u),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [free_unitary_fourier gamma T u] with xi hxi
  rw [hxi]
  simp only [RCLike.inner_apply']
  ring

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set UniformSpace
open scoped Topology InnerProductSpace BigOperators TensorProduct
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.SourceModeFockIsometry

/-- Independent tensor functor on the ACCEPTED genuine positive tensor
carrier. No occupation state or coefficient occurs in its construction. -/
def tensorUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    (k : ℕ) → Power k ≃ₗᵢ[ℂ] Power k :=
  @Nat.rec (fun k =>Power k ≃ₗᵢ[ℂ] Power k)
    (LinearIsometryEquiv.refl ℂ ℂ)
    (fun k previous =>TensorProduct.congrIsometry U previous)

theorem tensor_unitary_pure (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    ∀ (k : ℕ) (f : Fin k → OneParticle),
      tensorUnitary U k (pure k f)=pure k (fun i =>U (f i))
  | 0,f => rfl
  | k+1,f => by
    change TensorProduct.congrIsometry U (tensorUnitary U k)
      (f 0 ⊗ₜ[ℂ] SourceModeFockIsometry.pure k (fun i =>f i.succ))=
        U (f 0) ⊗ₜ[ℂ] SourceModeFockIsometry.pure k (fun i =>U (f i.succ))
    rw [TensorProduct.congrIsometry_apply,TensorProduct.congr_tmul]
    exact congrArg (fun v =>U (f 0) ⊗ₜ[ℂ] v) (tensor_unitary_pure U k (fun i =>f i.succ))

def tensorCompletion (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ) :
    Completion (Power k) →L[ℂ] Completion (Power k) :=
  (tensorUnitary U k).toContinuousLinearEquiv.toContinuousLinearMap.completion

def inverseTensorCompletion (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ) :
    Completion (Power k) →L[ℂ] Completion (Power k) :=
  (tensorUnitary U k).symm.toContinuousLinearEquiv.toContinuousLinearMap.completion

theorem tensor_completion_inverse (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ)
    (v : Completion (Power k)) :
    inverseTensorCompletion U k (tensorCompletion U k v)=v ∧
      tensorCompletion U k (inverseTensorCompletion U k v)=v := by
  induction v using Completion.induction_on with
  | hp =>
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  | ih v => simp [tensorCompletion,inverseTensorCompletion]

theorem tensor_completion_inner (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ)
    (v w : Completion (Power k)) :
    inner ℂ (tensorCompletion U k v) (tensorCompletion U k w)=inner ℂ v w := by
  induction v,w using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v w =>
    simp only [tensorCompletion,ContinuousLinearMap.completion_apply_coe,Completion.inner_coe]
    change inner ℂ (tensorUnitary U k v) (tensorUnitary U k w)=inner ℂ v w
    exact (tensorUnitary U k).inner_map_map v w

def completedTensorUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ) :
    Completion (Power k) ≃ₗᵢ[ℂ] Completion (Power k) :=
  LinearEquiv.isometryOfInner
    { toLinearMap := (tensorCompletion U k).toLinearMap
      invFun := inverseTensorCompletion U k
      left_inv := fun v =>(tensor_completion_inverse U k v).1
      right_inv := fun v =>(tensor_completion_inverse U k v).2 }
    (tensor_completion_inner U k)

theorem completed_tensor_pure (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ)
    (f : Fin k → OneParticle) :
    completedTensorUnitary U k (completePure k f)=completePure k (fun i =>U (f i)) := by
  change tensorCompletion U k (pure k f : Completion (Power k))=_
  rw [tensorCompletion,ContinuousLinearMap.completion_apply_coe]
  change (tensorUnitary U k (SourceModeFockIsometry.pure k f):Completion (Power k))=_
  rw [tensor_unitary_pure]
  rfl

theorem completed_tensor_symmetric (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ)
    (f : Fin k → OneParticle) :
    completedTensorUnitary U k (symTensor k f)=symTensor k (fun i =>U (f i)) := by
  simp only [symTensor,map_smul,map_sum,completed_tensor_pure]

theorem inverse_completed_symmetric (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ)
    (f : Fin k → OneParticle) :
    (completedTensorUnitary U k).symm (symTensor k f)=symTensor k (fun i =>U.symm (f i)) := by
  apply (completedTensorUnitary U k).injective
  rw [LinearIsometryEquiv.apply_symm_apply,completed_tensor_symmetric]
  simp only [LinearIsometryEquiv.apply_symm_apply]

lemma preserves_symmetric_closure (k : ℕ)
    (V : Completion (Power k) ≃ₗᵢ[ℂ] Completion (Power k))
    (hV : ∀ f : Fin k → OneParticle,V (symTensor k f) ∈ symmetricPower k)
    (v : symmetricPower k) : V v ∈ symmetricPower k := by
  let S := (symmetricPower k).comap V.toLinearMap
  have hs : Submodule.span ℂ (Set.range (symTensor k)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro y ⟨f,rfl⟩
    exact hV f
  have hc : IsClosed (S : Set (Completion (Power k))) :=
    (Submodule.isClosed_topologicalClosure _).preimage V.continuous
  exact (Submodule.topologicalClosure_minimal _ hs hc) v.property

/-- Restriction to the independently constructed CLOSED symmetric sector.
The inverse preserves the sector too; no projection is substituted for
unitary dynamics and no isometry is an assumed record field. -/
def symmetricUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (k : ℕ) :
    symmetricPower k ≃ₗᵢ[ℂ] symmetricPower k where
  toFun v := ⟨completedTensorUnitary U k v,preserves_symmetric_closure k _
    (fun f =>by rw [completed_tensor_symmetric]; exact symTensor_mem _ _) v⟩
  invFun v := ⟨(completedTensorUnitary U k).symm v,preserves_symmetric_closure k _
    (fun f =>by rw [inverse_completed_symmetric]; exact symTensor_mem _ _) v⟩
  left_inv v := by apply Subtype.ext; exact (completedTensorUnitary U k).symm_apply_apply v
  right_inv v := by apply Subtype.ext; exact (completedTensorUnitary U k).apply_symm_apply v
  map_add' v w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' z v := by apply Subtype.ext; exact map_smul _ _ _
  norm_map' v := (completedTensorUnitary U k).norm_map v

theorem symmetric_unitary_normalized (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    symmetricUnitary U k ⟨normalizedWord q k a,normalized_word_mem q k a⟩=
      ⟨normalizedWord (fun r =>U (q r)) k a,normalized_word_mem _ _ _⟩ := by
  apply Subtype.ext
  change completedTensorUnitary U k (normalizedWord q k a)=_
  simp only [normalizedWord,map_smul,completed_tensor_symmetric]

def fockMap (V : (k : ℕ) → symmetricPower k ≃ₗᵢ[ℂ] symmetricPower k)
    (v : SymmetricFock) : SymmetricFock :=
  ⟨fun k =>V k (v k),by
    change Memℓp (fun k =>V k (v k)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)]
    simpa only [LinearIsometryEquiv.norm_map] using
      (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mp (lp.memℓp v)⟩

/-- Actual second quantization on the COMPLETED infinite symmetric Fock
carrier, not only a rule on the two-mode occupation code. -/
def secondQuantization (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    SymmetricFock ≃ₗᵢ[ℂ] SymmetricFock where
  toFun := fockMap (symmetricUnitary U)
  invFun := fockMap (fun k =>(symmetricUnitary U k).symm)
  left_inv v := by apply lp.ext; funext k; exact (symmetricUnitary U k).symm_apply_apply _
  right_inv v := by apply lp.ext; funext k; exact (symmetricUnitary U k).apply_symm_apply _
  map_add' v w := by apply lp.ext; funext k; exact map_add _ _ _
  map_smul' z v := by
    apply lp.ext
    funext k
    change symmetricUnitary U k (z • v k)=z • symmetricUnitary U k (v k)
    exact map_smul (symmetricUnitary U k) z (v k)
  norm_map' v := by
    change ‖fockMap (symmetricUnitary U) v‖=‖v‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2:ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2:ENNReal).toReal)]
    simp only [fockMap,LinearIsometryEquiv.norm_map]

theorem second_quantization_word (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    secondQuantization U (fockWord q k a)=fockWord (fun r =>U (q r)) k a := by
  apply lp.ext
  funext d
  change symmetricUnitary U d ((fockWord q k a) d)=(fockWord (fun r =>U (q r)) k a) d
  by_cases hd : d=k
  · subst d
    simpa only [fockWord,lp.single_apply_self] using symmetric_unitary_normalized U q k a
  · simp [fockWord,lp.single_apply,hd,Ne.symm hd]

theorem inverse_second_quantization_word (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    (secondQuantization U).symm (fockWord q k a)=fockWord (fun r =>U.symm (q r)) k a := by
  apply (secondQuantization U).injective
  rw [LinearIsometryEquiv.apply_symm_apply,second_quantization_word]
  simp only [LinearIsometryEquiv.apply_symm_apply]

def gravityOffW (gamma T : ℝ) : SymmetricFock ≃ₗᵢ[ℂ] SymmetricFock :=
  secondQuantization (freeUnitary gamma T)

/-- U0 has the MINUS one-particle spectral phase. UI=identity. -/
def freeForward (gamma T : ℝ) : SymmetricFock ≃ₗᵢ[ℂ] SymmetricFock :=
  (gravityOffW gamma T).symm

theorem free_forward_source_word (gamma T : ℝ) (q : Fin 2 → OneParticle)
    (k : ℕ) (a : Fin k → Fin 2) :
    freeForward gamma T (fockWord q k a)=
      fockWord (fun r =>freeUnitary gamma (-T) (q r)) k a := by
  rw [freeForward,gravityOffW,inverse_second_quantization_word,free_unitary_symm]

theorem literal_gravity_off_W (gamma T : ℝ) (v : SymmetricFock) :
    (freeForward gamma T).symm ((LinearIsometryEquiv.refl ℂ SymmetricFock) v)=
      gravityOffW gamma T v := rfl

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators TensorProduct
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

theorem fock_word_cross_inner (q p : Fin 2 → OneParticle) (k : ℕ)
    (a b : Fin k → Fin 2) :
    inner ℂ (fockWord q k a) (fockWord p k b)=
      inner ℂ (normalizedWord q k a) (normalizedWord p k b) := by
  simp only [fockWord,lp.inner_single_left,lp.single_apply_self]
  exact Submodule.coe_inner _ _ _

/-- Independent accepted genuine symmetric-tensor Gram law is returned
to a SINGLE full permanent sum. No overlap polynomial is a primitive. -/
theorem symmetric_permanent (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g)=
      (1/(k.factorial:ℂ))*
        ∑ sigma : Equiv.Perm (Fin k),∏ i,inner ℂ (f (sigma i)) (g i) := by
  rw [sym_inner_pure]
  simp only [symTensor,inner_smul_left,sum_inner,complete_pure_inner,
    starRingEnd_apply]
  have hs : star (1/(k.factorial:ℂ))=1/(k.factorial:ℂ) := by
    simp only [Complex.star_def,map_div₀,map_one,map_natCast]
  rw [hs]

def modeOverlap (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (out input : Fin 2 → OneParticle)
    (a b : Fin 2) : ℂ := inner ℂ (out a) (U (input b))

/-- Actual matrix element, defined in the completed genuine Fock space;
the permanent is derived below. Initial/final pairs may be different. -/
def occupationCoefficient (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) (N : ℕ) : ℂ :=
  inner ℂ (blockFock out (N,N)) (secondQuantization U (blockFock input (N,N)))

theorem occupation_full_permanent (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) (N : ℕ) :
    occupationCoefficient U out input N=
      (1/((N.factorial:ℂ)^2))*
        ∑ sigma : Equiv.Perm (Fin (N+N)),∏ i,
          modeOverlap U out input (blockWord N N (sigma i)) (blockWord N N i) := by
  have hk : ((N+N).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N+N)
  have hn : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  unfold occupationCoefficient blockFock
  rw [second_quantization_word,fock_word_cross_inner]
  simp only [normalizedWord,inner_smul_left,inner_smul_right]
  have hs : star (normalization (blockWord N N):ℂ)=
      (normalization (blockWord N N):ℂ) := Complex.conj_ofReal _
  simp only [starRingEnd_apply]
  rw [hs,symmetric_permanent]
  have hf : (normalization (blockWord N N):ℂ)^2=
      ((N+N).factorial:ℂ)/((N.factorial:ℂ)^2) := by
    rw [normalization_sq,block_stabilizer]
    push_cast
    ring
  change (normalization (blockWord N N):ℂ)*
    ((normalization (blockWord N N):ℂ)*
      ((1/((N+N).factorial:ℂ))*_))=_
  rw [← mul_assoc,← pow_two,hf]
  unfold modeOverlap
  field_simp [hk,hn]
  all_goals ring

theorem occupation_coefficient_norm_le_one (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) (ho : Orthonormal ℂ out) (hi : Orthonormal ℂ input)
    (N : ℕ) : ‖occupationCoefficient U out input N‖ ≤ 1 := by
  have hno := (block_fock_orthonormal out ho).norm_eq_one (N,N)
  have hni := (block_fock_orthonormal input hi).norm_eq_one (N,N)
  calc
    _ ≤ ‖blockFock out (N,N)‖*‖secondQuantization U (blockFock input (N,N))‖ :=
      norm_inner_le_norm _ _
    _ = 1 := by rw [hno,(secondQuantization U).norm_map,hni,one_mul]

/-- Cross entries are K01*K10, NOT |K01|². This control works for
arbitrary different initial/final modes; no reciprocity is assumed. -/
theorem one_each_permanent (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) :
    occupationCoefficient U out input 1=
      modeOverlap U out input 0 0*modeOverlap U out input 1 1+
      modeOverlap U out input 0 1*modeOverlap U out input 1 0 := by
  rw [occupation_full_permanent]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2)))={1,Equiv.swap 0 1} := by decide
  have hne : (1:Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hb (i : Fin 2) : blockWord 1 1 i=i := by fin_cases i <;> rfl
  rw [hu,Finset.sum_pair hne]
  simp [hb,Fin.prod_univ_succ,Equiv.swap_apply_def]
  all_goals ring

theorem occupation_vacuum (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) : occupationCoefficient U out input 0=1 := by
  rw [occupation_full_permanent]
  simp

theorem zero_time_source_return (gamma : ℝ) (q : Fin 2 → OneParticle)
    (hq : Orthonormal ℂ q) (N : ℕ) :
    occupationCoefficient (freeUnitary gamma 0) q q N=1 := by
  unfold occupationCoefficient blockFock
  rw [second_quantization_word,free_unitary_zero]
  change inner ℂ (blockFock q (N,N)) (blockFock q (N,N))=1
  simpa using block_fock_inner q hq N N N N

theorem second_quantization_vacuum (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    secondQuantization U vacuum=vacuum := by
  rw [vacuum,second_quantization_word]
  simp only [map_zero]

/-- The actual source Eq14/15 normalized N/N state is the accepted
genuine Fock block; its sourceIsometry identification is reused. -/
theorem actual_source_free_occupation {R : ℝ} (A B C D : Source.Space)
    (hR : 0 < R) (hout : 2*R < dist A B) (hin : 2*R < dist C D)
    (gamma T : ℝ) (N : ℕ) :
    inner ℂ
      (sourceIsometry A B hR hout (ActualOccupationWickReturn.hket N N))
      (gravityOffW gamma T
        (sourceIsometry C D hR hin (ActualOccupationWickReturn.hket N N)))=
      (1/((N.factorial:ℂ)^2))*
        ∑ sigma : Equiv.Perm (Fin (N+N)),∏ i,
          modeOverlap (freeUnitary gamma T) (actualPair R A B) (actualPair R C D)
            (blockWord N N (sigma i)) (blockWord N N i) := by
  rw [source_isometry_hket,source_isometry_hket]
  exact occupation_full_permanent _ _ _ N

/-- No-antiparticle input remains vacuum in its independently quantized
factor; the accepted charged vacuum inclusion is an actual isometry. -/
theorem antiparticle_vacuum_readout (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (v w : SymmetricFock) :
    inner ℂ (antiparticleVacuumInclusion v) (antiparticleVacuumInclusion w)=inner ℂ v w ∧
      secondQuantization U vacuum=vacuum :=
  by
    constructor
    · have hv : antiparticleVacuumInclusion v=((v ⊗ₜ[ℂ] vacuum):ChargedFock) := rfl
      have hw : antiparticleVacuumInclusion w=((w ⊗ₜ[ℂ] vacuum):ChargedFock) := rfl
      rw [hv,hw]
      calc
        inner ℂ ((v ⊗ₜ[ℂ] vacuum):ChargedFock) ((w ⊗ₜ[ℂ] vacuum):ChargedFock) =
            inner ℂ (v ⊗ₜ[ℂ] vacuum) (w ⊗ₜ[ℂ] vacuum) :=
          UniformSpace.Completion.inner_coe (𝕜:=ℂ)
            (E:=SymmetricFock ⊗[ℂ] SymmetricFock) (v ⊗ₜ[ℂ] vacuum) (w ⊗ₜ[ℂ] vacuum)
        _ = inner ℂ v w*inner ℂ vacuum vacuum :=
          TensorProduct.inner_tmul (𝕜:=ℂ) v w vacuum vacuum
        _ = inner ℂ v w := by rw [vacuum_inner,mul_one]
    · exact second_quantization_vacuum U

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

abbrev Branch := Fin 2 × Fin 2
abbrev Spin := EuclideanSpace ℂ Branch
abbrev TaggedMatter := PiLp 2 (fun _ : Branch =>SymmetricFock)

def branchPair (R : ℝ) (A B : Fin 2 → Source.Space) (b : Branch) : Fin 2 → OneParticle :=
  actualPair R (A b.1) (B b.2)

/-- Spin tags are orthogonal. The matter in each tag is an ACTUAL source
N/N state; the original four equal spin amplitudes are1/2. -/
def preparedTagged (input : Branch → Fin 2 → OneParticle) (N : ℕ) : TaggedMatter :=
  WithLp.toLp 2 (fun b =>(1/2:ℂ) • blockFock (input b) (N,N))

def propagatedTagged (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) : TaggedMatter :=
  WithLp.toLp 2 (fun b =>secondQuantization U (preparedTagged input N b))

/-- Branch-matched successful return is a CONCRETE matter bra in each
spin tag. This is the source's declared conditional event, not an
assumption that free evolution stays inside the two-mode code. -/
def successfulSpin (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : Spin :=
  WithLp.toLp 2 (fun b =>inner ℂ (blockFock (out b) (N,N)) (propagatedTagged U input N b))

def branchCoefficient (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) (b : Branch) : ℂ :=
  occupationCoefficient U (out b) (input b) N

theorem successful_spin_apply (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) (b : Branch) :
    successfulSpin U out input N b=branchCoefficient U out input N b/2 := by
  simp only [successfulSpin,propagatedTagged,preparedTagged,PiLp.toLp_apply,
    map_smul,inner_smul_right,branchCoefficient,occupationCoefficient]
  ring

theorem prepared_tagged_normalized (input : Branch → Fin 2 → OneParticle)
    (hi : ∀ b,Orthonormal ℂ (input b)) (N : ℕ) : ‖preparedTagged input N‖^2=1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hn (b : Branch) : ‖blockFock (input b) (N,N)‖=1 :=
    (block_fock_orthonormal _ (hi b)).norm_eq_one _
  norm_num [preparedTagged,norm_smul,hn,Fintype.card_prod]

theorem propagated_tagged_normalized (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (hi : ∀ b,Orthonormal ℂ (input b)) (N : ℕ) :
    ‖propagatedTagged U input N‖^2=1 := by
  have he : ‖propagatedTagged U input N‖^2=‖preparedTagged input N‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp only [propagatedTagged,PiLp.toLp_apply,LinearIsometryEquiv.norm_map]
  rw [he,prepared_tagged_normalized input hi N]

def coefficientNorm (C : Branch → ℂ) : ℝ := ∑ b,‖C b‖^2
def coefficientDet (C : Branch → ℂ) : ℂ := C (0,0)*C (1,1)-C (0,1)*C (1,0)
def spinDet (v : Spin) : ℂ := v (0,0)*v (1,1)-v (0,1)*v (1,0)

theorem coefficient_norm_four (C : Branch → ℂ) : coefficientNorm C=
    ‖C (0,0)‖^2+‖C (0,1)‖^2+‖C (1,0)‖^2+‖C (1,1)‖^2 := by
  simp [coefficientNorm,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem successful_spin_norm (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    ‖successfulSpin U out input N‖^2=coefficientNorm (branchCoefficient U out input N)/4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [successful_spin_apply,norm_div,Complex.norm_ofNat]
  unfold coefficientNorm
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Born probability of the specified successful matter return. -/
def successProbability (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : ℝ :=
  ‖successfulSpin U out input N‖^2

theorem actual_success_probability (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    successProbability U out input N=coefficientNorm (branchCoefficient U out input N)/4 :=
  successful_spin_norm U out input N

theorem actual_success_bounds (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle)
    (ho : ∀ b,Orthonormal ℂ (out b)) (hi : ∀ b,Orthonormal ℂ (input b)) (N : ℕ) :
    0 ≤ successProbability U out input N ∧ successProbability U out input N ≤ 1 := by
  constructor
  · exact sq_nonneg _
  · rw [actual_success_probability]
    have hc : coefficientNorm (branchCoefficient U out input N) ≤ 4 := by
      calc
        _ ≤ ∑ b : Branch,(1:ℝ) := by
          apply Finset.sum_le_sum
          intro b hb
          have h := occupation_coefficient_norm_le_one U (out b) (input b) (ho b) (hi b) N
          dsimp [branchCoefficient]
          nlinarith [norm_nonneg (occupationCoefficient U (out b) (input b) N)]
        _ = 4 := by norm_num
    linarith

theorem determinant_norm_budget (C : Branch → ℂ) : 2*‖coefficientDet C‖ ≤ coefficientNorm C := by
  have ht : ‖coefficientDet C‖ ≤ ‖C (0,0)‖*‖C (1,1)‖+‖C (0,1)‖*‖C (1,0)‖ := by
    simpa only [coefficientDet,norm_mul] using norm_sub_le
      (C (0,0)*C (1,1)) (C (0,1)*C (1,0))
  rw [coefficient_norm_four]
  nlinarith [sq_nonneg (‖C (0,0)‖-‖C (1,1)‖),sq_nonneg (‖C (0,1)‖-‖C (1,0)‖)]

def conditionalSpin (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : Spin :=
  ((1/‖successfulSpin U out input N‖:ℝ):ℂ) • successfulSpin U out input N

theorem conditional_spin_normalized (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) : ‖conditionalSpin U out input N‖=1 := by
  have hn : ‖successfulSpin U out input N‖ ≠ 0 := by
    intro hz
    simp [successProbability,hz] at hp
  rw [conditionalSpin,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ 1/‖successfulSpin U out input N‖)]
  exact div_mul_cancel₀ 1 hn

theorem conditional_spin_determinant (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) :
    spinDet (conditionalSpin U out input N)=
      coefficientDet (branchCoefficient U out input N)/
        (coefficientNorm (branchCoefficient U out input N):ℂ) := by
  have hn : ‖successfulSpin U out input N‖ ≠ 0 := by
    intro hz
    simp [successProbability,hz] at hp
  have hs := successful_spin_norm U out input N
  have hC : (coefficientNorm (branchCoefficient U out input N):ℂ)=
      4*(‖successfulSpin U out input N‖:ℂ)^2 := by
    have hr : coefficientNorm (branchCoefficient U out input N)=
        4*‖successfulSpin U out input N‖^2 := by linarith
    exact_mod_cast hr
  rw [hC]
  simp only [spinDet,conditionalSpin,PiLp.smul_apply,smul_eq_mul,successful_spin_apply,
    coefficientDet,Complex.ofReal_div,Complex.ofReal_one]
  have hnC : (‖successfulSpin U out input N‖:ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [hnC]
  ring

/-- Pure two-spin determinant readout, at the actual successful normalized
amplitude vector. No detector/unconditional negativity is asserted. -/
def conditionalDeterminantReadout (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ) : ℝ :=
  ‖spinDet (conditionalSpin U out input N)‖

theorem actual_conditional_readout (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U out input N) :
    conditionalDeterminantReadout U out input N=
      ‖coefficientDet (branchCoefficient U out input N)‖/
        coefficientNorm (branchCoefficient U out input N) := by
  rw [conditionalDeterminantReadout,conditional_spin_determinant U out input N hp,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.sum_nonneg fun b _ =>sq_nonneg _

theorem nonzero_det_has_success (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hd : coefficientDet (branchCoefficient U out input N) ≠ 0) :
    0 < successProbability U out input N := by
  rw [actual_success_probability]
  have hb := determinant_norm_budget (branchCoefficient U out input N)
  have hn := norm_pos_iff.mpr hd
  linarith

theorem vacuum_readout (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Branch → Fin 2 → OneParticle) :
    successProbability U out input 0=1 ∧ conditionalDeterminantReadout U out input 0=0 := by
  have hc : branchCoefficient U out input 0=fun _ =>(1:ℂ) := by
    funext b
    exact occupation_vacuum U _ _
  have hp : successProbability U out input 0=1 := by
    rw [actual_success_probability,hc]
    norm_num [coefficientNorm]
  refine ⟨hp,?_⟩
  rw [actual_conditional_readout U out input 0 (by rw [hp]; norm_num),hc]
  simp [coefficientDet,coefficientNorm]

/-- Original actual four branch source return. A/B arrays may be the
source centers0,Delta and Delta+d,2Delta+d; initial/final arrays may be
different. No radial/translation identity or cross conjugation is assumed. -/
theorem actual_gravity_off_four_amplitudes {R : ℝ}
    (Ao Bo Ai Bi : Fin 2 → Source.Space) (hR : 0 < R)
    (ho : ∀ b : Branch,2*R < dist (Ao b.1) (Bo b.2))
    (hi : ∀ b : Branch,2*R < dist (Ai b.1) (Bi b.2))
    (gamma T : ℝ) (N : ℕ) :
    (∀ b,branchCoefficient (freeUnitary gamma T) (branchPair R Ao Bo) (branchPair R Ai Bi) N b=
      (1/((N.factorial:ℂ)^2))*
        ∑ sigma : Equiv.Perm (Fin (N+N)),∏ i,
          modeOverlap (freeUnitary gamma T) (branchPair R Ao Bo b) (branchPair R Ai Bi b)
            (blockWord N N (sigma i)) (blockWord N N i)) ∧
    (0 ≤ successProbability (freeUnitary gamma T) (branchPair R Ao Bo) (branchPair R Ai Bi) N ∧
      successProbability (freeUnitary gamma T) (branchPair R Ao Bo) (branchPair R Ai Bi) N ≤ 1) := by
  constructor
  · intro b
    exact occupation_full_permanent _ _ _ N
  · exact actual_success_bounds _ _ _
      (fun b =>actual_pair_orthonormal _ _ hR (ho b))
      (fun b =>actual_pair_orthonormal _ _ hR (hi b)) N

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping
open SixBirdsQGGR.Literature.SourceModeFockIsometry

abbrev ColorWord (N : ℕ) := Fin (N+N) → Fin 2
abbrev ExchangeSubsets (N : ℕ) := Finset (Fin N) × Finset (Fin N)

def exchangeColor (N : ℕ) (S T : Finset (Fin N)) : ColorWord N := fun i =>
  match finSumFinEquiv.symm i with
  | .inl j => if j ∈ S then 1 else 0
  | .inr j => if j ∈ T then 0 else 1

def exchangesOfWord (N : ℕ) (b : ColorWord N) : ExchangeSubsets N :=
  (Finset.univ.filter (fun j =>b (finSumFinEquiv (.inl j))=1),
    Finset.univ.filter (fun j =>b (finSumFinEquiv (.inr j))=0))

private theorem exchange_inl (N : ℕ) (S T : Finset (Fin N)) (j : Fin N) :
    exchangeColor N S T (finSumFinEquiv (Sum.inl j))=(if j ∈ S then 1 else 0) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)) with
    | Sum.inl a =>if a ∈ S then (1:Fin 2) else 0
    | Sum.inr a =>if a ∈ T then (0:Fin 2) else 1)=_
  rw [Equiv.symm_apply_apply]

private theorem exchange_inr (N : ℕ) (S T : Finset (Fin N)) (j : Fin N) :
    exchangeColor N S T (finSumFinEquiv (Sum.inr j))=(if j ∈ T then 0 else 1) := by
  change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)) with
    | Sum.inl a =>if a ∈ S then (1:Fin 2) else 0
    | Sum.inr a =>if a ∈ T then (0:Fin 2) else 1)=_
  rw [Equiv.symm_apply_apply]

private theorem block_inl (N : ℕ) (j : Fin N) :
    blockWord N N (finSumFinEquiv (Sum.inl j))=0 := by
  change blockColor N N (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))=0
  rw [Equiv.symm_apply_apply]
  all_goals rfl

private theorem block_inr (N : ℕ) (j : Fin N) :
    blockWord N N (finSumFinEquiv (Sum.inr j))=1 := by
  change blockColor N N (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))=1
  rw [Equiv.symm_apply_apply]
  all_goals rfl

/-- An ACTUAL invertible encoding of the two exchanged subsets. No
permutation count, cardinality or target sum is a field or a premise. -/
def exchangeSubsetEquiv (N : ℕ) : ColorWord N ≃ ExchangeSubsets N where
  toFun := exchangesOfWord N
  invFun p := exchangeColor N p.1 p.2
  left_inv b := by
    funext i
    obtain ⟨p,rfl⟩ := (finSumFinEquiv (m:=N) (n:=N)).surjective i
    cases p with
    | inl j =>
      change exchangeColor N (exchangesOfWord N b).1 (exchangesOfWord N b).2
        (finSumFinEquiv (Sum.inl j))=b (finSumFinEquiv (Sum.inl j))
      rw [exchange_inl]
      simp only [exchangesOfWord,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs with h <;> omega
    | inr j =>
      change exchangeColor N (exchangesOfWord N b).1 (exchangesOfWord N b).2
        (finSumFinEquiv (Sum.inr j))=b (finSumFinEquiv (Sum.inr j))
      rw [exchange_inr]
      simp only [exchangesOfWord,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs with h <;> omega
  right_inv p := by
    rcases p with ⟨S,T⟩
    apply Prod.ext
    · apply Finset.ext
      intro j
      simp only [exchangesOfWord,Finset.mem_filter,Finset.mem_univ,true_and,exchange_inl]
      by_cases h : j ∈ S <;> simp [h]
    · apply Finset.ext
      intro j
      simp only [exchangesOfWord,Finset.mem_filter,Finset.mem_univ,true_and,exchange_inr]
      by_cases h : j ∈ T <;> simp [h]

lemma sum_membership (N : ℕ) (S : Finset (Fin N)) :
    (∑ j : Fin N,if j ∈ S then (1:ℕ) else 0)=S.card := by
  simp [Finset.sum_boole]

lemma sum_nonmembership (N : ℕ) (S : Finset (Fin N)) :
    (∑ j : Fin N,if j ∉ S then (1:ℕ) else 0)=N-S.card := by
  have he : Finset.univ.filter (fun j : Fin N =>j ∉ S)=Sᶜ := by ext j; simp
  rw [Finset.sum_boole,he,Finset.card_compl,Fintype.card_fin]
  norm_cast

theorem exchange_count_zero (N : ℕ) (S T : Finset (Fin N)) :
    colorCount (exchangeColor N S T) 0=N-S.card+T.card := by
  unfold colorCount
  calc
    _ = ∑ p : Fin N ⊕ Fin N,
        if exchangeColor N S T (finSumFinEquiv p)=0 then 1 else 0 :=
      (Fintype.sum_equiv finSumFinEquiv _ _ (fun _ =>rfl)).symm
    _ = (∑ j : Fin N,if j ∉ S then 1 else 0)+
        (∑ j : Fin N,if j ∈ T then 1 else 0) := by
      rw [Fintype.sum_sum_type]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj
      · rw [exchange_inl]
        by_cases h : j ∈ S <;> simp [h]
      · rw [exchange_inr]
        by_cases h : j ∈ T <;> simp [h]
    _ = _ := by rw [sum_nonmembership,sum_membership]

theorem exchange_count_one (N : ℕ) (S T : Finset (Fin N)) :
    colorCount (exchangeColor N S T) 1=S.card+(N-T.card) := by
  unfold colorCount
  calc
    _ = ∑ p : Fin N ⊕ Fin N,
        if exchangeColor N S T (finSumFinEquiv p)=1 then 1 else 0 :=
      (Fintype.sum_equiv finSumFinEquiv _ _ (fun _ =>rfl)).symm
    _ = (∑ j : Fin N,if j ∈ S then 1 else 0)+
        (∑ j : Fin N,if j ∉ T then 1 else 0) := by
      rw [Fintype.sum_sum_type]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj
      · rw [exchange_inl]
        by_cases h : j ∈ S <;> simp [h]
      · rw [exchange_inr]
        by_cases h : j ∈ T <;> simp [h]
    _ = _ := by rw [sum_membership,sum_nonmembership]

def Balanced (N : ℕ) (b : ColorWord N) : Prop :=
  colorCount b 0=N ∧ colorCount b 1=N

instance balancedDecidable (N : ℕ) (b : ColorWord N) : Decidable (Balanced N b) :=
  inferInstanceAs (Decidable (colorCount b 0=N ∧ colorCount b 1=N))

theorem balanced_exchange_iff (N : ℕ) (S T : Finset (Fin N)) :
    Balanced N (exchangeColor N S T) ↔ S.card=T.card := by
  have hs : S.card ≤ N := by simpa using Finset.card_le_univ S
  have ht : T.card ≤ N := by simpa using Finset.card_le_univ T
  rw [Balanced,exchange_count_zero,exchange_count_one]
  omega

def wordWeight (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) (b : ColorWord N) : ℂ :=
  ∏ i, K (b i) (blockWord N N i)

lemma product_subset_ite (N : ℕ) (S : Finset (Fin N)) (x y : ℂ) :
    (∏ j : Fin N,if j ∈ S then x else y)=x^S.card*y^(N-S.card) := by
  have he : Finset.univ.filter (fun j : Fin N =>j ∉ S)=Sᶜ := by ext j; simp
  rw [Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,
    he,Finset.card_compl,Fintype.card_fin]

/-- The monomial at each grade is DERIVED from the actual block-word
product, retaining the transpose cross product K01*K10. -/
theorem exchange_word_weight (N : ℕ) (K : Fin 2 → Fin 2 → ℂ)
    (S T : Finset (Fin N)) :
    wordWeight N K (exchangeColor N S T)=
      K 1 0^S.card*K 0 0^(N-S.card)*K 0 1^T.card*K 1 1^(N-T.card) := by
  unfold wordWeight
  calc
    _ = ∏ p : Fin N ⊕ Fin N,
        K (exchangeColor N S T (finSumFinEquiv p)) (blockWord N N (finSumFinEquiv p)) :=
      (Fintype.prod_equiv finSumFinEquiv _ _ (fun _ =>rfl)).symm
    _ = (∏ j : Fin N,if j ∈ S then K 1 0 else K 0 0)*
        (∏ j : Fin N,if j ∈ T then K 0 1 else K 1 1) := by
      rw [Fintype.prod_sum_type]
      congr 1 <;> apply Finset.prod_congr rfl <;> intro j hj
      · rw [exchange_inl,block_inl]
        by_cases h : j ∈ S <;> simp [h]
      · rw [exchange_inr,block_inr]
        by_cases h : j ∈ T <;> simp [h]
    _ = _ := by rw [product_subset_ite,product_subset_ite]; ring

def gradeMonomial (N r : ℕ) (K : Fin 2 → Fin 2 → ℂ) : ℂ :=
  (K 0 0*K 1 1)^(N-r)*(K 0 1*K 1 0)^r

theorem balanced_grade_monomial (N : ℕ) (K : Fin 2 → Fin 2 → ℂ)
    (S T : Finset (Fin N)) (h : S.card=T.card) :
    wordWeight N K (exchangeColor N S T)=gradeMonomial N S.card K := by
  rw [exchange_word_weight]
  rw [← h]
  simp only [gradeMonomial,mul_pow]
  ring

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping
open SixBirdsQGGR.Literature.SourceModeFockIsometry

def permColor (N : ℕ) (sigma : Equiv.Perm (Fin (N+N))) : ColorWord N :=
  fun i =>blockWord N N (sigma i)

theorem permutation_color_balanced (N : ℕ) (sigma : Equiv.Perm (Fin (N+N))) :
    Balanced N (permColor N sigma) := by
  constructor
  · change colorCount (fun i =>blockWord N N (sigma i)) 0=N
    rw [color_count_permuted,block_count_zero]
  · change colorCount (fun i =>blockWord N N (sigma i)) 1=N
    rw [color_count_permuted,block_count_one]

/-- Applicability of the ACCEPTED actual word-fiber bijection: every
balanced binary word has exactly the source block counts in BOTH colors. -/
theorem balanced_block_counts (N : ℕ) (b : ColorWord N) (h : Balanced N b) :
    ∀ r,colorCount (blockWord N N) r=colorCount b r := by
  intro r
  fin_cases r
  · change colorCount (blockWord N N) 0=colorCount b 0
    rw [block_count_zero,h.1]
  · change colorCount (blockWord N N) 1=colorCount b 1
    rw [block_count_one,h.2]

def representativePermutation (N : ℕ) (b : ColorWord N) (h : Balanced N b) :
    Equiv.Perm (Fin (N+N)) :=
  wordPerm (blockWord N N) b (balanced_block_counts N b h)

theorem representative_permutation_color (N : ℕ) (b : ColorWord N) (h : Balanced N b) :
    permColor N (representativePermutation N b h)=b := by
  funext i
  exact word_perm_map _ _ _ i

/-- The fiber cardinality is independently earned from the accepted
matchingStabilizerEquiv, not supplied as a premise. Its two N! factors
are the independent bijections onto the two labeled output blocks. -/
theorem balanced_permutation_fiber_count (N : ℕ) (b : ColorWord N) (h : Balanced N b) :
    (∑ sigma : Equiv.Perm (Fin (N+N)),if permColor N sigma=b then (1:ℂ) else 0)=
      (N.factorial:ℂ)^2 := by
  have hc := matching_row_count (blockWord N N) (representativePermutation N b h)
  have he := representative_permutation_color N b h
  change (∑ sigma : Equiv.Perm (Fin (N+N)),
    if permColor N (representativePermutation N b h)=permColor N sigma then (1:ℂ) else 0)=_ at hc
  rw [he,block_stabilizer] at hc
  simpa only [eq_comm,Nat.cast_mul,pow_two] using hc

theorem unbalanced_permutation_fiber_empty (N : ℕ) (b : ColorWord N)
    (h : ¬Balanced N b) (sigma : Equiv.Perm (Fin (N+N))) : permColor N sigma ≠ b := by
  intro he
  exact h (he ▸ permutation_color_balanced N sigma)

theorem permutation_fiber_weight (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) (b : ColorWord N) :
    (∑ sigma : Equiv.Perm (Fin (N+N)),
      if permColor N sigma=b then wordWeight N K b else 0)=
      if Balanced N b then (N.factorial:ℂ)^2*wordWeight N K b else 0 := by
  classical
  by_cases hb : Balanced N b
  · rw [if_pos hb]
    calc
      _ = (∑ sigma : Equiv.Perm (Fin (N+N)),
          if permColor N sigma=b then (1:ℂ) else 0)*wordWeight N K b := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro sigma hs
        by_cases he : permColor N sigma=b <;> simp [he]
      _ = _ := by rw [balanced_permutation_fiber_count N b hb]
  · simp only [if_neg hb]
    apply Finset.sum_eq_zero
    intro sigma hs
    exact if_neg (unbalanced_permutation_fiber_empty N b hb sigma)

def blockPermanent (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑ sigma : Equiv.Perm (Fin (N+N)),∏ i,
    K (blockWord N N (sigma i)) (blockWord N N i)

def balancedWordSum (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑ b : ColorWord N,if Balanced N b then wordWeight N K b else 0

/-- Exact orbit/fiber sum return. All (2N)! permutations are present;
unbalanced assignments have empty fibers, balanced assignments have
the earned N!² fiber, and no target sum has been assumed. -/
theorem block_permanent_balanced_sum (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) :
    blockPermanent N K=(N.factorial:ℂ)^2*balancedWordSum N K := by
  classical
  calc
    _ = ∑ sigma : Equiv.Perm (Fin (N+N)),∑ b : ColorWord N,
        if permColor N sigma=b then wordWeight N K b else 0 := by
      simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,blockPermanent,wordWeight,permColor]
    _ = ∑ b : ColorWord N,∑ sigma : Equiv.Perm (Fin (N+N)),
        if permColor N sigma=b then wordWeight N K b else 0 := Finset.sum_comm
    _ = ∑ b : ColorWord N,
        if Balanced N b then (N.factorial:ℂ)^2*wordWeight N K b else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      exact permutation_fiber_weight N K b
    _ = _ := by
      unfold balancedWordSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h : Balanced N b <;> simp [h]

/-- Actual invertible exchange-subset encoding is used in the sum.
Balance becomes equality of subset sizes; grade weight is derived. -/
theorem balanced_sum_exchange_subsets (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) :
    balancedWordSum N K=
      ∑ S : Finset (Fin N),∑ T : Finset (Fin N),
        if S.card=T.card then gradeMonomial N S.card K else 0 := by
  classical
  unfold balancedWordSum
  rw [← (exchangeSubsetEquiv N).symm.sum_comp
    (fun b =>if Balanced N b then wordWeight N K b else 0)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  change (if Balanced N (exchangeColor N S T) then
    wordWeight N K (exchangeColor N S T) else 0)=_
  by_cases h : S.card=T.card
  · have hb : Balanced N (exchangeColor N S T) := (balanced_exchange_iff N S T).mpr h
    rw [if_pos hb,if_pos h,balanced_grade_monomial N K S T h]
  · have hb : ¬Balanced N (exchangeColor N S T) := by
      intro hb
      exact h ((balanced_exchange_iff N S T).mp hb)
    rw [if_neg hb,if_neg h]

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn

/-- Actual finite subset count imported at its exact independent scope.
No permutation or GROUP equality appears in this law or its inputs. -/
theorem subset_grade_sum (N r : ℕ) (z : ℂ) :
    (∑ S : Finset (Fin N),if S.card=r then z else 0)=(Nat.choose N r:ℂ)*z := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,Finset.univ_filter_card_eq,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Partition the actual finite pair-of-subsets carrier by its DERIVED
exchange grade. Each side supplies choose(N,r), giving its square. -/
theorem equal_subset_grade_sum (N : ℕ) (f : ℕ → ℂ) :
    (∑ S : Finset (Fin N),∑ T : Finset (Fin N),
      if S.card=T.card then f S.card else 0)=
      ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*f r := by
  classical
  have hmap : ∀ S ∈ (Finset.univ:Finset (Finset (Fin N))),
      S.card ∈ Finset.range (N+1) := by
    intro S hS
    have hS' : S.card ≤ N := by simpa using Finset.card_le_univ S
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=Finset.univ) (t:=Finset.range (N+1)) (g:=fun S : Finset (Fin N) =>S.card) hmap]
  apply Finset.sum_congr rfl
  intro r hr
  calc
    (∑ S ∈ (Finset.univ:Finset (Finset (Fin N))).filter (fun S =>S.card=r),
      ∑ T : Finset (Fin N),if S.card=T.card then f S.card else 0)=
      ∑ S ∈ (Finset.univ:Finset (Finset (Fin N))).filter (fun S =>S.card=r),
        (Nat.choose N r:ℂ)*f r := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_filter.mp hS).2]
      simpa only [eq_comm] using subset_grade_sum N r (f r)
    _ = (Nat.choose N r:ℂ)^2*f r := by
      simp only [Finset.sum_const,Finset.univ_filter_card_eq,Finset.card_powersetCard,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

def binomialCoefficient (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*
    (K 0 0*K 1 1)^(N-r)*(K 0 1*K 1 0)^r

/-- GROUP. All N, arbitrary complex2x2 matrix, actual original blockWord
permanent, source factorials retained. The two cross entries keep their
transpose orientation; no conjugation, symmetry or target premise. -/
theorem permanent_binomial_GROUP (N : ℕ) (K : Fin 2 → Fin 2 → ℂ) :
    (1/((N.factorial:ℂ)^2))*
      (∑ sigma : Equiv.Perm (Fin (N+N)),∏ i,
        K (blockWord N N (sigma i)) (blockWord N N i))=
      ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*
        (K 0 0*K 1 1)^(N-r)*(K 0 1*K 1 0)^r := by
  have hn : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  change (1/((N.factorial:ℂ)^2))*blockPermanent N K=_
  rw [block_permanent_balanced_sum,balanced_sum_exchange_subsets,
    equal_subset_grade_sum N (fun r =>gradeMonomial N r K)]
  have he : (∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*gradeMonomial N r K)=
      ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*
        (K 0 0*K 1 1)^(N-r)*(K 0 1*K 1 0)^r := by
    apply Finset.sum_congr rfl
    intro r hr
    unfold gradeMonomial
    ring
  rw [he]
  field_simp [hn]

theorem grouped_N_zero (K : Fin 2 → Fin 2 → ℂ) : binomialCoefficient 0 K=1 := by
  simp [binomialCoefficient]

theorem grouped_N_one (K : Fin 2 → Fin 2 → ℂ) :
    binomialCoefficient 1 K=K 0 0*K 1 1+K 0 1*K 1 0 := by
  simp [binomialCoefficient,Finset.sum_range_succ]

/-- P6227 polynomial shape is an algebraic SPECIALIZATION, not an
assumed radial identity for actual free source kernels. -/
theorem equal_entry_polynomial (N : ℕ) (a u : ℂ) :
    binomialCoefficient N (fun i j =>if i=j then a else u)=
      ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*a^(2*(N-r))*u^(2*r) := by
  unfold binomialCoefficient
  apply Finset.sum_congr rfl
  intro r hr
  simp only [ite_true,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,ite_false]
  rw [← pow_two a,← pow_two u,pow_mul,pow_mul]

/-- Direct original application: P6267's independently defined genuine
Fock matrix element, not a coefficient defined as the desired polynomial. -/
theorem occupation_grouped_binomial (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) (N : ℕ) :
    occupationCoefficient U out input N=
      ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*
        (modeOverlap U out input 0 0*modeOverlap U out input 1 1)^(N-r)*
        (modeOverlap U out input 0 1*modeOverlap U out input 1 0)^r := by
  rw [occupation_full_permanent]
  exact permanent_binomial_GROUP N (modeOverlap U out input)

/-- Exact actual arbitrary-N normalized SOURCE-Fock return under literal
gravity-off W=U0-dagger, using the previously constructed free unitary.
Initial/final source pairs need not coincide; no radial symmetry assumed. -/
theorem actual_source_free_grouped_binomial {R : ℝ} (A B C D : Source.Space)
    (hR : 0 < R) (hout : 2*R < dist A B) (hin : 2*R < dist C D)
    (gamma T : ℝ) (N : ℕ) :
    inner ℂ
      (sourceIsometry A B hR hout (ActualOccupationWickReturn.hket N N))
      (gravityOffW gamma T
        (sourceIsometry C D hR hin (ActualOccupationWickReturn.hket N N)))=
      ∑ r ∈ Finset.range (N+1),(Nat.choose N r:ℂ)^2*
        (modeOverlap (freeUnitary gamma T) (actualPair R A B) (actualPair R C D) 0 0*
          modeOverlap (freeUnitary gamma T) (actualPair R A B) (actualPair R C D) 1 1)^(N-r)*
        (modeOverlap (freeUnitary gamma T) (actualPair R A B) (actualPair R C D) 0 1*
          modeOverlap (freeUnitary gamma T) (actualPair R A B) (actualPair R C D) 1 0)^r := by
  rw [actual_source_free_occupation A B C D hR hout hin gamma T N]
  exact permanent_binomial_GROUP N _

end SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping
end
