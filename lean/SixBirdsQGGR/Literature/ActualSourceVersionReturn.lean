import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualSourceOperationReturn

/-! Exact source-version return.  The cached AH Eq19 uses U0-dagger UI;
the locally pinned v3 Eq19 uses U0 UI.  These source artifacts are distinct.
At gravity off their SAME diagonal N/N return amplitudes are conjugate.
No interacting-picture conversion or conditional detector completion follows.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Complex
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace SixBirdsQGGR.Literature.ActualSourceVersionReturn
open SourceModeFockIsometry ActualFreeOccupationReturn ActualFreePhysicalScaling
open FiniteTimeScalarAdapter ActualFreeSourceSymmetry ActualFreeReadoutWitness
open ActualSourceOperationReturn.PureNegativity ActualFreeReadoutWitness.Consumer

/-- Inverse dynamics on every source word; no preparation-image invariance. -/
theorem inverse_source_word (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (q : Fin 2 → OneParticle) (k : ℕ) (a : Fin k → Fin 2) :
    secondQuantization U.symm (fockWord q k a)=
      (secondQuantization U).symm (fockWord q k a) := by
  rw [second_quantization_word,inverse_second_quantization_word]

/-- General bra/ket swap; the diagonal version needs no reality premise. -/
theorem occupation_inverse (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (out input : Fin 2 → OneParticle) (N : ℕ) :
    occupationCoefficient U.symm out input N=
      conj (occupationCoefficient U input out N) := by
  change inner ℂ (blockFock out (N,N))
      (secondQuantization U.symm (blockFock input (N,N)))=_
  rw [show secondQuantization U.symm (blockFock input (N,N))=
      (secondQuantization U).symm (blockFock input (N,N)) from
        inverse_source_word U input (N+N) (blockWord N N)]
  rw [← LinearIsometryEquiv.inner_map_eq_flip]
  exact (inner_conj_symm _ _).symm

theorem branch_inverse (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) (b : Branch) :
    branchCoefficient U.symm input input N b=conj (branchCoefficient U input input N b) :=
  occupation_inverse U (input b) (input b) N

theorem successful_inverse_apply (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) (b : Branch) :
    successfulSpin U.symm input input N b=conj (successfulSpin U input input N b) := by
  rw [successful_spin_apply,successful_spin_apply,branch_inverse]
  simp only [map_div₀,map_ofNat]

theorem successful_inverse_norm (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    ‖successfulSpin U.symm input input N‖=‖successfulSpin U input input N‖ := by
  have h : ‖successfulSpin U.symm input input N‖^2=
      ‖successfulSpin U input input N‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq,successful_inverse_apply,Complex.norm_conj]
  nlinarith [norm_nonneg (successfulSpin U.symm input input N),
    norm_nonneg (successfulSpin U input input N)]

theorem success_inverse (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    successProbability U.symm input input N=successProbability U input input N := by
  change ‖successfulSpin U.symm input input N‖^2=‖successfulSpin U input input N‖^2
  rw [successful_inverse_norm]

/-- Includes the original definition's zero-success convention. -/
theorem conditional_inverse_apply (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) (b : Branch) :
    conditionalSpin U.symm input input N b=conj (conditionalSpin U input input N b) := by
  change ((1/‖successfulSpin U.symm input input N‖:ℝ):ℂ)*
      successfulSpin U.symm input input N b=
    conj (((1/‖successfulSpin U input input N‖:ℝ):ℂ)*successfulSpin U input input N b)
  rw [successful_inverse_norm,successful_inverse_apply,map_mul,Complex.conj_ofReal]

theorem conditional_inverse_det (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    spinDet (conditionalSpin U.symm input input N)=
      conj (spinDet (conditionalSpin U input input N)) := by
  change conditionalSpin U.symm input input N (0,0)*conditionalSpin U.symm input input N (1,1)-
      conditionalSpin U.symm input input N (0,1)*conditionalSpin U.symm input input N (1,0)=_
  simp only [conditional_inverse_apply,spinDet,map_sub,map_mul]

theorem readout_inverse (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ) :
    conditionalDeterminantReadout U.symm input input N=
      conditionalDeterminantReadout U input input N := by
  change ‖spinDet (conditionalSpin U.symm input input N)‖=‖spinDet (conditionalSpin U input input N)‖
  rw [conditional_inverse_det,Complex.norm_conj]

theorem native_negativity_inverse (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (N : ℕ)
    (hp : 0 < successProbability U input input N) :
    conditionalNegativity U.symm input input N=conditionalNegativity U input input N := by
  have hp' : 0 < successProbability U.symm input input N := by rw [success_inverse]; exact hp
  rw [actual_conditional_negativity _ _ _ _ hp',actual_conditional_negativity _ _ _ _ hp,
    readout_inverse]

/-- The literal local-v3 free factor, on the ACTUAL whole source word. -/
theorem local_v3_free_word (gamma T : ℝ) (input : Fin 2 → OneParticle) (N : ℕ) :
    freeForward gamma T (blockFock input (N,N))=
      secondQuantization (freeUnitary gamma (-T)) (blockFock input (N,N)) := by
  change freeForward gamma T (fockWord input (N+N) (blockWord N N))=
    secondQuantization (freeUnitary gamma (-T)) (fockWord input (N+N) (blockWord N N))
  rw [free_forward_source_word,second_quantization_word]

theorem local_v3_free_coefficient (gamma T : ℝ) (input : Fin 2 → OneParticle) (N : ℕ) :
    inner ℂ (blockFock input (N,N)) (freeForward gamma T (blockFock input (N,N)))=
      conj (occupationCoefficient (freeUnitary gamma T) input input N) := by
  rw [local_v3_free_word]
  change occupationCoefficient (freeUnitary gamma (-T)) input input N=_
  rw [← free_unitary_symm]
  exact occupation_inverse _ _ _ _

/-- SAME original time and mass quantifiers, now for the negative spectral
phase in local v3.  The physical time theta/m is POSITIVE; only the sign in
the already defined positive-phase freeUnitary is changed. -/
theorem local_v3_positive_timelike_negativity_all_mass (N : ℕ) (hN : 1≤N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1)≤K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6),0 < ‖actualDet (K^4) (K^6) (K^5) N theta‖ ∧
      (∀ t ∈ Icc (3*K^6) (4*K^6),
        ‖actualDet (K^4) (K^6) (K^5) N t‖≤‖actualDet (K^4) (K^6) (K^5) N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
        conditionalNegativity (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        conditionalDeterminantReadout (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        successProbability (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=p ∧
        ‖conditionalSpin (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
        (∀ branch,Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
        (∀ i j : Fin 4,i≠j → 2*(K^4/m)<
          dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
            (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
        (∀ i j : Fin 4,∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y < theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 := by
  obtain ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,hall⟩ :=
    actual_positive_timelike_negativity_all_mass N hN hK
  refine ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,?_⟩
  intro m hm
  obtain ⟨hr,hd,hprob,hnorm,horth,hsep,htime,hradius,hratio⟩ := hall m hm
  have hsuccess : 0 < successProbability (freeUnitary m (theta/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N := by rw [hprob]; exact hp
  have hsuccess' : 0 < successProbability (freeUnitary m (-(theta/m)))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
      (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N := by
    rw [← free_unitary_symm,success_inverse,hprob]
    exact hp
  refine ⟨?_,?_,?_,conditional_spin_normalized _ _ _ _ hsuccess',
    horth,hsep,htime,hradius,hratio⟩
  · rw [← free_unitary_symm,native_negativity_inverse _ _ _ hsuccess,hr]
  · rw [← free_unitary_symm,readout_inverse,hd]
  · rw [← free_unitary_symm,success_inverse,hprob]

end SixBirdsQGGR.Literature.ActualSourceVersionReturn
end

/-! The local-v3 Appendix B.4 measurement follows the freely evolved modes.
This is a different protocol from the fixed original bra in main Eq19. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Complex
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace SixBirdsQGGR.Literature.ActualSourceVersionReturn
open SourceModeFockIsometry ActualFreeOccupationReturn ActualFreePhysicalScaling
open FiniteTimeScalarAdapter ActualFreeSourceSymmetry ActualFreeReadoutWitness
open ActualSourceOperationReturn.PureNegativity ActualFreeReadoutWitness.Consumer

/-- Exact Appendix B.4 cancellation for ANY actual interaction output V.
This identity neither constructs V nor assumes that V preserves the code. -/
theorem co_moving_interaction_coefficient (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (V : SymmetricFock → SymmetricFock)
    (out input : Fin 2 → OneParticle) (N : ℕ) :
    inner ℂ (blockFock (fun r => U (out r)) (N,N))
      (secondQuantization U (V (blockFock input (N,N))))=
    inner ℂ (blockFock out (N,N)) (V (blockFock input (N,N))) := by
  have hword : secondQuantization U (blockFock out (N,N))=
      blockFock (fun r => U (out r)) (N,N) :=
    second_quantization_word U out (N+N) (blockWord N N)
  rw [← hword,(secondQuantization U).inner_map_map]

/-- Full completed Fock source, every occupation, exact moving bra. -/
theorem co_moving_occupation (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Fin 2 → OneParticle) (hq : Orthonormal ℂ input) (N : ℕ) :
    occupationCoefficient U (fun r => U (input r)) input N=1 := by
  change inner ℂ (blockFock (fun r => U (input r)) (N,N))
      (secondQuantization U (blockFock input (N,N)))=1
  calc
    _ = inner ℂ (blockFock input (N,N)) (blockFock input (N,N)) :=
      co_moving_interaction_coefficient U id input input N
    _ = 1 := (block_fock_inner input hq N N N N).trans (if_pos rfl)

theorem co_moving_branch (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (hq : ∀ b,Orthonormal ℂ (input b))
    (N : ℕ) (b : Branch) :
    branchCoefficient U (fun b r => U (input b r)) input N b=1 :=
  co_moving_occupation U (input b) (hq b) N

theorem co_moving_success (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (hq : ∀ b,Orthonormal ℂ (input b)) (N : ℕ) :
    successProbability U (fun b r => U (input b r)) input N=1 := by
  rw [actual_success_probability]
  simp only [coefficientNorm,co_moving_branch U input hq N, norm_one,one_pow]
  norm_num [Branch,Fintype.card_prod]

theorem co_moving_readout (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (hq : ∀ b,Orthonormal ℂ (input b)) (N : ℕ) :
    conditionalDeterminantReadout U (fun b r => U (input b r)) input N=0 := by
  have hp : 0 < successProbability U (fun b r => U (input b r)) input N := by
    rw [co_moving_success U input hq N]
    norm_num
  rw [actual_conditional_readout _ _ _ _ hp]
  simp only [coefficientDet,co_moving_branch U input hq N,one_mul,sub_self,norm_zero,zero_div]

/-- The local-v3 moving detector's exact gravity-off native negativity.
This is not an inference about nonzero coupling or a different detector. -/
theorem co_moving_native_negativity (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (input : Branch → Fin 2 → OneParticle) (hq : ∀ b,Orthonormal ℂ (input b)) (N : ℕ) :
    conditionalNegativity U (fun b r => U (input b r)) input N=0 := by
  have hp : 0 < successProbability U (fun b r => U (input b r)) input N := by
    rw [co_moving_success U input hq N]
    norm_num
  rw [actual_conditional_negativity _ _ _ _ hp,co_moving_readout U input hq N]

/-- Exact return to the SAME original sharp source family, every physical
mass/time/occupation.  Initial mode separation is earned by its original
geometry; no orthogonality of arbitrary Gaussian packets is inserted. -/
theorem actual_b4_gravity_off_source {m rho Delta d : ℝ}
    (hm : 0 < m) (hrho : 0 < rho) (hDelta : 2*rho<Delta) (hd : 2*rho<d)
    (theta : ℝ) (N : ℕ) :
    let input := originalBranchPairs (rho/m) (Delta/m) (d/m)
    let U := freeUnitary m (-(theta/m))
    successProbability U (fun b r => U (input b r)) input N=1 ∧
    conditionalDeterminantReadout U (fun b r => U (input b r)) input N=0 ∧
    conditionalNegativity U (fun b r => U (input b r)) input N=0 := by
  dsimp only
  have hq := physical_original_pairs_orthonormal hm hrho hDelta hd
  exact ⟨co_moving_success _ _ hq N,co_moving_readout _ _ hq N,
    co_moving_native_negativity _ _ hq N⟩

end SixBirdsQGGR.Literature.ActualSourceVersionReturn
end
