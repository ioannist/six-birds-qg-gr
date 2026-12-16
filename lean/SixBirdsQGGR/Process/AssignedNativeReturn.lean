import SixBirdsQGGR.Process.AssignedDensityReturn

/-! Return the independently composed mixed-density action to the canonical
native output, retaining the complete final matrix. Unit ancillary carriers
here express the bare declared qubit experiment, not a surrogate process. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation Comb
variable {R E D U V : Type} [Fintype R] [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq E] [DecidableEq D] (C : Circuit R E D U V)

theorem density_native_return (a b : History Qubit Qubit) : densityOutput C a b=
    (Comb.nativeOutput C (fun i => unitOperator (a.operator i)) (fun j => unitOperator (b.operator j))
      (1:CMatrix ((Unit×Unit)×Unit) ((Unit×Unit)×Unit))).submatrix (fun f => ((),f)) (fun f => ((),f)) := by
  rw [density_output_gram]
  let e : (R×Fin a.count×U×Fin b.count×V) ≃ (R×U×V×Fin a.count×Fin b.count) :=
    ⟨fun p => (p.1,p.2.2.1,p.2.2.2.2,p.2.1,p.2.2.2.1),
     fun q => (q.1,q.2.2.2.1,q.2.1,q.2.2.2.2,q.2.2.1),fun _ => rfl,fun _ => rfl⟩
  have he := e.sum_comp (fun q =>
    Matrix.vecMulVec (outputVector C a b q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (star (outputVector C a b q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)))
  simp only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk] at he
  rw [he]
  ext f g
  simp only [Comb.nativeOutput,Comb.nativeOperator,Matrix.submatrix_apply,Matrix.sum_apply,
    Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.conjTranspose_apply,
    Matrix.one_apply,if_true,mul_one,one_mul,vector_return,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply]

variable {A₀ A₁ B₀ B₁ F : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  (P : Context A₀ A₁ B₀ B₁ F E D)

theorem compiled_source_return : (ControllerNetwork.circuit (compiled P)).sourceDensity.matrix=
    (density P.source P.aIn).matrix := by
  ext i j
  rw [Circuit.source_density_return]
  exact density_source_return _ i j

theorem canonical_density_return (a b : History Qubit Qubit) :
    canonicalOutput P a b=densityOutput (ControllerNetwork.circuit (compiled P)) a b := by
  rw [densityOutput,compiled_source_return,ControllerNetwork.last_output_return,
    ControllerNetwork.link_output_return]
  rfl

theorem physical_native_return (a b : History Qubit Qubit) :
    (physicalOutput P (physicalLift P.aIn P.aOut a) (physicalLift P.bIn P.bOut b)).submatrix
      P.finalPort.symm P.finalPort.symm=
    (Comb.nativeOutput (ControllerNetwork.circuit (compiled P))
      (fun i => unitOperator (a.operator i)) (fun j => unitOperator (b.operator j))
      (1:CMatrix ((Unit×Unit)×Unit) ((Unit×Unit)×Unit))).submatrix (fun f => ((),f)) (fun f => ((),f)) := by
  rw [physical_output_return,canonical_density_return,density_native_return]

theorem actual_device_native_return (da : History Qubit Qubit → History A₀ A₁)
    (db : History Qubit Qubit → History B₀ B₁)
    (ha : LabLocalTrusted P.aIn P.aOut da) (hb : LabLocalTrusted P.bIn P.bOut db)
    (a b : History Qubit Qubit) :
    (physicalOutput P (da a) (db b)).submatrix P.finalPort.symm P.finalPort.symm=
    (Comb.nativeOutput (ControllerNetwork.circuit (compiled P))
      (fun i => unitOperator (a.operator i)) (fun j => unitOperator (b.operator j))
      (1:CMatrix ((Unit×Unit)×Unit) ((Unit×Unit)×Unit))).submatrix (fun f => ((),f)) (fun f => ((),f)) := by
  rw [actual_device_return P da db ha hb,canonical_density_return,density_native_return]

end SixBirdsQGGR.Process.AssignedPorts
