import SixBirdsQGGR.Verdict.Semantics
import Mathlib.LinearAlgebra.Charpoly.Basic
import SixBirdsQGGR.Foundation.UnitaryTransport
import SixBirdsQGGR.Mediation.NativeClassicalWire
import SixBirdsQGGR.Mediation.ArbitraryNativeBridge

/-! A single finite-dimensional return law for the original all-future
classical-native test. ROOT owns qualification; no source-only credit.
The actual native consumer will be assembled into this SAME owner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators

namespace SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.Reversible

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- Injectivity makes the constant coefficient of the actual minimal
polynomial nonzero. A finite list of positive iterates therefore pays the
readout at time zero; no convergence or inverse-word assumption is used. -/
theorem readout_zero_of_positive_powers (T : V ≃ₗ[K] V) (L : V →ₗ[K] W) (v : V)
    (h : ∀ k : ℕ, 0 < k → k ≤ Module.finrank K V →
      L ((T.toLinearMap^k) v)=0) : L v=0 := by
  let f : Module.End K V := T.toLinearMap
  let p : Polynomial K := minpoly K f
  have hc : p.coeff 0 ≠ 0 := LinearMap.minpoly_coeff_zero_of_injective T.injective
  have hd : p.natDegree ≤ Module.finrank K V := by
    calc
      _ ≤ f.charpoly.natDegree := Polynomial.natDegree_le_of_dvd
        (LinearMap.minpoly_dvd_charpoly f) (LinearMap.charpoly_monic f).ne_zero
      _ = _ := LinearMap.charpoly_natDegree f
  have hp : L ((Polynomial.aeval f p) v)=0 := by
    rw [show Polynomial.aeval f p=0 from minpoly.aeval K f]
    simp (config := {congrConsts := false}) only [LinearMap.zero_apply,map_zero]
  rw [Polynomial.aeval_eq_sum_range] at hp
  simp (config := {congrConsts := false}) only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul] at hp
  have hs : (∑ i ∈ Finset.range (p.natDegree+1),
      p.coeff i • L ((f^i) v)) = p.coeff 0 • L v := by
    rw [Finset.sum_eq_single 0]
    · simp (config := {congrConsts := false}) only [pow_zero,Module.End.one_apply]
    · intro i hi hne
      have hip : 0 < i := Nat.pos_of_ne_zero hne
      have hil : i ≤ Module.finrank K V :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd
      rw [h i hip hil,smul_zero]
    · intro hz
      exact (hz (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
  rw [hs] at hp
  exact (smul_eq_zero.mp hp).resolve_left hc

/-- Equality of the first dim(V) positive future readouts returns equality
of the original readout for every pair of vectors under any reversible
finite-dimensional linear evolution. -/
theorem finite_future_equality_returns (T : V ≃ₗ[K] V) (L : V →ₗ[K] W)
    (x y : V)
    (h : ∀ k : ℕ, 0 < k → k ≤ Module.finrank K V →
      L ((T.toLinearMap^k) x)=L ((T.toLinearMap^k) y)) : L x=L y := by
  have hz := readout_zero_of_positive_powers T L (x-y) (by
    intro k hk hd
    rw [map_sub,map_sub,h k hk hd,sub_self])
  exact sub_eq_zero.mp (by simpa (config := {congrConsts := false}) only [map_sub] using hz)

/-- A visible distinction must reappear at a positive repetition bounded by
the dimension. This quantifies over the whole family, rather than enumerating
mediator sizes, cutoffs, words or recurrence tolerances. -/
theorem exists_separating_positive_power (T : V ≃ₗ[K] V) (L : V →ₗ[K] W)
    (x y : V) (hne : L x ≠ L y) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank K V ∧
      L ((T.toLinearMap^k) x) ≠ L ((T.toLinearMap^k) y) := by
  by_contra hn
  apply hne
  apply finite_future_equality_returns T L x y
  intro k hk hd
  by_contra he
  exact hn ⟨k,hk,hd,he⟩

end SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.Reversible
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix

namespace SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.MatrixReturn

variable {n A M : Type*}

/-- The actual unitary conjugation is a reversible complex-linear map on
the complete finite matrix space. Its inverse is earned from square unitarity. -/
def sandwichEquiv [Fintype n] [DecidableEq n] (U : CMatrix n n) (hU : IsEncoding U) :
    CMatrix n n ≃ₗ[ℂ] CMatrix n n where
  toFun X := U*X*Uᴴ
  invFun X := Uᴴ*X*U
  left_inv X := unitaryPull_push U hU X
  right_inv X := unitaryPush_pull U (mul_eq_one_comm.mpr hU) X
  map_add' X Y := by simp (config := {congrConsts := false}) only [Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by simp (config := {congrConsts := false}) only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem sandwich_equiv_apply [Fintype n] [DecidableEq n]
    (U : CMatrix n n) (hU : IsEncoding U) (X : CMatrix n n) :
    sandwichEquiv U hU X=U*X*Uᴴ := rfl

theorem sandwich_equiv_pow [Fintype n] [DecidableEq n]
    (U : CMatrix n n) (hU : IsEncoding U) (k : ℕ) (X : CMatrix n n) :
    ((sandwichEquiv U hU).toLinearMap^k) X=U^k*X*(U^k)ᴴ := by
  induction k with
  | zero => simp (config := {congrConsts := false}) only [pow_zero,Module.End.one_apply,Matrix.conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one]
  | succ k ih =>
      rw [pow_succ',Module.End.mul_apply]
      change U*(((sandwichEquiv U hU).toLinearMap^k) X)*Uᴴ = _
      rw [ih,pow_succ',Matrix.conjTranspose_mul]
      simp (config := {congrConsts := false}) only [Matrix.mul_assoc]

/-- The readout in the characteristic-polynomial return is literally the
repository's original AB partial trace. -/
def partialTraceLinear [Fintype A] [Fintype M] :
    CMatrix (A×M) (A×M) →ₗ[ℂ] CMatrix A A where
  toFun := partialTraceRight
  map_add' X Y := by
    ext a b
    simp (config := {congrConsts := false}) only [partialTraceRight,Matrix.add_apply,Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp (config := {congrConsts := false}) only [partialTraceRight,Matrix.smul_apply,Finset.smul_sum,RingHom.id_apply]

theorem partial_trace_linear_apply [Fintype A] [Fintype M]
    (X : CMatrix (A×M) (A×M)) : partialTraceLinear X=partialTraceRight X := rfl

end SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.MatrixReturn
end


/-! P6458 SOURCE ONLY, UNCOMPILED.
Actual diagonal mediator probabilities cannot depend on arbitrary input matter
when a square isometry preserves every positive CQ input. The proof tests
rank-one positive CQ matrices, derives support of actual matrix blocks, and
uses the ordinary complex trace. No block decomposition/permutation is supplied
as a hypothesis. No Cayley-Hamilton, native consumer, or physical claim here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.CQ

universe u v
variable {A : Type u} {M : Type v} [Fintype A] [Fintype M]
  [DecidableEq A] [DecidableEq M]

private def block (U : CMatrix (A × M) (A × M)) (g m : M) : CMatrix A A :=
  fun a i => U (a,g) (i,m)

private theorem rankOne_CQ_of_supported (m : M) (x : A × M → ℂ)
    (hx : ∀ a n, n ≠ m → x (a,n)=0) :
    Mediation.NativeClassicalWire.CQ (Matrix.vecMulVec x (star x)) := by
  intro a b n p hnp
  change x (a,n) * star (x (b,p))=0
  by_cases hn : n=m
  · have hp : p ≠ m := by
      intro hp
      exact hnp (hn.trans hp.symm)
    rw [hx b p hp,star_zero,mul_zero]
  · rw [hx a n hn,zero_mul]

private theorem single_supported (i : A) (m : M) :
    ∀ a n, n ≠ m → (Pi.single (i,m) (1 : ℂ) : A × M → ℂ) (a,n)=0 := by
  intro a n hn
  simp [Pi.single_apply,Prod.mk.injEq,hn,Ne.symm hn]

private theorem image_cross_zero
    (U : CMatrix (A × M) (A × M))
    (hCQ : ∀ X : CMatrix (A × M) (A × M),
      X.PosSemidef → Mediation.NativeClassicalWire.CQ X →
        Mediation.NativeClassicalWire.CQ (U*X*Uᴴ))
    (m : M) (x : A × M → ℂ)
    (hx : ∀ a n, n ≠ m → x (a,n)=0)
    (a b : A) (g h : M) (hgh : g ≠ h) :
    (U *ᵥ x) (a,g) * star ((U *ᵥ x) (b,h))=0 := by
  have hp := hCQ (Matrix.vecMulVec x (star x))
    (Matrix.posSemidef_vecMulVec_self_star x)
    (rankOne_CQ_of_supported m x hx)
  have he : U*Matrix.vecMulVec x (star x)*Uᴴ =
      Matrix.vecMulVec (U *ᵥ x) (star (U *ᵥ x)) := by
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      Matrix.vecMul_conjTranspose,star_star]
  rw [he] at hp
  exact hp a b g h hgh

/-- A nonzero actual entry at output label g forces all columns from the
same input label m to vanish at every other output label. Only positive
rank-one CQ inputs ei, ej, and ei+ej are tested. -/
private theorem other_output_block_zero
    (U : CMatrix (A × M) (A × M))
    (hCQ : ∀ X : CMatrix (A × M) (A × M),
      X.PosSemidef → Mediation.NativeClassicalWire.CQ X →
        Mediation.NativeClassicalWire.CQ (U*X*Uᴴ))
    {a i : A} {g m : M} (hentry : U (a,g) (i,m) ≠ 0)
    (b j : A) (h : M) (hgh : g ≠ h) : U (b,h) (j,m)=0 := by
  let x : A × M → ℂ := Pi.single (i,m) 1
  let y : A × M → ℂ := Pi.single (j,m) 1
  have hx : ∀ c n, n ≠ m → x (c,n)=0 := single_supported i m
  have hy : ∀ c n, n ≠ m → y (c,n)=0 := single_supported j m
  have hxy : ∀ c n, n ≠ m → (x+y) (c,n)=0 := by
    intro c n hn
    simp (config := {congrConsts := false}) only [Pi.add_apply,hx c n hn,hy c n hn,add_zero]
  have hxprod : U (a,g) (i,m) * star (U (b,h) (i,m))=0 := by
    simpa (config := {congrConsts := false}) only [x,Matrix.mulVec_single_one] using
      image_cross_zero U hCQ m x hx a b g h hgh
  have hxzero : U (b,h) (i,m)=0 :=
    star_eq_zero.mp ((mul_eq_zero.mp hxprod).resolve_left hentry)
  have hyprod : U (a,g) (j,m) * star (U (b,h) (j,m))=0 := by
    simpa (config := {congrConsts := false}) only [y,Matrix.mulVec_single_one] using
      image_cross_zero U hCQ m y hy a b g h hgh
  have hsum : (U (a,g) (i,m)+U (a,g) (j,m)) *
      star (U (b,h) (i,m)+U (b,h) (j,m))=0 := by
    simpa (config := {congrConsts := false}) only [Matrix.mulVec_add,Pi.add_apply,x,y,Matrix.mulVec_single_one] using
      image_cross_zero U hCQ m (x+y) hxy a b g h hgh
  rw [hxzero,zero_add,add_mul,hyprod,add_zero] at hsum
  exact star_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hentry)

/-- Every nonzero output/input classical block is itself an isometry.
No surjectivity or classification of mediator-label permutations is needed. -/
private theorem block_isEncoding_of_ne_zero
    (U : CMatrix (A × M) (A × M)) (hU : IsEncoding U)
    (hCQ : ∀ X : CMatrix (A × M) (A × M),
      X.PosSemidef → Mediation.NativeClassicalWire.CQ X →
        Mediation.NativeClassicalWire.CQ (U*X*Uᴴ))
    (g m : M) (hne : block U g m ≠ 0) : IsEncoding (block U g m) := by
  obtain ⟨a₀,i₀,hai⟩ : ∃ a i, U (a,g) (i,m) ≠ 0 := by
    by_contra h
    apply hne
    ext a i
    change U (a,g) (i,m)=0
    by_contra hai
    exact h ⟨a,i,hai⟩
  have hsupport (b j : A) (h : M) (hh : h ≠ g) : U (b,h) (j,m)=0 :=
    other_output_block_zero U hCQ hai b j h (Ne.symm hh)
  change (block U g m)ᴴ * block U g m = 1
  ext i j
  change (∑ a : A, star (U (a,g) (i,m))*U (a,g) (j,m)) =
    (1 : CMatrix A A) i j
  have hcollapse :
      (∑ p : A × M, star (U p (i,m))*U p (j,m)) =
      ∑ a : A, star (U (a,g) (i,m))*U (a,g) (j,m) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_eq_single g
    · intro h _ hh
      rw [hsupport a i h hh,star_zero,zero_mul]
    · intro hg
      exact False.elim (hg (Finset.mem_univ g))
  have he := congrArg
    (fun V : CMatrix (A × M) (A × M) => V (i,m) (j,m)) hU
  change (∑ p : A × M, star (U p (i,m))*U p (j,m)) =
    (1 : CMatrix (A × M) (A × M)) (i,m) (j,m) at he
  rw [hcollapse] at he
  simpa (config := {congrConsts := false}) only [Matrix.one_apply,Prod.mk.injEq,and_true] using he

private theorem block_trace_independent
    (U : CMatrix (A × M) (A × M)) (hU : IsEncoding U)
    (hCQ : ∀ X : CMatrix (A × M) (A × M),
      X.PosSemidef → Mediation.NativeClassicalWire.CQ X →
        Mediation.NativeClassicalWire.CQ (U*X*Uᴴ))
    (rho tau : Density A) (g m : M) :
    Matrix.trace (block U g m*rho.matrix*(block U g m)ᴴ) =
      Matrix.trace (block U g m*tau.matrix*(block U g m)ᴴ) := by
  by_cases hz : block U g m=0
  · simp (config := {congrConsts := false}) only [hz,Matrix.zero_mul,Matrix.conjTranspose_zero,Matrix.trace_zero]
  · have hi := block_isEncoding_of_ne_zero U hU hCQ g m hz
    rw [encoding_trace _ hi,encoding_trace _ hi,rho.trace_one,tau.trace_one]

/-- Exact actual matrix block formula for a diagonal mediator, retaining its
ordinary complex diagonal coefficients. No positivity/normalization is needed
for this finite expansion. -/
private theorem first_product_entry
    (U : CMatrix (A × M) (A × M)) (R : CMatrix A A) (S : CMatrix M M)
    (hS : ∀ i j, i ≠ j → S i j=0) (g n : M) (a j : A) :
    (U*(R ⊗ₖ S)) (a,g) (j,n) =
      ∑ i : A, U (a,g) (i,n)*R i j*S n n := by
  simp (config := {congrConsts := false}) only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ m : M, U (a,g) (i,m)*(R i j*S m n)) =
        U (a,g) (i,n)*(R i j*S n n) := by
      apply Finset.sum_eq_single n
      · intro m _ hmn
        rw [hS m n hmn,mul_zero,mul_zero]
      · intro hn
        exact False.elim (hn (Finset.mem_univ n))
    _ = U (a,g) (i,n)*R i j*S n n := by ring

private theorem output_block_entry
    (U : CMatrix (A × M) (A × M)) (R : CMatrix A A) (S : CMatrix M M)
    (hS : ∀ i j, i ≠ j → S i j=0) (g : M) (a b : A) :
    (U*(R ⊗ₖ S)*Uᴴ) (a,g) (b,g) =
      ∑ m : M, S m m*(block U g m*R*(block U g m)ᴴ) a b := by
  calc
    (U*(R ⊗ₖ S)*Uᴴ) (a,g) (b,g) =
        ∑ j : A, ∑ m : M,
          (∑ i : A, U (a,g) (i,m)*R i j*S m m)*star (U (b,g) (j,m)) := by
      change (∑ q : A × M, (U*(R ⊗ₖ S)) (a,g) q*star (U (b,g) q)) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro m _
      rw [first_product_entry U R S hS]
    _ = ∑ m : M, S m m*(block U g m*R*(block U g m)ᴴ) a b := by
      simp (config := {congrConsts := false}) only [Matrix.mul_apply,Matrix.conjTranspose_apply,block]
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem output_block_mass
    (U : CMatrix (A × M) (A × M)) (R : CMatrix A A) (S : CMatrix M M)
    (hS : ∀ i j, i ≠ j → S i j=0) (g : M) :
    (∑ a : A, (U*(R ⊗ₖ S)*Uᴴ) (a,g) (a,g)) =
      ∑ m : M, S m m*Matrix.trace (block U g m*R*(block U g m)ᴴ) := by
  simp_rw [output_block_entry U R S hS]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum]
  rfl

/-- Uniform input-matter independence of the actual complex mediator diagonal
after the original unitary native carrier. The full positive CQ preservation
law is consumed directly; no block/permutation condition is an assumed field.

The theorem is valid even for empty finite index types (densities supply any
needed nonvacuity); hence no extra Nonempty instances are required by consumers.
-/
theorem mediator_diagonal_independent
    (U : CMatrix (A × M) (A × M)) (hU : IsEncoding U)
    (hCQ : ∀ X : CMatrix (A × M) (A × M),
      X.PosSemidef → Mediation.NativeClassicalWire.CQ X →
        Mediation.NativeClassicalWire.CQ (U*X*Uᴴ))
    (rho tau : Density A) (sigma : Density M)
    (hsigma : ∀ i j, i ≠ j → sigma.matrix i j=0) :
    ∀ g : M,
      (∑ a : A, (U*(rho.matrix ⊗ₖ sigma.matrix)*Uᴴ) (a,g) (a,g)) =
      (∑ a : A, (U*(tau.matrix ⊗ₖ sigma.matrix)*Uᴴ) (a,g) (a,g)) := by
  intro g
  rw [output_block_mass U rho.matrix sigma.matrix hsigma,
    output_block_mass U tau.matrix sigma.matrix hsigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [block_trace_independent U hU hCQ rho tau g m]

end SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.CQ
end

/-! SOURCE FRAGMENT: fuse after the proved Reversible, MatrixReturn and CQ
components, in the SAME owner. Required canonical imports are Semantics and
Mediation.ArbitraryNativeBridge. ROOT owns every compiler/axiom check.

The target is the ORIGINAL full geometry and all-future semantic predicate.
No alternative background, preparation domain, alphabet, parent or source is
introduced. The three fused component APIs are proved bodies, not premises.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.Native
open Process Mediation ConcreteSemantics

/-- Every AB density replaces only matter in the distinguished ORIGINAL
preparation. In particular the positive-order test still uses m.point. -/
def matterPreparation (m : Model) (hfull : m.domain.matter=none)
    (hp : allowed m m.point) (rho : Density Classification.Path) : Preparation m :=
  ⟨{m.point with matter := rho},by
    refine ⟨?_,hp.2.1,hp.2.2⟩
    delta selected
    rw [hfull]
    trivial⟩

/-- Actual reached states in the unchanged original range. -/
def matterState (m : Model) (hfull : m.domain.matter=none)
    (hp : allowed m m.point) (rho : Density Classification.Path) : State m :=
  actualState m (matterPreparation m hfull hp rho)

theorem replaced_native_matrix (m : Model)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core)
    (rho : Density Classification.Path) :
    (FrozenCarrier.nativeOutput m.core {m.point with matter := rho}).matrix =
      ProcessEmbedding.circuit m.core.alphabet m.core.word *
        (rho.matrix ⊗ₖ m.point.mediator.matrix) *
        (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ := by
  change ProcessEmbedding.circuit m.core.alphabet m.core.word *
      (FrozenCarrier.directInput m.core {m.point with matter := rho}).matrix *
      (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ = _
  delta FrozenCarrier.directInput
  rw [hprim.1]
  rfl

/-- The full primitive law, including positivity at each chronological
step, earns CQ preservation for every original executed word. -/
theorem circuit_preserves_CQ (T : FrozenCarrier.Theory)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw T)
    (w : List (Fin T.primitiveCount))
    (X : CMatrix (Classification.Path × Fin T.mediatorSize)
      (Classification.Path × Fin T.mediatorSize))
    (hX : X.PosSemidef) (hCQ : NativeClassicalWire.CQ X) :
    NativeClassicalWire.CQ
      (ProcessEmbedding.circuit T.alphabet w * X *
        (ProcessEmbedding.circuit T.alphabet w)ᴴ) := by
  induction w generalizing X with
  | nil =>
      change NativeClassicalWire.CQ ((1 : CMatrix _ _)*X*(1 : CMatrix _ _)ᴴ)
      simpa (config := {congrConsts := false}) only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using hCQ
  | cons c s ih =>
      have hp : (ProcessEmbedding.globalOperation T.alphabet c * X *
          (ProcessEmbedding.globalOperation T.alphabet c)ᴴ).PosSemidef :=
        hX.mul_mul_conjTranspose_same _
      have hc := hprim.2 c X hX hCQ
      change NativeClassicalWire.CQ
        ((ProcessEmbedding.circuit T.alphabet s*ProcessEmbedding.globalOperation T.alphabet c)*X*
          (ProcessEmbedding.circuit T.alphabet s*ProcessEmbedding.globalOperation T.alphabet c)ᴴ)
      simpa (config := {congrConsts := false}) only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using ih _ hp hc

theorem fixed_order_process (m : Model) (rho tau : Density Classification.Path) :
    FrozenCarrier.orderProcess m.core {m.point with matter := rho} =
      FrozenCarrier.orderProcess m.core {m.point with matter := tau} := rfl

/-- Equality of the WHOLE original geometry: native mediator diagonal,
separate original order-sector weights, potential and deltaN. -/
theorem actual_geometry_equal (m : Model)
    (hclassical : m.core.background=.classical)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core)
    (hfull : m.domain.matter=none) (hp : allowed m m.point)
    (rho tau : Density Classification.Path) :
    geometry m (matterState m hfull hp rho) =
      geometry m (matterState m hfull hp tau) := by
  letI : Nonempty (Fin m.core.mediatorSize) :=
    ⟨⟨0,m.core.mediator_positive⟩⟩
  have hsigma : ∀ g h : Fin m.core.mediatorSize, g≠h →
      m.point.mediator.matrix g h=0 := by
    have hs := hp.2.2.2.1
    rw [hclassical] at hs
    exact hs
  have hdiag := CQ.mediator_diagonal_independent
    (ProcessEmbedding.circuit m.core.alphabet m.core.word)
    (ProcessEmbedding.circuit_valid m.core.alphabet m.core.word)
    (fun X hX hCQ => circuit_preserves_CQ m.core hprim m.core.word X hX hCQ)
    rho tau m.point.mediator hsigma
  apply Prod.ext
  · change (match m.core.background with
      | .qft => Sum.inr D2FinalApplication.gravityState
      | _ => Sum.inl (fun g => (partialTraceRight
          ((FrozenCarrier.nativeOutput m.core {m.point with matter := rho}).matrix.submatrix
            (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm
            (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm) g g).re)) =
        (match m.core.background with
      | .qft => Sum.inr D2FinalApplication.gravityState
      | _ => Sum.inl (fun g => (partialTraceRight
          ((FrozenCarrier.nativeOutput m.core {m.point with matter := tau}).matrix.submatrix
            (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm
            (Equiv.prodComm Classification.Path (Fin m.core.mediatorSize)).symm) g g).re))
    simp (config := {congrConsts := false}) only [hclassical]
    apply congrArg Sum.inl
    funext g
    apply congrArg Complex.re
    rw [replaced_native_matrix m hprim rho,replaced_native_matrix m hprim tau]
    exact hdiag g
  · apply Prod.ext
    · exact congrArg sectorWeight (fixed_order_process m rho tau)
    · rfl

/-- Literal concatenated copies of the executed word; no inverse operation,
new native code, or external circuit is added. -/
def repeatedWord {C : Type*} (w : List C) (n : ℕ) : List C :=
  (List.replicate n w).flatten

theorem repeated_word_circuit (T : FrozenCarrier.Theory) (n : ℕ) :
    ProcessEmbedding.circuit T.alphabet (repeatedWord T.word n) =
      (ProcessEmbedding.circuit T.alphabet T.word)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ProcessEmbedding.circuit T.alphabet ((List.replicate (n+1) T.word).flatten) = _
      rw [List.replicate_succ,List.flatten_cons,ArbitraryNativeBridge.circuit_append]
      change ProcessEmbedding.circuit T.alphabet (repeatedWord T.word n) *
        ProcessEmbedding.circuit T.alphabet T.word = _
      rw [ih,pow_succ]

theorem initial_partial_trace {A M : Type*} [Fintype A] [Fintype M]
    (rho : Density A) (sigma : Density M) :
    partialTraceRight (rho.matrix ⊗ₖ sigma.matrix)=rho.matrix := by
  ext a b
  change (∑ g : M, rho.matrix a b * sigma.matrix g g)=rho.matrix a b
  rw [← Finset.mul_sum]
  change rho.matrix a b * Matrix.trace sigma.matrix = rho.matrix a b
  rw [sigma.trace_one,mul_one]

/-- At future word n copies, the reached state has undergone n+1 copies.
The readout is exactly the ORIGINAL futureQuantum AB matrix. -/
theorem actual_future_matrix (m : Model)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core)
    (hfull : m.domain.matter=none) (hp : allowed m m.point)
    (rho : Density Classification.Path) (n : ℕ) :
    (futureQuantum m (repeatedWord m.core.word n) []
      (matterState m hfull hp rho)).1 =
      MatrixReturn.partialTraceLinear
        (((MatrixReturn.sandwichEquiv
          (ProcessEmbedding.circuit m.core.alphabet m.core.word)
          (ProcessEmbedding.circuit_valid m.core.alphabet m.core.word)).toLinearMap^(n+1))
            (rho.matrix ⊗ₖ m.point.mediator.matrix)) := by
  change partialTraceRight
    (ProcessEmbedding.circuit m.core.alphabet (repeatedWord m.core.word n) *
      (FrozenCarrier.nativeOutput m.core {m.point with matter := rho}).matrix *
      (ProcessEmbedding.circuit m.core.alphabet (repeatedWord m.core.word n))ᴴ) = _
  rw [replaced_native_matrix m hprim rho,repeated_word_circuit]
  rw [MatrixReturn.partial_trace_linear_apply,MatrixReturn.sandwich_equiv_pow]
  simp (config := {congrConsts := false}) only [pow_succ,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem basis_readout_distinct (m : Model) :
    MatrixReturn.partialTraceLinear
        ((Density.basis (0,0) : Density Classification.Path).matrix ⊗ₖ m.point.mediator.matrix) ≠
      MatrixReturn.partialTraceLinear
        ((Density.basis (1,0) : Density Classification.Path).matrix ⊗ₖ m.point.mediator.matrix) := by
  change partialTraceRight
      ((Density.basis (0,0) : Density Classification.Path).matrix ⊗ₖ m.point.mediator.matrix) ≠
    partialTraceRight
      ((Density.basis (1,0) : Density Classification.Path).matrix ⊗ₖ m.point.mediator.matrix)
  rw [initial_partial_trace,initial_partial_trace]
  intro h
  have he := congrArg (fun X : CMatrix Classification.Path Classification.Path => X (0,0) (0,0)) h
  norm_num [Density.basis_matrix,Matrix.single_apply] at he

/-- An actual finite native future separates the two lawful original basis
preparations despite equality of their complete original geometry parent. -/
theorem exists_actual_future_split (m : Model)
    (hclassical : m.core.background=.classical)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core)
    (hfull : m.domain.matter=none) (hp : allowed m m.point) :
    ∃ u : List (Fin m.core.primitiveCount),
      geometry m (matterState m hfull hp (Density.basis (0,0))) =
        geometry m (matterState m hfull hp (Density.basis (1,0))) ∧
      futureQuantum m u [] (matterState m hfull hp (Density.basis (0,0))) ≠
        futureQuantum m u [] (matterState m hfull hp (Density.basis (1,0))) := by
  obtain ⟨k,hk,_,hsep⟩ := Reversible.exists_separating_positive_power
    (MatrixReturn.sandwichEquiv
      (ProcessEmbedding.circuit m.core.alphabet m.core.word)
      (ProcessEmbedding.circuit_valid m.core.alphabet m.core.word))
    MatrixReturn.partialTraceLinear
    ((Density.basis (0,0) : Density Classification.Path).matrix ⊗ₖ m.point.mediator.matrix)
    ((Density.basis (1,0) : Density Classification.Path).matrix ⊗ₖ m.point.mediator.matrix)
    (basis_readout_distinct m)
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n =>
      refine ⟨repeatedWord m.core.word n,
        actual_geometry_equal m hclassical hprim hfull hp _ _,?_⟩
      intro heq
      apply hsep
      have he := congrArg (fun q : QValue => q.1) heq
      simpa (config := {congrConsts := false}) only [actual_future_matrix m hprim hfull hp] using he

/-- Final return to the unchanged original semantic all-future predicate. -/
theorem not_dynamicsThroughG (m : Model)
    (hclassical : m.core.background=.classical)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core)
    (hfull : m.domain.matter=none) (hp : allowed m m.point) :
    ¬ DynamicsThroughG m := by
  intro hdyn
  obtain ⟨u,hgeom,hfuture⟩ := exists_actual_future_split m hclassical hprim hfull hp
  obtain ⟨f,hf⟩ := hdyn u []
  let j0 := matterState m hfull hp (Density.basis (0,0))
  let j1 := matterState m hfull hp (Density.basis (1,0))
  have hsub : (⟨geometry m j0,j0,rfl⟩ : Set.range (geometry m)) =
      ⟨geometry m j1,j1,rfl⟩ := Subtype.ext hgeom
  have hout := (hf j0).symm.trans ((congrArg f hsub).trans (hf j1))
  exact hfuture (congrArg Prod.fst hout)

theorem not_shadowG (m : Model)
    (hclassical : m.core.background=.classical)
    (hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core)
    (hfull : m.domain.matter=none) (hp : allowed m m.point) :
    ¬ ShadowGPredicate m :=
  fun h => not_dynamicsThroughG m hclassical hprim hfull hp h.2.2.1

theorem baseCompatible_not_dynamicsThroughG (r : Row) (m : Model)
    (hbase : baseCompatible r m) (hclassical : m.core.background=.classical)
    (hfull : m.domain.matter=none) : ¬ DynamicsThroughG m := by
  have hp : allowed m m.point := hbase.1.2.1
  have hret : FrozenCarrier.retainedModelClass ⟨m.core,m.point⟩ := hbase.1.1
  have hprim : FrozenCarrier.ClassicalPrimitiveLaw m.core := by
    delta FrozenCarrier.retainedModelClass at hret
    rw [hclassical] at hret
    exact hret.1
  exact not_dynamicsThroughG m hclassical hprim hfull hp

theorem baseCompatible_not_shadowG (r : Row) (m : Model)
    (hbase : baseCompatible r m) (hclassical : m.core.background=.classical)
    (hfull : m.domain.matter=none) : ¬ ShadowGPredicate m :=
  fun h => baseCompatible_not_dynamicsThroughG r m hbase hclassical hfull h.2.2.1

end SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn.Native
end
