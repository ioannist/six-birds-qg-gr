import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqObsGramian

/-! # Local-Subgroup Finite-Degree Moment Separation & Singular-Support Return for `V2.V.ROWS.Q.3.EQ_EQ`

Mechanizes `ROUTE-B2-R3-EQEQ-LOCAL-SUBGROUP-MOMENT-SEPARATION` on top of the frozen
Observability-Gramian module (`HeadlineShadowGQuantumB2R3EqEqObsGramian.lean`, zero edits to any
frozen file), uniformly over arbitrary finite nonempty bus `B` and covering BOTH faithful AND
singular rank-3 Eq–Eq preparations `ω`:

1. **Real Conjugation Matrix `conjActMat` & Finite-Degree Tensor-Power Moment Algebra (`tensorPowMat`,
   `MomentSpace B r`, `momentRep r`, `IsLocalPreservingGate`, `localMomentAlg P r`):**
   Proves exact anti-multiplicativity `momentRep r (g₁ * g₂) = momentRep r g₂ * momentRep r g₁` via
   `Fintype.prod_sum`, finite-step algebra stabilization (`localMomentDepth_stabilizes`, removing
   circuit word-length dependence!), and unconditional membership of BOTH `momentRep r ctx.T` and
   `momentRep r (sharedTemporalOp ctx.LA ctx.LB)` in `localMomentAlg P r` for every
   `IsInvariantSeedProjector Γ P` built from literal `wordLetters` and `temporalLetters`.
2. **Separating Linear Functional Exclusion (`not_invariantProjector_of_momentAlg_sep`):**
   Any real-linear functional `φ : MomentSpace B r →ₗ[ℝ] ℝ` vanishing on `localMomentAlg P r` and
   nonzero on `momentRep r D` or `momentRep r ctx.T` immediately refutes `IsInvariantSeedProjector Γ P`.
3. **Degree-1 Local-Commutant Intersection (`localCommIntersection P`, `concreteZLoc P`):**
   Constructs the explicit basis-free local-block intersection algebra
   `concreteZLoc P = Alg(P, bobSand) ⊓ Alg(P, aliceSand) ≤ localCommA P ⊓ localCommB P`,
   proves every `Z ∈ localCommIntersection P` commutes with BOTH `conjActLin D` and `conjActLin T`,
   and proves that any commutator witness `[Z, conjActLin U] ≠ 0` induces an explicit degree-1
   separating linear functional on `MomentSpace B 1` (`momentDeg1_sep_of_localCommIntersection`).
4. **Support-Compatible Singular-`ω` Return (Completely Removing `ctx.ω.matrix.PosDef`):**
   Proves PSD trace-orthogonality `A ⪰ 0 → B ⪰ 0 → Tr(A B) = 0 → A * B = 0` via the spectral
   theorem, derives `sliceA_r3 R O * M = 0` from `R * (M ⊗ I) = 0`, and uses `h.sliceA (1 : QMat)`
   and `h.sliceB (1 : QMat)` surjectivity to discharge ALL Alice-local & Bob-local PSD certificates
   (including `‖proj_{V_A}(1,0,0)‖² ≥ 1/2` and `‖proj_{V_B}(1,0,0)‖² ≥ 1/2`), ALL support-hitting
   PSD effects (`ctx.ω.matrix * Q ≠ 0`), ALL strictly positive-definite effects (`Q.PosDef`), and
   ALL determinant obstructions (`det C|_L ≡ 0`) WITHOUT requiring `ctx.ω.matrix.PosDef`!
5. **Unified Master Consumer (`quantum_strict_b2_r3_eq_eq_moment_sep_not_gie`):**
   Dispatches all five exclusion pathways from literal `quantum_model_to_context_with_temporal_word`
   directly into `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` across
   arbitrary finite nonempty `B` and BOTH faithful and singular rank-3 Eq–Eq `ω`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMomentSep

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqObsGramian

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-- Real Frobenius coordinate index `Whole (Bus B) × Whole (Bus B) × Fin 2` matching
`gateToEuclidean` in `HeadlineShadowGQuantumB2R3EqEqObsGramian`. -/
abbrev GateCoord (B : Type) := Whole (Bus B) × Whole (Bus B) × Fin 2

/-! ## Section 1: Real Matrix Representation `conjActMat` & Degree-`r` Moment Space -/

/-- Standard basis matrix in `Gate B` corresponding to real coordinate `k : GateCoord B`. -/
def gateBasis {B : Type} [Fintype B] [DecidableEq B] (k : GateCoord B) : Gate B :=
  gateToEuclidean.symm (WithLp.toLp 2 (Pi.single k (1 : ℝ)))

/-- Real matrix of a real-linear map `L : Gate B →ₗ[ℝ] Gate B` in the `gateToEuclidean` basis. -/
def gateLinMat {B : Type} [Fintype B] [DecidableEq B] (L : Gate B →ₗ[ℝ] Gate B) :
    Matrix (GateCoord B) (GateCoord B) ℝ :=
  fun i k => (gateToEuclidean (L (gateBasis k))).ofLp i

theorem gateToEuclidean_expand {B : Type} [Fintype B] [DecidableEq B] (Q : Gate B) :
    Q = ∑ k : GateCoord B, (gateToEuclidean Q).ofLp k • gateBasis k := by
  apply gateToEuclidean.injective
  rw [map_sum]
  ext i
  simp only [map_smul, gateBasis, LinearEquiv.apply_symm_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem gateLinMat_mulVec {B : Type} [Fintype B] [DecidableEq B]
    (L : Gate B →ₗ[ℝ] Gate B) (Q : Gate B) :
    (gateLinMat L).mulVec (gateToEuclidean Q).ofLp = (gateToEuclidean (L Q)).ofLp := by
  funext i
  conv_rhs => rw [gateToEuclidean_expand Q]
  rw [map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, gateLinMat, map_smul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem gateLinMat_id {B : Type} [Fintype B] [DecidableEq B] :
    gateLinMat (LinearMap.id : Gate B →ₗ[ℝ] Gate B) = 1 := by
  ext i k
  simp only [gateLinMat, LinearMap.id_coe, id_eq, gateBasis, LinearEquiv.apply_symm_apply,
    WithLp.ofLp_toLp, Pi.single_apply, Matrix.one_apply]

theorem gateLinMat_comp {B : Type} [Fintype B] [DecidableEq B]
    (L₁ L₂ : Gate B →ₗ[ℝ] Gate B) :
    gateLinMat (L₁.comp L₂) = gateLinMat L₁ * gateLinMat L₂ := by
  ext i k
  have h1 := congrFun (gateLinMat_mulVec L₁ (L₂ (gateBasis k))) i
  simpa only [gateLinMat, LinearMap.comp_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    h1.symm

theorem gateLinMat_injective {B : Type} [Fintype B] [DecidableEq B] :
    Function.Injective (gateLinMat (B := B)) := by
  intro L₁ L₂ hEq
  ext Q
  have hMv : (gateLinMat L₁).mulVec (gateToEuclidean Q).ofLp =
      (gateLinMat L₂).mulVec (gateToEuclidean Q).ofLp := by rw [hEq]
  rw [gateLinMat_mulVec, gateLinMat_mulVec] at hMv
  have hEuc : gateToEuclidean (L₁ Q) = gateToEuclidean (L₂ Q) := by
    ext i; exact congrFun hMv i
  have hQ := gateToEuclidean.injective hEuc
  exact congrFun (congrFun hQ _) _

theorem gateLinMat_eq_iff {B : Type} [Fintype B] [DecidableEq B]
    (L₁ L₂ : Gate B →ₗ[ℝ] Gate B) :
    gateLinMat L₁ = gateLinMat L₂ ↔ L₁ = L₂ :=
  ⟨fun h => by
    apply LinearMap.ext; intro Q
    have hMv : (gateLinMat L₁).mulVec (gateToEuclidean Q).ofLp =
        (gateLinMat L₂).mulVec (gateToEuclidean Q).ofLp := by rw [h]
    rw [gateLinMat_mulVec, gateLinMat_mulVec] at hMv
    exact gateToEuclidean.injective (by ext i; exact congrFun hMv i),
   fun h => by rw [h]⟩

/-- Real matrix of unitary conjugation `conjActLin g` in the `gateToEuclidean` basis. -/
def conjActMat {B : Type} [Fintype B] [DecidableEq B] (g : Gate B) :
    Matrix (GateCoord B) (GateCoord B) ℝ :=
  gateLinMat (conjActLin g)

theorem conjActMat_one {B : Type} [Fintype B] [DecidableEq B] :
    conjActMat (1 : Gate B) = 1 := by
  have hId : conjActLin (1 : Gate B) = LinearMap.id := by
    ext Q; exact congrFun (congrFun (conjAct_one Q) _) _
  rw [conjActMat, hId, gateLinMat_id]

theorem conjActMat_mul {B : Type} [Fintype B] [DecidableEq B] (g₁ g₂ : Gate B) :
    conjActMat (g₁ * g₂) = conjActMat g₂ * conjActMat g₁ := by
  have hComp : conjActLin (g₁ * g₂) = (conjActLin g₂).comp (conjActLin g₁) := by
    apply LinearMap.ext; intro Q; exact conjAct_mul g₁ g₂ Q
  rw [conjActMat, hComp, gateLinMat_comp, conjActMat, conjActMat]

/-- Exact `j`-th Kronecker tensor power `M^{⊗ j}` of a real matrix `M : Matrix ι ι ℝ`. -/
def tensorPowMat {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ℕ) (M : Matrix ι ι ℝ) :
    Matrix (Fin j → ι) (Fin j → ι) ℝ :=
  fun a b => ∏ k : Fin j, M (a k) (b k)

theorem tensorPowMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ℕ) :
    tensorPowMat j (1 : Matrix ι ι ℝ) = 1 := by
  ext a b
  simp only [tensorPowMat, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    exact Finset.prod_eq_one fun k _ => by simp
  · rw [if_neg hab]
    have hNe : ∃ k : Fin j, a k ≠ b k := by
      by_contra hAll; push_neg at hAll; exact hab (funext hAll)
    obtain ⟨k₀, hk₀⟩ := hNe
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

theorem tensorPowMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ℕ)
    (A C : Matrix ι ι ℝ) :
    tensorPowMat j (A * C) = tensorPowMat j A * tensorPowMat j C := by
  ext a c
  simp only [tensorPowMat, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Finite-dimensional real direct-sum moment algebra `⨁_{j=0}^r End_ℝ((Gate B)^{⊗ j})`. -/
abbrev MomentSpace (B : Type) (r : ℕ) :=
  ∀ j : Fin (r + 1), Matrix (Fin j.1 → GateCoord B) (Fin j.1 → GateCoord B) ℝ

/-- Degree-`r` moment representation `g ↦ ⨁_{j=0}^r ρ(g)^{⊗ j}` in `MomentSpace B r`. -/
def momentRep {B : Type} [Fintype B] [DecidableEq B] (r : ℕ) (g : Gate B) :
    MomentSpace B r :=
  fun j => tensorPowMat j.1 (conjActMat g)

theorem momentRep_one {B : Type} [Fintype B] [DecidableEq B] (r : ℕ) :
    momentRep r (1 : Gate B) = 1 := by
  funext j
  simp only [momentRep, Pi.one_apply, conjActMat_one, tensorPowMat_one]
  ext a b
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

theorem momentRep_mul {B : Type} [Fintype B] [DecidableEq B] (r : ℕ) (g₁ g₂ : Gate B) :
    momentRep r (g₁ * g₂) = momentRep r g₂ * momentRep r g₁ := by
  funext j
  simp only [momentRep, Pi.mul_apply, conjActMat_mul, tensorPowMat_mul]

/-! ## Section 2: Local `P`-Preserving Subgroup, Moment Algebra `𝒜_r(P)`, Stabilization & Separation -/

/-- A gate `g : Gate B` is site-local if it acts strictly on Alice+Bus or Bob+Bus. -/
def IsSiteLocalGate {B : Type} [Fintype B] [DecidableEq B] (g : Gate B) : Prop :=
  (∃ gA : SiteGate B, g = localLiftA gA) ∨ (∃ gB : SiteGate B, g = localLiftB gB)

theorem localLetter_isSiteLocalGate {B : Type} [Fintype B] [DecidableEq B]
    (l : LocalLetter B) : IsSiteLocalGate l.toMatrix := by
  cases l with
  | siteA gA => exact Or.inl ⟨gA, rfl⟩
  | siteB gB => exact Or.inr ⟨gB, rfl⟩

/-- A gate `g : Gate B` is a **local `P`-preserving unitary** if it is site-local, unitary, and
its signed conjugations `conjAct g` and `conjAct gᴴ` commute with `P`. -/
def IsLocalPreservingGate {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (g : Gate B) : Prop :=
  IsSiteLocalGate g ∧ (gᴴ * g = 1 ∧ g * gᴴ = 1) ∧
  (∀ Q : Gate B, P (conjAct g Q) = conjAct g (P Q) ∧ P (conjAct gᴴ Q) = conjAct gᴴ (P Q))

/-- The **local `P`-preserving subgroup** `G_loc(P) ⊆ Gate B` generated by all local `P`-preserving
unitaries. -/
inductive InLocalPreservingSubgroup {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Gate B → Prop
  | one : InLocalPreservingSubgroup P 1
  | gen {g : Gate B} : IsLocalPreservingGate P g → InLocalPreservingSubgroup P g
  | mul {g₁ g₂ : Gate B} :
      InLocalPreservingSubgroup P g₁ → InLocalPreservingSubgroup P g₂ →
      InLocalPreservingSubgroup P (g₁ * g₂)

theorem localCircuit_mem_localPreservingSubgroup {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (letters : List (LocalLetter B))
    (hPres : ∀ l ∈ letters, IsLocalPreservingGate P l.toMatrix) :
    InLocalPreservingSubgroup P (localCircuit letters) := by
  induction letters with
  | nil => exact InLocalPreservingSubgroup.one
  | cons l rest ih =>
    change InLocalPreservingSubgroup P (localCircuit rest * l.toMatrix)
    exact InLocalPreservingSubgroup.mul
      (ih fun l' hl' => hPres l' (List.mem_cons_of_mem l hl'))
      (InLocalPreservingSubgroup.gen (hPres l (List.mem_cons_self ..)))

/-- The real associative **degree-`r` local moment algebra** `𝒜_r(P) ⊆ MomentSpace B r` generated
by `{momentRep r g : IsLocalPreservingGate P g}`. -/
def localMomentAlg {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ) : Subalgebra ℝ (MomentSpace B r) :=
  Algebra.adjoin ℝ (momentRep r '' {g : Gate B | IsLocalPreservingGate P g})

theorem momentRep_mem_localMomentAlg_of_subgroup {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ) {g : Gate B}
    (hg : InLocalPreservingSubgroup P g) :
    momentRep r g ∈ localMomentAlg P r := by
  induction hg with
  | one =>
    rw [momentRep_one]
    exact (localMomentAlg P r).one_mem
  | gen hloc =>
    exact Algebra.subset_adjoin ⟨_, hloc, rfl⟩
  | mul _ _ ih₁ ih₂ =>
    rw [momentRep_mul]
    exact (localMomentAlg P r).mul_mem ih₂ ih₁

/-- Monotone depth-`k` real subspace `𝒜_r^{(k)}(P) ⊆ MomentSpace B r` starting from `ℝ • 1` and
multiplying on the left by `{momentRep r g : IsLocalPreservingGate P g}` (Codex's finite
span-stabilization algorithm). -/
def localMomentDepth {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ) : ℕ → Submodule ℝ (MomentSpace B r)
  | 0 => Submodule.span ℝ {(1 : MomentSpace B r)}
  | k + 1 =>
      localMomentDepth P r k ⊔
      ⨆ g : {g : Gate B // IsLocalPreservingGate P g},
        (localMomentDepth P r k).map (LinearMap.mulLeft ℝ (momentRep r g.1))

theorem localMomentDepth_mono_step {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r k : ℕ) :
    localMomentDepth P r k ≤ localMomentDepth P r (k + 1) :=
  le_sup_left

theorem localMomentDepth_mono {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    localMomentDepth P r k₁ ≤ localMomentDepth P r k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (localMomentDepth_mono_step P r _)

theorem localMomentDepth_eq_of_step_eq {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ) {k : ℕ}
    (hEq : localMomentDepth P r (k + 1) = localMomentDepth P r k) (m : ℕ) :
    localMomentDepth P r (k + m) = localMomentDepth P r k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change localMomentDepth P r ((k + m) + 1) = localMomentDepth P r k
    simp only [localMomentDepth, ih]
    exact hEq

theorem localMomentDepth_le_localMomentAlg {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r k : ℕ) :
    localMomentDepth P r k ≤ (localMomentAlg P r).toSubmodule := by
  induction k with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    exact (localMomentAlg P r).one_mem
  | succ k ih =>
    refine sup_le ih (iSup_le fun g => ?_)
    rintro _ ⟨M, hM, rfl⟩
    exact (localMomentAlg P r).mul_mem (Algebra.subset_adjoin ⟨g.1, g.2, rfl⟩) (ih hM)

/-- **Finite-Step Stabilization of the Degree-`r` Moment Algebra (Zero Word-Length Induction!):**
Because `MomentSpace B r` is finite-dimensional over `ℝ`, the left-multiplication span chain
`localMomentDepth P r k` stabilizes to the FULL associative algebra `(localMomentAlg P r).toSubmodule`
by step `k = Module.finrank ℝ (MomentSpace B r)` — bounding the basis word count uniformly
regardless of the lengths of `wordLetters` and `temporalLetters`! -/
theorem localMomentDepth_stabilizes {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ) :
    localMomentDepth P r (Module.finrank ℝ (MomentSpace B r)) = (localMomentAlg P r).toSubmodule := by
  let N := Module.finrank ℝ (MomentSpace B r)
  have hStab : ∃ k ≤ N, localMomentDepth P r (k + 1) = localMomentDepth P r k := by
    by_contra hAll
    push_neg at hAll
    have hGrow : ∀ m ≤ N + 1, m ≤ Module.finrank ℝ (localMomentDepth P r m) := by
      intro m hm
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hmN : m ≤ N := Nat.le_of_succ_le_succ hm
        have hLt : localMomentDepth P r m < localMomentDepth P r (m + 1) :=
          lt_of_le_of_ne (localMomentDepth_mono_step P r m) (Ne.symm (hAll m hmN))
        have hFinLt : Module.finrank ℝ (localMomentDepth P r m) <
            Module.finrank ℝ (localMomentDepth P r (m + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hLt
        have hPrev := ih (Nat.le_succ_of_le hmN)
        omega
    have hContra := hGrow (N + 1) le_rfl
    have hBound : Module.finrank ℝ (localMomentDepth P r (N + 1)) ≤ N :=
      Submodule.finrank_le _
    omega
  obtain ⟨k₀, hk₀N, hk₀Eq⟩ := hStab
  let V := localMomentDepth P r N
  have hVStep : localMomentDepth P r (N + 1) = V := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk₀N
    have h1 : localMomentDepth P r N = localMomentDepth P r k₀ := by
      rw [hm]; exact localMomentDepth_eq_of_step_eq P r hk₀Eq m
    have h2 : localMomentDepth P r (N + 1) = localMomentDepth P r k₀ := by
      rw [hm, add_assoc]; exact localMomentDepth_eq_of_step_eq P r hk₀Eq (m + 1)
    exact h2.trans h1.symm
  have hVOne : (1 : MomentSpace B r) ∈ V :=
    localMomentDepth_mono P r (Nat.zero_le N) (Submodule.subset_span rfl)
  have hVLeftGen : ∀ (g : Gate B), IsLocalPreservingGate P g →
      ∀ M ∈ V, momentRep r g * M ∈ V := by
    intro g hg M hM
    rw [← hVStep]
    exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem ⟨g, hg⟩ (Submodule.mem_map_of_mem hM))
  -- Show `V` is closed under multiplication by showing `{A : ∀ M ∈ V, A * M ∈ V}` is a subalgebra
  -- containing every generator `momentRep r g`!
  let S : Subalgebra ℝ (MomentSpace B r) :=
    { carrier := {A : MomentSpace B r | ∀ M ∈ V, A * M ∈ V}
      mul_mem' := fun {A₁ A₂} h₁ h₂ M hM => by
        change A₁ * A₂ * M ∈ V
        rw [mul_assoc]
        exact h₁ _ (h₂ M hM)
      one_mem' := fun M hM => by simpa only [one_mul] using hM
      add_mem' := fun {A₁ A₂} h₁ h₂ M hM => by
        change (A₁ + A₂) * M ∈ V
        rw [add_mul]
        exact V.add_mem (h₁ M hM) (h₂ M hM)
      zero_mem' := fun M _ => by
        change (0 : MomentSpace B r) * M ∈ V
        rw [zero_mul]
        exact V.zero_mem
      algebraMap_mem' := fun c M hM => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact V.smul_mem c hM }
  have hAlgLe : localMomentAlg P r ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hVLeftGen g hg
  apply le_antisymm
  · exact localMomentDepth_le_localMomentAlg P r N
  · intro A hA
    have hMem := hAlgLe hA (1 : MomentSpace B r) hVOne
    simpa only [mul_one] using hMem

/-- **Unconditional Endpoint Membership in `localMomentAlg P r`:**
If `IsInvariantSeedProjector Γ P` holds on a finite generator set `Γ` containing every letter of
`wordLetters` and `temporalLetters` (and every element of `Γ` is unitary), then BOTH
`momentRep r ctx.T` and `momentRep r (sharedTemporalOp ctx.LA ctx.LB)` lie in `localMomentAlg P r`
(and in `localMomentDepth P r (Module.finrank ℝ (MomentSpace B r))`) for EVERY degree `r : ℕ`! -/
theorem momentRep_endpoints_mem_of_invariantProjector {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hT : localCircuit wordLetters = ctx.T)
    (hD : localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB)
    (Γ : Finset (Gate B))
    (hΓUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hWMem : ∀ l ∈ wordLetters, l.toMatrix ∈ Γ)
    (hDMem : ∀ l ∈ temporalLetters, l.toMatrix ∈ Γ)
    (P : Gate B →ₗ[ℝ] Gate B) (hP : IsInvariantSeedProjector Γ P) (r : ℕ) :
    momentRep r ctx.T ∈ localMomentAlg P r ∧
    momentRep r (sharedTemporalOp ctx.LA ctx.LB) ∈ localMomentAlg P r := by
  have hPres (l : LocalLetter B) (hl : l.toMatrix ∈ Γ) : IsLocalPreservingGate P l.toMatrix :=
    ⟨localLetter_isSiteLocalGate l, hΓUnit l.toMatrix hl, hP.2.2.2 l.toMatrix hl⟩
  refine ⟨?_, ?_⟩
  · rw [← hT]
    exact momentRep_mem_localMomentAlg_of_subgroup P r
      (localCircuit_mem_localPreservingSubgroup P wordLetters fun l hl => hPres l (hWMem l hl))
  · rw [← hD]
    exact momentRep_mem_localMomentAlg_of_subgroup P r
      (localCircuit_mem_localPreservingSubgroup P temporalLetters fun l hl => hPres l (hDMem l hl))

/-- **Unconditional Separating Linear Functional Contradiction:**
Any real-linear functional `φ : MomentSpace B r →ₗ[ℝ] ℝ` vanishing on `localMomentAlg P r` and
nonzero on either `momentRep r D` or `momentRep r ctx.T` immediately refutes
`IsInvariantSeedProjector Γ P`! -/
theorem not_invariantProjector_of_momentAlg_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hT : localCircuit wordLetters = ctx.T)
    (hD : localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB)
    (Γ : Finset (Gate B))
    (hΓUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hWMem : ∀ l ∈ wordLetters, l.toMatrix ∈ Γ)
    (hDMem : ∀ l ∈ temporalLetters, l.toMatrix ∈ Γ)
    (P : Gate B →ₗ[ℝ] Gate B) (r : ℕ)
    (φ : MomentSpace B r →ₗ[ℝ] ℝ)
    (hVan : ∀ M ∈ localMomentAlg P r, φ M = 0)
    (hSep : φ (momentRep r (sharedTemporalOp ctx.LA ctx.LB)) ≠ 0 ∨ φ (momentRep r ctx.T) ≠ 0) :
    ¬ IsInvariantSeedProjector Γ P := by
  intro hP
  have hEnds := momentRep_endpoints_mem_of_invariantProjector ctx wordLetters temporalLetters
    hT hD Γ hΓUnit hWMem hDMem P hP r
  rcases hSep with hDne | hTne
  · exact hDne (hVan _ hEnds.2)
  · exact hTne (hVan _ hEnds.1)

/-! ## Section 3: Degree-1 Local-Commutant Intersection `𝒵_loc(P)` & Concrete Block Algebras -/

/-- Exact real-linear Bob-side sandwich operator `Q ↦ ((I_A ⊗ M_B) ⊗ I_Bus) * Q * ((I_A ⊗ N_B) ⊗ I_Bus)`.
Commutes automatically with `conjActLin (localLiftA gA)` for EVERY Alice-local gate `gA`! -/
def bobSand {B : Type} [Fintype B] [DecidableEq B] (M_B N_B : QMat) :
    Gate B →ₗ[ℝ] Gate B where
  toFun Q := (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Q *
    (((1 : QMat) ⊗ₖ N_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
  map_add' Q₁ Q₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Q := by
    simp only [RingHom.id_apply]
    change _ * ((r : ℂ) • Q) * _ = (r : ℂ) • (_ * Q * _)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact real-linear Alice-side sandwich operator `Q ↦ ((M_A ⊗ I_B) ⊗ I_Bus) * Q * ((N_A ⊗ I_B) ⊗ I_Bus)`.
Commutes automatically with `conjActLin (localLiftB gB)` for EVERY Bob-local gate `gB`! -/
def aliceSand {B : Type} [Fintype B] [DecidableEq B] (M_A N_A : QMat) :
    Gate B →ₗ[ℝ] Gate B where
  toFun Q := ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Q *
    ((N_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
  map_add' Q₁ Q₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Q := by
    simp only [RingHom.id_apply]
    change _ * ((r : ℂ) • Q) * _ = (r : ℂ) • (_ * Q * _)
    rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem localLiftA_comm_bobObs {B : Type} [Fintype B] [DecidableEq B]
    (gA : SiteGate B) (M_B : QMat) :
    localLiftA gA * (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  have hL :
      (localLiftA gA * (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
          ((a₁, b₁), m₁) ((a₂, b₂), m₂) =
        gA (a₁, m₁) (a₂, m₂) * M_B b₁ b₂ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((a₂, b₁), m₂)]
    · simp [Matrix.kroneckerMap_apply]
    · rintro ⟨⟨x, y⟩, z⟩ _ hne
      simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hy : b₁ = y
      · subst hy
        by_cases hx : x = a₂
        · subst hx
          by_cases hz : z = m₂
          · subst hz; exact (hne rfl).elim
          · simp [hz]
        · simp [hx]
      · simp [hy]
    · simp
  have hR :
      ((((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA)
          ((a₁, b₁), m₁) ((a₂, b₂), m₂) =
        M_B b₁ b₂ * gA (a₁, m₁) (a₂, m₂) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((a₁, b₂), m₁)]
    · simp [Matrix.kroneckerMap_apply]
    · rintro ⟨⟨x, y⟩, z⟩ _ hne
      simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hy : y = b₂
      · subst hy
        by_cases hx : a₁ = x
        · subst hx
          by_cases hz : m₁ = z
          · subst hz; exact (hne rfl).elim
          · simp [hz]
        · simp [hx]
      · simp [hy]
    · simp
  rw [hL, hR, mul_comm]

private theorem localLiftB_comm_aliceObs {B : Type} [Fintype B] [DecidableEq B]
    (gB : SiteGate B) (M_A : QMat) :
    localLiftB gB * ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftB gB := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  have hL :
      (localLiftB gB * ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
          ((a₁, b₁), m₁) ((a₂, b₂), m₂) =
        gB (b₁, m₁) (b₂, m₂) * M_A a₁ a₂ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((a₁, b₂), m₂)]
    · simp [Matrix.kroneckerMap_apply]
    · rintro ⟨⟨x, y⟩, z⟩ _ hne
      simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hx : a₁ = x
      · subst hx
        by_cases hy : y = b₂
        · subst hy
          by_cases hz : z = m₂
          · subst hz; exact (hne rfl).elim
          · simp [hz]
        · simp [hy]
      · simp [hx]
    · simp
  have hR :
      (((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftB gB)
          ((a₁, b₁), m₁) ((a₂, b₂), m₂) =
        M_A a₁ a₂ * gB (b₁, m₁) (b₂, m₂) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((a₂, b₁), m₁)]
    · simp [Matrix.kroneckerMap_apply]
    · rintro ⟨⟨x, y⟩, z⟩ _ hne
      simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hx : x = a₂
      · subst hx
        by_cases hy : b₁ = y
        · subst hy
          by_cases hz : m₁ = z
          · subst hz; exact (hne rfl).elim
          · simp [hz]
        · simp [hy]
      · simp [hx]
    · simp
  rw [hL, hR, mul_comm]

theorem comm_conjActLin_localLiftA_bobSand {B : Type} [Fintype B] [DecidableEq B]
    (gA : SiteGate B) (M_B N_B : QMat) :
    bobSand (B := B) M_B N_B * conjActLin (localLiftA gA) =
      conjActLin (localLiftA gA) * bobSand (B := B) M_B N_B := by
  apply LinearMap.ext; intro Q
  change (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      ((localLiftA gA)ᴴ * Q * localLiftA gA) *
      (((1 : QMat) ⊗ₖ N_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
    (localLiftA gA)ᴴ *
      ((((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Q *
        (((1 : QMat) ⊗ₖ N_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
      localLiftA gA
  have hAdj : (localLiftA gA)ᴴ * (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA gA)ᴴ := by
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact localLiftA_comm_bobObs gAᴴ M_B
  have hFwd := localLiftA_comm_bobObs gA N_B
  calc
    (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        ((localLiftA gA)ᴴ * Q * localLiftA gA) *
        (((1 : QMat) ⊗ₖ N_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
        = ((((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftA gA)ᴴ) * Q *
            (localLiftA gA * (((1 : QMat) ⊗ₖ N_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) := by
              simp only [Matrix.mul_assoc]
    _ = ((localLiftA gA)ᴴ * (((1 : QMat) ⊗ₖ M_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * Q *
          ((((1 : QMat) ⊗ₖ N_B) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA gA) := by
            rw [← hAdj, hFwd]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem comm_conjActLin_localLiftB_aliceSand {B : Type} [Fintype B] [DecidableEq B]
    (gB : SiteGate B) (M_A N_A : QMat) :
    aliceSand (B := B) M_A N_A * conjActLin (localLiftB gB) =
      conjActLin (localLiftB gB) * aliceSand (B := B) M_A N_A := by
  apply LinearMap.ext; intro Q
  change ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      ((localLiftB gB)ᴴ * Q * localLiftB gB) *
      ((N_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
    (localLiftB gB)ᴴ *
      (((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Q *
        ((N_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
      localLiftB gB
  have hAdj : (localLiftB gB)ᴴ * ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftB gB)ᴴ := by
    rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact localLiftB_comm_aliceObs gBᴴ M_A
  have hFwd := localLiftB_comm_aliceObs gB N_A
  calc
    ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        ((localLiftB gB)ᴴ * Q * localLiftB gB) *
        ((N_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
        = (((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (localLiftB gB)ᴴ) * Q *
            (localLiftB gB * ((N_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) := by
              simp only [Matrix.mul_assoc]
    _ = ((localLiftB gB)ᴴ * ((M_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * Q *
          (((N_A ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftB gB) := by
            rw [← hAdj, hFwd]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Commutant of all Alice-local `P`-preserving conjugations inside `Module.End ℝ (Gate B)`. -/
def localCommA {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Subalgebra ℝ (Module.End ℝ (Gate B)) where
  carrier := { Z | ∀ gA : SiteGate B, IsLocalPreservingGate P (localLiftA gA) →
    Z * conjActLin (localLiftA gA) = conjActLin (localLiftA gA) * Z }
  mul_mem' {Z₁ Z₂} h₁ h₂ gA hgA := by
    change (Z₁ * Z₂) * conjActLin (localLiftA gA) = conjActLin (localLiftA gA) * (Z₁ * Z₂)
    rw [mul_assoc, h₂ gA hgA, ← mul_assoc, h₁ gA hgA, mul_assoc]
  one_mem' _ _ := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ gA hgA := by
    change (Z₁ + Z₂) * conjActLin (localLiftA gA) = conjActLin (localLiftA gA) * (Z₁ + Z₂)
    rw [add_mul, mul_add, h₁ gA hgA, h₂ gA hgA]
  zero_mem' _ _ := by simp
  algebraMap_mem' c gA _ := Algebra.commutes c (conjActLin (localLiftA gA))

/-- Commutant of all Bob-local `P`-preserving conjugations inside `Module.End ℝ (Gate B)`. -/
def localCommB {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Subalgebra ℝ (Module.End ℝ (Gate B)) where
  carrier := { Z | ∀ gB : SiteGate B, IsLocalPreservingGate P (localLiftB gB) →
    Z * conjActLin (localLiftB gB) = conjActLin (localLiftB gB) * Z }
  mul_mem' {Z₁ Z₂} h₁ h₂ gB hgB := by
    change (Z₁ * Z₂) * conjActLin (localLiftB gB) = conjActLin (localLiftB gB) * (Z₁ * Z₂)
    rw [mul_assoc, h₂ gB hgB, ← mul_assoc, h₁ gB hgB, mul_assoc]
  one_mem' _ _ := by simp
  add_mem' {Z₁ Z₂} h₁ h₂ gB hgB := by
    change (Z₁ + Z₂) * conjActLin (localLiftB gB) = conjActLin (localLiftB gB) * (Z₁ + Z₂)
    rw [add_mul, mul_add, h₁ gB hgB, h₂ gB hgB]
  zero_mem' _ _ := by simp
  algebraMap_mem' c gB _ := Algebra.commutes c (conjActLin (localLiftB gB))

/-- **Local-Commutant Intersection Algebra `𝒵_loc(P) = Comm(ℒ_A(P)) ∩ Comm(ℒ_B(P))`:** -/
def localCommIntersection {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Subalgebra ℝ (Module.End ℝ (Gate B)) :=
  localCommA P ⊓ localCommB P

/-- Concrete basis-free Bob-block algebra `ℬ_A(P) = Alg(P, {bobSand M_B N_B})`. -/
def concreteBlockAlgA {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Subalgebra ℝ (Module.End ℝ (Gate B)) :=
  Algebra.adjoin ℝ ({P} ∪ { Z | ∃ M_B N_B : QMat, Z = bobSand M_B N_B })

/-- Concrete basis-free Alice-block algebra `ℬ_B(P) = Alg(P, {aliceSand M_A N_A})`. -/
def concreteBlockAlgB {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Subalgebra ℝ (Module.End ℝ (Gate B)) :=
  Algebra.adjoin ℝ ({P} ∪ { Z | ∃ M_A N_A : QMat, Z = aliceSand M_A N_A })

/-- Concrete intersection algebra `concreteZLoc P = ℬ_A(P) ∩ ℬ_B(P)` (tested directly over exact `ℚ`
in Phase 0A on Codex's 9-letter `t = 1/3` and scalar `t = 1/2` controls!). -/
def concreteZLoc {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) : Subalgebra ℝ (Module.End ℝ (Gate B)) :=
  concreteBlockAlgA P ⊓ concreteBlockAlgB P

theorem concreteBlockAlgA_le_localCommA {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) :
    concreteBlockAlgA P ≤ localCommA P := by
  refine Algebra.adjoin_le ?_
  rintro Z (rfl | ⟨M_B, N_B, rfl⟩)
  · intro gA hgA
    apply LinearMap.ext; intro Q
    exact (hgA.2.2 Q).1
  · intro gA _
    exact comm_conjActLin_localLiftA_bobSand gA M_B N_B

theorem concreteBlockAlgB_le_localCommB {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) :
    concreteBlockAlgB P ≤ localCommB P := by
  refine Algebra.adjoin_le ?_
  rintro Z (rfl | ⟨M_A, N_A, rfl⟩)
  · intro gB hgB
    apply LinearMap.ext; intro Q
    exact (hgB.2.2 Q).1
  · intro gB _
    exact comm_conjActLin_localLiftB_aliceSand gB M_A N_A

theorem concreteZLoc_le_localCommIntersection {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) :
    concreteZLoc P ≤ localCommIntersection P :=
  inf_le_inf (concreteBlockAlgA_le_localCommA P) (concreteBlockAlgB_le_localCommB P)

/-- Every `Z ∈ localCommIntersection P` commutes with `conjActLin g` for EVERY `g ∈ G_loc(P)`
(and in particular for BOTH `localCircuit wordLetters = ctx.T` and
`localCircuit temporalLetters = D`)! -/
theorem localCommIntersection_comm_subgroup {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) {Z : Module.End ℝ (Gate B)} (hZ : Z ∈ localCommIntersection P)
    {g : Gate B} (hg : InLocalPreservingSubgroup P g) :
    Z * conjActLin g = conjActLin g * Z := by
  induction hg with
  | one =>
    have hId : conjActLin (1 : Gate B) = 1 := by
      apply LinearMap.ext; intro Q; exact conjAct_one Q
    rw [hId, mul_one, one_mul]
  | gen hloc =>
    rcases hloc.1 with ⟨gA, rfl⟩ | ⟨gB, rfl⟩
    · exact hZ.1 gA hloc
    · exact hZ.2 gB hloc
  | @mul g₁ g₂ _ _ ih₁ ih₂ =>
    have hComp : conjActLin (g₁ * g₂) = conjActLin g₂ * conjActLin g₁ := by
      apply LinearMap.ext; intro Q; exact conjAct_mul g₁ g₂ Q
    rw [hComp, ← mul_assoc, ih₂, mul_assoc, ih₁, ← mul_assoc]

/-- **Explicit Degree-1 Functional Bridge (`[Z, conjActLin U] ≠ 0 ⇒ ∃ φ` on `MomentSpace B 1`):**
Any `Z ∈ localCommIntersection P` failing to commute with `conjActLin U` produces an EXPLICIT
degree-1 separating linear functional `φ : MomentSpace B 1 →ₗ[ℝ] ℝ` vanishing identically on ALL
of `localMomentAlg P 1` with `φ (momentRep 1 U) ≠ 0`! -/
theorem momentDeg1_sep_of_localCommIntersection {B : Type} [Fintype B] [DecidableEq B]
    (P : Gate B →ₗ[ℝ] Gate B) {Z : Module.End ℝ (Gate B)} (hZ : Z ∈ localCommIntersection P)
    (U : Gate B) (hNe : Z * conjActLin U ≠ conjActLin U * Z) :
    ∃ φ : MomentSpace B 1 →ₗ[ℝ] ℝ,
      (∀ M ∈ localMomentAlg P 1, φ M = 0) ∧ φ (momentRep 1 U) ≠ 0 := by
  let ZM : Matrix (GateCoord B) (GateCoord B) ℝ := gateLinMat Z
  let k1 : Fin 2 := ⟨1, by decide⟩
  have hZCommGen (g : Gate B) (hg : IsLocalPreservingGate P g) :
      ZM * conjActMat g = conjActMat g * ZM := by
    have hC := localCommIntersection_comm_subgroup P hZ (InLocalPreservingSubgroup.gen hg)
    calc
      ZM * conjActMat g = gateLinMat (Z.comp (conjActLin g)) := (gateLinMat_comp Z _).symm
      _ = gateLinMat ((conjActLin g).comp Z) := by rw [show Z.comp (conjActLin g) = (conjActLin g).comp Z from hC]
      _ = conjActMat g * ZM := gateLinMat_comp _ Z
  let e1 : (Fin 1 → GateCoord B) ≃ GateCoord B :=
    { toFun := fun f => f 0
      invFun := fun x _ => x
      left_inv := fun f => funext fun k => by fin_cases k; rfl
      right_inv := fun _ => rfl }
  let lift1 (M : Matrix (GateCoord B) (GateCoord B) ℝ) :
      Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ :=
    fun a b => M (a 0) (b 0)
  let Z1 : Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ := lift1 ZM
  have hTensor1 (M : Matrix (GateCoord B) (GateCoord B) ℝ) :
      tensorPowMat 1 M = lift1 M := by
    ext a b
    simp [tensorPowMat, lift1]
  have hMul1 (A C : Matrix (GateCoord B) (GateCoord B) ℝ) :
      lift1 A * lift1 C = lift1 (A * C) := by
    ext a b
    simp only [lift1, Matrix.mul_apply]
    exact Fintype.sum_equiv e1 (fun k => A (a 0) (k 0) * C (k 0) (b 0))
      (fun x => A (a 0) x * C x (b 0)) fun _ => rfl
  let Comm1 : Subalgebra ℝ (MomentSpace B 1) :=
    { carrier := { M : MomentSpace B 1 | Z1 * M k1 = M k1 * Z1 }
      mul_mem' {M₁ M₂} h₁ h₂ := by
        change Z1 * (M₁ k1 * M₂ k1) = (M₁ k1 * M₂ k1) * Z1
        rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
      one_mem' := by
        change Z1 * (1 : Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ) =
          (1 : Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ) * Z1
        rw [mul_one, one_mul]
      add_mem' {M₁ M₂} h₁ h₂ := by
        change Z1 * (M₁ k1 + M₂ k1) = (M₁ k1 + M₂ k1) * Z1
        rw [mul_add, add_mul, h₁, h₂]
      zero_mem' := by
        change Z1 * (0 : Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ) =
          (0 : Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ) * Z1
        rw [mul_zero, zero_mul]
      algebraMap_mem' c := by
        change Z1 * algebraMap ℝ (Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ) c =
          algebraMap ℝ (Matrix (Fin 1 → GateCoord B) (Fin 1 → GateCoord B) ℝ) c * Z1
        rw [Algebra.commutes] }
  have hAlgComm : localMomentAlg P 1 ≤ Comm1 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, hg, rfl⟩
    change lift1 ZM * tensorPowMat 1 (conjActMat g) = tensorPowMat 1 (conjActMat g) * lift1 ZM
    rw [hTensor1, hMul1, hMul1, hZCommGen g hg]
  have hNe1 : Z1 * (momentRep 1 U) k1 ≠ (momentRep 1 U) k1 * Z1 := by
    intro hEq
    apply hNe
    apply (gateLinMat_eq_iff _ _).mp
    change gateLinMat (Z.comp (conjActLin U)) = gateLinMat ((conjActLin U).comp Z)
    rw [gateLinMat_comp, gateLinMat_comp]
    ext i j
    have hEq' : lift1 ZM * tensorPowMat 1 (conjActMat U) = tensorPowMat 1 (conjActMat U) * lift1 ZM := hEq
    rw [hTensor1, hMul1, hMul1] at hEq'
    exact congrFun (congrFun hEq' (fun _ => i)) (fun _ => j)
  have hExists : ∃ a₀ b₀ : Fin 1 → GateCoord B,
      (Z1 * (momentRep 1 U) k1 - (momentRep 1 U) k1 * Z1) a₀ b₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    exact hNe1 (sub_eq_zero.mp (Matrix.ext fun a b => hAll a b))
  obtain ⟨a₀, b₀, hNZ⟩ := hExists
  let φ : MomentSpace B 1 →ₗ[ℝ] ℝ :=
    { toFun := fun M => (Z1 * M k1 - M k1 * Z1) a₀ b₀
      map_add' := fun M₁ M₂ => by
        simp only [Pi.add_apply, mul_add, add_mul, Matrix.sub_apply, Matrix.add_apply]
        ring
      map_smul' := fun c M => by
        simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
          Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] }
  refine ⟨φ, fun M hM => ?_, hNZ⟩
  have hCM : Z1 * M k1 = M k1 * Z1 := hAlgComm hM
  change (Z1 * M k1 - M k1 * Z1) a₀ b₀ = 0
  rw [hCM, sub_self, Matrix.zero_apply]

/-- Direct refutation of `IsInvariantSeedProjector Γ P` from any `Z ∈ localCommIntersection P`
(including any `Z ∈ concreteZLoc P`) failing to commute with `conjActLin D` or `conjActLin T`. -/
theorem not_invariantProjector_of_localCommIntersection_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hT : localCircuit wordLetters = ctx.T)
    (hD : localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB)
    (Γ : Finset (Gate B))
    (hΓUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (hWMem : ∀ l ∈ wordLetters, l.toMatrix ∈ Γ)
    (hDMem : ∀ l ∈ temporalLetters, l.toMatrix ∈ Γ)
    (P : Gate B →ₗ[ℝ] Gate B)
    (Z : Module.End ℝ (Gate B)) (hZ : Z ∈ localCommIntersection P)
    (hNe : Z * conjActLin (sharedTemporalOp ctx.LA ctx.LB) ≠
        conjActLin (sharedTemporalOp ctx.LA ctx.LB) * Z ∨
      Z * conjActLin ctx.T ≠ conjActLin ctx.T * Z) :
    ¬ IsInvariantSeedProjector Γ P := by
  rcases hNe with hDne | hTne
  · obtain ⟨φ, hVan, hSep⟩ := momentDeg1_sep_of_localCommIntersection P hZ _ hDne
    exact not_invariantProjector_of_momentAlg_sep ctx wordLetters temporalLetters hT hD
      Γ hΓUnit hWMem hDMem P 1 φ hVan (Or.inl hSep)
  · obtain ⟨φ, hVan, hSep⟩ := momentDeg1_sep_of_localCommIntersection P hZ _ hTne
    exact not_invariantProjector_of_momentAlg_sep ctx wordLetters temporalLetters hT hD
      Γ hΓUnit hWMem hDMem P 1 φ hVan (Or.inr hSep)

/-! ## Section 4: Support-Compatible Singular-`ω` Return (Zero `PosDef` Needed!) -/

private lemma posSemidef_diag_nonneg' {α : Type*} [Fintype α] [DecidableEq α]
    (Q : CMatrix α α) (hQ : Q.PosSemidef) (p : α) :
    0 ≤ (Q p p).re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 (Pi.single p 1)
  have hEval : star (Pi.single p (1 : ℂ)) ⬝ᵥ Q.mulVec (Pi.single p 1) = Q p p := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hEval] at h
  exact (RCLike.nonneg_iff.mp h).1

private lemma posSemidef_row_zero_of_diag_re_zero {α : Type*} [Fintype α] [DecidableEq α]
    (Q : CMatrix α α) (hQ : Q.PosSemidef) (i : α) (hDiag : (Q i i).re = 0) :
    ∀ j : α, Q i j = 0 := by
  have hQii : Q i i = 0 := by
    apply Complex.ext
    · exact hDiag
    · have hH := congrFun (congrFun hQ.isHermitian.eq i) i
      simp only [Matrix.conjTranspose_apply] at hH
      have him := congrArg Complex.im hH
      rw [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.zero_im]
      linarith
  intro j
  by_cases hij : i = j
  · subst hij; exact hQii
  · by_contra hNe
    let a : ℝ := Complex.normSq (Q i j)
    have haPos : 0 < a := Complex.normSq_pos.mpr hNe
    let b : ℝ := (Q j j).re
    let t : ℝ := (|b| + 1) / 2
    let c : ℂ := -star (Q i j)
    let v : α → ℂ := (t : ℂ) • (Pi.single i (1 : ℂ) : α → ℂ) + c • (Pi.single j (1 : ℂ) : α → ℂ)
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 v
    have hQji : Q j i = star (Q i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hQ.isHermitian.eq j) i).symm
    have hQjj_im : (Q j j).im = 0 := by
      have hH := congrFun (congrFun hQ.isHermitian.eq j) j
      simp only [Matrix.conjTranspose_apply] at hH
      have him := congrArg Complex.im hH
      rw [Complex.star_def, Complex.conj_im] at him
      linarith
    have hQjj : Q j j = (b : ℂ) := Complex.ext rfl (by simp [hQjj_im])
    have hMv (x : α) : Q.mulVec v x = (t : ℂ) * Q x i + c * Q x j := by
      simp only [v, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro y _ hy; simp [hy]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    have hEval : star v ⬝ᵥ Q.mulVec v = (((a * (b - 2 * t)) : ℝ) : ℂ) := by
      have hMul2 : Q i j * star (Q i j) = (a : ℂ) := by
        simpa [a] using Complex.mul_conj (Q i j)
      simp only [dotProduct, hMv, v, star_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp only [Pi.star_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, mul_zero, zero_add,
          hQii, hQji, hQjj, c, star_neg, star_star]
        have hStarT : star (t : ℂ) = (t : ℂ) := by simp
        rw [hStarT]
        push_cast
        linear_combination -2 * (t : ℂ) * hMul2 + (b : ℂ) * hMul2
      · intro x _ hx; simp [hx]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hEval] at hv
    have hRe : 0 ≤ a * (b - 2 * t) := by
      simpa using (RCLike.nonneg_iff.mp hv).1
    have hNeg : b - 2 * t < 0 := by
      dsimp only [t]
      linarith [le_abs_self b]
    have hProdNeg : a * (b - 2 * t) < 0 := mul_neg_of_pos_of_neg haPos hNeg
    linarith

/-- **PSD Trace-Orthogonality Law (No Faithfulness Required!):**
For ANY two positive semidefinite complex matrices `A, B`, `(A * B).trace = 0` forces `A * B = 0`! -/
theorem posSemidef_mul_eq_zero_of_trace_zero {α : Type*} [Fintype α] [DecidableEq α]
    (A C : CMatrix α α) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hTr : (A * C).trace = 0) : A * C = 0 := by
  let hH := hA.isHermitian
  let U : CMatrix α α := (hH.eigenvectorUnitary : CMatrix α α)
  have hU_r : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hSpec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  let Q : CMatrix α α := Uᴴ * C * U
  have hQ : Q.PosSemidef := hC.conjTranspose_mul_mul_same U
  have hTrEq : (A * C).trace = ∑ i : α, (hH.eigenvalues i : ℂ) * Q i i := by
    calc
      (A * C).trace = (U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * C)).trace := by
        conv_lhs => rw [hSpec]
        simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * C * U).trace :=
        Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Q).trace := by
        simp only [Q, Matrix.mul_assoc]
      _ = ∑ i : α, (hH.eigenvalues i : ℂ) * Q i i := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hSumZero : ∑ i : α, hH.eigenvalues i * (Q i i).re = 0 := by
    have hRe := congrArg Complex.re (hTrEq.symm.trans hTr)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hRe
    exact hRe
  have hEachZero (i : α) : hH.eigenvalues i * (Q i i).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hA.eigenvalues_nonneg k) (posSemidef_diag_nonneg' Q hQ k)).mp
      hSumZero i (Finset.mem_univ i)
  have hDQ : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Q = 0 := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.zero_apply]
    rcases mul_eq_zero.mp (hEachZero i) with hEig0 | hQ0
    · simp [hEig0]
    · rw [posSemidef_row_zero_of_diag_re_zero Q hQ i hQ0 j, mul_zero]
  calc
    A * C = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * C) * (U * Uᴴ) := by
      conv_lhs => rw [hSpec]
      rw [hU_r, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Q) * Uᴴ := by
      simp only [Q, Matrix.mul_assoc]
    _ = 0 := by rw [hDQ, Matrix.mul_zero, Matrix.zero_mul]

/-- **Support-Compatible Singular-`ω` PSD Exclusion (NO `ctx.ω.matrix.PosDef`!):**
For ANY `EquatorialMatchingContext ctx` (singular OR faithful!), any PSD `Q ∈ InOrbitPlusPerp ctx`
hitting the support of `ctx.ω.matrix` (`ctx.ω.matrix * Q ≠ 0`) immediately yields `False`! -/
theorem false_of_psd_support_hit {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Q : PMat) (hQ : Q.PosSemidef) (hHit : ctx.ω.matrix * Q ≠ 0)
    (hMem : InOrbitPlusPerp ctx Q) : False := by
  obtain ⟨M, N, hM, hN, hEq⟩ := hMem
  have hOmEq : IsEquatorial ctx.ω.matrix := equatorial_of_ctx ctx h
  have hOmDual : ctx.ω.matrix ∈ equatorialDual ctx := omega_mem_equatorialDual ctx h
  have hTr0 : (ctx.ω.matrix * Q).trace = 0 := by
    rw [hEq, Matrix.mul_add, Matrix.trace_add, hOmDual.2 M hM, hN.2 ctx.ω.matrix hOmEq, add_zero]
  exact hHit (posSemidef_mul_eq_zero_of_trace_zero ctx.ω.matrix Q ctx.ω.positive hQ hTr0)

/-- Corollary: ANY strictly positive-definite `Q.PosDef` in `InOrbitPlusPerp ctx` (such as `I_4`)
yields `False` for BOTH singular AND faithful `ω`! -/
theorem false_of_posDef_in_orbitPlusPerp_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Q : PMat) (hQ : Q.PosDef) (hMem : InOrbitPlusPerp ctx Q) : False := by
  refine false_of_psd_support_hit ctx h Q hQ.posSemidef ?_ hMem
  intro hZero
  have hDet : Q.det ≠ 0 := hQ.det_pos.ne'
  have hInv : ctx.ω.matrix = 0 := by
    have hUnit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hDet
    calc
      ctx.ω.matrix = ctx.ω.matrix * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hUnit, Matrix.mul_one]
      _ = (ctx.ω.matrix * Q) * Q⁻¹ := (Matrix.mul_assoc ..).symm
      _ = 0 := by rw [hZero, Matrix.zero_mul]
  have hTr := ctx.ω.trace_one
  rw [hInv, Matrix.trace_zero] at hTr
  exact zero_ne_one hTr

/-- If `R * (M ⊗ I) = 0`, then `sliceA_r3 R O * M = 0` for EVERY Bob observable `O : QMat`! -/
theorem sliceA_r3_mul_right_eq_zero_of_mul_kron_one (R : PMat) (M O : QMat)
    (hZero : R * (M ⊗ₖ (1 : QMat)) = 0) :
    sliceA_r3 R O * M = 0 := by
  ext a₁ a₃
  simp only [Matrix.mul_apply, sliceA_r3, Matrix.zero_apply, Finset.sum_mul]
  have hComm :
      (∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit,
        R (a₁, b₁) (a₂, b₂) * O b₂ b₁ * M a₂ a₃) =
      ∑ b₁ : Qubit, ∑ b₂ : Qubit, O b₂ b₁ * ∑ a₂ : Qubit, R (a₁, b₁) (a₂, b₂) * M a₂ a₃ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => by ring
  rw [hComm]
  refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
  have hInner : ∑ a₂ : Qubit, R (a₁, b₁) (a₂, b₂) * M a₂ a₃ = 0 := by
    have hEnt := congrFun (congrFun hZero (a₁, b₁)) (a₃, b₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.zero_apply] at hEnt
    have hSimp :
        (∑ a₂ : Qubit, ∑ b' : Qubit, R (a₁, b₁) (a₂, b') * (M a₂ a₃ * (if b' = b₂ then (1 : ℂ) else 0))) =
        ∑ a₂ : Qubit, R (a₁, b₁) (a₂, b₂) * M a₂ a₃ := by
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    exact hSimp.symm.trans hEnt
  rw [hInner, mul_zero]

/-- Bob mirror: if `R * (I ⊗ M) = 0`, then `sliceA_r3 (swap R) O * M = 0` for EVERY Alice observable `O`! -/
theorem sliceB_r3_mul_right_eq_zero_of_mul_one_kron {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (M O : QMat)
    (hZero : ctx.ω.matrix * ((1 : QMat) ⊗ₖ M) = 0) :
    sliceA_r3 ctx.swap.ω.matrix O * M = 0 := by
  have hSwapZero : ctx.swap.ω.matrix * (M ⊗ₖ (1 : QMat)) = 0 := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    have hEnt := congrFun (congrFun hZero (a₁, b₁)) (a₂, b₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.zero_apply, QuantumContext.swap, Density.reindex,
      Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.coe_prodComm, Prod.swap_prod_mk] at hEnt ⊢
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_).trans hEnt
    ring
  exact sliceA_r3_mul_right_eq_zero_of_mul_kron_one ctx.swap.ω.matrix M O hSwapZero

/-- **Slice-Surjectivity Alice-Local PSD Exclusion (Works for ALL Singular AND Faithful Rank-3 `ω`!):**
Every nonzero PSD Alice-local effect `M_A ⊗ I_B ∈ InOrbitPlusPerp ctx` hits the support of
`ctx.ω.matrix` because `sliceA(ω, O) = I_2` for some `O`! -/
theorem false_of_aliceLocal_psd_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (M_A : QMat) (hM : M_A.PosSemidef) (hNe : M_A ≠ 0)
    (hMem : InOrbitPlusPerp ctx (M_A ⊗ₖ (1 : QMat))) : False := by
  have hPSD : (M_A ⊗ₖ (1 : QMat)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.1.eq,
      Matrix.conjTranspose_one], fun x => ?_⟩
    have hSplit : star x ⬝ᵥ (M_A ⊗ₖ (1 : QMat)).mulVec x =
        (star (fun a => x (a, 0)) ⬝ᵥ M_A.mulVec (fun a => x (a, 0))) +
        (star (fun a => x (a, 1)) ⬝ᵥ M_A.mulVec (fun a => x (a, 1))) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Fin.sum_univ_two, Matrix.one_apply, Pi.star_apply]
      simp; ring
    rw [hSplit]
    exact add_nonneg (hM.2 _) (hM.2 _)
  refine false_of_psd_support_hit ctx h (M_A ⊗ₖ (1 : QMat)) hPSD ?_ hMem
  intro hZero
  obtain ⟨O, hO⟩ := (h.sliceA (1 : QMat)).mpr rfl
  have hM0 := sliceA_r3_mul_right_eq_zero_of_mul_kron_one ctx.ω.matrix M_A O hZero
  change sliceA_r3 ctx.ω.matrix O = 1 at hO
  rw [hO, Matrix.one_mul] at hM0
  exact hNe hM0

/-- **Slice-Surjectivity Bob-Local PSD Exclusion (Works for ALL Singular AND Faithful Rank-3 `ω`!):** -/
theorem false_of_bobLocal_psd_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (M_B : QMat) (hM : M_B.PosSemidef) (hNe : M_B ≠ 0)
    (hMem : InOrbitPlusPerp ctx ((1 : QMat) ⊗ₖ M_B)) : False := by
  have hPSD : ((1 : QMat) ⊗ₖ M_B).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.1.eq,
      Matrix.conjTranspose_one], fun x => ?_⟩
    have hSplit : star x ⬝ᵥ ((1 : QMat) ⊗ₖ M_B).mulVec x =
        (star (fun b => x (0, b)) ⬝ᵥ M_B.mulVec (fun b => x (0, b))) +
        (star (fun b => x (1, b)) ⬝ᵥ M_B.mulVec (fun b => x (1, b))) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Fin.sum_univ_two, Matrix.one_apply, Pi.star_apply]
      simp
    rw [hSplit]
    exact add_nonneg (hM.2 _) (hM.2 _)
  refine false_of_psd_support_hit ctx h ((1 : QMat) ⊗ₖ M_B) hPSD ?_ hMem
  intro hZero
  obtain ⟨O, hO⟩ := (h.sliceB (1 : QMat)).mpr rfl
  have hM0 := sliceB_r3_mul_right_eq_zero_of_mul_one_kron ctx M_B O hZero
  change sliceA_r3 ctx.swap.ω.matrix O = 1 at hO
  rw [hO, Matrix.one_mul] at hM0
  exact hNe hM0

/-- **Sharp Alice-Local Projection-Norm-`≥ 1/2` Exclusion WITHOUT `ctx.ω.matrix.PosDef`!** -/
theorem false_of_aliceLocal_proj_ge_half_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (p : Fin 3 → ℝ) (hpV : p ∈ aliceLocalEffectSubspace ctx)
    (hpOrth : ∀ u ∈ aliceLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0)
    (hGe : (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) : False := by
  obtain ⟨v, hvV, hvNe, hv0, hDet⟩ :=
    (exists_nonzero_local_psd_iff_proj_norm_ge_half _ p hpV hpOrth).mpr hGe
  exact false_of_aliceLocal_psd_singular ctx h (pauli3Comb v)
    ((pauli3Comb_posSemidef_iff v).mpr ⟨hv0, hDet⟩)
    ((pauli3Comb_ne_zero_iff v).mpr hvNe) hvV

/-- **Sharp Bob-Local Projection-Norm-`≥ 1/2` Exclusion WITHOUT `ctx.ω.matrix.PosDef`!** -/
theorem false_of_bobLocal_proj_ge_half_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (p : Fin 3 → ℝ) (hpV : p ∈ bobLocalEffectSubspace ctx)
    (hpOrth : ∀ u ∈ bobLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0)
    (hGe : (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) : False := by
  obtain ⟨v, hvV, hvNe, hv0, hDet⟩ :=
    (exists_nonzero_local_psd_iff_proj_norm_ge_half _ p hpV hpOrth).mpr hGe
  exact false_of_bobLocal_psd_singular ctx h (pauli3Comb v)
    ((pauli3Comb_posSemidef_iff v).mpr ⟨hv0, hDet⟩)
    ((pauli3Comb_ne_zero_iff v).mpr hvNe) hvV

/-- **Determinant Obstruction on `equatorialDual ctx` WITHOUT `ctx.ω.matrix.PosDef`!** -/
theorem false_of_det_zero_on_dual_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hDet0 : ∀ R ∈ equatorialDual ctx, Matrix.det (equatorialCoeff R) = 0) : False :=
  det_equatorialCoeff_ne_zero_of_ctx ctx h (hDet0 ctx.ω.matrix (omega_mem_equatorialDual ctx h))

/-- **Determinant Obstruction on `signedEquatorialDual Γ Xfam` (= `ker M`) WITHOUT `PosDef`!** -/
theorem false_of_det_zero_on_signedDual_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {ι : Type*} (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Xfam : ι → CMatrix (Bus B) (Bus B))
    (hXK : ∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b))
    (hXh : ∀ b, (Xfam b).IsHermitian)
    (hDet0 : ∀ R ∈ signedEquatorialDual Γ Xfam, Matrix.det (equatorialCoeff R) = 0) : False :=
  det_equatorialCoeff_ne_zero_of_ctx ctx h
    (hDet0 ctx.ω.matrix
      (equatorialDual_subset_signedEquatorialDual ctx Γ hΓ Xfam hXK hXh
        (omega_mem_equatorialDual ctx h)))

/-- **Singular-Compatible Invariant-Projector Exclusion (Uses ONLY `R.PosSemidef ∧ R.trace = 1 ∧ det C(R) ≠ 0`!):** -/
theorem false_of_no_invariantProjector_semidef_invertible
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] {ι : Type*}
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Xfam : ι → CMatrix (Bus B) (Bus B))
    (hXK : ∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b))
    (hXh : ∀ b, (Xfam b).IsHermitian)
    (hNoProj : ∀ (R : PMat), IsEquatorial R → R.PosSemidef → R.trace = 1 →
      Matrix.det (equatorialCoeff R) ≠ 0 →
      ¬ ∃ P : Gate B →ₗ[ℝ] Gate B, IsInvariantSeedProjector Γ P ∧ ∀ b : ι, P (R ⊗ₖ Xfam b) = 0) :
    False := by
  have hOmEq : IsEquatorial ctx.ω.matrix := equatorial_of_ctx ctx h
  have hOmDet : Matrix.det (equatorialCoeff ctx.ω.matrix) ≠ 0 := det_equatorialCoeff_ne_zero_of_ctx ctx h
  have hOmDual : ctx.ω.matrix ∈ signedEquatorialDual Γ Xfam :=
    equatorialDual_subset_signedEquatorialDual ctx Γ hΓ Xfam hXK hXh (omega_mem_equatorialDual ctx h)
  have hUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg => ctx.hG_unit g (hΓ g hg)
  exact hNoProj ctx.ω.matrix hOmEq ctx.ω.positive ctx.ω.trace_one hOmDet
    ((mem_signedEquatorialDual_iff_exists_invariantProjector Γ hUnit Xfam ctx.ω.matrix hOmEq).mp hOmDual)

/-! ## Section 5: Unified Master Consumer (`V2.V.ROWS.Q.3.EQ_EQ`, Arbitrary Finite `B`, Singular & Faithful `ω`) -/

/-- **Unified Master Local-Subgroup Moment-Separation & Singular-Support Consumer (`V2.V.ROWS.Q.3.EQ_EQ`):**
Starts from a literal `.quantum` headline model `m`, invokes `quantum_model_to_context_with_temporal_word`
to expose BOTH `wordLetters` (`w_T`) and `temporalLetters` (`w_D`) on arbitrary finite nonempty
`B = Fin rest`, sets `Γ := (wordLetters ++ temporalLetters).map LocalLetter.toMatrix |>.toFinset`,
and dispatches ALL FIVE exclusion pathways directly into the unchanged native headline negation
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` — **WITHOUT requiring
`ctx.ω.matrix.PosDef`**!

The five pathways are:
1. **Finite-Degree Moment-Algebra Functional Separation (`𝒜_r(P)`):** For every admissible `(R, P)`
   (`R ⪰ 0, Tr R = 1, det C(R) ≠ 0`, `P` fixing native seeds & killing `{R ⊗ X_b}`), there exists
   some degree `r` and linear functional `φ : MomentSpace (Fin rest) r →ₗ[ℝ] ℝ` vanishing on
   `localMomentAlg P r` with `φ (momentRep r D) ≠ 0 ∨ φ (momentRep r ctx.T) ≠ 0`.
2. **Degree-1 Local-Commutant Intersection (`𝒵_loc(P)`) Commutator Separation:** For every such
   `(R, P)`, there exists `Z ∈ localCommIntersection P` (e.g. `Z ∈ concreteZLoc P`) failing to
   commute with `conjActLin D` or `conjActLin ctx.T`.
3. **Support-Compatible PSD Witness:** `∃ Q, Q.PosSemidef ∧ ctx.ω.matrix * Q ≠ 0 ∧ InOrbitPlusPerp ctx Q`.
4. **Sharp Local PSD Norm-`≥ 1/2` Certificate** on Alice OR Bob (valid even for singular rank-3 `ω`!).
5. **Determinant Obstruction on `signedEquatorialDual Γ Xfam`** (`det C|_L ≡ 0`, valid even for singular `ω`!). -/
theorem quantum_strict_b2_r3_eq_eq_moment_sep_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ∃ (_ : EquatorialMatchingContext ctx) (ι : Type) (Xfam : ι → CMatrix (Bus (Fin rest)) (Bus (Fin rest))),
          (∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b)) ∧
          (∀ b, (Xfam b).IsHermitian) ∧
          let Γ : Finset (Gate (Fin rest)) :=
            ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset
          ((∀ (R : PMat) (P : Gate (Fin rest) →ₗ[ℝ] Gate (Fin rest)),
              IsEquatorial R → R.PosSemidef → R.trace = 1 → Matrix.det (equatorialCoeff R) ≠ 0 →
              (∀ O ∈ seedSubspace, P O = O) → (∀ b, P (R ⊗ₖ Xfam b) = 0) →
              ∃ (r : ℕ) (φ : MomentSpace (Fin rest) r →ₗ[ℝ] ℝ),
                (∀ M ∈ localMomentAlg P r, φ M = 0) ∧
                (φ (momentRep r (sharedTemporalOp ctx.LA ctx.LB)) ≠ 0 ∨ φ (momentRep r ctx.T) ≠ 0)) ∨
           (∀ (R : PMat) (P : Gate (Fin rest) →ₗ[ℝ] Gate (Fin rest)),
              IsEquatorial R → R.PosSemidef → R.trace = 1 → Matrix.det (equatorialCoeff R) ≠ 0 →
              (∀ O ∈ seedSubspace, P O = O) → (∀ b, P (R ⊗ₖ Xfam b) = 0) →
              ∃ (Z : Module.End ℝ (Gate (Fin rest))), Z ∈ localCommIntersection P ∧
                (Z * conjActLin (B := Fin rest) (sharedTemporalOp ctx.LA ctx.LB) ≠
                  conjActLin (B := Fin rest) (sharedTemporalOp ctx.LA ctx.LB) * Z ∨
                Z * conjActLin (B := Fin rest) ctx.T ≠ conjActLin (B := Fin rest) ctx.T * Z)) ∨
           (∃ Q : PMat, Q.PosSemidef ∧ ctx.ω.matrix * Q ≠ 0 ∧ InOrbitPlusPerp ctx Q) ∨
           (∃ p : Fin 3 → ℝ, p ∈ aliceLocalEffectSubspace ctx ∧
              (∀ u ∈ aliceLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0) ∧
              (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ∨
           (∃ p : Fin 3 → ℝ, p ∈ bobLocalEffectSubspace ctx ∧
              (∀ u ∈ bobLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0) ∧
              (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ∨
           (∀ R ∈ signedEquatorialDual Γ Xfam, Matrix.det (equatorialCoeff R) = 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hWMemG, hDMemG,
    hT, hD, _, _⟩ := quantum_model_to_context_with_temporal_word kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, ι, Xfam, hXK, hXh, hCases⟩ :=
    hBranch rest hrest e ctx wordLetters temporalLetters hOrder hω hWMemG hDMemG hT hD
  let Γ : Finset (Gate (Fin rest)) :=
    ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset
  have hΓG : ∀ g ∈ Γ, g ∈ ctx.G := by
    intro g hg
    rw [List.mem_toFinset, List.mem_map] at hg
    obtain ⟨l, hl, rfl⟩ := hg
    rcases List.mem_append.mp hl with hlW | hlD
    · exact hWMemG l hlW
    · exact hDMemG l hlD
  have hΓUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg => ctx.hG_unit g (hΓG g hg)
  have hWMem : ∀ l ∈ wordLetters, l.toMatrix ∈ Γ := fun l hl =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_append_left _ hl, rfl⟩)
  have hDMem : ∀ l ∈ temporalLetters, l.toMatrix ∈ Γ := fun l hl =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩)
  exfalso
  rcases hCases with hMom | hZLoc | ⟨Q, hQ, hHit, hMem⟩ | ⟨p, hpV, hpO, hGe⟩ | ⟨p, hpV, hpO, hGe⟩ | hDet0
  · refine false_of_no_invariantProjector_semidef_invertible ctx h Γ hΓG Xfam hXK hXh ?_
    rintro R hEq hPSD hTr hDet ⟨P, hP, hKill⟩
    obtain ⟨r, φ, hVan, hSep⟩ := hMom R P hEq hPSD hTr hDet hP.2.2.1 hKill
    exact not_invariantProjector_of_momentAlg_sep ctx wordLetters temporalLetters hT hD
      Γ hΓUnit hWMem hDMem P r φ hVan hSep hP
  · refine false_of_no_invariantProjector_semidef_invertible ctx h Γ hΓG Xfam hXK hXh ?_
    rintro R hEq hPSD hTr hDet ⟨P, hP, hKill⟩
    obtain ⟨Z, hZ, hNe⟩ := hZLoc R P hEq hPSD hTr hDet hP.2.2.1 hKill
    exact not_invariantProjector_of_localCommIntersection_sep ctx wordLetters temporalLetters hT hD
      Γ hΓUnit hWMem hDMem P Z hZ hNe hP
  · exact false_of_psd_support_hit ctx h Q hQ hHit hMem
  · exact false_of_aliceLocal_proj_ge_half_singular ctx h p hpV hpO hGe
  · exact false_of_bobLocal_proj_ge_half_singular ctx h p hpV hpO hGe
  · exact false_of_det_zero_on_signedDual_singular ctx h Γ hΓG Xfam hXK hXh hDet0

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMomentSep
