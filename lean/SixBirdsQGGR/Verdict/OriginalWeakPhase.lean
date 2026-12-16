import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalPositiveWitness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Exact original nonzero weak phase control, constructed from P6196.
The selected mediator is |0><0|, while every AB density and every normalized
complex target vary independently. The three native letters are AG/BG/AG;
the full returned AB unitary at this fixed product-M regime is derived below.
No zero-force substitution or universal-mediator-preparation claim is made.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalWeakPhase
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

def z : ℂ := (1+Complex.I/100)/(1-Complex.I/100)
def root : ℝ := Real.sqrt 10001
def coupling : ℝ := 2/root
def c : ℝ := 100/root
def s : ℝ := 1/root
def angle : ℝ := Complex.arg z
theorem root_pos : 0<root := Real.sqrt_pos.mpr (by norm_num)
theorem root_sq : root^2=10001 := Real.sq_sqrt (by norm_num)
theorem root_gt_100 : 100<root := by nlinarith [root_pos,root_sq]
theorem coupling_pos : 0<coupling := div_pos (by norm_num) root_pos
theorem coupling_ne : coupling≠0 := ne_of_gt coupling_pos
theorem z_closed : z=(9999/10001 : ℂ)+(200/10001 : ℂ)*Complex.I := by
  apply Complex.ext <;>
    norm_num [z,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
theorem z_im_pos : 0<z.im := by rw [z_closed]; norm_num
theorem z_ne_one : z≠1 := by
  intro h
  have hi := congrArg Complex.im h
  have hp := z_im_pos
  rw [hi] at hp
  norm_num at hp
theorem z_unit : z*star z=1 := by
  simp only [z_closed]
  apply Complex.ext <;>
    norm_num [map_add,map_mul,map_div₀,map_ofNat,Complex.mul_re,Complex.mul_im]
theorem z_norm : ‖z‖=1 := by
  have h : ‖z‖^2=1 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,z_closed]
    norm_num [Complex.mul_re,Complex.mul_im]
  nlinarith [norm_nonneg z]
theorem coupling_norm : ‖z-1‖=coupling := by
  have hn : ‖z-1‖^2=4/10001 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,z_closed]
    norm_num [Complex.mul_re,Complex.mul_im]
  have hc : coupling^2=4/10001 := by
    dsimp [coupling]
    rw [div_pow,root_sq]
    norm_num
  nlinarith [norm_nonneg (z-1),coupling_pos]
theorem angle_exp : Complex.exp ((angle : ℂ)*Complex.I)=z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [z_norm,Complex.ofReal_one,one_mul] at h
  exact h
theorem angle_pos : 0<angle := by
  have hp : 0≤angle := Complex.arg_nonneg_iff.mpr z_im_pos.le
  have hn : angle≠0 := by
    intro h
    have he := angle_exp
    rw [h] at he
    apply z_ne_one
    simpa using he.symm
  exact lt_of_le_of_ne hp (Ne.symm hn)
theorem circle : c^2+s^2=1 := by
  dsimp [c,s]
  simp only [div_pow,root_sq]
  norm_num
theorem c_nonneg : 0≤c := div_nonneg (by norm_num) root_pos.le
theorem c_le_one : c≤1 := by
  dsimp [c]
  rw [div_le_one root_pos]
  exact root_gt_100.le
theorem s_pos : 0<s := div_pos (by norm_num) root_pos
theorem q_square : (UniformPhase.q c s)^2=z := by
  have hq : UniformPhase.q c s=((100 : ℂ)+Complex.I)/(root : ℂ) := by
    simp only [UniformPhase.q,c,s,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one]
    ring
  have hr : (root : ℂ)^2=10001 := by exact_mod_cast root_sq
  rw [hq,div_pow,hr,z_closed]
  apply Complex.ext <;> norm_num [pow_two,Complex.mul_re,Complex.mul_im]
theorem coupling_margin : coupling+(1/1000 : ℝ)≤1/40 := by
  have hb : coupling<1/50 := by
    dsimp [coupling]
    rw [div_lt_iff₀ root_pos]
    nlinarith [root_gt_100]
  nlinarith
theorem negativity_margin : 1/(2*root)+(1/1000 : ℝ)≤1/100 := by
  have hb : 1/(2*root)<(1/200 : ℝ) := by
    rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) root_pos)]
    nlinarith [root_gt_100]
  nlinarith

def sigma : Density Process.Qubit := Density.basis 0
theorem sigma_entry (i j : Process.Qubit) : sigma.matrix i j=if i=0 ∧ j=0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sigma,Density.basis_matrix,Matrix.single_apply]
theorem sigma_offdiag (i j : Process.Qubit) (h : i≠j) : sigma.matrix i j=0 := by
  rw [sigma_entry]
  split_ifs with hh
  · exact False.elim (h (hh.1.trans hh.2.symm))
  · rfl
def phaseDiagonal : CMatrix Process.Qubit Process.Qubit := Matrix.diagonal (fun m => if m=0 then 1 else z)
theorem phaseDiagonal_valid : IsEncoding phaseDiagonal := by
  change phaseDiagonalᴴ*phaseDiagonal=1
  simp only [phaseDiagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply,Matrix.one_apply,Pi.star_apply]
  change star z*z=1
  exact (mul_comm _ _).trans z_unit
def phaseSwitch (b : Process.Qubit) : CMatrix Process.Qubit Process.Qubit := if b=0 then 1 else phaseDiagonal
theorem phaseSwitch_valid (b : Process.Qubit) : IsEncoding (phaseSwitch b) := by
  dsimp [phaseSwitch]
  split_ifs
  · simp [IsEncoding]
  · exact phaseDiagonal_valid
def alphabet : ProcessEmbedding.NativeAlphabet (Fin 2) Process.Qubit where
  lab k := if k=0 then .a else .b
  operation k := if k=0 then PositiveBusBridge.alphabet.operation 1 else ControlledSchur.controlled phaseSwitch
  unitary k := by
    split_ifs
    · exact PositiveBusBridge.alphabet.unitary 1
    · exact ControlledSchur.controlled_isometry _ phaseSwitch_valid
def word : List (Fin 2) := [0,1,0]
def nativePhase (i : Classification.Path × Process.Qubit) : ℂ :=
  if i.1.2=0 then 1 else if i.1.1=i.2 then 1 else z
def phaseAB (x : Classification.Path) : ℂ := if x=(1,1) then z else 1
def gate : CMatrix Classification.Path Classification.Path := Matrix.diagonal phaseAB
theorem phaseAB_unit (x : Classification.Path) : star (phaseAB x)*phaseAB x=1 := by
  dsimp [phaseAB]
  split_ifs
  · exact (mul_comm _ _).trans z_unit
  · simp
theorem gate_valid : IsEncoding gate := by
  change gateᴴ*gate=1
  simp only [gate,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply,Matrix.one_apply,if_pos rfl,Pi.star_apply]
    exact phaseAB_unit i
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
theorem nativePhase_zero (x : Classification.Path) : nativePhase (x,0)=phaseAB x := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> rfl
theorem global_A : ProcessEmbedding.globalOperation alphabet 0=
    ControlledSchur.controlled (fun x : Classification.Path => RetainedQubitFamilies.xSwitch x.1) :=
  ag_dictionary _
theorem global_B : ProcessEmbedding.globalOperation alphabet 1=
    ControlledSchur.controlled (fun x : Classification.Path => phaseSwitch x.2) := bg_dictionary _
theorem local_branch (x : Classification.Path) :
    RetainedQubitFamilies.xSwitch x.1*phaseSwitch x.2*RetainedQubitFamilies.xSwitch x.1=
      Matrix.diagonal (fun m => nativePhase (x,m)) := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [RetainedQubitFamilies.xSwitch,phaseSwitch,phaseDiagonal,nativePhase,
      Classification.pauliX,Matrix.mul_apply,Matrix.one_apply,Matrix.diagonal_apply,Fin.sum_univ_two]
/-- Complete native operator on BOTH M sectors; only its fixed-|0> return is
later used. No equality to gate tensor I on arbitrary M is asserted. -/
theorem native_operator : ProcessEmbedding.circuit alphabet word=Matrix.diagonal nativePhase := by
  change ((1*ProcessEmbedding.globalOperation alphabet 0)*ProcessEmbedding.globalOperation alphabet 1)*
    ProcessEmbedding.globalOperation alphabet 0=_
  simp only [Matrix.one_mul,global_A,global_B,ControlledSchur.controlled_mul]
  have hb : (fun x : Classification.Path =>
      (RetainedQubitFamilies.xSwitch x.1*phaseSwitch x.2)*RetainedQubitFamilies.xSwitch x.1)=
      (fun x => Matrix.diagonal (fun m => nativePhase (x,m))) := funext local_branch
  rw [hb]
  ext ⟨x,m⟩ ⟨y,n⟩
  by_cases hxy : x=y <;> by_cases hmn : m=n <;>
    simp [ControlledSchur.controlled,Matrix.diagonal_apply,Prod.mk.injEq,hxy,hmn]

abbrev core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,2,alphabet,word,none,.shared 1 PositiveBusBridge.layout,.quantum⟩
def force : ForceSource := ⟨coupling,1,1,1,fun r => -coupling/r,1⟩
def queryOfOld : Query PositiveBusBridge.core → Query core
  | .native E => .native E
  | .order E => .order E
def point : FrozenCarrier.Preparation core :=
  ⟨Classification.productInput,sigma,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩
def generator (k : Fin 2) := if k=0 then PositivePackage.Physics.xGenerator else -PositivePackage.Physics.zGenerator
def duration (k : Fin 2) : ℝ := if k=0 then Real.pi/coupling else angle/coupling
def model : Model where
  core := core
  point := point
  domain := ⟨none,none,some sigma,false⟩
  referenceMediator := sigma
  temporal := OriginalNullWitness.temporal
  temporalWord := []
  force := force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator := generator
  gravityCode _ := true
  duration := duration
  contextCount := 0
  contexts := Fin.elim0
  menu := PositivePackage.Frame.menu.map queryOfOld
  capacity := 32768
def row (kappa : Comparator) : Row := ⟨.neg,.seqAGBG,.neg,.neg,.neg,kappa⟩
theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1,p.mediator.matrix i j)=p.mediator.matrix i j
  simp
theorem allowed_iff (p : FrozenCarrier.Preparation core) : allowed model p ↔ p.mediator=sigma := by
  change (True ∧ True ∧ p.mediator=sigma ∧ True ∧ (false=true → _)) ↔ _
  constructor
  · intro h
    exact h.2.2.1
  · intro h
    exact ⟨trivial,trivial,h,trivial,by intro hf; cases hf⟩
theorem mediator_fixed (p : Preparation model) : p.val.mediator=sigma := (allowed_iff p.val).mp p.property
def preparation (rho : Density Classification.Path) (psi : Process.Qubit → ℂ) (hn : Normalized psi) : Preparation model :=
  ⟨⟨rho,sigma,psi,hn⟩,(allowed_iff _).mpr rfl⟩
theorem full_preparation_variability (rho : Density Classification.Path)
    (psi : Process.Qubit → ℂ) (hn : Normalized psi) :
    (preparation rho psi hn).val.matter=rho ∧ (preparation rho psi hn).val.target=psi := ⟨rfl,rfl⟩
def evolved (R : CMatrix Classification.Path Classification.Path) := gate*R*gateᴴ
theorem evolved_entry (R : CMatrix Classification.Path Classification.Path) (x y : Classification.Path) :
    evolved R x y=phaseAB x*R x y*star (phaseAB y) := by
  simp [evolved,gate,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal]
theorem evolved_injective : Function.Injective evolved := by
  intro R S h
  have he := congrArg (fun X => gateᴴ*X*gate) h
  have hc : ∀ X : CMatrix Classification.Path Classification.Path,gateᴴ*evolved X*gate=X := by
    intro X
    calc
      _=(gateᴴ*gate)*X*(gateᴴ*gate) := by simp only [evolved,Matrix.mul_assoc]
      _=X := by rw [show gateᴴ*gate=1 from gate_valid,Matrix.one_mul,Matrix.mul_one]
  simpa only [hc] using he
theorem native_fixed_matrix (p : Preparation model) :
    (FrozenCarrier.nativeOutput core p.val).matrix=evolved p.val.matter.matrix ⊗ₖ sigma.matrix := by
  let R : CMatrix (Classification.Path × Process.Qubit) (Classification.Path × Process.Qubit) :=
    p.val.matter.matrix ⊗ₖ p.val.mediator.matrix
  change ProcessEmbedding.circuit alphabet word*R*(ProcessEmbedding.circuit alphabet word)ᴴ=_
  dsimp only [R]
  simp only [native_operator,mediator_fixed p]
  ext ⟨x,m⟩ ⟨y,n⟩
  fin_cases m <;> fin_cases n <;>
    simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.kroneckerMap_apply,sigma_entry,nativePhase_zero,evolved_entry]
theorem native_matter (p : Preparation model) :
    (FrozenCarrier.nativeOutput core p.val).marginalRight.matrix=evolved p.val.matter.matrix := by
  change partialTraceRight (FrozenCarrier.nativeOutput core p.val).matrix=_
  rw [native_fixed_matrix]
  ext x y
  simp only [partialTraceRight,Matrix.kroneckerMap_apply,← Finset.mul_sum]
  rw [show (∑ m,sigma.matrix m m)=1 from sigma.trace_one,mul_one]
theorem native_mediator (p : Preparation model) : (FrozenCarrier.mediatorOutput core p.val).matrix=sigma.matrix := by
  ext m n
  change (∑ x : Classification.Path,(FrozenCarrier.nativeOutput core p.val).matrix (x,m) (x,n))=_
  rw [native_fixed_matrix]
  change (∑ x : Classification.Path,evolved p.val.matter.matrix x x*sigma.matrix m n)=_
  rw [← Finset.sum_mul,show (∑ x,evolved p.val.matter.matrix x x)=1 from
    (p.val.matter.encode gate gate_valid).trace_one,one_mul]
theorem actual_native_channel (rho : Density Classification.Path) :
    nativeMatterChannel model rho.matrix=evolved rho.matrix := by
  rw [nativeMatterChannel_density_return]
  exact native_matter (preparation rho (Parents.basisTarget 0) (Parents.basisTarget_normalized 0))
theorem native_CQ (p : Preparation model) : NativeClassicalWire.CQ (FrozenCarrier.nativeOutput core p.val).matrix := by
  rw [native_fixed_matrix]
  intro x y m n h
  change evolved p.val.matter.matrix x y*sigma.matrix m n=0
  rw [sigma_offdiag m n h,mul_zero]
theorem quantum_actual (p : Preparation model) : quantum model (actualState model p)=
    (evolved p.val.matter.matrix,conditionalComb (switch p.val.target sigma.matrix),deltaD model.spectral) := by
  apply Prod.ext (native_matter p)
  change (conditionalComb (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix),deltaD model.spectral)=_
  rw [control_matrix,mediator_fixed p]
def geometryValue : GValue model :=
  (.inl (fun m => (sigma.matrix m m).re),(fun m => sigma.matrix m m),force.potential,deltaN model.spectral)
theorem geometry_actual (p : Preparation model) : geometry model (actualState model p)=geometryValue := by
  apply Prod.ext
  · change Sum.inl (fun m => ((FrozenCarrier.mediatorOutput core p.val).matrix m m).re)=_
    rw [native_mediator]
    rfl
  · apply Prod.ext
    · funext m
      change sectorWeight (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) m=_
      rw [control_matrix,mediator_fixed p,sectorWeight_switch _ p.val.target_normalized]
      rfl
    · rfl
def preparationOf (j : State model) : Preparation model := Classical.choose j.property
theorem preparationOf_return (j : State model) : actualState model (preparationOf j)=j :=
  Subtype.ext (Classical.choose_spec j.property)
theorem geometry_constant (j : State model) : geometry model j=geometryValue := by
  rw [← preparationOf_return j,geometry_actual]
theorem quantum_injective : Function.Injective (quantum model) := by
  intro j k h
  rw [← preparationOf_return j,← preparationOf_return k] at h ⊢
  let p := preparationOf j
  let q := preparationOf k
  change quantum model (actualState model p)=quantum model (actualState model q) at h
  rw [quantum_actual,quantum_actual] at h
  have hR := evolved_injective (congrArg Prod.fst h)
  have hc := congrArg (fun v : QValue => v.2.1 0) h
  have hsigma : sigma.matrix 0 0≠0 := by norm_num [sigma_entry]
  change conditionalComb (switch p.val.target sigma.matrix) (0 : Process.Qubit)=
    conditionalComb (switch q.val.target sigma.matrix) (0 : Process.Qubit) at hc
  rw [conditionalComb_switch_nonzero _ p.val.target_normalized _ 0 hsigma,
    conditionalComb_switch_nonzero _ q.val.target_normalized _ 0 hsigma] at hc
  have hW := PositivePackage.Product.switch_eq_of_target_products
    (PositivePackage.Product.target_products_of_branch_zero hc) sigma.matrix
  apply Subtype.ext
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core p.val).matrix=
      (FrozenCarrier.nativeOutput core q.val).matrix
    rw [native_fixed_matrix,native_fixed_matrix,hR]
  · change switch p.val.target (FrozenCarrier.orderControl core p.val).matrix=
      switch q.val.target (FrozenCarrier.orderControl core q.val).matrix
    rw [control_matrix,control_matrix,mediator_fixed p,mediator_fixed q]
    exact hW
theorem order_dephased (p : Preparation model) : dephase (FrozenCarrier.orderProcess core p.val)=
    FrozenCarrier.orderProcess core p.val := by
  change dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)=
    switch p.val.target (FrozenCarrier.orderControl core p.val).matrix
  simp only [control_matrix,mediator_fixed p,dephase_switch]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j; simp [diagonalControl]
  · simp [diagonalControl,Matrix.diagonal_apply,h,sigma_offdiag i j h]
theorem represented_dephased (j : State model) : dephaseObject model j.val=j.val := by
  rw [← preparationOf_return j]
  exact Prod.ext (nativeOrderPinch_fixed_CQ model _ (native_CQ (preparationOf j))) (order_dephased _)

/- Canonical package schema instantiated on this NEW physical carrier.
The section laws above, rather than an old package certificate, supply its inputs. -/
def basePreparation : Preparation model :=
  preparation (FrozenCarrier.referencePreparation core).matter
    (FrozenCarrier.referencePreparation core).target (FrozenCarrier.referencePreparation core).target_normalized
def baseState : State model := actualState model basePreparation
theorem formedA_all (j : State model) : j∈formedA model :=
  ⟨preparationOf j,mediator_fixed _,preparationOf_return j⟩
theorem baseState_formedB : baseState∈formedB model :=
  ⟨basePreparation,rfl,rfl,sigma_offdiag,rfl⟩
theorem formedB_unique (j : State model) (hj : j∈formedB model) : j=baseState := by
  obtain ⟨p,hR,hT,_hD,rfl⟩ := hj
  apply quantum_injective
  change quantum model (actualState model p)=quantum model (actualState model basePreparation)
  rw [quantum_actual,quantum_actual,hR,hT]
  rfl

def liftA (v : Set.range (quantum model)) : State model := Classical.choose v.property
def liftB (_ : Set.range (geometry model)) : State model := baseState
def liftR (v : Set.range (represented model)) : State model := Classical.choose v.property
theorem liftA_section (v : Set.range (quantum model)) : quantum model (liftA v)=v.val := Classical.choose_spec v.property
theorem liftB_section (v : Set.range (geometry model)) : geometry model (liftB v)=v.val := by
  obtain ⟨j,hj⟩ := v.property
  exact (geometry_constant _).trans ((geometry_constant j).symm.trans hj)
theorem liftR_section (v : Set.range (represented model)) : represented model (liftR v)=v.val := Classical.choose_spec v.property
theorem liftA_fixes (j : State model) (_hj : j∈formedA model) : liftA ⟨quantum model j,j,rfl⟩=j :=
  quantum_injective (liftA_section _)
theorem liftB_fixes (j : State model) (hj : j∈formedB model) : liftB ⟨geometry model j,j,rfl⟩=j :=
  (formedB_unique j hj).symm
def package : Package model where
  laws := {
    qU := represented model, interpretA := id, observeA := quantum model,
    interpretB := id, observeB := geometry model,
    πA := quantumObject model, πB := geometryObject model,
    routeUA := dephaseObject model, routeUB := dephaseObject model,
    routeA := id, routeB := id, claimA := Sum.inl, claimB := Sum.inr,
    statusA := quantumAnswer, statusB := geometryAnswer model, statusU := claimAnswer model,
    translateA := fun f => f ∘ quantum model, translateB := fun f => f ∘ geometry model,
    parentFormed := (∀ j∈formedA model,liftA ⟨quantum model j,j,rfl⟩=j) ∧
      (∀ j∈formedB model,liftB ⟨geometry model j,j,rfl⟩=j),
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim model) ∧
      Function.Injective (Sum.inr : GeometryQuestion model → Claim model) ∧
      (∀ x y,(Sum.inl x : Claim model)≠Sum.inr y),
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action _ := id
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Nonzero weak controlled phase; full AB and complex target; fixed product M"
  auditEntries := [6196]
theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact fun j => (represented_dephased j).symm
theorem package_sections : package.Sections := ⟨liftA_section,liftB_section,liftR_section⟩
theorem package_ER (j : State model) : package.ER j=j := Subtype.ext (liftR_section ⟨represented model j,j,rfl⟩)
theorem package_formed : package.Formed := ⟨liftA_fixes,liftB_fixes,fun j _ => package_ER j⟩
theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨liftA_fixes,liftB_fixes⟩,
    ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro x y h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩
theorem package_routes : package.ProtocolRoutes := ⟨represented_dephased,represented_dephased⟩
theorem package_declared : package.Declared := by
  change ("Nonzero weak controlled phase; full AB and complex target; fixed product M" : String)≠"" ∧
    ([6196] : List ℕ)≠[]
  decide
theorem actual_BaseLawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

/- The unchanged trusted positive matrices and tomography laws are reused;
all State/readout occurrences below are this new weak model. -/
theorem menu_length : model.menu.length=4112 := by
  change (PositivePackage.Frame.menu.map queryOfOld).length=4112
  rw [List.length_map]
  exact PositivePackage.Frame.actual_menu_size
def menuIndex (i : Fin PositivePackage.Frame.model.menu.length) : Fin model.menu.length :=
  ⟨i.val,by simpa only [menu_length,PositivePackage.Frame.actual_menu_size] using i.isLt⟩
theorem menu_get (i : Fin PositivePackage.Frame.model.menu.length) :
    model.menu.get (menuIndex i)=queryOfOld (PositivePackage.Frame.model.menu.get i) := by
  change (PositivePackage.Frame.menu.map queryOfOld).get (menuIndex i)=
    queryOfOld (PositivePackage.Frame.menu.get i)
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl
def slot (i : PositivePackage.Frame.Index) : Fin model.menu.length := menuIndex (PositivePackage.Frame.slot i)
theorem slot_query (i : PositivePackage.Frame.Index) :
    model.menu.get (slot i)=queryOfOld (PositivePackage.Frame.query i) := by
  rw [slot,menu_get,PositivePackage.Frame.slot_query]
theorem actual_menu_legal : ∀ q∈model.menu,match q with
    | .native E => E.PosSemidef ∧ (1-E).PosSemidef
    | .order E => E.PosSemidef ∧ (1-E).PosSemidef := by
  intro q hq
  change q∈PositivePackage.Frame.menu.map queryOfOld at hq
  obtain ⟨oldq,ho,rfl⟩ := List.mem_map.mp hq
  have hh := PositivePackage.Frame.actual_menu_legal oldq ho
  cases oldq <;> exact hh
def table (j : State model) : Fin model.menu.length → ℝ := fun i => queryValue model (model.menu.get i) j
theorem native_probability (j : State model) (r : LocalFrame.Setting) :
    table j (slot (.inl r))=(Matrix.trace (LocalFrame.projector r*partialTraceRight j.val.1)).re := by
  rw [table,slot_query]
  exact congrArg Complex.re (trace_tensor_identity _ _)
theorem process_probability (j : State model) (r : ProductFrame.Settings) :
    table j (slot (.inr r))=(Matrix.trace (ProductFrame.primal r*j.val.2)).re/4 := by
  rw [table,slot_query]
  rfl
theorem state_positive (j : State model) : j.val.1.PosSemidef ∧ j.val.2.PosSemidef := by
  obtain ⟨p,hp⟩ := j.property
  rw [← hp]
  exact ⟨(FrozenCarrier.nativeOutput core p.val).positive,
    switch_positive p.val.target (FrozenCarrier.orderControl core p.val)⟩
theorem table_quantum (j k : State model) (h : table j=table k) : quantum model j=quantum model k := by
  have hAB : partialTraceRight j.val.1=partialTraceRight k.val.1 := by
    apply PositivePackage.Frame.trace_real_faithful _ _
      (partialTraceRight_positive _ (state_positive j).1)
      (partialTraceRight_positive _ (state_positive k).1)
    intro r
    have he := congrFun h (slot (.inl r))
    simpa only [native_probability] using he
  have hW : j.val.2=k.val.2 := by
    apply (TomographyFaithful.selected_real_iff _ _ (state_positive j).2 (state_positive k).2).mp
    intro r
    have he := congrFun h (slot (.inr r))
    rw [process_probability,process_probability] at he
    rw [MeasurementReturn.selected_return,MeasurementReturn.selected_return]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    norm_num at he ⊢
    linarith
  exact Prod.ext hAB (Prod.ext (congrArg conditionalComb hW) rfl)
def decodeQuantum (t : Fin model.menu.length → ℝ) : QValue :=
  if h : ∃ j : State model,table j=t then quantum model (Classical.choose h) else quantum model baseState
theorem actual_quantum_recognition : RecognizesQuantum model := by
  refine ⟨decodeQuantum,?_⟩
  intro j
  change decodeQuantum (table j)=quantum model j
  rw [decodeQuantum,dif_pos (show ∃ k : State model,table k=table j from ⟨j,rfl⟩)]
  exact table_quantum _ j (Classical.choose_spec (show ∃ k : State model,table k=table j from ⟨j,rfl⟩))
theorem actual_geometry_recognition : RecognizesGeometry model :=
  ⟨fun _ => geometryValue,fun j => (geometry_constant j).symm⟩
theorem actual_preparation_return : PreparationReturn model := by
  intro j
  obtain ⟨p,hp⟩ := j.property
  exact ⟨p,Subtype.ext hp⟩

/-- Exact analytic BG primitive, independently of the spectral readout below. -/
theorem phase_exponential : NormedSpace.exp ((Complex.I*(angle : ℂ)) • PositivePackage.Physics.zGenerator)=
    ControlledSchur.controlled phaseSwitch := by
  have he : (Complex.I*(angle : ℂ)) • PositivePackage.Physics.zGenerator=
      Matrix.diagonal (fun i : Process.Qubit × Process.Qubit => if i=(1,1) then Complex.I*(angle : ℂ) else 0) := by
    ext i j
    by_cases hij : i=j <;> by_cases hi : i=(1,1) <;>
      simp [PositivePackage.Physics.zGenerator,Matrix.diagonal_apply,hij,hi]
  have hz : Complex.exp (Complex.I*(angle : ℂ))=z := by simpa only [mul_comm] using angle_exp
  rw [he,Matrix.exp_diagonal]
  ext ⟨a,m⟩ ⟨b,n⟩
  fin_cases a <;> fin_cases m <;> fin_cases b <;> fin_cases n <;>
    simp [phaseSwitch,phaseDiagonal,ControlledSchur.controlled,Matrix.diagonal_apply,
      Matrix.one_apply,Pi.coe_exp,← Complex.exp_eq_exp_ℂ,hz]
theorem actual_generator_law : GeneratorLaw model := by
  intro k
  fin_cases k
  · refine ⟨PositivePackage.Physics.x_positive.isHermitian,
      (div_pos Real.pi_pos coupling_pos).le,?_,?_⟩
    · intro _
      have hc : coupling*(Real.pi/coupling)=Real.pi := by field_simp [coupling_ne]
      change PositiveBusBridge.alphabet.operation 1=
        NormedSpace.exp ((-Complex.I*((coupling : ℂ)*((Real.pi/coupling : ℝ) : ℂ))) •
          PositivePackage.Physics.xGenerator)
      rw [← Complex.ofReal_mul,hc]
      exact PositivePackage.Physics.x_exponential.symm
    · intro h; change true=false at h; cases h
  · refine ⟨PositivePackage.Physics.z_positive.isHermitian.neg,
      (div_pos angle_pos coupling_pos).le,?_,?_⟩
    · intro _
      have hc : coupling*(angle/coupling)=angle := by field_simp [coupling_ne]
      have hm : (-Complex.I*((coupling*(angle/coupling) : ℝ) : ℂ)) • (-PositivePackage.Physics.zGenerator)=
          (Complex.I*(angle : ℂ)) • PositivePackage.Physics.zGenerator := by
        rw [hc]
        ext i j
        simp only [Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
        ring
      change ControlledSchur.controlled phaseSwitch=NormedSpace.exp
        ((-Complex.I*((coupling : ℂ)*((angle/coupling : ℝ) : ℂ))) • (-PositivePackage.Physics.zGenerator))
      rw [← Complex.ofReal_mul,hm]
      exact phase_exponential.symm
    · intro h; change true=false at h; cases h
theorem negative_z_nonlocal : ¬ ∃ A G,-PositivePackage.Physics.zGenerator=
    A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+(1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G := by
  rintro ⟨A,G,h⟩
  apply PositivePackage.Physics.z_nonlocal
  refine ⟨-A,-G,?_⟩
  calc
    PositivePackage.Physics.zGenerator= -(-PositivePackage.Physics.zGenerator) := by simp
    _= -(A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+
        (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G) := congrArg Neg.neg h
    _=_ := by
      ext i j
      simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.kroneckerMap_apply]
      ring
theorem actual_mediated_design : MediatedDesign model :=
  ⟨rfl,⟨(0 : Fin 2),rfl,rfl,PositivePackage.Physics.x_nonlocal⟩,
    ⟨(1 : Fin 2),rfl,rfl,negative_z_nonlocal⟩⟩
theorem actual_within_original_family : refinementFamily.Within model := by
  refine ⟨actual_mediated_design,?_⟩
  change 2+2+3+0+0+model.menu.length≤32768
  rw [menu_length]
  decide
theorem actual_shared_temporal : SharedWordLaw model := by
  refine ⟨1,PositiveBusBridge.layout,rfl,?_⟩
  change (1 : CMatrix (Classification.Path × Process.Qubit) (Classification.Path × Process.Qubit))=
    ((1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path)) ⊗ₖ
      (1 : CMatrix (Fin 1) (Fin 1))).submatrix
        (sharedLayout model PositiveBusBridge.layout) (sharedLayout model PositiveBusBridge.layout)
  rw [Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
theorem actual_newton : NewtonSourceLaw force := by
  refine ⟨coupling_pos.le,by norm_num [force],by norm_num [force],by norm_num [force],by norm_num [force],?_⟩
  intro r _
  simp [force]
theorem actual_force_derivative : HasDerivAt force.potential coupling force.separation := by
  simpa [force] using (hasDerivAt_const (1 : ℝ) (-coupling)).div (hasDerivAt_id 1) (by norm_num)
theorem actual_force_signal : forceSignal model=coupling := by
  change |deriv force.potential force.separation|/force.forceUnit=coupling
  rw [actual_force_derivative.deriv,abs_of_pos coupling_pos]
  simp [force]
theorem actual_force_readout : forceSignal model=‖z-1‖ := actual_force_signal.trans coupling_norm.symm
theorem actual_nonzero_coupling : model.force.coupling≠0 := coupling_ne
theorem actual_not_null : ¬ NullDescription model := fun h => coupling_ne h.1
theorem actual_operational_closure : OperationalClosure model := by
  intro k X h a b
  exact StarSubalgebra.mem_top
theorem actual_hybrid_coupling : HybridCouplingLaw model := ⟨rfl,rfl,trivial⟩
theorem actual_source_hypotheses (kappa : Comparator) : SourceHypotheses (row kappa) model :=
  ⟨⟨rfl,fun _ => Classification.productInput_separable⟩,actual_newton,actual_generator_law,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal,Classification.productInput_separable⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,actual_hybrid_coupling⟩⟩
theorem actual_admitted (kappa : Comparator) : admitted (row kappa) model :=
  ⟨trivial,(allowed_iff _).mpr rfl,actual_operational_closure,by
    intro q hq
    have h := actual_menu_legal q hq
    cases q <;> exact h⟩

def pathIndex : Classification.Path ≃ Fin 4 := finProdFinEquiv
theorem point_pt_return : Classification.partialTranspose
    (FrozenCarrier.nativeOutput core point).marginalRight.matrix=
      (UniformPhase.pt 1 z).submatrix pathIndex pathIndex := by
  rw [show (FrozenCarrier.nativeOutput core point).marginalRight.matrix=
      evolved Classification.productInput.matrix from native_matter (preparation _ _ _)]
  ext ⟨a,b⟩ ⟨d,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    simp [Classification.partialTranspose,evolved_entry,Classification.productInput_matrix,phaseAB,
      UniformPhase.pt,UniformPhase.state,UniformPhase.gram,UniformPhase.phaseVector,
      TwoQubit.partialTranspose,TwoQubit.first,TwoQubit.second,TwoQubit.index,pathIndex,finProdFinEquiv,
      Matrix.submatrix_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul] <;> ring

/-- Spectrum transport consumes the existing complete UniformPhase charpoly;
it does not assume an eigenvalue or target negativity certificate. -/
private theorem reindexed_negativity {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : CMatrix I I) (B : CMatrix J J) (e : I ≃ J)
    (he : A=B.submatrix e e) (hB : B.IsHermitian) (hA1 : Matrix.trace A=1)
    (hB1 : Matrix.trace B=1) (d : J → ℝ)
    (hc : B.charpoly=∏ j,(Polynomial.X-Polynomial.C (d j : ℂ))) : negativity A=negativity B := by
  have hA : A.IsHermitian := he.symm ▸ hB.submatrix e
  have hAc : A.charpoly=∏ i,(Polynomial.X-Polynomial.C (d (e i) : ℂ)) :=
    (congrArg Matrix.charpoly he).trans ((Matrix.charpoly_reindex e.symm B).trans
      (hc.trans (e.prod_comp (fun j => Polynomial.X-Polynomial.C (d j : ℂ))).symm))
  rw [negativity_of_charpoly A hA hA1 (fun i => d (e i)) hAc,
    negativity_of_charpoly B hB hB1 d hc]
  exact e.sum_comp (fun j => max 0 (-d j))
theorem actual_negativity : entanglementSignal model=1/(2*root) := by
  let B := UniformPhase.pt 1 ((UniformPhase.q c s)^2)
  have hB1 : Matrix.trace B=1 := by
    rw [show B=TwoQubit.partialTranspose (UniformPhase.state 1 ((UniformPhase.q c s)^2)) from rfl,
      TwoQubit.trace_partialTranspose,UniformPhase.state_trace _ _ (UniformPhase.q_sq_unit c s circle)]
  have hA1 : Matrix.trace (Classification.partialTranspose
      (FrozenCarrier.nativeOutput core point).marginalRight.matrix)=1 := by
    have htrace (R : CMatrix Classification.Path Classification.Path) :
        Matrix.trace (Classification.partialTranspose R)=Matrix.trace R := by
      apply Finset.sum_congr rfl
      intro x _
      rcases x with ⟨a,b⟩
      rfl
    rw [htrace]
    exact (FrozenCarrier.nativeOutput core point).marginalRight.trace_one
  have he := point_pt_return
  rw [← q_square] at he
  have hn := reindexed_negativity _ B pathIndex he (UniformPhase.hermitian 1 c s circle)
    hA1 hB1 (UniformPhase.values 1 c s) (UniformPhase.charpoly 1 c s circle)
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput core point).marginalRight.matrix)=_
  rw [hn]
  change negativity (UniformPhase.pt 1 ((UniformPhase.q c s)^2))=_
  rw [UniformPhase.intrinsic_negativity 1 c s circle (by norm_num) (by norm_num) c_nonneg c_le_one s_pos.le]
  have ha : (1*(1+2*s)-1)/4=s/2 := by ring
  rw [ha,max_eq_right (div_nonneg s_pos.le (by norm_num : (0 : ℝ)≤2))]
  simp only [s]
  ring
theorem actual_weak_entanglement : 0<entanglementSignal model := by
  rw [actual_negativity]
  exact div_pos (by norm_num) (mul_pos (by norm_num) root_pos)

private theorem selected_product_trace (P S : CMatrix Process.Qubit Process.Qubit)
    (R : CMatrix Classification.Path Classification.Path) :
    partialTraceRight
      (((P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))*(S ⊗ₖ R)*
        (P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm)=Matrix.trace (P*S*Pᴴ) • R := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  ext i j
  change (∑ z : Process.Qubit,(P*S*Pᴴ) z z*R i j)=Matrix.trace (P*S*Pᴴ)*R i j
  exact (Finset.sum_mul _ _ _).symm
theorem temporal_selected (k : Process.Qubit) : temporalSelected model point k=
    (1/2 : ℂ) • Classification.productInput.matrix := by
  have hd : (temporalDensity model point).matrix=sigma.matrix ⊗ₖ Classification.productInput.matrix := by
    change 1*((FrozenCarrier.orderControl core point).matrix ⊗ₖ Classification.productInput.matrix)*1ᴴ=_
    rw [control_matrix]
    simp
    rfl
  have ht : Matrix.trace (TemporalTest.orderProjector k*sigma.matrix*(TemporalTest.orderProjector k)ᴴ)=(1/2 : ℂ) := by
    delta TemporalTest.orderProjector
    fin_cases k <;>
      norm_num [Classification.plusDensity,sigma_entry,
        Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
        Fin.sum_univ_two,map_ofNat,map_div₀,Complex.mul_re,Complex.mul_im,Complex.ext_iff]
  unfold temporalSelected
  rw [hd,selected_product_trace,ht]
theorem actual_bell_mass (k : Process.Qubit) : bellMass model point k=1/2 := by
  change (Matrix.trace (temporalSelected model point k)).re=1/2
  rw [temporal_selected,Matrix.trace_smul,Classification.productInput.trace_one]
  norm_num
theorem actual_bell_score (k : Process.Qubit) : bellScore model point k=0 := by
  have hY : Matrix.trace (TemporalTest.y*Classification.plusDensity.matrix)=0 := by
    delta TemporalTest.y
    norm_num [Matrix.trace,Matrix.mul_apply,Classification.plusDensity,Fin.sum_univ_two,
      Complex.ext_iff,Complex.mul_re,Complex.mul_im]
  have hZ : Matrix.trace (TemporalTest.z*Classification.plusDensity.matrix)=0 := by
    delta TemporalTest.z
    norm_num [Matrix.trace,Matrix.mul_apply,Classification.pauliZ,
      Classification.plusDensity,Fin.sum_univ_two]
  have hn : Matrix.trace (TemporalTest.chshOperator*Classification.productInput.matrix)=0 := by
    change Matrix.trace ((TemporalTest.c10 ⊗ₖ TemporalTest.y+TemporalTest.c10 ⊗ₖ TemporalTest.z+
      TemporalTest.c11 ⊗ₖ TemporalTest.y-TemporalTest.c11 ⊗ₖ TemporalTest.z)*
      (Classification.plusDensity.matrix ⊗ₖ Classification.plusDensity.matrix))=0
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
      ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,hY,hZ,mul_zero,add_zero,sub_self]
  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model point k)).re /
    (Matrix.trace (temporalSelected model point k)).re=0
  rw [temporal_selected,Matrix.mul_smul,Matrix.trace_smul,hn]
  simp
theorem actual_temporal_negative : temporalCompatible .neg model := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (1/100 : ℝ)≤bellMass model point 0
    rw [actual_bell_mass]; norm_num
  · intro k _
    change |bellScore model point k|+(1/100 : ℝ)≤2
    rw [actual_bell_score]; norm_num
theorem actual_observations (kappa : Comparator) : ObsCompatible model (row kappa) := by
  refine ⟨?_,?_,actual_temporal_negative,?_⟩
  · change forceSignal model+(1/1000 : ℝ)≤1/40
    rw [actual_force_signal]
    exact coupling_margin
  · change entanglementSignal model+(1/1000 : ℝ)≤1/100
    rw [actual_negativity]
    exact negativity_margin
  · change predictedPSD OriginalNullWitness.spectral 100+(1/100 : ℝ)*(1/(10 : ℝ)^23)^2≤(1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num
theorem actual_compatible (kappa : Comparator) : model∈B (row kappa) :=
  ⟨actual_admitted kappa,actual_source_hypotheses kappa,actual_observations kappa⟩
theorem actual_lawful_compatible (kappa : Comparator) : LawfulCompatible (row kappa) model :=
  ⟨actual_compatible kappa,package,actual_BaseLawful⟩
theorem actual_guard (kappa : Comparator) : GuardLaw (row kappa) model :=
  ⟨⟨coupling,actual_force_derivative⟩,fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,actual_hybrid_coupling⟩,model,actual_within_original_family⟩
theorem original_noLawful_refuted (kappa : Comparator) :
    ¬ refinementFamily.NoLawfulRefinement (LawfulCompatible (row kappa)) :=
  refinementFamily.lawful_witness_refutes_obstruction model actual_within_original_family (actual_lawful_compatible kappa)
theorem original_foreclosure_refuted (kappa : Comparator) : ¬ ForeclosurePredicate (row kappa) :=
  fun h => original_noLawful_refuted kappa h.1
theorem no_foreclosure_certificate (kappa : Comparator) (m : Model) :
    ¬ certificate (row kappa) .foreclosure m := original_foreclosure_refuted kappa
theorem original_nonzero_weak_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ BaseLawful model package ∧ refinementFamily.Within model ∧
    GuardLaw (row kappa) model ∧ model.force.coupling≠0 ∧ ¬ NullDescription model ∧
    forceSignal model=‖z-1‖ ∧ forceSignal model=2/root ∧
    entanglementSignal model=1/(2*root) ∧ 0<entanglementSignal model ∧
    (∀ k,bellMass model point k=1/2 ∧ bellScore model point k=0) ∧
    ¬ refinementFamily.NoLawfulRefinement (LawfulCompatible (row kappa)) ∧
    ¬ ForeclosurePredicate (row kappa) :=
  ⟨actual_compatible kappa,actual_BaseLawful,actual_within_original_family,actual_guard kappa,
    actual_nonzero_coupling,actual_not_null,actual_force_readout,actual_force_signal,
    actual_negativity,actual_weak_entanglement,fun k => ⟨actual_bell_mass k,actual_bell_score k⟩,
    original_noLawful_refuted kappa,original_foreclosure_refuted kappa⟩

end SixBirdsQGGR.Verdict.OriginalWeakPhase
end

