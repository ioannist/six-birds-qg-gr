import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalPositiveWitness
import SixBirdsQGGR.Mediation.NativeClassicalWire

/-! P6191 SOURCE ONLY, UNCOMPILED. Original fourth-row classical control.
Two genuine nonzero-duration CZ interactions and fixed diagonal M=(3/4,1/4).
All AB densities and normalized complex targets remain independently variable.
The inverse below is algebraic on the reached image, NOT a CPTP recovery claim.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.OriginalClassicalMediator
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

abbrev Native := Classification.Path × Process.Qubit
def sigma : Density Process.Qubit := Parents.diagonalMix (3/4) (by norm_num) (by norm_num)
def weight (c : Process.Qubit) : ℂ := if c=0 then 3/4 else 1/4
theorem sigma_entry (c d : Process.Qubit) : sigma.matrix c d=if c=d then weight c else 0 := by
  fin_cases c <;> fin_cases d <;>
    norm_num [sigma,Parents.diagonalMix,Density.mix,sectorDensity,weight,
      Matrix.diagonal_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
theorem sigma_offdiag (c d : Process.Qubit) (h : c≠d) : sigma.matrix c d=0 := by
  rw [sigma_entry,if_neg h]
theorem sigma_positive (c : Process.Qubit) : 0<(sigma.matrix c c).re := by
  rw [sigma_entry,if_pos rfl]
  fin_cases c <;> norm_num [weight]

def access : StarSubalgebra ℂ (CMatrix Process.Qubit Process.Qubit) where
  toSubalgebra := (Matrix.diagonalAlgHom (n := Process.Qubit) (α := ℂ) ℂ).range
  star_mem' := by
    rintro X ⟨d,hd⟩
    change Matrix.diagonal d=X at hd
    subst X
    refine ⟨star d,?_⟩
    change Matrix.diagonal (star d)=(Matrix.diagonal d)ᴴ
    rw [Matrix.diagonal_conjTranspose]
theorem mem_access (X : CMatrix Process.Qubit Process.Qubit) : X∈access ↔ ∃ d,X=Matrix.diagonal d := by
  change (∃ d,Matrix.diagonal d=X) ↔ ∃ d,X=Matrix.diagonal d
  exact ⟨fun ⟨d,h⟩ => ⟨d,h.symm⟩,fun ⟨d,h⟩ => ⟨d,h.symm⟩⟩
theorem mem_access_iff (X : CMatrix Process.Qubit Process.Qubit) :
    X∈access ↔ ∀ i j,i≠j → X i j=0 := by
  rw [mem_access]
  constructor
  · rintro ⟨d,rfl⟩ i j h
    exact Matrix.diagonal_apply_ne _ h
  · intro h
    refine ⟨fun i => X i i,?_⟩
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · rw [h i j hij,Matrix.diagonal_apply_ne _ hij]

def localPhase (i : Process.Qubit × Process.Qubit) : ℂ :=
  if i.1=1 ∧ i.2=1 then -1 else 1
theorem localPhase_star (i : Process.Qubit × Process.Qubit) : star (localPhase i)=localPhase i := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [localPhase]
def alphabet : ProcessEmbedding.NativeAlphabet (Fin 2) Process.Qubit where
  lab c := if c=0 then .a else .b
  operation _ := PositiveBusBridge.alphabet.operation 0
  unitary _ := PositiveBusBridge.alphabet.unitary 0
theorem operation_diagonal (c : Fin 2) : alphabet.operation c=Matrix.diagonal localPhase := by
  change PositiveBusBridge.alphabet.operation (0 : Fin 2)=Matrix.diagonal localPhase
  delta PositiveBusBridge.alphabet
  ext ⟨a,g⟩ ⟨b,h⟩
  fin_cases a <;> fin_cases g <;> fin_cases b <;> fin_cases h <;>
    norm_num [ControlledSchur.controlled,
      RetainedQubitFamilies.zSwitch,Classification.pauliZ,localPhase,Matrix.diagonal_apply,
      Matrix.one_apply]
def phase (x : Classification.Path) : ℂ := if x.1=x.2 then 1 else -1
def parity : CMatrix Classification.Path Classification.Path := Matrix.diagonal phase
def nativePhase (i : Native) : ℂ := if i.2=0 then 1 else phase i.1
def globalPhase (c : Fin 2) (i : Native) : ℂ :=
  localPhase (if c=0 then (i.1.1,i.2) else (i.1.2,i.2))
theorem phase_star (x : Classification.Path) : star (phase x)=phase x := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [phase]
theorem phase_sq (x : Classification.Path) : phase x*phase x=1 := by
  dsimp [phase]; split_ifs <;> norm_num
theorem nativePhase_star (i : Native) : star (nativePhase i)=nativePhase i := by
  rcases i with ⟨⟨a,b⟩,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [nativePhase,phase]
theorem nativePhase_sq (i : Native) : nativePhase i*nativePhase i=1 := by
  dsimp [nativePhase]; split_ifs <;> simp [phase_sq]
theorem global_diagonal (c : Fin 2) : ProcessEmbedding.globalOperation alphabet c=
    Matrix.diagonal (globalPhase c) := by
  fin_cases c
  · change (((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ alphabet.operation 0).submatrix
      agLayout agLayout)=Matrix.diagonal (globalPhase 0)
    rw [operation_diagonal]
    ext ⟨⟨a,b⟩,g⟩ ⟨⟨i,j⟩,h⟩
    by_cases ha : a=i <;> by_cases hb : b=j <;> by_cases hg : g=h <;>
      simp [globalPhase,agLayout,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply,Matrix.one_apply,Prod.mk.injEq,ha,hb,hg]
  · change (((1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ alphabet.operation 1).submatrix
      bgLayout bgLayout)=Matrix.diagonal (globalPhase 1)
    rw [operation_diagonal]
    ext ⟨⟨a,b⟩,g⟩ ⟨⟨i,j⟩,h⟩
    by_cases ha : a=i <;> by_cases hb : b=j <;> by_cases hg : g=h <;>
      simp [globalPhase,bgLayout,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply,Matrix.one_apply,Prod.mk.injEq,ha,hb,hg]

abbrev core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,2,alphabet,[0,1],none,.shared 1 PositiveBusBridge.layout,.classical⟩
theorem native_operator : ProcessEmbedding.circuit alphabet core.word=Matrix.diagonal nativePhase := by
  change (1*ProcessEmbedding.globalOperation alphabet 1)*ProcessEmbedding.globalOperation alphabet 0=_
  rw [Matrix.one_mul,global_diagonal,global_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨⟨a,b⟩,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases g <;>
    norm_num [globalPhase,localPhase,nativePhase,phase]

def queryOfOld : Query PositiveBusBridge.core → Query core
  | .native E => .native E
  | .order E => .order E
def point : FrozenCarrier.Preparation core :=
  ⟨Classification.productInput,sigma,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩
def model : Model where
  core := core
  point := point
  domain := ⟨none,none,some sigma,true⟩
  referenceMediator := sigma
  temporal := OriginalNullWitness.temporal
  temporalWord := []
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := access
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := PositivePackage.Physics.zGenerator
  gravityCode _ := true
  duration _ := Real.pi
  contextCount := 0
  contexts := Fin.elim0
  menu := PositivePackage.Frame.menu.map queryOfOld
  capacity := 32768
def row (kappa : Comparator) : Row := ⟨.pos,.seqAGBG,.neg,.neg,.neg,kappa⟩
theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1,p.mediator.matrix i j)=p.mediator.matrix i j
  simp
theorem allowed_iff (p : FrozenCarrier.Preparation core) : allowed model p ↔ p.mediator=sigma := by
  change (True ∧ True ∧ p.mediator=sigma ∧
    (∀ i j,i≠j → p.mediator.matrix i j=0) ∧
    (true=true → ∀ c,0<((FrozenCarrier.orderControl core {point with mediator := p.mediator}).matrix c c).re)) ↔ _
  rw [control_matrix]
  constructor
  · exact fun h => h.2.2.1
  · intro h
    refine ⟨trivial,trivial,h,?_,?_⟩
    · simpa only [h] using sigma_offdiag
    · intro _; simpa only [h] using sigma_positive
theorem mediator_fixed (p : Preparation model) : p.val.mediator=sigma := (allowed_iff p.val).mp p.property
def preparation (rho : Density Classification.Path) (psi : Process.Qubit → ℂ) (hn : Normalized psi) : Preparation model :=
  ⟨⟨rho,sigma,psi,hn⟩,(allowed_iff _).mpr rfl⟩
def prepared (rho : Density Classification.Path) (psi : Process.Qubit → ℂ) (hn : Normalized psi) : State model :=
  actualState model (preparation rho psi hn)
theorem full_preparation_variability (rho : Density Classification.Path)
    (psi : Process.Qubit → ℂ) (hn : Normalized psi) :
    (preparation rho psi hn).val.matter=rho ∧ (preparation rho psi hn).val.target=psi := ⟨rfl,rfl⟩

def conjugateP (R : CMatrix Classification.Path Classification.Path) := parity*R*parity
def phi (R : CMatrix Classification.Path Classification.Path) :=
  (3/4 : ℂ) • R+(1/4 : ℂ) • conjugateP R
def undo (R : CMatrix Classification.Path Classification.Path) :=
  (3/2 : ℂ) • R-(1/2 : ℂ) • conjugateP R
theorem parity_sq : parity*parity=1 := by
  simp only [parity,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h,phase_sq]
theorem conjugateP_entry (R : CMatrix Classification.Path Classification.Path) (x y : Classification.Path) :
    conjugateP R x y=phase x*R x y*phase y := by
  simp [conjugateP,parity,Matrix.diagonal_mul,Matrix.mul_diagonal]
theorem conjugateP_involutive (R : CMatrix Classification.Path Classification.Path) : conjugateP (conjugateP R)=R := by
  simp only [conjugateP,← Matrix.mul_assoc,parity_sq,Matrix.one_mul]
  rw [Matrix.mul_assoc,parity_sq,Matrix.mul_one]
/-- Purely algebraic left inverse on all complex matrices; no positivity or
universal physical recovery is asserted for undo. -/
theorem undo_phi (R : CMatrix Classification.Path Classification.Path) : undo (phi R)=R := by
  have hc : conjugateP (phi R)=(3/4 : ℂ) • conjugateP R+(1/4 : ℂ) • R := by
    simp only [phi,conjugateP,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [show parity*(parity*R*parity)*parity=R from conjugateP_involutive R]
  rw [undo,hc,phi]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem phi_injective : Function.Injective phi := by
  intro R S h
  have he := congrArg undo h
  simpa only [undo_phi] using he

theorem native_entry (p : FrozenCarrier.Preparation core) (x y : Classification.Path) (m n : Process.Qubit) :
    (FrozenCarrier.nativeOutput core p).matrix (x,m) (y,n)=
      nativePhase (x,m)*(p.matter.matrix x y*p.mediator.matrix m n)*nativePhase (y,n) := by
  change (ProcessEmbedding.circuit alphabet core.word*(p.matter.matrix ⊗ₖ p.mediator.matrix)*
    (ProcessEmbedding.circuit alphabet core.word)ᴴ) (x,m) (y,n)=_
  calc
    _=((Matrix.diagonal nativePhase)*(p.matter.matrix ⊗ₖ p.mediator.matrix)*
        (Matrix.diagonal nativePhase)ᴴ) (x,m) (y,n) :=
      congrArg (fun U : CMatrix Native Native =>
        (U*(p.matter.matrix ⊗ₖ p.mediator.matrix)*Uᴴ) (x,m) (y,n)) native_operator
    _=_ := by
      simp only [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply,Pi.star_apply,nativePhase_star]
theorem native_diag (p : FrozenCarrier.Preparation core) (x : Classification.Path) (m : Process.Qubit) :
    (FrozenCarrier.nativeOutput core p).matrix (x,m) (x,m)=p.matter.matrix x x*p.mediator.matrix m m := by
  rw [native_entry]
  calc
    _=(nativePhase (x,m)*nativePhase (x,m))*(p.matter.matrix x x*p.mediator.matrix m m) := by ring
    _=_ := by rw [nativePhase_sq,one_mul]
theorem native_CQ (p : Preparation model) : NativeClassicalWire.CQ (FrozenCarrier.nativeOutput core p.val).matrix := by
  intro x y m n h
  rw [native_entry,mediator_fixed p,sigma_offdiag m n h]
  ring
theorem native_matter (p : Preparation model) :
    (FrozenCarrier.nativeOutput core p.val).marginalRight.matrix=phi p.val.matter.matrix := by
  ext x y
  change (∑ m : Process.Qubit,(FrozenCarrier.nativeOutput core p.val).matrix (x,m) (y,m))=_
  rw [Fin.sum_univ_two]
  have h0 := native_entry p.val x y (0 : Process.Qubit) 0
  have h1 := native_entry p.val x y (1 : Process.Qubit) 1
  rw [h0,h1,mediator_fixed p]
  simp [sigma_entry,nativePhase,weight,phi,conjugateP_entry,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem native_mediator (p : Preparation model) : (FrozenCarrier.mediatorOutput core p.val).matrix=sigma.matrix := by
  ext m n
  change (∑ x : Classification.Path,(FrozenCarrier.nativeOutput core p.val).matrix (x,m) (x,n))=_
  by_cases h : m=n
  · subst n
    calc
      _=∑ x : Classification.Path,p.val.matter.matrix x x*p.val.mediator.matrix m m :=
        Finset.sum_congr rfl (fun x _ => native_diag p.val x m)
      _=sigma.matrix m m := by
        rw [← Finset.sum_mul,show (∑ x,p.val.matter.matrix x x)=1 from p.val.matter.trace_one,
          one_mul,mediator_fixed p]
  · simp_rw [native_CQ p _ _ _ _ h]
    rw [sigma_offdiag m n h]
    simp
theorem actual_native_channel (rho : Density Classification.Path) :
    nativeMatterChannel model rho.matrix=phi rho.matrix := by
  rw [nativeMatterChannel_density_return]
  exact native_matter (preparation rho (Parents.basisTarget 0) (Parents.basisTarget_normalized 0))
theorem quantum_actual (p : Preparation model) : quantum model (actualState model p)=
    (phi p.val.matter.matrix,(fun c => branch p.val.target c),deltaD model.spectral) := by
  apply Prod.ext (native_matter p)
  apply Prod.ext
  · funext c
    change conditionalComb (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) c=_
    rw [control_matrix,mediator_fixed p]
    apply conditionalComb_switch_nonzero _ p.val.target_normalized
    intro hz
    have hp := sigma_positive c
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  · rfl
def geometryValue : GValue model :=
  (.inl (fun c => (sigma.matrix c c).re),(fun c => sigma.matrix c c),model.force.potential,deltaN model.spectral)
theorem geometry_actual (p : Preparation model) : geometry model (actualState model p)=geometryValue := by
  apply Prod.ext
  · change Sum.inl (fun c => ((FrozenCarrier.mediatorOutput core p.val).matrix c c).re)=_
    rw [native_mediator]
    rfl
  · apply Prod.ext
    · funext c
      change sectorWeight (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) c=_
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
  have hR : p.val.matter.matrix=q.val.matter.matrix := phi_injective (congrArg Prod.fst h)
  have hbranch : branch p.val.target 0=branch q.val.target 0 :=
    congrFun (congrArg (fun v : QValue => v.2.1) h) 0
  have hW := PositivePackage.Product.switch_eq_of_target_products
    (PositivePackage.Product.target_products_of_branch_zero hbranch) sigma.matrix
  apply Subtype.ext
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core p.val).matrix=
      (FrozenCarrier.nativeOutput core q.val).matrix
    ext ⟨x,m⟩ ⟨y,n⟩
    rw [native_entry,native_entry,hR,mediator_fixed p,mediator_fixed q]
  · change switch p.val.target (FrozenCarrier.orderControl core p.val).matrix=
      switch q.val.target (FrozenCarrier.orderControl core q.val).matrix
    rw [control_matrix,control_matrix,mediator_fixed p,mediator_fixed q]
    exact hW

theorem order_dephased (p : Preparation model) : dephase (FrozenCarrier.orderProcess core p.val)=
    FrozenCarrier.orderProcess core p.val := by
  change dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)=
    switch p.val.target (FrozenCarrier.orderControl core p.val).matrix
  have hc := control_matrix p.val
  rw [mediator_fixed p] at hc
  simp only [hc,dephase_switch]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j; simp [diagonalControl]
  · simp [diagonalControl,Matrix.diagonal_apply,h,sigma_offdiag i j h]
theorem represented_dephased (j : State model) : dephaseObject model j.val=j.val := by
  rw [← preparationOf_return j]
  exact Prod.ext (nativeOrderPinch_fixed_CQ model _ (native_CQ (preparationOf j))) (order_dephased _)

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
  regimeDescription := "Positive-force classical random local unitaries; full AB and complex target; fixed biased diagonal M"
  auditEntries := [6191]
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
  change ("Positive-force classical random local unitaries; full AB and complex target; fixed biased diagonal M" : String)≠"" ∧
    ([6191] : List ℕ)≠[]
  decide
theorem actual_BaseLawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

def atom (i : Process.Qubit) : CMatrix Process.Qubit Process.Qubit := NativeClassicalWire.atomicMatrix i
theorem diagonal_atomic_sum (d : Process.Qubit → ℂ) : Matrix.diagonal d=∑ i,d i • atom i := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [atom,NativeClassicalWire.atomicMatrix,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,smul_eq_mul]
  · simp [atom,NativeClassicalWire.atomicMatrix,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,h,smul_eq_mul]
theorem actual_atomic_frame : AtomicFrame model 2 atom := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine ⟨(NativeClassicalWire.atomicMatrix_positive i).isHermitian,?_,?_⟩
    · simp only [atom,NativeClassicalWire.atomicMatrix,Matrix.diagonal_mul_diagonal]
      ext j k
      by_cases hjk : j=k <;> by_cases hji : j=i <;> simp [Matrix.diagonal_apply,hjk,hji]
    · intro hz
      have he := congrArg (fun X : CMatrix Process.Qubit Process.Qubit => X i i) hz
      norm_num [atom,NativeClassicalWire.atomicMatrix,Matrix.diagonal_apply] at he
  · intro i j hij
    simp only [atom,NativeClassicalWire.atomicMatrix,Matrix.diagonal_mul_diagonal]
    ext k l
    by_cases hkl : k=l <;> by_cases hki : k=i <;> by_cases hkj : k=j <;>
      simp_all [Matrix.diagonal_apply]
  · have h := (diagonal_atomic_sum (fun _ : Process.Qubit => (1 : ℂ))).symm
    simpa only [one_smul,Matrix.diagonal_one] using h
  · intro X
    rw [show X∈model.access ↔ ∃ d,X=Matrix.diagonal d from mem_access X]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d,hd.trans (diagonal_atomic_sum d)⟩
    · rintro ⟨d,hd⟩
      exact ⟨d,hd.trans (diagonal_atomic_sum d).symm⟩

theorem diagonal_conjugation_entry {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → ℂ) (X : CMatrix I I) (i j : I) :
    ((Matrix.diagonal s)ᴴ*X*Matrix.diagonal s) i j=star (s i)*X i j*s j := by
  simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal]
theorem actual_operational_closure : OperationalClosure model := by
  intro c X h a b
  change CMatrix (Process.Qubit × Process.Qubit) (Process.Qubit × Process.Qubit) at X
  change Fin 2 at c
  apply (mem_access_iff _).mpr
  intro g k hgk
  have hx := (mem_access_iff _).mp (h a b) g k hgk
  change X (a,g) (b,k)=0 at hx
  change ((alphabet.operation c)ᴴ*X*alphabet.operation c) (a,g) (b,k)=0
  simp only [operation_diagonal]
  rw [diagonal_conjugation_entry,hx]
  simp
theorem actual_GPT_classicality : classicality .gpt model :=
  ⟨⟨2,atom,actual_atomic_frame⟩,actual_operational_closure⟩
theorem actual_classical_primitive_law : FrozenCarrier.ClassicalPrimitiveLaw core := by
  refine ⟨rfl,?_⟩
  intro c X _hpos hCQ x y g k hgk
  simp only [global_diagonal]
  simp only [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [hCQ x y g k hgk]
  simp
theorem initial_CQ : NativeClassicalWire.CQ (FrozenCarrier.initial core point).matrix := by
  intro x y g k hgk
  change point.matter.matrix x y*sigma.matrix g k=0
  rw [sigma_offdiag g k hgk,mul_zero]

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

theorem actual_generator_law : GeneratorLaw model := by
  intro c
  exact PositivePackage.Physics.actual_generator_law (0 : Process.Qubit)
theorem actual_mediated_design : MediatedDesign model :=
  ⟨rfl,⟨(0 : Fin 2),rfl,rfl,PositivePackage.Physics.z_nonlocal⟩,
    ⟨(1 : Fin 2),rfl,rfl,PositivePackage.Physics.z_nonlocal⟩⟩
theorem actual_within_original_family : refinementFamily.Within model := by
  refine ⟨actual_mediated_design,?_⟩
  change 2+2+2+0+0+model.menu.length≤32768
  rw [menu_length]
  decide
theorem actual_shared_temporal : SharedWordLaw model := by
  refine ⟨1,PositiveBusBridge.layout,rfl,?_⟩
  change (1 : CMatrix Native Native)=
    ((1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path)) ⊗ₖ
      (1 : CMatrix (Fin 1) (Fin 1))).submatrix
      (sharedLayout model PositiveBusBridge.layout) (sharedLayout model PositiveBusBridge.layout)
  rw [Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
theorem actual_hybrid_coupling : HybridCouplingLaw model := ⟨rfl,rfl,trivial⟩
theorem actual_source_hypotheses (kappa : Comparator) : SourceHypotheses (row kappa) model :=
  ⟨⟨rfl,fun _ => Classification.productInput_separable⟩,
    PositivePackage.Physics.actual_newton,actual_generator_law,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal,Classification.productInput_separable⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,actual_hybrid_coupling⟩⟩
theorem actual_admitted (kappa : Comparator) : admitted (row kappa) model :=
  ⟨⟨actual_classical_primitive_law,initial_CQ⟩,(allowed_iff _).mpr rfl,
    actual_operational_closure,by
      intro q hq
      have h := actual_menu_legal q hq
      cases q <;> exact h⟩

theorem parity_dictionary : parity=Classification.pauliZ ⊗ₖ Classification.pauliZ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [parity,phase,Classification.pauliZ,Matrix.diagonal_apply,Matrix.kroneckerMap_apply]
def minus : Density Process.Qubit :=
  Classification.plusDensity.encode Classification.pauliZ (RetainedQubitFamilies.zSwitch_valid 1)
theorem pauliZ_star : Classification.pauliZᴴ=Classification.pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Classification.pauliZ,Matrix.conjTranspose_apply]
theorem conjugateP_plus : conjugateP Classification.productInput.matrix=(minus.tensor minus).matrix := by
  change parity*(Classification.plusDensity.matrix ⊗ₖ Classification.plusDensity.matrix)*parity=
    (Classification.pauliZ*Classification.plusDensity.matrix*Classification.pauliZᴴ) ⊗ₖ
      (Classification.pauliZ*Classification.plusDensity.matrix*Classification.pauliZᴴ)
  simp only [parity_dictionary,pauliZ_star,← Matrix.mul_kronecker_mul]
theorem actual_output_separable : Classification.SeparableMatrix
    (FrozenCarrier.nativeOutput core point).marginalRight.matrix := by
  refine ⟨2,fun i => if i=0 then 3/4 else 1/4,
    (fun i => if i=0 then Classification.plusDensity else minus),
    (fun i => if i=0 then Classification.plusDensity else minus),?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · rw [show (FrozenCarrier.nativeOutput core point).marginalRight.matrix=
      phi Classification.productInput.matrix from native_matter (preparation _ _ _)]
    rw [phi,conjugateP_plus,Fin.sum_univ_two]
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    rfl

/-- Positivity/trace law proved on an abstract density before the actual model.
Avoid reducing a whole concrete model during spectral hypothesis inference. -/
private theorem separable_negativity_zero (rho : Density Classification.Path)
    (hsep : Classification.SeparableMatrix rho.matrix) :
    negativity (Classification.partialTranspose rho.matrix)=0 := by
  have hp := Classification.separable_partialTranspose_positive _ hsep
  have ht : Matrix.trace (Classification.partialTranspose rho.matrix)=1 := rho.trace_one
  rw [negativity_eq_sum_negative _ hp.isHermitian ht]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hp.eigenvalues_nonneg i))

theorem actual_negativity : entanglementSignal model=0 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput core point).marginalRight.matrix)=0
  exact separable_negativity_zero _ actual_output_separable

/-- The positive interaction is actually nontrivial on the original ++ input. -/
theorem actual_channel_nontrivial : phi Classification.productInput.matrix≠Classification.productInput.matrix := by
  intro he
  have h := congrArg (fun X : CMatrix Classification.Path Classification.Path => X (0,0) (0,1)) he
  norm_num [phi,conjugateP_entry,Classification.productInput_matrix,phase,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h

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
theorem temporal_selected (z : Process.Qubit) : temporalSelected model point z=
    (1/2 : ℂ) • Classification.productInput.matrix := by
  have hd : (temporalDensity model point).matrix=sigma.matrix ⊗ₖ Classification.productInput.matrix := by
    change 1*((FrozenCarrier.orderControl core point).matrix ⊗ₖ Classification.productInput.matrix)*1ᴴ=_
    rw [control_matrix]
    simp
    rfl
  have ht : Matrix.trace (TemporalTest.orderProjector z*sigma.matrix*(TemporalTest.orderProjector z)ᴴ)=(1/2 : ℂ) := by
    delta TemporalTest.orderProjector
    fin_cases z <;>
      norm_num [Classification.plusDensity,sigma_entry,weight,
        Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
        Fin.sum_univ_two,map_ofNat,map_div₀,Complex.mul_re,Complex.mul_im,Complex.ext_iff]
  unfold temporalSelected
  rw [hd,selected_product_trace,ht]
theorem actual_bell_mass (z : Process.Qubit) : bellMass model point z=1/2 := by
  change (Matrix.trace (temporalSelected model point z)).re=1/2
  rw [temporal_selected,Matrix.trace_smul,Classification.productInput.trace_one]
  norm_num
theorem actual_bell_score (z : Process.Qubit) : bellScore model point z=0 := by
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
  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model point z)).re /
    (Matrix.trace (temporalSelected model point z)).re=0
  rw [temporal_selected,Matrix.mul_smul,Matrix.trace_smul,hn]
  simp
theorem actual_temporal_negative : temporalCompatible .neg model := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (1/100 : ℝ)≤bellMass model point 0
    rw [actual_bell_mass]; norm_num
  · intro z _
    change |bellScore model point z|+(1/100 : ℝ)≤2
    rw [actual_bell_score]; norm_num
theorem actual_force_signal : forceSignal model=1 := PositivePackage.Physics.actual_force_signal
theorem actual_observations (kappa : Comparator) : ObsCompatible model (row kappa) := by
  refine ⟨?_,?_,actual_temporal_negative,?_⟩
  · change (1/40 : ℝ)+1/1000<forceSignal model
    rw [actual_force_signal]; norm_num
  · change entanglementSignal model+(1/1000 : ℝ)≤1/100
    rw [actual_negativity]; norm_num
  · change predictedPSD OriginalNullWitness.spectral 100+(1/100 : ℝ)*(1/(10 : ℝ)^23)^2≤(1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num

theorem actual_compatible (kappa : Comparator) : model∈B (row kappa) :=
  ⟨actual_admitted kappa,actual_source_hypotheses kappa,actual_observations kappa⟩
theorem actual_lawful_compatible (kappa : Comparator) : LawfulCompatible (row kappa) model :=
  ⟨actual_compatible kappa,package,actual_BaseLawful⟩
theorem actual_guard (kappa : Comparator) : GuardLaw (row kappa) model :=
  ⟨⟨1,PositivePackage.Physics.actual_force_derivative⟩,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,actual_hybrid_coupling⟩,
    model,actual_within_original_family⟩
theorem original_noLawful_refuted (kappa : Comparator) :
    ¬ refinementFamily.NoLawfulRefinement (LawfulCompatible (row kappa)) :=
  refinementFamily.lawful_witness_refutes_obstruction model actual_within_original_family (actual_lawful_compatible kappa)
theorem original_foreclosure_refuted (kappa : Comparator) : ¬ ForeclosurePredicate (row kappa) :=
  fun h => original_noLawful_refuted kappa h.1
theorem no_foreclosure_certificate (kappa : Comparator) (m : Model) :
    ¬ certificate (row kappa) .foreclosure m := original_foreclosure_refuted kappa

def zeroState : State model := prepared (Density.basis (0,0)) (Parents.basisTarget 0) (Parents.basisTarget_normalized 0)
def plusZeroState : State model := prepared (Classification.plusDensity.tensor (Density.basis 0))
  (Parents.basisTarget 0) (Parents.basisTarget_normalized 0)
theorem actual_geometry_fibre_split : SplitPair (geometry model) (quantum model) := by
  refine ⟨zeroState,plusZeroState,(geometry_constant _).trans (geometry_constant _).symm,?_⟩
  intro h
  change quantum model (actualState model (preparation (Density.basis (0,0))
    (Parents.basisTarget 0) (Parents.basisTarget_normalized 0)))=
      quantum model (actualState model (preparation (Classification.plusDensity.tensor (Density.basis 0))
        (Parents.basisTarget 0) (Parents.basisTarget_normalized 0))) at h
  rw [quantum_actual,quantum_actual] at h
  have he := congrArg (fun q : QValue => q.1 (0,0) (1,0)) h
  change (phi (Density.basis (0,0)).matrix) (0,0) (1,0)=
    (phi (Classification.plusDensity.tensor (Density.basis 0)).matrix) (0,0) (1,0) at he
  norm_num [phi,conjugateP_entry,phase,Classification.plusDensity,Density.tensor,Density.basis_matrix,
    Matrix.kroneckerMap_apply,Matrix.single_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at he
theorem actual_not_ShadowG : ¬ ShadowGPredicate model := by
  intro h
  exact (not_factorsOnImage_iff_split _ _).mpr actual_geometry_fibre_split h.1

/-- Immediate semantic Q-shadow return from the actual injective Q readout.
This is set-theoretic descent on the reached image, not CPTP recovery. -/
theorem actual_dynamics_through_Q : DynamicsThroughQ model := by
  intro u v
  refine ⟨fun q => (futureQuantum model u v (Classical.choose q.property),
    futureGeometry model u v (Classical.choose q.property)),?_⟩
  intro j
  have he : Classical.choose (show ∃ k : State model,quantum model k=quantum model j from ⟨j,rfl⟩)=j :=
    quantum_injective (Classical.choose_spec (show ∃ k : State model,quantum model k=quantum model j from ⟨j,rfl⟩))
  simp only [he]
theorem actual_ShadowQ : ShadowQPredicate model :=
  ⟨⟨fun _ => geometryValue,geometry_constant⟩,⟨package,actual_BaseLawful⟩,
    actual_dynamics_through_Q,actual_quantum_recognition,actual_geometry_recognition,actual_preparation_return⟩
theorem original_shadowQ_member (kappa : Comparator) : Label.shadowQ∈V (row kappa) :=
  ⟨model,actual_compatible kappa,actual_ShadowQ⟩
theorem original_fourth_row_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ BaseLawful model package ∧ refinementFamily.Within model ∧
    classicality .gpt model ∧ GuardLaw (row kappa) model ∧
    forceSignal model=1 ∧ entanglementSignal model=0 ∧
    (∀ z,bellMass model point z=1/2 ∧ bellScore model point z=0) ∧
    ShadowQPredicate model ∧ ¬ ShadowGPredicate model ∧
    ¬ refinementFamily.NoLawfulRefinement (LawfulCompatible (row kappa)) ∧
    ¬ ForeclosurePredicate (row kappa) :=
  ⟨actual_compatible kappa,actual_BaseLawful,actual_within_original_family,actual_GPT_classicality,
    actual_guard kappa,actual_force_signal,actual_negativity,fun z => ⟨actual_bell_mass z,actual_bell_score z⟩,
    actual_ShadowQ,actual_not_ShadowG,original_noLawful_refuted kappa,original_foreclosure_refuted kappa⟩

end SixBirdsQGGR.Verdict.OriginalClassicalMediator
end

