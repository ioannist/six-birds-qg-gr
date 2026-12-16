import SixBirdsQGGR.Literature.ActualPairOrbit

/-! P6310 SOURCE CANDIDATE. ROOT alone compiles/qualifies this packet.
The finite-support field core is included in the SAME lp(N×N,C,2), without
an occupation cutoff. The printed scalar epsilon=m*Phi is retained.
No ODE, intertwining, symmetry or evolution is supplied as a record field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Complex

namespace SixBirdsQGGR.Literature.ActualPairOrbit.FieldHilbertJoin

abbrev Core := SourceField.Core
abbrev ket := ActualOccupationWickReturn.ket
abbrev root := ActualOccupationWickReturn.root

private theorem ket_eq_single (n m : ℕ) :
    ket n m=Finsupp.single (n,m) 1 := rfl

private theorem root_zero : root 0=0 := by
  have h := ActualOccupationWickReturn.root_sq 0
  apply sq_eq_zero_iff.mp
  simpa only [Nat.cast_zero] using h

/-- Literal coordinate inclusion; finiteness proves actual square summability. -/
def inclusion : Core →ₗ[ℂ] Fock where
  toFun f := ⟨(fun j => f j),(memℓp_zero f.finite_support).of_exponent_ge (by norm_num)⟩
  map_add' f g := by apply lp.ext; rfl
  map_smul' c f := by apply lp.ext; rfl

@[simp] theorem inclusion_apply (f : Core) (j : ℕ×ℕ) : inclusion f j=f j := rfl

theorem inclusion_injective : Function.Injective inclusion := by
  intro f g h
  apply Finsupp.ext
  intro j
  exact congrArg (fun v : Fock => v j) h

@[simp] theorem inclusion_ket (n m : ℕ) :
    inclusion (ket n m)=lp.single 2 (n,m) 1 := by
  apply lp.ext
  funext j
  simp [ket_eq_single,inclusion_apply,lp.single_apply,Pi.single_apply,Finsupp.single_apply,eq_comm]

/-- The independent occupation l2 norm, specified before proving preservation. -/
def coreL2Norm (f : Core) : ℝ := Real.sqrt (∑ j ∈ f.support,‖f j‖^2)

theorem inclusion_norm_square (f : Core) :
    ‖inclusion f‖^2=∑ j ∈ f.support,‖f j‖^2 := by
  have hs : inclusion f=∑ j ∈ f.support,lp.single 2 j (f j) := by
    apply lp.ext
    funext j
    simp only [inclusion_apply,lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
    simpa only [Finset.sum_pi_single] using
      (show f j=(if j∈f.support then f j else 0) by
        by_cases h : j∈f.support
        · simp [h]
        · simp [h,Finsupp.notMem_support_iff.mp h])
  rw [hs]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_sum_single (by norm_num : (0:ℝ)<(2:ENNReal).toReal)
      (fun j : ℕ×ℕ => f j) f.support

theorem inclusion_norm (f : Core) : ‖inclusion f‖=coreL2Norm f := by
  rw [coreL2Norm,← inclusion_norm_square]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- Exact distance preservation for the independently specified occupation l2 norm. -/
theorem inclusion_distance (f g : Core) :
    ‖inclusion f-inclusion g‖=coreL2Norm (f-g) := by
  rw [← map_sub,inclusion_norm]

/-- A type synonym isolates the occupation l2 topology from any other possible
topology on the algebraic Finsupp core. Its norm is identified with the explicit
finite sum above, rather than being an operator-domain or ODE premise. -/
def CoreL2 := Core
instance coreL2AddCommGroup : AddCommGroup CoreL2 :=
  inferInstanceAs (AddCommGroup Core)
instance coreL2Module : Module ℂ CoreL2 := inferInstanceAs (Module ℂ Core)
def coreL2Inclusion : CoreL2 →ₗ[ℂ] Fock := inclusion
instance coreL2NormedAddCommGroup : NormedAddCommGroup CoreL2 :=
  NormedAddCommGroup.induced CoreL2 Fock coreL2Inclusion inclusion_injective
instance coreL2NormedSpace : NormedSpace ℂ CoreL2 :=
  NormedSpace.induced ℂ CoreL2 Fock coreL2Inclusion

theorem coreL2_norm_formula (f : CoreL2) : ‖f‖=coreL2Norm f :=
  inclusion_norm f

/-- Bundled genuine linear isometry for the finite-support occupation l2 core. -/
def isometricInclusion : CoreL2 →ₗᵢ[ℂ] Fock :=
  { coreL2Inclusion with norm_map' := fun _ => rfl }

/-- Explicit finite-support witness for the actual number-weight domain. -/
def weightedCore : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun j : ℕ×ℕ =>
    ((1+j.1+j.2:ℕ):ℂ) • ket j.1 j.2)

theorem weightedCore_apply (f : Core) (j : ℕ×ℕ) :
    weightedCore f j=((1+j.1+j.2:ℕ):ℂ)*f j := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,Finsupp.add_apply,hf,hg,mul_add]
  | single k c =>
    by_cases h : k=j
    · subst k
      simp [weightedCore,ket_eq_single,smul_eq_mul,mul_comm] <;> ring
    · simp [weightedCore,ket_eq_single,Finsupp.single_apply,h,Ne.symm h]

theorem inclusion_number_domain (f : Core) : NumberDomain (inclusion f) := by
  exact ⟨inclusion (weightedCore f),fun j => weightedCore_apply f j⟩

private theorem single_eq_smul_ket (j : ℕ×ℕ) (c : ℂ) :
    Finsupp.single j c=c • ket j.1 j.2 := by
  simp [ket_eq_single,Finsupp.smul_single]

/-- Creation pair coordinate, including p=0 or q=0. -/
theorem creation_pair_coordinate (f : Core) (p q : ℕ) :
    (SourceField.ad (SourceField.bd f)) (p,q)=
      root p*root q*f (p-1,q-1) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add,Finsupp.add_apply,hf,hg,mul_add]
  | single j c =>
    rcases j with ⟨n,m⟩
    rw [single_eq_smul_ket]
    simp only [map_smul,ActualOccupationWickReturn.createB_ket,
      ActualOccupationWickReturn.createA_ket,Finsupp.smul_apply,smul_eq_mul]
    cases p with
    | zero => simp [ket_eq_single,root_zero,Finsupp.single_apply,Prod.mk.injEq]
    | succ p =>
      cases q with
      | zero => simp [ket_eq_single,root_zero,Finsupp.single_apply,Prod.mk.injEq]
      | succ q =>
        by_cases hn : n=p <;> by_cases hm : m=q <;>
          simp [ket_eq_single,Finsupp.single_apply,Prod.mk.injEq,hn,hm,
            mul_comm,mul_left_comm,mul_assoc]

/-- Annihilation pair coordinate; empty occupations vanish rather than wrap. -/
theorem annihilation_pair_coordinate (f : Core) (p q : ℕ) :
    (SourceField.b (SourceField.a f)) (p,q)=
      root (p+1)*root (q+1)*f (p+1,q+1) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add,Finsupp.add_apply,hf,hg,mul_add]
  | single j c =>
    rcases j with ⟨n,m⟩
    rw [single_eq_smul_ket]
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]
    change c*(ActualOccupationWickReturn.annihilateB
        (ActualOccupationWickReturn.annihilateA (ket n m))) (p,q)=
      root (p+1)*root (q+1)*(c*ket n m (p+1,q+1))
    cases n with
    | zero =>
      rw [ActualOccupationWickReturn.annihilateA_zero,map_zero]
      simp [ket_eq_single,Finsupp.single_apply,Prod.mk.injEq]
    | succ n =>
      cases m with
      | zero =>
        rw [ActualOccupationWickReturn.annihilateA_succ,map_smul,
          ActualOccupationWickReturn.annihilateB_zero]
        simp [ket_eq_single,Finsupp.single_apply,Prod.mk.injEq]
      | succ m =>
        rw [ActualOccupationWickReturn.annihilateA_succ,map_smul,
          ActualOccupationWickReturn.annihilateB_succ]
        by_cases hn : n=p <;> by_cases hm : m=q <;>
          simp [ket_eq_single,Finsupp.single_apply,Prod.mk.injEq,hn,hm,
            smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

theorem number_coordinate (f : Core) (p q : ℕ) :
    SourceField.number f (p,q)=((p+q:ℕ):ℂ)*f (p,q) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,Finsupp.add_apply,hf,hg,mul_add]
  | single j c =>
    rcases j with ⟨n,m⟩
    rw [single_eq_smul_ket,map_smul,SourceField.number_ket]
    by_cases hn : n=p <;> by_cases hm : m=q <;>
      simp [ket_eq_single,Finsupp.single_apply,Prod.mk.injEq,hn,hm,
        smul_eq_mul,Nat.cast_add,mul_comm,mul_left_comm,mul_assoc] <;> ring

theorem pair_coordinate (f : Core) (p q : ℕ) :
    SourceField.pair f (p,q)=
      root p*root q*f (p-1,q-1)+
      root (p+1)*root (q+1)*f (p+1,q+1) := by
  change (SourceField.ad (SourceField.bd f)) (p,q)+
    (SourceField.b (SourceField.a f)) (p,q)=_
  rw [creation_pair_coordinate,annihilation_pair_coordinate]

theorem root_mul (p q : ℕ) :
    root p*root q=(Real.sqrt ((p*q:ℕ):ℝ):ℂ) := by
  change (Real.sqrt (p:ℝ):ℂ)*(Real.sqrt (q:ℝ):ℂ)=_
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg p),Complex.ofReal_mul]

def epsilon (s : Cell) : ℝ := s.m*s.Phi

/-- Independently specified printed rest-cell operator coordinate:
free energy plus m*Phi*(number - 3*pair + identity).
The domain is specified separately in PrintedGeneratorGraph. -/
def printedGeneratorRaw (s : Cell) (f : Fock) (j : ℕ×ℕ) : ℂ :=
  ((s.m*s.c^2:ℝ):ℂ)*((j.1+j.2:ℕ):ℂ)*f j+
  ((s.m*s.Phi:ℝ):ℂ)*
    (((j.1+j.2:ℕ):ℂ)*f j-
      3*((Real.sqrt ((j.1*j.2:ℕ):ℝ):ℂ)*f (j.1-1,j.2-1)+
        (Real.sqrt (((j.1+1)*(j.2+1):ℕ):ℝ):ℂ)*f (j.1+1,j.2+1))+f j)

def PrintedGeneratorGraph (s : Cell) (f g : Fock) : Prop :=
  NumberDomain f ∧ ∀ j,g j=printedGeneratorRaw s f j

theorem printed_eq_active_offset (s : Cell) (f : Fock) (j : ℕ×ℕ) :
    printedGeneratorRaw s f j=activeGeneratorRaw s f j+(epsilon s:ℂ)*f j := by
  simp only [printedGeneratorRaw,activeGeneratorRaw,epsilon]
  delta A B
  push_cast
  ring

/-- Exact graph equality, on the unchanged SAME weighted Hilbert domain. -/
theorem printedGraph_iff_activeGraph_offset (s : Cell) (f g : Fock) :
    PrintedGeneratorGraph s f g ↔
      ActiveGeneratorGraph s f (g-(epsilon s:ℂ) • f) := by
  constructor
  · rintro ⟨hf,hg⟩
    refine ⟨hf,?_⟩
    intro j
    change g j-(epsilon s:ℂ)*f j=activeGeneratorRaw s f j
    rw [hg,printed_eq_active_offset]
    ring
  · rintro ⟨hf,hg⟩
    refine ⟨hf,?_⟩
    intro j
    have hh := hg j
    change g j-(epsilon s:ℂ)*f j=activeGeneratorRaw s f j at hh
    rw [printed_eq_active_offset]
    linear_combination hh

/-- ALL-core literal field polynomial intertwines with SAME Hilbert generator. -/
theorem source_full_intertwining (s : Cell) (f : Core) (j : ℕ×ℕ) :
    inclusion (SourceField.fullHamiltonian s.m s.c s.hbar s.Phi f) j=
      printedGeneratorRaw s (inclusion f) j := by
  rw [SourceField.source_full_hamiltonian s.hm s.hc.ne' s.hhbar.ne']
  rcases j with ⟨p,q⟩
  change ((s.m*s.c^2+s.m*s.Phi:ℝ):ℂ)*SourceField.number f (p,q)+
    ((-3*s.m*s.Phi:ℝ):ℂ)*SourceField.pair f (p,q)+
    ((s.m*s.Phi:ℝ):ℂ)*f (p,q)=_
  rw [number_coordinate,pair_coordinate,root_mul,root_mul]
  simp only [printedGeneratorRaw,inclusion_apply]
  push_cast
  ring

theorem source_full_graph (s : Cell) (f : Core) :
    PrintedGeneratorGraph s (inclusion f)
      (inclusion (SourceField.fullHamiltonian s.m s.c s.hbar s.Phi f)) :=
  ⟨inclusion_number_domain f,source_full_intertwining s f⟩

theorem source_full_active_coordinate (s : Cell) (f : Core) (j : ℕ×ℕ) :
    inclusion (SourceField.fullHamiltonian s.m s.c s.hbar s.Phi f) j=
      activeGeneratorRaw s (inclusion f) j+(epsilon s:ℂ)*inclusion f j := by
  rw [source_full_intertwining,printed_eq_active_offset]

/-- Discriminating scalar control: the printed vacuum energy is not discarded. -/
theorem source_vacuum_scalar (s : Cell) :
    inclusion (SourceField.fullHamiltonian s.m s.c s.hbar s.Phi (ket 0 0))
      (0,0)=(epsilon s:ℂ) := by
  rw [source_full_intertwining,inclusion_ket]
  simp [printedGeneratorRaw,epsilon,lp.single_apply,Pi.single_apply]

theorem scalar_omission_changes_vacuum_equation (s : Cell)
    (he : epsilon s≠0) :
    printedGeneratorRaw s (inclusion (ket 0 0)) (0,0)≠
      activeGeneratorRaw s (inclusion (ket 0 0)) (0,0) := by
  rw [printed_eq_active_offset]
  have h1 : inclusion (ket 0 0) (0,0)=1 := by
    rw [inclusion_ket]
    exact lp.single_apply_self _ _ _
  rw [h1,mul_one]
  intro h
  have hc : (epsilon s:ℂ)=0 := by linear_combination h
  exact he (by exact_mod_cast hc)

theorem numberDomain_smul (c : ℂ) {f : Fock} (hf : NumberDomain f) :
    NumberDomain (c • f) := by
  rcases hf with ⟨g,hg⟩
  refine ⟨c • g,?_⟩
  intro j
  change c*g j=((1+j.1+j.2:ℕ):ℂ)*(c*f j)
  rw [hg]
  ring

theorem activeRaw_smul (s : Cell) (c : ℂ) (f : Fock) (j : ℕ×ℕ) :
    activeGeneratorRaw s (c • f) j=c*activeGeneratorRaw s f j := by
  change ((A s:ℂ)*((j.1+j.2:ℕ):ℂ))*(c*f j)+
    (B s:ℂ)*(Real.sqrt ((j.1*j.2:ℕ):ℝ):ℂ)*(c*f (j.1-1,j.2-1))+
    (B s:ℂ)*(Real.sqrt (((j.1+1)*(j.2+1):ℕ):ℝ):ℂ)*
      (c*f (j.1+1,j.2+1))=_
  simp only [activeGeneratorRaw]
  ring

def scalarPhase (s : Cell) (t : ℝ) : ℂ :=
  Complex.exp (((-epsilon s*t/s.hbar:ℝ):ℂ)*I)
def phaseRate (s : Cell) : ℂ := ((-epsilon s/s.hbar:ℝ):ℂ)*I

theorem scalarPhase_hasDerivAt (s : Cell) (t : ℝ) :
    HasDerivAt (scalarPhase s) (scalarPhase s t*phaseRate s) t := by
  have h := (((hasDerivAt_id t).const_mul (-epsilon s)).div_const s.hbar).ofReal_comp
  change HasDerivAt (fun u : ℝ => Complex.exp (((-epsilon s*u/s.hbar:ℝ):ℂ)*I))
    (Complex.exp (((-epsilon s*t/s.hbar:ℝ):ℂ)*I)*
      (((-epsilon s/s.hbar:ℝ):ℂ)*I)) t
  simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,id_eq,mul_one]
    using (h.mul_const I).cexp

theorem scalarPhase_norm (s : Cell) (t : ℝ) : ‖scalarPhase s t‖=1 := by
  simp [scalarPhase,Complex.norm_exp]

@[simp] theorem scalarPhase_zero (s : Cell) : scalarPhase s 0=1 := by
  simp [scalarPhase]

theorem phaseRate_energy (s : Cell) :
    ((s.hbar:ℂ)*I)*phaseRate s=(epsilon s:ℂ) := by
  have hh : (s.hbar:ℂ)≠0 := by exact_mod_cast s.hhbar.ne'
  simp only [phaseRate,Complex.ofReal_div,Complex.ofReal_neg]
  calc
    _ = ((s.hbar:ℂ)*(-(epsilon s:ℂ)/(s.hbar:ℂ)))*(I*I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; field_simp [hh] <;> ring

def printedOrbit (s : Cell) (n : ℕ) (t : ℝ) : Fock :=
  scalarPhase s t • orbit s n t
def printedOrbitDerivative (s : Cell) (n : ℕ) (t : ℝ) : Fock :=
  scalarPhase s t • orbitDerivative s n t+
    (scalarPhase s t*phaseRate s) • orbit s n t

theorem printedOrbit_hasDerivAt (s : Cell) (n : ℕ) (t : ℝ) :
    HasDerivAt (printedOrbit s n) (printedOrbitDerivative s n t) t := by
  exact (scalarPhase_hasDerivAt s t).smul (orbit_hasDerivAt s n t)

theorem printedOrbit_initial (s : Cell) (n : ℕ) :
    printedOrbit s n 0=lp.single 2 (n,0) 1 := by
  simp [printedOrbit,orbit_initial]

theorem printedOrbit_norm (s : Cell) (n : ℕ) (t : ℝ) :
    ‖printedOrbit s n t‖=1 := by
  rw [printedOrbit,norm_smul,scalarPhase_norm,orbit_norm,one_mul]

theorem printedOrbit_schrodinger (s : Cell) (n : ℕ) (t : ℝ) :
    PrintedGeneratorGraph s (printedOrbit s n t)
      (((s.hbar:ℂ)*I) • printedOrbitDerivative s n t) := by
  refine ⟨numberDomain_smul _ (orbit_number_domain s n t),?_⟩
  intro j
  have ho := (orbit_schrodinger s n t).2 j
  change ((s.hbar:ℂ)*I)*orbitDerivative s n t j=
    activeGeneratorRaw s (orbit s n t) j at ho
  rw [printed_eq_active_offset,printedOrbit,activeRaw_smul]
  change ((s.hbar:ℂ)*I)*
    (scalarPhase s t*orbitDerivative s n t j+
      (scalarPhase s t*phaseRate s)*orbit s n t j)=
    scalarPhase s t*activeGeneratorRaw s (orbit s n t) j+
      (epsilon s:ℂ)*(scalarPhase s t*orbit s n t j)
  calc
    _ = scalarPhase s t*(((s.hbar:ℂ)*I)*orbitDerivative s n t j)+
        scalarPhase s t*(((s.hbar:ℂ)*I)*phaseRate s)*orbit s n t j := by ring
    _ = _ := by rw [ho,phaseRate_energy]; ring

theorem printedOrbit_vacuum_coordinate (s : Cell) (n m : ℕ) (t : ℝ) :
    printedOrbit s n t (m,0)=if m=n then
      scalarPhase s t*vacuumFactor s t*conditionalMultiplier s t^n else 0 := by
  change scalarPhase s t*orbit s n t (m,0)=_
  rw [orbit_vacuum_coordinate]
  split_ifs <;> simp [mul_assoc]

/-- Full printed rest-cell strong solution, all n and real time; epsilon is
restored in BOTH equation and computed vacuum factor. -/
theorem actual_printed_source_cell_orbit (s : Cell) (n : ℕ) (t : ℝ) :
    ‖printedOrbit s n t‖=1 ∧
    HasDerivAt (printedOrbit s n) (printedOrbitDerivative s n t) t ∧
    PrintedGeneratorGraph s (printedOrbit s n t)
      (((s.hbar:ℂ)*I) • printedOrbitDerivative s n t) ∧
    (∀ m : ℕ,printedOrbit s n t (m,0)=if m=n then
      scalarPhase s t*vacuumFactor s t*conditionalMultiplier s t^n else 0) :=
  ⟨printedOrbit_norm s n t,printedOrbit_hasDerivAt s n t,
    printedOrbit_schrodinger s n t,(fun m => printedOrbit_vacuum_coordinate s n m t)⟩

end SixBirdsQGGR.Literature.ActualPairOrbit.FieldHilbertJoin
end
