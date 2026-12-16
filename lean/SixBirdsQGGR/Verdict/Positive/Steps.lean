import SixBirdsQGGR.Verdict.Positive.Blocks
import SixBirdsQGGR.Verdict.Positive.Locality

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open FixedMediatorWords hiding Qubit
open Axis Ph
abbrev Edge := Fin 5

def lo (n : Edge) : Slot := (0,n.castSucc)
def hi (n : Edge) : Slot := (0,n.succ)
def hop (n : Edge) := Equiv.swap (lo n) (hi n)

def which (n : Edge) : Bool := n.val % 2 == 1

theorem gates_local (n : Edge) : localTurns (which n) (gates n.val) = true := by
  fin_cases n <;> decide +kernel

/-- Block phases in the laboratory conventions. -/
def eta (s : Slot) : Ph :=
  if s.1 = 0 then match s.2.val with
    | 2 => i
    | 3 => j
    | 4 | 5 => m
    | _ => p
  else p

def A (s : Slot) := val (eta s) • F s

theorem phase_un (r : Ph) : val r * star (val r) = 1 := by cases r <;> simp [val]

theorem Au (s : Slot) : Uni (A s) := uni_phase _ (Fu _) _ (phase_un _)

def edgeTransport (s t : Slot) := A t * (A s)ᴴ

theorem edge_adj (s t : Slot) : (edgeTransport s t)ᴴ = edgeTransport t s := by
  rw [edgeTransport, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; rfl

theorem edge_mul (s t r : Slot) :
    edgeTransport t r * edgeTransport s t = edgeTransport s r := by
  rw [edgeTransport, edgeTransport, edgeTransport, Matrix.mul_assoc,
    ← Matrix.mul_assoc (A t)ᴴ, (Au _).1, Matrix.one_mul]

theorem edge_id (s : Slot) : edgeTransport s s = 1 := (Au _).2

theorem edge_run (s t : Slot) :
    edgeTransport s t = (val (eta t) * star (val (eta s))) • run (path s t) := by
  rw [path_run, edgeTransport, A, A, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

theorem edge_act (s t : Slot) (M : Mat Quad) :
    act (edgeTransport s t) M = act (run (path s t)) M := by
  rw [edge_run, act_phase]
  rw [star_mul',star_star,mul_mul_mul_comm,phase_un,mul_comm (star _),phase_un,mul_one]

theorem edge_motion (s t : Slot) (h : s.1 = t.1) : Motion s t (edgeTransport s t) := by
  refine ⟨h,?_⟩
  rw [edge_run, Matrix.mul_smul, Matrix.smul_mul]
  exact diag_smul (path_motion s t h).2 _

theorem run_hop (n : Edge) : run (path (lo n) (hi n)) = run (gates n.val) := by
  rw [path_run]
  fin_cases n
  · change (1 : Mat Quad) * (run (undo (gates 0)))ᴴ = run (gates 0)
    rw [run_undo, Matrix.one_mul, Matrix.conjTranspose_conjTranspose]
  · change run (gates 1) * (1 : Mat Quad)ᴴ = run (gates 1)
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
  · change run (gates 1 ++ gates 2) * (run (gates 1))ᴴ = _
    rw [run_append, Matrix.mul_assoc, (run_uni _).2, Matrix.mul_one]
  · change run ((gates 1 ++ gates 2) ++ gates 3) * (run (gates 1 ++ gates 2))ᴴ = _
    rw [run_append _ (gates 3), Matrix.mul_assoc, (run_uni _).2, Matrix.mul_one]
  · change run (((gates 1 ++ gates 2) ++ gates 3) ++ gates 4) *
      (run ((gates 1 ++ gates 2) ++ gates 3))ᴴ = _
    rw [run_append _ (gates 4), Matrix.mul_assoc, (run_uni _).2, Matrix.mul_one]

theorem hop_site (n : Edge) (s : Slot) :
    ∃ U, site (which n) U = edgeTransport s (hop n s) := by
  have he : ∃ U, site (which n) U = edgeTransport (lo n) (hi n) := by
    obtain ⟨U,hu⟩ := site_run _ _ (gates_local n)
    rw [edge_run,run_hop,← hu]
    exact ⟨_,site_smul _ _ _⟩
  by_cases hl : s = lo n
  · subst s; rw [hop,Equiv.swap_apply_left]; exact he
  by_cases hr : s = hi n
  · subst s; rw [hop,Equiv.swap_apply_right]
    obtain ⟨U,hu⟩ := he
    exact ⟨Uᴴ,by rw [site_adj,hu,edge_adj]⟩
  · rw [hop,Equiv.swap_apply_of_ne_of_ne hl hr,edge_id]
    exact ⟨_,site_one _⟩

theorem hop_order (n : Edge) (s : Slot) : s.1 = (hop n s).1 := by
  by_cases hl : s = lo n
  · subst s; rw [hop,Equiv.swap_apply_left]; rfl
  by_cases hr : s = hi n
  · subst s; rw [hop,Equiv.swap_apply_right]; rfl
  rw [hop,Equiv.swap_apply_of_ne_of_ne hl hr]


/-- Pull the passive matter bit outside a permutation of mediator slots. -/
theorem site_block (b : Bool) (σ : Equiv.Perm Slot) (U : Slot → Mat (Bit × Pair)) :
    site b (blockOp σ U) = blockOp σ (fun s => site b (U s)) := by
  apply part_ext; intro s t; rw [part_blockOp]
  ext ⟨⟨a,c⟩,i⟩ ⟨⟨r,d⟩,j⟩
  cases b <;> by_cases he : σ t = s <;>
    simp [part, site, orderLab, bgLayout, agLayout, joinIdx, idx, blockOp, he]

def slide (σ : Equiv.Perm Slot) := blockOp σ (fun s => edgeTransport s (σ s))

theorem slide_adj (σ : Equiv.Perm Slot) : (slide σ)ᴴ = slide σ.symm := by
  rw [slide, blockOp_adj, slide]
  simp only [Equiv.apply_symm_apply,edge_adj]

theorem slide_mul (σ τ : Equiv.Perm Slot) : slide σ * slide τ = slide (τ.trans σ) := by
  rw [slide, slide, blockOp_mul, slide]
  simp only [edge_mul,Equiv.trans_apply]

theorem slide_id : slide (Equiv.refl _) = 1 := by
  simp only [slide,Equiv.refl_apply,edge_id,blockOp_id]

theorem slide_unitary (σ : Equiv.Perm Slot) : Uni (slide σ) := by
  simp only [Uni,slide_adj,slide_mul,Equiv.self_trans_symm,Equiv.symm_trans_self,slide_id,and_self]

def tick (b : Bool) :=
  blockOp (Equiv.refl _) (fun s => pa (clockSpin b s.1))

theorem tick_adj (b : Bool) : (tick b)ᴴ = tick b := by
  rw [tick,blockOp_adj]
  simp only [Equiv.refl_symm,Equiv.refl_apply,pa_adj]

theorem tick_sq (b : Bool) : tick b * tick b = 1 := by
  rw [tick,blockOp_mul]; simp only [Equiv.refl_apply, pa_sq]; exact blockOp_id

theorem tick_site (b : Bool) : ∃ U, site b U = tick b := by
  choose U hu using fun s : Slot => site_pa b (clockSpin b s.1) (by cases b <;> rfl)
  refine ⟨blockOp (Equiv.refl _) U, ?_⟩
  rw [site_block,tick]
  simp only [hu]

theorem slide_site (n : Edge) : ∃ U, site (which n) U = slide (hop n) := by
  choose U hu using hop_site n
  exact ⟨blockOp (hop n) U, by rw [site_block,slide]; simp only [hu]⟩

