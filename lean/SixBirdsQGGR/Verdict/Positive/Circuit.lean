import SixBirdsQGGR.Verdict.Positive.Steps

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open ProcessEmbedding

abbrev Code := Fin 7
abbrev Full := Joint Pair

def side (c : Code) :=
  if h : c.val < 5 then which ⟨c.val,h⟩ else c.val == 6

def step (c : Code) : Mat Full :=
  if h : c.val < 5 then slide (hop ⟨c.val,h⟩) else tick (c.val == 6)

theorem step_site (c : Code) : ∃ U, site (side c) U = step c := by
  unfold side step
  split
  · exact slide_site _
  · exact tick_site _

def op (c : Code) : Mat (Joint Bit) := (step_site c).choose

theorem op_site (c : Code) : site (side c) (op c) = step c := (step_site c).choose_spec

theorem step_adj (c : Code) : (step c)ᴴ = step c := by
  unfold step; split
  · rw [slide_adj, hop, Equiv.symm_swap]
  · exact tick_adj _

theorem step_sq (c : Code) : step c * step c = 1 := by
  unfold step; split
  · exact (show ∀ n : Edge, slide (hop n) * slide (hop n) = 1 from fun n => by
      have hh := (slide_unitary (hop n)).1
      rwa [slide_adj,hop,Equiv.symm_swap] at hh) _
  · exact tick_sq _

theorem op_adj (c : Code) : (op c)ᴴ = op c := by
  apply site_inj (side c)
  rw [site_adj,op_site,step_adj]

theorem op_sq (c : Code) : op c * op c = 1 := by
  apply site_inj (side c)
  rw [site_mul,op_site,step_sq,site_one]

def alpha : NativeAlphabet Code Addr where
  lab c := if side c then .b else .a
  operation := op
  unitary c := by change (op c)ᴴ * op c = 1; rw [op_adj,op_sq]

theorem step_global (c : Code) : globalOperation alpha c = step c := by
  rw [← op_site]
  simp only [globalOperation, site, orderLab, alpha]
  cases side c <;> rfl

def Transports (W : Mat Full) : Prop :=
  ∃ (σ : Equiv.Perm Slot) (U : Slot → Mat Quad), W = blockOp σ U ∧ ∀ s, Motion s (σ s) (U s)

theorem transports_one : Transports 1 :=
  ⟨Equiv.refl _,fun _ => 1,blockOp_id.symm,motion_id⟩

theorem transports_mul {U V : Mat Full} (hu : Transports U) (hv : Transports V) :
    Transports (U * V) := by
  obtain ⟨σ,A,rfl,ha⟩ := hu
  obtain ⟨τ,B,rfl,hb⟩ := hv
  exact ⟨_,_,blockOp_mul _ _ _ _,fun s => motion_mul (ha (τ s)) (hb s)⟩

theorem transports_step (c : Code) : Transports (step c) := by
  unfold step; split
  · exact ⟨_,_,rfl,fun s => edge_motion _ _ (hop_order _ s)⟩
  · exact ⟨_,_,rfl,fun s => ⟨rfl,clock_diag s _⟩⟩

theorem all_words (w : List Code) : Transports (circuit alpha w) := by
  induction w with
  | nil => exact transports_one
  | cons c w ih =>
    rw [circuit,step_global]
    exact transports_mul ih (transports_step c)

def native : List Code := [0,1,2,3,4,3,2,1,0]
def temporal : List Code := [5,6]
def exchange := Equiv.swap firstSlot lastSlot

theorem temporal_word : circuit alpha temporal = tick true * tick false := by
  simp only [temporal,circuit,step_global,Matrix.one_mul]; rfl

set_option maxHeartbeats 1500000 in
theorem native_word : circuit alpha native = slide exchange := by
  have hh (n : Edge) : step ⟨n.val, by omega⟩ = slide (hop n) := by
    simp [step,n.isLt]
  simp only [native,circuit,step_global,Matrix.one_mul]
  rw [show step 0 = slide (hop 0) from hh 0,show step 1 = slide (hop 1) from hh 1,
    show step 2 = slide (hop 2) from hh 2,show step 3 = slide (hop 3) from hh 3,
    show step 4 = slide (hop 4) from hh 4]
  simp only [slide_mul]
  apply congrArg slide
  apply Equiv.ext
  rintro ⟨c,r⟩; fin_cases c <;> fin_cases r <;> decide +kernel

