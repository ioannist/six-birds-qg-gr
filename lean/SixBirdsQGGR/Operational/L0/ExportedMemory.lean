import SixBirdsQGGR.Operational.LocalMemoryChronology
import SixBirdsQGGR.Operational.HistoryAncillaryTesters

/-! Exported terminal laboratory memory is retained coherently, including
cross-memory matrix entries. Geometry is native scalar history data. The generic
process tester accepts arbitrary W and contains no source or target statistic.
The two programs are separately local; no cross-lab adaptive feedback is inferred. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Operational.History.ExportedMemory
open Process Wiring

theorem sum_pull_two {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (f : A → B → Z → ℂ) :
    (∑ a, ∑ b, ∑ z, f a b z) = ∑ z, ∑ a, ∑ b, f a b z := by
  calc
    _ = ∑ a, ∑ z, ∑ b, f a b z := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_pull_four {A B C D Z : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
    (f : A → B → C → D → Z → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ z, f a b c d z) =
      ∑ z, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d z := by
  calc
    _ = ∑ a, ∑ b, ∑ z, ∑ c, ∑ d, f a b c d z := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact sum_pull_two _
    _ = _ := sum_pull_two _

variable {α β α' β' γ H K : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]
  [Fintype H] [Fintype K]

abbrev Out (α' β' γ : Type*) := ((α' × β') × γ) × Final

def block (A : CMatrix (α' × Qubit) (α × Qubit)) (a : α') (i : α) :
    CMatrix Qubit Qubit := fun x y => A (a,x) (i,y)

def localFactor (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit)) (a : α') (b : β')
    (u : α × β) (l : Lab) : ℂ :=
  localAmplitude (block A a u.1) (block B b u.2) l

/-- Actual scalar chronological path with all terminal memory indices live. -/
def path (ψ : Qubit → ℂ) (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit)) (p : Out α' β' γ) (u : α × β) : ℂ :=
  pathAmplitude ψ (block A p.1.1.1 u.1) (block B p.1.1.2 u.2) p.2.2 p.2.1

theorem path_ab (ψ : Qubit → ℂ) (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit)) (a : α') (b : β') (g : γ)
    (t : Qubit) (u : α × β) :
    path ψ A B (((a,b),g),(t,0)) u =
      (block B b u.2 *ᵥ (block A a u.1 *ᵥ ψ)) t := path_zero _ _ _ _

theorem path_ba (ψ : Qubit → ℂ) (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit)) (a : α') (b : β') (g : γ)
    (t : Qubit) (u : α × β) :
    path ψ A B (((a,b),g),(t,1)) u =
      (block A a u.1 *ᵥ (block B b u.2 *ᵥ ψ)) t := path_one _ _ _ _

def single (s : Data) (ψ : Qubit → ℂ)
    (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (Out α' β' γ) (Out α' β' γ) :=
  fun p q => ∑ u : α × β, ∑ v : α × β,
    σ (u,p.1.2) (v,q.1.2) * weight s p.2.2 q.2.2 * path ψ A B p u * star (path ψ A B q v)

def family (s : Data) (ψ : Qubit → ℂ)
    (A : H → CMatrix (α' × Qubit) (α × Qubit))
    (B : K → CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (Out α' β' γ) (Out α' β' γ) :=
  ∑ h, ∑ k, single s ψ (A h) (B k) σ

/-- Generic W contraction, independently of any particular source or geometry.
The order of the rectangular source-Choi indices preserves its full transpose. -/
def processOutput (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : CMatrix (Out α' β' γ) (Out α' β' γ) :=
  fun p q => ∑ u : α × β, ∑ v : α × β, ∑ i : Lab, ∑ j : Lab,
    σ (u,p.1.2) (v,q.1.2) *
    M ((v.1,j.1),(q.1.1.1,j.2.1)) ((u.1,i.1),(p.1.1.1,i.2.1)) *
    N ((v.2,j.2.2.1),(q.1.1.2,j.2.2.2)) ((u.2,i.2.2.1),(p.1.1.2,i.2.2.2)) *
    W (attach i p.2) (attach j q.2)

/-- Factorized full complex path equality; no positivity or normalization is needed. -/
theorem single_return (s : Data) (ψ : Qubit → ℂ)
    (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    processOutput (switch ψ (matrix s)) (sourceChoi (fun _ : Unit => A))
      (sourceChoi (fun _ : Unit => B)) σ = single s ψ A B σ := by
  rw [← Ancillary.coefficient_return]
  ext p q
  simp only [processOutput,single,sourceChoi_entry,Fintype.sum_unique,
    Ancillary.coefficient,labIndex,finalIndex,attach,path,pathAmplitude,
    localAmplitude,block,star_sum,Finset.mul_sum,Finset.sum_mul,star_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Source-Choi contraction is linear in each actual instrument slot. -/
theorem processOutput_sum_left {Z : Type*} [Fintype Z] (W : CMatrix Wire Wire)
    (M : Z → CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    processOutput W (∑ z, M z) N σ = ∑ z, processOutput W (M z) N σ := by
  ext p q
  simp only [processOutput,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  exact sum_pull_four _

/-- Independent of any Kraus representation: the second slot is linear too. -/
theorem processOutput_sum_right {Z : Type*} [Fintype Z] (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : Z → CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    processOutput W M (∑ z, N z) σ = ∑ z, processOutput W M (N z) σ := by
  ext p q
  simp only [processOutput,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  exact sum_pull_four _

theorem sourceChoi_as_singles (A : H → CMatrix (α' × Qubit) (α × Qubit)) :
    sourceChoi A = ∑ h, sourceChoi (fun _ : Unit => A h) := by
  ext x y
  rcases x with ⟨u,p⟩
  rcases y with ⟨v,q⟩
  simp only [sourceChoi_entry,Matrix.sum_apply,Fintype.sum_unique]

/-- Full hidden-label CP return; no report, including a zero report, is removed. -/
theorem family_return (s : Data) (ψ : Qubit → ℂ)
    (A : H → CMatrix (α' × Qubit) (α × Qubit))
    (B : K → CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    processOutput (switch ψ (matrix s)) (sourceChoi A) (sourceChoi B) σ =
      family s ψ A B σ := by
  rw [sourceChoi_as_singles A,sourceChoi_as_singles B,processOutput_sum_left]
  simp_rw [processOutput_sum_right,single_return]
  rfl

/-- Native full outputs depend only on the actual CP maps of both lab histories. -/
theorem family_cp_congr {H' K' : Type*} [Fintype H'] [Fintype K']
    (s : Data) (ψ : Qubit → ℂ)
    (A : H → CMatrix (α' × Qubit) (α × Qubit))
    (B : K → CMatrix (β' × Qubit) (β × Qubit))
    (A' : H' → CMatrix (α' × Qubit) (α × Qubit))
    (B' : K' → CMatrix (β' × Qubit) (β × Qubit))
    (hA : sourceChoi A = sourceChoi A') (hB : sourceChoi B = sourceChoi B')
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    family s ψ A B σ = family s ψ A' B' σ := by
  rw [← family_return,← family_return,hA,hB]

end SixBirdsQGGR.Operational.History.ExportedMemory
