import SixBirdsQGGR.Completion.CheckedRayAlignment

/-! A phase on any direction in the tensor product can be implemented
with at most three phases on product directions. The controlled alignment
acts only on the second row. No general two-body unitary is used as a control. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mass_unit (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (v : ι → ℂ) :
    mass (U *ᵥ v) = mass v := by
  rw [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,hU,one_mulVec]
  rfl

theorem rot_conj (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (v : ι → ℂ) (z : ℂ) :
    Uᴴ * rot (U *ᵥ v) z * U = rot v z := by
  have he : star (U *ᵥ v) ᵥ* U = star v := by
    rw [star_mulVec, vecMul_vecMul,hU,vecMul_one]
  rw [rot,proj,mass_unit U hU,mul_add,mul_one,add_mul,hU,mul_smul_comm,
    mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_vecMulVec,
    mulVec_mulVec,hU,one_mulVec,vecMulVec_mul,he]
  rfl

omit [DecidableEq ι] in
theorem scaled_copy (u w : ι → ℂ) (hu : u ≠ 0) :
    ∃ c : ℂ, mass w = mass (c • u) := by
  obtain ⟨hu₁,hu₂⟩ := Complex.pos_iff.mp
    (show 0 < mass u from dotProduct_star_self_pos_iff.mpr hu)
  obtain ⟨hw₁,hw₂⟩ := Complex.nonneg_iff.mp
    (show 0 ≤ mass w from dotProduct_star_self_nonneg w)
  let t := Real.sqrt ((mass w).re / (mass u).re)
  have he : t * t * (mass u).re = (mass w).re := by
    rw [← sq,Real.sq_sqrt (div_nonneg hw₁ hu₁.le),div_mul_cancel₀ _ hu₁.ne']
  have eu : ((mass u).re : ℂ) = mass u := Complex.ext rfl hu₂
  have ew : ((mass w).re : ℂ) = mass w := Complex.ext rfl hw₂
  refine ⟨(t : ℂ),?_⟩
  have ht := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul,Complex.ofReal_mul,eu,ew] at ht
  have tc : star (t : ℂ) = t := Complex.conj_ofReal t
  rw [mass,mass,star_smul,smul_dotProduct,dotProduct_smul,
    tc,smul_eq_mul,smul_eq_mul,← mul_assoc]
  exact ht.symm

abbrev Pair (M : Type) := Fin 2 × M

def tensor (a : Fin 2 → ℂ) (b : ι → ℂ) : Pair ι → ℂ :=
  fun p => a p.1 * b p.2

def ProductDir (v : Pair ι → ℂ) : Prop := ∃ a b, v = tensor a b

def lower (v : ι → ℂ) : Pair ι → ℂ := tensor ![0,1] v

omit [DecidableEq ι] in
theorem lower_pair (u : ι → ℂ) (v : Pair ι → ℂ) :
    star (lower u) ⬝ᵥ v = star u ⬝ᵥ (fun i => v (1,i)) := by
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,lower,tensor]

omit [DecidableEq ι] in
theorem lower_mass (u : ι → ℂ) : mass (lower u) = mass u := by
  rw [mass, lower_pair]
  simp [mass,lower,tensor]

theorem lower_act₀ (u : ι → ℂ) (v : Pair ι → ℂ) (z : ℂ) (i : ι) :
    (rot (lower u) z *ᵥ v) (0,i) = v (0,i) := by
  simp [rot_act,lower,tensor]

theorem lower_act₁ (u : ι → ℂ) (v : Pair ι → ℂ) (z : ℂ) (i : ι) :
    (rot (lower u) z *ᵥ v) (1,i) = (rot u z *ᵥ (fun i => v (1,i))) i := by
  rw [rot_act,rot_act,lower_mass,lower_pair]
  simp [lower,tensor]

theorem disentangle (v : Pair ι → ℂ) :
    ∃ (d : ι → ℂ) (a : ℂ), star a * a = 1 ∧ ProductDir (rot (lower d) a *ᵥ v) := by
  let u := fun i => v (0,i)
  let w := fun i => v (1,i)
  by_cases hu : u = 0
  · refine ⟨0,1,by simp,![0,1],w,?_⟩
    simp only [rot,sub_self,zero_smul,add_zero,one_mulVec]
    funext p
    rcases p with ⟨j,i⟩
    fin_cases j
    · simpa [u,tensor] using congrFun hu i
    · simp [w,tensor]
  obtain ⟨c,hc⟩ := scaled_copy u w hu
  obtain ⟨a,ha,he⟩ := align w (c • u) hc
  refine ⟨w - c • u,a,ha,![1,c],u,?_⟩
  funext p
  rcases p with ⟨j,i⟩
  fin_cases j
  · change (rot (lower (w - c • u)) a *ᵥ v) (0,i) = tensor ![1,c] u (0,i)
    rw [lower_act₀]
    simp [tensor,u]
  · change (rot (lower (w - c • u)) a *ᵥ v) (1,i) = tensor ![1,c] u (1,i)
    rw [lower_act₁]
    simpa [tensor,w] using congrFun he i

/-- Only phases on nonzero, separate local directions are retained. -/
structure Shot (M : Type) where
  direction : Pair M → ℂ
  product : ProductDir direction
  active : direction ≠ 0
  phase : ℂ
  unit : star phase * phase = 1

def Shot.op (s : Shot ι) := rot s.direction s.phase

/-- Lists in matrix product order, with the rightmost pulse first in time. -/
def Realizes (U : Matrix (Pair ι) (Pair ι) ℂ) (n : ℕ) : Prop :=
  ∃ l : List (Shot ι), l.length ≤ n ∧ (l.map Shot.op).prod = U

theorem realizes_mul {U V : Matrix (Pair ι) (Pair ι) ℂ} {n k : ℕ}
    (hu : Realizes U n) (hv : Realizes V k) : Realizes (U * V) (n+k) := by
  obtain ⟨l,h,e⟩ := hu
  obtain ⟨l',h',e'⟩ := hv
  exact ⟨l++l',by rw [List.length_append]; exact Nat.add_le_add h h',
    by rw [List.map_append,List.prod_append,e,e']⟩

theorem realizes_one {v : Pair ι → ℂ} (hv : ProductDir v) {z : ℂ} (hz : star z * z = 1) :
    Realizes (rot v z) 1 := by
  by_cases h : v = 0
  · exact ⟨[],by simp,by simp [h,rot,proj]⟩
  · exact ⟨[⟨v,hv,h,z,hz⟩],by simp,by simp [Shot.op]⟩

theorem realizes_rot (v : Pair ι → ℂ) {z : ℂ} (hz : star z * z = 1) :
    Realizes (rot v z) 3 := by
  obtain ⟨d,a,ha,hv⟩ := disentangle v
  have hd : ProductDir (lower d) := ⟨![0,1],d,rfl⟩
  have hinv : Realizes (rot (lower d) a)ᴴ 1 := by
    rw [rot_adj]
    exact realizes_one hd (by rw [star_star,mul_comm,ha])
  rw [← rot_conj _ (rot_unit (lower d) ha) v z]
  exact realizes_mul (realizes_mul hinv (realizes_one hv hz)) (realizes_one hd ha)

end SixBirdsQGGR.Completion.Gravity
