import SixBirdsQGGR.Codes.RecoveryContraction

/-! A shared edge ket is extracted from both recoveries. Its independence from
both logical indices is derived from the two actual partial contractions. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

theorem joint_left_same (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (a : S) (i k : A a) (e : RecoverySupport W a) (j : B a) (t : RecoveryRight W) :
    jointCompression W (⟨a,(i,e)⟩,t) ⟨a,(k,j)⟩=
      if i=k then ∑ q, star (rightRecoveryEmbedding W q t)*recoveryFactor W a e (j,q) else 0 := by
  rw [jointCompression,product_contraction_left,right_local_entry]
  change (∑ q, star (rightRecoveryEmbedding W q t)*leftContract W (⟨a,(i,e)⟩,q) ⟨a,(k,j)⟩)=_
  simp_rw [leftContract_same W h]
  by_cases hi : i=k <;> simp [hi]

theorem joint_left_cross (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (a b : S) (hab : a≠b) (i : A a) (e : RecoverySupport W a)
    (k : A b) (j : B b) (t : RecoveryRight W) :
    jointCompression W (⟨a,(i,e)⟩,t) ⟨b,(k,j)⟩=0 := by
  rw [jointCompression,product_contraction_left,right_local_entry]
  change (∑ q, star (rightRecoveryEmbedding W q t)*leftContract W (⟨a,(i,e)⟩,q) ⟨b,(k,j)⟩)=_
  simp [leftContract_cross W h a b hab]

theorem joint_right_same (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W)
    (a : S) (j l : B a) (f : RightRecoverySupport W a) (i : A a) (z : RecoveryLeft W) :
    jointCompression W (z,⟨a,(j,f)⟩) ⟨a,(i,l)⟩=
      if j=l then ∑ p, star (recoveryEmbedding W p z)*rightRecoveryFactor W a f (i,p) else 0 := by
  rw [jointCompression,product_contraction_right,left_local_entry]
  change (∑ p, star (recoveryEmbedding W p z)*rightContract W (p,⟨a,(j,f)⟩) ⟨a,(i,l)⟩)=_
  simp_rw [rightContract_same W h]
  by_cases hj : j=l <;> simp [hj]

theorem joint_right_cross (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W)
    (a b : S) (hab : a≠b) (j : B a) (f : RightRecoverySupport W a)
    (i : A b) (l : B b) (z : RecoveryLeft W) :
    jointCompression W (z,⟨a,(j,f)⟩) ⟨b,(i,l)⟩=0 := by
  rw [jointCompression,product_contraction_right,left_local_entry]
  change (∑ p, star (recoveryEmbedding W p z)*rightContract W (p,⟨a,(j,f)⟩) ⟨b,(i,l)⟩)=_
  simp [rightContract_cross W h a b hab]

/-- The ket is an actual coefficient of the doubly compressed original W.
The next theorems prove independence from these chosen logical indices. -/
def recoveredEdge (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :
    RecoverySupport W a × RightRecoverySupport W a → ℂ := fun x =>
  jointCompression W
    (⟨a,(Classical.choice (inferInstance : Nonempty (A a)),x.1)⟩,
     ⟨a,(Classical.choice (inferInstance : Nonempty (B a)),x.2)⟩)
    ⟨a,(Classical.choice (inferInstance : Nonempty (A a)),
      Classical.choice (inferInstance : Nonempty (B a)))⟩

theorem joint_diagonal (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W)
    (a : S) (i : A a) (j : B a) (e : RecoverySupport W a) (f : RightRecoverySupport W a) :
    jointCompression W (⟨a,(i,e)⟩,⟨a,(j,f)⟩) ⟨a,(i,j)⟩=recoveredEdge W a (e,f) := by
  let i0 : A a := Classical.choice (inferInstance : Nonempty (A a))
  let j0 : B a := Classical.choice (inferInstance : Nonempty (B a))
  change _=jointCompression W (⟨a,(i0,e)⟩,⟨a,(j0,f)⟩) ⟨a,(i0,j0)⟩
  calc
    _ = jointCompression W (⟨a,(i0,e)⟩,⟨a,(j,f)⟩) ⟨a,(i0,j)⟩ := by
      simp [joint_left_same W hL]
    _ = _ := by simp [joint_right_same W hR]

theorem joint_same (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W)
    (a : S) (i k : A a) (j l : B a) (e : RecoverySupport W a) (f : RightRecoverySupport W a) :
    jointCompression W (⟨a,(i,e)⟩,⟨a,(j,f)⟩) ⟨a,(k,l)⟩=
      if i=k ∧ j=l then recoveredEdge W a (e,f) else 0 := by
  by_cases hi : i=k
  · subst k
    by_cases hj : j=l
    · subst l
      simpa using joint_diagonal W hL hR a i j e f
    · simp [joint_right_same W hR,hj]
  · simp [joint_left_same W hL,hi]

/-- Exact recognition of the original compressed encoder, including every
unequal-sector and unequal-logical-index zero. -/
theorem joint_eq_encoding (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    jointCompression W=OAQEC.encoding (recoveredEdge W) (A := A) (B := B) := by
  ext ⟨⟨a,i,e⟩,⟨b,j,f⟩⟩ ⟨c,k,l⟩
  by_cases hab : a=b
  · subst b
    rw [OAQEC.encoding_same]
    by_cases hac : a=c
    · subst c
      rw [joint_same W hL hR]
      simp [Sigma.mk.inj_iff,Prod.mk.injEq,eq_comm]
    · rw [joint_left_cross W hL a c hac]
      simp [Sigma.mk.inj_iff,Ne.symm hac]
  · rw [OAQEC.encoding_cross _ a b hab]
    by_cases hac : a=c
    · subst c
      exact joint_right_cross W hR b a (Ne.symm hab) j f k l ⟨a,(i,e)⟩
    · exact joint_left_cross W hL a c hac i e k l ⟨b,(j,f)⟩

theorem recovered_normal_form (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    W=(recoveryEmbedding W ⊗ₖ rightRecoveryEmbedding W)*
      OAQEC.encoding (recoveredEdge W) (A := A) (B := B) := by
  rw [← joint_eq_encoding W hL hR]
  exact joint_reconstruct W hL hR

end SixBirdsQGGR.AbstractRecovery
