import SixBirdsQGGR.Replica.Moments.Bundling
import SixBirdsQGGR.Replica.Moments.Region

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype B] [DecidableEq B]
variable {δ : E→Type u} {β : B→Type u}
  [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)] [∀ e,Nonempty (δ e)]
  [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)] [∀ b,Nonempty (β b)]

theorem sum_rotate_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A→B→C→ℂ) : (∑ a,∑ b,∑ c,f a b c)=∑ c,∑ a,∑ b,f a b c := by
  calc
    _ = ∑ a,∑ c,∑ b,f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum_reverse_four {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A→B→C→D→ℂ) : (∑ d,∑ c,∑ b,∑ a,f a b c d)=∑ a,∑ b,∑ c,∑ d,f a b c d := by
  calc
    _ = ∑ d,∑ c,∑ a,∑ b,f a b c d := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ d,∑ a,∑ c,∑ b,f a b c d := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = ∑ a,∑ d,∑ c,∑ b,f a b c d := Finset.sum_comm
    _ = ∑ a,∑ d,∑ b,∑ c,f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = ∑ a,∑ b,∑ d,∑ c,f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

def replica1 (q : ∀ e,Quad (δ e)) (z : ∀ b,β b×β b) : Global δ β :=
  diagonalConfig (fun e => (q e).1) (fun b => (z b).1)
def replica2 (A : Finset B) (q : ∀ e,Quad (δ e)) (z : ∀ b,β b×β b) : Global δ β :=
  diagonalConfig (fun e => (q e).2.1) (mix A (fun b => (z b).2) (fun b => (z b).1))
def replica3 (q : ∀ e,Quad (δ e)) (z : ∀ b,β b×β b) : Global δ β :=
  diagonalConfig (fun e => (q e).2.2.1) (fun b => (z b).2)
def replica4 (A : Finset B) (q : ∀ e,Quad (δ e)) (z : ∀ b,β b×β b) : Global δ β :=
  diagonalConfig (fun e => (q e).2.2.2) (mix A (fun b => (z b).1) (fun b => (z b).2))

def scaleFourth : ℂ := eprScale (δ := δ)*star (eprScale (δ := δ))*
  eprScale (δ := δ)*star (eprScale (δ := δ))

theorem amplitude_fourth (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (x y z w : Boundary β) :
    amplitude G attach s x*star (amplitude G attach s y)*
      amplitude G attach s z*star (amplitude G attach s w)=
    scaleFourth (δ := δ)*∑ a : ∀ e,δ e,∑ b : ∀ e,δ e,∑ c : ∀ e,δ e,∑ d : ∀ e,δ e,
      productVector G attach s (diagonalConfig a x)*star (productVector G attach s (diagonalConfig b y))*
        productVector G attach s (diagonalConfig c z)*star (productVector G attach s (diagonalConfig d w)) := by
  change (eprScale (δ := δ)*(∑ a,productVector G attach s (diagonalConfig a x)))*
    star (eprScale (δ := δ)*(∑ b,productVector G attach s (diagonalConfig b y)))*
    (eprScale (δ := δ)*(∑ c,productVector G attach s (diagonalConfig c z)))*
    star (eprScale (δ := δ)*(∑ d,productVector G attach s (diagonalConfig d w)))=_
  simp only [star_mul,star_sum]
  calc
    _ = scaleFourth (δ := δ)*
        ((∑ a,productVector G attach s (diagonalConfig a x))*
          (∑ b,star (productVector G attach s (diagonalConfig b y)))*
          (∑ c,productVector G attach s (diagonalConfig c z))*
          (∑ d,star (productVector G attach s (diagonalConfig d w)))) := by
      unfold scaleFourth
      ring
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact sum_reverse_four _

/-- Expansion of the actual raw partial-trace-square observable into the
native four internal replicas and two output replicas. No spin sum is its definition. -/
theorem numerator_expansion (G : CutGraph.Graph V E) (attach : B→V) (s : Sample G attach δ β)
    (A : Finset B) :
    numerator A (boundaryOperator G attach s)=
      scaleFourth (δ := δ)*∑ z : ∀ b,β b×β b,∑ q : ∀ e,Quad (δ e),
        productVector G attach s (replica1 q z)*star (productVector G attach s (replica2 A q z))*
          productVector G attach s (replica3 q z)*star (productVector G attach s (replica4 A q z)) := by
  rw [numerator_entries]
  calc
    _ = ∑ x : Boundary β,∑ y : Boundary β,scaleFourth (δ := δ)*
        ∑ a : ∀ e,δ e,∑ b : ∀ e,δ e,∑ c : ∀ e,δ e,∑ d : ∀ e,δ e,
          productVector G attach s (diagonalConfig a x)*
            star (productVector G attach s (diagonalConfig b (mix A y x)))*
            productVector G attach s (diagonalConfig c y)*
            star (productVector G attach s (diagonalConfig d (mix A x y))) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simpa only [boundaryOperator,raw,Matrix.vecMulVec_apply,Pi.star_apply,mul_assoc] using
        amplitude_fourth G attach s x (mix A y x) y (mix A x y)
    _ = scaleFourth (δ := δ)*∑ x : Boundary β,∑ y : Boundary β,
        ∑ a : ∀ e,δ e,∑ b : ∀ e,δ e,∑ c : ∀ e,δ e,∑ d : ∀ e,δ e,
          productVector G attach s (diagonalConfig a x)*
            star (productVector G attach s (diagonalConfig b (mix A y x)))*
            productVector G attach s (diagonalConfig c y)*
            star (productVector G attach s (diagonalConfig d (mix A x y))) := by
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [sum_pair_functions]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      rw [sum_quad_functions]
      rfl

def mean (G : CutGraph.Graph V E) (attach : B→V) (f : Sample G attach δ β→ℂ) : ℂ :=
  ∑ s,(probability G attach s : ℂ)*f s

theorem mean_sum {J : Type*} [Fintype J] (G : CutGraph.Graph V E) (attach : B→V)
    (f : Sample G attach δ β→J→ℂ) :
    mean G attach (fun s => ∑ j,f s j)=∑ j,mean G attach (fun s => f s j) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_const_mul (G : CutGraph.Graph V E) (attach : B→V) (c : ℂ)
    (f : Sample G attach δ β→ℂ) : mean G attach (fun s => c*f s)=c*mean G attach f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem averaged_expansion (G : CutGraph.Graph V E) (attach : B→V) (A : Finset B) :
    mean G attach (fun s : Sample G attach δ β => numerator A (boundaryOperator G attach s))=
      scaleFourth (δ := δ)*(∏ v,localCoefficient (δ := δ) (β := β) G attach v)*
      ∑ σ : V→Bool,∑ z : ∀ b,β b×β b,∑ q : ∀ e,Quad (δ e),
        ∏ v,localChoice (view G attach (replica1 q z) v) (view G attach (replica2 A q z) v)
          (view G attach (replica3 q z) v) (view G attach (replica4 A q z) v) (σ v) := by
  simp_rw [numerator_expansion]
  rw [mean_const_mul]
  simp_rw [mean_sum]
  unfold mean
  simp_rw [independent_vector_fourth]
  let coeff : ℂ := ∏ v,localCoefficient (δ := δ) (β := β) G attach v
  let R : (V→Bool)→(∀ b,β b×β b)→(∀ e,Quad (δ e))→ℂ := fun σ z q =>
    ∏ v,localChoice (view G attach (replica1 q z) v) (view G attach (replica2 A q z) v)
      (view G attach (replica3 q z) v) (view G attach (replica4 A q z) v) (σ v)
  change scaleFourth (δ := δ)*(∑ z,∑ q,coeff*(∑ σ,R σ z q))=
    scaleFourth (δ := δ)*coeff*(∑ σ,∑ z,∑ q,R σ z q)
  simp_rw [← Finset.mul_sum]
  simpa only [mul_assoc] using congrArg (fun r : ℂ => (scaleFourth (δ := δ)*coeff)*r)
    (sum_rotate_three (fun z q σ => R σ z q))

end SixBirdsQGGR.Replica.NativeMoments
