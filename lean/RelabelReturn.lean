import FormalRatio

/-! SOURCE ONLY: explicit vertex bijections transport full cuts, indexed edges,
all assignment sums and formal ratios. No label contraction or deletion. -/
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Relabel
variable {V W E : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype E]

def graph (e : V ≃ W) (G : CutGraph.Graph V E) : CutGraph.Graph W E where
  source a := e (G.source a)
  target a := e (G.target a)

theorem mapped_mem (e : V ≃ W) (S : Finset V) (y : W) :
    y ∈ S.map e.toEmbedding ↔ e.symm y ∈ S := by
  constructor
  · intro h
    obtain ⟨x, hx, hy⟩ := Finset.mem_map.mp h
    have he : e.symm y = x := by rw [← hy]; simp
    simpa only [he] using hx
  · intro h
    exact Finset.mem_map.mpr ⟨e.symm y, h, e.apply_symm_apply y⟩

def cuts (e : V ≃ W) (T A : Finset V) :
    CutGraph.Cut T A ≃ CutGraph.Cut (T.map e.toEmbedding) (A.map e.toEmbedding) where
  toFun s := ⟨fun y => s.val (e.symm y), by
    intro y hy
    have ht := (mapped_mem e T y).mp hy
    simpa only [mapped_mem] using s.property (e.symm y) ht⟩
  invFun s := ⟨fun x => s.val (e x), by
    intro x hx
    have ht : e x ∈ T.map e.toEmbedding := (mapped_mem e T (e x)).mpr (by simpa using hx)
    simpa only [mapped_mem, Equiv.symm_apply_apply] using s.property (e x) ht⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    change s.val (e.symm (e x)) = s.val x
    simp
  right_inv s := by
    apply Subtype.ext
    funext y
    change s.val (e (e.symm y)) = s.val y
    simp

theorem exponent_return (e : V ≃ W) (G : CutGraph.Graph V E)
    (T A : Finset V) (n : E → ℕ) (s : CutGraph.Cut T A) :
    exponent (graph e G) (T.map e.toEmbedding) (A.map e.toEmbedding) n (cuts e T A s) =
      exponent G T A n s := by
  simp [exponent, graph, cuts]

theorem polynomial_return (e : V ≃ W) (G : CutGraph.Graph V E)
    (T A : Finset V) (n : E → ℕ) :
    polynomial (graph e G) (T.map e.toEmbedding) (A.map e.toEmbedding) n =
      polynomial G T A n := by
  classical
  unfold polynomial
  rw [← (cuts e T A).sum_comp
    (fun s : CutGraph.Cut (T.map e.toEmbedding) (A.map e.toEmbedding) =>
      Polynomial.monomial
        (exponent (graph e G) (T.map e.toEmbedding) (A.map e.toEmbedding) n s) (1 : ℕ))]
  simp_rw [exponent_return]

theorem normalized_return (e : V ≃ W) (G : CutGraph.Graph V E)
    (T A : Finset V) (n : E → ℕ) :
    Ratio.normalized (graph e G) (T.map e.toEmbedding) (A.map e.toEmbedding) n =
      Ratio.normalized G T A n := by
  have hz := polynomial_return e G T ∅ n
  simp only [Finset.map_empty] at hz
  unfold Ratio.normalized
  rw [polynomial_return, hz]

end SixBirdsQGGR.CutPartition.Relabel
