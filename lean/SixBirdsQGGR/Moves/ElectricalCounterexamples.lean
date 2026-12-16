import SixBirdsQGGR.Moves.GraphCounterexamples

/-! Electrical responses derived from the same graph edges/capacities used
by the real min-cut witnesses. `schurOne` eliminates the last vertex only;
its nonzero pivot and its harmonic-current interpretation are proved below.
All rational statements are exact finite matrix statements. The final real
harmonic statements supply their scalar extension to arbitrary real voltages. -/

noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.Moves.Counterexamples
open CutGraph

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def signedIncidence {V E : Type*} [DecidableEq V] (G : CutGraph.Graph V E)
    (e : E) (v : V) : ℚ :=
  (if G.source e = v then 1 else 0) - (if G.target e = v then 1 else 0)

/-- `B diag(c) Bᵀ`, built from the actual endpoints and primitive capacities.
Loops vanish and parallel edge labels are summed separately. -/
def laplacian {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℚ) : Matrix V V ℚ :=
  fun i j => ∑ e, c e * signedIncidence G e i * signedIncidence G e j

def schurOne {n : ℕ} (L : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun i j =>
  L i.castSucc j.castSucc -
    L i.castSucc (Fin.last n) * (L (Fin.last n) (Fin.last n))⁻¹ *
      L (Fin.last n) j.castSucc

def pathResponse : Matrix (Fin 2) (Fin 2) ℚ :=
  schurOne (laplacian pathGraph pathCapacity)
def edgeResponse : Matrix (Fin 2) (Fin 2) ℚ := laplacian edgeGraph edgeCapacity
def triangleResponse : Matrix (Fin 3) (Fin 3) ℚ :=
  laplacian triangleGraph triangleCapacity
def starResponse : Matrix (Fin 3) (Fin 3) ℚ :=
  schurOne (laplacian starGraph starCapacity)

theorem path_laplacian : laplacian pathGraph pathCapacity =
    !![1, 0, -1; 0, 2, -2; -1, -2, 3] := by
  decide +kernel
theorem edge_laplacian : laplacian edgeGraph edgeCapacity = !![1, -1; -1, 1] := by
  decide +kernel
theorem triangle_laplacian : laplacian triangleGraph triangleCapacity =
    !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
  decide +kernel
theorem star_laplacian : laplacian starGraph starCapacity =
    !![2, 0, 0, -2; 0, 2, 0, -2; 0, 0, 2, -2; -2, -2, -2, 6] := by
  decide +kernel
theorem internal_pivots :
    (laplacian pathGraph pathCapacity) 2 2 = 3 ∧
    (laplacian starGraph starCapacity) 3 3 = 6 ∧
    (laplacian pathGraph pathCapacity) 2 2 ≠ 0 ∧
    (laplacian starGraph starCapacity) 3 3 ≠ 0 := by
  norm_num [path_laplacian, star_laplacian]

theorem path_response : pathResponse = !![2/3, -2/3; -2/3, 2/3] := by
  decide +kernel
theorem star_response : starResponse =
    !![4/3, -2/3, -2/3; -2/3, 4/3, -2/3; -2/3, -2/3, 4/3] := by
  decide +kernel
theorem path_response_ratio : pathResponse = (2/3 : ℚ) • edgeResponse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [path_response, edgeResponse, edge_laplacian]
theorem star_response_ratio : starResponse = (2/3 : ℚ) • triangleResponse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [star_response, triangleResponse, triangle_laplacian]
theorem path_response_ne : pathResponse ≠ edgeResponse := by
  intro h
  have he := congrFun (congrFun h 0) 0
  norm_num [path_response, edgeResponse, edge_laplacian] at he
theorem star_response_ne : starResponse ≠ triangleResponse := by
  intro h
  have he := congrFun (congrFun h 0) 0
  norm_num [star_response, triangleResponse, triangle_laplacian] at he

def pathExtension (u : Fin 2 → ℚ) : Fin 3 → ℚ :=
  ![u 0, u 1, (u 0 + 2 * u 1) / 3]
def starExtension (u : Fin 3 → ℚ) : Fin 4 → ℚ :=
  ![u 0, u 1, u 2, (u 0 + u 1 + u 2) / 3]

/-- Zero internal current and the actual boundary current. This identifies
the Schur complement as the Dirichlet-to-Neumann map, rather than assigning
a desired response matrix to a graph. -/
theorem path_harmonic (u : Fin 2 → ℚ) :
    ((laplacian pathGraph pathCapacity).mulVec (pathExtension u)) 2 = 0 ∧
    (∀ i : Fin 2, pathExtension u i.castSucc = u i) ∧
    (∀ i : Fin 2,
      ((laplacian pathGraph pathCapacity).mulVec (pathExtension u)) i.castSucc =
        pathResponse.mulVec u i) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [path_laplacian, pathExtension, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · change ((laplacian pathGraph pathCapacity).mulVec (pathExtension u)) 0 = (pathResponse).mulVec u 0
      norm_num [path_laplacian, pathExtension, path_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring
    · change ((laplacian pathGraph pathCapacity).mulVec (pathExtension u)) 1 = (pathResponse).mulVec u 1
      norm_num [path_laplacian, pathExtension, path_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring

theorem star_harmonic (u : Fin 3 → ℚ) :
    ((laplacian starGraph starCapacity).mulVec (starExtension u)) 3 = 0 ∧
    (∀ i : Fin 3, starExtension u i.castSucc = u i) ∧
    (∀ i : Fin 3,
      ((laplacian starGraph starCapacity).mulVec (starExtension u)) i.castSucc =
        starResponse.mulVec u i) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [star_laplacian, starExtension, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · change ((laplacian starGraph starCapacity).mulVec (starExtension u)) 0 = (starResponse).mulVec u 0
      norm_num [star_laplacian, starExtension, star_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring
    · change ((laplacian starGraph starCapacity).mulVec (starExtension u)) 1 = (starResponse).mulVec u 1
      norm_num [star_laplacian, starExtension, star_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring
    · change ((laplacian starGraph starCapacity).mulVec (starExtension u)) 2 = (starResponse).mulVec u 2
      norm_num [star_laplacian, starExtension, star_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring

theorem path_harmonic_unique (u : Fin 2 → ℚ) (x : Fin 3 → ℚ)
    (hx : ∀ i : Fin 2, x i.castSucc = u i)
    (hzero : ((laplacian pathGraph pathCapacity).mulVec x) 2 = 0) :
    x = pathExtension u := by
  have h0 : x 0 = u 0 := hx 0
  have h1 : x 1 = u 1 := hx 1
  have hc : x 2 = (u 0 + 2 * u 1) / 3 := by
    norm_num [path_laplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      h0, h1] at hzero
    linarith
  funext i
  fin_cases i <;> simp [pathExtension, h0, h1, hc]
theorem star_harmonic_unique (u : Fin 3 → ℚ) (x : Fin 4 → ℚ)
    (hx : ∀ i : Fin 3, x i.castSucc = u i)
    (hzero : ((laplacian starGraph starCapacity).mulVec x) 3 = 0) :
    x = starExtension u := by
  have h0 : x 0 = u 0 := hx 0
  have h1 : x 1 = u 1 := hx 1
  have h2 : x 2 = u 2 := hx 2
  have hc : x 3 = (u 0 + u 1 + u 2) / 3 := by
    norm_num [star_laplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      h0, h1, h2] at hzero
    change -(2 * u 0) + (-(2 * u 1) + (-(2 * u 2) + 6 * x 3)) = 0 at hzero
    linarith
  funext i
  fin_cases i <;> simp [starExtension, h0, h1, h2, hc]

/-- Scalar extension of the graph-derived rational matrix. -/
def realMatrix {V W : Type*} (M : Matrix V W ℚ) : Matrix V W ℝ :=
  fun i j => M i j

/-- Direct real weighted Laplacian from exactly the real capacities supplied
to the min-cut model, before any rational matrix is cast. -/
def realLaplacian {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℚ) : Matrix V V ℝ := fun i j =>
  ∑ e, realCapacity c e *
    ((if G.source e = i then 1 else 0) - (if G.target e = i then 1 else 0)) *
    ((if G.source e = j then 1 else 0) - (if G.target e = j then 1 else 0))

theorem real_laplacian_return {V E : Type*} [DecidableEq V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℚ) :
    realMatrix (laplacian G c) = realLaplacian G c := by
  ext i j
  simp only [realMatrix, laplacian, realLaplacian, realCapacity, signedIncidence,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> norm_num

def realSchurOne {n : ℕ} (L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  L i.castSucc j.castSucc -
    L i.castSucc (Fin.last n) * (L (Fin.last n) (Fin.last n))⁻¹ *
      L (Fin.last n) j.castSucc

theorem real_schur_return {n : ℕ} (L : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :
    realMatrix (schurOne L) = realSchurOne (realMatrix L) := by
  ext i j
  simp [realMatrix, schurOne, realSchurOne]

theorem actual_real_responses :
    realMatrix pathResponse = realSchurOne (realLaplacian pathGraph pathCapacity) ∧
    realMatrix edgeResponse = realLaplacian edgeGraph edgeCapacity ∧
    realMatrix triangleResponse = realLaplacian triangleGraph triangleCapacity ∧
    realMatrix starResponse = realSchurOne (realLaplacian starGraph starCapacity) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pathResponse, real_schur_return, real_laplacian_return]
  · exact real_laplacian_return _ _
  · exact real_laplacian_return _ _
  · rw [starResponse, real_schur_return, real_laplacian_return]

def realPathExtension (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![u 0, u 1, (u 0 + 2 * u 1) / 3]
def realStarExtension (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![u 0, u 1, u 2, (u 0 + u 1 + u 2) / 3]

theorem real_path_harmonic (u : Fin 2 → ℝ) :
    ((realMatrix (laplacian pathGraph pathCapacity)).mulVec (realPathExtension u)) 2 = 0 ∧
    (∀ i : Fin 2, realPathExtension u i.castSucc = u i) ∧
    (∀ i : Fin 2,
      ((realMatrix (laplacian pathGraph pathCapacity)).mulVec
        (realPathExtension u)) i.castSucc = (realMatrix pathResponse).mulVec u i) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [realMatrix, path_laplacian, realPathExtension, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · change ((realMatrix (laplacian pathGraph pathCapacity)).mulVec (realPathExtension u)) 0 = (realMatrix pathResponse).mulVec u 0
      norm_num [realMatrix, path_laplacian, realPathExtension, path_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring
    · change ((realMatrix (laplacian pathGraph pathCapacity)).mulVec (realPathExtension u)) 1 = (realMatrix pathResponse).mulVec u 1
      norm_num [realMatrix, path_laplacian, realPathExtension, path_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring

theorem real_star_harmonic (u : Fin 3 → ℝ) :
    ((realMatrix (laplacian starGraph starCapacity)).mulVec (realStarExtension u)) 3 = 0 ∧
    (∀ i : Fin 3, realStarExtension u i.castSucc = u i) ∧
    (∀ i : Fin 3,
      ((realMatrix (laplacian starGraph starCapacity)).mulVec
        (realStarExtension u)) i.castSucc = (realMatrix starResponse).mulVec u i) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [realMatrix, star_laplacian, realStarExtension, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · change ((realMatrix (laplacian starGraph starCapacity)).mulVec (realStarExtension u)) 0 = (realMatrix starResponse).mulVec u 0
      norm_num [realMatrix, star_laplacian, realStarExtension, star_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring
    · change ((realMatrix (laplacian starGraph starCapacity)).mulVec (realStarExtension u)) 1 = (realMatrix starResponse).mulVec u 1
      norm_num [realMatrix, star_laplacian, realStarExtension, star_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring
    · change ((realMatrix (laplacian starGraph starCapacity)).mulVec (realStarExtension u)) 2 = (realMatrix starResponse).mulVec u 2
      norm_num [realMatrix, star_laplacian, realStarExtension, star_response, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;> ring

theorem real_path_harmonic_unique (u : Fin 2 → ℝ) (x : Fin 3 → ℝ)
    (hx : ∀ i : Fin 2, x i.castSucc = u i)
    (hzero : ((realLaplacian pathGraph pathCapacity).mulVec x) 2 = 0) :
    x = realPathExtension u := by
  have h0 : x 0 = u 0 := hx 0
  have h1 : x 1 = u 1 := hx 1
  have hc : x 2 = (u 0 + 2 * u 1) / 3 := by
    rw [← real_laplacian_return] at hzero
    norm_num [realMatrix, path_laplacian, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, h0, h1] at hzero
    linarith
  funext i
  fin_cases i <;> simp [realPathExtension, h0, h1, hc]
theorem real_star_harmonic_unique (u : Fin 3 → ℝ) (x : Fin 4 → ℝ)
    (hx : ∀ i : Fin 3, x i.castSucc = u i)
    (hzero : ((realLaplacian starGraph starCapacity).mulVec x) 3 = 0) :
    x = realStarExtension u := by
  have h0 : x 0 = u 0 := hx 0
  have h1 : x 1 = u 1 := hx 1
  have h2 : x 2 = u 2 := hx 2
  have hc : x 3 = (u 0 + u 1 + u 2) / 3 := by
    rw [← real_laplacian_return] at hzero
    norm_num [realMatrix, star_laplacian, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, h0, h1, h2] at hzero
    change -(2 * u 0) + (-(2 * u 1) + (-(2 * u 2) + 6 * x 3)) = 0 at hzero
    linarith
  funext i
  fin_cases i <;> simp [realStarExtension, h0, h1, h2, hc]

theorem real_internal_pivots :
    (realLaplacian pathGraph pathCapacity) 2 2 ≠ 0 ∧
    (realLaplacian starGraph starCapacity) 3 3 ≠ 0 := by
  rw [← real_laplacian_return, ← real_laplacian_return]
  norm_num [realMatrix, path_laplacian, star_laplacian]

theorem real_response_ratios :
    realMatrix pathResponse = (2/3 : ℝ) • realMatrix edgeResponse ∧
    realMatrix starResponse = (2/3 : ℝ) • realMatrix triangleResponse := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [realMatrix, path_response, edgeResponse, edge_laplacian]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [realMatrix, star_response, triangleResponse, triangle_laplacian]
theorem real_response_ne :
    realMatrix pathResponse ≠ realMatrix edgeResponse ∧
    realMatrix starResponse ≠ realMatrix triangleResponse := by
  constructor
  · intro h
    have he := congrFun (congrFun h 0) 0
    norm_num [realMatrix, path_response, edgeResponse, edge_laplacian] at he
  · intro h
    have he := congrFun (congrFun h 0) 0
    norm_num [realMatrix, star_response, triangleResponse, triangle_laplacian] at he

end SixBirdsQGGR.Moves.Counterexamples
