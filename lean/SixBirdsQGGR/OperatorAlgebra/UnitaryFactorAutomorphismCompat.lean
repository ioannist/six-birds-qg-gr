import Lean.Util.CollectAxioms
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import SixBirdsQGGR.OperatorAlgebra.SectorTensorMultiplicity

/-!
P1146 SOURCE ONLY. This file has not been submitted to Lean by its author.
All proof bodies are candidates; no actual type or axiom receipt is claimed.
The coefficient field is the named complex field C, never a generic star field.
The vector norm throughout is the Euclidean L2 norm.
-/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace ENNReal

namespace SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism

abbrev C := ℂ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) C
abbrev Space (d : ℕ) := EuclideanSpace C (Fin d)

variable {d : ℕ}

/-- Actual multiplication action on the L2 carrier. -/
abbrev action : Mat d ≃ₐ[C] Module.End C (Space d) :=
  Matrix.toLpLinAlgEquiv (2 : ℝ≥0∞)

theorem action_apply (M : Mat d) (x : Space d) (i : Fin d) :
    action M x i = ∑ j, M i j * x j := rfl

theorem action_mul (M N : Mat d) (x : Space d) :
    action (M * N) x = action M (action N x) := by
  change (action (M * N)) x = _
  rw [map_mul]
  rfl

theorem action_one (x : Space d) : action (1 : Mat d) x = x := by
  change (action (1 : Mat d)) x = x
  rw [map_one]
  rfl

theorem action_zero (x : Space d) : action (0 : Mat d) x = 0 := by
  change (action (0 : Mat d)) x = 0
  rw [map_zero]
  rfl

theorem action_adjoint (M : Mat d) :
    action Mᴴ = (action M).adjoint :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint M

theorem inner_action_left (M : Mat d) (x y : Space d) :
    inner C (action M x) y = inner C x (action Mᴴ y) := by
  rw [action_adjoint]
  exact (LinearMap.adjoint_inner_right (action M) x y).symm

def E (r s : Fin d) : Mat d := Matrix.single r s 1

theorem E_mul (r s t u : Fin d) :
    E r s * E t u = if s = t then E r u else 0 := by
  by_cases h : s = t
  · subst t
    simp [E]
  · simpa [E, h] using
      (Matrix.single_mul_single_of_ne r s t (l := u) h (1 : C))

theorem E_adjoint (r s : Fin d) : (E r s)ᴴ = E s r := by
  simp [E]

theorem E_nonzero (r s : Fin d) : E r s ≠ 0 := by
  intro h
  have := congrArg (fun M : Mat d => M r s) h
  simpa [E] using this

theorem E_diagonal_sum : (∑ j : Fin d, E j j) = 1 := by
  exact Matrix.sum_single_one

/-- The full complex matrix-unit expansion, with every matrix entry retained. -/
theorem matrix_expansion (M : Mat d) :
    M = ∑ r : Fin d, ∑ s : Fin d, M r s • E r s := by
  simpa [E] using Matrix.matrix_eq_sum_single M

def F (α : Mat d ≃⋆ₐ[C] Mat d) (r s : Fin d) : Mat d := α (E r s)

theorem F_mul (α : Mat d ≃⋆ₐ[C] Mat d) (r s t u : Fin d) :
    F α r s * F α t u = if s = t then F α r u else 0 := by
  unfold F
  rw [← map_mul, E_mul]
  split_ifs <;> simp

theorem F_adjoint (α : Mat d ≃⋆ₐ[C] Mat d) (r s : Fin d) :
    (F α r s)ᴴ = F α s r := by
  change (α (E r s))ᴴ = α (E s r)
  rw [← Matrix.star_eq_conjTranspose, ← map_star,
    Matrix.star_eq_conjTranspose, E_adjoint]

theorem F_nonzero (α : Mat d ≃⋆ₐ[C] Mat d) (r s : Fin d) :
    F α r s ≠ 0 := by
  intro h
  apply E_nonzero r s
  exact α.injective (h.trans (map_zero α).symm)

theorem F_diagonal_sum (α : Mat d ≃⋆ₐ[C] Mat d) :
    (∑ j : Fin d, F α j j) = 1 := by
  simp only [F, ← map_sum, E_diagonal_sum, map_one]

/-- The unit range vector is constructed from a nonzero actual L2 action.
No vector, basis, implementer or normal form is supplied as an input. -/
theorem exists_unit_fixed_vector (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) :
    ∃ w : Space d, ‖w‖ = 1 ∧
      action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w := by
  classical
  let o : Fin d := ⟨0, hd⟩
  let P : Mat d := F α o o
  have hp : P ≠ 0 := F_nonzero α o o
  have hp2 : P * P = P := by simp [P, F_mul]
  have hpa : action P ≠ 0 := by
    intro h
    apply hp
    apply action.injective
    simpa using h
  obtain ⟨x, hx⟩ : ∃ x : Space d, action P x ≠ 0 := by
    by_contra! h
    apply hpa
    apply LinearMap.ext
    intro x
    exact h x
  let v : Space d := action P x
  have hv : v ≠ 0 := hx
  have hvfix : action P v = v := by
    change action P (action P x) = action P x
    rw [← action_mul, hp2]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w : Space d := ((‖v‖ : C)⁻¹) • v
  refine ⟨w, ?_, ?_⟩
  · simp [w, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v), hn]
  · change action P (((‖v‖ : C)⁻¹) • v) = _
    rw [map_smul, hvfix]

def columns (hd : 0 < d) (α : Mat d ≃⋆ₐ[C] Mat d)
    (w : Space d) (j : Fin d) : Space d :=
  action (F α j ⟨0, hd⟩) w

theorem columns_orthonormal (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d)
    (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) :
    Orthonormal C (columns hd α w) := by
  apply orthonormal_iff_ite.mpr
  intro j l
  unfold columns
  rw [inner_action_left, F_adjoint, ← action_mul, F_mul]
  by_cases h : j = l
  · simp [h, hwf, inner_self_eq_norm_sq_to_K, hwn]
  · simp [h, action_zero]

/-- Completeness is derived from the actual ambient finite dimension d. -/
def columnBasis (hd : 0 < d) (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d)
    (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) :
    OrthonormalBasis (Fin d) C (Space d) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let hv := columns_orthonormal hd α w hwn hwf
  let B := basisOfOrthonormalOfCardEqFinrank hv (by simp [Space])
  exact B.toOrthonormalBasis (by simpa (config := { congrConsts := false }) [B] using hv)

theorem columnBasis_apply (hd : 0 < d) (α : Mat d ≃⋆ₐ[C] Mat d)
    (w : Space d) (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) (j : Fin d) :
    columnBasis hd α w hwn hwf j = columns hd α w j := by
  simp (config := { congrConsts := false }) [columnBasis]

/-- The actual matrix whose columns are F_j0 w in standard coordinates. -/
def implementerMatrix (hd : 0 < d) (α : Mat d ≃⋆ₐ[C] Mat d)
    (w : Space d) : Mat d := fun i j => columns hd α w j i

theorem implementerMatrix_eq_basisMatrix (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d) (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) :
    implementerMatrix hd α w =
      (EuclideanSpace.basisFun (Fin d) C).toBasis.toMatrix
        (columnBasis hd α w hwn hwf) := by
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, columnBasis_apply]
  rfl

theorem implementerMatrix_unitary (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d) (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) :
    (implementerMatrix hd α w)ᴴ * implementerMatrix hd α w = 1 ∧
      implementerMatrix hd α w * (implementerMatrix hd α w)ᴴ = 1 := by
  rw [implementerMatrix_eq_basisMatrix hd α w hwn hwf]
  exact ⟨OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self _ _,
    OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose _ _⟩

theorem F_action_columns (hd : 0 < d) (α : Mat d ≃⋆ₐ[C] Mat d)
    (w : Space d) (r s j : Fin d) :
    action (F α r s) (columns hd α w j) =
      if s = j then columns hd α w r else 0 := by
  unfold columns
  rw [← action_mul, F_mul]
  split_ifs <;> simp [action_zero]

/-- Matrix-unit intertwining, tested on every actual column. -/
theorem F_mul_implementerMatrix (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d) (r s : Fin d) :
    F α r s * implementerMatrix hd α w =
      implementerMatrix hd α w * E r s := by
  ext i j
  have h := congrArg (fun x : Space d => x i)
    (F_action_columns hd α w r s j)
  change (∑ k, F α r s i k * columns hd α w j k) = _ at h
  by_cases hsj : s = j
  · simpa [Matrix.mul_apply, implementerMatrix, E, Matrix.single,
      hsj] using h
  · simpa [Matrix.mul_apply, implementerMatrix, E, Matrix.single,
      hsj, Ne.symm hsj] using h

theorem F_eq_conjugation (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d) (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) (r s : Fin d) :
    F α r s = implementerMatrix hd α w * E r s *
      (implementerMatrix hd α w)ᴴ := by
  have huu := (implementerMatrix_unitary hd α w hwn hwf).2
  calc
    F α r s = F α r s *
        (implementerMatrix hd α w * (implementerMatrix hd α w)ᴴ) := by
      rw [huu, mul_one]
    _ = (F α r s * implementerMatrix hd α w) *
        (implementerMatrix hd α w)ᴴ := (mul_assoc _ _ _).symm
    _ = _ := by rw [F_mul_implementerMatrix]

/-- Every complex matrix, not merely the diagonal or a probe alphabet. -/
theorem all_matrices_eq_conjugation (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) (w : Space d) (hwn : ‖w‖ = 1)
    (hwf : action (F α ⟨0, hd⟩ ⟨0, hd⟩) w = w) (M : Mat d) :
    α M = implementerMatrix hd α w * M * (implementerMatrix hd α w)ᴴ := by
  classical
  let U := implementerMatrix hd α w
  change α M = U * M * Uᴴ
  calc
    α M = α (∑ r : Fin d, ∑ s : Fin d, M r s • E r s) :=
      congrArg α (matrix_expansion M)
    _ = ∑ r : Fin d, ∑ s : Fin d, M r s • α (E r s) := by
      simp only [map_sum, map_smul]
    _ = ∑ r : Fin d, ∑ s : Fin d, M r s • (U * E r s * Uᴴ) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      change M r s • F α r s = _
      rw [F_eq_conjugation hd α w hwn hwf]
    _ = U * (∑ r : Fin d, ∑ s : Fin d, M r s • E r s) * Uᴴ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    _ = U * M * Uᴴ := by rw [← matrix_expansion M]

/-- The requested positive-dimensional actual unitary existence statement. -/
theorem exists_unitary_implementer (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) :
    ∃ U : Mat d, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ M : Mat d, α M = U * M * Uᴴ := by
  obtain ⟨w, hwn, hwf⟩ := exists_unit_fixed_vector hd α
  refine ⟨implementerMatrix hd α w, ?_, ?_, ?_⟩
  · exact (implementerMatrix_unitary hd α w hwn hwf).1
  · exact (implementerMatrix_unitary hd α w hwn hwf).2
  · exact all_matrices_eq_conjugation hd α w hwn hwf

/-- Native unitary submonoid packaging; the two equations were proved above. -/
theorem exists_native_unitary (hd : 0 < d)
    (α : Mat d ≃⋆ₐ[C] Mat d) :
    ∃ U : unitary (Mat d), α = Unitary.conjStarAlgAut C (Mat d) U := by
  obtain ⟨U, hleft, hright, hα⟩ := exists_unitary_implementer hd α
  let u : unitary (Mat d) := ⟨U, by
    exact Unitary.mem_iff.mpr (by
      simpa only [Matrix.star_eq_conjTranspose] using And.intro hleft hright)⟩
  refine ⟨u, ?_⟩
  apply StarAlgEquiv.ext
  intro M
  simpa [Unitary.conjStarAlgAut_apply, u, Matrix.star_eq_conjTranspose] using hα M

/-- Separate zero-dimensional theorem, without a Fin 0 point or range vector. -/
theorem exists_unitary_implementer_zero (α : Mat 0 ≃⋆ₐ[C] Mat 0) :
    ∃ U : Mat 0, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ M : Mat 0, α M = U * M * Uᴴ := by
  refine ⟨1, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro M
    exact Subsingleton.elim _ _

end SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism

/- P1146 SOURCE-ONLY REQUEST FILE, NOT EXECUTED.
Root must choose the isolated materialization/import path and authorize any
actual check. This file assumes the exact candidate was materialized under
the flat module name UnitaryFactorAutomorphism. It confers no runtime grant.
-/
set_option pp.all true
set_option pp.proofs true
set_option pp.universes true

open SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism

-- Every one of the 36 explicit local declarations: full actual types.
#check C
#check Mat
#check Space
#check action
#check action_apply
#check action_mul
#check action_one
#check action_zero
#check action_adjoint
#check inner_action_left
#check E
#check E_mul
#check E_adjoint
#check E_nonzero
#check E_diagonal_sum
#check matrix_expansion
#check F
#check F_mul
#check F_adjoint
#check F_nonzero
#check F_diagonal_sum
#check exists_unit_fixed_vector
#check columns
#check columns_orthonormal
#check columnBasis
#check columnBasis_apply
#check implementerMatrix
#check implementerMatrix_eq_basisMatrix
#check implementerMatrix_unitary
#check F_action_columns
#check F_mul_implementerMatrix
#check F_eq_conjugation
#check all_matrices_eq_conjugation
#check exists_unitary_implementer
#check exists_native_unitary
#check exists_unitary_implementer_zero

-- Every complete transitive axiom list, including definitions/abbreviations.
#print axioms C
#print axioms Mat
#print axioms Space
#print axioms action
#print axioms action_apply
#print axioms action_mul
#print axioms action_one
#print axioms action_zero
#print axioms action_adjoint
#print axioms inner_action_left
#print axioms E
#print axioms E_mul
#print axioms E_adjoint
#print axioms E_nonzero
#print axioms E_diagonal_sum
#print axioms matrix_expansion
#print axioms F
#print axioms F_mul
#print axioms F_adjoint
#print axioms F_nonzero
#print axioms F_diagonal_sum
#print axioms exists_unit_fixed_vector
#print axioms columns
#print axioms columns_orthonormal
#print axioms columnBasis
#print axioms columnBasis_apply
#print axioms implementerMatrix
#print axioms implementerMatrix_eq_basisMatrix
#print axioms implementerMatrix_unitary
#print axioms F_action_columns
#print axioms F_mul_implementerMatrix
#print axioms F_eq_conjugation
#print axioms all_matrices_eq_conjugation
#print axioms exists_unitary_implementer
#print axioms exists_native_unitary
#print axioms exists_unitary_implementer_zero
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.UnitaryFactorCompatibilityTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.UnitaryFactorCompatibilityTypeEncoding

-- P1711 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.UnitaryFactorCompatibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphismCompat do
    throwError "P1711 unexpected main module {env.mainModule}"
  let schema := "P1711_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #["SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.UnitaryFactorCompatibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.C, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.Mat, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.Space, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.action, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.action_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.action_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.action_one, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.action_zero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.action_adjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.inner_action_left, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.E, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.E_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.E_adjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.E_nonzero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.E_diagonal_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.matrix_expansion, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_mul, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_adjoint, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_nonzero, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_diagonal_sum, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.exists_unit_fixed_vector, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.columns, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.columns_orthonormal, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.columnBasis, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.columnBasis_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.implementerMatrix, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.implementerMatrix_eq_basisMatrix, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.implementerMatrix_unitary, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_action_columns, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_mul_implementerMatrix, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.F_eq_conjugation, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.all_matrices_eq_conjugation, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.exists_unitary_implementer, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.exists_native_unitary, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.UnitaryFactorAutomorphism.exists_unitary_implementer_zero, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1711_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1711_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1711_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1711_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1711_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1711 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1711_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1711_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1711 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1711_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1711_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1711_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1711_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1711_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1711_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1711_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1711_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1711_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1711_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1711_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1711_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

