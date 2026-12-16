import Lean.Util.CollectAxioms
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import SixBirdsQGGR.OperatorAlgebra.StarReducibility

/-! P1078 SOURCE ONLY. Finite complex division factors collapse to scalars.
Division factors are not assumed commutative. This algebraic equivalence has
no star/isometry claim. No P1069 producer is needed for this generic module. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors

universe u

section DivisionFactor
variable (D : Type u) [DivisionRing D] [Algebra ℂ D] [Module.Finite ℂ D]

/-- Finite module generation supplies integrality; algebraic closedness then
proves the actual scalar embedding is bijective, even for a division RING. -/
theorem complexScalarMap_bijective : Function.Bijective (algebraMap ℂ D) := by
  letI : Algebra.IsIntegral ℂ D := Algebra.IsIntegral.of_finite ℂ D
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem every_division_element_scalar (x : D) : ∃ z : ℂ, algebraMap ℂ D z = x :=
  (complexScalarMap_bijective D).2 x

/-- The forward equivalence is the actual scalar embedding, not an arbitrary
field isomorphism that could change the named complex scalar structure. -/
def scalarEmbeddingEquiv : ℂ ≃ₐ[ℂ] D :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ D) (complexScalarMap_bijective D)

theorem scalarEmbeddingEquiv_apply (z : ℂ) :
    scalarEmbeddingEquiv D z = algebraMap ℂ D z := rfl

def complexDivisionEquiv : D ≃ₐ[ℂ] ℂ := (scalarEmbeddingEquiv D).symm

theorem complexDivisionEquiv_scalar (z : ℂ) :
    complexDivisionEquiv D (algebraMap ℂ D z) = z := by
  change (scalarEmbeddingEquiv D).symm (scalarEmbeddingEquiv D z) = z
  exact (scalarEmbeddingEquiv D).symm_apply_apply z

theorem complexDivisionEquiv_return (x : D) :
    algebraMap ℂ D (complexDivisionEquiv D x) = x := by
  change scalarEmbeddingEquiv D ((scalarEmbeddingEquiv D).symm x) = x
  exact (scalarEmbeddingEquiv D).apply_symm_apply x

end DivisionFactor

section MatrixProduct
variable {n : ℕ} (D : Fin n → Type u) (d : Fin n → ℕ)
  [∀ i, DivisionRing (D i)] [∀ i, Algebra ℂ (D i)] [∀ i, Module.Finite ℂ (D i)]

/-- Every matrix coefficient is transported through its proved complex
division-factor equivalence, and every factor is retained. -/
def complexMatrixProductEquiv :
    (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  AlgEquiv.piCongrRight (fun i => (complexDivisionEquiv (D i)).mapMatrix)

theorem complexMatrixProductEquiv_entry
    (M : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) (j k : Fin (d i)) :
    complexMatrixProductEquiv D d M i j k = complexDivisionEquiv (D i) (M i j k) := rfl

theorem complexMatrixProductEquiv_entry_return
    (M : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) (j k : Fin (d i)) :
    algebraMap ℂ (D i) (complexMatrixProductEquiv D d M i j k) = M i j k :=
  complexDivisionEquiv_return (D i) (M i j k)

end MatrixProduct
end SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors

/-! P1078 SOURCE ONLY. P1069/P1073 is a mathematically reviewed but untyped
source dependency, not a checked import. Derive finite complex dimension from
the actual represented inclusion; combine derived regular-module semisimplicity
with genuine finite Wedderburn and the explicit complex-factor collapse.
The conclusion is algebraic, not the original star-unitary classification. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors

universe u
variable {H : Type u} [Fintype H] [DecidableEq H]
variable (A : StarSubalgebra ℂ (CMatrix H H))

/-- Actual represented inclusion as a complex linear map. -/
def representedInclusion : A →ₗ[ℂ] CMatrix H H := A.subtype.toAlgHom.toLinearMap

theorem representedInclusion_injective : Function.Injective (representedInclusion A) :=
  Subtype.val_injective

/-- No finite-module/decomposition instance for A is an input: the finite
ambient matrix carrier and this actual injection derive it. -/
theorem represented_finiteDimensional : FiniteDimensional ℂ A :=
  FiniteDimensional.of_injective (representedInclusion A) (representedInclusion_injective A)

/-- Algebraic complex matrix-product decomposition of an arbitrary represented
star-subalgebra. Every nontrivial division-factor input is obtained from the
genuine finite Wedderburn theorem, then collapsed through the actual scalar map.
No star preservation, multiplicity space or unitary intertwiner is asserted. -/
theorem exists_complex_matrix_product :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  letI : FiniteDimensional ℂ A := represented_finiteDimensional A
  letI : IsSemisimpleRing A := StarReducibility.native_isSemisimpleRing A
  obtain ⟨n,D,d,hD,hAlg,hFinite,hd,⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℂ A
  letI : ∀ i, DivisionRing (D i) := hD
  letI : ∀ i, Algebra ℂ (D i) := hAlg
  letI : ∀ i, Module.Finite ℂ (D i) := hFinite
  exact ⟨n,d,hd,⟨e.trans (complexMatrixProductEquiv D d)⟩⟩

/-- Original Stage0's nonempty Hilbert carrier forces this represented algebra
to be nontrivial; the proof evaluates the actual identity matrix entry. -/
theorem represented_nontrivial [Nonempty H] : Nontrivial A := by
  let i : H := Classical.choice inferInstance
  have hn : (0 : A) ≠ 1 := by
    intro h
    have he := congrArg (fun a : A => (a : CMatrix H H) i i) h
    norm_num [Matrix.one_apply] at he
  exact ⟨⟨0,1,hn⟩⟩

/-- Positive number of algebraic factors and positive matrix sizes on the
original nonempty carrier. This is not a Hilbert multiplicity classification. -/
theorem exists_nonempty_complex_matrix_product [Nonempty H] :
    ∃ (n : ℕ) (d : Fin n → ℕ), 0 < n ∧ (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  letI : Nontrivial A := represented_nontrivial A
  obtain ⟨n,d,hd,⟨e⟩⟩ := exists_complex_matrix_product A
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    have he : e (0 : A) = e 1 := by
      funext i
      exact Fin.elim0 i
    exact zero_ne_one (e.injective he)
  exact ⟨n,d,hn,hd,⟨e⟩⟩

/-- Dimension of the represented algebra, not dimension of its Hilbert space.
The latter needs the still-unpaid multiplicity-space representation bridge. -/
theorem exists_complex_matrix_product_with_dimension [Nonempty H] :
    ∃ (n : ℕ) (d : Fin n → ℕ), 0 < n ∧ (∀ i, NeZero (d i)) ∧
      ∃ e : A ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ,
        Module.finrank ℂ A = ∑ i, (d i)^2 := by
  obtain ⟨n,d,hn,hd,⟨e⟩⟩ := exists_nonempty_complex_matrix_product A
  refine ⟨n,d,hn,hd,e,?_⟩
  calc
    Module.finrank ℂ A =
        Module.finrank ℂ (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := e.toLinearEquiv.finrank_eq
    _ = ∑ i, (d i)^2 := by
      simp [Module.finrank_pi_fintype, Module.finrank_matrix, pow_two]

end SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors

/-! SOURCE audit requests only; the author did not execute them. -/
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexScalarMap_bijective
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.every_division_element_scalar
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.scalarEmbeddingEquiv
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv_entry
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv_entry_return
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexScalarMap_bijective
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.every_division_element_scalar
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.scalarEmbeddingEquiv
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.scalarEmbeddingEquiv_apply
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv_scalar
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv_return
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv_entry
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv_entry_return

/-! SOURCE audit requests only. P1069's proposed imports remain untyped. -/
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.representedInclusion
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.representedInclusion_injective
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.represented_finiteDimensional
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_complex_matrix_product
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.represented_nontrivial
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_nonempty_complex_matrix_product
#check SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_complex_matrix_product_with_dimension
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.representedInclusion
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.representedInclusion_injective
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.represented_finiteDimensional
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_complex_matrix_product
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.represented_nontrivial
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_nonempty_complex_matrix_product
#print axioms SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_complex_matrix_product_with_dimension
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

namespace SixBirdsQGGR.Review.StarReducibilityTypeEncoding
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

end SixBirdsQGGR.Review.StarReducibilityTypeEncoding

-- Instrumentation only. All four P1078 body segments are literal; only documented import infrastructure changes.
-- Exact typed P1122 encoding/options slice precedes this command.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors do
    throwError "P1106 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexScalarMap_bijective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.every_division_element_scalar, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.scalarEmbeddingEquiv, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.scalarEmbeddingEquiv_apply, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv_scalar, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexDivisionEquiv_return, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv_entry, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.complexMatrixProductEquiv_entry_return, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.representedInclusion, "DEFINITION"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.representedInclusion_injective, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.represented_finiteDimensional, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_complex_matrix_product, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.represented_nontrivial, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_nonempty_complex_matrix_product, "THEOREM"),
    (`SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors.exists_complex_matrix_product_with_dimension, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM"
    | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE"
    | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR"
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .quotInfo _ => "QUOTIENT"
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1106 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1106 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1106 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.OperatorAlgebra.ComplexSimpleFactors." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1106 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1106 unsafe/partial export {n}"
      if info.type.hasFVar || info.type.hasMVar || info.type.hasLooseBVars then
        throwError "P1106 open or metavariable-containing type {n}"
      let render (explicit : Bool) := Lean.Elab.Command.liftTermElabM do
        withOptions (fun opts => opts.setBool `pp.explicit explicit) do
          let rendered ← Lean.PrettyPrinter.ppExprWithInfos info.type
          let mut proofs : Array String := #[]
          for (_, entry) in rendered.infos.toList do
            if let .ofDelabTermInfo item := entry then
              if !item.explicit then
                if let some reason := item.docString? then
                  unless reason == "Proof omitted (see option `pp.proofs`)." do
                    throwError "P1106 non-proof printer omission in {n}: {reason}"
                  proofs := proofs.push reason
          pure (rendered.fmt.pretty, proofs)
      let (fullType, fullProofOmissions) ← render true
      let (compactType, compactProofOmissions) ← render false
      let typeIsProp ← Lean.Elab.Command.liftTermElabM do
        Lean.Meta.isProp info.type
      roots := roots.push n
      logInfo m!"P1106_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("compact_type",toJson compactType),
        ("full_view_proof_omissions",toJson fullProofOmissions),
        ("compact_view_proof_omissions",toJson compactProofOmissions),
        ("raw_type",rawType info.type),
        ("origin_module",toJson env.mainModule.toString),("module_idx_none",toJson true),
        ("type_is_prop",toJson typeIsProp),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1106 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1106 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1106 unexpected axiom {n}"
  logInfo m!"P1106_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1106_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1106_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),
    ("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
