import Lean

/-!
P4875 SOURCE ONLY. Bounded elaboration of exact List UInt8 equality proofs.

This proof-building tool is separate from the scientific owner. Generated
theorems contain only kernel-checked Eq.refl/Eq.trans/Eq.symm/congrArg terms;
they do not reference this elaborator or assume its execution is correct.
There is no native evaluator, parser axiom, hash comparison, sorry, resource
option, or recursive metaprogram here. Every suffix split is checked by the
kernel separately, so no proof checks 19,678 cons constructors in one descent.
-/

namespace P4875.CompositionalBytes

open Lean Meta Elab Command

private def child (root : Name) (kind : String) (index : Nat) : Name :=
  Name.mkStr root (kind ++ toString index)

private def addData (name : Name) (type value : Expr) : MetaM Unit := do
  addAndCompile <| Declaration.defnDecl {
    name, type, value
    levelParams := []
    hints := ReducibilityHints.abbrev
    safety := DefinitionSafety.safe
  }

private def addProof (name : Name) (type value : Expr) : MetaM Unit := do
  addAndCompile <| Declaration.thmDecl {
    name, type, value
    levelParams := []
  }

private def byteType : Expr := mkConst ``UInt8

private def bytesType : Expr := mkApp (mkConst ``List [Level.zero]) byteType

private def byteAppend (chunkPrefix tail : Expr) : Expr :=
  mkApp3 (mkConst ``List.append [Level.zero]) byteType chunkPrefix tail

private def named (root : Name) (kind : String) (index : Nat) : Expr :=
  mkConst (child root kind index)

private def listView (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← withTransparency .all <| whnf e
  if e.isAppOfArity ``List.nil 1 then
    return none
  else if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    return some (args[1]!, args[2]!)
  else
    throwError "expected a reducible literal byte-list suffix, got {e}"

private def optionBody (e : Expr) : MetaM Expr := do
  let e ← withTransparency .all <| whnf e
  unless e.isAppOfArity ``Option.some 2 do
    throwError "expected an Option.some rendering, got {e}"
  return e.getAppArgs[1]!

/- Begin stores the actual two goal-side expressions separately. In particular
the right side remains the original literal input, not the rendering. -/
elab "compositional_bytes_begin " id:ident " : " goal:term : command => do
  let root := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let type ← Term.elabType goal
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    unless type.isAppOfArity ``Eq 3 do
      throwError "expected an equality of Option byte lists"
    let args := type.getAppArgs
    let optionBytes := mkApp (mkConst ``Option [Level.zero]) bytesType
    unless ← isDefEq args[0]! optionBytes do
      throwError "the equality carrier must be Option (List UInt8)"
    let left ← optionBody args[1]!
    let right ← optionBody args[2]!
    addData (Name.mkStr root "goal") (mkSort Level.zero) type
    addData (child root "left" 0) bytesType left
    addData (child root "right" 0) bytesType right

/- Each invocation has its own ordinary command budget. The width is an exact
number of bytes, not a maximum: premature EOF or any byte mismatch rejects.
The new split proofs have at most `width` cons constructors to compare.
-/
elab "compositional_bytes_chunk " id:ident " p4875_index " index:num
    " p4875_width " width:num : command => do
  let root := (← getCurrNamespace) ++ id.getId
  let i := index.getNat
  let count := width.getNat
  if count == 0 || count > 256 then
    throwError "chunk width must be between 1 and 256"
  liftTermElabM do
    let mut left := named root "left" i
    let mut right := named root "right" i
    let mut heads : Array Expr := #[]
    for _ in [:count] do
      let l ← listView left
      let r ← listView right
      match l, r with
      | some (lh, lt), some (rh, rt) =>
          unless ← withTransparency .all <| isDefEq lh rh do
            throwError "byte mismatch in chunk {i} at local index {heads.size}"
          heads := heads.push lh
          left := lt
          right := rt
      | _, _ =>
          throwError "premature EOF in chunk {i} at local index {heads.size}"
    let chunkPrefix ← mkListLit byteType heads.toList
    addData (child root "prefix" i) bytesType chunkPrefix
    addData (child root "left" (i + 1)) bytesType left
    addData (child root "right" (i + 1)) bytesType right
    addData (child root "width" i) (mkConst ``Nat) (mkNatLit count)
    let p := named root "prefix" i
    let l := named root "left" i
    let r := named root "right" i
    let ln := named root "left" (i + 1)
    let rn := named root "right" (i + 1)
    addProof (child root "splitLeft" i)
      (← mkEq l (byteAppend p ln)) (← mkEqRefl l)
    addProof (child root "splitRight" i)
      (← mkEq r (byteAppend p rn)) (← mkEqRefl r)

/- End checks actual EOF on BOTH sides. It then assembles small opaque proofs
bottom-up. An earlier equality is referenced as a theorem constant, so no
later kernel check recursively rechecks its thousands of predecessor bytes.
The expected byte count is checked against the exact recorded widths as an
additional diagnostic; full-list equality does not rely on that diagnostic.
-/
elab "compositional_bytes_end " id:ident " p4875_chunks " chunks:num
    " p4875_bytes " expected:num : command => do
  let root := (← getCurrNamespace) ++ id.getId
  let count := chunks.getNat
  liftTermElabM do
    let mut consumed := 0
    for i in [:count] do
      let info ← getConstInfoDefn (child root "width" i)
      match info.value.nat? with
      | some n => consumed := consumed + n
      | none => throwError "invalid chunk-width declaration {i}"
    unless consumed == expected.getNat do
      throwError "expected {expected.getNat} bytes, but chunk widths total {consumed}"
    let l := named root "left" count
    let r := named root "right" count
    unless (← listView l).isNone && (← listView r).isNone do
      throwError "unconsumed suffix after {count} chunks; both lists must reach EOF"
    addProof (child root "equal" count) (← mkEq l r) (← mkEqRefl l)
    for i in (List.range count).reverse do
      let leftSplit := named root "splitLeft" i
      let rightSplit := named root "splitRight" i
      let tailEqual := named root "equal" (i + 1)
      let chunkPrefix := named root "prefix" i
      let appendPrefix := mkApp2 (mkConst ``List.append [Level.zero]) byteType chunkPrefix
      let middle ← mkAppM ``congrArg #[appendPrefix, tailEqual]
      let second ← mkEqTrans middle (← mkEqSymm rightSplit)
      let proof ← mkEqTrans leftSplit second
      addProof (child root "equal" i)
        (← mkEq (named root "left" i) (named root "right" i)) proof
    let someFn := mkApp (mkConst ``Option.some [Level.zero]) bytesType
    let proof ← mkAppM ``congrArg #[someFn, named root "equal" 0]
    let goalInfo ← getConstInfoDefn (Name.mkStr root "goal")
    addProof root goalInfo.value proof

end P4875.CompositionalBytes
