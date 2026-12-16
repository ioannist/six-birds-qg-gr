import SixBirdsQGGR
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let extraPrefixes : Array String := #["graph_edist_triangle", "separation_quotient_dist_eq_zero", "separation_quotient_edist_eq_zero", "separation_quotient_edist_mk", "separation_quotient_emetric", "separation_quotient_metric"]
  let mut roots : Array Name := #[]
  for (name, _) in env.constants.toList do
    let text := name.toString
    if text.startsWith "SixBirdsQGGR." || text.startsWith "_private.SixBirdsQGGR." ||
        text.startsWith "SixBirdsNeedles.XiCore." || text.startsWith "LadderCompose." ||
        text.startsWith "Sbtq." || text.startsWith "SixBirdsMetaMath.FoundationsIV." ||
        text.startsWith "_private.SixBirdsMetaMath." ||
        text.startsWith "BornCalculus." || text.startsWith "_private.BornCalculus." ||
        text.startsWith "GeoSBT." || text.startsWith "_private.GeoSBT." ||
        extraPrefixes.any (fun p => text == p || text.startsWith (p ++ ".")) then
      roots := roots.push name
  -- The same kernel dependency traversal as collectAxioms, with one shared
  -- visited set for the union of all audited declaration roots.
  let traverse : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (traverse.run env).run {}
  let bad := state.axioms.filter (fun ax => !allowed.contains ax)
  unless bad.isEmpty do
    throwError "Unexpected axioms in the audited declaration union: {bad}"
  let result := Json.mkObj [("status", toJson "PASS"),
    ("declaration_count", toJson roots.size),
    ("declarations", toJson (roots.toList.map Name.toString)),
    ("axioms", toJson (state.axioms.toList.map Name.toString)),
    ("kernel_dependencies_visited", toJson state.visited.size)]
  logInfo m!"QGGR_AXIOM_AUDIT:{result.compress}"
