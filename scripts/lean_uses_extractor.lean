-- Appended to lean/main.lean by scripts/build_proof_graph.py --extract-lean-uses.
-- Dumps each requested declaration's elaborated type, direct Lean constant uses,
-- axiom dependencies and sorry dependence as one compressed JSON line.
open Lean

def simpKindOf (ci : ConstantInfo) : String :=
  match ci with
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"

def simpDirectUses (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++
    (match ci.value? true with
      | some value => value.getUsedConstants
      | none => #[])

elab "simpExtractUses" : command => do
  let env ← getEnv
  let targets : List Name := [__TARGET_NAMES__]
  let mut rows : Array Json := #[]
  for name in targets do
    let some ci := env.find? name | continue
    let statement ← Lean.Elab.Command.liftCoreM do
      Lean.Meta.MetaM.run' (Lean.Meta.ppExpr ci.type)
    let axioms ←
      if ci.isTheorem then
        Lean.Elab.Command.liftCoreM (Lean.collectAxioms name)
      else
        pure #[]
    let uses := (simpDirectUses ci).map (fun constant => constant.toString)
    let row := Json.mkObj [
      ("name", Json.str name.toString),
      ("statement", Json.str (toString statement)),
      ("uses", Json.arr (uses.map Json.str)),
      ("axioms", Json.arr (axioms.map (fun ax => Json.str ax.toString))),
      ("hasSorry", Json.bool (axioms.contains `sorryAx || uses.contains "sorryAx"))
    ]
    rows := rows.push row
  let payload := Json.mkObj [
    ("declarations", Json.arr rows)
  ]
  IO.println ("SIMP_LEAN_USES:" ++ payload.compress)

simpExtractUses
