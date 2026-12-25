-- Statement-constant provenance (2026-12-24): every constant occurring in theorem11's TYPE, with the module
-- that declares it. Rules out instances/defs DECLARED in solution-only modules; does not by itself rule out
-- attribute/priority changes selecting a different Mathlib instance (checked separately by source grep).
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some ci := env.find? `OAI.UniqueGamesTheorem.theorem11 | throwError "theorem11 not found"
  for c in ci.type.getUsedConstants do
    let m ← findModuleOf? c
    IO.println s!"STMTCONST {c} {m}"
set_option pp.all true in
#check @OAI.UniqueGamesTheorem.theorem11
