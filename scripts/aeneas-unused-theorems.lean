import Lean

/-!
Find the theorems that a proof does not rest on.

Usage: lean --run aeneas-unused-theorems.lean TRANSLATION MODULE,MODULE... MODULE:THEOREM...

For each theorem, print a line `MODULE:THEOREM MODULE FIRST LAST` for every theorem of
those modules that it uses neither directly nor through another one, with the
lines of its declaration.

Also print a line `MODULE:THEOREM MODULE FIRST-LAST...` for each of the modules, with
the lines of the translation that it rests on. While these stay the same, the
compiled module is still right about an edited translation, except for the proofs
of theorems that the named one does not use. A constant without lines gives `?`.
-/

open Lean

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  -- The `lean` in PATH can be another version, or lack a toolchain.
  initSearchPath (← Lean.getBuildDir)
  let translation :: modules :: theorems := args
    | throw <| IO.userError "expected a translation, modules and theorems"
  let modules := (modules.splitOn ",").map String.toName
  let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true)
  let mut own : Array (Name × Name) := #[]
  for name in modules do
    let some i := env.getModuleIdx? name | throw <| IO.userError s!"no module {name}"
    own := own ++ env.header.moduleData[i]!.constNames.map (name, ·)
  let ownNames : NameSet := own.foldl (·.insert ·.2) {}
  let some code := env.getModuleIdx? translation.toName | throw <| IO.userError s!"no module {translation}"
  let codeNames : NameSet := env.header.moduleData[code]!.constNames.foldl (·.insert ·) {}
  let ranges (n : Name) : IO (Option DeclarationRanges) := do
    return (← (findDeclarationRanges? n : CoreM _).toIO { fileName := "", fileMap := default } { env }).1
  for spec in theorems do
    let [home, theoremName] := spec.splitOn ":" | throw <| IO.userError s!"expected MODULE:THEOREM, not {spec}"
    let named := own.filter fun (module, n) =>
      let n := (privateToUserName n).toString
      module == home.toName && (n == theoremName || n.endsWith s!".{theoremName}")
    let #[(_, root)] := named | throw <| IO.userError s!"expected one theorem {spec}"
    let mut used : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if used.contains n || !ownNames.contains n then continue
      used := used.insert n
      let some info := env.find? n | continue
      todo := info.type.getUsedConstants.toList ++ todo
      if let some value := info.value? (allowOpaque := true) then
        todo := value.getUsedConstants.toList ++ todo
    let mut needed : Array (Name × Nat × Nat) := #[]
    let mut unused : Array (Name × Nat × Nat) := #[]
    for (module, n) in own do
      let some r ← ranges n | continue
      let entry := (module, r.range.pos.line, r.range.endPos.line)
      if used.contains n || !(env.find? n matches some (.thmInfo _)) then
        needed := needed.push entry
      else if !unused.contains entry then
        unused := unused.push entry
    for (module, first, last) in unused do
      -- One command can declare several constants.
      unless needed.any fun (m, a, b) => m == module && a ≤ last && first ≤ b do
        IO.println s!"{spec} {module} {first} {last}"
    for home in modules do
      let mut rest : List Name := []
      for (module, n) in own do
        unless module == home do continue
        let some info := env.find? n | continue
        -- The equations of a definition are theorems about it, so their statements count.
        rest := info.type.getUsedConstants.toList ++ rest
        if used.contains n || !(info matches .thmInfo _) then
          if let some value := info.value? (allowOpaque := true) then
            rest := value.getUsedConstants.toList ++ rest
      let mut seen : NameSet := {}
      let mut rests : Array String := #[]
      while !rest.isEmpty do
        let n := rest.head!
        rest := rest.tail!
        if seen.contains n || !(ownNames.contains n || codeNames.contains n) then continue
        seen := seen.insert n
        let some info := env.find? n | continue
        rest := info.type.getUsedConstants.toList ++ rest
        if let some value := info.value? (allowOpaque := true) then
          rest := value.getUsedConstants.toList ++ rest
        if let .inductInfo info := info then rest := info.ctors ++ rest
        if codeNames.contains n then
          -- Lean's auxiliary constants have the name of their definition as a prefix.
          let mut at' := n
          let mut found ← ranges at'
          while found.isNone && !at'.isAnonymous do
            at' := at'.getPrefix
            found ← ranges at'
          let row := match found with
            | some r => s!"{r.range.pos.line}-{r.range.endPos.line}"
            | none => "?"
          unless rests.contains row do rests := rests.push row
      IO.println s!"{spec} {home} {" ".intercalate rests.toList}"
