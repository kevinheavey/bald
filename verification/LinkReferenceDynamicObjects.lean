import LinkReferenceDynamicRoutines
import LinkReferenceDynamicCommon
import LinkReferenceDynamicCopyInput
import LinkReferenceDynamicTlsRelax

/-! Resolve regular definitions before searching supplied DSOs. Calls and
pointers to a default-visible definition in a DSO still use the dynamic
symbol, so a definition earlier in the process can interpose. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

/-- Optional runtime entry code precedes the packed .text inputs.
Keep its imported rows first so the entry call has a stable PLT index. -/
structure Startup where
  name : String := "_start"
  space : Nat := 0
  fixed : List Import := []
  functions : List Import := []
  -- A mixed link interleaves ordinary and TLS providers in the retained order.
  offers : Option (List Offer) := none
  -- Only direct inputs can supply executable copies, including a DSO
  -- with its own TLS template and ordinary object exports.
  copySources : Option (List Relr.Dynamic.Mixed.Image) := none
  addresses : List Import := []
  tls : Bool := false
  handle : Bool := false
  allowHost : Bool := false
  -- A collected link supplies its live names in relocation order.
  live : Option (List Name) := none
  -- A dead strong declaration in another file cannot strengthen a
  -- surviving weak reference with the same spelling.
  liveByFile : Option (List (List Name)) := none

def Symbols.kind (syms : Symbols) (i : Nat) : Option Nat :=
  if i ≤ syms.imports.length then syms.imports[i-1]?.map Import.kind
  else syms.exports[i-syms.imports.length-1]?.map fun e => e.kind

def localMatch (es : List Export) (s : Objects.Symbol) : Except String (Option Nat) := do
  let (name,v) ← spelling s.name
  need ([1,2].contains s.binding && s.value == 0 && s.size == 0 && v.all (·.hidden))
    "invalid undefined symbol or version"
  let matchVersion := fun (e : Export) => match v with
    | none => !e.nondefault
    | some r => e.version.any (·.name == r.name)
  let some (i,e) := es.indexed.find? (fun (_,e) => e.name == name && matchVersion e)
    | return none
  need ((s.kind == 0 && e.kind != 6) || s.kind == e.kind || (s.kind == 2 && e.kind == 10))
    "definition type mismatch"
  return some i

def visible (s : Objects.Symbol) := s.other == 0 || s.other == 3

def applyVisibility (defs refs : List Objects.Symbol) (version : Option Name) (script : VersionScript) :
    Except String (List Objects.Symbol) := do
  let es ← exportsOf defs version script
  let mut result := (defs.zipWith (fun d e => {d with other := e.other}) es).toArray
  for s in refs do
    if s.other == 0 then continue
    let some i ← localMatch es s | throw "non-default visibility requires a regular definition"
    result := result.modify i fun d => {d with other := mergeVisibility d.other s.other}
  let (publicDefs,privateDefs) := result.toList.partition visible
  return publicDefs ++ privateDefs

def symbols (files : List ObjectFile) (gs : List Group) (version : Option Name)
    (scope : List Offer) (startup : Startup) (script : VersionScript)
    (synthetic : List Objects.Symbol := []) : Except String Symbols := do
  let mut definitions := []
  let mut requests := []
  for (i,f) in files.indexed do
    let rows := globals f
    need (rows.all (·.other ≤ 3)) "unsupported dynamic visibility"
    need (decide (rows.map Objects.Symbol.name).Nodup) "duplicate input name"
    let (refs,defs) := rows.partition (·.sect == 0)
    need (defs.all fun d => LinkObjects.externalBinding .reference d) "unsupported regular binding"
    let ordinary := defs.filter (!LinkIndex.isCommon ·.sect)
    definitions := (← ordinary.mapM (rebase gs i)) :: definitions
    let (anchor,other) := refs.partition (·.name == ascii "_GLOBAL_OFFSET_TABLE_")
    need (anchor.all fun s => s.info == 16 && s.other == 0 && s.value == 0 && s.size == 0)
      "invalid GOT declaration"
    let (bases,other) := other.partition (·.name == TlsLocal.moduleName)
    need (!defs.any (·.name == TlsLocal.moduleName) && bases.all TlsLocal.moduleSymbol)
      "invalid TLS module-base declaration"
    let live := startup.liveByFile.bind (·[i]?)
    requests := other.filter (fun s => live.all (·.contains s.name)) :: requests
  let regular ← regularDefinitions (definitions.reverse.flatten ++ synthetic)
  let regular := regular.map (Common.visibility (Common.requests files))
  let defs := if startup.space == 0 then regular else
    let (main,rest) := regular.partition (·.name == ascii startup.name)
    main ++ rest
  need (!defs.isEmpty || gs.any (fun g => LinkArrays.isArray g.piece.sec.kind ||
    g.slots.any fun x => LinkObjects.startup x.part.name x.part.flags)) "missing exports"
  let all := requests.reverse.flatten
  let all := if startup.tls && all.any ExecTls.helper && ExecTls.dropResolver files defs then
      all.filter (!ExecTls.helper ·)
    else all
  let refs := match startup.live with
    | none => all
    | some order => order.flatMap fun name => all.filter (·.name == name)
  let defs ← applyVisibility defs refs version script
  let es ← exportsOf defs version script
  let mut choices := []
  let mut mandatory := startup.fixed
  let mut aliases := []
  for s in refs do
    if let some k ← localMatch es s then
      aliases := (s.name,Sum.inr k) :: aliases
    else
      if s.kind == 6 then
        need (scope.any fun i => i.kind == 6 && i.name == s.name)
          "missing executable TLS definition"
      let imp ← resolveWithHost startup.allowHost scope s
      need ((s.kind == 6) == (imp.kind == 6)) "TLS import kind mismatch"
      aliases := (s.name,Sum.inl imp) :: aliases
      choices := imp :: choices
      if strong s then mandatory := imp :: mandatory
  let imports := (startup.fixed ++ choices.reverse).eraseDups
  let indices := aliases.map fun (name,sym) =>
    (name,match sym with
      | .inl imp => imports.idxOf imp+1
      | .inr i => imports.length+1+i)
  let own := defs.indexed.map fun (i,d) => (d.name,imports.length+1+i)
  -- Private rows have indices only during regular resolution. Their
  -- references are lowered locally before writing the dynamic tables.
  return ⟨defs,es.filter (visible ·.toSymbol),imports,own ++ indices,weakOnly imports mandatory⟩

/-- TLSLD and DTPOFF32 require a non-preemptible definition in this
module. The declaration and definition may be in different files. -/
def privateTls (syms : Symbols) (gs : List Group) (f : ObjectFile) (file : Nat)
    (pie : Bool) (s : Objects.Symbol) : Except String TlsLocal.Location := do
  need (s.kind == 6) "expected local STT_TLS"
  if s.binding == 0 then
    need (f.info.sections[s.sect]?.any fun t => s.value < t.size)
      "local TLS symbol past contribution"
    let loc ← localSymbol gs file s
    return ⟨loc.label,loc.value⟩
  let some sym := syms.indices.lookup s.name | throw "missing local TLS symbol"
  need (sym > syms.imports.length) "expected a regular TLS definition"
  let some d := syms.defs[sym-syms.imports.length-1]? | throw "missing local TLS definition"
  need (d.kind == 6 && (pie || d.other == 2)) "preemptible local-dynamic target"
  let loc ← regularSymbol gs d
  need (gs.any fun g => g.piece.label == loc.label && g.slots.any fun a =>
    a.addr ≤ loc.value && loc.value < a.addr+a.part.size) "TLS symbol past contribution"
  return ⟨loc.label,loc.value⟩

def references (syms : Symbols) (gs : List Group) (pie : Bool) (binding : LocalBinding)
    (addresses : List Import) (f : ObjectFile)
    (x : Packing.Piece) : Except String (List Action) := do
  let b := f.data
  let some target := f.info.sections[x.part.block.id%LinkIndex.stride]? | throw "bad relocation target"
  let rows := f.rows target
  let array := LinkArrays.isArray target.kind
  let routine := LinkObjects.startup x.part.name target.flags
  need (!array || rows.length*8 == target.size) "incomplete callback array"
  let helper := TlsUse.indexOf syms.imports TlsUse.resolverName
  let resolveTls := privateTls syms gs f (x.part.block.id/LinkIndex.stride) pie
  let (relaxed,rows) ← if pie then
      ExecTls.separate f gs target x.addr syms.imports resolveTls rows
    else pure ([],rows)
  let (fixed,rows) ← if pie then pure ([],rows)
    else TlsLocal.separateStatic b f.info gs target resolveTls rows
  let (ld,rest) ← if !pie && syms.imports.contains TlsUse.service then
      TlsLocal.separate b f.info gs target resolveTls rows
    else pure ([],rows)
  let (uses,ordinary) ← TlsUse.separate b f.info target syms.imports (if pie then [] else syms.exports) rest
  let localSlots := fixed.map fun u => Action.staticTls {u with field := x.addr+u.field}
  let privateUses := ld.map fun u => Action.privateTls {u with field := x.addr+u.field} helper
  let imported := uses.map fun u => Action.imported {u with field := x.addr+u.field} helper
  let result ← ordinary.mapM fun p => do
    let off := number b p 8
    let info := number b (p+8) 8
    let some s := f.info.symbols[info / 2^32]? | throw "bad relocation symbol"
    let addend := number b (p+16) 8
    let k := info%2^32
    if array then
      need (k == 1 && off%8 == 0 && off+8 ≤ target.size && number b (target.start+off) 8 == 0)
        "invalid callback relocation"
      if s.binding == 0 then
        let some code := f.info.sections[s.sect]? | throw "missing callback code"
        need (code.flags &&& 7 == 6 && s.kind != 1 && s.value+addend < code.size &&
          (s.kind == 3 || addend == 0)) "invalid local callback"
      else
        need (addend == 0) "invalid callback addend"
    if s.binding == 0 then
      let t ← localSymbol gs (x.part.block.id/LinkIndex.stride) s
      if routine then
        need (t.label == ".text" && [2,3].contains t.kind &&
          f.info.sections[s.sect]?.any (fun sec =>
            (s.value : Int) + LinkLayout.signed64 addend + 4 < sec.size))
          "expected startup function"
      return ← localAction b target x t p
    need (LinkObjects.externalBinding .reference s) "expected global relocation"
    let some sym := syms.indices.lookup s.name | throw "missing dynamic symbol"
    if routine && sym ≤ syms.imports.length then
      need (syms.kind sym == some 2 && !(syms.imports[sym-1]?).any syms.weak.contains)
        "expected non-optional startup function"
    if sym > syms.imports.length then
      let some d := syms.defs[sym-syms.imports.length-1]? | throw "missing regular symbol"
      need (!array || [2,10].contains d.kind) "expected callback function"
      need (!routine || d.kind == 2) "expected startup function"
      if pie || d.other != 0 || binding.includes d.kind then
        return ← localAction b target x (← regularSymbol gs d) p
    let call := family x.part == ".text"
    let function := (syms.kind sym).any ([2,10].contains ·) ||
      ((syms.imports[sym-1]?).any fun i => i.provider.isEmpty && i.kind == 0)
    if call && pie && k == 2 && syms.imports[sym-1]?.any
        (fun i => i.kind == 1 && addresses.contains i) then
      return .lea (← Lea.read b target p x.addr sym)
    if call && gotKind k then
      let operand ← gotOperand b target p
      need (!operand.branch || function) "expected indirect function"
      return .got ⟨x.addr+off,sym,operand⟩
    let ref : Reference := ⟨x.addr+off,sym,family x.part,addend⟩
    if call then
      let conditional := pie && conditionalAt b target off k addend
      need (conditional || branchAt b target off k addend) "expected PLT32 call or jump"
      need function "expected function import"
      return .dynamic ref (if conditional then 2 else 1)
    else
      if array then
        need ((syms.kind sym).any ([2,10].contains ·) && !(syms.imports[sym-1]?).any syms.weak.contains)
          "expected non-optional callback function"
      need (([".data",".data.rel.ro"].contains (family x.part) || array) && off+8 ≤ target.size && k == 1)
        "expected in-range R_X86_64_64 import"
    return .dynamic ref 0
  return relaxed.map Action.tls ++ privateUses ++ localSlots ++ imported ++ result

def entry (interp : Option Name) (syms : Symbols) (gs : List Group) (name : String) :
    Except String (Option (Name × Nat)) :=
  interp.mapM fun path => do
    need (path.head? == some 47 && !path.contains 0 && path.length < 4096 &&
      syms.exports.all (fun e => !e.hiddenGlobal)) "invalid interpreter or PIE version"
    let some start := syms.defs.find? (·.name == ascii name) | throw ("missing " ++ name)
    need (gs.any fun g => g.piece.label == ".text" && g.piece.sec.index == start.sect)
      ("non-code " ++ name)
    need (start.kind != 10) "an executable entry cannot be a resolver"
    return (path,start.value)

structure Input where
  job : Job
  files : List ObjectFile
  groups : List Group
  tls : List ExecTls.Use
  imported : List TlsUse.Use
  localSites : List TlsLocal.Access
  staticSites : List TlsLocal.StaticAccess
  handle : Option Nat

def Input.bases (x : Input) (m : Map) := x.groups.flatMap (Group.bases m)

def assemble (soname : Name) (version interp : Option Name) (files : List ObjectFile)
    (libs runtime : List InputFile)
    (boot : Startup := {}) (script : VersionScript := {}) (binding : LocalBinding := .ordinary) :
    Except String Input := do
  need (!boot.allowHost || interp.isNone) "host imports require a shared object"
  need (binding == .ordinary || interp.isNone) "expected a shared object for symbolic binding"
  need (!script.active || (version.isNone && interp.isNone)) "expected a shared version script"
  need (version.all versionNameOk) "invalid version name"
  need (!soname.isEmpty && !soname.contains 0 && !soname.contains 47) "invalid SONAME"
  need (!boot.tls || interp.isSome) "expected interpreter for executable TLS"
  let parts := LinkObjects.prioritize (files.flatMap ObjectFile.parts)
  need (interp.isSome || !parts.any (fun p => LinkArrays.family p.name == some .preinit))
    "shared objects cannot have a preinit array"
  let (gs,routines) ← packAll files parts boot.space
  let (gs,commons) ← Common.install files gs
  let (gs,storage) ← Handle.install gs files boot.handle
  let sources := InputFile.place libs runtime
  let ds ← sources.mapM Provider.read
  let providers := (ds.take libs.length).map Provider.Library.file
  let scope := boot.functions.map (fun i => Offer.mk i false) ++
    boot.offers.getD (providers.flatMap Provider.offersOf)
  let syms ← symbols files gs version scope boot script (commons ++ storage.toList.map Handle.definition)
  let startup ← entry interp syms gs boot.name
  let privateNames := (syms.defs.filter fun d => !visible d || (boot.tls && d.kind == 6)).map
    fun d => d.name.takeWhile (· != 64)
  let (gs,syms,copies) ← if interp.isSome then
      Copies.install gs syms files (boot.copySources.getD providers) boot.addresses
    else pure (gs,syms,[])
  let mut rows := []
  for g in gs do
    for x in g.slots do
      let some f := files[x.part.block.id/LinkIndex.stride]? | throw "missing owner"
      rows := (← references syms gs interp.isSome binding boot.addresses f x) :: rows
  let sites := rows.reverse.flatten
  let indirect := sites.filterMap Action.access
  let imported := sites.filterMap Action.importedUse
  let refs := sites.filterMap Action.symbolic
  need (syms.imports.indexed.all (fun (i,imp) =>
    boot.fixed.contains imp || refs.any (·.sym == i+1) || indirect.any (·.sym == i+1) ||
      (imp.kind == 6 && imported.any (·.slot.name == imp.name)))) "unused undefined name"
  let (calls,pointers) := refs.partition Reference.call
  let fixups : Fixups := ⟨indirect,sites.filterMap Action.pointer ++ storage.toList.map Handle.pointer,
    sites.filterMap Action.fixed⟩
  let direct := sites.filterMap Action.field
  need (decide ((sites.map Action.span).Pairwise fun a b => a.apart b))
    "overlapping dynamic instructions or pointers"
  let tls := sites.filterMap Action.thread
  -- An executable can bind every regular TLS reference internally.
  -- Keep STT_TLS out of the ordinary dynamic resolution scope.
  let exports := if boot.tls then syms.exports.filter (·.kind != 6) else syms.exports
  let pieces := (gs.map Group.piece).map (Lea.patch (sites.filterMap Action.load))
  let pieces := pieces.map (ExecTls.rewrite tls)
  let resolved := Indirect.install pieces fixups (sites.filterMap Action.resolution)
  let textRanges := (0,boot.space)::((gs.filter (·.piece.label == ".text")).flatMap fun g =>
    g.slots.map fun x => (x.addr,x.addr+x.part.size))
  let j : Job :=
    {soname, binding, copies, routines, textRanges, privateNames, nodes := script.nodes, pieces := resolved.pieces ++ ExecTls.reserve tls,
     exports, fixups, direct := direct ++ resolved.direct, resolvers := resolved.resolvers,
     indirectDependencies := ds.any (·.indirect),
     properties := Properties.merge (files.map ObjectFile.owner) (boot.space != 0),
     imports := syms.imports, weakImports := syms.weak, calls, pointers, startup, libraries := sources,
     needed := providers.map (·.dir.soname)}
  return ⟨j,files,gs,tls,imported,sites.filterMap Action.localUse,sites.filterMap Action.staticUse,storage.map Handle.offset⟩

def inputs (soname : Name) (version interp : Option Name) (objects : List ByteArray) (libs runtime : List InputFile)
    (boot : Startup := {}) (script : VersionScript := {}) (binding : LocalBinding := .ordinary) :
    Except String Input := do
  let files ← objects.indexed.mapM (fun (i,b) => read objects i b boot.tls)
  assemble soname version interp (selectGroups files) libs runtime boot script binding

end LinkReference.Dynamic.Batch
