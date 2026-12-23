import SystemLinkAudit

/-! What an old link can leave in a file besides references: names for other modules,
requests to the loader, and symbols for the start and end of a section. Nothing in
the inputs leads to a name or request that is no longer there, but programs and the loader still see them. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- A library of the command provides this name and version. -/
private def provided (x : Image) (name : List Nat) (version : Option (List Nat × List Nat)) : Bool :=
  x.plan.link.source.libraries.any fun l => l.symbols.any fun s => s.defined && letters s.name == name &&
    version.all fun (library,v) => letters l.soname == library && s.version.any (letters · == v)

/-- Every name that the file defines is one that the link exports. Every
name that it asks for is one of ours, optional, or there. Without the last rule an old
request could stop the program. `n` counts the dynamic symbols. -/
def names (x : Image) (v : View) (b : ByteArray) (n : Nat) : Result Unit := do
  let exports : HashSet (List Nat) := x.tables.rows.foldl (fun m r => m.insert (letters r.name)) {}
  let show_ := fun (l : List Nat) => String.ofList (l.map Char.ofNat)
  let mut asked : HashSet Nat := {}
  for e in v.entries do if e.row != 0 then asked := asked.insert e.row
  for i in [1:n] do
    let some s := v.symbol b i | throw "invalid dynamic symbol"
    if s.defined then
      -- GNU ld also exports its own symbols, which have no type, and
      -- an absolute one for each version that the file defines.
      let name := show_ s.name
      let own := ["_edata","__bss_start","_end"].contains name || name.startsWith "__start_" || name.startsWith "__stop_"
      let made := ((v.tags.lookup 6).bind fun t => v.offset b (t+24*i) 24).any fun p =>
        own && bytes b (p+4) % 16 == 0 || v.own.any (·.2 == s.name) && number b (p+6) 2 == 0xfff1
      require (made || exports.contains s.name) s!"unexpected export `{show_ s.name}'"
      continue
    if !asked.contains i || provided x s.name s.version || exports.contains s.name && s.version.isNone then continue
    let some p := (v.tags.lookup 6).bind fun t => v.offset b (t+24*i) 24 | throw "missing symbol table"
    require (bytes b (p+4) / 16 == 2) s!"nothing provides `{show_ s.name}'"
  -- An input can also give a version to a symbol.
  let tagged : HashSet (List Nat) := x.tables.rows.foldl (fun m r => r.tag.elim m fun (t,_) => m.insert (letters t)) {}
  for (_,name) in v.own do
    require (tagged.contains name || x.plan.options.versions.nodes.any (·.name == name)) s!"unexpected version {show_ name}"
  for (_,library,version) in v.versions do
    let known := x.tables.rows.any (fun r => r.version.any fun (l,name) =>
        letters x.plan.link.source.libraries[l]!.soname == library && letters name == version) ||
      x.plan.link.source.libraries.any fun l => letters l.soname == library &&
        -- Versions such as GLIBC_ABI_DT_RELR have no symbols.
        ((show_ version).startsWith "GLIBC_ABI_" || l.symbols.any fun s => s.defined && s.version.any (letters · == version))
    require known s!"no library has version {show_ version}"

/-- The output section between `__start_` and `__stop_` symbols, and whether this is the first. -/
def tableEnd (x : Image) (name : String) : Option (OutputSection × Bool) := do
  let (part,first) ← match name.dropPrefix? "__start_", name.dropPrefix? "__stop_" with
    | some s, _ => some (s.toString,true)
    | _, some s => some (s.toString,false)
    | _, _ => none
  let s := x.layout.sections[← x.layout.at_[part]?]!
  guard (s.made.isEmpty && s.data.isEmpty)
  return (s,first)

/-- A symbol for the end of code or data has its place relative to each input section at `a`. -/
def outside (name : String) (value a : Nat) (d : Contribution) : Bool :=
  let after := a+d.size ≤ value
  match name with
  | "_etext" | "etext" | "__etext" => !d.code || after
  | "_edata" | "edata" | "__bss_start" => d.tls || !d.writes || if d.zero then value ≤ a else after
  | "_end" | "end" => d.tls || !d.writes || after
  | _ => true

/-- The loader finds these places by tags. Without the array, any two equal ones will do. -/
def arrayEnd (v : View) (name : String) : Option Nat :=
  let first := fun (tag : Nat) => v.tags.lookup tag
  let last := fun (tag size : Nat) => do return (← first tag)+(← first size)
  match name with
  | "__preinit_array_start" => first 32
  | "__preinit_array_end" => last 32 33
  | "__init_array_start" => first 25
  | "__init_array_end" => last 25 27
  | "__fini_array_start" => first 26
  | "__fini_array_end" => last 26 28
  | _ => none

end SystemLink.Compare
