import SystemLinkLayout
import DynHash

/-! Dynamic symbols, versions and hash tables. Row order and sizes do
not depend on addresses. -/
namespace SystemLink
open Std

/-- Where the value of a dynamic symbol comes from. -/
inductive Source where
  | none
  | key (k : Key)
  /-- A name for copied library data. -/
  | copy (index : Nat)
  /-- The name of a version that the output defines. -/
  | version
  deriving DecidableEq, Repr, Inhabited

structure Row where
  name : String
  binding : Nat
  kind : Nat
  /-- st_other: the visibility and any bits of the machine. -/
  visibility : Nat
  size : Nat
  source : Source
  /-- Library position and version name. -/
  version : Option (Nat × String)
  /-- The output's own version of a definition, and whether only a
  reference naming that version can use it. -/
  tag : Option (String × Bool) := none
  /-- Whether the output defines it. A PLT address can stand for a
  function that is still undefined here. -/
  defined : Bool
  deriving Inhabited, Repr

/-- Whether a version in the name of a symbol counts. LLD leaves it out of a program
whose version script does not define it. -/
def versioned (p : Plan) (v : String) : Bool :=
  !p.options.lazy || p.shared || v.isEmpty || p.options.versions.nodes.any (ofLetters ·.name == v)

/-- The version that this output gives to a definition: the one in the
symbol's own name, or else the choice of the version script. The spelling `name@` hides a
definition without giving it a version, which is written as an empty name here. -/
def ownVersion (p : Plan) (k : Key) : Option (String × Bool) := do
  let name := match p.link.definition k with
    | some (_,s) => s.name
    | none => p.label k
  match name.splitOn "@" with
  | [_,v] => if versioned p v then return (v,true) else none
  | [_,"",v] => if versioned p v then return (v,false) else none
  | _ =>
    -- A script without named nodes only says what is hidden. rustc's have a line for each name.
    if p.options.versions.nodes.isEmpty then none
    let rule ← p.options.versions.select (letters name) none
    if rule.version.isEmpty then none else return (ofLetters rule.version,false)

structure Tables where
  rows : Array Row
  /-- Row number of each name bound by the loader. -/
  rowOf : HashMap Key Nat
  /-- First row covered by the GNU hash table. -/
  hashed : Nat
  buckets : Nat
  strings : ByteArray
  stringAt : HashMap String Nat
  versions : ByteArray
  needs : ByteArray
  needCount : Nat
  defs : ByteArray
  defCount : Nat
  deriving Inhabited

private def strong (p : Plan) (k : Key) := p.link.source.globals[k]!.firm

private def importRow (p : Plan) (k : Key) : Row :=
  let base := (splitVersion (p.label k)).1
  let canon := p.canonical.contains k
  match p.place k with
  | .shared l i =>
    let s := p.link.source.libraries[l]!.symbols[i]!
    ⟨base,if strong p k then 1 else 2,if s.kind == 10 then 2 else s.kind,0,0,
      if canon then .key k else .none,s.version.map (l,·),none,false⟩
  | _ => ⟨base,if strong p k then 1 else 2,0,0,0,.none,none,none,false⟩

/-- GNU ld gives a plain number (`v=5`) the type and size that the name has in the other files, but not in a definition that comes later. -/
private def given (p : Plan) (name : String) (f : Nat) : Nat × Nat :=
  let r := p.link.source
  let own := r.files.toList.zipIdx.flatMap fun (a,g) => a.symbols.toList.filter fun y =>
    y.binding != 0 && (definedNames y.name).contains name && !(f < g && y.location != .undefined && y.location != .common)
  let theirs := r.libraries.toList.flatMap fun l => l.symbols.toList.filter fun y => y.defined && !y.hidden && y.name == name
  let kinds := own.map (·.kind) ++ theirs.map (·.kind)
  let sizes := own.map (·.size) ++ theirs.map (·.size)
  let common := (own.filter (·.location == .common)).foldl (fun n y => max n y.size) 0
  ((kinds.find? fun k => k == 1 || k == 2).getD 0,if common != 0 then common else (sizes.find? (· != 0)).getD 0)

private def exportRow (p : Plan) (k : Key) : Row :=
  match p.link.definition k with
  | some (f,s) =>
    -- An indirect function is published at its PLT entry, so that every
    -- module sees the same address.
    let (kind,size) := if !p.options.lazy && s.location == .absolute && s.kind == 0 && s.size == 0 then given p (splitVersion s.name).1 f else (s.kind,s.size)
    ⟨(splitVersion s.name).1,s.binding,if s.kind == 10 && !p.dynamic k then 2 else kind,p.visibility k+s.other,size,.key k,
      none,ownVersion p k,true⟩
  | none =>
    -- A symbol that a script defines.
    let g := p.link.source.globals[k]!
    ⟨g.name,1,0,g.visibility,0,.key k,none,ownVersion p k,true⟩

private def copyRows (p : Plan) (i : Nat) : List Row :=
  let c := p.copies[i]!
  let r := p.link.source
  (r.libraries[c.library]!.symbols.toList.filter fun s =>
    s.defined && s.value == c.value && s.kind ≤ 1 &&
      -- The program's own definition keeps the name.
      match (r.index[s.name]?).map fun k => (r.globals[k]!).owner with
      | some (Owner.regular ..) => false
      -- Another library's symbol of this name and version comes first.
      | some (Owner.shared l i) => l == c.library || r.libraries[l]!.symbols[i]!.version != s.version
      -- LLD does not look for one that the program does not mention.
      | _ => p.options.lazy || !r.shadowed c.library s).map fun s =>
        ⟨s.name,s.binding,s.kind,s.visibility,max s.size c.room,.copy i,s.version.map (c.library,·),none,true⟩

def gnuHash (name : String) : Nat := Relr.Dynamic.HashIndex.gnuHash (letters name)

def sysvHash (name : String) : Nat := Relr.Dynamic.HashIndex.sysvHash (letters name)

/-- Whether the packed table needs a loader that understands it. -/
def packs (p : Plan) : Bool :=
  p.options.relr && p.actions.any fun a => a.request == .relative

/-- Every library version in use, in library order. GNU ld marks a
version weak when only weak references use it. -/
private def requirements (p : Plan) (rows : Array Row) : List (Nat × List (String × Bool)) :=
  (List.range p.link.source.libraries.size).filterMap fun l =>
    let lib := p.link.source.libraries[l]!
    let used := rows.toList.filterMap fun r =>
      match r.version with
      | some (m,v) => if m == l then some (v,!r.defined && r.binding == 2) else none
      | none => none
    let relr := "GLIBC_ABI_DT_RELR"
    let extra := if packs p && lib.versions.contains relr then [(relr,false)] else []
    let all := used ++ extra
    let names := (all.map (·.1)).eraseDups
    if names.isEmpty then none
    else some (l,names.map fun v => (v,all.all fun x => x.1 != v || x.2))

/-- The versions that the output defines, as name, parents and flags.
The first names the file itself. An executable can define a version
without a script. -/
private def definitions (p : Plan) (rows : Array Row) : Result (List (String × List String × Nat)) := do
  -- A version that a symbol has is not weak, even if the script gives it no names.
  let used := (rows.toList.filter (·.source != .version)).filterMap fun r => r.tag.map (·.1)
  let listed := p.options.versions.nodes.map fun n =>
    let name := ofLetters n.name
    (name,n.parents.map ofLetters,if n.weak && !used.contains name then 2 else 0)
  let mut extra := []
  for r in rows do
    if let some (v,_) := r.tag then
      if !v.isEmpty && !(listed ++ extra).any (·.1 == v) then
        require (!p.shared) s!"version {v} of {r.name} is not in a version script"
        extra := extra ++ [(v,[],0)]
  if (listed ++ extra).isEmpty then return []
  let file := p.options.soname.getD (named (((p.options.output.splitOn "/").getLast?).getD ""))
  return (file,[],1) :: listed ++ extra

/-- GNU ld gives each version of the script a symbol with its name, unless the name means something else in the link. Nothing uses it, but
Debian's tools compare the list of symbols. -/
def versionRows (p : Plan) : List Row :=
  if p.options.lazy then [] else
    ((p.options.versions.nodes.map (ofLetters ·.name)).filter fun v => !p.link.source.index.contains v).map fun v =>
      ⟨v,1,1,0,0,.version,none,some (v,false),true⟩

/-- Rows in the order of their buckets in the GNU hash table. -/
def bucketed (buckets : Nat) (rows : List (Row × Option Key)) : List (Row × Option Key) :=
  rows.mergeSort fun a b => decide (gnuHash a.1.name % buckets ≤ gnuHash b.1.name % buckets)

/-- The same, but each name is hashed once and not in every comparison. -/
private def bucketedOnce (buckets : Nat) (rows : List (Row × Option Key)) : List (Row × Option Key) :=
  ((rows.map fun r => (gnuHash r.1.name % buckets,r)).mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)

@[csimp] theorem bucketed_once : bucketed = bucketedOnce := by
  funext buckets rows
  unfold bucketed bucketedOnce
  rw [← List.map_mergeSort (r := fun a b => decide (gnuHash a.1.name % buckets ≤ gnuHash b.1.name % buckets)) (fun _ _ _ _ => rfl)]
  simp [Function.comp_def]

def tables (p : Plan) : Result Tables := do
  let r := p.link.source
  let exports := exported p.options p.link
  let copies := (List.range p.copies.size).flatMap (copyRows p)
  let mut used : Array Key := #[]
  let mut seen : HashSet Key := {}
  for a in p.actions ++ p.jumps do
    if let some k := a.symbol then
      if !seen.contains k then
        seen := seen.insert k
        used := used.push k
  let isExport := HashSet.ofList exports
  let copied := fun (k : Key) => match p.place k with
    | .shared l i => p.copyAt.contains (l,r.libraries[l]!.symbols[i]!.value) && p.kind k ≤ 1
    | _ => false
  let imports := used.filter fun k => !isExport.contains k && !copied k
  let bare := imports.filter fun k => !p.canonical.contains k
  let canon := imports.filter fun k => p.canonical.contains k
  let mut found : List (Row × Option Key) :=
    canon.toList.map (fun k => (importRow p k,some k)) ++ copies.map (·,none) ++
      exports.map (fun k => (exportRow p k,some k)) ++ (versionRows p).map (·,none)
  let buckets := max 1 (found.length/2)
  found := bucketed buckets found
  let rows := #[default] ++ bare.map (importRow p) ++ (found.map (·.1)).toArray
  let mut rowOf : HashMap Key Nat := {}
  for i in [:bare.size] do rowOf := rowOf.insert bare[i]! (i+1)
  let first := bare.size+1
  let mut i := first
  for (row,k) in found do
    if let some k := k then rowOf := rowOf.insert k i
    -- Any reference to copied data uses the published name.
    if let .copy n := row.source then
      for k in used do
        if copied k then
          if let some s := p.libraryRow k then
            let c := p.copies[n]!
            if s.value == c.value && s.name == row.name && s.version == row.version.map (·.2) then
              rowOf := rowOf.insert k i
    i := i+1
  -- `x@V` can refer to our own `x@@V`, which has its row under `x`.
  for k in used do
    if !rowOf.contains k then
      let plain := r.index[(splitVersion (p.label k)).1]?
      if let some j := plain.filter fun j => r.globals[j]!.owner == r.globals[k]!.owner then
        if let some row := rowOf[j]? then rowOf := rowOf.insert k row
  for k in used do
    require (rowOf.contains k) s!"missing dynamic symbol for {p.label k}"
  let mut strings : ByteArray := le 1 0
  let mut stringAt : HashMap String Nat := ({} : HashMap String Nat).insert "" 0
  let needs := requirements p rows
  let nodes ← definitions p rows
  let runpath := ":".intercalate p.options.runpaths
  let words := rows.toList.map (·.name) ++ r.libraries.toList.map (·.soname) ++
    p.options.soname.toList ++ p.options.tags.map (·.2) ++ nodes.map (·.1) ++ [runpath] ++ needs.flatMap fun (_,vs) => vs.map (·.1)
  for s in words do
    if !stringAt.contains s then
      stringAt := stringAt.insert s strings.size
      strings := strings ++ plain s |>.push 0
  let mut number : HashMap (Nat × String) Nat := {}
  let mut next := nodes.length+1
  let le := p.machine.store
  let mut defs : ByteArray := .empty
  for n in [:nodes.length] do
    let (name,parents,flags) := nodes[n]!
    let names := name :: parents
    defs := defs ++ join [le 2 1,le 2 flags,le 2 (n+1),le 2 names.length,le 4 (sysvHash name),le 4 20,
      le 4 (if n+1 == nodes.length then 0 else 20+8*names.length)]
    for j in [:names.length] do
      defs := defs ++ join [le 4 (stringAt.getD names[j]! 0),le 4 (if j+1 == names.length then 0 else 8)]
  next := max next 2
  let mut wire : ByteArray := .empty
  for n in [:needs.length] do
    let (l,vs) := needs[n]!
    let last := n+1 == needs.length
    wire := wire ++ join [le 2 1,le 2 vs.length,le 4 (stringAt.getD r.libraries[l]!.soname 0),le 4 16,
      le 4 (if last then 0 else 16+16*vs.length)]
    for j in [:vs.length] do
      let (v,weak) := vs[j]!
      number := number.insert (l,v) next
      wire := wire ++ join [le 4 (sysvHash v),le 2 (if weak then 2 else 0),le 2 next,
        le 4 (stringAt.getD v 0),le 4 (if j+1 == vs.length then 0 else 16)]
      next := next+1
  let versions := join (rows.toList.zipIdx.map fun (row,i) =>
    le 2 (if i == 0 then 0 else match row.version with
      | some v => number.getD v 1
      | none => match row.tag with
        | some ("",_) => 0x8001
        -- The first node has the name of the file, which a version can share.
        | some (v,hidden) => (nodes.tail.findIdx fun d => d.1 == v) + 2 + if hidden then 0x8000 else 0
        | none => 1))
  return ⟨rows,rowOf,first,buckets,strings,stringAt,if needs.isEmpty && nodes.isEmpty then .empty else versions,
    wire,needs.length,defs,nodes.length⟩

namespace Tables
variable (t : Tables)

/-- Two bits per name in a filter with one word for every few names. -/
def gnu (m : Machine) : ByteArray := Id.run do
  let bits := 8*m.word
  let hashes := (t.rows.extract t.hashed t.rows.size).map fun r => gnuHash r.name
  let filters := 2^(hashes.size*8/bits).log2
  -- The second bit must not depend on the first.
  let shift := bits.log2
  let mut bloom := Array.replicate filters 0
  for h in hashes do
    bloom := bloom.modify (h/bits%filters) fun w => w ||| (1 <<< (h%bits)) ||| (1 <<< ((h >>> shift)%bits))
  let mut heads := Array.replicate t.buckets 0
  let mut chain := ByteArray.empty
  for i in [:hashes.size] do
    let h := hashes[i]!
    let b := h % t.buckets
    if heads[b]! == 0 then heads := heads.set! b (t.hashed+i)
    let last := i+1 == hashes.size || hashes[i+1]! % t.buckets != b
    chain := chain ++ m.store 4 (h/2*2 + if last then 1 else 0)
  return join ([t.buckets,t.hashed,filters,shift].map (m.store 4) ++ bloom.toList.map (m.store m.word) ++
    heads.toList.map (m.store 4)) ++ chain

def sysv (m : Machine) : ByteArray := Id.run do
  let n := t.rows.size
  let mut heads := Array.replicate t.buckets 0
  let mut chain := Array.replicate n 0
  for i in [1:n] do
    let b := sysvHash t.rows[i]!.name % t.buckets
    chain := chain.set! i heads[b]!
    heads := heads.set! b i
  return join (([t.buckets,n] ++ (heads ++ chain).toList).map (m.store m.hashWord))

end Tables
end SystemLink
