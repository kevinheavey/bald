import LinkReferenceDynamicPieExports
import LinkReferenceDynamicProtection
import LinkReferenceDynamicFrames
import LinkReferenceDynamicHash

/-! Emit the dynamic sections and fill their cross-references using the
planned addresses. Reopen the finished image before publication. -/
namespace LinkReference.Dynamic
open Relr.Elf

def definition (j : Job) (m : Map) (s : Export) : Symbol :=
  let label := ((j.pieces.find? (·.sec.index == s.sect)).map Piece.label).getD ""
  let base := if s.kind == 6 then addr m label - tlsBase m else addr m label
  ⟨s.name,s.info,index m label,base + s.value,s.size,s.other⟩

def symbols (j : Job) (m : Map) : List Symbol :=
  [⟨[],0,0,0,0,0⟩] ++ (j.imports.map fun i =>
    Symbol.mk i.name ((if j.weakImports.contains i then 32 else 16)+i.kind) 0 0 0 0) ++
    j.exports.map (definition j m)

def ordinary (rels : List Rela) (m : Map) : List Chunk :=
  if rels.isEmpty then [] else
  let rows := rels.flatMap fun r => [addr m r.label+r.offset,r.sym*2^32+r.kind,r.addend]
  [⟨".rela.dyn",4,2,8,24,".dynsym",0,words 8 rows⟩]

def relrChunk (j : Job) (m : Map) : List Chunk :=
  let ws := j.relrWords m
  if ws.isEmpty then [] else [⟨".relr.dyn",19,2,8,8,"",0,words 8 ws⟩]

def chunks (j : Job) (m : Map) (extra : List Rela := []) : List Chunk :=
  let rels := j.dynamicRows m extra
  let names := j.exports.map (·.name)
  let strings := (j.soname :: j.needed ++ j.runpath.toList ++
    j.versions.names ++ j.imports.map Import.name ++ names).eraseDups
  let strtab := pool strings
  let symtab := (symbols j m).indexed.flatMap fun (i,s) => symbolCells strings (24*i) s
  let rela := if rels.isEmpty then [] else
    [(7,addr m ".rela.dyn"),(8,24*rels.length),(9,24)]
  let interp := j.startup.toList.map fun (path,_) =>
    Chunk.mk ".interp" 1 2 1 0 "" 0 (literalCells 0 (path ++ [0]))
  let identity := if j.startup.isSome then [(21,0)] else [(14,offset j.soname strings)]
  -- DF_BIND_NOW and DF_1_NOW request eager resolution. Preserve DF_1_PIE.
  let pie := if j.startup.isSome then 0x8000000 else 0
  -- DF_SYMBOLIC, DF_STATIC_TLS and DF_BIND_NOW share DT_FLAGS.
  let tls := if rels.any (·.kind == 18) then 16 else 0
  let flags0 := tls + (if j.binding == .all then 2 else 0) + (if j.now then 8 else 0)
  let flags1 := pie + (if j.now then 1 else 0)
  let flags := (if flags0 == 0 then [] else [(30,flags0)]) ++
    (if flags1 == 0 then [] else [(0x6ffffffb,flags1)])
  let search := j.runpath.toList.map fun p => (j.searchTag,offset p strings)
  let tags := (j.needed.map fun n => (1,offset n strings)) ++ search ++
    identity ++ flags ++ [(5,addr m ".dynstr"),(10,strtab.length),
    (6,addr m ".dynsym"),(11,24)] ++ j.output.hashStyle.tags m ++
    j.versions.tags m ++ Callbacks.tags j m ++ rela ++ j.relrTags m ++ pltTags j m ++ [(0,0)]
  let payload := j.pieces.map fun p =>
    Chunk.mk p.label p.sec.kind p.sec.flags p.align (if LinkArrays.isArray p.sec.kind then 8 else 0) "" 0 (literalCells 0 (materialize j m p))
  interp ++ Properties.chunks j.properties ++ [⟨".dynstr",3,2,1,0,"",0,literalCells 0 strtab⟩,
   ⟨".dynsym",11,2,8,24,".dynstr",1,symtab⟩] ++
   j.output.hashStyle.chunks j.imports.length names ++ j.versions.chunks j.soname strings ++
  ordinary rels m ++ relrChunk j m ++ payload ++ pltChunks j m ++
  [⟨".dynamic",6,3,8,16,".dynstr",0,words 8 (tags.flatMap fun (k,v) => [k,v])⟩]

/-- The RELR bitmap count depends on relative distances in the writable
load segment. Use its placed sites for sizing, then fill all addresses
at the final page boundary. Publication checks the final map again. -/
def planBy (extra : Map → List Rela) (j : Job) : Layout :=
  let tbssSize := ((j.pieces.find? (·.label == ".tbss")).map (·.sec.size)).getD 0
  let bssSize := ((j.pieces.find? (·.label == ".bss")).map (·.sec.size)).getD 0
  let step := fun m => layout (chunks j m (extra m)) tbssSize bssSize j.output.relro j.now
  let prior := step []
  let positioned := if j.output.packRelative then step prior.spots else prior
  let l := step positioned.spots
  let gnu := !j.resolvers.slots.isEmpty || j.exports.any (·.kind == 10)
  {l with
    osabi := if gnu then 3 else 0,
    entry := (j.startup.map fun (x : Name × Nat) => addr l.spots ".text" + x.2).getD 0 }

def planWith (extra : List Rela) (j : Job) := planBy (fun _ => extra) j

def Fixups.layout (x : Fixups) (j : Job) :=
  planBy (fun m => x.relas m j.output.packRelative) j

def plan (j : Job) := j.fixups.layout j

def checkPath (path : Option Name) :=
  need (path.all fun p => !p.isEmpty && !p.contains 0) "invalid RUNPATH"

def prepareMany (soname : Name) (version interp : Option Name) (objects : List ByteArray)
    (libs : List InputFile) (runtime : List InputFile := []) (now : Bool := false)
    (runpath : Option Name := none) (script : VersionScript := {})
    (binding : LocalBinding := .ordinary) (output : OutputOptions := {})
    (allowHost : Bool := false) (exportDynamic : Bool := false) (scope : Pie.Scope := {}) :
    Except String Job := do
  checkPath runpath
  let x ← Batch.inputs soname version interp objects libs runtime {allowHost} script binding
  let j ← Pie.prepare x.job libs runtime exportDynamic scope
  let j := {j with now,runpath,output}
  FrameIndex.attach plan j (x.files.flatMap Batch.ObjectFile.frames) x.bases

def prepare (soname : Name) (version interp : Option Name) (b : ByteArray)
    (libs : List ByteArray) (runtime : List ByteArray := []) (now : Bool := false)
    (runpath : Option Name := none) (output : OutputOptions := {}) : Except String Job :=
  prepareMany soname version interp [b] (libs.map InputFile.raw) (runtime.map InputFile.raw)
    now runpath (output := output)

def expected (j : Job) (m : Map := (plan j).spots) : List Relr.Dynamic.DynSym :=
  (symbols j m).map fun s => ⟨s.name,s.info,s.other,s.shndx,s.value⟩

def absolute (m : Map) (o : Relr.Dynamic.Dso) (r : Reference) : Option Relr.Dynamic.Request := do
  return ⟨addr m r.source+r.offset,.absolute (← o.symbols[r.sym]?) r.addend⟩

def policy : Relr.Dynamic.Lazy.Policy := {strict := true}

/-- Decode the requested search string through the dynamic directory.
An invalid offset must remain distinguishable from an absent tag. -/
def SearchPath (j : Job) (b : ByteArray) (d : Relr.Dynamic.DynDir) :=
  d.ts.lookup j.otherTag = none ∧
    ((d.ts.lookup j.searchTag).mapM (Relr.Dynamic.Dir.nameAt b d.strs)).toOption = some j.runpath

instance (j : Job) (b : ByteArray) (d : Relr.Dynamic.DynDir) : Decidable (SearchPath j b d) := by
  unfold SearchPath
  infer_instance

/-- Demand a physical lookup entry for each planned export. The dynamic
reader recovers the directory and hash chains from PT_LOAD and PT_DYNAMIC. -/
def PublishesAt (j : Job) (o : Relr.Dynamic.Dso) (m : Map)
    (extra : List (Option Relr.Dynamic.Request)) :=
  o.dir.soname = j.soname ∧ o.dir.needed = j.needed ∧ o.raw = expected j m ∧
  o.vers.entries = j.versions.entries ∧ o.vers.definitions = j.versions.definitions ∧
  o.vers.requirements = j.versions.providers.flatMap
    (fun n => j.versions.required.filter (·.1 == n)) ∧
  (o.rs.drop (j.packedRows m).length).map some = j.pointers.map (absolute m o) ++
    (extra ++ j.jumps.indexed.map (jumpRequest m o)) ∧
  Relr.Dynamic.publicIndices o.symbols = List.range' (j.imports.length+1) j.exports.length ∧
  Relr.Dynamic.Lazy.eager policy o.dir.ts = j.now ∧ SearchPath j o.src.bytes o.dir ∧
  Callbacks.Published j m o ∧ j.versions.Agrees o ∧ j.binding.Matches o ∧
  j.output.hashStyle.Matches m o.dir.ts ∧ j.PackedMatches m o

instance (j : Job) (o : Relr.Dynamic.Dso) (m extra) : Decidable (PublishesAt j o m extra) := by
  unfold PublishesAt
  infer_instance

def Publishes (j : Job) (o : Relr.Dynamic.Dso) :=
  PublishesAt j o (plan j).spots (j.fixups.requests (plan j).spots o j.output.packRelative)

instance (j : Job) (o : Relr.Dynamic.Dso) : Decidable (Publishes j o) := by
  unfold Publishes
  infer_instance

def ZeroTail (o : Relr.Dynamic.Dso) (a n : Nat) :=
  (∃ t ∈ o.dir.ss.indexed, t.2.kind = 1 ∧ t.2.vaddr+t.2.filesz ≤ a ∧
    a+n ≤ t.2.vaddr+t.2.memsz ∧ t.2.vaddr+t.2.memsz < 2^47 ∧
    number o.src.bytes (number o.src.bytes 32 8+56*t.1+4) 4 = 6) ∧
  ∀ r ∈ o.rs, r.site+8 ≤ a ∨ a+n ≤ r.site

instance (o a n) : Decidable (ZeroTail o a n) := by
  unfold ZeroTail
  infer_instance

def CoveredAt (j : Job) (o : Relr.Dynamic.Dso) (m : Map) :=
  ∀ p ∈ j.pieces, ∃ s ∈ m, s.pos = addr m p.label ∧ s.pos % p.align = 0 ∧
    s.chunk.body = literalCells 0 (materialize j m p) ∧
    ((materialize j m p).length > 0 →
      Relr.Mapping.mapRange o.dir.ss o.src.bytes.size s.pos (materialize j m p).length = some s.pos) ∧
    (p.label = ".bss" → ZeroTail o s.pos p.sec.size)

instance (j : Job) (o : Relr.Dynamic.Dso) (m) : Decidable (CoveredAt j o m) := by
  unfold CoveredAt
  infer_instance

def Covered (j : Job) (o : Relr.Dynamic.Dso) := CoveredAt j o (plan j).spots

instance (j : Job) (o : Relr.Dynamic.Dso) : Decidable (Covered j o) := by
  unfold Covered
  infer_instance

def bindNow (os : List Relr.Dynamic.Dso) (o : Relr.Dynamic.Dso) :=
  Relr.Dynamic.applies (Relr.Dynamic.scopeOf os) o.mem o.rs

structure Certificate (j : Job) (b : ByteArray) where
  group : Relr.Dynamic.Lazy.Group (j.root b) j.libraries policy []
  published : Publishes j group.main
  covered : Covered j group.main
  present : (plan j).Present b
  protection : Protection.Matches j (plan j).spots b
  calls : Calls j (plan j).spots b
  eager : group.objects.all (bindNow group.objects)
  frames : Frames.check j.ranges b true
  installed : j.fixups.Installed (plan j).spots b group.main
  fields : LocalFields j (plan j).spots b group.main
  definitions : ∀ e ∈ j.exports, ∀ v ∈ e.version.toList, v.provider = none

def Certificate.obj {j b} (c : Certificate j b) := c.group.main

def audit (j : Job) (b : ByteArray) : Except String (Certificate j b) := do
  let g ← Relr.Dynamic.Lazy.verify (j.root b) j.libraries policy
  let o := g.main
  if pub : Publishes j o then
    if ok : (plan j).Present b then
      let prot ← Protection.check j (plan j).spots b
      if spans : Covered j o then
        if calls : Calls j (plan j).spots b then
          if eager : g.objects.all (bindNow g.objects) then
            if frames : Frames.check j.ranges b true then
              if fix : j.fixups.Installed (plan j).spots b o then
                if fields : LocalFields j (plan j).spots b o then
                  if defs : ∀ e ∈ j.exports, ∀ v ∈ e.version.toList, v.provider = none then
                    return ⟨g,pub,spans,ok,prot.down,calls,eager,frames,fix,fields,defs⟩
                  throw "unexpected copy version"
                throw "invalid local displacement"
              throw "invalid GOT operand or dynamic pointer"
            throw "invalid unwind index"
          throw "unresolved eager binding"
        throw "invalid PLT or unreachable call"
      throw "unmapped contribution"
    throw "changed ELF field or payload"
  throw "dynamic publication differs"

def link (j : Job) : Except String ByteArray := do
  let some b := (plan j).build | throw "invalid dynamic layout"
  let _ ← audit j b
  return b

open Relr.Dynamic in
theorem rootInScope {src libs} (g : Lazy.Group src libs policy []) : g.main ∈ g.objects := by
  have h := (discover_sound g.discovery).rootFirst
  refine List.mem_flatMap.mpr ⟨g.main.node.soname,?_,?_⟩
  · exact List.mem_of_mem_head? h
  · exact List.mem_filter.mpr ⟨List.mem_cons_self,by simp⟩

end LinkReference.Dynamic
