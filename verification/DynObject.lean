import IndexedList
import DynAbi
import DynApply
import DynDirectory
import DynHash
import DynVersion
import DynDependencies

/-!
Recover a single object's symbol and relocation requests from PT_DYNAMIC.
Keep the raw slot index until after looking up its version. Each object
brings its own version index space and its own address domain.
-/
namespace Relr.Dynamic

open Elf Mapping Store

structure Source where
  bytes : ByteArray
  bias : Nat
  pathName : Option NameBytes := none

def Source.machine (src : Source) := number src.bytes 18 2
def Source.elfType (src : Source) := number src.bytes 16 2

def Source.library (src : Source) (d : DynDir) := src.elfType == 3 && !d.pie

def Source.abi (src : Source) :=
  if src.machine == 21 && number src.bytes 48 4 % 4 != 2 then none
  else Abi.target src.machine 8 false (number src.bytes 48 4)

/-- Both fields are taken from the file. Only ELF64 little-endian RELA
targets with a single-word binding model enter this group reader. -/
def Source.header (src : Source) (path : Option NameBytes) : Except String DynDir := do
  need (src.elfType == 3 || (src.elfType == 2 && src.bias == 0)) "invalid executable bias or type"
  let some arch := src.abi | throw "unsupported ELF64 ABI"
  need (!arch.rel && arch.wordJump && !arch.be && arch.width == 8) "unsupported dynamic word"
  readDirTarget src.elfType src.machine src.bytes path

structure HeaderSound (src : Source) (path : Option NameBytes) (d : DynDir)
    : Prop extends DirectoryFor src.elfType src.machine src.bytes path d where
  kind : src.elfType = 3 ∨ (src.elfType = 2 ∧ src.bias = 0)
  supported : ∃ arch, src.abi = some arch ∧ arch.rel = false ∧ arch.wordJump = true ∧
    arch.be = false ∧ arch.width = 8

theorem header_sound {src : Source} {path : Option NameBytes} {d : DynDir}
    (ok : src.header path = .ok d) : HeaderSound src path d := by
  unfold Source.header at ok
  unfold need at ok
  split at ok <;> try contradiction
  rename_i ty
  simp only [bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i arch ha
  split at ok <;> try contradiction
  rename_i mode
  simp at ty mode
  exact ⟨readDirTarget_sound ok,ty,arch,ha,mode⟩

def memory (src : Source) (d : DynDir) : File :=
  fun p => (loadedByte d.ss (bytes src.bytes) p).getD 0

def validTags (machine : Nat) (allowLazy : Bool) (ts : Tags) (staticTls := false) : Bool :=
  let allowed := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21,23,24,25,26,27,28,29,30,32,33,35,36,37,0x6ffffef5,
    0x6ffffff0,0x6ffffff9,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff]
  let flags := (ts.lookup 30).getD 0
  let flags1 := (ts.lookup 0x6ffffffb).getD 0
  ts.all (fun t => allowed.contains t.1 ||
    (machine == 21 && [0x70000000,0x70000003].contains t.1)) &&
    ([0,1,2,3,8,9,10,11].contains flags ||
      (staticTls && machine == 62 && [16,17,18,19,24,25,26,27].contains flags)) &&
    (flags1 &&& 0x80000c9) == flags1 &&
    (allowLazy || flags.testBit 3 || flags1.testBit 0 || (ts.lookup 24).isSome || (ts.lookup 23).isNone)

def publicRow (s : Symbol) : Bool := s.defined && !s.bindLocal && (s.visibility == 0 || s.visibility == 3)

def publicIndices (syms : List Symbol) : List Nat :=
  syms.indexed.filterMap fun (i,s) => if publicRow s then some i else none

def interpret (src : Source) (d : DynDir) (v : Versions) (i : Nat) (s : DynSym) : Symbol :=
  let ver := v.entries[i]?.join
  let addr := if s.shndx == 0xfff1 then s.value else src.bias + s.value
  ⟨d.soname,s.name,addr,s.shndx != 0,s.info / 16 == 2,s.visibility,
    ver.map Version.name,(ver.any Version.hidden || v.hiddenGlobals.contains i),v.legacy.contains i,(d.ts.lookup 0x6ffffff0).isNone,
    (d.ts.lookup 16).isSome || ((d.ts.lookup 30).getD 0).testBit 1,
    s.info / 16 == 0 || (s.shndx != 0 && v.locals.contains i), s.info / 16 == 10⟩

def validRow (src : Source) (d : DynDir) (v : Versions) (i : Nat) (s : DynSym) : Bool :=
  if i == 0 then true else
  let ver := v.entries[i]?.join
  let common := !s.name.isEmpty && [1,2].contains (s.info / 16) && (s.info % 16 ≤ 2 || (s.info % 16 == 5 && s.shndx > 0 && s.shndx < 0xff00))
  let unique := !s.name.isEmpty && s.info == 0xa1 && s.shndx < 0xff00
  if s.shndx == 0 then
    common && s.value == 0 && s.visibility == 0 &&
      (ver.all fun a => a.provider.isSome) &&
      (!v.locals.contains i || s.info / 16 == 2)
  else
    (common || unique || (s.info / 16 == 0 && (s.info % 16 ≤ 2 || (s.info % 16 == 5 && s.shndx > 0 && s.shndx < 0xff00)))) && (ver.all fun a => a.provider.isNone) &&
      (s.shndx == 0xfff1 || (s.shndx < 0xff00 && s.value != 0 && src.bias+s.value < 2^64 &&
        d.ss.any (resident s.value)))

def pltTable (src : Source) (d : DynDir) : Except String (Option Elf.Table) := do
  match d.ts.lookup 23, d.ts.lookup 2, d.ts.lookup 20 with
  | none,none,none => return none
  | some addr,some size,some 7 =>
    let some off := mapRange d.ss src.bytes.size addr size | throw "unmapped JMPREL"
    need (size % 24 == 0) "invalid PLT RELA length"
    return some ⟨addr,off,size⟩
  | _,_,_ => throw "expected complete PLT RELA tags"

private def decodeRows (arch : Abi.Target) (b : ByteArray) (syms : List Symbol) (t : Option Elf.Table)
    (plt : Bool) (count : Nat) : Except String (List Request) := do
  let some table := t | do
    need (count == 0) "DT_RELACOUNT without RELA"
    return []
  need (count ≤ table.size / 24) "oversized DT_RELACOUNT"
  (List.range (table.size / 24)).mapM fun i => do
    let p := table.offset + i*24
    let site := number b p 8
    let info := number b (p+8) 8
    let addend := number b (p+16) 8
    need (i ≥ count || info == arch.relative) "invalid DT_RELACOUNT prefix"
    if !plt && info == arch.relative then return ⟨site,.relative addend⟩
    let idx := info / 2^32
    need (idx != 0) "null symbol"
    let some s := syms[idx]? | throw "bad relocation symbol"
    match plt, Abi.classify arch (info % 2^32) with
    | false,some .absolute => return ⟨site,.absolute s addend⟩
    | false,some .glob => need (addend == 0) "GLOB_DAT addend"; return ⟨site,.glob s⟩
    | true,some .jump => need (addend == 0) "JUMP_SLOT addend"; return ⟨site,.jump s⟩
    | _,_ => throw "unsupported relocation or wrong table"

private def writable (b : ByteArray) (idx : Nat) : Bool :=
  number b (number b 32 8 + idx*56+4) 4 / 2 % 2 == 1

/-- Hash chains and both version lists have data-dependent lengths.
Require that the readers also succeed with all writable mappings removed.
String bytes, the dynamic directory and relocation tables are separately
protected against every site in requests. -/
def immutableLookup (src : Source) (d : DynDir) (count : Nat) : Except String Unit := do
  let b := src.bytes
  let ro := d.ss.indexed.filterMap fun (i,s) =>
    if writable b i then none else some s
  need (d.ss.indexed.all fun (i,s) => s.kind != 1 || d.ss.indexed.all fun (j,t) =>
    s != t || writable b i == writable b j) "inconsistent duplicate load permissions"
  let some sym := d.ts.lookup 6 | throw "missing symbol table"
  need ((mapRange ro b.size sym (24*count)).isSome) "writable symbol table"
  let _ ← HashIndex.decode b ro d.ts
  let _ ← versions b ro d.ts d.strs count

def requests (src : Source) (d : DynDir) (syms : List Symbol) : Except String (List Request) := do
  let b := src.bytes
  let some arch := src.abi | throw "unsupported ELF64 ABI"
  let packed ← table b d.ss d.ts 36 35 37 8
  let rela ← table b d.ss d.ts 7 8 9 24
  let plt ← pltTable src d
  let some sites := readIncremental (payload b packed) | throw "malformed RELR"
  let front := sites.map fun p => Request.mk p (.relr (peek 8 (memory src d) p))
  let main ← decodeRows arch b syms rela false ((d.ts.lookup 0x6ffffff9).getD 0)
  let jumps ← decodeRows arch b syms plt true 0
  let rs := front ++ main ++ jumps
  let metadata := [some ⟨d.dyn.vaddr,d.dyn.offset,d.dyn.filesz⟩,some d.strs,packed,rela,plt]
  for r in rs do
    let some off := mapRange d.ss b.size r.site 8 | throw "unmapped relocation"
    need (metadata.all (away off 8)) "relocation overlaps dynamic metadata"
    need (d.ss.indexed.any fun (i,s) => Mapping.hit r.site s && writable b i) "non-writable relocation"
  return rs

def symbolsOf (src : Source) (d : DynDir) (v : Versions) (raw : List DynSym) :=
  raw.indexed.map fun (i,s) => interpret src d v i s

/-- The parser returns witnesses for the exact source and the same rows
used by both lookup and relocation. -/
structure Dso where
  src : Source
  dir : DynDir
  raw : List DynSym
  vers : Versions
  rs : List Request
  directoryRead : src.header src.pathName = .ok dir
  symbolsRead : readSymbols src.bytes dir raw.length = .ok raw
  versionsRead : versions src.bytes dir.ss dir.ts dir.strs raw.length = .ok vers
  hashes : checkHashes src.bytes dir.ss dir.ts (raw.map DynSym.name)
    (publicIndices (symbolsOf src dir vers raw))
  rowsRead : requests src dir (symbolsOf src dir vers raw) = .ok rs

def Dso.node (o : Dso) : Node := ⟨o.dir.soname,o.dir.needed⟩
def Dso.symbols (o : Dso) := symbolsOf o.src o.dir o.vers o.raw
def Dso.mem (o : Dso) := memory o.src o.dir

def readWithPolicy (allowLazy : Bool) (src : Source) : Except String {o : Dso // o.src = src} := do
  let b := src.bytes
  match hd : src.header src.pathName with
  | .error e => throw e
  | .ok d =>
    need (validTags src.machine allowLazy d.ts) "unsupported dynamic tags or lazy PLT"
    let count ← hashCount b d.ss d.ts
    immutableLookup src d count
    match hs : readSymbols b d count with
    | .error e => throw e
    | .ok raw =>
      if len : raw.length = count then
        match hv : versions b d.ss d.ts d.strs count with
        | .error e => throw e
        | .ok v =>
          need (raw.indexed.all fun (i,s) => validRow src d v i s) "unsupported dynamic symbol"
          let syms := symbolsOf src d v raw
          if hh : checkHashes b d.ss d.ts (raw.map DynSym.name) (publicIndices syms) then
            match hr : requests src d syms with
            | .error e => throw e
            | .ok rs =>
              return ⟨⟨src,d,raw,v,rs,hd,by rw [len]; exact hs,
                by rw [len]; exact hv,hh,hr⟩,rfl⟩
          else throw "incomplete dynamic hash"
      else throw "symbol count mismatch"

def readObject := readWithPolicy false

def readLazyObject := readWithPolicy true

end Relr.Dynamic
