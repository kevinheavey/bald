import IndexedList
import DynIfunc
import DynObject

/-! File-backed IFUNC client with direct, relocation-free providers.
The search scope is in DT_NEEDED order. Both the version and symbol
type are read from the dynamic symbol slot used in lookup. -/
namespace Relr.Dynamic.Ifunc

open Elf Mapping Store

structure Image where
  src : Source
  dir : DynDir
  raw : List DynSym
  vers : Versions
  directory : readDir src.bytes = .ok dir
  symbols : readSymbols src.bytes dir raw.length = .ok raw
  versionsRead : versions src.bytes dir.ss dir.ts dir.strs raw.length = .ok vers
  hashes : checkHashes src.bytes dir.ss dir.ts (raw.map DynSym.name)
    (publicIndices (symbolsOf src dir vers raw))

def Image.entries (o : Image) : Exports :=
  (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filterMap fun i =>
    o.raw[i]?.map (fun s => (interpret o.src o.dir o.vers i s,s.info % 16))

def Image.mem (o : Image) := memory o.src o.dir

private def access (b : ByteArray) (ss : List Segment) (addr bit : Nat) :=
  ss.indexed.any fun (i,s) => Mapping.hit addr s &&
    (number b (number b 32 8 + i*56+4) 4).testBit bit

private def valid (src : Source) (d : DynDir) (v : Versions) (i : Nat) (s : DynSym) :=
  let kind := s.info % 16
  let ver := v.entries[i]?.join
  i == 0 || (s.info / 16 == 1 && s.visibility == 0 && !s.name.isEmpty &&
    !v.locals.contains i && !v.hiddenGlobals.contains i &&
    if s.shndx == 0 then
      s.value == 0 && [0,2].contains kind && ver.all (fun x => x.provider.isSome)
    else
      s.shndx < 0xff00 && s.value > 0 && src.bias + s.value < 2^64 &&
      [0,1,2,10].contains kind && ver.all (fun x => x.provider.isNone) &&
      d.ss.any (resident s.value) && (kind != 10 || access src.bytes d.ss s.value 0))

private def image (src : Source) : Except String {o : Image // o.src = src} := do
  let b := src.bytes
  match hd : readDir b with
  | .error e => throw e
  | .ok d =>
    let tags := [1,2,3,4,5,6,7,8,9,10,11,14,20,23,24,30,0x6ffffef5,
      0x6ffffff0,0x6ffffff9,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff]
    let flags := (d.ts.lookup 30).getD 0
    let flags1 := (d.ts.lookup 0x6ffffffb).getD 0
    need (d.ts.all (fun t => tags.contains t.1) && [0,8].contains flags && flags1 ≤ 1 &&
      (flags == 8 || flags1 == 1 || (d.ts.lookup 24).isSome)) "expected eager IFUNC image"
    let count ← hashCount b d.ss d.ts
    match hs : readSymbols b d count with
    | .error e => throw e
    | .ok raw =>
      if len : raw.length = count then
        match hv : versions b d.ss d.ts d.strs count with
        | .error e => throw e
        | .ok v =>
          need (raw.indexed.all fun (i,s) => valid src d v i s) "invalid IFUNC symbol"
          let syms := symbolsOf src d v raw
          need (decide (syms.map (fun s => (s.name,s.versionName,s.defined))).Nodup)
            "ambiguous symbol type"
          if hh : checkHashes b d.ss d.ts (raw.map DynSym.name) (publicIndices syms) then
            return ⟨⟨src,d,raw,v,hd,by rw [len]; exact hs,by rw [len]; exact hv,hh⟩,rfl⟩
          else throw "IFUNC hash mismatch"
      else throw "symbol count mismatch"

private def decode (root : Image) (plt : Bool) (count : Nat)
    (t : Option Table) : Except String (List Row) := do
  let b := root.src.bytes
  let some table := t | do
    need (count == 0) "DT_RELACOUNT without RELA"
    return []
  need (count ≤ table.size / 24) "invalid relative prefix"
  (List.range (table.size / 24)).mapM fun i => do
    let off := table.offset + i*24
    let site := number b off 8
    let info := number b (off+8) 8
    let a := number b (off+16) 8
    need (i ≥ count || info == 8) "resolver in DT_RELACOUNT prefix"
    if !plt && info == 8 then return ⟨site,.relative a⟩
    if info == 37 then
      need (root.src.bias + a < 2^64 && access b root.dir.ss a 0) "non-executable IRELATIVE resolver"
      return ⟨site,.irelative a⟩
    let idx := info / 2^32
    let some s := root.raw[idx]? | throw "invalid symbol index"
    need (idx > 0 && s.shndx == 0) "expected imported symbol"
    let kind := info % 2^32
    need ((!plt && kind == 1) || (a == 0 && kind == (if plt then 7 else 6)))
      "unsupported IFUNC relocation"
    return ⟨site,.named (interpret root.src root.dir root.vers idx s) a⟩

def rows (root : Image) : Except String (List Row) := do
  let b := root.src.bytes
  let d := root.dir
  let main ← table b d.ss d.ts 7 8 9 24
  let plt ← match d.ts.lookup 23,d.ts.lookup 2,d.ts.lookup 20 with
    | none,none,none => pure none
    | some a,some n,some 7 => do
      let some off := mapRange d.ss b.size a n | throw "unmapped JMPREL"
      need (n % 24 == 0) "partial PLT entry"
      pure (some (Table.mk a off n))
    | _,_,_ => throw "bad PLT metadata"
  let rs ← decode root false ((d.ts.lookup 0x6ffffff9).getD 0) main
  let jumps ← decode root true 0 plt
  let allRows := rs ++ jumps
  let metadata := [some ⟨d.dyn.vaddr,d.dyn.offset,d.dyn.filesz⟩,some d.strs,main,plt]
  for r in allRows do
    let some off := mapRange d.ss b.size r.site 8 | throw "unmapped IFUNC word"
    need (access b d.ss r.site 1 && metadata.all (away off 8)) "invalid IFUNC word"
  return allRows

private def leaf (o : Image) :=
  o.dir.needed.isEmpty && o.vers.requirements.isEmpty && o.vers.weakRequirements.isEmpty &&
    o.dir.ts.all (fun t => ![2,7,8,9,20,23,0x6ffffff9].contains t.1)

private def group (root : Image) (libs : List Image) :=
  libs.all leaf && decide ((root::libs).map (fun o => o.dir.soname)).Nodup &&
    root.dir.needed == libs.map (fun o => o.dir.soname) &&
    root.vers.requirements.all (fun (n,v) =>
      libs.any fun o => o.dir.soname == n && o.vers.definitions.contains v) &&
    root.vers.weakRequirements.all (fun (n,_) => root.dir.needed.contains n)

def scope (root : Image) (libs : List Image) := (root::libs).flatMap Image.entries

structure Certificate (src : Source) (deps : List Source) (returns : Returns) where
  root : Image
  libs : List Image
  parsed : List Row
  client : root.src = src
  providers : libs.map Image.src = deps
  accepted : group root libs
  decoded : rows root = .ok parsed
  checked : checkRows (scope root libs) src.bias returns root.mem parsed

private def readAll : (xs : List Source) → Except String {os : List Image // os.map Image.src = xs}
  | [] => return ⟨[], rfl⟩
  | b::bs => do
    let ⟨o,h⟩ ← image b
    let ⟨os,hs⟩ ← readAll bs
    return ⟨o::os, by simp [h,hs]⟩

def certify (src : Source) (deps : List Source) (returns : Returns) :
    Except String (Certificate src deps returns) := do
  let ⟨main,hm⟩ ← image src
  let ⟨libs,hl⟩ ← readAll deps
  if hg : group main libs then
    match hr : rows main with
    | .error e => throw e
    | .ok rs =>
      if hc : checkRows (scope main libs) src.bias returns main.mem rs then
        return ⟨main,libs,rs,hm,hl,hg,hr,hc⟩
      else throw "unresolved or overlapping IFUNC word"
  else throw "wrong IFUNC provider scope or version"

variable {src : Source} {deps : List Source} {returns : Returns}

/-- Every candidate's type and address come from one physical dynsym
slot, including when two names differ only in their version. -/
theorem origin (c : Certificate src deps returns) {s : Symbol} {kind : Nat}
    (h : (s,kind) ∈ scope c.root c.libs) :
    ∃ o ∈ c.root::c.libs, ∃ i raw, o.raw[i]? = some raw ∧
      s = interpret o.src o.dir o.vers i raw ∧ kind = raw.info % 16 := by
  obtain ⟨o,ho,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp hs
  cases m : o.raw[i]? with
  | none => simp [m] at hit
  | some raw =>
    simp [m] at hit
    exact ⟨o,ho,i,raw,m,hit.1.symm,hit.2.symm⟩

theorem loaded (c : Certificate src deps returns) {schedule : List Op}
    (pm : schedule.Perm ((c.parsed.map
      (request (scope c.root c.libs) src.bias returns)).map Request.lower)) :
    c.root.dir.needed = c.libs.map (fun o => o.dir.soname) ∧
    (∀ o ∈ c.root::c.libs, DirectorySound o.src.bytes o.dir ∧
      SymbolsSound o.src.bytes o.dir o.raw.length o.raw ∧
      VersionTable.Physical o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length o.vers) ∧
    (∀ r ∈ c.parsed, (schedule.map Op.site).count r.site = 1 ∧
      Effect (scope c.root c.libs) src.bias returns r
        (peek 8 (schedule.foldl (step [] 0) c.root.mem) r.site)) ∧
    (∀ p, (∀ r ∈ c.parsed, p < r.site ∨ r.site + 8 ≤ p) →
      schedule.foldl (step [] 0) c.root.mem p = c.root.mem p) := by
  have h := c.accepted
  simp only [group,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1.2,?_,effects c.checked pm⟩
  intro o _
  have hd := readDir_sound o.directory
  exact ⟨hd,readSymbols_sound o.symbols,versions_physical hd.loads o.versionsRead⟩

end Relr.Dynamic.Ifunc
