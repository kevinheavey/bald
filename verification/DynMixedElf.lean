import IndexedList
import DynMixed

/-! A mixed x86-64 startup certificate. All three requests share one
provider and one version namespace. The resolver and implementation
use the short instruction sequences checked below. -/
namespace Relr.Dynamic.Mixed
open Mapping Elf Store

structure Image where
  src : Source
  dir : DynDir
  raw : List DynSym
  ver : Versions
  directory : src.header src.pathName = .ok dir
  symbols : readSymbols src.bytes dir raw.length = .ok raw
  versionsRead : versions src.bytes dir.ss dir.ts dir.strs raw.length = .ok ver
  hashes : checkHashes src.bytes dir.ss dir.ts (raw.map DynSym.name)
    (publicIndices (symbolsOf src dir ver raw))

def image (src : Source) : Except String Image := do
  let b := src.bytes
  need (src.machine == 62) "not x86-64"
  match hd : src.header src.pathName with
  | .error e => throw e
  | .ok d =>
    let n ← hashCount b d.ss d.ts
    match hs : readSymbols b d n with
    | .error e => throw e
    | .ok raw =>
      if len : raw.length = n then
        match hv : versions b d.ss d.ts d.strs n with
        | .error e => throw e
        | .ok v =>
          if hh : checkHashes b d.ss d.ts (raw.map DynSym.name)
              (publicIndices (symbolsOf src d v raw)) then
            return ⟨src,d,raw,v,hd,by rw [len]; exact hs,by rw [len]; exact hv,hh⟩
          else throw "incomplete mixed hash tables"
      else throw "symbol count mismatch"

def Image.entries (o : Image) :=
  (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filterMap fun i =>
    o.raw[i]?.map fun s => (interpret o.src o.dir o.ver i s,s.info % 16)

/-- Derive the size field from the same table as readSymbols. -/
def Image.off (o : Image) :=
  ((o.dir.ts.lookup 6).bind fun a =>
    mapRange o.dir.ss o.src.bytes.size a (o.raw.length*24)).getD 0

def Image.size (o : Image) (i : Nat) := number o.src.bytes (o.off + i*24 + 16) 8

theorem size_physical (o : Image) :
    ∃ a off, o.dir.ts.lookup 6 = some a ∧
      mapRange o.dir.ss o.src.bytes.size a (o.raw.length*24) = some off ∧
      ∀ i < o.raw.length, ∃ s, o.raw[i]? = some s ∧
        s.value = number o.src.bytes (off+i*24+8) 8 ∧
        o.size i = number o.src.bytes (off+i*24+16) 8 := by
  obtain ⟨a,p,ha,hp,_,rows⟩ := (readSymbols_sound o.symbols).rows
  refine ⟨a,p,ha,hp,?_⟩
  intro i hi
  obtain ⟨s,h,fields⟩ := rows i hi
  exact ⟨s,h,fields.2.2.2.2.2,by simp [Image.size,Image.off,ha,hp]⟩

theorem evidence (o : Image) :
    HeaderSound o.src o.src.pathName o.dir ∧ SymbolsSound o.src.bytes o.dir o.raw.length o.raw ∧
    VersionTable.Physical o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length o.ver ∧
    HashIndex.Extent o.src.bytes o.dir.ss o.dir.ts o.raw.length := by
  have hd := header_sound o.directory
  obtain ⟨ts,h,_⟩ := (hashes_exact o.hashes).2
  rw [List.length_map] at h
  exact ⟨hd,readSymbols_sound o.symbols,versions_physical hd.loads o.versionsRead,HashIndex.count_exact h⟩

private def permit (o : Image) (a size bit : Nat) : Bool :=
  o.dir.ss.indexed.any fun (i,s) => s.kind == 1 && s.vaddr ≤ a && a+size ≤ s.vaddr+s.memsz &&
    (number o.src.bytes (number o.src.bytes 32 8+i*56+4) 4).testBit bit

private def mapped (o : Image) (a n : Nat) : Except String Nat := do
  let some off := mapRange o.dir.ss o.src.bytes.size a n | throw "unmapped mixed record"
  return off

structure Import where
  site : Nat
  ref : Symbol
  index : Nat
  source : DynSym
  providerIndex : Nat

private def entry (e d : Image) (p typ info kind : Nat) : Except String Import := do
  let u := number e.src.bytes
  let site := u p 8
  let i := u (p+12) 4
  need (u (p+8) 4 == typ && u (p+16) 8 == 0 && permit e site 8 1) "invalid mixed relocation"
  let some s := e.raw[i]? | throw "bad request index"
  let r := interpret e.src e.dir e.ver i s
  need (s.info == info && s.visibility == 0 && !r.hiddenVersion &&
    (if typ == 5 then s.shndx > 0 && site == s.value else s.shndx == 0 && s.value == 0) &&
    r.versionName.isSome && !r.bindLocal) "wrong mixed reference"
  let some winner := search false (d.entries.map Prod.fst) r | throw "mixed lookup failed"
  let [k] := (List.range d.raw.length).filter fun j =>
    (symbolsOf d.src d.dir d.ver d.raw)[j]? == some winner
    | throw "nonunique selected definition"
  let some provider := d.raw[k]? | throw "invalid definition index"
  need (provider.info == kind && provider.shndx > 0 && provider.shndx < 0xff00 &&
    winner.versionName == r.versionName && winner.visibility == 0) "definition kind or version"
  return ⟨site,r,i,provider,k⟩

private def hook (o : Image) (tag size : Nat) : Except String Nat := do
  let some addr := o.dir.ts.lookup tag | throw "missing array"
  need (o.dir.ts.lookup size == some 8) "expected single callback"
  let off ← mapped o addr 8
  let target := number o.src.bytes off 8
  need (permit o target 1 0) "nonexecutable callback"
  return target

structure Run where
  plan : Plan
  init : Nat
  fini : Nat
  bias : Nat
  result : Nat
  returned : Nat
  safe : valid plan

def inspect (exe lib : ByteArray) (bias tp : Nat) : Except String Run := do
  let e ← image ⟨exe,0,some [1]⟩
  let d ← image ⟨lib,bias,none⟩
  let t := e.dir.ts
  let shared := [4,5,6,10,11,0x6ffffef5,0x6ffffff0]
  need (number exe 16 2 == 2 && number lib 16 2 == 3 && bias > 0 && bias % 4096 == 0 &&
    tp % 8 == 0 && e.dir.needed == [d.dir.soname] && d.dir.needed.isEmpty &&
    d.dir.ts.all (fun row => (shared ++ [14,0x6ffffffc,0x6ffffffd]).contains row.1) &&
    t.all (fun row => (shared ++ [1,2,3,7,8,9,20,21,23,25,26,27,28,0x6ffffffe,0x6fffffff]).contains row.1))
    "expected executable with one leaf provider"
  need (e.ver.requirements.all (fun (n,v) => n == d.dir.soname && d.ver.definitions.contains v) &&
    e.ver.weakRequirements.isEmpty) "unsatisfied mixed version"
  let some main ← table exe e.dir.ss t 7 8 9 24 | throw "missing RELA"
  let some j := t.lookup 23 | throw "missing PLT"
  let some got := t.lookup 3 | throw "missing GOT"
  need (main.size == 48 && t.lookup 2 == some 24 && t.lookup 20 == some 7) "wrong RELA extent"
  let plt ← mapped e j 24
  let first := number exe (main.offset+8) 4 == 5
  let cp ← entry e d (main.offset + if first then 0 else 24) 5 17 17
  let tls ← entry e d (main.offset + if first then 24 else 0) 18 22 22
  let jump ← entry e d plt 7 18 26
  let cap := e.size cp.index
  let supplied := d.size cp.providerIndex
  need (jump.site == got+24 && cap == 16 && supplied == cap && permit e cp.site cap 1 &&
    e.dir.ss.any (fun s => s.kind == 1 && s.vaddr+s.filesz ≤ cp.site && cp.site+cap ≤ s.vaddr+s.memsz))
    "wrong copy reservation or jump slot"
  let _ ← mapped d cp.source.value supplied
  let [(i,seg)] := d.dir.ss.indexed.filter (fun x => x.2.kind == 7) | throw "missing PT_TLS"
  need (seg.memsz == 8 && seg.filesz == 8 && tls.source.value == 0 && d.size tls.providerIndex == 8 &&
    number lib (number lib 32 8+i*56+48) 8 == 8 && (← mapped d seg.vaddr 8) == seg.offset)
    "wrong TLS template"
  let init ← hook e 25 27
  let fini ← hook e 26 28
  let a := jump.source.value
  let off ← mapped d a 28
  need (permit d a 28 0 && number lib off 8 == 0xc300000001058d48 &&
    number lib (off+8) 7 == 0xfffffff9158d48 &&
    number lib (off+15) 3 == 0x0d8d48 && a+22+number lib (off+18) 4 == 2^32 &&
    number lib (off+22) 1 == 0xb8 && number lib (off+27) 1 == 0xc3 &&
    bias+a+28 ≤ 2^64) "unexpected IFUNC code"
  let slotOff ← mapped e jump.site 8
  let tramp := number exe slotOff 8
  need (tramp ≥ 6 && permit e (tramp-6) 16 0) "nonexecutable PLT"
  let stub ← mapped e (tramp-6) 16
  let u := number exe
  need (u stub 2 == 0x25ff && tramp + u (stub+2) 4 == jump.site &&
    u (stub+6) 5 == 0x68 && u (stub+11) 1 == 0xe9) "wrong lazy PLT target or ordinal"
  let p : Plan := ⟨memory e.src e.dir,memory d.src d.dir,cp.site,cp.source.value,cap,supplied,
    tls.site,⟨tp,1,8,Tls.template lib seg⟩,tls.source.value,jump.site,d.entries,jump.ref,bias+a⟩
  if safe : valid p then
    return ⟨p,init,fini,bias,number lib (off+23) 4,bias+a+8,safe⟩
  else throw "overlap, invalid TLS placement or missing IFUNC"

end Relr.Dynamic.Mixed
