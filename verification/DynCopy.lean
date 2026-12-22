import IndexedList
import DynGroup

/-! An x86-64 executable with a COPY slot and one direct leaf DSO.
The COPY lookup excludes the executable. Relocations in the DSO see
the executable first, including those within the copied object itself. -/
namespace Relr.Dynamic.Copy

open Elf Mapping Store

def transfer (dst src : File) (p q size supplied : Nat) :=
  applyWrite dst ⟨p,read src q (min size supplied)⟩

/-- Even a partial final word copies exactly the available prefix.
No assumption that the two symbol sizes are equal or nonzero. -/
theorem transfer_exact (dst src : File) (p q size supplied : Nat) :
    let after := transfer dst src p q size supplied
    (∀ i < size, after (p+i) = if i < supplied then src (q+i) else dst (p+i)) ∧
    (∀ j, j < p ∨ p + size ≤ j → after j = dst j) := by
  constructor
  · intro i hi
    by_cases avail : i < supplied
    · rw [ite_eq_left avail,transfer,changed _ _ _ (by simp; omega),read_at]
      simp [Nat.add_sub_cancel_left]
    · rw [ite_eq_right avail]
      apply unchanged
      simp only [read_length]
      omega
  · intro j hj
    apply unchanged
    simp only [read_length]
    omega

private def fallback := some ("<exe>".toUTF8.data.toList.map UInt8.toNat)

private def copyRegion (exe : ByteArray) (d : DynDir) (site cap : Nat) : Bool :=
  d.ss.indexed.any fun (k,h) => h.kind == 1 && h.vaddr+h.filesz ≤ site &&
    site+cap ≤ h.vaddr+h.memsz && (number exe (number exe 32 8+k*56+4) 4).testBit 1

structure Plan where
  lib : Dso
  exe : ByteArray
  dir : DynDir
  directory : readDirExe exe fallback = .ok dir
  dst : Symbol
  src : Symbol
  capacity : Nat
  supplied : Nat
  got : Nat
  bssRegion : copyRegion exe dir dst.addr capacity

def Plan.initial (p : Plan) := memory ⟨p.exe,0,none⟩ p.dir

def Plan.scope (p : Plan) := p.dst :: p.lib.search

def Plan.loaded (p : Plan) (ops : List Op) :=
  relocate p.scope p.lib.mem p.lib.rs p.lib.src.bias ops

def Plan.result (p : Plan) (ops : List Op) :=
  transfer p.initial (p.loaded ops) p.dst.addr (p.src.addr - p.lib.src.bias) p.capacity p.supplied

structure Bound (p : Plan) : Prop where
  source : search false p.lib.search p.dst = some p.src
  interposed : search false p.scope p.src = some p.dst
  visible : p.src.visibility = 0
  got : Request.mk p.got (.glob p.src) ∈ p.lib.rs
  safe : applies p.scope p.lib.mem p.lib.rs

/-- COPY and the reverse reference use different lookup scopes.
The source bytes already contain the effects of the provider's dynamic
relocations in any accepted order. -/
theorem binding {p : Plan} (ok : Bound p) {ops : List Op}
    (pm : ops.Perm (p.lib.rs.map Request.lower)) :
    Indexed p.lib ∧ Selected p.lib.search p.dst p.src ∧ Selected p.scope p.src p.dst ∧
    peek 8 (p.loaded ops) p.got = p.dst.addr % 2^64 ∧
    (∀ i < p.capacity, p.result ops (p.dst.addr+i) =
      if i < p.supplied then p.loaded ops (p.src.addr-p.lib.src.bias+i)
      else p.initial (p.dst.addr+i)) ∧
    (∀ j, j < p.dst.addr ∨ p.dst.addr+p.capacity ≤ j → p.result ops j = p.initial j) := by
  have src := (selected_iff _ _ _ _).mp ok.source
  have dst := (selected_iff _ _ _ _).mp ok.interposed
  have ext := (selected_visible _ _ _ src).2.2.2.2
  have sel := preempted ok.visible ext dst
  obtain ⟨v,h,word⟩ := ((apply_sound ok.safe p.lib.src.bias pm).1 _ ok.got).2
  have eq := (resolve_iff _ _ _).mpr h
  rw [sel] at eq
  cases eq
  exact ⟨indexed _,src,dst,word,transfer_exact _ _ _ _ _ _⟩

/-- A pointer at the start of the provider object refers to the
executable's storage after the copy. The caller can vary both sizes
and the provider's load bias. -/
theorem self_pointer {p : Plan} (ok : Bound p) {ops : List Op}
    (pm : ops.Perm (p.lib.rs.map Request.lower))
    (site : Request.mk (p.src.addr - p.lib.src.bias) (.absolute p.src 0) ∈ p.lib.rs)
    (cap : 8 ≤ p.capacity) (len : 8 ≤ p.supplied) :
    peek 8 (p.result ops) p.dst.addr = p.dst.addr % 2^64 := by
  obtain ⟨_,src,dst,_,copied,_⟩ := binding ok pm
  have ext := (selected_visible _ _ _ src).2.2.2.2
  have sel := preempted ok.visible ext dst
  obtain ⟨v,h,word⟩ := ((apply_sound ok.safe p.lib.src.bias pm).1 _ site).2
  have eq := (resolve_iff _ _ _).mpr h
  rw [sel] at eq
  cases eq
  have same : peek 8 (p.result ops) p.dst.addr =
      peek 8 (p.loaded ops) (p.src.addr - p.lib.src.bias) := by
    apply congrArg value
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    rw [copied i (by omega),ite_eq_left (by omega)]
  exact same.trans word

/-- The BSS tail of a copy from a smaller provider remains zero,
derived from the actual PT_LOAD extent of the executable. -/
theorem bss_tail (p : Plan) (ops : List Op) {i : Nat} (short : p.supplied ≤ i)
    (inside : i < p.capacity) : p.result ops (p.dst.addr+i) = 0 := by
  have copied := (transfer_exact p.initial (p.loaded ops) p.dst.addr
    (p.src.addr-p.lib.src.bias) p.capacity p.supplied).1 i inside
  rw [ite_eq_right (by omega)] at copied
  obtain ⟨⟨_,s⟩,mem,region⟩ := List.any_eq_true.mp p.bssRegion
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at region
  have mapped := (Mapping.bss (s := s) (p := p.dst.addr+i) (readDirExe_sound p.directory).loads
    (List.snd_mem_of_mem_indexed mem) region.1.1.1 (by omega) (by omega) (bytes p.exe)).2
  change transfer _ _ _ _ _ _ _ = _
  rw [copied]
  simp [Plan.initial,memory,mapped]

private def sizeAt (b : ByteArray) (d : DynDir) (idx : Nat) : Except String Nat := do
  let some addr := d.ts.lookup 6 | throw "missing symbol table"
  let some base := mapRange d.ss b.size addr ((idx+1)*24) | throw "unmapped symbol"
  return number b (base+idx*24+16) 8

private def row (b : ByteArray) (start kind : Nat) (raw : List DynSym) :
    Except String (Nat × Nat × DynSym) := do
  let info := number b (start+8) 8
  need (info % 2^32 == kind && number b (start+16) 8 == 0) "bad relocation type or addend"
  let i := info / 2^32
  let some s := raw[i]? | throw "bad reference"
  return (number b start 8,i,s)

/-- The modeled ET_EXEC subset has one writable BSS copy of a global
object. Its only other relocation is a call through an eager PLT slot. -/
def inspect (exe : ByteArray) (provider : Source) : Except String Plan := do
  let ⟨lib,_⟩ ← readObject provider
  need (provider.library lib.dir) "executable dependency"
  let ⟨d,hd⟩ ← (show Except String {d // readDirExe exe fallback = .ok d} from
    match _h : readDirExe exe fallback with
    | .error e => .error e
    | .ok d => .ok ⟨d,rfl⟩)
  need (d.needed == [lib.dir.soname] && lib.dir.needed.isEmpty &&
    d.soname != lib.dir.soname) "expected a unique leaf"
  need (lib.dir.ss.all fun a => a.kind != 1 ||
    (provider.bias+a.vaddr+a.memsz ≤ 2^64 && d.ss.all fun b => b.kind != 1 ||
      b.vaddr+b.memsz ≤ provider.bias+a.vaddr || provider.bias+a.vaddr+a.memsz ≤ b.vaddr))
    "overlapping loaded objects"
  let ts := d.ts
  let allowed := [1,2,3,4,5,6,7,8,9,10,11,14,20,21,23,24,30,0x6ffffef5,0x6ffffff0,
    0x6ffffffb,0x6ffffffe,0x6fffffff]
  need (ts.all (fun t => allowed.contains t.1) &&
    (ts.lookup 30 == some 8 || ts.lookup 0x6ffffffb == some 1)) "expected eager executable"
  let count ← hashCount exe d.ss ts
  let raw ← readSymbols exe d count
  let ver ← versions exe d.ss ts d.strs count
  need (ver.requirements.all (fun (n,v) => n == lib.dir.soname &&
    lib.vers.definitions.contains v) && ver.weakRequirements.isEmpty) "unsatisfied version"
  let some rela ← table exe d.ss ts 7 8 9 24 | throw "missing COPY"
  need (rela.size == 24) "expected one COPY"
  let (site,i,s) ← row exe rela.offset 5 raw
  need (s.info == 17 && s.visibility == 0 && s.shndx > 0 && s.shndx < 0xff00 &&
    site == s.value && !ver.locals.contains i && !s.name.isEmpty) "bad copy symbol"
  let dst := interpret ⟨exe,0,none⟩ d ver i s
  need (!dst.hiddenVersion && !dst.bindLocal &&
    (ver.entries[i]?.join.all fun v => v.provider == some lib.dir.soname)) "invalid COPY version"
  need (checkHashes exe d.ss ts (raw.map DynSym.name) [i]) "unsearchable copy"
  let cap ← sizeAt exe d i
  let some plt := ts.lookup 23 | throw "missing JMPREL"
  let some po := mapRange d.ss exe.size plt 24 | throw "unmapped PLT"
  need (ts.lookup 2 == some 24 && ts.lookup 20 == some 7 && count == 3) "expected PLT RELA"
  let (jump,j,func) ← row exe po 7 raw
  let call := interpret ⟨exe,0,none⟩ d ver j func
  need (func.info == 18 && func.shndx == 0 && func.visibility == 0 && func.name != s.name &&
    (mapRange d.ss exe.size jump 8).isSome && (resolve lib.search call).isSome) "invalid call"
  let some src := search false lib.search dst | throw "missing copy source"
  let [k] := (List.range lib.raw.length).filter (fun k => lib.symbols[k]? == some src)
    | throw "ambiguous source"
  let some obj := lib.raw[k]? | throw "no source row"
  let len ← sizeAt provider.bytes lib.dir k
  need (obj.info == 17 && obj.shndx > 0 && obj.shndx < 0xff00 &&
    src.versionName == dst.versionName && lib.dir.ss.any fun h => resident obj.value h &&
    obj.value + len ≤ h.vaddr + h.memsz) "bad source object"
  let some got := lib.rs.find? (fun r => match r.expr with
    | .glob ref => ref == src
    | _ => false) | throw "no provider reference"
  if region : copyRegion exe d dst.addr cap then
    return ⟨lib,exe,d,hd,dst,src,cap,len,got.site,region⟩
  else throw "copy destination outside BSS"

def verify (exe : ByteArray) (provider : Source) :
    Except String {p : Plan // inspect exe provider = .ok p ∧ Bound p} := do
  match parsed : inspect exe provider with
  | .error e => throw e
  | .ok p =>
    if ok : search false p.lib.search p.dst = some p.src ∧
        search false p.scope p.src = some p.dst ∧ p.src.visibility = 0 ∧
        (p.lib.rs.any fun r => r.site == p.got && match r.expr with
          | .glob s => s == p.src
          | _ => false) ∧ applies p.scope p.lib.mem p.lib.rs then
      return ⟨p,parsed,ok.1,ok.2.1,ok.2.2.1,by
        obtain ⟨⟨site,e⟩,mem,hit⟩ := List.any_eq_true.mp ok.2.2.2.1
        cases e <;> simp at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact mem,ok.2.2.2.2⟩
    else throw "provider does not bind to the copy"

end Relr.Dynamic.Copy
