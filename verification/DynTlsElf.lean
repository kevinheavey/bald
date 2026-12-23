import IndexedList
import DynTls
import DynHash

/-! A closed profile of eagerly bound GD, IE and TLSDESC references to
ordinary, unversioned global TLS definitions in direct leaf dependencies.
The program uses all three access models for every imported symbol. -/
namespace Relr.Dynamic.Tls
open Elf Mapping

structure Module where
  file : ByteArray
  name : NameBytes
  segment : Segment
  align : Nat
  id : Nat
  delta : Nat
  defs : List DynSym
  deriving DecidableEq

def Module.block (m : Module) (tp : Nat) : Block :=
  ⟨tp,m.id,m.delta,template m.file m.segment⟩

def symbols (b : ByteArray) (d : DynDir) : Except String (List DynSym) := do
  let count ← hashCount b d.ss d.ts
  let syms ← readSymbols b d count
  let ids := syms.indexed.filterMap fun (i,s) => if s.shndx == 0 then none else some i
  need (checkHashes b d.ss d.ts (syms.map DynSym.name) ids) "invalid TLS name index"
  return syms

/-- DT_PLTGOT (3) is among these, since the loader only uses it with relocations for a PLT. -/
private def permitted := [3,4,5,6,10,11,14,30,0x6ffffef5,0x6ffffffb]

def provider (b : ByteArray) (id delta : Nat) : Except String Module := do
  let d ← readDir b
  need (!d.pie && d.ts.all fun t => permitted.contains t.1) "expected leaf TLS module"
  let [(i,s)] := d.ss.indexed.filter (fun x => x.2.kind == 7) | throw "expected one PT_TLS"
  let align := number b (number b 32 8 + i*56 + 48) 8
  need (align > 0 && 2^align.log2 == align &&
    s.vaddr % align == 0 && s.offset % align == 0) "unsupported TLS alignment"
  need (s.filesz ≤ s.memsz && s.memsz ≤ delta && delta < 2^64 && 0 < id && id < 2^64 &&
    mapRange d.ss b.size s.vaddr s.filesz == some s.offset) "invalid PT_TLS image or placement"
  let defs := (← symbols b d).drop 1
  need (decide (defs.map DynSym.name).Nodup && defs.all fun sym =>
    sym.info == 0x16 && sym.visibility == 0 && sym.shndx > 0 && sym.shndx < 0xff00 &&
    sym.value < s.memsz) "invalid TLS definition"
  return ⟨b,d.soname,s,align,id,delta,defs⟩

structure Binding where
  name : NameBytes
  id : Nat
  delta : Nat
  value : Nat
  deriving DecidableEq, Repr

def exports (ms : List Module) : List Binding :=
  ms.flatMap fun m => m.defs.map fun s => ⟨s.name,m.id,m.delta,s.value⟩

def lookup (ms : List Module) (n : NameBytes) :=
  (exports ms).find? fun x => x.name == n

theorem selected {ms : List Module} {n : NameBytes} {x : Binding}
    (h : lookup ms n = some x) :
    x.name = n ∧ (∃ pre post, exports ms = pre ++ x :: post ∧ ∀ e ∈ pre, e.name ≠ n) ∧
      ∃ m ∈ ms, ∃ s ∈ m.defs, s.name = n ∧ m.id = x.id ∧ m.delta = x.delta ∧ s.value = x.value := by
  obtain ⟨eq,pre,post,ord,none⟩ := List.find?_eq_some_iff_append.mp h
  have hit := eq_of_beq eq
  have mem : x ∈ exports ms := by rw [ord]; simp
  obtain ⟨m,hm,hm'⟩ := List.mem_flatMap.mp mem
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm'
  exact ⟨hit,⟨pre,post,ord,by simpa using none⟩,⟨m,hm,s,hs,hit,rfl,rfl,rfl⟩⟩

structure Group where
  site : Nat
  sym : Binding
  addend : Nat
  deriving DecidableEq, Repr

def Group.block (g : Group) (tp : Nat) : Block := ⟨tp,g.sym.id,g.sym.delta,[]⟩

def words (r : Nat) (g : Group) : List Nat :=
  let x := g.block 0
  let d := desc r x g.sym.value g.addend
  [dtpmod x, dtpoff g.sym.value g.addend, tpoff x g.sym.value g.addend, d.1, d.2]

/-- Exactly the five words delivered to a GD pair, IE slot and static
descriptor. Every thread interprets the same words relative to its own TP. -/
theorem group_exact {xs : List Block} {x : Block} (g : Group) (r : Nat)
    (ok : layout xs) (hx : x ∈ xs) (id : x.id = g.sym.id) (delta : x.delta = g.sym.delta)
    (live : dtpoff g.sym.value g.addend < x.init.length) :
    ∃ a b c d e, words r g = [a,b,c,d,e] ∧
      gd xs x.tp a b = some (x.base+b) ∧ ie x.tp c = x.base+b ∧
      runDesc r x.tp (d,e) = some (x.base+b) := by
  have res := addresses ok hx r _ _ live
  refine ⟨dtpmod x, dtpoff g.sym.value g.addend, tpoff x g.sym.value g.addend,
    r,tpoff x g.sym.value g.addend,?_,res⟩
  simp [words,Group.block,dtpmod,tpoff,desc,id,delta]

def row (b : ByteArray) (p site index kind a : Nat) : Bool :=
  number b p 8 == site && number b (p+8) 8 == index * 2^32 + kind && number b (p+16) 8 == a

private def writable (b : ByteArray) (d : DynDir) (site len : Nat) :=
  d.ss.indexed.any fun (i,s) => Mapping.hit site s && site + len ≤ s.vaddr + s.filesz &&
    (number b (number b 32 8 + i*56+4) 4).testBit 1

def coherent (b : ByteArray) (p site idx a : Nat) (ref : DynSym) : Bool :=
  ref.info == 0x16 && ref.shndx == 0 && ref.visibility == 0 &&
          row b p site idx 16 0 && row b (p+24) (site+8) idx 17 a &&
          row b (p+48) (site+16) idx 18 a && row b (p+72) (site+24) idx 36 a

/-- Decode one consecutive group and check all four physical records
refer to the same slot family, version-free symbol and addend. -/
def decodeAt (b : ByteArray) (ss : List DynSym) (ms : List Module) (p idx site a : Nat) : Option Group :=
  match ss[idx]? with
  | none => none
  | some ref =>
    match lookup ms ref.name with
    | none => none
    | some sym =>
      if coherent b p site idx a ref then
        some ⟨site,sym,a⟩
      else none

def decode (b : ByteArray) (ss : List DynSym) (ms : List Module) (p : Nat) : Option Group :=
  decodeAt b ss ms p (number b (p+12) 4) (number b p 8) (number b (p+40) 8)

def Physical (b : ByteArray) (ss : List DynSym) (ms : List Module) (p : Nat) (g : Group) : Prop :=
  ∃ idx ref, ss[idx]? = some ref ∧ ref.info = 0x16 ∧ ref.shndx = 0 ∧ ref.visibility = 0 ∧
    lookup ms ref.name = some g.sym ∧ row b p g.site idx 16 0 ∧
    row b (p+24) (g.site+8) idx 17 g.addend ∧ row b (p+48) (g.site+16) idx 18 g.addend ∧
    row b (p+72) (g.site+24) idx 36 g.addend

theorem decodedAt {idx site a : Nat} {b : ByteArray} {ss : List DynSym} {ms : List Module} {p : Nat} {g : Group}
    (ok : decodeAt b ss ms p idx site a = some g) : Physical b ss ms p g := by
  unfold decodeAt at ok
  cases h : ss[idx]? with
  | none => simp [h] at ok
  | some ref =>
    cases e : lookup ms ref.name with
    | none => simp [h,e] at ok
    | some sym =>
      simp only [h,e] at ok
      by_cases valid : coherent b p site idx a ref
      · rw [ite_eq_left valid] at ok
        cases ok
        unfold coherent at valid
        simp only [Bool.and_eq_true,beq_iff_eq] at valid
        obtain ⟨⟨⟨⟨⟨⟨info,und⟩,vis⟩,a⟩,b'⟩,c⟩,d⟩ := valid
        exact ⟨_,ref,h,info,und,vis,e,a,b',c,d⟩
      · rw [ite_eq_right valid] at ok
        contradiction

theorem decoded {b : ByteArray} {ss : List DynSym} {ms : List Module} {p : Nat} {g : Group}
    (ok : decode b ss ms p = some g) : Physical b ss ms p g :=
  decodedAt ok

structure Checked (b : ByteArray) (ms : List Module) where
  dir : DynDir
  syms : List DynSym
  rela : Table
  gs : List Group
  opened : readDir b = .ok dir
  readSyms : symbols b dir = .ok syms
  source : table b dir.ss dir.ts 7 8 9 24 = .ok (some rela)
  scope : dir.needed = ms.map Module.name
  complete : rela.size = 96 * gs.length
  raw : ∀ i g, gs[i]? = some g → decode b syms ms (rela.offset + 96*i) = some g

theorem checked {b : ByteArray} {ms : List Module} (plan : Checked b ms)
    {i : Nat} {g : Group} (h : plan.gs[i]? = some g) :
    Physical b plan.syms ms (plan.rela.offset + 96*i) g ∧
    ∃ m ∈ ms, ∃ s ∈ m.defs, s.name = g.sym.name ∧ m.id = g.sym.id ∧
      m.delta = g.sym.delta ∧ s.value = g.sym.value := by
  have record := decoded (plan.raw i g h)
  refine ⟨record,?_⟩
  obtain ⟨_,_,_,_,_,_,lookupOk,_⟩ := record
  obtain ⟨name,_,origin⟩ := selected lookupOk
  rw [name]
  exact origin

/-- At any live thread, the five words for each group read from the
physical RELA table address the selected provider's bytes, assuming
the (symbol + addend) offset lies inside every matching module. -/
theorem relocated {b : ByteArray} {ms : List Module} (plan : Checked b ms)
    {i : Nat} {g : Group} (h : plan.gs[i]? = some g)
    {xs : List Block} (ok : layout xs) (tp resolver : Nat)
    (loaded : ∀ m ∈ ms, m.block tp ∈ xs)
    (fit : ∀ m ∈ ms, m.id = g.sym.id →
      dtpoff g.sym.value g.addend < (m.block tp).init.length) :
    Physical b plan.syms ms (plan.rela.offset + 96*i) g ∧
    ∃ m ∈ ms, ∃ s ∈ m.defs, s.name = g.sym.name ∧
      ∃ a off c d e, words resolver g = [a,off,c,d,e] ∧
        off = dtpoff s.value g.addend ∧
        gd xs tp a off = some ((m.block tp).base + off) ∧
        ie tp c = (m.block tp).base + off ∧
        runDesc resolver tp (d,e) = some ((m.block tp).base + off) := by
  obtain ⟨raw,m,hm,s,hs,name,id,delta,value⟩ := checked plan h
  have x := loaded m hm
  have exactWords := addresses ok x resolver g.sym.value g.addend (fit m hm id)
  refine ⟨raw,m,hm,s,hs,name,dtpmod (m.block tp),dtpoff g.sym.value g.addend,
    tpoff (m.block tp) g.sym.value g.addend,resolver,
    tpoff (m.block tp) g.sym.value g.addend,?_,by rw [value],exactWords⟩
  simp [words,Group.block,Module.block,dtpmod,tpoff,desc,id,delta]

private def witness {α : Type} (e : Except String α) :
    Except String {v : α // e = .ok v} :=
  match e with
  | .ok v => .ok ⟨v,rfl⟩
  | .error msg => .error msg

def groups (b : ByteArray) (ms : List Module) : Except String (Checked b ms) := do
  let ⟨d,hDir⟩ ← witness (readDir b)
  let allowed := permitted ++ [1,2,3,7,8,9,20,23]
  need (d.ts.all (fun t => allowed.contains t.1) &&
    d.ts.lookup 30 == some 24 && d.ts.lookup 0x6ffffffb == some 1) "expected static TLS and NOW"
  need (d.needed == ms.map Module.name && decide (d.needed.Nodup) &&
    decide (ms.map Module.id).Nodup) "inconsistent TLS scope or IDs"
  let ⟨syms,hs⟩ ← witness (symbols b d)
  let ⟨some t,ht⟩ ← witness (table b d.ss d.ts 7 8 9 24) | throw "missing TLS RELA"
  need (t.size > 0 && t.size % 96 == 0) "incomplete TLS operation group"
  let some j := d.ts.lookup 23 | throw "missing jump table"
  let some q := mapRange d.ss b.size j 24 | throw "unmapped jump table"
  let k := number b (q+12) 4
  let some fn := syms[k]? | throw "bad PLT symbol"
  need (d.ts.lookup 20 == some 7 && d.ts.lookup 2 == some 24 &&
    fn.name == "__tls_get_addr".toUTF8.data.toList.map UInt8.toNat && fn.shndx == 0 &&
    row b q (number b q 8) k 7 0) "expected __tls_get_addr"
  let mut out := []
  for i in [:t.size / 96] do
    let p := t.offset + 96*i
    let some g := decode b syms ms p | throw "invalid TLS group"
    need (writable b d g.site 40 && g.site + 40 ≤ number b q 8 &&
      out.all (fun other : Group => other.site + 40 ≤ g.site)) "unmapped or overlapping TLS slots"
    out := g :: out
  let gs := out.reverse
  if h : d.needed = ms.map Module.name ∧ t.size = 96 * gs.length ∧
      (List.range gs.length).all (fun i => decode b syms ms (t.offset+96*i) == gs[i]?) then
    return ⟨d,syms,t,gs,hDir,hs,ht,h.1,h.2.1,by
      intro i g hg
      have hi := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).choose
      exact (eq_of_beq (List.all_eq_true.mp h.2.2 i hi)).trans hg⟩
  else throw "inconsistent TLS plan"

end Relr.Dynamic.Tls
