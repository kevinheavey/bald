import IndexedList
import DynScan

/-! Target-endian data relocations. Discover sections using sh_type,
sh_link and sh_info. Only explicit input layout parameters enter this pass. -/
namespace Relr.Dynamic.Scan
open Elf Wire Portable

structure Section where
  id : Nat
  str : Nat
  kind : Nat
  flags : Nat
  pos : Nat
  len : Nat
  link : Nat
  info : Nat
  align : Nat
  stride : Nat
  deriving Repr

def Section.table (s : Section) : Table := ⟨0,s.pos,s.len⟩
def Section.alloc (s : Section) := s.flags.testBit 1

structure Symbol where
  name : NameBytes
  info : Nat
  visibility : Nat
  shndx : Nat
  value : Nat
  deriving Repr

def Symbol.localName (s : Symbol) := s.info / 16 == 0 || s.visibility == 2

structure UnitFile where
  arch : Arch
  bytes : ByteArray
  data : Section
  syms : List Symbol
  relocs : List Section

def sectionAt (a : Arch) (b : ByteArray) (i : Nat) : Section :=
  let w := (layout a).t.width
  let u := uint b (layout a).t.be
  let p := u (24+2*w) w + i*(16+6*w)
  ⟨i,u p 4,u (p+4) 4,u (p+8) w,u (p+8+2*w) w,u (p+8+3*w) w,u (p+8+4*w) 4,
    u (p+12+4*w) 4,u (p+16+4*w) w,u (p+16+5*w) w⟩

def symbolAt (a : Arch) (b : ByteArray) (syms strs : Section) (i : Nat) :
    Except String Symbol := do
  let p := syms.pos+i*syms.stride
  let w := (layout a).t.width
  let u := uint b (layout a).t.be
  let n ← Dir.nameAt b strs.table (u p 4)
  let q := p + if w == 4 then 12 else 4
  pure ⟨n,u q 1,u (q+1) 1 % 4,u (q+2) 2,u (p+w) w⟩

def parse (a : Arch) (b : ByteArray) : Except String UnitFile := do
  let l := layout a
  let w := l.t.width
  let eh := 40+3*w
  let sh := 16+6*w
  let u := uint b l.t.be
  let count := u (eh-4) 2
  let first := u (24+2*w) w
  need (number b 0 4 == 0x464c457f && u 4 1 == w/4 && u 5 1 == (if l.t.be then 2 else 1) &&
    u 16 2 == 1 && u 18 2 == l.machine && u (eh-6) 2 == sh && first ≥ eh &&
    first+count*sh ≤ b.size && (l.machine != 21 || u (eh-16) 4 % 4 == l.flags % 4))
    "bad ET_REL header"
  let ss := (List.range count).map (sectionAt a b)
  need (ss.all fun s => s.kind == 8 || s.pos+s.len ≤ b.size) "input section bounds"
  let some names := ss[u (eh-2) 2]? | throw "bad name table"
  let [sym] := ss.filter (fun s => s.kind == 2) | throw "nonunique symbol table"
  let some str := ss[sym.link]? | throw "no symbol names"
  need (names.kind == 3 && str.kind == 3 && sym.stride == 8+2*w && sym.len%sym.stride == 0)
    "malformed symtab"
  let symbols ← (List.range (sym.len/sym.stride)).mapM (symbolAt a b sym str)
  let [s] := ss.filter (fun x => x.kind == 1 && x.flags == 3 && x.len != 0)
    | throw "expected one ordinary data contribution"
  let name ← Dir.nameAt b names.table s.str
  need (name == ".data".toUTF8.data.toList.map UInt8.toNat && s.align != 0) "bad data"
  let rs := ss.filter (fun r => r.kind == 4 || r.kind == 9)
  need (rs.all fun r => r.kind == (if l.t.rel then 9 else 4) && r.link == sym.id &&
      r.info == s.id && r.stride == l.step && r.len % r.stride == 0) "unsupported relocation table"
  return ⟨a,b,s,symbols,rs⟩

structure Row where
  pos : Nat
  offset : Nat
  index : Nat
  kind : Nat
  addendPos : Nat
  addend : Int
  deriving Repr

def rowAt (o : UnitFile) (t : Section) (i : Nat) :=
  let l := layout o.arch
  let w := l.t.width
  let u := uint o.bytes l.t.be
  let p := t.pos+i*t.stride
  let offset := u p w
  let info := u (p+w) w
  let ap := if l.t.rel || l.machine == 42 then o.data.pos+offset else p+2*w
  let n := u ap w
  let v := if n ≥ 256^w/2 then Int.ofNat n - Int.ofNat (256^w) else Int.ofNat n
  Row.mk p offset (info/radix l.t) (info%radix l.t) ap v

def rows (o : UnitFile) :=
  o.relocs.flatMap fun t => (List.range (t.len/t.stride)).map (rowAt o t)

theorem source (o : UnitFile) (r : Row) :
    r ∈ rows o ↔ ∃ t ∈ o.relocs, ∃ i < t.len/t.stride, rowAt o t i = r := by
  simp [rows]

theorem physical (o : UnitFile) (t : Section) (i : Nat)
    (within : t.pos+t.len ≤ o.bytes.size) (inside : i < t.len/t.stride)
    (stride : t.stride = (layout o.arch).step) :
    let l := layout o.arch
    let r := rowAt o t i
    r.pos+l.step ≤ o.bytes.size ∧
    let u := uint o.bytes l.t.be
    r.offset = u r.pos l.t.width ∧
    u (r.pos+l.t.width) l.t.width = r.kind + radix l.t * r.index := by
  have pos : 0 < t.stride := by rw [stride]; cases o.arch <;> decide
  have bound := (Nat.le_div_iff_mul_le pos).mp (show i+1 ≤ t.len/t.stride from inside)
  rw [Nat.add_mul,Nat.one_mul] at bound
  refine ⟨?_,rfl,(Nat.mod_add_div _ _).symm⟩
  change t.pos+i*t.stride+(layout o.arch).step ≤ _
  omega

def imports (o : UnitFile) :=
  o.syms.filter (fun s => s.info/16 == 1 && s.shndx == 0 && s.visibility == 0 &&
    ((rows o).any fun r => o.syms[r.index]?.any fun x => x.name == s.name))

def globals (o : UnitFile) :=
  o.syms.filter (fun s => s.info/16 == 1 && s.shndx == o.data.id && s.visibility == 0)

def dynsyms (o : UnitFile) := imports o ++ globals o

def resolve (o : UnitFile) (base : Nat) (s : Symbol) : Except String Backend.Ref := do
  need (s.info / 16 ≤ 1 && [0,1,3].contains (s.info%16)) "unsupported binding"
  if s.localName then
    need (s.shndx == o.data.id && s.value ≤ o.data.len) "local outside contribution"
    return {isGlobal := s.info / 16 != 0, moving := true, value := base+s.value}
  else
    let some (i,_) := (dynsyms o).indexed.find? (fun e => e.2.name == s.name)
      | throw "missing dynamic index"
    need (!s.name.isEmpty && (s.shndx == 0 || s.shndx == o.data.id)) "unexpected target"
    return {isGlobal := true, dynamic := s.shndx == 0, undef := s.shndx == 0, preemptible := s.shndx != 0, interpose := true, index := i+1}

inductive Use where
  | data (s : Backend.Site)
  | got (key : Nat) (s : Backend.Ref)

def classify (o : UnitFile) (base : Nat) (r : Row) : Except String (Option (Hook Use)) := do
  let some sym := o.syms[r.index]? | throw "invalid symbol"
  let width := (layout o.arch).t.width
  need (r.offset + width ≤ o.data.len) "bad offset"
  let ref ← resolve o base sym
  if r.kind == (layout o.arch).t.absolute then
    return some ⟨true,true,0,some (.data {address := base+r.offset, offset := r.offset, kind := r.kind, sym := ref, addend := r.addend, align := o.data.align}),none⟩
  else if r.kind == Mir.gotCode o.arch then
    return some ⟨false,true,0,some (.got r.index ref),none⟩
  else throw "unsupported opcode"

def policy (o : UnitFile) (base : Nat) : Policy Row Use :=
  ⟨!o.data.alloc,false,o.data.alloc,fun r => decide (r.index ≥ o.syms.length),
    (fun r => o.syms[r.index]?.any (fun s => s.shndx == 0)),
    (fun r => o.syms[r.index]?.any (fun s => s.info/16 != 0)), classify o base⟩

def scan (o : UnitFile) (base : Nat) :=
  if Mir.sectionRoute false false false false o.data.alloc == 2 then
    run (policy o base) (rows o).length (rows o)
  else .error "data not allocated"

def dataSites (gs : List (Group Row Use)) := gs.filterMap fun g =>
  match g.step.output with
  | some (.data s) => some s
  | _ => none

def gotUses (gs : List (Group Row Use)) := gs.filterMap fun g =>
  match g.step.output with
  | some (.got k s) => some (k,s)
  | _ => none

theorem scanned {o : UnitFile} {base : Nat} {gs : List (Group Row Use)}
    (ok : scan o base = .ok gs) :
    o.data.alloc ∧ Trace (policy o base) (rows o) gs ∧ flattened gs = rows o := by
  unfold scan at ok
  split at ok
  · rename_i h
    have ha : o.data.alloc := by simpa [Mir.sectionRoute] using h
    exact ⟨ha,trace ok,(partition (trace ok)).1⟩
  · contradiction

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem origin {a : Arch} {b : ByteArray} {o : UnitFile} (ok : parse a b = .ok o) :
    o.arch = a ∧ o.bytes = b ∧ o.data.pos + o.data.len ≤ b.size ∧
    ∀ r ∈ rows o, let l := layout a
      let u := uint b l.t.be
      r.pos+l.step ≤ b.size ∧ r.offset = u r.pos l.t.width ∧
      u (r.pos+l.t.width) l.t.width = r.kind + radix l.t * r.index := by
  have bounds : o.arch = a ∧ o.bytes = b ∧ o.data.pos + o.data.len ≤ b.size ∧
      ∀ s ∈ o.relocs, s.pos+s.len ≤ b.size ∧ s.stride = (layout a).step := by
    unfold parse at ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,within,ok⟩ := Dir.bound ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    split at ok <;> try contradiction
    rename_i d hd
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,right,ok⟩ := Dir.bound ok
    cases ok
    refine ⟨rfl,rfl,?_,?_⟩
    · have mem := List.mem_filter.mp (hd.symm ▸ (show d ∈ [d] from by simp) : d ∈ List.filter _ _)
      have w := List.all_eq_true.mp (passed within) d mem.1
      have k := mem.2
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at w k
      exact w.resolve_left (by omega)
    intro s hs
    have w := List.all_eq_true.mp (passed within) s (List.mem_filter.mp hs).1
    have k := (List.mem_filter.mp hs).2
    have t := List.all_eq_true.mp (passed right) s hs
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at w k t
    exact ⟨w.resolve_left (by omega),t.1.2⟩
  obtain ⟨arch,disk,data,tables⟩ := bounds
  refine ⟨arch,disk,data,?_⟩
  subst a b
  intro r hr
  obtain ⟨t,ht,i,inside,rfl⟩ := (source o r).mp hr
  exact physical _ _ _ (tables _ ht).1 inside (tables _ ht).2

end Relr.Dynamic.Scan
