import IndexedList
import DynScriptPlan
import DynGcElf

namespace Relr.Dynamic.Script

abbrev Shdr := Flow.Input.Section
abbrev Symbol := String × Nat × Option String

def allocated (u : Gc.UnitFile) := u.headers.filter (Gc.allocated u)

def rowAt (b : ByteArray) (r : Row) (x : Shdr) :=
  x.name == Flow.Input.string r.name && x.addr == r.v && x.size == r.data.length &&
    x.kind == (if r.nobits then 8 else 1) &&
    Elf.number b (Elf.number b 40 8+x.idx*64+48) 8 == r.align &&
    (r.nobits || Store.read (Elf.bytes b) x.off x.size == r.data)

def index (ss : List Shdr) : Option String → Option Nat
  | none => some 0xfff1
  | some name => (ss.find? (fun x => x.name == Flow.Input.string name)).map (·.idx)

def symbolAt (u : Gc.UnitFile) (table : Shdr) (sym : Symbol) :=
  let (name,value,owner) := sym
  u.symbols.indexed.any fun (i,s) =>
    s.name == Flow.Input.string name && s.bind == 1 &&
    index (allocated u) owner == some s.shndx &&
    Elf.number u.b (table.off+24*i+8) 8 == value

def acceptsImage (s : State) (u : Gc.UnitFile) (table : Shdr) :=
  let actual := allocated u
  s.rows.length == actual.length &&
    (s.rows.zip actual).all (fun (r,x) => rowAt u.b r x) &&
    s.env.symbols.all (symbolAt u table)

def verify (lld : Bool) (objs : List ByteArray) (src : String) (b : ByteArray) (paths : Origins := #[]) :
    Option (State × Gc.UnitFile × Shdr) := do
  let s ← plan lld objs src paths
  let u ← (Gc.readUnit b 0 false).toOption
  let table ← (Flow.Input.find u.headers ".symtab" 2).toOption
  guard (acceptsImage s u table)
  return (s,u,table)

theorem assigned {u : Gc.UnitFile} {table : Shdr} {sym : Symbol} (ok : symbolAt u table sym) :
    ∃ i s, u.symbols[i]? = some s ∧ s.name = Flow.Input.string sym.1 ∧
      s.bind = 1 ∧ index (allocated u) sym.2.2 = some s.shndx ∧
      Elf.number u.b (table.off+24*i+8) 8 = sym.2.1 := by
  simp only [symbolAt,List.any_eq_true] at ok
  obtain ⟨⟨i,s⟩,mem,h⟩ := ok
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨i,s,List.mem_indexed_iff_getElem?.mp mem,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem payload {b : ByteArray} {r : Row} {x : Shdr} (h : rowAt b r x) :
    x.name = Flow.Input.string r.name ∧ x.addr = r.v ∧ x.size = r.data.length ∧
      x.kind = (if r.nobits then 8 else 1) ∧
      Elf.number b (Elf.number b 40 8+x.idx*64+48) 8 = r.align ∧
      (r.nobits = false → Store.read (Elf.bytes b) x.off x.size = r.data) := by
  simp only [rowAt,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨name,addr⟩,size⟩,kind⟩,alignment⟩,bytes⟩ := h
  exact ⟨name,addr,size,kind,alignment,fun bad => bytes.resolve_left (by simp [bad])⟩

theorem prepared {paths : Origins} {lld : Bool} {objs : List ByteArray} {src : String} {s : State}
    (ok : plan lld objs src paths = some s) :
    s.left = [] ∧ Ordered 0 s.rows s.env.dot ∧
    ∃ cs xs, scriptFor paths objs.length src = some cs ∧ (Merge.inputs objs).toOption = some xs ∧
      walk objs ⟨initial lld (configured cs),xs,[]⟩ (expand lld cs xs) = some s ∧
      (cs.map (describe xs)).Sublist (expand lld cs xs) ∧
      (expand lld cs xs).Perm ((unclaimed cs xs).map (orphan (residual cs (unclaimed cs xs))) ++ cs.map (describe xs)) := by
  unfold plan at ok
  obtain ⟨cs,hc,ok⟩ := bind_ok.mp ok
  obtain ⟨xs,hx,ok⟩ := bind_ok.mp ok
  obtain ⟨t,walked,ok⟩ := bind_ok.mp ok
  obtain ⟨_,empty,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨by simpa using guard_ok empty,ordered (by simp [initial,Ordered,Place.bound]) walked,
    cs,xs,hc,hx,walked,inventory ..⟩

theorem verified {paths : Origins} {lld : Bool} {objs : List ByteArray} {src : String} {b : ByteArray}
    {s : State} {u : Gc.UnitFile} {table : Shdr} (ok : verify lld objs src b paths = some (s,u,table)) :
    plan lld objs src paths = some s ∧ Ordered 0 s.rows s.env.dot ∧
    (Gc.readUnit b 0 false).toOption = some u ∧
    (Flow.Input.find u.headers ".symtab" 2).toOption = some table ∧
    s.rows.length = (allocated u).length ∧
    (∀ p ∈ s.rows.zip (allocated u), rowAt u.b p.1 p.2) ∧
    ∀ sym ∈ s.env.symbols, symbolAt u table sym := by
  unfold verify at ok
  obtain ⟨_,hp,ok⟩ := bind_ok.mp ok
  obtain ⟨_,hu,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ht,ok⟩ := bind_ok.mp ok
  obtain ⟨_,ha,ok⟩ := bind_ok.mp ok
  cases ok
  have facts := guard_ok ha
  simp only [acceptsImage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at facts
  exact ⟨hp,(prepared hp).2.1,hu,ht,facts.1.1,facts.1.2,facts.2⟩

end Relr.Dynamic.Script
