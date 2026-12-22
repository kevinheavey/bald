import LinkReferenceDynamicRuntimeHandlers
import LinkReferenceDynamicRuntimeAbiProofs

/-! Instantiate the ABI bindings with actual loader values. The local
class graph has the same names and offsets in each image. Interposable
edges retain the dynamic name on which the resolver acts. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call Record)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {m : File}
  {bias : Nat} {resolve : Import → Nat} {lookup : Name → Nat}

structure Resolution (s : Scan x b) (m : File) (bias : Nat)
    (resolve : Import → Nat) (lookup : Name → Nat) : Prop
    extends Bindings s m bias resolve where
  vtable : ∀ {i p d}, Imported s.obj i (Vtable d) →
    Record.mk p 1 i 16 false ∈ s.rows → peek 8 m p = resolve (Vtable d) + 16
  weak : ∀ {e p}, e ∈ s.obj.raw.indexed → Record.mk p 1 e.1 0 false ∈ s.rows →
    e.2.info = 0x21 → e.2.shndx ≠ 0 → peek 8 m p = lookup e.2.name

def chosen (bias : Nat) (lookup : Name → Nat) (v : Nat) (key : Option Name) :=
  (key.map lookup).getD (bias+v)

theorem classPointer (bind : Resolution s m bias resolve lookup) {p v : Nat} {name : Name}
    (known : Known s.obj name v) (ptr : (pointers s.obj s.rows).relative p v) :
    let key := weakName s.obj s.rows p
    (key = none ∨ key = some name) ∧ peek 8 m p = chosen bias lookup v key := by
  rcases ptr with ⟨direct,row⟩ | ⟨e,live,value,info,lo,_,_,_,_,abi,key,row⟩
  · exact ⟨.inl direct,by simp only [chosen,direct,bind.relative row,Option.map_none,Option.getD_none]⟩
  have member : e.2 ∈ s.obj.raw := by
    obtain ⟨lt,eq⟩ := List.mem_indexed (i := e.1) (a := e.2) live
    rw [eq]; exact List.getElem_mem lt
  have same := (known e.2 member).2 value (by omega) info abi
  exact ⟨.inr (key.trans (congrArg some same)),by
    rw [key,bind.weak live row info (by omega)]; rfl⟩

def memoryPointers (s : Scan x b) (m : File) (bias : Nat) (lookup : Name → Nat) : Rtti.Pointers where
  relative p v := peek 8 m p = chosen bias lookup v (weakName s.obj s.rows p)
  absolute p i a := Record.mk p 1 i a false ∈ s.rows
  constant p v := peek 8 m p = v

theorem loadedClass (u : Schedule s) (history : List Call)
    (bind : Resolution s (u.mem history) bias resolve lookup) {ds : Classes s} {d : Rtti.Entry}
    (live : d ∈ ds.nodes) :
    let m := u.mem history
    let name := d.name.drop 4 ++ [0]
    peek 8 m d.address = resolve (Vtable d)+16 ∧
    peek 8 m (d.address+8) = chosen bias lookup d.text (weakName s.obj s.rows (d.address+8)) ∧
    read m d.text name.length = name ∧ d.Bases ds.nodes (memoryPointers s m bias lookup) := by
  obtain ⟨_,_,_,known,stable,_,text,_,imp,abs,ptr,_,flags,bases⟩ := ds.valid d live
  have constant {p v : Nat} (ok : (pointers s.obj s.rows).constant p v) :
      peek 8 (u.mem history) p = v :=
    (congrArg Relr.value (preserved u history ok.1.2.2 (Nat.le_refl _) (Nat.le_refl _))).trans ok.2
  refine ⟨bind.vtable imp abs,(classPointer bind known ptr).2,
    (preserved u history stable.2.2 (Nat.le_refl _) (Nat.le_refl _)).trans text,?_,?_⟩
  · exact fun h => ⟨constant (flags h).1,(flags h).2⟩
  · intro e member
    obtain ⟨⟨base,hit,name,slot⟩,layout⟩ := bases e member
    have defn := (ds.valid base hit).2.2.1
    refine ⟨⟨base,hit,name,(classPointer bind defn slot).2⟩,?_⟩
    split at layout <;> rename_i form
    · rw [ite_eq_left form]; exact layout
    · rw [ite_eq_right form]; exact ⟨constant layout.1,layout.2⟩

theorem sameClasses (p : Agreement x b) {d : Rtti.Entry} (live : d ∈ p.referenceTypes.nodes) :
    ∃ e ∈ p.otherTypes.nodes, shape e = shape d ∧
      linkage p.right.obj p.right.rows e = linkage p.left.obj p.left.rows d := by
  obtain ⟨i,atIndex⟩ := List.getElem?_of_mem live
  have eq := congrArg (fun vs => vs[i]?) (p.otherTypes.same.trans p.referenceTypes.same.symm)
  have names := congrArg (fun vs => vs[i]?) p.bindings.symm
  cases other : p.otherTypes.nodes[i]? with
  | none => simp [List.getElem?_map,atIndex,other] at eq
  | some e =>
    simp [List.getElem?_map,atIndex,other] at eq names
    exact ⟨e,List.mem_of_getElem? other,eq,names⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
