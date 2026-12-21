import LinkReferenceDynamicCopy

namespace LinkReference.Dynamic.Copies
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Entry)
variable {j : Job} {main : Option Nat} {b : ByteArray} {answer : Ifunc.Returns}
  {i : Nat} {x : CopySlot}

theorem linked (ok : link j main = .ok b) :
    (plan j).Present b ∧ ∃ c, audit j main b = .ok c := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨built made,c,read⟩
  · contradiction

def Certificate.scope (c : Certificate j main b answer) := c.root::c.group.libs
def Certificate.cells (c : Certificate j main b answer) := c.group.batches.flatten

/-- One physical row witnesses the two distinct searches. In particular,
the COPY source is a dependency even when a reverse lookup of that
definition would give the executable's BSS. -/
theorem binding (c : Certificate j main b answer) (row : j.copies[i]? = some x) :
    let site := dest j x
    Reservation c.root site x.size ∧ site%x.align = 0 ∧ x.size > 0 ∧
    Runtime.Record.mk site 5 (j.copyIndex i) 0 false ∈ (Runtime.records c.root).toOption.getD [] ∧
    ∃ d s, Runtime.atIndex c.root (j.copyIndex i) = some d ∧
      d.sym.addr = site ∧ d.sym.name = x.source.name ∧ d.sym.versionName = x.source.version ∧
      d.size = x.size ∧ s ∈ Runtime.entries c.group.libs ∧
      Selected ((Runtime.entries c.group.libs).map Entry.sym) d.sym s.sym ∧
      Selected ((Runtime.entries c.scope).map Entry.sym) s.sym d.sym ∧
      s.sym.owner = x.source.provider ∧ s.size = x.size ∧
      Runtime.Cell.mk site (.copy s.sym.addr x.size x.size) ∈ c.cells := by
  have ix : (i,x) ∈ j.copies.indexed :=
    List.mem_iff_getElem?.mpr ⟨i,by simp [List.indexed,List.getElem?_indexedFrom,row]⟩
  obtain ⟨res,align,pos,physical,d,hd,p,name,ver,_,cap,_,s,hs,src,back,owner,_,_,_,size,_,cell⟩ :=
    c.slots _ ix
  exact ⟨res,align,pos,physical,d,s,by simpa using hd,p,name,ver,cap,hs,
    (selected_iff ..).mp src,(selected_iff ..).mp back,owner,size,cell⟩

/-- For any history of lazy calls the entire copy contains the provider
bytes after relocation, including relocated self-references. -/
theorem loaded (c : Certificate j main b answer) (row : j.copies[i]? = some x) :
    let m := Runtime.mapped c.scope
    ∃ s ∈ Runtime.entries c.group.libs, s.sym.owner = x.source.provider ∧
      s.size = x.size ∧
      ∀ history, Relr.Store.read (Runtime.loaded m c.cells history) (dest j x) x.size =
        Relr.Store.read (Runtime.relocated m c.cells) s.sym.addr x.size := by
  obtain ⟨_,_,_,_,_,s,_,_,_,_,_,hs,_,_,owner,size,cell⟩ := binding c row
  refine ⟨s,hs,owner,size,fun h => ?_⟩
  have effect := Runtime.effect c.group.safe (Runtime.mapped c.scope) h _ cell
  simpa only [Certificate.cells,Runtime.Cell.size,Runtime.content,Nat.min_self] using effect

theorem pointer (c : Certificate j main b answer) (row : j.copies[i]? = some x) :
    ∃ s ∈ Runtime.entries c.group.libs, s.sym.owner = x.source.provider ∧
      ∀ offset value, offset+8 ≤ x.size →
        Runtime.Cell.mk (s.sym.addr+offset) (.data (Runtime.word value)) ∈ c.cells →
        ∀ history, Relr.Store.read (Runtime.loaded (Runtime.mapped c.scope) c.cells history)
          (dest j x+offset) 8 = Runtime.word value := by
  obtain ⟨_,_,_,_,_,s,_,_,_,_,_,hs,_,_,owner,_,cell⟩ := binding c row
  exact ⟨s,hs,owner,fun off v fits h history =>
    Runtime.copied c.group.safe _ history _ _ _ _ cell _ v off h rfl (by simpa)⟩

/-- The encoded PC32 field already addresses the new storage. Both
sides of the displacement gain the same arbitrary executable bias. -/
theorem direct (c : Certificate j main b answer) {r : Direct}
    (input : r ∈ j.direct) (target : r.label = ".bss") (offset : r.value = x.offset)
    (bias : Nat) :
    let here := addr (plan j).spots r.source+r.offset
    (LinkLayout.Form.signed.extend (number b here 4) + (bias : Int) + here) % LinkLayout.modulus =
      ((bias : Int) + ↑(dest j x) + r.addend) % LinkLayout.modulus := by
  let m := (plan j).spots
  have mem : r.field m ∈ j.fields m ++ j.fixups.fields m :=
    List.mem_append_left _ (List.mem_map_of_mem input)
  have h := LinkLayout.loaded_ok c.fields mem
  unfold LinkLayout.loaded at h
  cases br : r.branch <;>
    simp only [m,Direct.field,br,LinkLayout.Field.width,LinkLayout.Field.base,
      LinkLayout.Kind.form,LinkLayout.Form.width,LinkLayout.modulus,number,dest,target,offset,
      Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega

theorem pc32 (c : Certificate j main b answer) (row : j.copies[i]? = some x) :
    ∃ r ∈ j.direct, r.source = ".text" ∧ r.branch = false ∧ ∀ bias : Nat,
      let here := addr (plan j).spots r.source+r.offset
      (LinkLayout.Form.signed.extend (number b here 4) + (bias : Int) + here) % LinkLayout.modulus =
        ((bias : Int) + ↑(dest j x) + r.addend) % LinkLayout.modulus := by
  obtain ⟨r,mem,t,off,text,plain⟩ := c.uses x (List.mem_of_getElem? row)
  exact ⟨r,mem,text,plain,direct c mem t off⟩

end LinkReference.Dynamic.Copies
