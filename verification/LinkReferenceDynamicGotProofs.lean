import LinkReferenceDynamicBinding

/-! The PC-relative displacement names a single GLOB_DAT word for
each referenced dynamic row. Neither PLT startup mode nor subsequent
lazy demands change that address. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

namespace Fixups

variable {x : Fixups} {a d : Access}

theorem slot (h : a ∈ x.indirect) :
    x.slots[x.slots.idxOf a.sym]? = some a.sym := by
  have mem : a.sym ∈ x.slots := List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  have lt := List.idxOf_lt_length_iff.mpr mem
  exact List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩

/-- Operand kind, destination register and caller identity do not enter
slot selection. Distinct versions with distinct symbol rows stay apart. -/
theorem sharing (m : Map) (ha : a ∈ x.indirect) (hd : d ∈ x.indirect) :
    x.target m a = x.target m d ↔ a.sym = d.sym := by
  unfold target
  constructor
  · intro eq
    have idx : x.slots.idxOf a.sym = x.slots.idxOf d.sym := by omega
    have same := slot ha
    rw [idx,slot hd] at same
    exact (Option.some.inj same).symm
  · intro eq
    rw [eq]

end Fixups

variable {j : Job} {b : ByteArray} {r : Access}

/-- Locate the exact relocation ordinal between ordinary pointer
relocations and the PLT. Each distinct symbol contributes one slot. -/
theorem gotRequest (c : Certificate j b) (h : r ∈ j.fixups.indirect) :
    let site := j.fixups.target (plan j).spots r
    let i := j.pointers.length+j.fixups.slots.idxOf r.sym
    ∃ s, c.obj.symbols[r.sym]? = some s ∧ c.obj.rs[(j.packedRows (plan j).spots).length+i]? = some ⟨site,.glob s⟩ := by
  intro site i
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := c.published
  have found := Fixups.slot h
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have eq := congrArg (fun xs => xs[i]?) rows
  unfold i Fixups.requests at eq
  rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp; exact Nat.lt_of_lt_of_le lt (Nat.le_add_right ..)),
    List.getElem?_append_left (by simpa using lt)] at eq
  simp only [List.getElem?_map,List.getElem?_drop,List.indexed,List.getElem?_indexedFrom,found,
    Option.map_some,Nat.zero_add] at eq
  change c.obj.rs[(j.packedRows (plan j).spots).length+i]?.map some = some (c.obj.symbols[r.sym]?.map fun s =>
    Relr.Dynamic.Request.mk site (.glob s)) at eq
  cases hs : c.obj.symbols[r.sym]? with
  | none => simp [hs] at eq
  | some s => exact ⟨s,rfl,by simpa [hs] using eq⟩

theorem gotAccess (c : Certificate j b) (h : r ∈ j.fixups.indirect)
    (bias : Nat) (calls : List Relr.Dynamic.Request) :
    let p := addr (plan j).spots ".text"+r.offset
    let site := j.fixups.target (plan j).spots r
    r.operand.Intact b p ∧
    rip (bias+(p+r.operand.width)) (number b p 4) = bias+site ∧
    ∃ s v, c.obj.symbols[r.sym]? = some s ∧
      Relr.Dynamic.Request.mk site (.glob s) ∈ c.obj.rs ∧
      Resolved (scopeOf c.group.objects) s v ∧
      peek 8 (c.group.after c.obj calls).mem site = v % 2^64 := by
  intro p site
  obtain ⟨code,fit,field,_⟩ := c.installed.1 r h
  refine ⟨code,?_,?_⟩
  · rw [show number b p 4 = _ from field]
    exact displacement fit bias
  · obtain ⟨s,hs,req⟩ := gotRequest c h
    have mem : Relr.Dynamic.Request.mk site (.glob s) ∈ c.obj.rs :=
      List.mem_iff_getElem?.mpr ⟨_,req⟩
    have valid := (((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.2 calls).1
    obtain ⟨v,win,word⟩ := valid.rows _ mem
    exact ⟨s,v,hs,mem,win,word⟩

end LinkReference.Dynamic
