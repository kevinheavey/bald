import LinkReferenceDynamicGotProofs

/-! GOT indirection may survive local binding. Each distinct target
gets a RELATIVE word following all symbolic GLOB_DAT words. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

namespace Fixups
variable {x : Fixups} {a d : FixedAccess}

theorem anchorAt (h : a ∈ x.fixed) :
    x.anchors[x.anchors.idxOf a.anchor]? = some a.anchor := by
  have mem : a.anchor ∈ x.anchors := List.mem_eraseDups.mpr (List.mem_map_of_mem h)
  have lt := List.idxOf_lt_length_iff.mpr mem
  exact List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩

theorem fixedSharing (m : Map) (ha : a ∈ x.fixed) (hd : d ∈ x.fixed) :
    x.fixedTarget m a = x.fixedTarget m d ↔ a.anchor = d.anchor := by
  unfold fixedTarget
  constructor
  · intro same
    have eq : x.anchors.idxOf a.anchor = x.anchors.idxOf d.anchor := by omega
    have hit := anchorAt ha
    rw [eq,anchorAt hd] at hit
    exact (Option.some.inj hit).symm
  · intro same
    rw [same]

theorem separateSlots (m : Map) (a : FixedAccess) {r : Access} (h : r ∈ x.indirect) :
    x.target m r+8 ≤ x.fixedTarget m a := by
  have lt := (List.getElem?_eq_some_iff.mp (slot h)).1
  unfold target fixedTarget
  omega

end Fixups

/-- The operand follows the image's bias. The stored address follows
the same bias independently of any identically named symbol in scope. -/
theorem fixedAccess {j : Job} {b : ByteArray} (c : Certificate j b)
    {r : FixedAccess} (h : r ∈ j.fixups.fixed) (bias : Nat) (history : List Request) :
    let m := (plan j).spots
    let p := addr m ".text"+r.offset
    let site := j.fixups.fixedTarget m r
    let v := r.anchor.address m
    let op := r.operand.opcode
    Relr.Store.read (bytes b) (p-op.length) op.length = op ∧
    rip (bias+(p+4)) (number b p 4) = bias+site ∧
    Request.mk site (.relative v) ∈ c.obj.rs ∧
    peek 8 (c.group.after c.obj history).mem site = v % 2^64 ∧
    ∀ scope, applies scope c.obj.mem c.obj.rs →
      ∀ schedule, List.Perm schedule (c.obj.rs.map Request.lower) →
        peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) site = (bias+v) % 2^64 := by
  intro m p site v op
  obtain ⟨code,fit,field,req⟩ := c.installed.2.2 r h
  have valid := (((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.2 history).1
  have raw := valid.rows _ req
  have root : c.obj.src.bias = 0 := by unfold Certificate.obj; rw [c.group.rootRead]; rfl
  rw [root] at raw
  refine ⟨code,?_,req,?_,fun _ ok _ pm => ((apply_sound ok bias pm).1 _ req).2⟩
  · rw [show number b p 4 = _ from field]
    exact displacement fit bias
  · simpa [Lazy.startup,Value] using raw

end LinkReference.Dynamic
