import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamicProofs

/-! A direct displacement needs no runtime write. A local pointer needs
one bias adjustment regardless of the order of the loader's writes. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Elf

variable {j : Job} {b : ByteArray} {m : Map}

theorem localLoaded {g : Lazy.Group (j.root b) j.libraries policy []}
    (ok : LocalFields j m b g.main) {r : Direct} (mem : r ∈ j.direct)
    (calls : List Request) (bias : Nat) :
    let here := addr m r.source+r.offset
    let raw := peek 4 (g.after g.main calls).mem here
    (LinkLayout.Form.signed.extend raw + (bias : Int) + here) % LinkLayout.modulus =
      ((bias : Int) + ↑(addr m r.label+r.value) + r.addend) % LinkLayout.modulus := by
  have field : r.field m ∈ j.fields m := List.mem_map_of_mem mem
  have verified := LinkLayout.loaded_ok ok.1 field
  obtain ⟨mapped,away⟩ := ok.2 _ field
  have valid := (((Lazy.group_sound g).2.2 g.main (rootInScope g)).2.2.2.2 calls).1
  have root : g.main.src.bytes = b := by rw [g.rootRead]; rfl
  have layout := (header_sound g.main.directoryRead).loads
  rw [root] at layout
  have eq : Relr.Store.read (g.after g.main calls).mem (r.field m).file (r.field m).width =
      Relr.Store.read (bytes b) (r.field m).file (r.field m).width := by
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    have byte := (Relr.Mapping.loaded_range layout mapped (bytes b) i lt).2
    rw [valid.outside]
    · simp [Dso.mem,memory,root,byte]
    · intro q hq
      have h := away q hq
      omega
  unfold LinkLayout.loaded at verified
  dsimp only at verified
  rw [← eq] at verified
  cases br : r.branch <;>
    simp only [Direct.field,br,LinkLayout.Field.width,LinkLayout.Field.base,
      LinkLayout.Kind.form,LinkLayout.Form.width,LinkLayout.Form.decode_signed,
      LinkLayout.modulus,peek,
      Bool.false_eq_true,↓reduceIte] at verified ⊢ <;> omega

theorem directAfter (c : Certificate j b) {r : Direct} (mem : r ∈ j.direct)
    (calls : List Request) (bias : Nat) :
    let m := (plan j).spots
    let here := addr m r.source+r.offset
    let raw := peek 4 (c.group.after c.obj calls).mem here
    (LinkLayout.Form.signed.extend raw + (bias : Int) + here) % LinkLayout.modulus =
      ((bias : Int) + ↑(addr m r.label+r.value) + r.addend) % LinkLayout.modulus :=
  localLoaded (g := c.group) c.fields mem calls bias

theorem localPointer (c : Certificate j b) {p : LocalPointer} (mem : p ∈ j.fixups.locals)
    (calls : List Request) (bias : Nat) :
    let site := addr (plan j).spots p.source+p.offset
    let value := p.value (plan j).spots
    rebaseRequest c.obj site value ∈ c.obj.rs ∧
    peek 8 (c.group.after c.obj calls).mem site = value % 2^64 ∧
    ∀ schedule, List.Perm schedule (c.obj.rs.map Request.lower) →
      (schedule.map Op.site).count site = 1 ∧
      peek 8 (relocate (scopeOf c.group.objects) c.obj.mem c.obj.rs bias schedule) site =
        (bias+value) % 2^64 := by
  have req := c.installed.2.1 p mem
  have valid := (((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.2 calls).1
  have raw := valid.rows _ req
  have root : c.obj.src.bias = 0 := by unfold Certificate.obj; rw [c.group.rootRead]; rfl
  rw [root] at raw
  have ok := List.all_eq_true.mp c.eager _ (inScope c)
  refine ⟨req,?_,fun _ pm => rebaseApplied req ok bias pm⟩
  simpa [rebaseRequest, LocalPointer.site] using rebaseStartup raw

end LinkReference.Dynamic
