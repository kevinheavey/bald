import LinkReferenceDynamicLibcTlsProofs
import LinkReferenceDynamicLibcScope

/-! Thread-relative offsets shared by multiple regular objects. A lazy
link may rewrite PLT slots on every call. Neither the instruction nor
its offset word is one of those slots. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86 LinkLayout

namespace ExecTls
variable {us : List Use} {r s : Indirect}

theorem present (h : Use.indirect r ∈ us) : r ∈ indirect us :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem hasSlot (h : Use.indirect r ∈ us) : r.anchor ∈ slots us :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem (present h))

theorem sharing (m : Map) (hr : Use.indirect r ∈ us) (hs : Use.indirect s ∈ us) :
    slot us m r.anchor = slot us m s.anchor ↔ r.anchor = s.anchor := by
  unfold slot
  have a := List.idxOf_lt_length_iff.mpr (hasSlot hr)
  have d := List.idxOf_lt_length_iff.mpr (hasSlot hs)
  constructor
  · intro same
    have idx : (slots us).idxOf r.anchor = (slots us).idxOf s.anchor := by omega
    have atR := (List.getElem?_eq_some_iff.mpr ⟨a,List.getElem_idxOf a⟩)
    rw [idx,List.getElem?_eq_getElem d,List.getElem_idxOf d] at atR
    exact (Option.some.inj atR).symm
  · intro same; rw [same]

/-- The executable TLS templates use signed displacements and wide words.
Every field has a unique extension independent of the expected target. -/
theorem decode_field {m tp f} (h : f ∈ fields us m tp) (raw : Nat) :
    f.kind.form.decode (f.kind.form.negative f.expression) raw = f.kind.form.extend raw := by
  rcases List.mem_append.mp h with use | slot
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp use
    cases u with
    | direct r => cases w : r.wide <;> simp [Use.field,Direct.field,w,Kind.form]
    | indirect r => simp [Use.field,Indirect.field,Kind.form]
    | moduleDescriptor | moduleBase => simp [Use.field,Kind.form]
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp slot
    simp [slotField,Kind.form]

end ExecTls

namespace Libc
variable {x : Image} {b : ByteArray} {scope : List Relr.Dynamic.Symbol}

theorem preserved (c : Certificate x b) (ok : Lazy.ready policy scope c.obj)
    (calls : List Relr.Dynamic.Request) {p n : Nat} (h : ExecTls.Protected c.obj b.size p n) :
    Relr.Store.read (afterCalls c.obj scope calls).mem p n =
      Relr.Store.read (bytes b) p n := by
  have src : c.obj.src.bytes = b := by rw [c.source]; rfl
  have layout := (header_sound c.obj.directoryRead).loads
  rw [src] at layout
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have byte := (Relr.Mapping.loaded_range layout h.1 (bytes b) i lt).2
  rw [afterCalls,(Lazy.history ok calls).outside]
  · simp [Dso.mem,memory,src,byte]
  · intro q hq
    have away := h.2 q hq
    omega

/-- Both a signed instruction immediate and a wide literal are
unchanged by runtime relocation and every subsequent PLT update. -/
theorem executableLocal (c : Certificate x b) {r : ExecTls.Direct}
    (input : ExecTls.Use.direct r ∈ x.tls)
    (ok : Lazy.ready policy scope c.obj) (calls : List Relr.Dynamic.Request) (tp : Nat) :
    let m := x.layout.spots
    let f := r.field m (threadPointer x.layout)
    let raw := peek f.width (afterCalls c.obj scope calls).mem f.file
    (f.kind.form.extend raw + tp) % modulus =
      ((tp : Int) + r.anchor.address m + r.addend - threadPointer x.layout) % modulus := by
  intro m f raw
  have fam : f ∈ ExecTls.fields x.tls m (threadPointer x.layout) :=
    List.mem_append_left _ (List.mem_map_of_mem input)
  obtain ⟨mem,away⟩ := c.tls.1 f fam
  have zero : f.base = 0 := by cases w : r.wide <;> simp [f,ExecTls.Direct.field,w,Field.base]
  have eq := internal c mem
  unfold LinkLayout.loaded at eq
  dsimp only [Image.physical] at eq
  rw [ExecTls.decode_field fam,zero,Int.add_zero,← preserved c ok calls away] at eq
  change f.kind.form.extend raw % modulus = _ at eq
  have target : f.target = r.anchor.address m := rfl
  have addend : f.addend = signed64 (r.addend-threadPointer x.layout) := rfl
  rw [target,addend] at eq
  unfold signed64 modulus at *
  split at eq <;> omega

/-- Follow the original register operand in memory at an arbitrary
bias. The signed PC displacement selects the immutable GOT word.
Adding the current TP to that word yields the executable's TLS address. -/
theorem executableInitial (c : Certificate x b) {r : ExecTls.Indirect}
    (input : ExecTls.Use.indirect r ∈ x.tls) (ok : Lazy.ready policy scope c.obj)
    (calls : List Relr.Dynamic.Request) (bias tp : Nat) :
    let m := x.layout.spots
    let p := addr m ".text"+r.offset
    let mem := (afterCalls c.obj scope calls).mem
    let dest := ExecTls.slot x.tls m r.anchor
    Relr.Store.read mem (p-3) 3 = r.opcode ∧
    rip (bias+(p+4)) (peek 4 mem p) = bias+dest ∧
    ((peek 8 mem dest : Int) + tp) % modulus =
      ((tp : Int) + r.anchor.address m - threadPointer x.layout) % modulus := by
  intro m p mem dest
  obtain ⟨opcode,pre,reach,disp⟩ := c.tls.2.1 r (ExecTls.present input)
  let f := ExecTls.slotField x.tls m (threadPointer x.layout) r.anchor
  have fam : f ∈ ExecTls.fields x.tls m (threadPointer x.layout) :=
    List.mem_append_right _ (List.mem_map_of_mem (ExecTls.hasSlot input))
  obtain ⟨stored,away⟩ := c.tls.1 f fam
  have ins : r.field x.tls m ∈ ExecTls.fields x.tls m (threadPointer x.layout) :=
    List.mem_append_left _ (List.mem_map_of_mem input)
  have word : peek 4 mem p = number b p 4 :=
    congrArg Relr.value (preserved c ok calls (c.tls.1 _ ins).2)
  refine ⟨(preserved c ok calls pre).trans opcode,?_,?_⟩
  · rw [word,disp]
    exact displacement reach bias
  have raw : peek 8 mem dest = number b dest 8 :=
    congrArg Relr.value (preserved c ok calls away)
  rw [raw]
  have eq := internal c stored
  change ((number b dest 8 : Int) + 0) % modulus =
    ((r.anchor.address m : Int) + -(threadPointer x.layout : Int)) % modulus at eq
  unfold modulus at *
  omega

end Libc
end LinkReference.Dynamic
