import DriverReadPagesBytes
import DriverReadPagesParser
import DriverDataPagesSplit

/-! From serialized ELF64 headers to the loader's view. Non-LOAD rows
are retained until the access and mapping projections select PT_LOAD. -/
namespace DriverReadPages
open Relr Relr.Dynamic.Place SystemLink SystemLink.Meaning
open DriverDataPages DriverStaticProtection

def loads (ss : List Segment) : List Load :=
  (ss.filter (·.kind == 1)).map fun s =>
    ⟨s.addr,s.offset,s.load,s.flags,s.memsz,s.filesz,[]⟩

structure Readback (v : View) (ss : List Segment) : Prop where
  segments : v.segments = ss.map fun s => seg (program s)
  access : v.access = ss.map fun s => (seg (program s),s.flags,s.align)
  physical : v.physical = ss.map fun s => (seg (program s),s.load)

variable {v : View} {ss : List Segment} {b : ByteArray} {startup : Option (Nat × Nat)}
  {f : File} {x : Image} {c : Case}

theorem readback (bytes : Serialized b ss) (small : ss.length < 65536)
    (fit : ∀ s ∈ ss, Fits s) (ok : File.open b startup = .ok f) :
    Readback f.view ss := by
  have table : parsed b = ss.map program := decode bytes small fit
  obtain ⟨segments,access,physical⟩ := opened ok
  rw [table,List.map_map] at segments access physical
  exact ⟨segments,access,physical⟩

theorem Readback.loaded (r : Readback v ss) :
    v.segments.filter (·.kind == 1) = (loads ss).map DriverLoadPages.segment ∧
    v.access.filter (·.1.kind == 1) =
      (ss.filter (·.kind == 1)).map (fun s => (seg (program s),s.flags,s.align)) := by
  rw [r.segments,r.access,List.filter_map,List.filter_map,loads,List.map_map]
  refine ⟨List.map_congr_left ?_,rfl⟩
  intro s m
  have kind : s.kind = 1 := beq_iff_eq.mp (List.mem_filter.mp m).2
  simp [seg,program,DriverLoadPages.segment,kind]

theorem Readback.permissions (r : Readback v ss) : Access v (loads ss) := by
  rw [Access,r.loaded.2,loads,List.map_map,List.map_map]
  apply List.map_congr_left
  intro s m
  have kind : s.kind = 1 := beq_iff_eq.mp (List.mem_filter.mp m).2
  simp [seg,program,DriverLoadPages.segment,kind]

/-- The projection agrees with the one used for the pre-write split.
Neither startup choice nor the presence of other headers changes it. -/
theorem ofWrite (arch : x.machine = .x86) (small : x.layout.segments.size < 65536)
    (fit : ∀ s ∈ x.layout.segments.toList, Fits s)
    (wrote : x.write = .ok b) (ok : File.open b startup = .ok f) :
    Readback f.view x.layout.segments.toList ∧ Access f.view (loadsOf x.layout) := by
  have r := readback (serialized arch (DriverNoUnwindHeader.emitted wrote))
    (by simpa using small) fit ok
  exact ⟨r,r.permissions⟩

theorem protection (bytes : Serialized b ss) (small : ss.length < 65536)
    (fit : ∀ s ∈ ss, Fits s) (ok : File.open b startup = .ok c.file)
    (order : (loads ss).Pairwise before) {rx : Load} (mem : rx ∈ loads ss)
    (flags : rx.flags = 5) :
    (∀ a n, rx.v ≤ a → a+n ≤ rx.v+rx.mem → c.view.allows 5 a n = true) ∧
    (∀ e, Writable c e → e.site+8 ≤ rx.v ∨ rx.v+rx.mem ≤ e.site) ∧
    (∀ e, Writable c e ↔ ∃ l ∈ loads ss, l.flags &&& 2 = 2 ∧
      l.v ≤ e.site ∧ e.site+8 ≤ l.v+l.mem) := by
  have rows : Access c.view (loads ss) := (readback bytes small fit ok).permissions
  obtain ⟨exec,safe⟩ := rx_protected rows mem flags (by
    intro l m ne
    have := extent rx
    have := extent l
    have sep := apart order m mem ne
    unfold before at sep
    omega)
  exact ⟨exec,safe,writable_iff rows⟩

/-- Discharge the view hypothesis of a split directly from successful
reference writing and opening of the very same byte array. -/
theorem split (arch : x.machine = .x86) (small : x.layout.segments.size < 65536)
    (fit : ∀ s ∈ x.layout.segments.toList, Fits s)
    (wrote : x.write = .ok b) (ok : File.open b startup = .ok c.file)
    {base size rx rw caller len provider count field data delta}
    (layout : Split (loadsOf x.layout) base size rx rw caller len provider count field data delta) :
    c.view.allows 5 caller len = true ∧ c.view.allows 5 provider count = true ∧
    c.view.allows 6 data 2 = true ∧
    ∀ e, Writable c e → e.site+8 ≤ rx.v ∨ rx.v+rx.mem ≤ e.site :=
  layout.permissions c (ofWrite arch small fit wrote ok).2

#print axioms readback
#print axioms ofWrite
#print axioms protection
#print axioms split
end DriverReadPages
