import ShortImageProofs
import DriverStaticProtection

/-! Stream 126. Relate the startup bounds and the low half of each
ELF64 r_info in the opened file to the applied condition. -/
namespace SystemLink.Meaning.DriverStartupApplied
open Case

variable {c : Case} {b : ByteArray} {first stop : Nat}

private theorem reader {f : File} (opened : File.open b (some (first,stop)) = .ok f) :
    f.view.machine = .x86 ∧ Short.Started b first stop f.view := by
  unfold File.open at opened
  split at opened
  case h_2 => cases opened
  rename_i v read
  cases opened
  obtain ⟨r,s⟩ := Short.view_reads read
  exact ⟨r.machine,s⟩

/-- No mapping or symbol lookup is required for coincident endpoints. -/
theorem empty (range : c.places.startup = some (first,first))
    (opened : File.open b c.places.startup = .ok c.file) : c.applied = true := by
  rw [range] at opened
  have rows : c.view.entries = [] := (reader opened).2.entries.resolve_right (fun h => h.1 rfl) |>.2
  simp [applied,range,rows]

/-- Read the type even for records the reader will discard. -/
def Types (b : ByteArray) (v : View) (first stop code : Nat) : Prop :=
  ∀ off, Relr.Mapping.mapRange v.segments b.size first (stop-first) = some off →
    ∀ i < (stop-first)/24, Short.num b (off+24*i+8) 8 % 2^32 = code

private theorem full {α β : Type} (f : α → Option β) (p : β → Prop) (xs : List α) :
    ((xs.filterMap f).length = xs.length ∧ ∀ y ∈ xs.filterMap f, p y) ↔
      ∀ x ∈ xs, ∃ y, f x = some y ∧ p y := by
  rw [List.filterMap_length_eq_length]
  constructor
  · rintro ⟨kept,each⟩ x mem
    obtain ⟨y,eq⟩ := Option.isSome_iff_exists.mp (kept x mem)
    exact ⟨y,eq,each y (List.mem_filterMap.mpr ⟨x,mem,eq⟩)⟩
  · intro all
    constructor
    · intro x mem
      obtain ⟨y,eq,_⟩ := all x mem
      exact Option.isSome_iff_exists.mpr ⟨y,eq⟩
    · intro y mem
      obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp mem
      obtain ⟨z,hz,ok⟩ := all x hx
      cases eq.symm.trans hz
      exact ok

private theorem indirect (n : Nat) : Machine.x86.request n = some .indirect ↔ n = 37 := by
  constructor
  · unfold Machine.request
    split
    · simp
    · intro found
      have hit := List.find?_some found
      exact (beq_iff_eq.mp hit).symm
  · rintro rfl
    decide

/-- All-zero types disappear entirely. Otherwise a single skipped record
prevents the decoded count from accounting for the whole byte range. -/
theorem records (opened : File.open b (some (first,stop)) = .ok c.file) :
    (c.view.entries = [] ↔ Types b c.view first stop 0) ∧
    ((stop = first + 24 * c.view.entries.length ∧
      ∀ e ∈ c.view.entries, c.view.machine.request e.code = some .indirect) ↔
      Types b c.view first stop 37) := by
  obtain ⟨arch,s⟩ := reader opened
  unfold view
  rw [arch]
  obtain ⟨le,whole⟩ := s.whole
  rcases s.entries with ⟨rfl,nil⟩ | ⟨_,off,mapped,rows⟩
  · simp [nil,Types]
  have width : stop = first + 24 * c.file.view.entries.length ↔
      c.file.view.entries.length = (List.range ((stop-first)/24)).length := by
    rw [List.length_range]
    omega
  rw [width,rows,full,List.filterMap_eq_nil_iff]
  simp only [Types,mapped,Option.some.injEq,forall_eq',List.mem_range,indirect]
  constructor
  · simp
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    split
    · rename_i zero
      simp [beq_iff_eq.mp zero]
    · simp

/-- Exact condition for a nonempty range in a fixed executable with no
interpreter. A nonempty byte range need not produce a nonempty entry list. -/
theorem nonempty_iff (range : c.places.startup = some (first,stop)) (ne : first ≠ stop)
    (opened : File.open b c.places.startup = .ok c.file)
    (exec : c.options.kind = .exec) (fixed : c.view.kind = 2) (bare : c.view.interp = none) :
    c.applied = true ↔
      (c.places.edge["__rela_iplt_start"]? = some first ∧
       c.places.edge["__rela_iplt_end"]? = some stop) ∧
      (Types b c.view first stop 0 ∨ Types b c.view first stop 37) := by
  rw [range] at opened
  obtain ⟨nil,all⟩ := records (c := c) opened
  have le := (reader opened).2.whole.1
  have width : stop-first = 24*c.view.entries.length ↔ stop = first + 24*c.view.entries.length := by omega
  rw [← nil,← all]
  simp [applied,range,ne,loaded,shared,exec,fixed,bare,width]

/-- Construct the table evidence used by the protection proof directly
from the bytes. No assumption about the decoded count is needed. -/
theorem table (range : c.places.startup = some (first,stop))
    (opened : File.open b c.places.startup = .ok c.file)
    (lo : c.places.edge["__rela_iplt_start"]? = some first)
    (hi : c.places.edge["__rela_iplt_end"]? = some stop)
    (rows : Types b c.view first stop 37) :
    DriverStaticProtection.Table c first stop ∧ c.applied = true := by
  rw [range] at opened
  obtain ⟨size,each⟩ := (records (c := c) opened).2.mpr rows
  refine ⟨⟨range,size,fun _ => lo,fun _ => hi⟩,?_⟩
  have width : stop-first = 24*c.view.entries.length := by omega
  simp [applied,range,lo,hi,width]
  exact .inr each

end SystemLink.Meaning.DriverStartupApplied
