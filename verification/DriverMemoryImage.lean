import DriverBssMemory
import DriverStaticProtection
import DriverStartupApplied
import DriverWrittenWords

/-! One ordinary BSS placement, with no startup rows. The protection test
uses the first GNU_RELRO header, including page rounding on both ends. -/
namespace DriverMemoryImage
open SystemLink SystemLink.Meaning DriverBssMemory

variable {b : ByteArray} {c : Case} {h : Short.Header} {a start : Nat} {d : Contribution}

/-- Input and layout facts. The atom and base lookup determine the actual
list checked by both sections and protection. -/
structure Placement (c : Case) (d : Contribution) (a : Nat) : Prop where
  single : ∃ file, c.program.atoms = #[⟨file,d⟩] ∧ c.places.base[(file,d.index)]? = some a
  name : d.name = ".bss"
  kind : d.kind = 8
  flags : d.flags = 3
  positive : 0 < d.size
  aligned : a % d.align = 0

theorem Placement.facts (p : Placement c d a) :
    c.present = [(0,a)] ∧ c.data 0 = d ∧ Kept c 0 a ∧ Case.whole d = true ∧
    Case.settled d = false := by
  obtain ⟨file,atoms,base⟩ := p.single
  have present : c.present = [(0,a)] := by simp [Case.present,atoms,base]
  have data : c.data 0 = d := by simp [Case.data,atoms,Contribution.code,p.flags]
  refine ⟨present,data,?_,?_,?_⟩
  · constructor
    · simp [present]
    all_goals rw [data]
    all_goals simp [p.name,p.kind,p.flags,p.aligned,Contribution.alloc,Contribution.writes,
      Contribution.code,Contribution.tls]
  · simp [Case.whole,Case.mergeable,Frames.named,p.flags,p.name]
  · unfold Case.settled Contribution.tls
    rw [p.name,p.flags]
    rfl

private theorem read {f : File} (opened : File.open b (some (start,start)) = .ok f) :
    Short.Reads b f.view ∧ Short.Started b start start f.view := by
  unfold File.open at opened
  split at opened
  · rename_i v ok
    cases opened
    exact Short.view_reads ok
  · cases opened

/-- The page interval of the first RELRO row must miss every byte.
When RELRO is disabled even a zero-length row is forbidden. -/
def Permitted (b : ByteArray) (enabled : Bool) (a n : Nat) : Prop :=
  match (Short.headers b).find? (·.kind == 0x6474e552) with
  | none => True
  | some r => enabled = true ∧
    let lo := r.address/4096*4096
    let hi := (r.address+r.size)/4096*4096
    hi ≤ lo ∨ a+n ≤ lo ∨ hi ≤ a

/-- A layout can put all RELRO storage ahead of the variable. This
suffices without inspecting the opened case or its protection check. -/
theorem afterRelro {enabled : Bool} {n : Nat}
    (before : ∀ r ∈ Short.headers b, r.kind = 0x6474e552 →
      enabled = true ∧ r.address+r.size ≤ a) : Permitted b enabled a n := by
  unfold Permitted
  split
  · trivial
  · rename_i r found
    have kind := List.find?_some found
    obtain ⟨on,hi⟩ := before r (List.mem_of_find?_eq_some found) (beq_iff_eq.mp kind)
    exact ⟨on,.inr (.inr (by omega))⟩

theorem guarded_iff (opened : File.open b (some (start,start)) = .ok c.file)
    (p : Placement c d a) :
    c.guarded = true ↔ Permitted b c.options.relro a d.size := by
  obtain ⟨present,data,_,whole,unsettled⟩ := p.facts
  obtain ⟨reads,started⟩ := read opened
  have segments : c.view.segments = (Short.headers b).map Short.Header.segment := reads.segments
  have entries : c.view.entries = [] := (started.entries.resolve_right (fun bad => bad.1 rfl)).2
  have static : ∀ s ∈ c.view.segments, s.kind ≠ 2 := by
    simpa [List.filter_eq_nil_iff,Case.view] using started.static
  have found : c.view.segments.find? (·.kind == 0x6474e552) =
      ((Short.headers b).find? (·.kind == 0x6474e552)).map Short.Header.segment := by
    rw [segments,List.find?_map]
    rfl
  cases off : c.options.relro with
  | false =>
    rw [DriverStaticProtection.guarded_iff off]
    have absent : (∀ s ∈ c.view.segments, s.kind ≠ 0x6474e552) ↔
        c.view.segments.find? (·.kind == 0x6474e552) = none := by simp [List.find?_eq_none]
    rw [absent,found]
    unfold Permitted
    cases (Short.headers b).find? (·.kind == 0x6474e552) <;> simp
  | true =>
    have tables : ∀ check : Relr.Mapping.Segment → Bool,
        c.view.segments.all (fun s => s.kind != 2 || check s) = true := by
      intro check
      exact List.all_eq_true.mpr fun s mem => by simp [static s mem]
    have writes : d.writes = true := by simp [Contribution.writes,p.flags]
    have tls : d.tls = false := by simp [Contribution.tls,p.flags]
    unfold Case.guarded
    simp only [off,present,List.all_cons,List.all_nil,data,writes,tls,whole,unsettled,
      entries,tables,show (d.size == 0) = false by simp [Nat.ne_of_gt p.positive]]
    unfold Case.sealed Permitted
    rw [found]
    cases (Short.headers b).find? (·.kind == 0x6474e552) <;> simp [Short.Header.segment,or_assoc]

/-- The same opened image meets the sections, protection, startup
relocations and written words conditions. The byte conclusion also
identifies exact kernel permissions and excludes any file backing. -/
theorem image (opened : File.open b c.places.startup = .ok c.file)
    (startup : c.places.startup = some (start,start)) (loads : Short.Loads false b)
    (p : Placement c d a) (load : h ∈ Short.loads b) (rw : h.flags = 6)
    (lo : h.address+h.stored ≤ a) (hi : a+d.size ≤ h.address+h.size)
    (allowed : Permitted b c.options.relro a d.size) :
    c.sections = true ∧ c.guarded = true ∧ c.applied = true ∧
    (c.fillable && c.bindable && c.counted && c.answerable) = true ∧
    ∀ j < d.size, Short.access b (a+j) = 6 ∧
      Relr.Mapping.offsetOf c.view.segments (a+j) = none ∧
      (Short.Image.fixed b (Short.choicesOf c.view)).memory (a+j) = some (.byte 0) := by
  have applied := DriverStartupApplied.empty startup opened
  have words := DriverWrittenWords.empty startup opened
  rw [startup] at opened
  obtain ⟨present,data,kept,_⟩ := p.facts
  have tail : Tail b h a d.size := ⟨load,by rw [rw]; rfl,lo,hi⟩
  refine ⟨sections opened kept (h := h) (by rw [data]; exact tail) ?_,
    (guarded_iff opened p).2 allowed,applied,words,?_⟩
  · simp [present]
  · intro j lt
    exact ⟨(Short.access_header loads load (by omega) (by omega)).trans rw,
      ((content opened tail).2.2.2 j lt).1, fixed opened tail loads lt⟩

#print axioms Placement.facts
#print axioms afterRelro
#print axioms guarded_iff
#print axioms image
end DriverMemoryImage
