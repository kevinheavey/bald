import LinkReferenceDynamicRuntimeRanges
import LinkReferenceDynamicRuntimeFrameProofs
import LinkReferenceDynamicRuntimeOffsetProofs

/-! Each input range is found at both placements. Decode from loaded
bytes before choosing a rule at the requested PC. Changes of PC, saved
registers, expressions and restore-state semantics all participate. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call)
open LinkObjects.Unwind (search)
open Frames.Cfa (decode interpret)

variable {x : Subject} {b : ByteArray} {p : Pair x b} {m : Correspondence}

theorem matched (a : Alignment p) (live : m ∈ a.hits) :
    m.first.Valid a.left true ∧ m.second.Valid a.right false ∧
    m.first.caller.label = m.second.caller.label ∧
    m.first.frame.row.span.size = m.second.frame.row.span.size ∧
    m.first.frame.ops = m.second.frame.ops := by
  have l := a.first.2.1 m.first (List.mem_map_of_mem live)
  have r := a.second.2.1 m.second (List.mem_map_of_mem live)
  obtain ⟨name,ops⟩ := a.equal _ live
  refine ⟨l,r,name,?_,ops⟩
  rw [l.2.2.2,r.2.2.2,name]

theorem covered (a : Alignment p) {span : LinkObjects.Unwind.Span} (input : span ∈ x.job.ranges) :
    ∃ m ∈ a.hits, m.first.frame.row.span = span ∧ m.first.Valid a.left true ∧
      m.second.Valid a.right false ∧ m.first.caller.label = m.second.caller.label := by
  rw [← a.planned] at input
  obtain ⟨hit,h,e⟩ := List.mem_map.mp input
  obtain ⟨first,second,name,_⟩ := matched a h
  exact ⟨hit,h,e,first,second,name⟩

def Frame.rule (f : Frame) (mem : File) (off : Nat) :=
  (decode (f.instructions mem)).bind fun ops => Frames.Cfa.lookup ops f.row.span.size off

theorem loadedInitial {s : Scan x b} (d : Catalog s) (t : Schedule s) (calls : List Call)
    {f : Frame} (live : f ∈ d.frames) (normal : f.kind ≠ .startup) :
    let bytes := read (t.mem calls) f.cie (f.kind.bytes f.cie).length
    let start := if f.kind = .regular then 17 else 25
    decode (bytes.drop start) = some [.define 7 8,.save 16 (.slot (-8))] := by
  dsimp only
  rw [(common d t calls live).1]
  cases k : f.kind with
  | regular => exact Frames.Cfa.initial_program
  | startup => contradiction
  | handler slot => exact Frames.Cfa.exception_program _ (by simp [Relr.byteSize])

theorem rulesAt (a : Alignment p) (live : m ∈ a.hits) (off : Nat)
    (inside : off < m.first.frame.row.span.size)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call) (lb rb : Nat) :
    let f := m.first.frame
    let g := m.second.frame
    search a.left.index.rows (lb+f.row.span.start+off-lb) = some f.row ∧
    search a.right.index.rows (rb+g.row.span.start+off-rb) = some g.row ∧
    Body x m.first.caller (l.mem lc) ∧ Body x m.second.caller (r.mem rc) ∧
    ∃ result, f.rule (l.mem lc) off = some result ∧ g.rule (r.mem rc) off = some result := by
  obtain ⟨first,second,_,sz,ops⟩ := matched a live
  have h := first.2.1
  have k := second.2.1
  obtain ⟨_,_,left,done⟩ := loadedProgram a.left l lc lb h
  obtain ⟨_,_,right,_⟩ := loadedProgram a.right r rc rb k
  obtain ⟨state,run⟩ := Option.isSome_iff_exists.mp done
  obtain ⟨row,_,selected,_⟩ := Frames.Cfa.selected run inside
  refine ⟨(lookup a.left h lb _ (by omega)).mpr (by omega),
    (lookup a.right k rb _ (by omega)).mpr (by omega),
    body l lc first.1,body r rc second.1,row.2,?_,?_⟩
  · simp only [Frame.rule,left,Option.bind_some,selected]
  · simp only [Frame.rule,right,Option.bind_some,← ops,← sz,selected]

/-- An extra FDE outside compiler-generated startup and PLT code
must still supply the original bytes and unwind program after loading.
It cannot substitute for any live range in the alignment. -/
theorem retainedHelper (a : Alignment p) {f : Frame} (live : f ∈ a.right.frames)
    (extra : f ∉ (a.hits.map (·.second)).map Visit.frame)
    (user : ¬Generated p.right f) (t : Schedule p.right) (history : List Call) (bias off : Nat)
    (inside : off < f.row.span.size) :
    ∃ h ∈ helpers x, Retained p.right f h ∧
      read (t.mem history) f.row.span.start f.row.span.size = h.text ∧
      search a.right.index.rows (bias+f.row.span.start+off-bias) = some f.row ∧
      f.rule (t.mem history) off =
        ((Frames.Cfa.program h.instructions).bind fun ops => Frames.Cfa.lookup ops h.text.length off) := by
  obtain ⟨_,other⟩ := (a.second.2.2 f live).resolve_left extra
  obtain ⟨h,mem,ok⟩ := other.resolve_left user
  have ⟨_,_,_,_,sz,code,ops⟩ := ok
  have valid := (a.right.entire.2.2.2.2 f live).2.1
  have loaded := preserved t history valid.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨_,_,decoded,_⟩ := loadedProgram a.right t history bias live
  refine ⟨h,mem,ok,loaded.trans code,(lookup a.right live bias _ (by omega)).mpr (by omega),?_⟩
  simp only [Frame.rule,decoded,ops,sz]

end LinkReference.Dynamic.RuntimeCompare.Unwind
