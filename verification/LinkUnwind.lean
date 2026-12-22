import IndexedList
import LinkAudit

/-!
The static fixture uses one GNU as "zR" CIE and one section-wide
PC-relative FDE per provider. Output may share CIEs, reorder FDEs,
and retain zero-length FDEs after moving a body. The search table
must still cover exactly the current, live input ranges.
-/
namespace LinkObjects.Unwind
open LinkPlan LinkLayout Relr.Elf Relr.Elf.Objects Relr.Mapping

structure Span where
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

structure Row where
  span : Span
  fde : Nat
  deriving DecidableEq, Repr

structure Tables where
  frames : List Row
  index : List Row

private def named (b : ByteArray) (f : FileInfo) (name : String) : ResultOf (List Section) := do
  let some strings := f.sections[sectionNames b]? | throw "missing section names"
  need (strings.kind == 3 && strings.start + strings.size ≤ b.size) "bad section names"
  let mut result := []
  for sec in f.sections do
    let p := number b 40 8 + sec.index*64
    if (← nameAt b strings (number b p 4)) == name.toList.map Char.toNat then
      result := sec :: result
  return result

open Cfi (isCie)

/-- Recover the file-qualified section id from a local STT_SECTION
relocation, independently of global symbol resolution. -/
def input (i : Nat) (b : ByteArray) : ResultOf (Option (Nat × Nat)) := do
  let f ← readInfoAs 8 1 b
  let sections ← named b f ".eh_frame"
  if sections.isEmpty then return none
  let [s] := sections | throw "duplicate input .eh_frame"
  let p := s.start
  need (s.kind == 1 && s.flags == 2 && s.size == 48 && isCie b p &&
    number b (p+24) 4 == 20 && number b (p+28) 4 == 28 &&
    number b (p+32) 4 == 0 && number b (p+40) 8 == 0) "unsupported input CFI"
  let [r] := f.sections.toList.filter (fun r => (r.kind == 4 || r.kind == 9) && r.info == s.index)
    | throw "expected one unwind relocation table"
  need (r.kind == 4 && r.link == f.table && r.stride == 24 && r.size == 24 &&
    number b r.start 8 == 32 && number b (r.start+8) 4 == 2 &&
    number b (r.start+16) 8 == 0) "invalid unwind relocation"
  let k := number b (r.start+12) 4
  let some sym := f.symbols[k]? | throw "missing unwind symbol"
  let some st := f.sections[f.table]? | throw "missing unwind symtab"
  let some code := f.sections[sym.sect]? | throw "missing unwind target"
  need (number b (st.start+k*24+4) 1 == 3 && sym.value == 0 && sym.size == 0 &&
    code.kind == 1 && code.flags &&& 6 == 6 && code.size > 0 && code.size < 2^31 &&
    code.size == number b (p+36) 4) "invalid input FDE range"
  return some (sym.sect + LinkIndex.stride * i,code.size)

private def sourceSpan (j : Job) (l : Layout) (x : Nat × ByteArray) :
    ResultOf (Option Span) := do
  let some (id,size) ← input x.1 x.2 | return none
  if !j.parts.any (fun p => p.block.id == id) then return none
  let some base := l.find? (fun b => b.id == id) | throw "unplaced unwind target"
  return some ⟨base.address,size⟩

/-- Only live sections contribute. In particular a discarded COMDAT
copy does not transfer its FDE to the prevailing copy. -/
def expected (objects : List ByteArray) (j : Job) (l : Layout) : ResultOf (List Span) := do
  return (← objects.indexed.mapM (sourceSpan j l)).filterMap id

def Live (objects : List ByteArray) (j : Job) (l : Layout) (s : Span) : Prop :=
  ∃ i b id size base, (i,b) ∈ objects.indexed ∧ input i b = .ok (some (id,size)) ∧
    (∃ p ∈ j.parts, p.block.id = id) ∧ l.find? (fun x => x.id == id) = some base ∧
    s = ⟨base.address,size⟩

private theorem source_exact {j l x s} :
    sourceSpan j l x = .ok (some s) ↔
    ∃ id size base, input x.1 x.2 = .ok (some (id,size)) ∧
      (∃ p ∈ j.parts, p.block.id = id) ∧ l.find? (fun a => a.id == id) = some base ∧
      s = ⟨base.address,size⟩ := by
  unfold sourceSpan
  cases src : input x.1 x.2 with
  | error e => simp [Bind.bind, Except.bind]
  | ok opt =>
    cases opt with
    | none => simp [Bind.bind, Except.bind, pure, Except.pure]
    | some pair =>
      obtain ⟨id,size⟩ := pair
      cases placed : l.find? (fun a => a.id == id) <;>
        cases live : j.parts.any (fun p => p.block.id == id) <;>
        simp [Bind.bind, Except.bind, pure, Except.pure, live, placed]
      · intro p mem e
        have yes : j.parts.any (fun p => p.block.id == id) :=
          List.any_eq_true.mpr ⟨p,mem,by simp [e]⟩
        simp [live] at yes
      · rename_i base
        simp [List.any_eq_true] at live
        constructor
        · intro e; exact ⟨id,size,⟨rfl,rfl⟩,live,base,placed,e.symm⟩
        · rintro ⟨_,_,⟨rfl,rfl⟩,_,b,h,rfl⟩
          rw [placed] at h
          rw [Option.some.inj h]

private theorem contributions {j l xs ys} (ok : List.mapM (sourceSpan j l) xs = .ok ys)
    (s : Span) :
    some s ∈ ys ↔ ∃ x ∈ xs, sourceSpan j l x = .ok (some s) := by
  induction xs generalizing ys with
  | nil =>
    simp [pure, Except.pure] at ok
    simp [ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases a : sourceSpan j l x <;> cases rest : List.mapM (sourceSpan j l) xs <;>
      simp [a, rest, Bind.bind, Except.bind, pure, Except.pure] at ok
    rw [← ok, List.mem_cons, ih rest]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, a, Except.ok.injEq]
    simp [eq_comm]

theorem expected_exact {objects j l wanted} (ok : expected objects j l = .ok wanted) (s : Span) :
    s ∈ wanted ↔ Live objects j l s := by
  unfold expected at ok
  cases m : objects.indexed.mapM (sourceSpan j l) <;>
    simp [m, Bind.bind, Except.bind, pure, Except.pure] at ok
  rw [← ok]
  simp only [List.mem_filterMap, id, exists_eq_right, contributions m, source_exact]
  unfold Live
  simp only [Prod.exists, exists_and_left]

private def mapped (b : ByteArray) (f : FileInfo) (ps : List Segment) (name : String) :
    ResultOf Table := do
  let [s] ← named b f name | throw s!"expected one {name}"
  let address := number b (number b 40 8 + s.index*64 + 16) 8
  let some idx := ps.findIdx? (hit address) | throw s!"unmapped {name}"
  need (s.flags == 2 && s.kind == 1 && mapRange ps b.size address s.size == some s.start &&
    number b (number b 32 8 + idx*56 + 4) 4 == 4) "invalid unwind mapping"
  return ⟨address,s.start,s.size⟩

def relative (b : ByteArray) (p base : Nat) : ResultOf Nat := do
  let addr := (base : Int) + Form.signed.extend (number b p 4)
  need (0 ≤ addr && addr < modulus) "unwind address overflow"
  return addr.toNat

private def frame (b : ByteArray) (t : Table) (off : Nat) : ResultOf Row := do
  let p := t.offset + off
  let link := number b (p+4) 4
  -- Only a preceding CIE at a record boundary may supply the CFI.
  need (number b p 4 == 20 && number b (p+16) 8 == 0 && link ≥ 28 &&
    link ≤ off+4 && link % 24 == 4 && isCie b (p+4-link)) "invalid output FDE"
  let addr ← relative b (p+8) (t.address+off+8)
  return ⟨⟨addr, number b (p+12) 4⟩,t.address+off⟩

private def historyFrames (b : ByteArray) (t : Table) : ResultOf (List Row) := do
  need (t.size % 24 == 4 && number b (t.offset+t.size-4) 4 == 0) "invalid unwind extent"
  let mut frames := []
  for i in [:t.size/24] do
    let off := i*24
    if isCie b (t.offset+off) then continue
    let r ← frame b t off
    if r.span.size > 0 then frames := r :: frames
  return frames.reverse

/-- The fresh runtime writer can emit a group of ordinary zR frames
followed by zPLR groups for each personality. Check each backlink
against its own CIE while walking the physical stream. -/
private def compactFrames (b : ByteArray) (t : Table) (dynamic : Bool) : ResultOf (List Row) := do
  let mut off := 0
  let mut origin := 0
  let mut aug := 0
  let mut empty := true
  let mut frames := []
  for _ in [:t.size/20+1] do
    let p := t.offset+off
    if off+4 == t.size then
      need (!empty && number b p 4 == 0) "empty frame group or missing unwind terminator"
      return frames.reverse
    let size := number b p 4 + 4
    need (20 ≤ size && size%4 == 0 && off+size+4 ≤ t.size) "invalid compact frame size"
    let link := number b (p+4) 4
    if link == 0 then
      if off == 0 && size == 24 && isCie b p then
        aug := 0
      else
        need (dynamic && (off == 0 || !empty) && size == 32 &&
          Relr.Store.read (bytes b) p 32 ==
            Cfi.exceptionCie (Relr.Store.read (bytes b) (p+19) 4)) "invalid exception CIE"
        aug := 4
      origin := off
      off := off+size
      empty := true
      continue
    need (off > 0 && 20+aug ≤ size && link == off+4-origin && number b (p+16) 1 == aug)
      "invalid compact FDE"
    empty := false
    let pc ← relative b (p+8) (t.address+off+8)
    let len := number b (p+12) 4
    need (0 < len && len < 2^31) "invalid compact range"
    frames := Row.mk ⟨pc,len⟩ (t.address+off) :: frames
    off := off+size
  throw "invalid unwind extent"

/-- Both the fixed and variable-length frame readers require the same
read-only mappings and an exact PT_GNU_EH_FRAME. -/
def locations (b : ByteArray) (f : FileInfo) : ResultOf (Table × Table) := do
  let start := number b 32 8
  let n := number b 56 2
  need (start ≥ 64 && number b 54 2 == 56 && start+n*56 ≤ b.size) "unwind PHDR extent"
  let ps := (List.range n).map (fun i => header b 8 (start+i*56))
  let t ← mapped b f ps ".eh_frame"
  let h ← mapped b f ps ".eh_frame_hdr"
  let [idx] := (List.range n).filter (fun i => number b (start+i*56) 4 == 0x6474e550)
    | throw "expected one PT_GNU_EH_FRAME"
  let g := header b 8 (start+idx*56)
  need (g.offset == h.offset && g.vaddr == h.address && g.filesz == h.size &&
    g.memsz == h.size && number b (start+idx*56+4) 4 == 4) "invalid PT_GNU_EH_FRAME"
  need (h.offset+h.size ≤ t.offset || t.offset+t.size ≤ h.offset) "overlapping unwind sections"
  return (t,h)

/-- Follow each data-relative pointer separately. For variable-length
records it must reach a boundary discovered by the physical scan. -/
def readIndex (b : ByteArray) (t h : Table) (frames : List Row) (compact : Bool) :
    ResultOf (List Row) := do
  let count := number b (h.offset+8) 4
  need (h.size == 12 + count*8 && number b h.offset 4 == 0x3b031b01 &&
    (← relative b (h.offset+4) (h.address+4)) == t.address) "invalid unwind header"
  let mut index := []
  for i in [:count] do
    let p := h.offset + 12 + i*8
    let pc ← relative b p h.address
    let ptr ← relative b (p+4) h.address
    let r ← if compact then do
        let some row := frames.find? (·.fde == ptr) | throw "invalid FDE pointer"
        pure row
      else do
        need (t.address ≤ ptr && ptr+24 ≤ t.address+t.size-4 && (ptr-t.address) % 24 == 0)
          "invalid FDE pointer"
        frame b t (ptr-t.address)
    need (r.span.start == pc && r.span.size > 0) "invalid unwind search key"
    index := r :: index
  return index.reverse

/-- Scan all physical records, including FDEs absent from the index. -/
def output (b : ByteArray) (compact := false) (dynamic := false) : ResultOf Tables := do
  let f ← if dynamic then readInfoFor 8 3 62 b 11 else readInfoAs 8 2 b
  let (t,h) ← locations b f
  let frames ← if compact then compactFrames b t dynamic else historyFrames b t
  return ⟨frames,← readIndex b t h frames compact⟩

def Before (x y : Row) := x.span.start + x.span.size ≤ y.span.start

instance (x y : Row) : Decidable (Before x y) := by unfold Before; infer_instance

def Consistent (wanted : List Span) (t : Tables) : Prop :=
  (t.index.map Row.span).Perm wanted ∧ t.index.Perm t.frames ∧ t.index.Pairwise Before

instance (wanted : List Span) (t : Tables) : Decidable (Consistent wanted t) := by
  unfold Consistent
  infer_instance

def audit (objects : List ByteArray) (j : Job) (l : Layout) (b : ByteArray)
    (compact := false) : ResultOf Unit := do
  let wanted ← expected objects j l
  let tables ← output b compact
  need (decide (Consistent wanted tables)) "unwind coverage mismatch"

def Certified (objects : List ByteArray) (j : Job) (l : Layout) (b : ByteArray)
    (compact := false) : Prop :=
  ∃ wanted t, expected objects j l = .ok wanted ∧ output b compact = .ok t ∧ Consistent wanted t

theorem audit_sound {objects j l b compact u} (h : audit objects j l b compact = .ok u) :
    Certified objects j l b compact := by
  unfold audit at h
  cases src : expected objects j l with
  | error e => simp [src, Bind.bind, Except.bind] at h
  | ok wanted =>
    cases read : output b compact with
    | error e => simp [src, read, Bind.bind, Except.bind] at h
    | ok t =>
      refine ⟨wanted,t,src,read,?_⟩
      by_cases bad : Consistent wanted t
      · exact bad
      simp [src, read, Bind.bind, Except.bind, need, bad] at h

def Contains (s : Span) (pc : Nat) := s.start ≤ pc ∧ pc < s.start + s.size

/-- Search by predecessor key. Inspect the range length only for that
one FDE, as an unwinder using the sorted header table could do. -/
def search (rows : List Row) (pc : Nat) :=
  (rows.reverse.find? (fun r => decide (r.span.start ≤ pc))).filter
    (fun r => decide (pc < r.span.start + r.span.size))

theorem search_exact {rows : List Row} (order : rows.Pairwise Before) (pc : Nat) (r : Row) :
    search rows pc = some r ↔ r ∈ rows ∧ Contains r.span pc := by
  induction rows with
  | nil => simp [search]
  | cons x xs ih =>
    obtain ⟨apart, sorted⟩ := List.pairwise_cons.mp order
    specialize ih sorted
    unfold search at ih ⊢
    rw [List.reverse_cons, List.find?_append, List.mem_cons]
    cases later : xs.reverse.find? (fun y => decide (y.span.start ≤ pc)) with
    | some y =>
      have le := List.find?_some later
      simp only [decide_eq_true_eq] at le
      have endBefore := apart y (List.mem_reverse.mp (List.mem_of_find?_eq_some later))
      have outside : ¬ Contains x.span pc := by unfold Before at endBefore; unfold Contains; omega
      rw [later] at ih
      change (some y).filter _ = some r ↔ _
      rw [ih]
      by_cases same : r = x
      · subst r; simp [outside]
      · simp [same]
    | none =>
      have noTail : ¬(r ∈ xs ∧ Contains r.span pc) := by
        rintro ⟨mem,hc⟩
        exact List.find?_eq_none.mp later r (List.mem_reverse.mpr mem) (decide_eq_true hc.1)
      rw [or_and_right, or_iff_left noTail]
      by_cases same : r = x <;> by_cases le : x.span.start ≤ pc <;> by_cases lt : pc < x.span.start + x.span.size <;>
        simp [le, lt, Contains, Option.filter, same, eq_comm]

/-- There is no dangling index entry and no unindexed live FDE. -/
theorem Consistent.index_exact {wanted t} (ok : Consistent wanted t) (pc : Nat) (r : Row) :
    search t.index pc = some r ↔ r ∈ t.frames ∧ Contains r.span pc := by
  rw [search_exact ok.2.2, ok.2.1.mem_iff]

/-- A successful lookup returns precisely the active source extent
containing this PC, including after movement or retirement. -/
theorem Consistent.coverage {wanted t} (ok : Consistent wanted t) (pc : Nat) (s : Span) :
    (∃ r, search t.index pc = some r ∧ r.span = s) ↔ s ∈ wanted ∧ Contains s pc := by
  rw [← ok.1.mem_iff, List.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨mem,hc⟩ := (search_exact ok.2.2 pc r).mp h
    exact ⟨⟨r,mem,rfl⟩,hc⟩
  · rintro ⟨⟨r,mem,rfl⟩,hc⟩
    exact ⟨r,(search_exact ok.2.2 pc r).mpr ⟨mem,hc⟩,rfl⟩

theorem Certified.lookup {objects j l b compact} (cert : Certified objects j l b compact) :
    ∃ t, output b compact = .ok t ∧ ∀ pc s,
      (∃ r, search t.index pc = some r ∧ r.span = s) ↔ Live objects j l s ∧ Contains s pc := by
  obtain ⟨wanted,t,src,parsed,ok⟩ := cert
  exact ⟨t,parsed,fun pc s => (ok.coverage pc s).trans (and_congr_left' (expected_exact src s))⟩

end LinkObjects.Unwind
