import RelrMappedHistory

/-!
Re-discovery of ELF64 little-endian DT_RELR and DT_RELRSZ in a fixed
PT_DYNAMIC segment. Each edit starts from only file bytes, without
cached offsets, tag values or a tag-presence flag. The bounds of
PT_DYNAMIC, PT_LOAD headers and application slots are external inputs.
-/
namespace Relr.Directory

open FileHistory Store History Refinement MappedHistory Mapping

/-- Offset of the value in the first matching complete row, stopping at
DT_NULL exactly as Image::parse_with_rewrites and Dynamic::get do. -/
def slot (f : File) (key : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | o, n + 1 =>
    let tag := fetch 8 false f o
    if tag = 0 then none
    else if tag = key then some (o + 8)
    else slot f key (o + 16) n

structure Region where
  start : Nat
  length : Nat

def Region.rows (z : Region) := z.length / 16

def Region.locate (z : Region) (f : File) (key : Nat) :=
  slot f key z.start z.rows

def Tagged (z : Region) (d : Layout) (f : File) :=
  z.locate f 36 = some d.addrTag ∧ z.locate f 35 = some d.sizeTag

private theorem row {f : File} {key o n a : Nat} (found : slot f key o n = some a) :
    ∃ i < n, a = o + 16*i + 8 := by
  induction n generalizing o with
  | zero => simp [slot] at found
  | succ n ih =>
    simp only [slot] at found
    split at found
    · cases found
    split at found
    · exact ⟨0, by omega, (Option.some.inj found).symm⟩
    obtain ⟨i, h, e⟩ := ih found
    exact ⟨i+1, by omega, by omega⟩

private theorem slot_eq {f g : File} (key o n : Nat)
    (same : ∀ i < n, fetch 8 false f (o + 16*i) = fetch 8 false g (o + 16*i)) :
    slot f key o n = slot g key o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    have head : fetch 8 false f o = fetch 8 false g o := by simpa using same 0 (by omega)
    have rest := ih (o + 16) (by
      intro i hi
      rw [show o + 16 + 16*i = o + 16*(i+1) by omega]
      exact same _ (by omega))
    simp only [slot, head, rest]

variable {d : Layout} {z : Region} {s : Disk} {r : Request}

/-- Leave the dynamic directory reserved except for the two tag value
writes. Its own size can include an incomplete trailing row. -/
def Reserved (z : Region) (d : Layout) :=
  z.start + z.length ≤ d.size ∧ ∀ p ∈ d.fields, Apart (d.offset p) 8 z.start z.length

def Keeps (z : Region) (d : Layout) (r : Request) :=
  Apart (d.offset r.destination) (capacity 8 r) z.start z.length ∧
    match r.cmd with
    | .absent _ => False
    | _ => True

private theorem away {p n : Nat} (h : Apart p n z.start z.length)
    (i : Nat) (hi : i < z.rows) : Apart p n (z.start + 16*i) 8 := by
  unfold Apart at *
  unfold Region.rows at hi
  omega

private theorem tag_away {a key : Nat} {f : File} (h : z.locate f key = some a)
    (i : Nat) : Apart a 8 (z.start + 16*i) 8 := by
  obtain ⟨j, _, e⟩ := row h
  unfold Apart
  omega

private theorem publication_away (tag : Tagged z d s.bytes) (keep : Keeps z d r)
    (i : Nat) (hi : i < z.rows) {table : List Nat} (fit : table.length ≤ capacity 8 r) :
    ∀ w ∈ publication 8 false d r.destination table,
      Apart w.offset w.bytes.length (z.start + 16*i) 8 := by
  simp only [publication, List.forall_mem_cons, word, word_size, List.not_mem_nil,
    false_implies, implies_true, and_true]
  have cap := away keep.1 i hi
  refine ⟨tag_away tag.1 i, tag_away tag.2 i, ?_⟩
  unfold Apart at cap ⊢
  omega

private theorem writes_away (tag : Tagged z d s.bytes) (space : Reserved z d)
    (keep : Keeps z d r) (i : Nat) (hi : i < z.rows) :
    ∀ w ∈ issued 8 false d s r, Apart w.offset w.bytes.length (z.start + 16*i) 8 := by
  let res := attempt 8 false (production 8) (reopen 8 false d s) (command 8 d r)
  suffices bound : ∀ w ∈ batch 8 false d r res.1.image.table res.2, Apart w.offset w.bytes.length (z.start + 16*i) 8 from
    fun w hw => bound w (List.mem_filter.mp hw).1
  cases h : res.2 <;> try exact fun _ hw => absurd hw (List.not_mem_nil _)
  have size : Atomic (reopen 8 false d s) res := atomic _ _ _ _ _
  rw [Atomic, h] at size
  have last := publication_away tag keep i hi
    (Nat.le_trans (Nat.le_of_eq size.1) (published_size 8 false d s r h))
  obtain ⟨dest, cmd⟩ := r
  cases cmd with
  | absent => exact False.elim keep.2
  | layout =>
    intro w hw
    rcases List.mem_append.mp hw with field | tail
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp field
      simpa only [put, word, word_size] using away (space.2 p hp) i hi
    · exact last w tail
  | patch gone rs mapped cap =>
    have covered := published_targets 8 false d s dest gone rs mapped cap h
    intro w hw
    rcases List.mem_append.mp hw with field | tail
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp field
      have member := covered p.site (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa only [put, word, word_size] using away (space.2 p.site member) i hi
    · exact last w tail

theorem locate_step (tag : Tagged z d s.bytes) (space : Reserved z d)
    (keep : Keeps z d r) (key : Nat) :
    z.locate (FileHistory.step 8 false d s r).1.bytes key = z.locate s.bytes key := by
  apply slot_eq
  intro i hi
  rw [← issued_exact]
  exact congrArg (fun bs => value (order false bs))
    (read_frame _ _ _ _ (writes_away tag space keep i hi))

theorem tagged_step (tag : Tagged z d s.bytes) (space : Reserved z d)
    (keep : Keeps z d r) (present : s.present) :
    let t := (FileHistory.step 8 false d s r).1
    Tagged z d t.bytes ∧ t.present = true := by
  refine ⟨⟨(locate_step tag space keep 36).trans tag.1,
    (locate_step tag space keep 35).trans tag.2⟩, ?_⟩
  simp only [FileHistory.step]
  cases (attempt 8 false (production 8) (reopen 8 false d s) (command 8 d r)).2 <;> try exact present
  obtain ⟨dest, cmd⟩ := r
  cases cmd <;> try rfl
  exact False.elim keep.2

/-- Neither slot is an argument to this reader. Both are found afresh
from raw directory bytes, followed by first-match PT_LOAD translation. -/
def parse (z : Region) (segments : List Segment) (size : Nat) (fields : List Nat)
    (f : File) : Option (Layout × State) := do
  let addr ← z.locate f 36
  let len ← z.locate f 35
  let p := fetch 8 false f addr
  let n := fetch 8 false f len
  let o ← offsetOf segments p
  let l : Layout := ⟨fields, fun a => (offsetOf segments a).getD 0, size, addr, len⟩
  if o + n ≤ size then
    return (l, ⟨⟨read f o n, memory 8 false l f⟩, true⟩)
  else none

variable {m : Map}

theorem parse_exact (tag : Tagged z (layout m) s.bytes)
    (present : s.present) (vis : Visible 8 false m s) :
    parse z m.segments m.size m.fields s.bytes =
      some (layout m, reopen 8 false (layout m) s) := by
  obtain ⟨address, fit⟩ := mapRange_sound (vis present)
  simp [parse, tag.1, tag.2, address, fit, reopen, present]
  exact ⟨rfl, rfl, rfl⟩

def runRaw (z : Region) (segments : List Segment) (size : Nat) (fields : List Nat) :
    File → List Request → Option (File × List Status)
  | f, [] => some (f, [])
  | f, r :: rs => do
    let (d, prior) ← parse z segments size fields f
    let (next, status) := attempt 8 false (production 8) prior (command 8 d r)
    let g := (install 8 false d ⟨f, true⟩ r next.image.table status).bytes
    let (last, log) ← runRaw z segments size fields g rs
    return (last, status :: log)

/-- For arbitrary histories retaining the tag pair, rescanning for both
tags on every operation produces exactly the final file and decision
log of the fixed-layout machine. The final cold read also succeeds and
recovers the same state. Neither initial nor final table contents are
assumed to decode successfully. -/
theorem runRaw_exact (ok : check 8 m) (vis : Visible 8 false m s)
    (present : s.present) (tag : Tagged z (layout m) s.bytes)
    (space : Reserved z (layout m)) (rs : List Request)
    (allowed : ∀ r ∈ rs, permitted 8 m r ∧ Keeps z (layout m) r) :
    let out := execute 8 false (layout m) s rs
    runRaw z m.segments m.size m.fields s.bytes rs = some (out.1.bytes, out.2) ∧
      parse z m.segments m.size m.fields out.1.bytes =
        some (layout m, reopen 8 false (layout m) out.1) := by
  induction rs generalizing s with
  | nil => exact ⟨rfl, parse_exact tag present vis⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨t, has⟩ := tagged_step tag space allowed.1.2 present
    have mapped := (step_virtual ok false s vis r allowed.1.1).1
    obtain ⟨tail, cold⟩ := ih mapped has t allowed.2
    refine ⟨?_, cold⟩
    rw [runRaw, parse_exact tag present vis]
    have eq : (⟨s.bytes, true⟩ : Disk) = s := by
      cases s with
      | mk f b => exact congrArg (Disk.mk f) present.symm
    simp only [Option.bind_eq_bind, Option.some_bind, eq]
    exact congrArg (fun x : Option (File × List Status) =>
      x.bind fun y => some (y.1, (FileHistory.step 8 false (layout m) s r).2 :: y.2)) tail

end Relr.Directory
