import RelrMapping
import RelrFileHistory

/-!
Check virtual address ranges once and derive the hypotheses needed by
the file history. Read the final dynamic values, payload and application
words through PT_LOADs one byte at a time, independently of writer offsets.
-/
namespace Relr.MappedHistory

open Mapping FileHistory Store History Refinement

/-- Both tags are virtual addresses of their *value* slots. -/
structure Map where
  segments : List Segment
  size : Nat
  addrTag : Nat
  sizeTag : Nat
  fields : List Nat

def offset (d : Map) (p : Nat) := (offsetOf d.segments p).getD 0

def layout (d : Map) : Layout :=
  ⟨d.fields, offset d, d.size, offset d d.addrTag, offset d d.sizeTag⟩

/-- A sorted linear scan suffices for pairwise separation. Duplicate
records at the same address all describe one application field. -/
private def scatter (w : Nat) : List Nat → Bool
  | x :: y :: ys => decide (x = y ∨ x + w ≤ y) && scatter w (y :: ys)
  | _ => true

private def splitRange (a n b m : Nat) := decide (a + n ≤ b ∨ b + m ≤ a)

def check (w : Nat) (d : Map) : Bool :=
  layoutOk d.segments d.size &&
  (mapRange d.segments d.size d.addrTag w).isSome &&
  (mapRange d.segments d.size d.sizeTag w).isSome &&
  splitRange d.addrTag w d.sizeTag w &&
  scatter w (d.fields.mergeSort (fun a b => decide (a ≤ b))) &&
  d.fields.all fun p =>
    (mapRange d.segments d.size p w).isSome &&
    splitRange d.addrTag w p w && splitRange d.sizeTag w p w

def available (w : Nat) (d : Map) (address capacity : Nat) : Bool :=
  decide (address < 256^w ∧ capacity < 256^w) &&
  (mapRange d.segments d.size address capacity).isSome &&
  splitRange address capacity d.addrTag w &&
  splitRange address capacity d.sizeTag w &&
  d.fields.all fun p => splitRange address capacity p w

variable {w a n p q : Nat} {d : Map}

private theorem scatter_head {x : Nat} {xs : List Nat} (ok : scatter w (x :: xs)) :
    ∀ y ∈ xs, x = y ∨ x + w ≤ y := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [scatter, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact ok.1
    have rest := ih ok.2 y mem
    rcases ok.1 with rfl | le
    · exact rest
    · omega

private theorem scatter_apart {xs : List Nat} (ok : scatter w xs)
    (hp : p ∈ xs) (hq : q ∈ xs) (neq : p ≠ q) : Apart p w q w := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | left
    · rcases List.mem_cons.mp hq with rfl | right
      · contradiction
      · exact Or.inl ((scatter_head ok q right).resolve_left neq)
    rcases List.mem_cons.mp hq with rfl | right
    · exact Or.inr ((scatter_head ok p left).resolve_left (Ne.symm neq))
    apply ih _ left right
    cases xs with
    | nil => rfl
    | cons => exact (Bool.and_eq_true _ _ |>.mp ok).2

private theorem mapped (h : (mapRange d.segments d.size p n).isSome) :
    mapRange d.segments d.size p n = some (offset d p) := by
  obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp h
  simp [offset, (mapRange_sound eq).1, eq]

private structure Checked (w : Nat) (d : Map) : Prop where
  ok : layoutOk d.segments d.size
  address : mapRange d.segments d.size d.addrTag w = some (offset d d.addrTag)
  length : mapRange d.segments d.size d.sizeTag w = some (offset d d.sizeTag)
  slots : ∀ p ∈ d.fields, mapRange d.segments d.size p w = some (offset d p)
  safe : Safe w (layout d)

private theorem checked (ok : check w d) : Checked w d := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, splitRange, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨valid, addr⟩, len⟩, tags⟩, apart⟩, fields⟩ := ok
  have ha := mapped (d := d) addr
  have hl := mapped (d := d) len
  have slot (x : Nat) (hx : x ∈ d.fields) := mapped (d := d) (fields x hx).1.1
  refine ⟨valid, ha, hl, slot, (mapRange_sound ha).2, (mapRange_sound hl).2,
    mapRange_disjoint valid ha hl tags, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => (mapRange_sound (slot x hx)).2
  · exact fun x hx => mapRange_disjoint valid ha (slot x hx) (fields x hx).1.2
  · exact fun x hx => mapRange_disjoint valid hl (slot x hx) (fields x hx).2
  · intro x hx y hy ne
    exact mapRange_disjoint valid (slot x hx) (slot y hy)
      (scatter_apart apart (List.mem_mergeSort.mpr hx) (List.mem_mergeSort.mpr hy) ne)

theorem safe_of_check (ok : check w d) : Safe w (layout d) := (checked ok).safe

theorem room_of_available (ok : check w d) (avail : available w d a n) :
    Room w (layout d) a n := by
  have c := checked ok
  simp only [available, Bool.and_eq_true, List.all_eq_true, splitRange, decide_eq_true_eq] at avail
  obtain ⟨⟨⟨⟨⟨addr, len⟩, mappedTable⟩, first⟩, second⟩, fields⟩ := avail
  have t := mapped (d := d) mappedTable
  exact ⟨addr, len, (mapRange_sound t).2, mapRange_disjoint c.ok t c.address first,
    mapRange_disjoint c.ok t c.length second,
    fun x hx => mapRange_disjoint c.ok t (c.slots x hx) (fields x hx)⟩

/-- Empty space is represented as zero outside loaded regions. Certified
reads always use file-backed spans, including the dynamic value slots. -/
def virtual (d : Map) (f : File) : File :=
  fun x => (loadedByte d.segments f x).getD 0

def direct (d : Map) : Layout :=
  ⟨d.fields, id, 2^64, d.addrTag, d.sizeTag⟩

def image (d : Map) (s : Disk) : Disk := ⟨virtual d s.bytes, s.present⟩

theorem read_virtual (ok : layoutOk d.segments d.size)
    (h : mapRange d.segments d.size p n = some a) (f : File) :
    read (virtual d f) p n = read f a n := by
  apply List.map_congr_left
  intro i hi
  have eq := (loaded_range ok h f i (List.mem_range.mp hi)).2
  simp [virtual, eq]

private theorem frame (ok : layoutOk d.segments d.size)
    {bs : List Nat} (h : mapRange d.segments d.size p bs.length = some a)
    (f : File) (away : q < p ∨ p + bs.length ≤ q) :
    virtual d (applyWrite f ⟨a, bs⟩) q = virtual d f q := by
  simp only [virtual, loaded_default ok]
  cases sel : offsetOf d.segments q with
  | none => rfl
  | some b =>
    have sep := mapRange_disjoint ok h ((byte_iff ok).mpr sel) (by omega)
    exact unchanged f ⟨a, bs⟩ b (show b < a ∨ a + bs.length ≤ b by omega)

/-- Every byte agrees after a write, including all unmapped addresses,
unrelated load segments, BSS, and stale bytes beyond a shorter table. -/
theorem write_virtual (ok : layoutOk d.segments d.size)
    {bs : List Nat} (h : mapRange d.segments d.size p bs.length = some a) (f : File) :
    virtual d (applyWrite f ⟨a, bs⟩) = applyWrite (virtual d f) ⟨p, bs⟩ := by
  funext q
  by_cases away : q < p ∨ p + bs.length ≤ q
  · rw [unchanged _ _ _ away]
    exact frame ok h f away
  have inside : p ≤ q ∧ q < p + bs.length := by omega
  have loaded := (loaded_range ok h (applyWrite f ⟨a, bs⟩) (q-p) (by omega)).2
  rw [Nat.add_sub_of_le inside.1] at loaded
  have sub : a ≤ a + (q-p) ∧ a + (q-p) < a + bs.length := by omega
  rw [virtual, loaded, Option.getD_some, changed _ _ _ sub, changed _ _ _ inside]
  simp [Nat.add_sub_cancel_left]

private theorem field_virtual (ok : check w d) (be : Bool) (f : File)
    (hp : p ∈ d.fields) :
    fetch w be (virtual d f) p = fetch w be f (offset d p) := by
  unfold fetch
  rw [read_virtual (checked ok).ok ((checked ok).slots p hp)]

theorem memory_virtual (ok : check w d) (be : Bool) (f : File) :
    memory w be (direct d) (virtual d f) = memory w be (layout d) f := by
  funext x
  simp only [memory, layout, direct, id_eq]
  split
  · exact field_virtual ok be f (by assumption)
  · rfl

/-- The old table must have a translatable extent when its tags exist.
Its contents need not be well formed. -/
def Visible (w : Nat) (be : Bool) (d : Map) (s : Disk) : Prop :=
  let addr := fetch w be s.bytes (layout d).addrTag
  let len := fetch w be s.bytes (layout d).sizeTag
  s.present → mapRange d.segments d.size addr len = some (offset d addr)

theorem reopen_virtual (ok : check w d) (be : Bool) {s : Disk} (vis : Visible w be d s) :
    reopen w be (direct d) (image d s) = reopen w be (layout d) s := by
  have c := checked ok
  have tagA : fetch w be (virtual d s.bytes) (direct d).addrTag =
      fetch w be s.bytes (layout d).addrTag :=
    congrArg (fun xs => value (order be xs)) (read_virtual c.ok c.address _)
  have tagN : fetch w be (virtual d s.bytes) (direct d).sizeTag =
      fetch w be s.bytes (layout d).sizeTag :=
    congrArg (fun xs => value (order be xs)) (read_virtual c.ok c.length _)
  simp only [reopen, image, tagA, tagN, memory_virtual ok]
  by_cases present : s.present
  · simp only [if_pos present]
    exact congrArg (fun table => State.mk ⟨table, memory w be (layout d) s.bytes⟩ s.present)
      (read_virtual c.ok (vis present) s.bytes)
  · simp [present]

private theorem word_virtual (ok : layoutOk d.segments d.size)
    (h : mapRange d.segments d.size p w = some a) (be : Bool) (x : Nat) (f : File) :
    virtual d (applyWrite f (word w be a x)) = applyWrite (virtual d f) (word w be p x) := by
  apply write_virtual ok
  rw [word_size]
  exact h

private theorem ordered {α : Type} (ok : check w d) (be : Bool)
    (xs : List α) (site addend : α → Nat) (covered : ∀ x ∈ xs, site x ∈ d.fields) (f : File) :
    virtual d (queue f (xs.map fun x => put w be (layout d) (site x) (addend x))) =
      queue (virtual d f) (xs.map fun x => put w be (direct d) (site x) (addend x)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at covered
    rw [List.map_cons, List.map_cons, queue_cons, queue_cons, ih covered.2]
    exact congrArg (fun bytes => queue bytes _)
      (word_virtual (checked ok).ok ((checked ok).slots _ covered.1) be _ _)

private theorem seed_virtual (ok : check w d) (be : Bool) (f : File) (m : Memory) :
    virtual d (queue f (seed w be (layout d) m d.fields)) =
      queue (virtual d f) (seed w be (direct d) m d.fields) :=
  ordered ok be d.fields id m (fun _ hp => hp) f

private theorem addends_virtual (ok : check w d) (be : Bool) (f : File)
    (rs : List Record) (covered : ∀ p ∈ targets rs, p ∈ d.fields) :
    virtual d (queue f (addends w be (layout d) rs)) =
      queue (virtual d f) (addends w be (direct d) rs) :=
  ordered ok be (rs.filter packed) Record.site Record.addend
    (fun r hr => covered _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) f

theorem publish_virtual (ok : check w d) (avail : available w d a n) (be : Bool)
    (f : File) (table : List Nat) (fit : table.length ≤ n) :
    Visible w be d (publish w be (layout d) f a table) ∧
    image d (publish w be (layout d) f a table) =
      publish w be (direct d) (virtual d f) a table := by
  have c := checked ok
  have cert : mapRange d.segments d.size a table.length = some (offset d a) := by
    simp only [available, Bool.and_eq_true] at avail
    exact mapRange_shrink (mapped (d := d) avail.1.1.1.2) fit
  constructor
  · obtain ⟨ha, hn⟩ := publish_tags c.safe be f table (room_of_available ok avail) fit
    simp only [Visible, ha, hn]
    exact fun _ => cert
  · simp only [image, FileHistory.publish, publication, queue_cons, queue_nil, layout, direct, id_eq]
    rw [write_virtual c.ok cert, word_virtual c.ok c.length, word_virtual c.ok c.address]

private theorem relocate_virtual (ok : check w d) (be : Bool) (bias : Nat) (f : File)
    (hp : p ∈ d.fields) :
    virtual d (relocateBytes w be (layout d) bias f p) =
      relocateBytes w be (direct d) bias (virtual d f) p := by
  simp only [relocateBytes, direct, layout, id_eq, field_virtual ok be f hp, put]
  exact word_virtual (checked ok).ok ((checked ok).slots _ hp) _ _ _

theorem load_virtual (ok : check w d) (be : Bool) (bias : Nat) {s : Disk}
    (vis : Visible w be d s) (covered : ∀ p ∈ visits w be (layout d) s, p ∈ d.fields) :
    virtual d (loadFile w be (layout d) bias s) =
      loadFile w be (direct d) bias (image d s) := by
  have same : visits w be (direct d) (image d s) = visits w be (layout d) s := by
    simp only [visits, reopen_virtual ok be vis]
  unfold loadFile
  rw [same]
  suffices h : ∀ xs : List Nat, ∀ f : File, (∀ p ∈ xs, p ∈ d.fields) →
      virtual d (xs.foldl (relocateBytes w be (layout d) bias) f) =
      xs.foldl (relocateBytes w be (direct d) bias) (virtual d f) from h _ _ covered
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro f mem
    rw [List.forall_mem_cons] at mem
    rw [List.foldl_cons, List.foldl_cons, ih _ mem.2, relocate_virtual ok be bias f mem.1]

/-- The command's destination must be a mapped reservation. A layout
can supply a multiset of fields and must use only the declared slots. -/
def permitted (w : Nat) (d : Map) (r : Request) : Bool :=
  match r.cmd with
  | .absent _ => true
  | .layout xs _ slots _ =>
    available w d r.destination (w * slots) && xs.all fun x => decide (x ∈ d.fields)
  | .patch _ _ _ cap => available w d r.destination cap

theorem ready_of_permitted (ok : check w d) (r : Request) (allowed : permitted w d r) :
    Ready w (layout d) r := by
  obtain ⟨a, cmd⟩ := r
  cases cmd with
  | absent => trivial
  | layout =>
    simp only [permitted, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at allowed
    exact ⟨room_of_available ok allowed.1, allowed.2⟩
  | patch => exact room_of_available ok allowed

private theorem command_eq (w : Nat) (d : Map) :
    command w (direct d) = command w (layout d) := rfl

theorem step_virtual (ok : check w d) (be : Bool) (s : Disk) (vis : Visible w be d s)
    (r : Request) (allowed : permitted w d r) :
    let out := FileHistory.step w be (layout d) s r
    Visible w be d out.1 ∧
      (image d out.1, out.2) = FileHistory.step w be (direct d) (image d s) r := by
  let result := attempt w be (production w) (reopen w be (layout d) s) (command w (layout d) r)
  simp only [FileHistory.step, reopen_virtual ok be vis, command_eq, Prod.mk.injEq, and_true]
  change Visible w be d (install w be (layout d) s r result.1.image.table result.2) ∧
    image d (install w be (layout d) s r result.1.image.table result.2) =
      install w be (direct d) (image d s) r result.1.image.table result.2
  cases h : result.2 <;> try exact ⟨vis, rfl⟩
  have bound := published_size w be (layout d) s r h
  have bytes : Atomic (reopen w be (layout d) s) result := atomic _ _ _ _ _
  rw [Atomic, h] at bytes
  have fit := Nat.le_trans (Nat.le_of_eq bytes.1) bound
  obtain ⟨a, cmd⟩ := r
  cases cmd with
  | absent m =>
    refine ⟨by simp [Visible, install], ?_⟩
    simp only [install, image, layout, direct, seed]
    exact congrArg (fun f => Disk.mk f false) (seed_virtual ok be s.bytes m)
  | layout xs m slots other =>
    have av : available w d a (w * slots) := (Bool.and_eq_true _ _ |>.mp allowed).1
    obtain ⟨v, eq⟩ := publish_virtual ok av be
      (queue s.bytes (seed w be (layout d) m d.fields)) _ fit
    rw [seed_virtual ok] at eq
    exact ⟨v, eq⟩
  | patch gone rs mapped cap =>
    have covered := published_targets w be (layout d) s a gone rs mapped cap h
    have av : available w d a cap := allowed
    obtain ⟨v, eq⟩ := publish_virtual ok av be
      (queue s.bytes (addends w be (layout d) rs)) _ fit
    rw [addends_virtual ok be s.bytes rs covered] at eq
    exact ⟨v, eq⟩

/-- Running the edits directly at virtual addresses yields exactly the
same bytes and reports as editing a file and then mapping the result.
This includes writes to obsolete tables and all invalid-table outcomes. -/
theorem execute_virtual (ok : check w d) (be : Bool) (s : Disk) (vis : Visible w be d s)
    (rs : List Request) (allowed : ∀ r ∈ rs, permitted w d r) :
    let out := execute w be (layout d) s rs
    Visible w be d out.1 ∧ (image d out.1, out.2) = execute w be (direct d) (image d s) rs := by
  induction rs generalizing s with
  | nil => exact ⟨vis, rfl⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨v, eq⟩ := step_virtual ok be s vis r allowed.1
    obtain ⟨last, later⟩ := ih _ v allowed.2
    simp only [execute, ← eq, ← later]
    exact ⟨last, trivial⟩

/-- Complete histories from a visible checkpoint. The final load in
virtual memory commutes with byte-wise PT_LOAD translation at *every*
address. The order and number of attempts, bias, record multiplicities
and sequence of table addresses are arbitrary. -/
theorem history_loader (hw : w = 4 ∨ w = 8) (ok : check w d) (be : Bool) (s : Disk)
    (vis : Visible w be d s) (plan : Decisions.Plan) (valid : Decisions.Valid w plan)
    (covered : Covered (layout d) plan)
    (start : reopen w be (direct d) (image d s) = Decisions.render w be plan)
    (rs : List Request) (allowed : ∀ r ∈ rs, permitted w d r) (bias : Nat) :
    let file := execute w be (layout d) s rs
    let vm := execute w be (direct d) (image d s) rs
    let predicted := Decisions.forecast w be plan (rs.map (command w (layout d)))
    let last := predicted.1
    let loaded := loadFile w be (direct d) bias vm.1
    (image d file.1, file.2) = vm ∧
      vm.2 = predicted.2 ∧
      reopen w be (direct d) vm.1 = Decisions.render w be last ∧
      virtual d (loadFile w be (layout d) bias file.1) = loaded ∧
      memory w be (direct d) loaded = freshLoader w bias (freshInitial last.sites last.words) ∧
      ∀ p, (visits w be (direct d) vm.1).count p = if p ∈ last.sites then 1 else 0 := by
  have ready := fun r hr => ready_of_permitted ok r (allowed r hr)
  rw [reopen_virtual ok be vis] at start
  obtain ⟨visible, eq⟩ := execute_virtual ok be s vis rs allowed
  obtain ⟨log, state, loaded, counts⟩ :=
    FileHistory.history_loader hw (safe_of_check ok) be s plan valid covered start rs ready bias
  have agree := load_virtual ok be bias visible (by
    intro p hp
    have pos := List.count_pos_iff_mem.mpr hp
    rw [counts] at pos
    split at pos
    · rename_i mem
      exact forecast_covered w be _ plan covered rs ready p mem
    · omega)
  dsimp only
  rw [← eq]
  refine ⟨rfl, log, (reopen_virtual ok be visible).trans state, agree, ?_, ?_⟩
  · rw [← agree, memory_virtual ok]
    exact loaded
  · intro p
    simp only [visits, reopen_virtual ok be visible]
    exact counts p

end Relr.MappedHistory
