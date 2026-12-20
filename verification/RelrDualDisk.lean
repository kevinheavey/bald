import RelrDualCodec

/-!
Both tables live in the same mutable file, with a single dynamic region.
Read all four dynamic destinations before issuing writes. The new pair of
reservations may reuse either old table. The new tables cannot collide
with one another or with the directory. Only the two RELA value slots
and the new RELA payload are written after the RELR batch.
-/

namespace Relr.Dual

open History Refinement Store FileHistory MappedHistory Directory Mapping

structure Static (d : Layouts) : Prop where
  left : check 8 d.relr
  right : check 8 d.rela
  directory : Reserved d.region d.left
  separate : ∀ a ∈ d.relr.fields, ∀ b ∈ d.relr.fields, a ≠ b → Apart a 8 b 8

structure Allowed (d : Layouts) (e : Edit) : Prop where
  left : permitted 8 d.relr e.request
  right : available 8 d.rela e.address e.capacity
  stays : Keeps d.region d.left e.request
  outside : Apart (d.right.offset e.address) e.capacity d.region.start d.region.length
  separate : Apart (d.left.offset e.request.destination) (capacity 8 e.request)
    (d.right.offset e.address) e.capacity

structure Tags (d : Layouts) (f : File) : Prop where
  left : Tagged d.region d.left f
  addr : d.region.locate f 7 = some d.right.addrTag
  size : d.region.locate f 8 = some d.right.sizeTag

def disk (f : File) : Disk := ⟨f, true⟩

structure Ready (d : Layouts) (p : Plan) (f : File) : Prop where
  valid : Valid d p
  tags : Tags d f
  left : Visible 8 false d.relr (disk f)
  right : Visible 8 false d.rela (disk f)
  packed : reopen 8 false d.left (disk f) = Decisions.render 8 false p.relr
  explicit : (reopen 8 false d.right (disk f)).image.table = encodeRela p.rela

/-- A snapshot contains the two layouts resolved from *this* file.
Writers do not use offsets passed in from the static proof. -/
structure Snapshot where
  left : Layout
  right : Layout
  state : State
  rows : Rows

def cold (region : Region) (segments : List Segment) (size : Nat)
    (fields : List Nat) (f : File) : Option Snapshot := do
  let (l, s) ← Directory.parse region segments size fields f
  let addr ← region.locate f 7
  let len ← region.locate f 8
  let p := fetch 8 false f addr
  let n := fetch 8 false f len
  let o ← offsetOf segments p
  if o + n ≤ size then
    let rows ← decodeRela (read f o n)
    return ⟨l, { l with addrTag := addr, sizeTag := len }, s, rows⟩
  else none

def scan (d : Layouts) (f : File) := cold d.region d.relr.segments d.relr.size d.relr.fields f

variable {d : Layouts} {p : Plan} {f : File} {e : Edit}

theorem scan_exact (r : Ready d p f) :
    scan d f = some ⟨d.left, d.right, Decisions.render 8 false p.relr, p.rela⟩ := by
  have tags := Directory.parse_exact (s := disk f) (m := d.relr) r.tags.left rfl r.left
  obtain ⟨offset, fit⟩ := mapRange_sound (r.right rfl)
  change offsetOf d.relr.segments (fetch 8 false f d.right.addrTag) =
    d.right.offset (fetch 8 false f d.right.addrTag) at offset
  change d.right.offset (fetch 8 false f d.right.addrTag) +
    fetch 8 false f d.right.sizeTag ≤ d.relr.size at fit
  change Directory.parse d.region d.relr.segments d.relr.size d.relr.fields f = some (d.left, reopen 8 false d.left (disk f)) at tags
  have data := r.explicit
  simp only [reopen, disk, ite_true] at data
  simp only [scan, cold, tags, Option.bind_eq_bind, Option.bind_some, r.tags.addr, r.tags.size,
    offset, ite_eq_left fit, data, rela_roundtrip r.valid.bounded, r.packed]
  rfl

/-- Reason about the value slots as rows, independently of tag key
priority. In particular the four offsets are not assumed disjoint. -/
theorem position {z : Region} {k a : Nat} (found : z.locate f k = some a) :
    ∃ i < z.rows, a = z.start + 16*i + 8 := by
  suffices h : ∀ o n, slot f k o n = some a → ∃ i < n, a = o + 16*i + 8 from h _ _ found
  intro o n
  induction n generalizing o with
  | zero => simp [slot]
  | succ n ih =>
    rw [slot]
    split
    · simp
    split
    · intro h; exact ⟨0, by omega, (Option.some.inj h).symm⟩
    intro h
    obtain ⟨i, hi, eq⟩ := ih _ h
    exact ⟨i+1, by omega, by omega⟩

theorem distinct {z : Region} {k t a b : Nat}
    (ha : z.locate f k = some a) (hb : z.locate f t = some b) (ne : k ≠ t) :
    Apart a 8 b 8 := by
  suffices h : ∀ o n, slot f k o n = some a → slot f t o n = some b → Apart a 8 b 8 from
    h _ _ ha hb
  intro o n
  induction n generalizing o with
  | zero => simp [slot]
  | succ n ih =>
    intro h i
    rw [slot] at h i
    by_cases zero : fetch 8 false f o = 0
    · simp [zero] at h
    rw [ite_eq_right zero] at h i
    split at h <;> split at i
    · exact False.elim (ne (by omega))
    · have eq := Option.some.inj h
      obtain ⟨j, _, q⟩ := position (z := ⟨o+16,16*n⟩) (k := t) (f := f) (a := b)
        (by simpa [Region.locate, Region.rows] using i)
      simp only at q
      exact .inl (by omega)
    · have eq := Option.some.inj i
      obtain ⟨j, _, q⟩ := position (z := ⟨o+16,16*n⟩) (k := k) (f := f) (a := a)
        (by simpa [Region.locate, Region.rows] using h)
      simp only at q
      exact .inr (by omega)
    · exact ih _ h i

theorem stable {z : Region} {g : File} (k : Nat)
    (keys : ∀ i < z.rows, fetch 8 false g (z.start + 16*i) = fetch 8 false f (z.start + 16*i)) :
    z.locate g k = z.locate f k := by
  suffices h : ∀ o n, (∀ i < n, fetch 8 false g (o + 16*i) = fetch 8 false f (o + 16*i)) →
      slot g k o n = slot f k o n from h _ _ keys
  intro o n
  induction n generalizing o with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro same
    have head : fetch 8 false g o = fetch 8 false f o := by simpa using same 0 (by omega)
    have rest := ih (o + 16) (by
      intro i hi
      rw [show o + 16 + 16*i = o + 16*(i+1) by omega]
      exact same _ (by omega))
    simp only [slot, head, rest]

theorem inside {a n k tag : Nat} {z : Region}
    (out : Apart a n z.start z.length) (found : z.locate f k = some tag) :
    Apart a n tag 8 := by
  obtain ⟨i, hi, eq⟩ := position found
  unfold Region.rows at hi
  unfold Apart at *
  omega

def extra (d : Layouts) (e : Edit) (bs : List Nat) :=
  publication 8 false d.right e.address bs

theorem locate_extra (tags : Tags d f) (ok : Allowed d e) {bs : List Nat}
    (fit : bs.length ≤ e.capacity) :
    ∀ k, d.region.locate (queue f (extra d e bs)) k = d.region.locate f k := by
  intro k
  apply stable
  intro i hi
  apply congrArg (fun bytes => value (order false bytes))
  apply read_frame
  obtain ⟨u, _, a⟩ := position tags.addr
  obtain ⟨v, _, s⟩ := position tags.size
  have out := ok.outside
  unfold Region.rows at hi
  simp only [extra, publication, List.forall_mem_cons, word, word_size, List.not_mem_nil,
    false_implies, implies_true, and_true]
  unfold Apart at out
  exact ⟨by omega, by omega, by omega⟩

private theorem stable_right (tags : Tags d f) (ok : Allowed d e) {bs : List Nat}
    (fit : bs.length ≤ e.capacity) :
    Tags d (queue f (extra d e bs)) := by
  have all := locate_extra tags ok fit
  exact ⟨⟨(all _).trans tags.left.1, (all _).trans tags.left.2⟩,
    (all _).trans tags.addr, (all _).trans tags.size⟩

theorem preserve {a n : Nat} {bs : List Nat}
    (fit : bs.length ≤ e.capacity)
    (ac : Apart d.right.addrTag 8 a n) (sc : Apart d.right.sizeTag 8 a n)
    (pc : Apart (d.right.offset e.address) e.capacity a n) :
    read (queue f (extra d e bs)) a n = read f a n := by
  apply read_frame
  simp only [extra, publication, List.forall_mem_cons, word, word_size, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact ⟨ac, sc, by unfold Apart at pc; omega⟩

/-- Publishing the RELA table can destroy obsolete data of either
table. The current RELR tags, payload, application words and directory
keys are all preserved. -/
theorem install_rela (static : Static d) (ok : Allowed d e) (tags : Tags d f)
    (vis : Visible 8 false d.relr (disk f)) (valid : Valid d p)
    (opened : reopen 8 false d.left (disk f) = Decisions.render 8 false p.relr)
    (addr : fetch 8 false f d.left.addrTag = e.request.destination)
    (len : fetch 8 false f d.left.sizeTag ≤ capacity 8 e.request)
    (fit : (encodeRela p.rela).length ≤ e.capacity) :
    Ready d p (queue f (extra d e (encodeRela p.rela))) := by
  let bs := encodeRela p.rela
  let g := queue f (extra d e bs)
  have outside := ok.outside
  have keep (key a : Nat) (h : d.region.locate f key = some a) (k : key ≠ 7) (t : key ≠ 8) :
      fetch 8 false g a = fetch 8 false f a := by
    apply congrArg (fun bytes => value (order false bytes))
    exact preserve (d := d) (f := f) (e := e) fit (distinct tags.addr h (Ne.symm k))
      (distinct tags.size h (Ne.symm t)) (inside outside h)
  have h₁ := keep 36 _ tags.left.1 (by decide) (by decide)
  have h₂ := keep 35 _ tags.left.2 (by decide) (by decide)
  have h₃ : read g (d.left.offset e.request.destination) (fetch 8 false f d.left.sizeTag) =
      read f (d.left.offset e.request.destination) (fetch 8 false f d.left.sizeTag) := by
    have out : Apart (d.left.offset e.request.destination) (fetch 8 false f d.left.sizeTag)
        d.region.start d.region.length := by
      have ho := ok.stays.1
      unfold Apart at *
      omega
    apply preserve (e := e) fit
    · exact Or.symm (inside out tags.addr)
    · exact Or.symm (inside out tags.size)
    · have sep := ok.separate; unfold Apart at sep ⊢; omega
  have pubs := publish_exact (safe_of_check static.right) false f _
    (room_of_available static.right ok.right) fit
  have words : memory 8 false d.left g = memory 8 false d.left f :=
    congrArg (fun s : State => s.image.words) pubs
  have right := (publish_virtual static.right ok.right false f _ fit).1
  change Ready d p g
  refine ⟨valid, stable_right tags ok fit, ?_, right, ?_, congrArg (fun s : State => s.image.table) pubs⟩
  · intro _
    change mapRange d.relr.segments d.relr.size (fetch 8 false g d.left.addrTag)
        (fetch 8 false g d.left.sizeTag) = some (d.left.offset (fetch 8 false g d.left.addrTag))
    rw [h₁, h₂]
    exact vis rfl
  · rw [← opened]
    simp only [reopen, disk, ite_true, h₁, h₂, addr, h₃, words]

def packedStep (d : Layouts) (f : File) (e : Edit) :=
  FileHistory.step 8 false d.left (disk f) e.request

/-- Recover RELR destination and maximum size when a placement or
patch succeeded, without assuming a tag offset in the edited bytes. -/
theorem extent (static : Static d) (ok : Allowed d e) {n : Nat}
    (success : (packedStep d f e).2 = .published n) :
    fetch 8 false (packedStep d f e).1.bytes d.left.addrTag = e.request.destination ∧
    fetch 8 false (packedStep d f e).1.bytes d.left.sizeTag ≤ capacity 8 e.request := by
  let result := attempt 8 false (production 8) (reopen 8 false d.left (disk f))
    (command 8 d.left e.request)
  change result.2 = .published n at success
  have size : Atomic (reopen 8 false d.left (disk f)) result := atomic _ _ _ _ _
  rw [Atomic, success] at size
  have bound := published_size 8 false d.left (disk f) e.request success
  have fit := Nat.le_trans (Nat.le_of_eq size.1) bound
  have room : Room 8 d.left e.request.destination (capacity 8 e.request) := by
    have ready := ready_of_permitted static.left _ ok.left
    obtain ⟨⟨a, cmd⟩, _, _, _⟩ := e
    cases cmd with
    | absent => exact False.elim ok.stays.2
    | layout => exact ready.1
    | patch => exact ready
  have final (g : File) :=
    publish_tags (safe_of_check static.left) false g result.1.image.table room fit
  let table := result.1.image.table
  have tags (g : File) : let h := publish 8 false d.left g e.request.destination table
      fetch 8 false h.bytes d.left.addrTag = e.request.destination ∧
      fetch 8 false h.bytes d.left.sizeTag ≤ capacity 8 e.request :=
    ⟨(final g).1, Nat.le_trans (Nat.le_of_eq (final g).2) fit⟩
  change fetch 8 false (install 8 false d.left (disk f) e.request table result.2).bytes _ = _ ∧
    fetch 8 false (install 8 false d.left (disk f) e.request table result.2).bytes _ ≤ _
  rw [success]
  obtain ⟨⟨a, cmd⟩, _, _, _⟩ := e
  cases cmd with
  | absent => exact False.elim ok.stays.2
  | layout => exact tags _
  | patch => exact tags _

/-- The two lists of writes form one input to the scheduler. Both
payloads can be empty, in which case both size values still get written. -/
def combined (d : Layouts) (f : File) (e : Edit) (rows : Rows) : List Write :=
  issued 8 false d.left (disk f) e.request ++ putAll (extra d e (encodeRela rows))

theorem word_bytes (o x : Nat) :
    ∀ b ∈ (word 8 false o x).bytes, b < 256 := by
  simpa [serialize, word] using validBytes 8 false [x]

theorem combined_bound (static : Static d) (ok : Allowed d e) {rows : Rows}
    (fit : (encodeRela rows).length ≤ e.capacity) :
    InBounds d.left (combined d f e rows) := by
  have original := issued_bound (safe_of_check static.left) false (disk f) e.request
    (ready_of_permitted static.left e.request ok.left)
  have safe := safe_of_check static.right
  have room := room_of_available static.right ok.right
  have last : InBounds d.left (extra d e (encodeRela rows)) := by
    simp only [InBounds, extra, publication, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    refine ⟨⟨?_, word_bytes _ _⟩, ⟨?_, word_bytes _ _⟩, ?_, validBytes _ _ _⟩
    · simpa only [word, word_size] using! safe.addrFits
    · simpa only [word, word_size] using! safe.sizeFits
    · exact Nat.le_trans (Nat.add_le_add_left fit _) room.file
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact original w h
  · exact last w (List.mem_filter.mp h).1

theorem combined_ready (static : Static d) (ok : Allowed d e) (r : Ready d p f)
    {n : Nat} {q : Plan} (success : (packedStep d f e).2 = .published n)
    (opened : reopen 8 false d.left (packedStep d f e).1 = Decisions.render 8 false q.relr)
    (valid : Valid d q) (fit : (encodeRela q.rela).length ≤ e.capacity) :
    Ready d q (queue f (combined d f e q.rela)) := by
  let s := (packedStep d f e).1
  obtain ⟨tag, present⟩ := tagged_step (s := disk f) r.tags.left static.directory ok.stays rfl
  have loc := locate_step (s := disk f) r.tags.left static.directory ok.stays
  have tags : Tags d s.bytes := ⟨tag, (loc _).trans r.tags.addr, (loc _).trans r.tags.size⟩
  have vis : Visible 8 false d.relr s := (step_virtual static.left false (disk f)
    r.left e.request ok.left).1
  have eq : disk s.bytes = s := congrArg (Disk.mk s.bytes) (Eq.symm present)
  have next : queue f (issued 8 false d.left (disk f) e.request) = s.bytes :=
    issued_exact 8 false d.left (disk f) e.request
  obtain ⟨addr, len⟩ := extent static ok success
  rw [combined, queue_append, next, putAll_queue]
  exact install_rela static ok tags (by rw [eq]; exact vis) valid
    (by rw [eq]; exact opened) addr len fit

end Relr.Dual
