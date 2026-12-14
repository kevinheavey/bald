import RelrCodec

/-!
Byte-level semantics of an ELF write queue. Offsets refer to the physical
file, including bytes outside the published table. The file length is an
explicit parameter to admission. Values outside that length are arbitrary.
-/
namespace Relr.Store

abbrev File := Nat → Nat

structure Write where
  offset : Nat
  bytes : List Nat
  deriving DecidableEq

def read (f : File) (offset len : Nat) : List Nat :=
  (List.range len).map fun i => f (offset + i)

def applyWrite (f : File) (a : Write) : File := fun p =>
  if a.offset ≤ p then a.bytes[p - a.offset]?.getD (f p) else f p

def queue (f : File) (as : List Write) := as.foldl applyWrite f

/-- Atomic *preflight* policy. The lower-level store can make partial
progress before an error. Its success theorem requires valid ranges. -/
def commit (size : Nat) (f : File) (as : List Write) : File × Bool :=
  if as.all (fun a => decide (a.offset + a.bytes.length ≤ size)) then (queue f as, true)
  else (f, false)

theorem commit_ok {size : Nat} (f : File) {as : List Write}
    (h : ∀ a ∈ as, a.offset + a.bytes.length ≤ size) :
    commit size f as = (queue f as, true) := by
  simp [commit, List.all_eq_true, h]
  exact h

theorem commit_error {size : Nat} (f : File) {as : List Write}
    (h : ∃ a ∈ as, size < a.offset + a.bytes.length) :
    commit size f as = (f, false) := by
  obtain ⟨a, ha, bad⟩ := h
  simp only [commit, List.all_eq_true, decide_eq_true_eq]
  exact if_neg (fun ok => Nat.not_le_of_gt bad (ok a ha))

@[simp] theorem queue_nil (f : File) : queue f [] = f := rfl

theorem queue_cons (f : File) (a : Write) (as : List Write) :
    queue f (a :: as) = queue (applyWrite f a) as := rfl

theorem queue_append (f : File) (as bs : List Write) :
    queue f (as ++ bs) = queue (queue f as) bs := List.foldl_append _ _ _ _

theorem unchanged (f : File) (a : Write) (p : Nat)
    (h : p < a.offset ∨ a.offset + a.bytes.length ≤ p) : applyWrite f a p = f p := by
  unfold applyWrite
  split
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  · rfl

theorem changed (f : File) (a : Write) (p : Nat)
    (h : a.offset ≤ p ∧ p < a.offset + a.bytes.length) :
    applyWrite f a p = a.bytes[p - a.offset]'(by omega) := by
  rw [applyWrite, if_pos h.1, List.getElem?_eq_getElem (by omega)]
  rfl

@[simp] theorem read_length (f : File) (o n : Nat) : (read f o n).length = n := by
  simp [read]

theorem read_at (f : File) (o n i : Nat) (h : i < (read f o n).length) :
    (read f o n)[i] = f (o + i) := by
  simp [read]

@[simp] theorem read_write (f : File) (a : Write) :
    read (applyWrite f a) a.offset a.bytes.length = a.bytes := by
  apply List.ext_getElem (read_length _ _ _)
  intro i hi hj
  rw [read_at, changed _ _ _ (by omega)]
  congr 1 <;> omega

theorem read_disjoint (f : File) (a : Write) (o n : Nat)
    (h : a.offset + a.bytes.length ≤ o ∨ o + n ≤ a.offset) :
    read (applyWrite f a) o n = read f o n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [read_at, read_at]
  rw [read_length] at hi
  exact unchanged _ _ _ (by omega)

@[simp] theorem word_size (w x : Nat) (be : Bool) : (order be (octets w x)).length = w := by
  simpa [serialize] using byteSize w be [x]

theorem read_word (f : File) (o w x : Nat) (be : Bool) (fit : x < 256 ^ w) :
    value (order be (read (applyWrite f ⟨o, order be (octets w x)⟩) o w)) = x := by
  have back := read_write f ⟨o, order be (octets w x)⟩
  simp only [word_size] at back
  rw [back]
  have h := readSerialized w be [x] (by simp [fit])
  simpa [serialize, readWords, List.take_of_length_le (show (order be (octets w x)).length ≤ w by simp)] using h


/-- At a given byte, preserve the entire stream of writes. This is
strictly stronger than checking only the final value. -/
def hit (p : Nat) (a : Write) : Option Nat :=
  if a.offset ≤ p then a.bytes[p - a.offset]? else none

def events (p : Nat) (as : List Write) := as.filterMap (hit p)

theorem miss (p : Nat) (a : Write) : hit p a = none ↔
    p < a.offset ∨ a.offset + a.bytes.length ≤ p := by
  unfold hit
  split
  · rw [List.getElem?_eq_none_iff]
    omega
  · simp_all

theorem last_byte (f : File) (as : List Write) (p : Nat) :
    queue f as p = (events p as).getLast?.getD (f p) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    rw [queue_cons, ih]
    have effect : applyWrite f a p = (hit p a).getD (f p) := by
      unfold applyWrite hit
      split <;> rfl
    rw [effect, events, events, List.filterMap_cons]
    cases hit p a <;> simp [List.getLast?_cons]

theorem frame (f : File) (as : List Write) (p : Nat)
    (h : ∀ a ∈ as, p < a.offset ∨ a.offset + a.bytes.length ≤ p) :
    queue f as p = f p := by
  have empty : events p as = [] :=
    List.filterMap_eq_nil.mpr (fun a ha => (miss _ _).mpr (h a ha))
  rw [last_byte, empty]
  rfl

theorem read_frame (f : File) (as : List Write) (o n : Nat)
    (h : ∀ a ∈ as, a.offset + a.bytes.length ≤ o ∨ o + n ≤ a.offset) :
    read (queue f as) o n = read f o n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [read_at, read_at]
  rw [read_length] at hi
  apply frame
  intro a ha
  specialize h a ha
  omega

theorem read_last (f : File) (before after : List Write) (a : Write)
    (h : ∀ b ∈ after, b.offset + b.bytes.length ≤ a.offset ∨
        a.offset + a.bytes.length ≤ b.offset) :
    read (queue f (before ++ a :: after)) a.offset a.bytes.length = a.bytes := by
  rw [queue_append, queue_cons, read_frame _ _ _ _ h, read_write]

/-- Reopen an arbitrarily placed, padded table from physical file bytes.
Earlier writes can overlap it in any way. -/
theorem reopen_table (f : File) (before after : List Write) (o w : Nat)
    (hw : w = 4 ∨ w = 8) (be : Bool) (xs : List Nat)
    (hs : xs.Pairwise (· < ·)) (he : ∀ x ∈ xs, x % 2 = 0)
    (hf : ∀ x ∈ xs, x < 256 ^ w) (padding : Nat)
    (h : ∀ b ∈ after, b.offset + b.bytes.length ≤ o ∨
        o + (emit w be xs padding).length ≤ b.offset) :
    let table := emit w be xs padding
    let file := queue f (before ++ ⟨o, table⟩ :: after)
    readWire w be (read file o table.length) = xs := by
  exact (congrArg (readWire w be) (read_last f before after ⟨o, emit w be xs padding⟩ h)).trans
    (wireRoundTrip w hw be xs hs he hf padding)

/-!
Model the sorted range sweep in bald-elf-replace-elf's Writes::store.
The identities are original queue indices. Each time a start falls
below the previous maximum end, flag the new write and just one old
write. A start below the maximum implies that the maximum is positive,
so the initial placeholder index for 'furthest' is never marked.
-/
abbrev Buffer := Nat → Write

def stop (a : Write) := a.offset + a.bytes.length

structure Sweep where
  reach : Nat
  furthest : Nat
  blocked : List Nat

def start : Sweep := ⟨0, 0, []⟩

def scan (buf : Buffer) (s : Sweep) (i : Nat) : Sweep :=
  let blocked := if (buf i).offset < s.reach then i :: s.furthest :: s.blocked else s.blocked
  if s.reach < stop (buf i) then ⟨stop (buf i), i, blocked⟩
  else ⟨s.reach, s.furthest, blocked⟩

def touches (a : Write) (p : Nat) := a.offset ≤ p ∧ p < stop a

/-- No other write may touch even one byte of an unflagged write. -/
def Isolated (buf : Buffer) (ids blocked : List Nat) :=
  ∀ i ∈ ids, i ∉ blocked → ∀ j ∈ ids, i ≠ j →
    ∀ p, touches (buf i) p → touches (buf j) p → False

private structure Inv (buf : Buffer) (s : Sweep) (seen : List Nat) : Prop where
  bound : ∀ i ∈ seen, stop (buf i) ≤ s.reach
  witness : 0 < s.reach → s.furthest ∈ seen ∧ stop (buf s.furthest) = s.reach
  alone : Isolated buf seen s.blocked

private theorem advance (buf : Buffer) (s : Sweep) (i : Nat) (seen : List Nat)
    (h : Inv buf s seen) (order : ∀ j ∈ seen, (buf j).offset ≤ (buf i).offset) :
    Inv buf (scan buf s i) (i :: seen) := by
  have blocked : (scan buf s i).blocked =
      if (buf i).offset < s.reach then i :: s.furthest :: s.blocked else s.blocked := by
    simp only [scan]
    split <;> rfl
  constructor
  · intro j hj
    rw [List.mem_cons] at hj
    simp only [scan]
    split
    · rcases hj with rfl | hj
      · exact Nat.le_refl _
      exact Nat.le_trans (h.bound j hj) (Nat.le_of_lt (by assumption))
    · rcases hj with rfl | hj
      · exact Nat.le_of_not_gt (by assumption)
      exact h.bound j hj
  · simp only [scan]
    split
    · exact fun _ => ⟨List.mem_cons_self _ _, rfl⟩
    · intro pos
      obtain ⟨past, eq⟩ := h.witness pos
      exact ⟨List.mem_cons_of_mem _ past, eq⟩
  · rw [blocked]
    intro j hj free k hk ne p tj tk
    rw [List.mem_cons] at hj hk
    have old : j ∉ s.blocked := by
      split at free
      · exact fun hj => free (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
      · exact free
    rcases hj with rfl | hj
    · rcases hk with rfl | hk
      · exact ne rfl
      have met : (buf j).offset < s.reach :=
        Nat.lt_of_le_of_lt tj.1 (Nat.lt_of_lt_of_le tk.2 (h.bound k hk))
      rw [if_pos met] at free
      exact free (List.mem_cons_self _ _)
    rcases hk with rfl | hk
    · have met : (buf k).offset < s.reach :=
        Nat.lt_of_le_of_lt tk.1 (Nat.lt_of_lt_of_le tj.2 (h.bound j hj))
      obtain ⟨past, eq⟩ := h.witness (Nat.zero_lt_of_lt met)
      rw [if_pos met] at free
      have distinct : j ≠ s.furthest := by
        intro e
        exact free (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e)))
      exact h.alone j hj old s.furthest past distinct p tj
        ⟨Nat.le_trans (order _ past) tk.1, by rw [eq]; exact Nat.lt_of_lt_of_le tj.2 (h.bound _ hj)⟩
    · exact h.alone j hj old k hk ne p tj tk


private theorem sweep_inv (buf : Buffer) (s : Sweep) (seen ids : List Nat)
    (h : Inv buf s seen) (order : ∀ j ∈ seen, ∀ i ∈ ids, (buf j).offset ≤ (buf i).offset)
    (sorted : ids.Pairwise (fun i j => (buf i).offset ≤ (buf j).offset)) :
    Inv buf (ids.foldl (scan buf) s) (ids.reverse ++ seen) := by
  induction ids generalizing s seen with
  | nil => exact h
  | cons i ids ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    apply ih _ _ (advance _ _ _ _ h (fun j hj => order j hj i (List.mem_cons_self _ _))) _ tail
    intro j hj k hk
    rcases List.mem_cons.mp hj with rfl | past
    · exact head k hk
    exact order j past k (List.mem_cons_of_mem _ hk)

def flags (buf : Buffer) (byPlace : List Nat) :=
  (byPlace.foldl (scan buf) start).blocked

/-- Only the ordering of starts matters. Ties can break either way.
This also handles intervals nested within others and empty writes. -/
theorem sweep_sound (buf : Buffer) (ids byPlace : List Nat) (perm : byPlace.Perm ids)
    (sorted : byPlace.Pairwise (fun i j => (buf i).offset ≤ (buf j).offset)) :
    Isolated buf ids (flags buf byPlace) := by
  have init : Inv buf start [] := by constructor <;> simp [Isolated, start]
  have safe := (sweep_inv buf start [] byPlace init (by simp) sorted).alone
  have inside (i : Nat) (hi : i ∈ ids) : i ∈ byPlace.reverse ++ [] := by
    simpa using perm.mem_iff.mpr hi
  exact fun i hi free j hj ne => safe i (inside i hi) free j (inside j hj) ne

def apart (ids blocked : List Nat) := ids.filter (fun i => decide (i ∉ blocked))

def met (ids blocked : List Nat) := ids.filter (fun i => decide (i ∈ blocked))

private theorem idle (p : Nat) (a : Write) : hit p a = none ↔ ¬touches a p := by
  rw [miss]
  unfold touches stop
  omega

/-- The fast part of the partition writes this byte at most once.
Moving it before the serial part preserves the event stream. -/
private theorem partition_events (buf : Buffer) (p : Nat) (ids blocked : List Nat)
    (unique : ids.Nodup) (safe : Isolated buf ids blocked) :
    let left := events p ((apart ids blocked).map buf)
    let right := events p ((met ids blocked).map buf)
    left.length ≤ 1 ∧ left ++ right = events p (ids.map buf) := by
  induction ids with
  | nil => exact ⟨by simp [events, apart], rfl⟩
  | cons i ids ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp unique
    have later (j) (hj : j ∈ ids) := List.mem_cons_of_mem i hj
    have tail : Isolated buf ids blocked :=
      fun j hj hj' k hk => safe j (later _ hj) hj' k (later _ hk)
    obtain ⟨count, eq⟩ := ih nodup tail
    have here := List.mem_cons_self i ids
    have alone (active : touches (buf i) p) :
        events p ((apart ids blocked).map buf) = [] := by
      rw [events, List.filterMap_map, List.filterMap_eq_nil]
      intro j hj
      obtain ⟨mem, free⟩ := List.mem_filter.mp hj
      have ne : j ≠ i := by rintro rfl; contradiction
      exact (idle p (buf j)).mpr fun tj =>
        safe j (later j mem) (of_decide_eq_true free) i here ne p tj active
    by_cases flag : i ∈ blocked
    · have a : apart (i :: ids) blocked = apart ids blocked := by simp [apart, flag]
      have m : met (i :: ids) blocked = i :: met ids blocked := by simp [met, flag]
      rw [a, m]
      refine ⟨count, ?_⟩
      by_cases active : touches (buf i) p
      · rw [alone active, List.nil_append] at eq ⊢
        simp only [List.map_cons, events, List.filterMap_cons]
        unfold events at eq
        rw [eq]
      · simp only [List.map_cons, events, List.filterMap_cons, (idle p (buf i)).mpr active]
        exact eq
    · have a : apart (i :: ids) blocked = i :: apart ids blocked := by simp [apart, flag]
      have m : met (i :: ids) blocked = met ids blocked := by simp [met, flag]
      rw [a, m]
      constructor
      · by_cases active : touches (buf i) p
        · have none := alone active
          unfold events at none
          simp only [List.map_cons, events, List.filterMap_cons, none]
          cases hit p (buf i) <;> simp
        · simp only [List.map_cons, events, List.filterMap_cons, (idle p (buf i)).mpr active]
          exact count
      · simp only [List.map_cons, events, List.filterMap_cons]
        unfold events at eq
        cases hit p (buf i) <;> simp only [List.cons_append, eq]


/-- Each piece starts at the previous offset plus the fixed stride.
The last piece may be shorter. Use a single piece for stride zero. -/
def pieces (stride o : Nat) (bs : List Nat) : List Write :=
  if bs.isEmpty then []
  else if stride = 0 ∨ bs.length ≤ stride then [⟨o, bs⟩]
  else ⟨o, bs.take stride⟩ :: pieces stride (o + stride) (bs.drop stride)
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

private theorem split_events (p o : Nat) (xs ys : List Nat) :
    events p [⟨o, xs⟩, ⟨o + xs.length, ys⟩] = events p [⟨o, xs ++ ys⟩] := by
  by_cases lo : o ≤ p
  · by_cases hi : o + xs.length ≤ p
    · simp only [events, List.filterMap_cons, hit, if_pos lo, if_pos hi,
        List.getElem?_append_right (show xs.length ≤ p - o by omega),
        List.getElem?_eq_none (show xs.length ≤ p - o by omega), Nat.sub_sub]
    · simp only [events, List.filterMap_cons, hit, if_pos lo, if_neg hi,
        List.getElem?_append_left (show p - o < xs.length by omega)]
  · simp [events, hit, lo, show ¬o + xs.length ≤ p by omega]

theorem pieces_events (p stride o : Nat) (bs : List Nat) :
    events p (pieces stride o bs) = events p [⟨o, bs⟩] := by
  rw [pieces]
  split
  · rename_i empty
    rw [List.isEmpty_iff] at empty
    subst bs
    simp [events, hit]
  split
  · rfl
  · rename_i split
    have step := split_events p o (bs.take stride) (bs.drop stride)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at step
    rw [← step]
    have ih := pieces_events p stride (o + stride) (bs.drop stride)
    unfold events at ih
    simp only [events, List.filterMap_cons]
    simp only [List.filterMap_cons] at ih
    rw [ih]
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

theorem pieces_bound (stride o size : Nat) (bs : List Nat) (h : o + bs.length ≤ size) :
    ∀ a ∈ pieces stride o bs, stop a ≤ size := by
  rw [pieces]
  split
  · simp
  split
  · simpa [stop] using h
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | later
    · simp only [stop, List.length_take]
      omega
    · exact pieces_bound stride (o + stride) size (bs.drop stride)
        (by rw [List.length_drop]; omega) a later
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

def splitAll (stride : Nat) (as : List Write) :=
  as.bind (fun a => pieces stride a.offset a.bytes)

theorem events_append (p : Nat) (xs ys : List Write) :
    events p (xs ++ ys) = events p xs ++ events p ys :=
  List.filterMap_append _ _ _

theorem splitAll_events (p stride : Nat) (as : List Write) :
    events p (splitAll stride as) = events p as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [splitAll, List.bind_cons, events_append, pieces_events]
    unfold splitAll at ih
    rw [ih]
    exact (events_append p [a] as).symm

/-- The identities are indices into the original queue. The placeholder
is inaccessible for every permutation of the actual index range. -/
def buffer (ws : List Write) : Buffer := fun i => ws[i]?.getD ⟨0, []⟩

@[simp] theorem index_order (ws : List Write) :
    (List.range ws.length).map (buffer ws) = ws := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [buffer, List.getElem?_eq_getElem hj]

def fast (ws : List Write) (byPlace : List Nat) (stride : Nat) :=
  splitAll stride ((apart (List.range ws.length) (flags (buffer ws) byPlace)).map (buffer ws))

def serial (ws : List Write) (byPlace : List Nat) :=
  (met (List.range ws.length) (flags (buffer ws) byPlace)).map (buffer ws)

def Sorted (ws : List Write) (byPlace : List Nat) :=
  byPlace.Pairwise (fun i j => (buffer ws i).offset ≤ (buffer ws j).offset)

/-- The fast workers never both target a common byte. This holds for
any piece size and any tie order of the unstable sort. -/
theorem fast_isolated (ws : List Write) (byPlace : List Nat)
    (perm : byPlace.Perm (List.range ws.length)) (sorted : Sorted ws byPlace)
    (stride p : Nat) :
    (events p (fast ws byPlace stride)).length ≤ 1 := by
  rw [fast, splitAll_events]
  exact (partition_events _ p _ _ (List.nodup_range _)
    (sweep_sound _ _ _ perm sorted)).1

private theorem perm_short {xs ys : List Nat} (perm : xs.Perm ys)
    (short : ys.length ≤ 1) : xs = ys := by
  cases ys with
  | nil => exact perm.eq_nil
  | cons y ys =>
    cases ys with
    | nil => exact List.Perm.eq_singleton perm
    | cons => simp at short

theorem scheduled_events (ws : List Write) (byPlace : List Nat)
    (perm : byPlace.Perm (List.range ws.length)) (sorted : Sorted ws byPlace)
    (stride : Nat) (schedule : List Write) (parallel : schedule.Perm (fast ws byPlace stride))
    (p : Nat) :
    events p (schedule ++ serial ws byPlace) = events p ws := by
  have moved : events p schedule = events p (fast ws byPlace stride) :=
    perm_short (parallel.filterMap (hit p)) (fast_isolated ws byPlace perm sorted stride p)
  rw [events_append, moved, fast, serial, splitAll_events]
  have same := (partition_events (buffer ws) p _ _ (List.nodup_range _)
    (sweep_sound _ _ _ perm sorted)).2
  rw [same, index_order]

/-- For any parallel order of the chunks, followed by the writes that
met in the original order, the result agrees everywhere with one serial
pass over the input. This is an extensional scheduling result. Actual
pointer writes also require valid buffers, ranges and nonwrapping ends. -/
theorem scheduled (f : File) (ws : List Write) (byPlace : List Nat)
    (perm : byPlace.Perm (List.range ws.length)) (sorted : Sorted ws byPlace)
    (stride : Nat) (schedule : List Write) (parallel : schedule.Perm (fast ws byPlace stride)) :
    queue f (schedule ++ serial ws byPlace) = queue f ws := by
  funext p
  rw [last_byte, last_byte, scheduled_events ws byPlace perm sorted stride schedule parallel]


/-- Low-level execution stops at the first invalid range in this order.
In a concurrent failure, model completed independent copies first, then
the failing piece. Any unstarted pieces may remain in the suffix. -/
def store (size : Nat) : File → List Write → File × Bool
  | f, [] => (f, true)
  | f, a :: as =>
    if stop a ≤ size then store size (applyWrite f a) as
    else (f, false)

theorem store_success (size : Nat) (f : File) (ws : List Write) :
    store size f ws = (queue f ws, true) ↔ ∀ a ∈ ws, stop a ≤ size := by
  induction ws generalizing f with
  | nil => simp [store]
  | cons a as ih =>
    rw [store, queue_cons, List.forall_mem_cons]
    split
    · rename_i good
      simp [good, ih]
    · rename_i bad
      simp [bad]

theorem store_error (size : Nat) (f : File) (ws : List Write) (g : File) :
    store size f ws = (g, false) ↔
      ∃ before a after, ws = before ++ a :: after ∧
        (∀ b ∈ before, stop b ≤ size) ∧ size < stop a ∧ g = queue f before := by
  constructor
  · induction ws generalizing f with
    | nil => simp [store]
    | cons a as ih =>
      rw [store]
      split
      · rename_i ok
        intro h
        obtain ⟨left, b, right, eq, good, bad, file⟩ := ih _ h
        exact ⟨a :: left, b, right, by rw [eq]; rfl, List.forall_mem_cons.mpr ⟨ok, good⟩, bad, file⟩
      · rename_i bad
        intro eq
        exact ⟨[], a, as, rfl, by simp, Nat.lt_of_not_ge bad, (congrArg Prod.fst eq).symm⟩
  · rintro ⟨before, a, after, rfl, good, bad, rfl⟩
    induction before generalizing f with
    | nil => simp [store, Nat.not_le_of_gt bad]
    | cons b bs ih =>
      obtain ⟨ok, rest⟩ := List.forall_mem_cons.mp good
      rw [List.cons_append, store, if_pos ok, queue_cons]
      exact ih _ rest

/-- The end of every chunk and every serial write fits a file
whenever all unsplit writes fit. -/
theorem scheduled_bound {size : Nat} (ws : List Write) (byPlace : List Nat)
    (stride : Nat) (schedule : List Write) (parallel : schedule.Perm (fast ws byPlace stride))
    (fit : ∀ a ∈ ws, stop a ≤ size) :
    ∀ a ∈ schedule ++ serial ws byPlace, stop a ≤ size := by
  have original (i) (hi : i ∈ List.range ws.length) : stop (buffer ws i) ≤ size := by
    apply fit
    have h := List.mem_map_of_mem (buffer ws) hi
    rw [index_order] at h
    exact h
  intro a ha
  rcases List.mem_append.mp ha with left | right
  · obtain ⟨b, hb, piece⟩ := List.mem_bind.mp (parallel.mem_iff.mp left)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact pieces_bound stride _ size _ (original i (List.mem_filter.mp hi).1) a piece
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp right
    exact original i (List.mem_filter.mp hi).1

theorem store_scheduled (size : Nat) (f : File) (ws : List Write) (byPlace : List Nat)
    (perm : byPlace.Perm (List.range ws.length)) (sorted : Sorted ws byPlace)
    (stride : Nat) (schedule : List Write) (parallel : schedule.Perm (fast ws byPlace stride))
    (fit : ∀ a ∈ ws, stop a ≤ size) :
    store size f (schedule ++ serial ws byPlace) = commit size f ws := by
  rw [(store_success _ _ _).mpr (scheduled_bound ws byPlace stride schedule parallel fit),
    scheduled f ws byPlace perm sorted stride schedule parallel, commit_ok f fit]


/-!
A large parallel write replay can be checked without expanding millions
of list cells. Split the Rust image at every source boundary and supply
the length and byte of each constant output run. Check that no write
cuts a run and evaluate the color once per run. The resulting certificate
covers the complete image, including all gaps and the last partial piece.
-/
structure Fill where
  offset : Nat
  len : Nat
  byte : Nat

def Fill.write (a : Fill) : Write := ⟨a.offset, List.replicate a.len a.byte⟩

def uniform (lo hi : Nat) (as : List Fill) := as.all fun a =>
  decide (a.offset + a.len ≤ lo ∨ hi ≤ a.offset ∨ (a.offset ≤ lo ∧ hi ≤ a.offset + a.len))

def color (lo : Nat) (initial : Nat) (as : List Fill) := as.foldl
  (fun prev a => if a.offset ≤ lo ∧ lo < a.offset + a.len then a.byte else prev) initial

private theorem same_color {lo hi : Nat} (as : List Fill) (ok : uniform lo hi as)
    (p : Nat) (hp : lo ≤ p ∧ p < hi) (f : File) :
    queue f (as.map Fill.write) p = color lo (f p) as := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [uniform, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.map_cons, queue_cons, ih ok.2]
    have step : applyWrite f a.write p =
        if a.offset ≤ lo ∧ lo < a.offset + a.len then a.byte else f p := by
      have cut := ok.1
      split
      · rw [changed _ _ _ (by simp only [Fill.write, List.length_replicate]; omega)]
        exact List.getElem_replicate _ _
      · exact unchanged _ _ _ (by simp only [Fill.write, List.length_replicate]; omega)
    rw [step]
    rfl

def spans : List (Nat × Nat) → List Nat
  | [] => []
  | (n, b) :: rest => List.replicate n b ++ spans rest

def certifies (initial : Nat) (as : List Fill) (size : Nat) : Nat → List (Nat × Nat) → Bool
  | lo, [] => lo == size
  | lo, (n, b) :: rest =>
    n != 0 && b == color lo initial as && uniform lo (lo + n) as &&
      certifies initial as size (lo + n) rest

private theorem read_append (f : File) (o n m : Nat) :
    read f o (n + m) = read f o n ++ read f (o + n) m := by
  simp [read, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

private theorem certificate (initial : Nat) (as : List Fill) (size lo : Nat)
    (runs : List (Nat × Nat)) (ok : certifies initial as size lo runs) :
    lo ≤ size ∧ read (queue (fun _ => initial) (as.map Fill.write)) lo (size - lo) = spans runs := by
  induction runs generalizing lo with
  | nil =>
    simp [certifies] at ok
    simp [ok, spans, read]
  | cons a rest ih =>
    obtain ⟨n, b⟩ := a
    simp only [certifies, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨_, rfl⟩, clear⟩, later⟩ := ok
    obtain ⟨bound, restEq⟩ := ih _ later
    refine ⟨by omega, ?_⟩
    rw [show size - lo = n + (size - (lo + n)) by omega, read_append, spans, restEq]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [read_at, List.getElem_replicate]
    rw [read_length] at hi
    exact same_color as clear (lo + i) (by omega) (fun _ => initial)

theorem certificate_sound (initial : Nat) (as : List Fill) (size : Nat)
    (runs : List (Nat × Nat)) (ok : certifies initial as size 0 runs) :
    read (queue (fun _ => initial) (as.map Fill.write)) 0 size = spans runs := by
  exact (certificate initial as size 0 runs ok).2


/-- Writes::put discards zero-length writes, even at a file offset
beyond the output. They have no effect on the serial specification. -/
def putAll (ws : List Write) := ws.filter (fun a => !a.bytes.isEmpty)

theorem putAll_queue (f : File) (ws : List Write) : queue f (putAll ws) = queue f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons a as ih =>
    by_cases nil : a.bytes = []
    · have same : applyWrite f a = f := by
        funext p
        exact unchanged f a p (by rw [nil, List.length_nil]; omega)
      have skip : putAll (a :: as) = putAll as := by simp [putAll, nil]
      rw [skip, queue_cons, same, ih]
    · have keep : putAll (a :: as) = a :: putAll as := by simp [putAll, nil]
      rw [keep, queue_cons, queue_cons, ih]

private theorem event_bound (size : Nat) (ws : List Write) (pos : ∀ a ∈ ws, a.bytes ≠ []) :
    (∀ a ∈ ws, stop a ≤ size) ↔ ∀ p, size ≤ p → events p ws = [] := by
  constructor
  · intro fit p hp
    apply List.filterMap_eq_nil.mpr
    intro a ha
    exact (miss p a).mpr (Or.inr (Nat.le_trans (fit a ha) hp))
  · intro empty a ha
    by_cases ok : stop a ≤ size
    · exact ok
    have len := List.length_pos.mpr (pos a ha)
    have last := List.filterMap_eq_nil.mp (empty (stop a - 1) (by omega)) a ha
    exfalso
    apply (idle _ _).mp last
    unfold touches stop
    omega

/-- The complete schedule succeeds exactly when all nonempty requests
fit, independently of how the chunks were ordered. The failure image
may still depend on that order. -/
theorem admission (size : Nat) (f : File) (requests : List Write) (byPlace : List Nat)
    (perm : byPlace.Perm (List.range (putAll requests).length))
    (sorted : Sorted (putAll requests) byPlace) (stride : Nat) (schedule : List Write)
    (parallel : schedule.Perm (fast (putAll requests) byPlace stride)) :
    (store size f (schedule ++ serial (putAll requests) byPlace)).2 = true ↔
      ∀ a ∈ requests, a.bytes ≠ [] → stop a ≤ size := by
  have pos : ∀ a ∈ putAll requests, a.bytes ≠ [] := by
    intro a ha
    simpa using (List.mem_filter.mp ha).2
  have success (ws : List Write) :
      (store size f ws).2 = true ↔ ∀ a ∈ ws, stop a ≤ size := by
    induction ws generalizing f with
    | nil => simp [store]
    | cons a ws ih =>
      rw [store, List.forall_mem_cons]
      split <;> simp_all only [ih, true_and, false_and, Bool.false_eq_true]
  rw [success]
  constructor
  · intro good
    have fit : ∀ a ∈ putAll requests, stop a ≤ size := by
      apply (event_bound size _ pos).mpr
      intro p hp
      rw [← scheduled_events _ _ perm sorted _ _ parallel]
      apply List.filterMap_eq_nil.mpr
      exact fun a ha => (miss p a).mpr (.inr (Nat.le_trans (good a ha) hp))
    exact fun a ha ne => fit a (List.mem_filter.mpr ⟨ha, by simpa using ne⟩)
  · intro good
    apply scheduled_bound _ _ _ _ parallel
    exact fun a ha => good a (List.mem_filter.mp ha).1 (pos a ha)


/-- Concrete replay order used for small queues in RelrWrites.lean.
Any starts-sorted permutation can be used in the general theorem. -/
def byOffset (ws : List Write) :=
  (List.range ws.length).mergeSort (fun i j => decide ((buffer ws i).offset ≤ (buffer ws j).offset))

theorem offsets_sorted (ws : List Write) : Sorted ws (byOffset ws) := by
  have h := List.mergeSort_sorted
    (le := fun i j => decide ((buffer ws i).offset ≤ (buffer ws j).offset))
    (by intro i j k; simp; omega) (by intro i j; simp; omega) (List.range ws.length)
  simpa [Sorted, byOffset] using h

def replay (size stride : Nat) (f : File) (requests : List Write) : File × Bool :=
  let ws := putAll requests
  let ids := byOffset ws
  store size f (fast ws ids stride ++ serial ws ids)

/-- Publishing a private candidate only on success is equivalent to
preflight followed by serial replay. This policy deliberately discards
the partial output described by store_error. -/
def staged (f : File) (result : File × Bool) : File × Bool :=
  if result.2 then result else (f, false)

theorem staged_replay (size stride : Nat) (f : File) (requests : List Write) :
    staged f (replay size stride f requests) = commit size f (putAll requests) := by
  have perm : (byOffset (putAll requests)).Perm (List.range (putAll requests).length) :=
    List.mergeSort_perm _ _
  have sorted := offsets_sorted (putAll requests)
  by_cases valid : ∀ a ∈ putAll requests, stop a ≤ size
  · have ok : replay size stride f requests = commit size f (putAll requests) :=
      store_scheduled size f _ _ perm sorted stride _ (List.Perm.refl _) valid
    rw [ok, commit_ok f valid]
    rfl
  · have fail : ¬(replay size stride f requests).2 = true := by
      intro h
      have fit := (admission size f requests _ perm sorted stride _ (List.Perm.refl _)).mp h
      apply valid
      intro a ha
      obtain ⟨mem, ne⟩ := List.mem_filter.mp ha
      exact fit a mem (by simpa using ne)
    rw [staged, if_neg fail]
    simp only [commit, List.all_eq_true, decide_eq_true_eq]
    exact (if_neg valid).symm

/-- End-to-end statement for a full-file certificate. Verify a compressed
output against the original requests and read back the complete bytes
after any valid dispatch of the physical queue. -/
theorem parallel_certificate (initial size : Nat) (as : List Fill) (runs : List (Nat × Nat))
    (ok : certifies initial as size 0 runs)
    (fit : ∀ a ∈ as, a.offset + a.len ≤ size)
    (byPlace : List Nat) (perm : byPlace.Perm (List.range (as.map Fill.write).length))
    (sorted : Sorted (as.map Fill.write) byPlace)
    (stride : Nat) (schedule : List Write) (parallel : schedule.Perm (fast (as.map Fill.write) byPlace stride)) :
    let result := store size (fun _ => initial) (schedule ++ serial (as.map Fill.write) byPlace)
    result.2 = true ∧ read result.1 0 size = spans runs := by
  have valid : ∀ a ∈ as.map Fill.write, stop a ≤ size := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simpa only [stop, Fill.write, List.length_replicate] using fit b hb
  rw [store_scheduled _ _ _ _ perm sorted stride schedule parallel valid, commit_ok _ valid]
  exact ⟨rfl, certificate_sound _ _ _ _ ok⟩

end Relr.Store
