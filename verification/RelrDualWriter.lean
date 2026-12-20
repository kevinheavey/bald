import RelrDual

/-!
Refinement to the full rebuild order of bald-elf-replace-tables. The
payload goes first, followed by DT_RELA, DT_RELASZ and optional
DT_RELACOUNT. Only symbol-free relative records are supported here, so
the stable partition leaves every row in place and its split is the end.
-/
namespace Relr.Dual.Rebuild

open Store FileHistory History Refinement MappedHistory Directory

def countKey : Nat := 0x6ffffff9

def Counter (d : Layouts) (f : File) (atSlot : Option Nat) (rows : Rows) : Prop :=
  d.region.locate f countKey = atSlot ∧ ∀ o, atSlot = some o → fetch 8 false f o = rows.length

def countWrite (rows : Rows) : Option Nat → List Write
  | none => []
  | some o => [word 8 false o rows.length]

def rebuild (l : Layout) (e : Edit) (rows : Rows) (atSlot : Option Nat) :=
  let raw := encodeRela rows
  putAll ([⟨l.offset e.address, raw⟩, word 8 false l.addrTag e.address,
    word 8 false l.sizeTag raw.length] ++ countWrite rows atSlot)

private def Split (a b : Write) := Apart a.offset a.bytes.length b.offset b.bytes.length

private theorem commute (f : File) (a b : Write) (away : Split a b) :
    applyWrite (applyWrite f a) b = applyWrite (applyWrite f b) a := by
  funext q
  unfold Split Apart at away
  by_cases hit : a.offset ≤ q ∧ q < a.offset + a.bytes.length
  · rw [unchanged _ b _ (by omega), changed _ a _ hit, changed _ a _ hit]
  · rw [unchanged _ a _ (by omega)]
    by_cases there : b.offset ≤ q ∧ q < b.offset + b.bytes.length
    · rw [changed _ b _ there, changed _ b _ there]
    · rw [unchanged _ b _ (by omega), unchanged _ b _ (by omega), unchanged _ a _ (by omega)]

private theorem reorder (f : File) (a b x : Write) (c : List Write)
    (ax : Split a x) (bx : Split b x)
    (apart : ∀ v ∈ c, Split v a ∧ Split v b ∧ Split v x) :
    queue f ([x, a, b] ++ c) = queue (queue f c) [a,b,x] := by
  have swap (g : File) : queue g [x,a,b] = queue g [a,b,x] := by
    simp only [queue_cons, queue_nil]
    rw [← commute g a x ax, ← commute _ b x bx]
  rw [queue_append, swap]
  induction c generalizing f with
  | nil => rfl
  | cons v vs ih =>
    rw [List.forall_mem_cons] at apart
    rw [queue_cons, queue_cons f v, ← ih _ apart.2]
    simp only [queue_cons, queue_nil, commute _ v a apart.1.1, commute _ v b apart.1.2.1,
      commute _ v x apart.1.2.2]

variable {d : Layouts} {p q : Plan} {f : File} {e : Edit} {o : Nat}

private theorem apart (tags : Tags d f) (ok : Allowed d e)
    (found : d.region.locate f countKey = some o) (bs : List Nat)
    (fit : bs.length ≤ e.capacity) :
    Apart o 8 d.right.addrTag 8 ∧ Apart o 8 d.right.sizeTag 8 ∧
    Apart o 8 (d.right.offset e.address) bs.length := by
  refine ⟨distinct found tags.addr (by decide), distinct found tags.size (by decide), ?_⟩
  have h := inside ok.outside found
  unfold Apart at *
  omega

theorem reordered (static : Static d) (tags : Tags d f) (ok : Allowed d e)
    {rows : Rows} (fit : (encodeRela rows).length ≤ e.capacity) :
    let idx := d.region.locate f countKey
    queue f (rebuild d.right e rows idx) =
      queue (queue f (countWrite rows idx)) (extra d e (encodeRela rows)) := by
  dsimp only [rebuild]
  rw [putAll_queue]
  have room := room_of_available static.right ok.right
  apply reorder
  · have h : Apart (d.right.offset e.address) e.capacity d.right.addrTag 8 := room.addrTag
    simp only [Split, word, word_size, Apart] at h ⊢
    omega
  · have h : Apart (d.right.offset e.address) e.capacity d.right.sizeTag 8 := room.sizeTag
    simp only [Split, word, word_size, Apart] at h ⊢
    omega
  · cases found : d.region.locate f countKey with
    | none => simp [countWrite]
    | some o =>
      simpa only [countWrite, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, Split, word, word_size] using apart tags ok found _ fit

private theorem locate_written (found : d.region.locate f countKey = some o)
    (v k : Nat) : d.region.locate (applyWrite f (word 8 false o v)) k = d.region.locate f k := by
  apply stable
  intro i _
  apply congrArg (fun bytes => value (order false bytes))
  apply read_disjoint
  obtain ⟨j, _, eq⟩ := position found
  simp only [word, word_size]
  omega

/-- The count write changes neither the packed payload nor its two
tags, nor any application word. The packed destination is the new one.
No assumption is made about obsolete bytes overwritten by either table. -/
private theorem updated (static : Static d) (ok : Allowed d e) (tags : Tags d f)
    (vis : Visible 8 false d.relr (disk f))
    (opened : reopen 8 false d.left (disk f) = Decisions.render 8 false q.relr)
    (addr : fetch 8 false f d.left.addrTag = e.request.destination)
    (len : fetch 8 false f d.left.sizeTag ≤ capacity 8 e.request)
    (found : d.region.locate f countKey = some o) (v : Nat) :
    let g := applyWrite f (word 8 false o v)
    Tags d g ∧ Visible 8 false d.relr (disk g) ∧
    reopen 8 false d.left (disk g) = Decisions.render 8 false q.relr ∧
    fetch 8 false g d.left.addrTag = e.request.destination ∧
    fetch 8 false g d.left.sizeTag ≤ capacity 8 e.request := by
  let g := applyWrite f (word 8 false o v)
  have same (a n : Nat) (gap : Apart a n o 8) : read g a n = read f a n := by
    apply read_disjoint
    simp only [word, word_size]
    exact Or.symm gap
  have value_same (a : Nat) (gap : Apart a 8 o 8) : fetch 8 false g a = fetch 8 false f a :=
    congrArg (fun bs => value (order false bs)) (same a 8 gap)
  have h₁ := value_same _ (distinct tags.left.1 found (by decide))
  have h₂ := value_same _ (distinct tags.left.2 found (by decide))
  have h₃ := same (d.left.offset e.request.destination) (fetch 8 false f d.left.sizeTag)
    (inside (z := d.region) (by
      have out := ok.stays.1
      unfold Apart at out ⊢
      omega) found)
  have words : memory 8 false d.left g = memory 8 false d.left f := by
    funext x
    simp only [memory]
    split
    · rename_i hx; exact value_same _ (inside (static.directory.2 x hx) found)
    · rfl
  have key := locate_written found v
  refine ⟨⟨⟨(key _).trans tags.left.1,(key _).trans tags.left.2⟩,
            (key _).trans tags.addr,(key _).trans tags.size⟩, ?_, ?_, h₁.trans addr,
            Nat.le_trans (Nat.le_of_eq h₂) len⟩
  · intro _
    change Mapping.mapRange d.relr.segments d.relr.size (fetch 8 false g d.left.addrTag)
        (fetch 8 false g d.left.sizeTag) = some (d.left.offset (fetch 8 false g d.left.addrTag))
    rw [h₁, h₂]
    exact vis rfl
  · rw [← opened]
    change reopen 8 false d.left (disk g) = _
    simp only [reopen, disk, ite_true, h₁, h₂, addr, h₃, words]

private theorem right (static : Static d) (ok : Allowed d e) (tags : Tags d f)
    (vis : Visible 8 false d.relr (disk f))
    (opened : reopen 8 false d.left (disk f) = Decisions.render 8 false q.relr)
    (addr : fetch 8 false f d.left.addrTag = e.request.destination)
    (len : fetch 8 false f d.left.sizeTag ≤ capacity 8 e.request)
    (valid : Valid d q) (fit : (encodeRela q.rela).length ≤ e.capacity) :
    let idx := d.region.locate f countKey
    let g := queue f (rebuild d.right e q.rela idx)
    Ready d q g ∧ Counter d g idx q.rela := by
  dsimp only
  rw [reordered static tags ok fit]
  cases found : d.region.locate f countKey with
  | none =>
    exact ⟨install_rela static ok tags vis valid opened addr len fit,
      (locate_extra tags ok fit countKey).trans found, by simp⟩
  | some o =>
    simp only [countWrite, queue_cons, queue_nil]
    obtain ⟨key, v, prior, a, n⟩ := updated static ok tags vis opened addr len found q.rela.length
    refine ⟨install_rela static ok key v valid prior a n fit,
      (locate_extra key ok fit countKey).trans ((locate_written found _ _).trans found), ?_⟩
    intro slot h
    cases h
    have same : read (queue (applyWrite f (word 8 false o q.rela.length))
        (extra d e (encodeRela q.rela))) o 8 =
        read (applyWrite f (word 8 false o q.rela.length)) o 8 :=
      preserve (d := d) (e := e) fit
        (distinct tags.addr found (by decide)) (distinct tags.size found (by decide))
        (inside ok.outside found)
    rw [fetch, same]
    apply read_word
    have room := (room_of_available static.right ok.right).length
    rw [rela_size] at fit
    omega

theorem right_bound (static : Static d) (ok : Allowed d e)
    {rows : Rows} (fit : (encodeRela rows).length ≤ e.capacity) :
    InBounds d.left (rebuild d.right e rows (d.region.locate f countKey)) := by
  have safe := safe_of_check static.right
  have room := room_of_available static.right ok.right
  have right : InBounds d.left (countWrite rows (d.region.locate f countKey)) := by
    cases found : d.region.locate f countKey with
    | none => simp [InBounds, countWrite]
    | some a =>
      obtain ⟨i, h, eq⟩ := position found
      have dir := static.directory.1
      unfold Region.rows at h
      simp only [InBounds, countWrite, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨by simp only [word, word_size]; omega, word_bytes _ _⟩
  intro w hw
  rcases List.mem_append.mp (List.mem_filter.mp hw).1 with writes | count
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at writes
    rcases writes with rfl | rfl | rfl
    · exact ⟨Nat.le_trans (Nat.add_le_add_left fit _) room.file, validBytes _ _ _⟩
    · exact ⟨by simpa only [word, word_size] using! safe.addrFits, word_bytes _ _⟩
    · exact ⟨by simpa only [word, word_size] using! safe.sizeFits, word_bytes _ _⟩
  · exact right _ count

def records (d : Layouts) (idx : Option Nat) (p : Plan) (e : Edit) :=
  let v := candidate d p e
  if (assess d e v).ok then
    putAll (batch 8 false d.left e.request (Decisions.render 8 false v.1.relr).image.table v.2)
      ++ rebuild d.right e v.1.rela idx
  else []

def stage (d : Layouts) (f : File) (e : Edit) (s : Snapshot) : List Write × Report :=
  let v := attempt 8 false (production 8) s.state (command 8 s.left e.request)
  let rows := e.next s.rows
  let result := verdict d e (readWire 8 false v.1.image.table) rows v.2
  let ws := putAll (batch 8 false s.left e.request v.1.image.table v.2)
    ++ rebuild s.right e rows (d.region.locate f countKey)
  (if result.ok then ws else [], result)

variable {idx : Option Nat}

theorem stage_exact (r : Ready d p f) (cnt : Counter d f idx p.rela) (e : Edit) :
    stage d f e ⟨d.left, d.right, Decisions.render 8 false p.relr, p.rela⟩ =
      (records d idx p e, (predict d p e).2) := by
  obtain ⟨h,ok⟩ := predict_correct r.valid e
  simp only [stage, h, rendered _ ok, cnt.1]
  rfl

theorem commit_both (static : Static d) (ok : Allowed d e) (r : Ready d p f)
    (cnt : Counter d f idx p.rela) {n : Nat} (success : (packedStep d f e).2 = .published n)
    (opened : reopen 8 false d.left (packedStep d f e).1 = Decisions.render 8 false q.relr)
    (v : Valid d q) (fit : (encodeRela q.rela).length ≤ e.capacity) :
    let g := queue f (issued 8 false d.left (disk f) e.request ++ rebuild d.right e q.rela idx)
    Ready d q g ∧ Counter d g idx q.rela := by
  dsimp only
  let s := (packedStep d f e).1
  obtain ⟨tag, present⟩ := tagged_step (s := disk f) r.tags.left static.directory ok.stays rfl
  have loc := locate_step (s := disk f) r.tags.left static.directory ok.stays
  have newslot : d.region.locate s.bytes countKey = idx := (loc _).trans cnt.1
  have tags : Tags d s.bytes := ⟨tag, (loc _).trans r.tags.addr, (loc _).trans r.tags.size⟩
  have vis : Visible 8 false d.relr s := (step_virtual static.left false (disk f)
    r.left e.request ok.left).1
  have same : disk s.bytes = s := congrArg (Disk.mk s.bytes) (Eq.symm present)
  obtain ⟨addr, len⟩ := extent static ok success
  have data : queue f (issued 8 false d.left (disk f) e.request) = s.bytes :=
    issued_exact 8 false d.left (disk f) e.request
  rw [queue_append, data, ← newslot]
  exact right static ok tags (by rw [same]; exact vis) (q := q)
    (by rw [same]; exact opened) addr len v fit

theorem advances (static : Static d) (ok : Allowed d e) (r : Ready d p f)
    (cnt : Counter d f idx p.rela) :
    let xs := records d idx p e
    let final := queue f xs
    let last := (predict d p e).1
    InBounds d.left xs ∧ Ready d last final ∧ Counter d final idx last.rela := by
  by_cases pass : (assess d e (candidate d p e)).ok
  · obtain ⟨status, opened, _⟩ := candidate_exact static ok r
    obtain ⟨⟨_, success⟩, checked⟩ := screened_success status pass
    obtain ⟨eq,valid⟩ := predict_correct r.valid e
    let next := (candidate d p e).1
    obtain ⟨v, fit⟩ := screened (p := next) valid checked
    have queue_eq : putAll (batch 8 false d.left e.request
        (Decisions.render 8 false (candidate d p e).1.relr).image.table (candidate d p e).2) =
        issued 8 false d.left (disk f) e.request := by
      simp only [issued, r.packed, eq]
    simp only [records, predict, pass, ite_true, queue_eq]
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with left | last
      · exact issued_bound (safe_of_check static.left) false (disk f) e.request
          (ready_of_permitted static.left _ ok.left) _ left
      · rw [← cnt.1] at last
        exact right_bound static ok fit w last
    · exact commit_both static ok r cnt success (q := next) opened v fit
  · simp only [records, predict, ite_eq_right pass, queue_nil]
    exact ⟨by simp [InBounds], r, cnt⟩

def log (d : Layouts) (idx : Option Nat) : Plan → List Edit → List Write
  | _, [] => []
  | p, e :: es => records d idx p e ++ log d idx (predict d p e).1 es

def execute (d : Layouts) (schedule : Scheduler) :
    Nat → File → List Edit → Option (File × List Report)
  | _, f, [] => some (f, [])
  | i, f, e :: es => do
    let s ← scan d f
    let (ws, result) := stage d f e s
    let (g, ok) := dispatch s.left f (schedule i ws)
    if !ok then none else
      let (last, reports) ← execute d schedule (i+1) g es
      return (last, result :: reports)

/-- The rebuild order, including writes to the optional count slot,
preserves both the report log and all modeled loader observations.
Here the forecast of file bytes includes those count changes as well. -/
theorem publication (static : Static d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (es : List Edit) (allowed : ∀ e ∈ es, Allowed d e) (schedule : Scheduler) (i : Nat) :
    let last := forecast d p es
    let ws := log d idx p es
    let g := queue f ws
    execute d schedule i f es = some (g, last.2) ∧
      Result d last.1 g ∧ Counter d g idx last.1.rela ∧ InBounds d.left ws := by
  induction es generalizing p f i with
  | nil => exact ⟨rfl, result static r, cnt, by simp [log, InBounds]⟩
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨bound, ready, counter⟩ := advances static allowed.1 r cnt
    obtain ⟨later, final, count, fits⟩ := ih ready counter allowed.2 (i+1)
    let ws := records d idx p e
    let plan := schedule i ws
    have fit : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (bound a ha).1
    have dispatches : dispatch d.left f plan = (queue f ws, true) := by
      rw [dispatch, store_scheduled _ _ _ _ plan.perm plan.sorted _ _ plan.parallel fit,
        commit_ok _ fit]
    simp only [forecast, log, queue_append]
    refine ⟨?_, final, count, fun a ha => (List.mem_append.mp ha).elim (bound a) (fits a)⟩
    rw [execute, scan_exact r]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [stage_exact r cnt]
    dsimp only [plan, ws] at dispatches ⊢
    rw [dispatches]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, later, Option.bind_some]
    rfl

end Relr.Dual.Rebuild
