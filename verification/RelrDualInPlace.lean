import RelrDualWriter
import RelrDualScatter

/-!
Join in-place RELA compaction to mixed publication, readback and loader
semantics. The sparse writer needs a fixed reservation and a count slot.
It issues no address write. As in production the record bytes are written
first, then DT_RELASZ and DT_RELACOUNT.
-/
namespace Relr.Dual.InPlace

open Store History FileHistory Refinement MappedHistory Directory Rebuild Compact

abbrev Row := Nat × Nat

def wire (r : Row) := encodeRela [r]

theorem width (r : Row) : (wire r).length = 24 := by rw [wire, rela_size]; rfl

theorem raw_eq (xs : Rows) : raw wire xs = encodeRela xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [raw, List.bind_cons]
    unfold raw at ih
    rw [ih]
    simp [wire, encodeRela, triples, serialize, List.append_assoc]

def gone (e : Edit) (row : Row) :=
  match e.request.cmd with
  | .patch removed _ _ _ => removed row.1
  | _ => true

def incoming (e : Edit) := e.next []

def packedOrder (e : Edit) (rows : Rows) := compact (gone e) rows (incoming e)

theorem order_perm (e : Edit) (rows : Rows) : (packedOrder e rows).Perm (e.next rows) := by
  have h := (sparse_exact (gone e) rows (incoming e)).2.2.1
  suffices eq : survivors (gone e) rows ++ incoming e = e.next rows by rw [← eq]; exact h
  obtain ⟨⟨_,cmd⟩, _, _, _⟩ := e
  cases cmd <;> simp [survivors, gone, incoming, Edit.next, List.append_assoc]

def changes (d : Layouts) (e : Edit) (o : Nat) (rows : Rows) :=
  let order := packedOrder e rows
  patches wire (d.right.offset e.address) (sparse (gone e) rows (incoming e)) ++
    [word 8 false d.right.sizeTag (24 * order.length), word 8 false o order.length]

/-- A live extent in the existing file must fit the fixed reservation.
The comparison to the old address tag is an exact byte comparison. -/
structure Anchored (d : Layouts) (e : Edit) (f : File) (rows : Rows) : Prop where
  addr : read f d.right.addrTag 8 = (word 8 false d.right.addrTag e.address).bytes
  data : holds wire f (d.right.offset e.address) rows
  fit : 24 * rows.length ≤ e.capacity

private theorem overwrite (f : File) (x : Write) (ws : List Write)
    (inside : Inside x.offset x.bytes.length ws)
    (bytes : read (queue f ws) x.offset x.bytes.length = x.bytes) :
    queue f ws = applyWrite f x := by
  funext i
  by_cases hit : x.offset ≤ i ∧ i < x.offset + x.bytes.length
  · rw [changed _ _ _ hit]
    have h : i - x.offset < (read (queue f ws) x.offset x.bytes.length).length := by
      rw [read_length]; omega
    have same := read_at (queue f ws) x.offset x.bytes.length (i - x.offset) h
    rw [show x.offset + (i - x.offset) = i by omega] at same
    rw [← same]
    simp only [bytes]
  · rw [unchanged _ _ _ (by omega)]
    apply Store.frame
    intro a ha
    obtain ⟨lo,hi⟩ := inside a ha
    unfold stop at hi
    omega

variable {d : Layouts} {p : Plan} {e : Edit} {f : File} {o : Nat}

theorem sparse_bytes (static : Static d) (ok : Allowed d e) {rows : Rows}
    (anchor : Anchored d e f rows) (o : Nat)
    (fit : (encodeRela (packedOrder e rows)).length ≤ e.capacity) :
    queue f (changes d e o rows) =
    queue f (rebuild d.right e (packedOrder e rows) (some o)) := by
  let bs := encodeRela (packedOrder e rows)
  let x : Write := ⟨d.right.offset e.address,bs⟩
  have size : bs.length = 24 * Compact.split (gone e) rows (incoming e) := by
    rw [show bs = encodeRela _ from rfl, rela_size, packedOrder,
      (sparse_exact (gone e) rows (incoming e)).2.2.2]
  obtain ⟨data, inside⟩ := sparse_wire (gone e) width rows (incoming e)
    (d.right.offset e.address) f anchor.data
  have same : queue f (patches wire (d.right.offset e.address)
      (sparse (gone e) rows (incoming e))) = applyWrite f x := by
    apply overwrite
    · change Inside _ bs.length _
      rw [size]
      exact inside
    · rw [holds, raw_eq] at data
      change read _ _ (encodeRela (packedOrder e rows)).length = _
      rw [rela_size]
      exact data
  let g := applyWrite f x
  have addr : applyWrite g (word 8 false d.right.addrTag e.address) = g := by
    symm
    apply overwrite g _ []
    · simp [Inside]
    · simp only [queue_nil, word, word_size]
      rw [read_disjoint _ x _ _ (by
        have out : Apart (d.right.offset e.address) e.capacity d.right.addrTag 8 :=
          (room_of_available static.right ok.right).addrTag
        have limit : bs.length ≤ e.capacity := fit
        simp only [x, Apart] at out ⊢; omega)]
      exact anchor.addr
  rw [changes, queue_append, same, rebuild, putAll_queue]
  change queue g _ = queue g (word 8 false d.right.addrTag e.address :: _)
  rw [queue_cons g (word 8 false d.right.addrTag e.address), addr]
  simp only [rela_size, countWrite, List.append_nil, List.cons_append, List.nil_append]
  rfl

/-- The preceding RELR writes cannot change the retained relative
records that will supply the new prefix or the address tag. -/
private theorem preserved (z : Region) (l : Layout) (s : Disk) (r : Request) (keep : Keeps z l r)
    {a n : Nat} (tags : Apart l.addrTag 8 a n ∧ Apart l.sizeTag 8 a n)
    (dest : Apart (l.offset r.destination) (capacity 8 r) a n)
    (fields : ∀ x ∈ l.fields, Apart (l.offset x) 8 a n) :
    read (queue s.bytes (issued 8 false l s r)) a n = read s.bytes a n := by
  apply read_frame
  let v := attempt 8 false (production 8) (reopen 8 false l s)
    (command 8 l r)
  suffices h : ∀ w ∈ batch 8 false l r v.1.image.table v.2,
      Apart w.offset w.bytes.length a n from fun w hw => h w (List.mem_filter.mp hw).1
  cases h : v.2 <;> try exact fun _ hw => absurd hw (List.not_mem_nil _)
  have size : Atomic (reopen 8 false l s) v := atomic _ _ _ _ _
  rw [Atomic, h] at size
  have fit := Nat.le_trans (Nat.le_of_eq size.1) (published_size 8 false l s r h)
  have tail : ∀ w ∈ FileHistory.publication 8 false l r.destination v.1.image.table,
      Apart w.offset w.bytes.length a n := by
    simp only [FileHistory.publication, List.forall_mem_cons, word, word_size, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨tags.1, tags.2, by unfold Apart at dest ⊢; omega⟩
  obtain ⟨address, cmd⟩ := r
  cases cmd with
  | absent => exact False.elim keep.2
  | layout =>
    intro w hw
    rcases List.mem_append.mp hw with head | rest
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp head
      simpa only [put, word, word_size] using fields x hx
    · exact tail w rest
  | patch gone records mapped cap =>
    have valid := published_targets 8 false l s address gone records mapped cap h
    intro w hw
    rcases List.mem_append.mp hw with head | rest
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp head
      simpa only [put, word, word_size] using fields x.site (valid x.site (List.mem_map.mpr ⟨x,hx,rfl⟩))
    · exact tail w rest

theorem after_packed (static : Static d) (ok : Allowed d e) (r : Ready d p f)
    (original : Anchored d e f p.rela) :
    Anchored d e (queue f (issued 8 false d.left (disk f) e.request)) p.rela := by
  have room := room_of_available static.right ok.right
  refine ⟨?_, ?_, original.fit⟩
  · exact (preserved d.region d.left (disk f) e.request ok.stays ⟨distinct r.tags.left.1 r.tags.addr (by decide),
      distinct r.tags.left.2 r.tags.addr (by decide)⟩ (inside ok.stays.1 r.tags.addr)
      (fun x hx => inside (static.directory.2 x hx) r.tags.addr)).trans original.addr
  · have fit := original.fit
    have out : Apart (d.right.offset e.address) (24 * p.rela.length)
        d.region.start d.region.length := by
      have h := ok.outside; unfold Apart at h ⊢; omega
    have dest : Apart (d.left.offset e.request.destination) (capacity 8 e.request)
        (d.right.offset e.address) (24 * p.rela.length) := by
      have h := ok.separate; unfold Apart at h ⊢; omega
    refine (preserved d.region d.left (disk f) e.request ok.stays ⟨Or.symm (inside out r.tags.left.1), Or.symm (inside out r.tags.left.2)⟩ dest
      ?_).trans original.data
    intro x hx
    have gap : Apart (d.right.offset e.address) e.capacity (d.left.offset x) 8 := room.fields x hx
    unfold Apart at gap ⊢; omega

theorem permuted {q : Plan} {rows : Rows} (valid : Valid d q) (perm : rows.Perm q.rela) :
    Valid d ⟨q.relr, rows⟩ := by
  have sites : (Plan.mk q.relr rows).sites.Perm q.sites :=
    (perm.map Prod.fst).append_left (canonical q.relr.sites)
  exact ⟨valid.packed, fun x hx => valid.bounded x (perm.mem_iff.mp hx),
    fun x hx => valid.covered x (sites.mem_iff.mp hx), sites.nodup_iff.mpr valid.unique⟩

def sparseBatch (d : Layouts) (f : File) (e : Edit) (o : Nat) (rows : Rows) :=
  issued 8 false d.left (disk f) e.request ++ changes d e o rows

theorem bounded (static : Static d) (ok : Allowed d e)
    (cnt : Counter d f (some o) p.rela) (original : Anchored d e f p.rela)
    (fit : (encodeRela (packedOrder e p.rela)).length ≤ e.capacity) :
    InBounds d.left (sparseBatch d f e o p.rela) := by
  have room : d.right.offset e.address + e.capacity ≤ d.left.size :=
    (room_of_available static.right ok.right).file
  have b := (sparse_wire (gone e) width p.rela (incoming e) _ f original.data).2
  have bound : InBounds d.left (rebuild d.right e (packedOrder e p.rela) (some o)) := by
    rw [← cnt.1]
    exact right_bound static ok fit
  intro a ha
  rcases List.mem_append.mp ha with relr | rela
  · exact issued_bound (safe_of_check static.left) false (disk f) e.request
      (ready_of_permitted static.left _ ok.left) _ relr
  rcases List.mem_append.mp rela with data | tags
  · have endAt := (b a data).2
    rw [rela_size, packedOrder, (sparse_exact (gone e) p.rela (incoming e)).2.2.2] at fit
    unfold stop at endAt
    refine ⟨by omega, ?_⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp data
    exact validBytes _ _ _
  · apply bound
    apply List.mem_filter.mpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at tags
    have notNil (x : Nat) : order false (octets 8 x) ≠ [] := by
      intro eq; have sz := word_size 8 x false; rw [eq] at sz; contradiction
    rcases tags with rfl | rfl <;>
      simp [countWrite, rela_size, word, List.isEmpty_iff, notNil]

def alternate (p : Plan) (d : Layouts) (e : Edit) : Plan :=
  ⟨(candidate d p e).1.relr, packedOrder e p.rela⟩

/-- In-place compaction and full rebuild can have different row
orders. All physical relocation observations are nevertheless those of
the same plan after applying any permutation of the loader actions. -/
theorem sparse_commit (static : Static d) (ok : Allowed d e) (r : Ready d p f)
    (cnt : Counter d f (some o) p.rela) (original : Anchored d e f p.rela)
    (pass : (assess d e (candidate d p e)).ok)
    (s : Schedule (sparseBatch d f e o p.rela)) :
    let last := (predict d p e).1
    let ws := sparseBatch d f e o p.rela
    let g := queue f ws
    dispatch d.left f s = (g,true) ∧
    Result d (alternate p d e) g ∧ Counter d g (some o) (alternate p d e).rela ∧
    (alternate p d e).actions.Perm last.actions ∧
    ∀ bias ops, ops.Perm last.actions → Loaded d g last bias ops := by
  obtain ⟨status, opened, _⟩ := candidate_exact static ok r
  obtain ⟨⟨_, success⟩, checked⟩ := screened_success status pass
  obtain ⟨v,fit⟩ := screened (p := (candidate d p e).1) (predict_correct r.valid e).2 checked
  have perm : (packedOrder e p.rela).Perm (candidate d p e).1.rela := order_perm _ _
  have size : (encodeRela (packedOrder e p.rela)).length ≤ e.capacity := by
    rw [rela_size, perm.length_eq, ← rela_size]; exact fit
  have bound := bounded static ok cnt original size
  have fits : ∀ a ∈ sparseBatch d f e o p.rela, stop a ≤ d.left.size :=
    fun a ha => (bound a ha).1
  let q := alternate p d e
  have good : Valid d q := permuted v perm
  have ready : let g := queue f (sparseBatch d f e o p.rela)
      Ready d q g ∧ Counter d g (some o) q.rela := by
    dsimp only [sparseBatch]
    rw [queue_append, sparse_bytes static ok (after_packed static ok r original) o size, ← queue_append]
    exact commit_both static ok r cnt success (q := q) opened good size
  have pm : q.actions.Perm (candidate d p e).1.actions :=
    (perm.map (fun row => Mixed.Action.mk row.1 (some row.2))).append_left _
  dsimp only
  rw [dispatch, store_scheduled _ _ _ _ s.perm s.sorted _ _ s.parallel fits, commit_ok _ fits]
  simp only [predict, pass, if_true]
  refine ⟨trivial, result static ready.1, ready.2, pm, ?_⟩
  intro bias ops order
  have actual := loaded static ready.1 bias (order.trans pm.symm)
  have sites : q.sites.Perm (candidate d p e).1.sites :=
    (perm.map Prod.fst).append_left _
  exact ⟨fun a => by simp only [actual.visits, sites.mem_iff],
    fun a ha => actual.exactBytes a (pm.mem_iff.mpr ha),
    fun a ha => actual.words a (pm.mem_iff.mpr ha),
    fun a h => actual.frame a (fun x hx => h x (sites.mem_iff.mp hx))⟩

end Relr.Dual.InPlace
