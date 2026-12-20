import RelrParsedRestart

/-!
A frame for the entire dynamic region. Every write in the region is a
complete value-slot update. Neither key bytes, null padding nor unrelated
values change, even if two successive table placements overlap.
-/
namespace Relr.Elf.Restart

open Store FileHistory MappedHistory History Refinement RustEdit

variable {d : Dual.Layouts} {f : File} {p : Dual.Plan} {style : Style} {idx : Option Nat}
  {x : Dual.Edit}

def writable (style : Style) (d : Dual.Layouts) (idx : Option Nat) (o : Nat) :=
  o = d.left.addrTag ∨ o = d.left.sizeTag ∨ o = d.right.addrTag ∨ o = d.right.sizeTag ∨
    (style = .rebuild ∧ idx = some o)

def confined (style : Style) (d : Dual.Layouts) (idx : Option Nat) (a : Write) :=
  Apart a.offset a.bytes.length d.region.start d.region.length ∨
    (a.bytes.length = 8 ∧ writable style d idx a.offset)

private theorem value_slot {o : Nat} (v : Nat) (allowed : writable style d idx o) :
    confined style d idx (FileHistory.word 8 false o v) := .inr ⟨word_size 8 v false,allowed⟩

private theorem field_slot (static : Dual.Static d) {a : Nat} (mem : a ∈ d.left.fields)
    (v : Nat) : confined style d idx (put 8 false d.left a v) := by
  apply Or.inl
  simpa only [put,FileHistory.word,word_size] using static.directory.2 a mem

private theorem left_batch (static : Dual.Static d) (ok : Dual.Allowed d x)
    {n : Nat} (published : (Dual.packedStep d f x).2 = .published n)
    {bs : List Nat} (len : bs.length = n) :
    ∀ a ∈ batch 8 false d.left x.request bs (.published n), confined style d idx a := by
  have maxSize := published_size 8 false d.left (Dual.disk f) x.request published
  have out := ok.stays.1
  have last : ∀ a ∈ FileHistory.publication 8 false d.left x.request.destination bs,
      confined style d idx a := by
    simp only [FileHistory.publication,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    refine ⟨value_slot _ (.inl rfl),value_slot _ (.inr (.inl rfl)),Or.inl ?_⟩
    unfold Apart at out ⊢
    simp only
    omega
  let req := x.request
  change (FileHistory.step 8 false d.left (Dual.disk f) req).2 = .published n at published
  change ∀ a ∈ batch 8 false d.left req bs (.published n), _
  change ∀ a ∈ FileHistory.publication 8 false d.left req.destination bs, _ at last
  generalize req = r at published last ⊢
  obtain ⟨dest,cmd⟩ := r
  cases cmd with
  | layout =>
    rw [batch, List.forall_mem_append]
    refine ⟨?_,last⟩
    intro a ha
    obtain ⟨site,mem,rfl⟩ := List.mem_map.mp ha
    exact field_slot static mem _
  | absent =>
    intro a ha
    obtain ⟨site,mem,rfl⟩ := List.mem_map.mp ha
    exact field_slot static mem _
  | patch gone rs mapped cap =>
    have covered := published_targets 8 false d.left (Dual.disk f) dest gone rs mapped cap published
    rw [batch, List.forall_mem_append]
    refine ⟨?_,last⟩
    intro a ha
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp ha
    exact field_slot static (covered r.site (List.mem_map.mpr ⟨r,mem,rfl⟩)) _

theorem confined_step (static : Dual.Static d) (ok : Dual.Allowed d x)
    (r : Dual.Ready d p f) :
    ∀ a ∈ changes style idx d p x, confined style d idx a := by
  by_cases pass : (Dual.assess d x (Dual.candidate d p x)).ok
  · have status := (Dual.candidate_exact static ok r).1
    obtain ⟨⟨n,h⟩,checked⟩ := Dual.screened_success status pass
    obtain ⟨_,fit⟩ := Dual.screened (p := (Dual.candidate d p x).1)
      (Dual.predict_correct r.valid x).2 checked
    have atom := atomic 8 false (production 8) (Decisions.render 8 false p.relr) (command 8 d.left x.request)
    rw [(Dual.predict_correct r.valid x).1,Atomic,← status,h] at atom
    have left := left_batch (style := style) (idx := idx) static ok h atom.1
    have outside := ok.outside
    have payload : confined style d idx
        ⟨d.right.offset x.address, Dual.encodeRela (Dual.candidate d p x).1.rela⟩ := by
      apply Or.inl
      unfold Apart at *
      simp only
      omega
    have addr : ∀ v, confined style d idx (FileHistory.word 8 false d.right.addrTag v) :=
      fun v => value_slot v (.inr (.inr (.inl rfl)))
    have size : ∀ v, confined style d idx (FileHistory.word 8 false d.right.sizeTag v) :=
      fun v => value_slot v (.inr (.inr (.inr (.inl rfl))))
    rw [status] at h
    cases style with
    | normalized =>
      simp only [changes,Dual.expected,pass,ite_true,Dual.listWrites,h,List.forall_mem_append]
      refine ⟨fun a ha => left a (List.mem_filter.mp ha).1,?_⟩
      intro a ha
      rcases List.mem_cons.mp (List.mem_filter.mp ha).1 with rfl | mem
      · exact addr _
      rcases List.mem_cons.mp mem with rfl | mem
      · exact size _
      obtain rfl := List.mem_singleton.mp mem
      exact payload
    | rebuild =>
      simp only [changes,Dual.Rebuild.records,pass,ite_true,h,List.forall_mem_append]
      refine ⟨fun a ha => left a (List.mem_filter.mp ha).1,?_⟩
      intro a ha
      rcases List.mem_append.mp (List.mem_filter.mp ha).1 with first | counter
      · rcases List.mem_cons.mp first with rfl | rest
        · exact payload
        rcases List.mem_cons.mp rest with rfl | rest
        · exact addr _
        obtain rfl := List.mem_singleton.mp rest
        exact size _
      · cases idx with
        | none => cases counter
        | some o =>
          obtain rfl := List.mem_singleton.mp counter
          exact value_slot _ (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
  · cases style <;> simp [changes,Dual.expected,Dual.Rebuild.records,pass]


theorem confined_log (static : Dual.Static d) (r : Dual.Ready d p f)
    (cnt : countValid style idx d f p) (xs : List Dual.Edit)
    (allowed : ∀ y ∈ xs, Dual.Allowed d y) :
    ∀ a ∈ log style idx d p xs, confined style d idx a := by
  induction xs generalizing p f with
  | nil => cases style <;> simp [log,Dual.history,Dual.Rebuild.log]
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    have step := confined_step (style := style) (idx := idx) static allowed.1 r
    cases style with
    | normalized =>
      obtain ⟨_,next,_⟩ := Dual.transition static allowed.1 r
      simp only [log,Dual.history,List.forall_mem_append]
      exact ⟨step,ih next trivial allowed.2⟩
    | rebuild =>
      obtain ⟨_,next,count⟩ := Dual.Rebuild.advances static allowed.1 r cnt
      simp only [log,Dual.Rebuild.log,List.forall_mem_append]
      exact ⟨step,ih next count allowed.2⟩

/-- Only the four table tags are mutable in the normalized model.
A payload-first rebuild may update DT_RELACOUNT as well. -/
def dynamicKeys (style : Style) (k : Nat) :=
  k = 36 ∨ k = 35 ∨ k = 7 ∨ k = 8 ∨ style = .rebuild ∧ k = Dual.Rebuild.countKey

theorem mutable_tag (r : Dual.Ready d p f) (cnt : countValid style idx d f p) {a : Nat}
    (h : writable style d idx a) :
    ∃ k, dynamicKeys style k ∧ d.region.locate f k = some a := by
  rcases h with eq|eq|eq|eq|⟨rfl,eq⟩
  · exact ⟨36,.inl rfl,eq.symm ▸ r.tags.left.1⟩
  · exact ⟨35,.inr (.inl rfl),eq.symm ▸ r.tags.left.2⟩
  · exact ⟨7,.inr (.inr (.inl rfl)),eq.symm ▸ r.tags.addr⟩
  · exact ⟨8,.inr (.inr (.inr (.inl rfl))),eq.symm ▸ r.tags.size⟩
  · change Dual.Rebuild.Counter d f idx p.rela at cnt
    exact ⟨Dual.Rebuild.countKey,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))),cnt.1.trans eq⟩

structure DirectoryFrame (style : Style) (z : Directory.Region) (f g : File) : Prop where
  keys : ∀ i < z.rows, Store.read g (z.start+16*i) 8 = Store.read f (z.start+16*i) 8
  locate : ∀ k, z.locate g k = z.locate f k
  values : ∀ k, ¬dynamicKeys style k → ∀ o, z.locate f k = some o →
    Store.read g o 8 = Store.read f o 8
  rest : ∀ i, z.start ≤ i → i < z.start+z.length →
    (∀ k, dynamicKeys style k → ∀ o, z.locate f k = some o → i < o ∨ o+8 ≤ i) →
    g i = f i

theorem directory_of_confined (r : Dual.Ready d p f)
    (cnt : countValid style idx d f p) {ws : List Write}
    (guard : ∀ a ∈ ws, confined style d idx a) :
    DirectoryFrame style d.region f (queue f ws) := by
  have writes (a : Write) (ha : a ∈ ws) :
      Apart a.offset a.bytes.length d.region.start d.region.length ∨
      (a.bytes.length = 8 ∧ ∃ k, dynamicKeys style k ∧ d.region.locate f k = some a.offset) := by
    rcases guard a ha with other | ⟨len,h⟩
    · exact .inl other
    · exact .inr ⟨len,mutable_tag r cnt h⟩
  have keys : ∀ i < d.region.rows,
      Store.read (queue f ws) (d.region.start+16*i) 8 = Store.read f (d.region.start+16*i) 8 := by
    intro i hi
    apply read_frame
    intro a ha
    rcases writes a ha with out | ⟨len,k,_,hit⟩
    · unfold Apart at out
      unfold Directory.Region.rows at hi
      omega
    · obtain ⟨j,_,eq⟩ := Dual.position hit
      omega
  refine ⟨keys,fun k => Dual.stable k (fun i hi =>
    congrArg (fun ys => value (order false ys)) (keys i hi)),?_,?_⟩
  · intro k unlisted o found
    apply read_frame
    intro a ha
    rcases writes a ha with out | ⟨len,j,yes,hit⟩
    · exact Dual.inside out found
    · rw [len]
      exact Dual.distinct hit found (fun eq => unlisted (eq ▸ yes))
  · intro i lo hi untouched
    apply Store.frame
    intro a ha
    rcases writes a ha with out | ⟨len,j,yes,hit⟩
    · unfold Apart at out
      omega
    · rw [len]
      exact untouched j yes _ hit


theorem directory (static : Dual.Static d) (r : Dual.Ready d p f)
    (cnt : countValid style idx d f p) (xs : List Dual.Edit)
    (allowed : ∀ y ∈ xs, Dual.Allowed d y) :
    DirectoryFrame style d.region f (queue f (log style idx d p xs)) := by
  exact directory_of_confined r cnt (confined_log static r cnt xs allowed)

/-- The actual parser accepts the new dynamic directory, returning the
same complete list of keys in the original order. The frame additionally
preserves the bytes after the terminator and all unrelated values. -/
theorem reparse_tags {b c : ByteArray} {e : Parsed} {ts : Tags}
    (s : Metadata.Sound b e ts) (w : e.width = 8) (reg : d.region = Metadata.region e)
    (static : Dual.Static d) (r : Dual.Ready d p (bytes b))
    (cnt : countValid style idx d (bytes b) p) (xs : List Dual.Edit)
    (allowed : ∀ y ∈ xs, Dual.Allowed d y)
    (size : c.size = b.size)
    (wrote : bytes c = queue (bytes b) (log style idx d p xs)) :
    DirectoryFrame style d.region (bytes b) (bytes c) ∧
    tags b 8 e.dynamic = .ok ts ∧ ∃ ys, tags c 8 e.dynamic = .ok ys ∧
      ys.map Prod.fst = ts.map Prod.fst := by
  have frame := directory static r cnt xs allowed
  rw [← wrote] at frame
  have room := s.room
  have rows := s.rows
  rw [w] at room rows
  have keys := frame.keys
  rw [reg] at keys
  obtain ⟨ys,changed,order⟩ := rows.new_values (c := c)
    (fun i hi => congrArg value (keys i hi))
  exact ⟨frame, rows.tags_exact room.1 room.2, ys,
    changed.tags_exact room.1 (by rw [size]; exact room.2),order⟩

end Relr.Elf.Restart
