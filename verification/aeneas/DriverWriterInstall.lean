import DriverStaticSchedule
import DriverTablesReturn
import DriverContentReturn
import DriverHeaderReturnPc

/-! Stripped direct arm. The content projection reattaches the unborrowed
suffix. The table callback borrows that suffix and the late header uses
the joined bytes. The caller still supplies native block selection,
directory serialization, header transport and the surrounding driver. -/
namespace LinkReference.Equivalence.DriverWriterInstall
open LinkRoutes DriverProductionObserve BufferChain WriterShortcut DriverEmptyDynamic
open DriverWriters DriverStaticSchedule

variable {E G P R U L : Type} {T : Types} {D F S : Type}

/-- The full view on the left arm, including any mutation before Err.
Auxiliary work is empty on the stripped path below. -/
def side (w : Job E) (z : ByteArray) : Status E × ByteArray :=
  let p := prefixJob w z
  (p.1,p.2 ++ back w.cut z)

def capture (m : Fields D F S) (w : Job E) : Capture D F S Unit ByteArray E Unit :=
  ⟨m,true,⟨id,fun _ => side w,id⟩,()⟩

theorem observeSide (w : Job E) (z : ByteArray) :
    observe (side w z) = content w z := by
  simp only [side,prefixJob,content,observe]
  cases (w.copy (front w.cut z)).1 with
  | error => rfl
  | ok =>
    simp only [Except.map,bind,Except.bind]
    cases (w.auxiliary (w.copy (front w.cut z)).2).1 <;> rfl

theorem projection (m : Fields D F S) (w : Job E) (z : ByteArray)
    (info : m.info = none) (iplt : m.ifunc_sections = none)
    (interp : m.interp_phdr = none) (eh : m.eh_sec = none) :
    contentResult (capture m w) z = some (content w z) := by
  erw [contentResult,Capture.run,write_sections _ _ _ _ _ info iplt interp eh]
  change some (observe (side w z)) = _
  rw [observeSide]

private theorem extend (a b : ByteArray) (ws : Stores)
    (inside : ∀ x ∈ ws, x.1 < a.size) :
    write a ws ++ b = write (a ++ b) ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have h := inside x List.mem_cons_self
    have step : store (a ++ b) x = store a x ++ b := by
      apply ByteArray.ext
      simp only [store,ByteArray.data_append,Array.setIfInBounds_append,
        ite_eq_left (show x.1 < a.data.size from h)]
    change write (store a x) xs ++ b = write (store (a ++ b) x) xs
    rw [step,ih]
    intro y mem
    simpa only [store,ByteArray.size,Array.size_setIfInBounds] using inside y (.tail _ mem)

structure Input (E : Type) where
  cut : Nat
  pieces : Pieces
  directory : Except E DriverTablesReturn.Directory
  bad : E
  header : ByteArray → Except E ByteArray

def edit (f : ByteArray → Except E ByteArray) (b : ByteArray) : Status E × ByteArray :=
  match f b with
  | .ok t => (.ok (),t)
  | .error e => (.error e,b)

def base (v : Input E) : Job E :=
  ⟨v.cut,DriverTablesReturn.copy v.bad 0 v.pieces,fun b => (.ok (),b),fun b => (.error v.bad,b),
    edit v.header,none⟩

def job (v : Input E) := DriverTablesReturn.install (base v) v.bad v.directory

private theorem copied (v : Input E) (b : ByteArray)
    (fits : DriverContentReturn.Fits b.size v.pieces) :
    (base v).copy b = (.ok (),write b (stores v.pieces)) := by
  obtain ⟨t,ok,eq⟩ := DriverTablesReturn.copied v.bad ByteArray.empty b v.pieces (by
    intro q mem
    exact ⟨Nat.zero_le _,by simpa using fits q mem⟩)
  simp only [ByteArray.empty_append] at eq
  exact eq ▸ ok

theorem borrows (v : Input E) (z : ByteArray) (split : v.cut ≤ z.size)
    (fits : DriverContentReturn.Fits v.cut v.pieces) :
    Borrows (base v) (.ok z) where
  split _ ok := by cases ok; exact split
  copy _ ok i got := by
    cases ok
    have room : DriverContentReturn.Fits (front v.cut z).size v.pieces := by
      simpa [front,ByteArray.size_extract,Nat.min_eq_left split] using fits
    erw [copied v _ room] at got
    cases got
    exact (DriverContentReturn.ordered room).2
  auxiliary _ _ _ _ _ := rfl
  finish _ _ := rfl

/-- Physical law required by DriverContentReturn.installed, for each
successful blocks result identified with v.pieces. Empty notes and
auxiliary work leave the post-copy buffer unchanged. -/
theorem physical (v : Input E) (error : String → E) (b : ByteArray)
    (split : v.cut ≤ b.size) (fits : DriverContentReturn.Fits v.cut v.pieces) :
    content (job v) b = DriverContentReturn.run error v.pieces Except.ok b := by
  have len : (front v.cut b).size = v.cut := by
    simp [front,ByteArray.size_extract,Nat.min_eq_left split]
  have whole := DriverContentReturn.ordered (b := b) (ps := v.pieces)
    (fun q mem => Nat.le_trans (fits q mem) split)
  change content (base v) b = _
  rw [DriverContentReturn.run,whole.1,content,copied v _ (by erw [len]; exact fits)]
  change Except.ok (write (front v.cut b) (stores v.pieces) ++ back v.cut b) =
    Except.ok (write b (stores v.pieces))
  rw [extend,show front v.cut b ++ back v.cut b = b by
    simp [front,back,ByteArray.extract_append_extract,Nat.max_eq_right split]]
  intro x mem
  obtain ⟨q,m,_,lt⟩ := DriverWriters.range mem
  rw [len]
  exact Nat.lt_of_lt_of_le lt (fits q m)

def sites (r : Sites T E G P R U L) (v : L → Input E) :=
  project r (fun l => job (v l))

/-- Specialize Returned to the successful blocks equation of
DriverContentReturn.installed. Only equality of ordered returned shares
and room in the left borrow are required, even for nonzero input. -/
theorem physicalAt (r : Sites T E G P R U L) (v : L → Input E) (native : L)
    (error : String → E) (Returned : Pieces → Prop) {n : Nat}
    (same : ∀ ps, Returned ps → ps = (v native).pieces)
    (split : (v native).cut ≤ n)
    (fits : DriverContentReturn.Fits (v native).cut (v native).pieces) :
    ∀ ps, Returned ps → ∀ b : ByteArray, b.size = n →
      (sites r v).content native b = DriverContentReturn.run error ps Except.ok b := by
  intro ps returned b len
  rw [same ps returned]
  exact physical _ _ b (by rw [len]; exact split) fits

theorem header (v : Input E) : headers (job v) = v.header := by
  funext t
  change observe (edit v.header t) = _
  unfold edit
  cases v.header t <;> rfl

/-- In particular, the result of DriverContentReturn.installed on these
Sites also recovers the *pair* consumed by write_sections. -/
theorem callback (w : Job E) (z i : ByteArray)
    (ok : content w z = .ok i) : side w z = (.ok (),i) := by
  have h := (observeSide w z).trans ok
  cases hside : side w z with
  | mk s b =>
    rw [hside] at h
    cases s <;> simp [observe,Except.map] at h
    exact h ▸ rfl

private theorem writeSize (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih => exact (ih (store b x)).trans Array.size_setIfInBounds

/-- Recover the header producer on the actual table return from just
the encoded records. No assumption on any bytes under the header. -/
theorem recordedAt (h : DriverHeaderReturn.Bytes) (b : ByteArray)
    (len : h.front.length = 288) (space : 288 ≤ b.size) :
    DriverHeaderReturn.project h 288 b = some (emit 0 h.front) := by
  have fit : h.front.length ≤ b.size := by omega
  rw [DriverHeaderReturn.project,DriverHeaderReturn.copied () h b fit]
  change some (emit 0 ((write b (emit 0 h.front)).data.toList.take 288)) = _
  rw [DriverHeaderReturn.splice h b fit,List.take_left' len]

private theorem bounds {n cut : Nat} {ps : Pieces} {dir : DriverTablesReturn.Directory}
    {front : List UInt8} (fits : DriverContentReturn.Fits cut ps)
    (room : dir.Room cut n) (split : cut ≤ n) (space : front.length ≤ n) :
    DriverFreshZeros.Bounded n [stores ps,[],stores dir.pieces,emit 0 front] := by
  intro ws mem x hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨q,m,_,hi⟩ := DriverWriters.range hit
    exact Nat.lt_of_lt_of_le hi (Nat.le_trans (fits q m) split)
  · contradiction
  · obtain ⟨q,m,_,hi⟩ := DriverWriters.range hit
    exact Nat.lt_of_lt_of_le hi (dir.fits room q m).2
  · have hi := (emit_range hit).2
    omega

/-- The ELF64 directory supplies the section count and file offset for
the trace. The native projections below check both before transport. -/
def directoryExtra (e : DriverHeaderReturn.Extra) (dir : DriverTablesReturn.Directory) :=
  {e with shoff := dir.shoff.toUInt64, shnum := (dir.rows.size / 64).toUInt64}

variable {c : Calls T} {x : T.Settings} {us : List T.Object}
  {p : Prepared c x us} {a : R} {d : U}
  {A B I Z M : Type} {src : DriverTypedHeader.Source B I Z M}
  {last : List Z} {seg : Z → DriverHeaderReturn.Segment} {e : DriverHeaderReturn.Extra}
  {arch : A} {fields : DriverTypedHeader.Fields A B I Z M} {call : Option (Nat × List Z)}

/-- The header trace is read from the reached table buffer itself.
The block trace is the empty-note result of the ordered serial batch.
No stage return, successful dispatch projection or other image is an input. -/
def evidence (r : Sites T E G P R U L) (v : L → Input E) (m : L → Fields D F S)
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (native : L) (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (frame : DriverEmptyUnwind.FrameSite plan (m native))
    (empty : frame.size = 0) (miss : frame.referenced = some false)
    (info : (m native).info = none) (iplt : (m native).ifunc_sections = none)
    (interp : (m native).interp_phdr = none)
    (capacity : Nat) (touches : List Nat) (covers : jobs.size ≤ capacity)
    (touch : ∀ i ∈ touches, i < capacity)
    (mapped : (r.fresh native).toOption = DriverFreshZeros.mapped capacity jobs.size touches)
    (schedule : Schedule (queue jobs) (capture (m native) (job (v native))) (zeros jobs.size))
    (fits : DriverContentReturn.Fits (v native).cut (v native).pieces)
    (blocks : c.contents x us (r.binding a) (c.sections plan.frames) plan.addresses =
      some ⟨stores (v native).pieces,[]⟩)
    (dir : DriverTablesReturn.Directory) (made : (v native).directory = .ok dir)
    (query : c.tables x us (r.binding a) (c.sections plan.frames) plan.addresses =
      DriverTablesReturn.trace (v native).directory)
    (room : dir.Room (v native).cut jobs.size)
    (pc : DriverHeaderReturn.Pc src last seg e)
    (pages : call = some (4096,last)) (joined : DriverHeaderTransport.Joined src arch call fields)
    (installed : (v native).header = DriverHeaderReturn.run (v native).bad e seg fields)
    (reserved : 288 ≤ (v native).cut)
    (offset : e.shoff.toNat = dir.shoff) (rows : dir.rows.size = 64 * e.shnum.toNat)
    (records : c.headers x us (r.binding a) (c.sections plan.frames) plan.addresses =
      some (emit 0 (DriverHeaderReturn.encodePc (directoryExtra e dir) 62 4 4096
        (last.map seg)).front))
    (noId : r.emit native = (sites r v).buffer native)
    (identify : ∀ image, c.identify x image = some image) :
    Evidence (sites r v) p a d (fun l => capture (m l) (job (v l))) := by
  have eh := frame.guard empty miss
  have split : (v native).cut ≤ jobs.size := by
    have := room.start
    have := room.apart
    have := room.stop
    unfold DriverTablesReturn.Directory.namesEnd at *
    omega
  have size : (zeros jobs.size).size = jobs.size := Array.size_replicate
  have borrow := borrows (v native) (zeros jobs.size) (by rw [size]; exact split) fits
  have fresh : r.fresh native = .ok (zeros jobs.size) := by
    rw [DriverFreshZeros.mapped_eq covers touch] at mapped
    cases h : r.fresh native <;> simp [h,Except.toOption] at mapped
    exact mapped ▸ rfl
  have chain := buffer r (fun l => job (v l)) native (by
    rw [fresh]
    exact ⟨borrow.split,borrow.copy,borrow.auxiliary,borrow.finish⟩)
  have one := Option.some.inj (jobs.contents.symm.trans blocks)
  have first := DriverContentReturn.content (sites r v) native jobs
    (fun _ => (v native).bad) (v native).pieces Except.ok
    (fun b len => physical _ _ b (by rw [len]; exact split) fits)
    (fun q mem => Nat.le_trans (fits q mem) split) (by rw [one])
    (by intro i _; rw [one]; rfl)
  have second := DriverTablesReturn.installed r (fun l => base (v l)) (v native).bad
    (fun l => (v l).directory) native jobs dir made query room borrow
  obtain ⟨dyn,unwind⟩ := DriverEmptyDynamic.direct jobs schedule.runs info iplt interp eh
  have same : directoryExtra e dir = e := by
    simp [directoryExtra,← offset,rows]
  rw [same] at records
  let h := DriverHeaderReturn.encodePc e 62 4 4096 (last.map seg)
  have len : h.front.length = 288 := by
    rw [DriverHeaderReturn.length,List.length_map,pc.three]
  have four : jobs.four = stores dir.pieces := by
    apply Option.some.inj
    rw [← jobs.tables,query,made]
    simp [DriverTablesReturn.trace,Except.toOption,guard,room.apart]
  have bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.one.notes,jobs.four,jobs.five] := by
    rw [one,four,Option.some.inj (jobs.headers.symm.trans records)]
    exact bounds fits room split (by rw [len]; exact Nat.le_trans reserved split)
  let t := write (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)) jobs.four
  have recorded := records.trans (recordedAt h t len (by
    rw [show t.size = jobs.size by unfold t; rw [writeSize,writeSize,size]]
    exact Nat.le_trans reserved split)).symm
  have lastWrite := DriverHeaderReturn.pcHeaders (sites r v) native jobs (v native).bad
    pc pages joined t (by
      rw [dyn,unwind]
      simpa [DriverFreshZeros.Bounded] using bounded) recorded
    ((header (v native)).trans installed) first second
  exact ⟨binding,objects,plan,native,checked,assigned,frames,addresses,jobs,frame,empty,miss,
    info,iplt,interp,chain,capacity,touches,covers,touch,mapped,schedule,bounded,
    projection _ _ _ info iplt interp eh,
    callback (job (v native)) _ _ first,
    second,lastWrite,noId,identify⟩

#print axioms physicalAt
#print axioms projection
#print axioms callback
#print axioms evidence
end LinkReference.Equivalence.DriverWriterInstall
