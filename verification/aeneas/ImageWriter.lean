import ImageFilled
import CacheFront
import ParseRun

/-! **The file that a link writes is the image of what it kept.** `Image::write` puts the header, the keys and the notes in place, then the entries and paths, lets
threads fill the tables of each input, and seals the entries.

About threads one thing is assumed (`FillsParts`): `fill_parts` cuts a buffer at the given places and gives each part to one call, which nothing else touches. It is
stated for any filling, and holds of any way to divide the work. -/
open Aeneas Aeneas.Std Result
open ParseRun (same)
namespace ImageWriter
open CacheImage CacheClaims CacheFields CacheWrites CacheBytes CacheEncode CacheWritten ImagePlace ImageEntries ImageTables ImageFilled bald_input_cache_writer
  bald_input_cache_writer.bald_input_cache_image
open bald_input_cache_writer.parallel (Parts)
variable {σ : Type} [Foreign σ]

/-- `n` parts of `d` lie one after the other up to its end, part `i` from `at_ i` on. In `d'` each is as one call of `fill` left it, and what is before the first is
as it was. -/
structure Parted {P : Type} (I : Parts P) (p : P) (n : Nat) (d d' : Bytes) (at_ : Nat → Nat) : Prop where
  length : d'.length = d.length
  starts : ∀ i, i < n → ∃ k s : Std.Usize, k.val = i ∧ I.start p k = ok s ∧ s.val = at_ i
  last : at_ n = d.length
  order : ∀ i, i < n → at_ i ≤ at_ (i+1)
  each : ∀ i, i < n → ∃ (k : Std.Usize) (t t' : Slice Std.U8), k.val = i ∧ t.val = part d (at_ i) (at_ (i+1) - at_ i) ∧
    I.fill p k t = ok (.Ok (),t') ∧ part d' (at_ i) (at_ (i+1) - at_ i) = t'.val
  before : part d' 0 (at_ 0) = part d 0 (at_ 0)

/-- **What is assumed about `fill_parts`.** -/
def FillsParts (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ {P : Type} (I : Parts P) (threads n : Std.Usize) (d d' : Slice Std.U8) (p : P),
  parallel.fill_parts (σ := σ) I threads d n p = ok (.Ok (),d') → ∃ at_, Parted I p n.val d.val d'.val at_

/-- Where the parts of a chain of rows start. -/
theorem chain_starts {T : Type} {symbol p e : Nat} {l : List (Record σ)} {k : List (Row T)} (c : Chain (Laid symbol) p l k e) :
    ∃ at_ : Nat → Nat, at_ 0 = p ∧ at_ k.length = e ∧ ∀ (i : Nat) row, k[i]? = some row → row.meta.val = at_ i ∧ stop row = at_ (i+1) := by
  induction c with
  | nil p => exact ⟨fun _ => p,rfl,rfl,by simp⟩
  | @cons p m e r s l k one _ ih =>
    obtain ⟨f,zero,last,each_⟩ := ih
    refine ⟨fun i => match i with | 0 => p | i+1 => f i,rfl,last,fun i row at_ => ?_⟩
    cases i with
    | zero =>
      obtain rfl : s = row := by simpa using at_
      exact ⟨one.meta,by unfold stop; rw [← one.next]; exact zero.symm⟩
    | succ i => exact each_ i row (by simpa using at_)

variable [Calls σ]

/-- The writer of a table that some inputs lack. -/
def lifted {F : Type} (fn : core.ops.function.FnOnce F (Slice Std.U8) (Done × Slice Std.U8)) :
    core.ops.function.FnOnce (Option F) (Slice Std.U8) (Done × Slice Std.U8) :=
  ⟨fun o t => match o with | some f => fn.call_once f t | none => fail .panic⟩

/-- The writers of the tables of each input, as the image has them. -/
def writers (self : bald_input_cache_writer.Image (σ := σ)) : Writers (Option (Row EntryPlan)) (Option (Row EntryPlan))
    (Option (PartsImage.fill.closure_2 (σ := σ))) where
  gI := lifted PartsImage.fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut7SliceU8ResultTupleFailure
  mI := lifted PartsImage.fill.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7SliceU8ResultTupleFailure
  pI := lifted PartsImage.fill.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut11SliceU8ResultTupleFailure
  gc i := self.rows.val[i]?
  merged i := self.rows.val[i]?
  patch i := do let b ← self.blobs.val[i]?; let r ← self.records.val[i]?; some (b,r,self)

/-- One part: the tables of one input. -/
theorem part_filled {self : bald_input_cache_writer.Image (σ := σ)} {i : Std.Usize} {t t' : Slice Std.U8}
    (run : Image.Insts.Bald_input_cache_writerParallelParts.fill self i t = ok (.Ok (),t')) {r row} (hr : self.records.val[i.val]? = some r)
    (hw : self.rows.val[i.val]? = some row) :
    fill (σ := σ) (writers self).gI (writers self).mI (writers self).pI t row.meta r row ((writers self).gc i.val) ((writers self).merged i.val)
      ((writers self).patch i.val) = ok (.Ok (),t') := by
  have got {α : Type} {l : Slice α} {x y : α} (h : Slice.index_usize l i = ok x) (h' : l.val[i.val]? = some y) : x = y := by
    have : i.val < l.val.length := (List.getElem?_eq_some_iff.mp h').1
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,h'] at h
    exact (same h).symm
  unfold Image.Insts.Bald_input_cache_writerParallelParts.fill at run
  obtain ⟨r',a,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨w',b,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨blob,c,run⟩ := ParseRun.bind_ok.mp run
  cases got a hr
  cases got b hw
  have hb : self.blobs.val[i.val]? = some blob := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at c
    split at c
    · simp at c
    · rename_i y e; rw [e,same c]
  obtain ⟨m,at_,run⟩ := ParseRun.bind_ok.mp run
  obtain rfl : row.meta = m := same at_
  obtain ⟨⟨o,u⟩,filled,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨res,mapped,run⟩ := ParseRun.bind_ok.mp run
  cases same run
  cases o with
  | Err _ =>
    obtain ⟨_,_,mapped⟩ := ParseRun.bind_ok.mp mapped
    cases same mapped
  | Ok _ =>
    simp only [writers,hr,hw,hb]
    exact filled

omit [Foreign σ] [Calls σ] in
/-- A range of a buffer, and what putting other bytes there gives. -/
theorem range_is {d : Slice Std.U8} {n : Std.Usize} {o back} (room : n.val ≤ d.val.length) (run : range_mut d 0#usize n = ok (o,back)) :
    ∃ t, o = some t ∧ t.val = part d.val 0 n.val ∧ ∀ x : Slice Std.U8, x.val.length = n.val → (back (some x)).val = put d.val 0 x.val := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨m,sum,mv⟩ := add_ok 0#usize n (by simp; omega)
  have mv : m.val = n.val := by simpa using mv
  obtain ⟨t,b,cut,tv,set⟩ := get_mut_exact d 0#usize m (by simp) (by omega)
  have : range_mut d 0#usize n = ok (some t,b) := by
    unfold range_mut
    simp only [lift,sum,some_try,bind_ok]
    exact cut
  rw [this] at run
  cases same run
  exact ⟨t,rfl,by rw [tv,mv]; rfl,fun x len => by simpa using set x (by rw [mv]; simpa using len)⟩

/-- **The threads leave the tables of each input where its row says,** each written once by the writer that was proved for one input, and change nothing else. -/
theorem tables_copied (law : FillsParts σ) {self : bald_input_cache_writer.Image (σ := σ)} {symbol p : Nat} {d e : Slice Std.U8}
    (chain : Chain (Laid symbol) p self.records.val self.rows.val self.header.notes_offset.val) (whole : p % 8 = 0) (room : self.header.notes_offset.val ≤ d.val.length)
    (run : Image.tables self d = ok (.Ok (),e)) : Copied (writers self) self.records.val self.rows.val d.val e.val := by
  unfold Image.tables at run
  obtain ⟨⟨o,back⟩,cut,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨t,rfl,tv,put_⟩ := range_is room cut
  obtain ⟨⟨r,b1⟩,h1,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same h1)
  obtain ⟨⟨r,b2⟩,h2,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same h2)
  obtain ⟨⟨r,t'⟩,filled,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same run)
  obtain ⟨at_,parted⟩ := law _ _ _ _ _ _ filled
  have tl : t.val.length = self.header.notes_offset.val := by rw [tv]; exact part_length _ _ _ (by omega)
  have ev := put_ t' (by rw [parted.length,tl])
  have t'l : t'.val.length = self.header.notes_offset.val := by rw [parted.length,tl]
  obtain ⟨f,zero,last,rows⟩ := chain_starts chain
  obtain ⟨_,many,known⟩ := tables_known chain whole
  have count : (Slice.len self.rows).val = self.rows.val.length := by simp
  rw [count] at parted
  -- The places at which the threads cut are those of the rows.
  have agree (i : Nat) (le : i ≤ self.rows.val.length) : at_ i = f i := by
    by_cases lt : i < self.rows.val.length
    · obtain ⟨k,s,rfl,start,sv⟩ := parted.starts i lt
      have here := List.getElem?_eq_getElem lt
      rw [← (rows _ _ here).1,← sv]
      unfold Image.Insts.Bald_input_cache_writerParallelParts Image.Insts.Bald_input_cache_writerParallelParts.start at start
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,here,bind_ok] at start
      exact congrArg _ (same start).symm
    · obtain rfl : i = self.rows.val.length := by omega
      rw [parted.last,last,tl]
  have inner (a k : Nat) (le : a + k ≤ self.header.notes_offset.val) : part (put d.val 0 t'.val) a k = part t'.val a k := by
    have := part_inner d.val 0 t'.val a k (by omega) (by omega) (by omega)
    simpa using this
  have before (a k : Nat) (le : a + k ≤ self.header.notes_offset.val) : part t.val a k = part d.val a k := by
    rw [tv,part_part _ _ _ _ _ (by omega)]; simp
  show Copied _ _ _ _ (back (some t')).val
  rw [ev]
  refine ⟨put_length _ _ _,fun i r row hr hw => ?_,fun a k apart => ?_⟩
  · have lt := (List.getElem?_eq_some_iff.mp hw).1
    obtain ⟨m_,s_⟩ := rows i row hw
    obtain ⟨k,u,u',rfl,uv,run,uv'⟩ := parted.each i lt
    have le : row.meta.val + (stop row - row.meta.val) ≤ self.header.notes_offset.val := by
      obtain ⟨_,_,laid,le⟩ := known _ r row hr hw
      have := (laid_le laid).2.2.2.2.2.2
      omega
    rw [agree _ (by omega),agree _ (by omega),← m_,← s_] at uv uv'
    exact ⟨u,u',by rw [uv,before _ _ le],part_filled run hr hw,by rw [inner _ _ le]; exact uv'⟩
  · -- A byte that changed is in one of the parts.
    refine List.ext_getElem? fun j => ?_
    simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
    split
    swap; · rfl
    rename_i lt
    rw [put_get _ _ _ (by omega)]
    split
    swap; · rfl
    rename_i inside
    have low : a + j < self.header.notes_offset.val := by omega
    simp only [Nat.sub_zero]
    have base : t.val[a+j]? = d.val[a+j]? := by
      rw [tv]; simp only [part,Stub.field,List.getElem?_take,List.drop_zero]; rw [ite_eq_left low]
    rw [← base]
    by_cases first : a + j < at_ 0
    · have := congrArg (·[a+j]?) parted.before
      simpa [part,Stub.field,List.getElem?_take,first] using this
    · exfalso
      -- The last part that starts at or before the byte also ends behind it.
      have climb : ∀ n, n ≤ self.rows.val.length → a + j < at_ n → ∃ i, i < n ∧ at_ i ≤ a + j ∧ a + j < at_ (i+1) := by
        intro n
        induction n with
        | zero => intro _ h; exact absurd h first
        | succ n ih =>
          intro le h
          by_cases at' : a + j < at_ n
          · obtain ⟨i,lt,x⟩ := ih (by omega) at'; exact ⟨i,by omega,x⟩
          · exact ⟨n,by omega,by omega,h⟩
      obtain ⟨i,il,lo,hi⟩ := climb _ (Nat.le_refl _) (by rw [parted.last,tl]; exact low)
      have here := List.getElem?_eq_getElem il
      obtain ⟨m_,s_⟩ := rows i _ here
      rw [agree _ (by omega)] at lo hi
      have := apart i _ here
      omega

/-! ### Sealing -/

omit [Foreign σ] [Calls σ] in
theorem range_next {it next : core.ops.range.Range Std.Usize} {o} (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (o,next)) :
    (o = none ∧ it.«end».val ≤ it.start.val) ∨ (o = some it.start ∧ it.start.val < it.«end».val ∧ next.«end» = it.«end» ∧ next.start.val = it.start.val + 1) := by
  by_cases lt : it.start.val < it.«end».val
  · obtain ⟨⟨a,b⟩,run',rfl,v,e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec it lt)
    cases same (run'.symm.trans run)
    exact .inr ⟨rfl,lt,e,v⟩
  · have : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none,it) := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt]
    cases same (this.symm.trans run)
    exact .inl ⟨rfl,by omega⟩

omit [Foreign σ] [Calls σ] in
/-- An error passes `?` as it is. -/
theorem refused {U E : Type} {x : E} {r : core.result.Result U E}
    (out : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual U (core.convert.FromSame E) (.Err x : core.result.Result Never E) = ok r) : r = .Err x := by
  simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,eq_comm] using out

omit [Foreign σ] [Calls σ] in
/-- A step of a function that returns early if it fails. -/
theorem stepped {A B : Type} {m : Result (core.result.Result Unit Str × A)} {k : core.result.Result Unit Str × A → Result (core.result.Result B Str × A)} {b : B} {z : A}
    (run : (do let p ← m; k p) = ok (.Ok b,z)) (stop : ∀ x a w, k (.Err x,a) ≠ ok (.Ok b,w)) : ∃ a, m = ok (.Ok (),a) ∧ k (.Ok (),a) = ok (.Ok b,z) := by
  obtain ⟨⟨r,a⟩,here,run⟩ := ParseRun.bind_ok.mp run
  cases r with
  | Err x => exact absurd run (stop x a z)
  | Ok u => exact ⟨a,here,run⟩

/-- The loop seals one entry after the other. -/
theorem seal_run {seed : Std.U32} : ∀ (r : Nat) (it : core.ops.range.Range Std.Usize) (d e : Slice Std.U8), it.«end».val - it.start.val = r →
    bald_input_cache_writer.seal_loop (σ := σ) it d seed = ok (.Ok (),e) → ∃ l : List Std.Usize, l.map (·.val) = List.range' it.start.val r ∧ sealAll σ seed l d = ok (some e) := by
  intro r
  induction r with
  | zero =>
    intro it d e left run
    rw [bald_input_cache_writer.seal_loop,loop.eq_def] at run
    unfold bald_input_cache_writer.seal_loop.body at run
    obtain ⟨y,step,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨⟨o,next⟩,took,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨rfl,_⟩ | ⟨rfl,lt,_⟩ := range_next took
    · cases same step
      cases same run
      exact ⟨[],rfl,rfl⟩
    · omega
  | succ r ih =>
    intro it d e left run
    rw [bald_input_cache_writer.seal_loop,loop.eq_def] at run
    unfold bald_input_cache_writer.seal_loop.body at run
    obtain ⟨y,step,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨⟨o,next⟩,took,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨rfl,_⟩ | ⟨rfl,lt,stop_,start_⟩ := range_next took
    · omega
    obtain ⟨⟨o,d'⟩,sealed_,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨res,mapped,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨cf,went,step⟩ := ParseRun.bind_ok.mp step
    cases o with
    | Err _ =>
      obtain ⟨_,_,mapped⟩ := ParseRun.bind_ok.mp mapped
      cases same mapped
      cases same went
      obtain ⟨r1,out,step⟩ := ParseRun.bind_ok.mp step
      cases refused out
      cases same step
      cases same run
    | Ok _ =>
      cases same mapped
      cases same went
      cases same step
      obtain ⟨l,order,all⟩ := ih next d' e (by rw [stop_,start_]; omega) run
      refine ⟨it.start :: l,by rw [List.map_cons,order,start_]; rfl,?_⟩
      unfold sealAll
      rw [sealed_]
      simpa using all

#print axioms tables_copied
end ImageWriter
