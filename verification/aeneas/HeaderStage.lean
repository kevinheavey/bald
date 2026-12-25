import BaldStages
import HeaderRead
import NoteBytes
import SectionPlan

/-! What the written headers say to the reference about the layout. -/
open Aeneas Aeneas.Std Result
namespace HeaderStage
open HeaderRows HeaderBytes HeaderRead
open BaldStage hiding Sound Table
set_option linter.unusedSimpArgs false
abbrev Layout := bald_output_program_headers.ElfHeaderLayout

/-- A segment in the other translation. The numbers of its sections do not matter here, and the link changes them when empty sections go. -/
def segment (s : Segment) : bald_output_apply_types.bald_layout_placement.Segment :=
  ⟨s.flags,0#usize,0#usize,s.vaddr,s.paddr,s.offset,s.filesz,s.memsz,s.align⟩

def threadHeader (t : bald_output_program_headers.bald_layout_types.TlsInfo) : Relr.Dynamic.TlsLayout.Mir.Header :=
  ⟨t.vaddr.val,t.paddr.val,t.offset.val,t.filesz.val,t.memsz.val,t.align.val⟩

/-- The writer of the headers gets the addresses that layout settled. -/
structure Described (l : Layout) (a : Addresses) : Prop where
  static : Static l
  /-- LLD states wider alignments, and makes the file longer for them. -/
  gnu : l.lld = false
  machine : l.output_machine.val = 62
  segments : a.segments = l.segments.val.map segment
  page : a.page = l.load_align.val
  tls : a.block = l.tls.map threadHeader
  index : (l.eh_hdr_sec = none ∧ a.index = none) ∨ ∃ (id : Std.U32) (x : HeaderRows.Section) (s : _), l.eh_hdr_sec = some id ∧
    l.outsecs.val[id.val]? = some x ∧ a.index = some s ∧
    s.offset.val = x.offset.val ∧ s.vaddr.val = x.addr.val ∧ s.filesz.val = x.size.val ∧ s.memsz.val = x.size.val
  entry : a.entry = l.entry_addr.val
  planned : l.phnum.val = count l + l.spare_program_headers.val
  /-- The reference reads at most 64 KiB of program headers. -/
  few : 0 < l.phnum.val ∧ l.phnum.val ≤ 1170
  headers : 64 + 56 * l.phnum.val ≤ a.headers

variable {l : Layout} {a : Addresses}

theorem same_step (h : Described l a) (s : Segment) : a.step (segment s) = step l s := by
  simp only [Addresses.step,step,h.page,segment,h.gnu,h.static.fixed.1,true_and]

theorem same_start (h : Described l a) (s : Segment) :
    a.start (segment s) = if s.filesz.val ≠ 0 then s.offset.val else hollow l.segments.val s l.load_align.val (step l s) := by
  unfold Addresses.start hollow
  rw [same_step h,h.segments,h.page,List.filter_map,List.getLast?_map]
  have e : ((fun t : bald_output_apply_types.bald_layout_placement.Segment => decide (t.filesz.val ≠ 0 ∧ t.vaddr.val < (segment s).vaddr.val ∧
      (segment s).vaddr.val / l.load_align.val * l.load_align.val < t.vaddr.val + t.filesz.val)) ∘ segment) = fun t => decide (Shares s l.load_align.val t) := by
    funext t; exact decide_eq_decide.mpr Iff.rfl
  rw [e]
  cases (l.segments.val.filter fun t => decide (Shares s l.load_align.val t)).getLast? <;> rfl

theorem load_row (h : Described l a) {s : Segment} {r : HeaderRows.Phdr} (row : LoadRow l s r) : program r = a.program (segment s) := by
  unfold program Addresses.program
  rw [same_start h,same_step h,row.kind,row.offset,row.flags,row.vaddr,row.paddr,row.filesz,row.memsz,row.align]
  rfl

theorem filtered {α β} (p : β → Bool) (f : α → β) (xs : List α) (h : ∀ x ∈ xs, p (f x) = false) : (xs.map f).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro y m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  simp [h x mem]

theorem whole {α β} (p : β → Bool) (f : α → β) (xs : List α) (h : ∀ x ∈ xs, p (f x) = true) : (xs.map f).filter p = xs.map f := by
  rw [List.filter_eq_self]
  intro y m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  exact h x mem

/-- The reference finds the segments of the layout, and rows that ask for nothing. -/
theorem table (h : Described l a) {rows : List HeaderRows.Phdr} (t : HeaderRows.Table l rows) {b : ByteArray} (read : LinkReference.loads b = rows.map program) :
    BaldStage.Table a b ∧
      ∀ h ∈ LinkReference.loads b, h.segment.kind ≠ 2 ∧ h.segment.kind ≠ 3 ∧ (h.segment.kind = 0x6474e551 → h.flags = 6) := by
  obtain ⟨w,ls,x,y,index,z,rfl,loads_,quiet,index_⟩ := t.parts
  have q (r) (m : r ∈ w ++ x ++ y ++ z) := (quiet r m).1
  have qw : ∀ r ∈ w, Quiet r := fun r m => q r (by simp [m])
  have qx : ∀ r ∈ x, Quiet r := fun r m => q r (by simp [m])
  have qy : ∀ r ∈ y, Quiet r := fun r m => q r (by simp [m])
  have qz : ∀ r ∈ z, Quiet r := fun r m => q r (by simp [m])
  have ones : ∀ r ∈ ls, r.p_type.val = 1 := by
    intro r m
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
    exact (List.forall₂_iff_get.mp loads_).2 i (by rw [loads_.length_eq]; exact lt) lt |>.kind
  have rows_ : ls.map program = a.loads := by
    unfold Addresses.loads
    rw [h.segments,List.map_map]
    clear ones read q quiet t
    generalize l.segments.val = ss at loads_
    induction loads_ with
    | nil => rfl
    | cons r _ ih => rw [List.map_cons,List.map_cons,ih,load_row h r]; rfl
  have idx : ∀ r ∈ index, r.p_type.val = 0x6474e550 := by
    rcases index_ with ⟨_,rfl⟩ | ⟨r,rfl,_,_,_,_,k,_⟩
    · simp
    · simpa using k
  have pick (k : Nat) : (LinkReference.loads b).filter (·.segment.kind == k) =
      (w.map program).filter (·.segment.kind == k) ++ (ls.map program).filter (·.segment.kind == k) ++ (x.map program).filter (·.segment.kind == k) ++
        ((l.tls.toList.map threadRow).map program).filter (·.segment.kind == k) ++ (y.map program).filter (·.segment.kind == k) ++
        (index.map program).filter (·.segment.kind == k) ++ (z.map program).filter (·.segment.kind == k) := by
    rw [read]; simp only [List.map_append,List.filter_append]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [pick,filtered _ _ w (fun r m => by simpa [program] using (qw r m).1),whole _ _ ls (fun r m => by simp [program,ones r m]),filtered _ _ x (fun r m => by simpa [program] using (qx r m).1),
      filtered _ _ _ (by simp [program,threadRow]),filtered _ _ y (fun r m => by simpa [program] using (qy r m).1),
      filtered _ _ index (fun r m => by simp [program,idx r m]),filtered _ _ z (fun r m => by simpa [program] using (qz r m).1)]
    simpa using rows_
  · unfold LinkReference.Tls.Audit.headerRows
    rw [pick,filtered _ _ w (fun r m => by simpa [program] using (qw r m).2.2.2.1),filtered _ _ ls (fun r m => by simp [program,ones r m]),filtered _ _ x (fun r m => by simpa [program] using (qx r m).2.2.2.1),
      whole _ _ _ (by simp [program,threadRow]),filtered _ _ y (fun r m => by simpa [program] using (qy r m).2.2.2.1),
      filtered _ _ index (fun r m => by simp [program,idx r m]),filtered _ _ z (fun r m => by simpa [program] using (qz r m).2.2.2.1),h.tls]
    cases l.tls <;> simp [program,threadRow,threadHeader]
  · rw [pick,filtered _ _ w (fun r m => by simpa [program] using (qw r m).2.2.2.2.1),filtered _ _ ls (fun r m => by simp [program,ones r m]),filtered _ _ x (fun r m => by simpa [program] using (qx r m).2.2.2.2.1),
      filtered _ _ _ (by simp [program,threadRow]),filtered _ _ y (fun r m => by simpa [program] using (qy r m).2.2.2.2.1),
      whole _ _ index (fun r m => by simp [program,idx r m]),filtered _ _ z (fun r m => by simpa [program] using (qz r m).2.2.2.2.1)]
    rcases index_ with ⟨none_,rfl⟩ | ⟨r,rfl,id,s,some_,there,k,o,v,f,m,mode⟩
    · rcases h.index with ⟨_,e⟩ | ⟨id,_,_,e,_⟩
      · simp [e]
      · rw [none_] at e; cases e
    · rcases h.index with ⟨e,_⟩ | ⟨id',s',t,e,there',is,o',v',f',m'⟩
      · rw [some_] at e; cases e
      · rw [some_] at e; cases e
        rw [there] at there'; cases there'
        simp [is,program,k,o,v,f,m,mode,o',v',f',m']
  · intro p mem
    rw [read] at mem
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
    simp only [List.mem_append] at m
    rcases m with (((((m | m) | m) | m) | m) | m) | m
    · exact ⟨(qw r m).2.1,(qw r m).2.2.1,(qw r m).2.2.2.2.2⟩
    · simp [program,ones r m]
    · exact ⟨(qx r m).2.1,(qx r m).2.2.1,(qx r m).2.2.2.2.2⟩
    · obtain ⟨t',_,rfl⟩ := List.mem_map.mp m
      simp [program,threadRow]
    · exact ⟨(qy r m).2.1,(qy r m).2.2.1,(qy r m).2.2.2.2.2⟩
    · simp [program,idx r m]
    · exact ⟨(qz r m).2.1,(qz r m).2.2.1,(qz r m).2.2.2.2.2⟩

/-- Every row ends in the first `n` bytes of the file. -/
theorem inside (h : Described l a) {rows : List HeaderRows.Phdr} (t : HeaderRows.Table l rows) {n : Nat} (fits : Fits l n)
    (extent : ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ n) : ∀ r ∈ rows, r.p_offset.val + r.p_filesz.val ≤ n := by
  obtain ⟨w,ls,x,y,index,z,rfl,loads_,quiet,index_⟩ := t.parts
  have held (r) (m : r ∈ w ++ x ++ y ++ z) := (quiet r m).2 n fits
  intro r m
  simp only [List.mem_append] at m
  rcases m with (((((m | m) | m) | m) | m) | m) | m
  · exact held r (by simp [m])
  · obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
    have lt' : i < l.segments.val.length := by rw [loads_.length_eq]; exact lt
    have row := load_row h ((List.forall₂_iff_get.mp loads_).2 i lt' lt)
    have := extent (a.program (segment l.segments.val[i]))
      (List.mem_map_of_mem (by rw [h.segments]; exact List.mem_map_of_mem (List.getElem_mem lt')))
    exact (congrArg (fun h : LinkReference.Program => h.segment.offset + h.segment.filesz) row).trans_le this
  · exact held r (by simp [m])
  · obtain ⟨t',mem,rfl⟩ := List.mem_map.mp m
    exact fits.tls t' (by simpa using mem)
  · exact held r (by simp [m])
  · rcases index_ with ⟨_,rfl⟩ | ⟨r',rfl,id,s,some_,there,_,o,_,f,_⟩
    · simp at m
    · obtain rfl : r = r' := by simpa using m
      rw [o,f]
      exact fits.sections id s (.inr (.inl some_)) there
  · exact held r (by simp [m])

/-! ## The bytes of the file -/

/-- `write_notes` copies each piece to its place. -/
def lay (b : List Std.U8) (q : NoteBytes.Piece) : List Std.U8 := b.take q.1.val ++ q.2.val ++ b.drop (q.1.val + q.2.val.length)

theorem lay_length {b : List Std.U8} {q : NoteBytes.Piece} (h : q.1.val + q.2.val.length ≤ b.length) : (lay b q).length = b.length := by
  simp only [lay,List.length_append,List.length_take,List.length_drop]; omega

theorem lay_outside {b : List Std.U8} {q : NoteBytes.Piece} (h : q.1.val + q.2.val.length ≤ b.length) {i : Nat}
    (out : i < q.1.val ∨ q.1.val + q.2.val.length ≤ i) : (lay b q)[i]? = b[i]? := by
  unfold lay
  rcases out with lt | ge
  · rw [List.append_assoc,List.getElem?_append_left (by rw [List.length_take]; omega),List.getElem?_take_of_lt lt]
  · rw [List.getElem?_append_right (by simp only [List.length_append,List.length_take]; omega),List.getElem?_drop]
    congr 1
    simp only [List.length_append,List.length_take]
    omega

theorem lay_inside {b : List Std.U8} {q : NoteBytes.Piece} (h : q.1.val + q.2.val.length ≤ b.length) {i : Nat}
    (lt : i < q.2.val.length) : (lay b q)[q.1.val + i]? = q.2.val[i]? := by
  unfold lay
  rw [List.getElem?_append_left (by simp only [List.length_append,List.length_take]; omega),
    List.getElem?_append_right (by rw [List.length_take]; omega)]
  congr 1
  rw [List.length_take]
  omega

theorem lay_all (ps : List NoteBytes.Piece) (b : List Std.U8) (h : ∀ q ∈ ps, q.1.val + q.2.val.length ≤ b.length) :
    (ps.foldl lay b).length = b.length ∧ ∀ i, (∀ q ∈ ps, i < q.1.val ∨ q.1.val + q.2.val.length ≤ i) → (ps.foldl lay b)[i]? = b[i]? := by
  induction ps generalizing b with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons q qs ih =>
    have one := lay_length (h q (by simp))
    obtain ⟨len,same⟩ := ih (lay b q) (fun r m => by rw [one]; exact h r (by simp [m]))
    exact ⟨len.trans one,fun i out => (same i fun r m => out r (by simp [m])).trans (lay_outside (h q (by simp)) (out q (by simp)))⟩

theorem size_of (s : Slice Std.U8) : (bytesOf s).size = s.val.length := by simp [bytesOf,ByteArray.size]

theorem byte (s : Slice Std.U8) (i : Nat) : (bytesOf s).data[i]? = s.val[i]?.map fun x => x.val.toUInt8 := by simp [bytesOf]

/-! ## The stage -/

/-- What the writers of the stage work with. -/
structure Work where
  notes : bald_output_notes.NoteLayout
  /-- The parts of output sections that the linker itself fills. -/
  own : Slice NoteBytes.Own
  layout : Layout
  shoff : Std.U64
  shnum : Std.U64
  /-- Where the symbol tables start, behind everything that is loaded. -/
  base : Std.U64
  tail : bald_output_section_headers.TailLayout
  plan : bald_output_section_headers.SectionHeaderPlan
  tables : bald_output_section_headers.SymbolTables

variable {σ τ : Type} [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]

/-- The stage makes the second file from the first: the notes, the headers at
the start, and the section names and headers at the end. The symbol tables also belong
to the end. Nothing is said about their contents. -/
def Made (σ τ : Type) [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ] (par : bald_output_program_headers.bald_par.Par)
    (w : Work) (old new : Slice Std.U8) : Prop :=
  ∃ (ps : _) (noted mid symbols last : Slice Std.U8), bald_output_notes.notes (σ := σ) w.notes w.own = ok ps ∧ noted.val = ps.val.foldl lay old.val ∧
    bald_output_program_headers.write_elf_headers par noted w.layout w.shoff w.shnum = ok (.Ok (),mid) ∧
    symbols.val.length = mid.val.length - w.base.val ∧
    bald_output_section_headers.write (σ := τ) symbols w.base w.tail w.plan w.tables = ok (.Ok (),last) ∧
    new.val = mid.val.take w.base.val ++ last.val

/-- What the writers get, for a file of this size. -/
structure Given (w : Work) (s : BaldStage.Sections) (a : Addresses) (n : Nat) : Prop where
  described : Described w.layout a
  room : NoteBytes.Room w.notes w.own.val
  sections : ∀ (k : Nat) (x : NoteBytes.Section), w.notes.outsecs.val[k]? = some x → ∃ o, a.outputs[k]? = some o ∧
    o.offset.val = x.offset.val ∧ o.size.val = x.size.val ∧ o.sh_type.val = x.sh_type.val ∧ o.flags.val = x.flags.val
  metadata : ∀ id k, NoteBytes.Meta w.notes id k → NoteBytes.number id ∈ s.metadata ∧
    ∀ x, w.notes.outsecs.val[NoteBytes.number id]? = some x → x.flags.val &&& 2 ≠ 0 ∧ NoteBytes.start w.own.val id + k ≤ x.size.val ∧
      x.offset.val + x.size.val ≤ n
  /-- The build ID starts its section. -/
  identity : ∀ v, w.notes.build_id = some v → s.note = some (NoteBytes.number v.section) ∧ NoteBytes.number v.section ∉ s.metadata ∧
    NoteBytes.start w.own.val v.section = 0 ∧ ∀ x, w.notes.outsecs.val[NoteBytes.number v.section]? = some x →
      x.sh_type.val ≠ 8 ∧ x.flags.val &&& 2 ≠ 0 ∧ 16 + v.value.val ≤ x.size.val
  sorted : a.headers ≤ w.base.val ∧ a.finish ≤ w.base.val ∧ w.base.val ≤ n
  shape : 0 < w.shnum.val ∧ w.shnum.val < 2 ^ 32 ∧ 0 < w.shoff.val

/-- The same, for sections that stage 85 placed. -/
structure Settled (w : Work) (s : BaldStage.Sections) (a : Addresses) (n : Nat) : Prop extends Given w s a n where
  files : ∀ k i, Zone a k i → a.headers ≤ i ∧ i < a.finish ∧ ∀ m, m ≠ k → ¬Zone a m i

theorem stored_zone {w : Work} {s a n} (set : Settled w s a n) {id : NoteBytes.Id} {at_ k : Nat} (st : NoteBytes.Stored w.notes w.own.val id at_)
    (fits : ∀ x, w.notes.outsecs.val[NoteBytes.number id]? = some x → x.flags.val &&& 2 ≠ 0 ∧ NoteBytes.start w.own.val id + k ≤ x.size.val) :
    ∀ i, at_ ≤ i → i < at_ + k → Zone a (NoteBytes.number id) i := by
  obtain ⟨x,there,bits,rfl⟩ := st
  obtain ⟨o,out,eo,es,et,ef⟩ := set.sections _ _ there
  obtain ⟨alloc_,size⟩ := fits x there
  intro i lo hi
  exact ⟨o,out,by rw [et]; exact bits,by rw [ef]; exact alloc_,by omega,by omega⟩

/-- The notes stay in their zone, and the header of the build ID is there. -/
theorem noted_bytes (g : NoteBytes.Grows σ) {w : Work} {s a n} (set : Settled w s a n) {old : List Std.U8} (size : old.length = n)
    {ps} (run : bald_output_notes.notes (σ := σ) w.notes w.own = ok ps) :
    (ps.val.foldl lay old).length = n ∧ (∀ i, ¬headerZone s a i → (ps.val.foldl lay old)[i]? = old[i]?) ∧
    (∀ i, i < a.headers → (ps.val.foldl lay old)[i]? = old[i]?) ∧
    ∀ v, w.notes.build_id = some v → ∀ o, a.outputs[NoteBytes.number v.section]? = some o →
      ∀ i, i < o.size.val → (ps.val.foldl lay old)[o.offset.val + i]? =
        if i < 16 then (NoteBytes.idHead v.value.val)[i]? else old[o.offset.val + i]? := by
  obtain ⟨ps',run',first,last,split_,owned,own_id,there⟩ := NoteBytes.written g set.room
  obtain rfl : ps = ps' := by simpa using run.symm.trans run'
  have low : a.finish ≤ n := Nat.le_trans set.sorted.2.1 set.sorted.2.2
  -- Each metadata note lies in the zone of its section.
  have one (q) (m : q ∈ first) : q.1.val + q.2.val.length ≤ n ∧
      ∀ i, q.1.val ≤ i → i < q.1.val + q.2.val.length → ∃ k ∈ s.metadata, Zone a k i := by
    obtain ⟨id,k,meta_,st,len⟩ := owned q m
    obtain ⟨listed,fits⟩ := set.metadata id k meta_
    refine ⟨?_,fun i lo hi => ⟨_,listed,stored_zone set st (fun x h => ⟨(fits x h).1,(fits x h).2.1⟩) i lo (by omega)⟩⟩
    obtain ⟨x,at_,_,e⟩ := st
    obtain ⟨_,_,_⟩ := fits x at_
    omega
  have ident (q) (e : last = some q) : ∃ v, w.notes.build_id = some v ∧ s.note = some (NoteBytes.number v.section) ∧
      NoteBytes.number v.section ∉ s.metadata ∧ q.2.val = NoteBytes.idHead v.value.val ∧ q.2.val.length = 16 ∧
      (∃ o, a.outputs[NoteBytes.number v.section]? = some o ∧ o.offset.val = q.1.val ∧ 16 + v.value.val ≤ o.size.val) ∧
      (∀ o, a.outputs[NoteBytes.number v.section]? = some o → ∀ i, o.offset.val ≤ i → i < o.offset.val + o.size.val →
        Zone a (NoteBytes.number v.section) i) := by
    obtain ⟨v,b,⟨x,at_,bits,st⟩,is⟩ := own_id q e
    obtain ⟨note_,apart,zero,fits⟩ := set.identity v b
    obtain ⟨o,out,eo,es,et,ef⟩ := set.sections _ _ at_
    obtain ⟨_,alloc_,size⟩ := fits x at_
    refine ⟨v,b,note_,apart,is,by rw [is]; simp [NoteBytes.idHead,FileParts.little_length],⟨o,out,by omega,by omega⟩,?_⟩
    intro o' out' i lo hi
    exact ⟨o',out',by rw [out] at out'; cases out'; omega,by rw [out] at out'; cases out'; rw [ef]; exact alloc_,lo,hi⟩
  have two (q) (e : last = some q) : q.1.val + q.2.val.length ≤ n := by
    obtain ⟨v,_,_,_,_,len,⟨o,out,eo,size⟩,zone⟩ := ident q e
    have := (set.files _ _ (zone o out (o.offset.val + 15) (by omega) (by omega))).2.1
    omega
  have all : ∀ q ∈ ps.val, q.1.val + q.2.val.length ≤ old.length := by
    intro q m
    rw [split_,List.mem_append,Option.mem_toList] at m
    rw [size]
    exact m.elim (fun m => (one q m).1) (two q)
  obtain ⟨len,same⟩ := lay_all ps.val old all
  have zones (q) (m : q ∈ ps.val) (i : Nat) (lo : q.1.val ≤ i) (hi : i < q.1.val + q.2.val.length) :
      ∃ k, (s.note = some k ∨ k ∈ s.metadata) ∧ Zone a k i := by
    rw [split_,List.mem_append,Option.mem_toList] at m
    rcases m with m | m
    · obtain ⟨k,listed,z⟩ := (one q m).2 i lo hi
      exact ⟨k,.inr listed,z⟩
    · obtain ⟨v,_,note_,_,_,len,⟨o,out,eo,size⟩,zone⟩ := ident q m
      exact ⟨_,.inl note_,zone o out i (by omega) (by omega)⟩
  refine ⟨len.trans size,?_,?_,?_⟩
  · intro i out
    refine same i fun q m => ?_
    by_contra c
    exact out (.inr (zones q m i (by omega) (by omega)))
  · intro i below
    refine same i fun q m => ?_
    by_contra c
    obtain ⟨k,_,z⟩ := zones q m i (by omega) (by omega)
    have := (set.files k i z).1
    omega
  · intro v b o out i lt
    obtain ⟨_,_,_,fits⟩ := set.identity v b
    obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp (there v b fun x h => (fits x h).1)
    obtain ⟨v',b',note_,apart,is,len16,⟨o',out',eo,size'⟩,zone⟩ := ident q e
    rw [b] at b'; cases b'
    rw [out] at out'; cases out'
    subst e
    have cut : ps.val.foldl lay old = lay (first.foldl lay old) q := by rw [split_]; simp [List.foldl_append]
    obtain ⟨len1,same1⟩ := lay_all first old (fun r m => by rw [size]; exact (one r m).1)
    have fit : q.1.val + q.2.val.length ≤ (first.foldl lay old).length := by rw [len1,size]; exact two q rfl
    rw [cut,eo]
    by_cases head_ : i < 16
    · rw [ite_eq_left head_,lay_inside fit (by omega),is]
    · rw [ite_eq_right head_,lay_outside fit (.inr (by omega))]
      refine same1 _ fun r m => ?_
      by_contra c
      obtain ⟨k,listed,z⟩ := (one r m).2 (q.1.val + i) (by omega) (by omega)
      have mine := zone o out (q.1.val + i) (by omega) (by omega)
      by_cases k_ : k = NoteBytes.number v.section
      · exact apart (k_ ▸ listed)
      · exact (set.files _ _ mine).2.2 k k_ z


/-- The section names and headers end the file. -/
structure Ends (w : Work) (n : Nat) : Prop where
  arch : w.tail.arch = .X86_64
  named : w.plan.name_offsets.val.length = w.tail.order.val.length
  valid : ∀ id ∈ w.tail.order.val, SectionRows.number id < w.tail.outsecs.val.length
  few : w.tail.order.val.length < 2 ^ 31
  sources : w.tail.emit_relocs.val.length + w.tail.link_order_targets.val.length ≤ Std.Usize.max
  start : w.base.val ≤ w.plan.shstrtab_off.val
  apart : w.plan.shstrtab_off.val + w.plan.shstrtab.val.length ≤ w.plan.shoff.val
  finish : w.plan.shoff.val + 64 * (w.tail.order.val.length + SectionRows.one w.plan.symtab_name + SectionRows.one w.plan.strtab_name +
    SectionRows.one w.plan.symtab_shndx + 2) = n

/-- The bytes that the stage leaves. -/
structure Left (w : Work) (s : BaldStage.Sections) (a : Addresses) (old new : List Std.U8) : Prop where
  size : new.length = old.length
  /-- The headers at the start. -/
  front : ∃ h rows rest, new = ehdrBytes h ++ rows.flatMap phdrBytes ++ rest ∧ Header w.layout w.shoff w.shnum h ∧
    HeaderRows.Table w.layout rows ∧ rows.length = w.layout.phnum.val ∧
    ∃ made, bald_output_program_headers.program_headers w.layout = ok (.Ok made) ∧ made.val = rows
  same : ∀ i, ¬headerZone s a i → ¬tail a i → new[i]? = old[i]?
  note : ∀ v, w.notes.build_id = some v → ∀ o, a.outputs[NoteBytes.number v.section]? = some o → ∀ i, i < o.size.val →
    new[o.offset.val + i]? = if i < 16 then (NoteBytes.idHead v.value.val)[i]? else old[o.offset.val + i]?
  /-- The section names and headers at the end. -/
  back : ∃ rows, SectionRows.Table w.tail w.plan rows ∧ new.drop w.plan.shstrtab_off.val = w.plan.shstrtab.val ++
    List.replicate (w.plan.shoff.val - w.plan.shstrtab_off.val - w.plan.shstrtab.val.length) 0#u8 ++ rows.flatMap SectionBytes.shdrBytes

/-- The writers succeed, whatever symbol tables they find, and leave these bytes. -/
theorem leaves (par) (g : NoteBytes.Grows σ) {w : Work} {s a n} (set : Settled w s a n) (ends : Ends w n)
    (ret : SectionRows.Returns τ w.tail) (old : Slice Std.U8) (size : old.val.length = n) :
    (∃ new, Made σ τ par w old new) ∧ ∀ new, Made σ τ par w old new → Left w s a old.val new.val := by
  have d := set.described
  obtain ⟨low1,low2,low3⟩ := set.sorted
  obtain ⟨shnum1,shnum2,shoff⟩ := set.shape
  obtain ⟨few1,few2⟩ := d.few
  have top := d.headers
  obtain ⟨ps,run1,_⟩ := NoteBytes.written g set.room
  obtain ⟨len1,out1,low_,note1⟩ := noted_bytes g set size run1
  have cap := old.property
  obtain ⟨noted,vn⟩ : ∃ x : Slice Std.U8, x.val = ps.val.foldl lay old.val := ⟨.from _ (by rw [len1,← size]; exact cap),by simp⟩
  obtain ⟨mid,h,rows,run2,vm,good,table_,count_,own⟩ := HeaderBytes.wrote d.static par noted w.shoff w.shnum few1 (by omega) d.planned
    ⟨shnum1,shnum2⟩ shoff (by rw [vn,len1]; omega)
  have lm : mid.val.length = n := by
    rw [vm]
    simp only [List.length_append,ehdr_length,HeaderBytes.table_length,List.length_drop,vn,len1,count_]
    omega
  have back (symbols : Slice Std.U8) (ls : symbols.val.length = mid.val.length - w.base.val) :=
    SectionBytes.wrote (σ := τ) symbols w.base w.tail w.plan w.tables ret ends.arch ends.named ends.valid ends.few ends.sources ends.start ends.apart
      (by have := ends.finish; have := ends.start; have := ends.apart; omega)
  refine ⟨?_,?_⟩
  · obtain ⟨symbols,vs⟩ : ∃ x : Slice Std.U8, x.val = mid.val.drop w.base.val :=
      ⟨.from (mid.val.drop w.base.val) (by rw [List.length_drop]; have := mid.property; omega),by simp⟩
    obtain ⟨last,rows',run3,table',vl⟩ := back symbols (by rw [vs,List.length_drop])
    have ll : last.val.length = n - w.base.val := by
      have := ends.finish; have := ends.start; have := ends.apart
      rw [vl]
      simp only [List.length_append,List.length_take,List.length_drop,List.length_replicate,SectionBytes.table_length,SectionBytes.counted table',vs]
      omega
    exact ⟨.from (mid.val.take w.base.val ++ last.val) (by rw [List.length_append,List.length_take]; omega),
      ps,noted,mid,symbols,last,run1,vn,run2,by rw [vs,List.length_drop],run3,by simp⟩
  · rintro new ⟨ps',noted',mid',symbols,last,run1',vn',run2',ls,run3',vnew⟩
    obtain rfl : ps = ps' := by simpa using run1.symm.trans run1'
    obtain rfl : noted = noted' := by
      exact Slice.ext _ _ (vn.trans vn'.symm)
    obtain rfl : mid = mid' := by simpa using run2.symm.trans run2'
    obtain ⟨last',rows',run3,table',vl⟩ := back symbols ls
    obtain rfl : last = last' := by simpa using run3'.symm.trans run3
    have e1 := ends.finish; have e2 := ends.start; have e3 := ends.apart
    have ll : last.val.length = n - w.base.val := by
      rw [vl]
      simp only [List.length_append,List.length_take,List.length_replicate,SectionBytes.table_length,SectionBytes.counted table',ls]
      omega
    have early (i : Nat) (lt : i < w.base.val) : new.val[i]? = mid.val[i]? := by
      rw [vnew,List.getElem?_append_left (by rw [List.length_take]; omega),List.getElem?_take_of_lt lt]
    have head_ : (ehdrBytes h ++ rows.flatMap phdrBytes).length = 64 + 56 * w.layout.phnum.val := by
      rw [List.length_append,ehdr_length,HeaderBytes.table_length,count_]
    have inner (i : Nat) (lt : i < w.base.val) (ge : 64 + 56 * w.layout.phnum.val ≤ i) : new.val[i]? = (ps.val.foldl lay old.val)[i]? := by
      rw [early i lt,vm,List.getElem?_append_right (by omega),head_,List.getElem?_drop,vn]
      congr 1; omega
    refine ⟨?_,⟨h,rows,?_,?_,good,table_,count_,own⟩,?_,?_,rows',table',?_⟩
    · rw [vnew,List.length_append,List.length_take]; omega
    · exact (noted.val.drop (64 + 56 * w.layout.phnum.val)).take (w.base.val - (64 + 56 * w.layout.phnum.val)) ++ last.val
    · rw [vnew,vm,List.take_append,List.take_of_length_le (by omega),head_,List.append_assoc _ _ last.val]
    · intro i out late
      have late : i < a.finish := Nat.not_le.mp late
      have up : a.headers ≤ i := Nat.not_lt.mp fun c => out (.inl c)
      rw [inner i (by omega) (by omega)]
      exact out1 i out
    · intro v b o out i lt
      obtain ⟨x,at_,_⟩ := (set.room.identity v b).1
      obtain ⟨_,_,_,fits⟩ := set.identity v b
      obtain ⟨o',out',eo,es,et,ef⟩ := set.sections _ _ at_
      rw [out] at out'; cases out'
      obtain ⟨bits,alloc_,_⟩ := fits x at_
      have here := set.files (NoteBytes.number v.section) (o.offset.val + i) ⟨o,out,by rw [et]; exact bits,by rw [ef]; exact alloc_,by omega,by omega⟩
      rw [inner _ (by omega) (by omega)]
      exact note1 v b o out i lt
    · have cut : (symbols.val.take (w.plan.shstrtab_off.val - w.base.val)).length = w.plan.shstrtab_off.val - w.base.val := by
        rw [List.length_take]; omega
      have base_ : (mid.val.take w.base.val).length = w.base.val := by rw [List.length_take]; omega
      rw [vnew,List.drop_append,List.drop_of_length_le (by omega),List.nil_append,base_,vl,List.append_assoc,List.append_assoc,
        List.drop_append,cut,Nat.sub_self,List.drop_zero,List.drop_of_length_le (by omega),List.nil_append,← List.append_assoc]

/-! ## Stage 89 -/

/-- The image holds the note that the reference makes for a build ID of this length: `head` and zeros. -/
def Note (w : Work) (a : Addresses) (b : ByteArray) : Prop :=
  ∀ v, w.notes.build_id = some v → ∀ o, a.outputs[NoteBytes.number v.section]? = some o → ∀ i, i < o.size.val →
    b.data[o.offset.val + i]? = some (((NoteBytes.idHead v.value.val)[i]?.map fun x => x.val.toUInt8).getD 0)

/-- Everything that stage 89 claims about the headers. -/
theorem headed (par) (g : NoteBytes.Grows σ) {w : Work} {m : Match} {s : BaldStage.Sections} {a : Addresses} {t : Target} {plan : Plan} {n}
    (set : Settled w s a n) (ends : Ends w n) (ret : SectionRows.Returns τ w.tail) {old new : Slice Std.U8} (size : old.val.length = n)
    (blank : Blank s a (bytesOf old)) (made : Made σ τ par w old new)
    (noted : ∀ b, Note w a b → ∀ block, Noted m (plan.code t block) (plan.layout a t) b) :
    Headed m s a t plan (bytesOf old) (bytesOf new) := by
  have left := (leaves par g set ends ret old size).2 new made
  have d := set.described
  obtain ⟨low1,low2,low3⟩ := set.sorted
  obtain ⟨few1,few2⟩ := d.few
  have top := d.headers
  have nn : new.val.length = n := left.size.trans size
  obtain ⟨h,rows,rest,vn,good,table_,count_,_⟩ := left.front
  have all : At (bytesOf new) 0 new.val := At.of new
  rw [vn] at all
  obtain ⟨start_,rows_⟩ := all.append.1.append
  rw [ehdr_length,Nat.zero_add] at rows_
  obtain ⟨ident_,r⟩ := read_header start_
  have stride : Relr.Elf.number (bytesOf new) 54 2 = 56 := r.phentsize.trans good.phentsize
  have place_ : Relr.Elf.number (bytesOf new) 32 8 = 64 := r.phoff.trans good.phoff
  have many : Relr.Elf.number (bytesOf new) 56 2 = w.layout.phnum.val := r.phnum.trans good.phnum
  have found := read_table rows_ place_ stride (many.trans count_.symm)
  obtain ⟨tab,others⟩ := table d table_ found
  refine ⟨⟨?_,?_⟩,tab,?_,others,magic good ident_,?_,?_,?_,?_,?_⟩
  · rw [size_of,size_of,left.size]
  · intro i out
    have out' : ¬headerZone s a i ∧ ¬tail a i := ⟨fun x => out (.inl x),fun x => out (.inr x)⟩
    rw [byte,byte,left.same i out'.1 out'.2]
  · unfold LinkReference.Stripped.bounded
    rw [decide_eq_true_eq,size_of,nn,stride,place_,many]
    omega
  · rw [r.kind,r.machine,r.version,good.kind,good.machine,d.machine,good.version]
    exact ⟨rfl,rfl,rfl⟩
  · rw [r.entry,good.entry,d.entry]
  · exact r.ehsize.trans good.ehsize
  · rw [size_of,nn]
    refine ⟨by omega,?_⟩
    have := FileParts.length64 new
    unfold Relr.Mapping.limit
    omega
  · refine noted _ ?_
    intro v b o out i lt
    obtain ⟨x,at_,_⟩ := (set.room.identity v b).1
    obtain ⟨note_,_,_,fits⟩ := set.identity v b
    obtain ⟨o',out',eo,es,et,ef⟩ := set.sections _ _ at_
    rw [out] at out'; cases out'
    obtain ⟨bits,alloc_,_⟩ := fits x at_
    have here := blank _ note_ (o.offset.val + i) ⟨o,out,by rw [et]; exact bits,by rw [ef]; exact alloc_,by omega,by omega⟩
    rw [byte] at here ⊢
    rw [left.note v b o out i lt]
    have len : (NoteBytes.idHead v.value.val).length = 16 := by simp [NoteBytes.idHead,FileParts.little_length]
    by_cases k : i < 16
    · rw [ite_eq_left k,List.getElem?_eq_getElem (by omega)]; rfl
    · rw [ite_eq_right k,here,List.getElem?_eq_none (by omega)]; rfl

#print axioms table
#print axioms leaves
#print axioms headed
end HeaderStage
