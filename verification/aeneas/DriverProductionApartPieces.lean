import DriverProductionApart
import FrameTouches

/-! Specialize the source-coordinate interface to the translated note
pieces and the serialized ELF and program headers. An input may have
several patches. The unwind job only needs its checked slices. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionApart
open DriverWriters DriverWriters.Separation LinkRoutes
variable {σ τ F : Type} [bald_output_apply_types.Foreign σ] [bald_layout_builtin_order.Foreign τ]
  {x : Output} {r : Run x σ τ F}

theorem frameSlice {lo hi i} (within : FrameTouches.Within x.sections (x.atEnd 0) lo hi)
    (start : lo ≤ i) (stop : i < hi) : Source r .frames i := by
  obtain ⟨k,own,o,at_,stored,bits,l,u⟩ := within.owned
  have zone : BaldStage.Zone (x.atEnd 0) k i := ⟨o,at_,stored,bits,by omega,by omega⟩
  simpa [group,own] using Source.loaded (r := r) zone

def bytes (l : List Std.U8) : ByteArray := ⟨(l.map fun x => x.val.toUInt8).toArray⟩

def notePieces (ps : List NoteBytes.Piece) : Pieces := ps.map fun q => (q.1.val,bytes q.2.val)

variable {ν : Type} [bald_output_notes.Foreign ν]

theorem noteStores {w : HeaderStage.Work} {a : BaldStage.Addresses} {n ps}
    (same : a.outputs = (x.atEnd 0).outputs) (given : HeaderStage.Given w x.sections a n)
    (grows : NoteBytes.Grows ν) (made : bald_output_notes.notes (σ := ν) w.notes w.own = ok ps)
    {y} (m : y ∈ stores (notePieces ps.val)) : Source r .notes y.1 := by
  obtain ⟨q,mem,lo,hi⟩ := DriverWriters.range m
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
  change p.1.val ≤ y.1 at lo
  have hi : y.1 < p.1.val + p.2.val.length := by simpa [bytes,ByteArray.size] using hi
  have source {id : NoteBytes.Id} (own : x.sections.note = some (NoteBytes.number id) ∨
      NoteBytes.number id ∈ x.sections.metadata) (st : NoteBytes.Stored w.notes w.own.val id p.1.val)
      (fits : ∀ o, w.notes.outsecs.val[NoteBytes.number id]? = some o →
        o.flags.val &&& 2 ≠ 0 ∧ NoteBytes.start w.own.val id + p.2.val.length ≤ o.size.val) :
      Source r .notes y.1 := by
    obtain ⟨v,at_,stored,eq⟩ := st
    obtain ⟨o,get,off,size,ty,flags⟩ := given.sections _ _ at_
    obtain ⟨bits,fit⟩ := fits v at_
    rw [same] at get
    have zone : BaldStage.Zone (x.atEnd 0) (NoteBytes.number id) y.1 :=
      ⟨o,get,by rw [ty]; exact stored,by rw [flags]; exact bits,by omega,by omega⟩
    have no : NoteBytes.number id ∉ x.sections.frames := fun f =>
      own.elim (r.arranged.notes _ f).1 (r.arranged.notes _ f).2
    simpa [group,no,own] using Source.loaded (r := r) zone
  obtain ⟨ps',run,first,last,split_,owned,ident,-⟩ := NoteBytes.written grows given.room
  obtain rfl : ps' = ps := by simpa using run.symm.trans made
  rw [split_,List.mem_append,Option.mem_toList] at mp
  rcases mp with m | e
  · obtain ⟨id,k,meta_,st,len⟩ := owned p m
    obtain ⟨own,fits⟩ := given.metadata id k meta_
    exact source (.inr own) st fun o get => ⟨(fits o get).1,by rw [len]; exact (fits o get).2.1⟩
  · obtain ⟨v,b,st,is⟩ := ident p e
    obtain ⟨note,_,zero,fits⟩ := given.identity v b
    refine source (.inl note) st fun o get => ?_
    obtain ⟨_,bits,room⟩ := fits o get
    have len : p.2.val.length = 16 := by rw [is]; simp [NoteBytes.idHead,FileParts.little_length]
    exact ⟨bits,by omega⟩

def frontPieces (x : Output) (elf : bald_output_program_headers.bald_elf_abi.Ehdr) : Pieces :=
  [(0,bytes (HeaderBytes.ehdrBytes elf)),(64,bytes (x.rows.val.flatMap HeaderBytes.phdrBytes))]

theorem frontStores {elf y} (m : y ∈ stores (frontPieces x elf)) :
    y.1 < 64 ∨ ∃ j < x.rows.val.length, ∃ i < 56, y.1 = 64 + 56*j + i := by
  obtain ⟨q,mem,lo,hi⟩ := DriverWriters.range m
  simp only [frontPieces,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · left
    simpa [bytes,ByteArray.size,HeaderBytes.ehdr_length] using hi
  · right
    have hi : y.1 < 64 + 56 * x.rows.val.length := by
      simpa only [bytes,ByteArray.size,List.size_toArray,List.length_map,HeaderBytes.table_length] using hi
    change 64 ≤ y.1 at lo
    exact ⟨(y.1-64)/56,by omega,(y.1-64)%56,by omega,by omega⟩

/-- The translated header call writes precisely these two spans. -/
theorem frontCall (r : Run x σ τ F) (st : HeaderRows.Static x.header)
    (par : bald_output_program_headers.bald_par.Par) (old : Slice Std.U8) (shoff shnum : Std.U64)
    (some_ : 0 < x.header.phnum.val)
    (planned : x.header.phnum.val = HeaderRows.count x.header + x.header.spare_program_headers.val)
    (sections : 0 < shnum.val ∧ shnum.val < 2 ^ 32) (there : 0 < shoff.val) (space : x.front ≤ old.val.length) :
    ∃ new elf, bald_output_program_headers.write_elf_headers par old x.header shoff shnum = ok (.Ok (),new) ∧
      new.val = HeaderBytes.ehdrBytes elf ++ x.rows.val.flatMap HeaderBytes.phdrBytes ++ old.val.drop x.front := by
  obtain ⟨new,elf,rows,made,result,_,_,_,v,run,same⟩ :=
    HeaderBytes.wrote st par old shoff shnum some_ r.few planned sections there space
  obtain rfl : v = x.rows := by simpa using run.symm.trans r.headers
  exact ⟨new,elf,made,by rw [← same] at result; exact result⟩

theorem ofPieces {w : HeaderStage.Work} {a : BaldStage.Addresses} {n ps}
    (same : a.outputs = (x.atEnd 0).outputs) (given : HeaderStage.Given w x.sections a n)
    (grows : NoteBytes.Grows ν) (made : bald_output_notes.notes (σ := ν) w.notes w.own = ok ps)
    {t : Tail} (dir : Directory t x.base n) {inputs frames : Stores}
    (copied : ∀ y ∈ inputs, Source r .inputs y.1)
    (unwind : ∀ y ∈ frames, ∃ lo hi, FrameTouches.Within x.sections (x.atEnd 0) lo hi ∧ lo ≤ y.1 ∧ y.1 < hi)
    (elf : bald_output_program_headers.bald_elf_abi.Ehdr) :
    Writes r t n ⟨inputs,stores (notePieces ps.val)⟩ [] frames (stores (t.pieces x.base))
      (stores (frontPieces x elf)) := by
  refine ⟨dir,copied,rfl,?_,fun _ => noteStores same given grows made,?_,fun _ => frontStores⟩
  · intro y m
    obtain ⟨_,_,within,lo,hi⟩ := unwind y m
    exact frameSlice within lo hi
  · intro y m
    obtain ⟨q,mem,lo,hi⟩ := DriverWriters.range m
    exact ⟨q,mem,y.1-q.1,by omega,by omega⟩

#print axioms frameSlice
#print axioms noteStores
#print axioms frontStores
#print axioms frontCall
#print axioms ofPieces
end DriverProductionApart
