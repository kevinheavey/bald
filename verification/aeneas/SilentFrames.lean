import ReaderCopies
import EhFrameWalk
import ScanSection
import RecordWords

/-! The unwind records of a section that the reference accepts name nothing but their functions: each FDE has one relocation, that of its code address, and the
CIE has none. So no section stays alive for the sake of an unwind record. -/
open Aeneas Aeneas.Std Result bald_gc_mark
open Relr.Elf.Objects (Section FileInfo)
open FrameRecord ScanFrames ScanRows
open ReaderCopies (to_ next_same)
namespace SilentFrames

abbrev Here := bald_gc_mark.bald_eh_frame_read.Record

/-- These words are records of functions that name nothing else. -/
inductive Bare : List Nat → Prop
  | nil : Bare []
  | cons {f ws} : Bare ws → Bare (f :: 0 :: ws)

theorem Bare.parsed {ws : List Nat} (h : Bare ws) : ∀ words : List Std.U32, words.map (·.val) = ws → ∀ r ∈ ArmedRecords.parse words, r.2 = [] := by
  induction h with
  | nil => intro words same r mem; rw [List.map_eq_nil_iff.mp same] at mem; simp [ArmedRecords.parse] at mem
  | cons _ ih =>
    intro words same r mem
    rcases words with _ | ⟨f,_ | ⟨n,rest⟩⟩
    · simp at same
    · simp at same
    · simp only [List.map_cons,List.cons.injEq] at same
      have := RecordGroups.parse_cons f n [] rest same.2.1
      rw [List.nil_append] at this
      rw [this] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact ih rest same.2.2 r mem

/-- One record of both copies of the reader. -/
structure Alike (r : Here) (off stop id : Nat) (data : List Std.U8) : Prop where
  offset : r.offset.val = off
  id : r.id.val = id
  id_offset : r.id_offset.val = off+4
  bytes : r.bytes.val = (data.drop off).take (stop-off)

private theorem id_place {r s : bald_eh_frame_read.Records} {x : bald_eh_frame_read.Record} (run : EhFrame.next r = ok (some (.Ok (.Record x)),s)) (short : x.format = .Dwarf32) :
    x.id_offset.val = x.offset.val + 4 := by
  by_cases stopped : r.failed = true ∨ r.bytes.val.length ≤ r.offset.val
  · rw [EhFrame.ended r stopped] at run
    cases ok_injective run
  obtain ⟨live,more⟩ := not_or.mp stopped
  obtain ⟨item,t,ran,answers⟩ := EhFrame.step r (by simpa using live) (by omega)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective (ran.symm.trans run))
  have lead {wide lead size n} (is : EhFrame.frame r.big (r.bytes.val.drop r.offset.val) = .record wide lead size n) : wide = false → lead = 4 := by
    unfold EhFrame.frame EhFrame.body at is
    intro narrow
    subst narrow
    split at is
    · split at is <;> cases is
    · dsimp only at is
      repeat' split at is
      all_goals cases is
      rfl
  cases shape : EhFrame.frame r.big (r.bytes.val.drop r.offset.val) <;> rw [shape] at answers
  case record wide l size n =>
    obtain ⟨e,at_,bytes,id,same,_,_,place,_⟩ := answers
    cases same
    cases wide
    · rw [lead shape rfl] at place; exact place
    · cases short
  case padding => cases answers.1
  case terminator => cases answers.1
  all_goals
    obtain ⟨_,k,same,_⟩ := answers
    cases same

/-- The first record of a list, if the other copy finds a record here. -/
private theorem head {it : ReaderCopies.Here} {records t} (listed : Listed it records t) {off stop id : Nat} {data : List Std.U8} {e : bald_eh_frame_read.Entry} {s}
    (run : EhFrame.next (to_ it) = ok (some (.Ok e),s)) (is : EhFrame.Is data off stop id e) :
    ∃ r rest, records = r :: rest ∧ Alike r off stop id data ∧ ∃ it', to_ it' = s ∧ Listed it' rest t := by
  obtain ⟨x,rfl,offset,ident,short,bytes⟩ := is
  have here := next_same it
  rw [show bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (to_ it) = _ from run] at here
  rw [bind_tc_ok] at here
  cases listed with
  | record ran rest =>
    have := ok_injective (here.symm.trans ran)
    cases this
    exact ⟨_,_,rfl,⟨offset,ident,by rw [← offset]; exact id_place run short,bytes⟩,_,rfl,rest⟩
  | stop ran => cases ok_injective (here.symm.trans ran)
  | bad ran => cases ok_injective (here.symm.trans ran)
  | done ran => cases ok_injective (here.symm.trans ran)

/-- The end of the section. -/
private theorem ended {it : ReaderCopies.Here} {records t} (listed : Listed it records t) {s} (run : EhFrame.next (to_ it) = ok (none,s)) : records = [] ∧ t = none := by
  have here := next_same it
  rw [show bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (to_ it) = _ from run] at here
  rw [bind_tc_ok] at here
  cases listed with
  | record ran rest => cases ok_injective (here.symm.trans ran)
  | stop ran => cases ok_injective (here.symm.trans ran)
  | bad ran => cases ok_injective (here.symm.trans ran)
  | done ran => exact ⟨rfl,rfl⟩

private theorem upto {b : ByteArray} {s : Section} {data : List Std.U8} : ∀ {ps : List Nat} {off : Nat} {es : List bald_eh_frame_read.Entry}, EhFrame.Fdes b s data off ps es → off ≤ s.size
  | [], _, _, h => Nat.le_of_eq h.1
  | p :: ps, off, _, h => by
    obtain ⟨e,rest,rfl,_,_,inside,more⟩ := h
    have := upto more
    omega

private theorem fdes {b : ByteArray} {s : Section} {data : Slice Std.U8} (size : data.val.length = s.size) {count : Nat} {rs : List bald_elf_abi.Rela} :
    ∀ {ps : List Nat} {off c : Nat} {es : List bald_eh_frame_read.Entry} {it : ReaderCopies.Here} {records t ws last} {g : CieSymbols.Groups},
      EhFrame.Fdes b s data.val off ps es → EhFrame.Walk (to_ it) es → Listed it records t → (rs.drop c).map (·.r_offset.val) = ps.map (fun p => Relr.Elf.number b p 8) →
      c ≤ rs.length → (∀ m, CieSymbols.find g m = []) → Walk count rs c g records ws last → Bare ws ∧ t = none
  | [], off, c, _, it, records, t, ws, last, g, h, walked, listed, _, _, _, walk => by
    obtain ⟨_,rfl⟩ := h
    cases walked with
    | done run =>
    obtain ⟨rfl,none_⟩ := ended listed run
    cases walk
    exact ⟨.nil,none_⟩
  | p :: ps, off, c, _, it, records, t, ws, last, g, h, walked, listed, offsets, fits, empty, walk => by
    have low := (EhFrame.ordered h)
    obtain ⟨e,rest,rfl,is,place,inside,more⟩ := h
    have next_low := (EhFrame.ordered more).2.1
    have stop_ := upto more
    cases walked with
    | more run after =>
    obtain ⟨r,others,rfl,like,it',rfl,listed'⟩ := head listed run is
    have at_ (j : Nat) : (rs[c+j]?).map (·.r_offset.val) = ((p :: ps)[j]?).map (fun p => Relr.Elf.number b p 8) := by
      have := congrArg (·[j]?) offsets
      simpa only [List.getElem?_map,List.getElem?_drop] using this
    obtain ⟨first,hfirst,first_⟩ : ∃ r, rs[c]? = some r ∧ r.r_offset.val = off+8 := by
      have := at_ 0
      simp only [Nat.add_zero,List.getElem?_cons_zero,Option.map_some,place] at this
      exact Option.map_eq_some_iff.mp this
    have second : ∀ r, rs[c+1]? = some r → LinkObjects.Cfi.stop b s off + 8 ≤ r.r_offset.val := by
      intro r hr
      have := at_ 1
      rw [hr] at this
      simp only [Option.map_some,List.getElem?_cons_succ] at this
      obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp this.symm
      rw [← eq]
      exact next_low q (List.mem_of_getElem? hq)
    have long : r.bytes.val.length = LinkObjects.Cfi.stop b s off - off := by rw [like.bytes]; simp; omega
    cases walk with
    | cie zero => rw [like.id] at zero; omega
    | @fde _ start c' _ _ _ _ ws' _ from_ to_ rest_ =>
      have field : fields r = off+8 := by
        unfold fields
        rw [ite_eq_right (by rw [like.id]; omega),like.id_offset]
      rw [field] at from_
      rw [like.offset,long] at to_
      obtain rfl : start = c := by
        by_contra other
        have := from_.below c first (Nat.le_refl _) (by have := from_.order; omega) hfirst
        omega
      obtain rfl : c' = start+1 := by
        have order := to_.order
        by_contra other
        rcases Nat.lt_or_ge c' (start+1) with less | more_
        · obtain rfl : c' = start := by omega
          have := to_.above first hfirst
          omega
        · have inside_ := to_.inside
          have hr : rs[start+1]? = some rs[start+1] := List.getElem?_eq_getElem (by omega)
          have := to_.below (start+1) _ (by omega) (by omega) hr
          have := second _ hr
          omega
      obtain ⟨bare,none_⟩ := fdes size more after listed' (by
        have := congrArg (List.drop 1) offsets
        simpa [List.drop_drop,Nat.add_comm] using this) to_.inside empty rest_
      refine ⟨?_,none_⟩
      have personality : ((owner r).map (CieSymbols.find g)).getD [] = [] := by cases owner r <;> simp [empty]
      rw [personality]
      have : words_ rs start (start+1) [] = [symbolOf first,0] := by
        simp [words_,hfirst,symbols]
      rw [this]
      exact .cons bare

/-- **An accepted section has records that name their functions only**, and the reader doesn't stop at a terminator. -/
theorem names_none {file : List Std.U8} {s : Section} {f : FileInfo} {data : Slice Std.U8} {ps : List Nat} (h : EhFrame.Holds file s data) (big : s.size < 2^32-16)
    (valid : LinkObjects.Cfi.valid (LinkBytes.bytes file) f s ps = true) {σ : Type} [Foreign σ] {obj : bald_input_types.ObjectFile (σ := σ)} (little : obj.big_endian = false)
    {rs : List bald_elf_abi.Rela} (offsets : rs.map (·.r_offset.val) = ps.map (fun p => Relr.Elf.number (LinkBytes.bytes file) p 8))
    {count : Nat} {records t ws last} (listed : Listed (ScanSection.reader obj data) records t) (walk : Walk count rs 0 [] records ws last) : Bare ws ∧ t = none := by
  obtain ⟨r,e,es,start,walked,is,all⟩ := EhFrame.walks h big valid
  have same : to_ (ScanSection.reader obj data) = r := by
    refine ok_injective (Eq.trans ?_ ((EhFrame.start data .Little).symm.trans start))
    simp only [ScanSection.reader,to_,little]
  subst same
  cases walked with
  | more run after =>
  obtain ⟨r,others,rfl,like,it',rfl,listed'⟩ := head listed run is
  have low (r : bald_elf_abi.Rela) (hr : rs[0]? = some r) : 32 ≤ r.r_offset.val := by
    have := congrArg (·[0]?) offsets
    simp only [List.getElem?_map,hr,Option.map_some] at this
    obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp this.symm
    rw [← eq]
    exact (EhFrame.ordered all).2.1 p (List.mem_of_getElem? hp)
  cases walk with
  | fde some_ => exact absurd like.id some_
  | @cie _ start c' _ _ g' _ _ _ zero from_ to_ finds rest_ =>
    have long : r.bytes.val.length ≤ 24 := by rw [like.bytes]; simp
    have none_ {c} (inside : c ≤ rs.length) (below : ∀ j r, 0 ≤ j → j < c → rs[j]? = some r → r.r_offset.val < 24) : c = 0 := by
      by_contra other
      have hr : rs[0]? = some rs[0] := List.getElem?_eq_getElem (by omega)
      have := below 0 _ (Nat.le_refl _) (by omega) hr
      have := low _ hr
      omega
    obtain rfl := none_ from_.inside fun j r a b c => by
      have := from_.below j r a b c
      rw [fields,ite_eq_left zero,like.offset] at this
      omega
    obtain rfl := none_ to_.inside fun j r a b c => by
      have := to_.below j r a b c
      rw [like.offset] at this
      omega
    refine fdes h.length all after listed' (by simpa using offsets) (Nat.zero_le _) (fun m => ?_) rest_
    rw [finds]
    simp [own,symbols,CieSymbols.find]

/-- The end mark that crtend.o contributes gives no record. -/
theorem none_ended {file : List Std.U8} {s : Section} {data : Slice Std.U8} (h : EhFrame.Holds file s data) {tables : List Section}
    (ends : LinkObjects.Cfi.terminator (LinkBytes.bytes file) s tables = true) {σ : Type} [Foreign σ] {obj : bald_input_types.ObjectFile (σ := σ)} (little : obj.big_endian = false)
    {rs : List bald_elf_abi.Rela} {count : Nat} {records t ws last} (listed : Listed (ScanSection.reader obj data) records t) (walk : Walk count rs 0 [] records ws last) : ws = [] := by
  simp only [LinkObjects.Cfi.terminator,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ends
  obtain ⟨⟨⟨⟨_,size⟩,_⟩,_⟩,zero⟩ := ends
  have length := h.length
  have four : (data.val.drop 0).length = 4 := by simp; omega
  obtain ⟨item,t',run,answers⟩ := EhFrame.step (to_ (ScanSection.reader obj data)) rfl (by change 0 < data.val.length; omega)
  have number_ : EhFrame.number false ((data.val.drop 0).take 4) = 0 := by
    simp only [EhFrame.number,Bool.false_eq_true,ite_false]
    rw [h.number 0 4 (by omega)]
    simp only [Relr.Elf.number,Nat.add_zero,zero]
    rfl
  have shape : EhFrame.frame false (data.val.drop 0) = .terminator := by
    unfold EhFrame.frame
    rw [ite_eq_right (by omega)]
    simp only [number_,ite_true]
  have shape : EhFrame.frame (to_ (ScanSection.reader obj data)).big ((to_ (ScanSection.reader obj data)).bytes.val.drop (to_ (ScanSection.reader obj data)).offset.val) = .terminator := by
    simp only [ScanSection.reader,to_,little]
    exact shape
  rw [shape] at answers
  obtain ⟨rfl,_⟩ := answers
  have here := next_same (ScanSection.reader obj data)
  rw [show bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (to_ (ScanSection.reader obj data)) = _ from run] at here
  rw [bind_tc_ok] at here
  cases listed with
  | record ran rest => cases ok_injective (here.symm.trans ran)
  | stop ran => cases walk; rfl
  | bad ran => cases ok_injective (here.symm.trans ran)
  | done ran => cases ok_injective (here.symm.trans ran)

#print axioms names_none
#print axioms none_ended
end SilentFrames
