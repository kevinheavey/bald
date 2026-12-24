import EhFrameRecords
import LinkFields
import LinkReferenceCfi

/-! In a section that the reference accepts, the reader finds the reference's records: a CIE, and then one FDE for each
relocation, without gaps up to the end. -/
open Aeneas Aeneas.Std Result bald_eh_frame_read
open Relr.Elf.Objects (Section FileInfo)
namespace EhFrame

/-- All items of a section, none of them an error. -/
inductive Walk : Records → List Entry → Prop
  | done {r s} : next r = ok (none,s) → Walk r []
  | more {r s e es} : next r = ok (some (.Ok e),s) → Walk s es → Walk r (e :: es)

/-- A record at `off` with this ID that holds the bytes of the section up to `stop`. -/
def Is (data : List Std.U8) (off stop id : Nat) (e : Entry) : Prop :=
  ∃ x : Record, e = .Record x ∧ x.offset.val = off ∧ x.id.val = id ∧ x.format = .Dwarf32 ∧
    x.bytes.val = (data.drop off).take (stop-off)

/-- FDEs of the first CIE, one after another from `off` to the end. The relocation at `p` is that of the code address, 8 bytes
into its FDE. -/
def Fdes (b : ByteArray) (s : Section) (data : List Std.U8) : Nat → List Nat → List Entry → Prop
  | off, [], es => off = s.size ∧ es = []
  | off, p :: ps, es => ∃ e rest, es = e :: rest ∧ Is data off (LinkObjects.Cfi.stop b s off) (off+4) e ∧
      Relr.Elf.number b p 8 = off+8 ∧ off+8 < LinkObjects.Cfi.stop b s off ∧
      Fdes b s data (LinkObjects.Cfi.stop b s off) ps rest

variable {file : List Std.U8} {s : Section} {data : Slice Std.U8}

/-- The section's bytes in the file. -/
def Holds (file : List Std.U8) (s : Section) (data : Slice Std.U8) : Prop :=
  s.start+s.size ≤ file.length ∧ data.val = (file.drop s.start).take s.size

theorem Holds.length (h : Holds file s data) : data.val.length = s.size := by
  rw [h.2]; simp; have := h.1; omega

theorem Holds.number (h : Holds file s data) (off n : Nat) (fits : off+n ≤ s.size) :
    Stub.unsigned ((data.val.drop off).take n) = Relr.Elf.number (LinkBytes.bytes file) (s.start+off) n := by
  have := h.1
  rw [LinkFields.number_unsigned _ _ _ (by omega),h.2,List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]
  rfl

/-- The reader takes one record whose length is neither zero nor an escape. -/
theorem one (h : Holds file s data) (at_ : Std.Usize) (n id : Nat)
    (len : Relr.Elf.number (LinkBytes.bytes file) (s.start+at_.val) 4 = n)
    (ident : Relr.Elf.number (LinkBytes.bytes file) (s.start+at_.val+4) 4 = id)
    (long_ : 4 ≤ n) (small : n < 2^32-16) (fits : at_.val+4+n ≤ s.size) :
    ∃ e to_, next ⟨data,at_,false,false⟩ = ok (some (.Ok e),⟨data,to_,false,false⟩) ∧ to_.val = at_.val+4+n ∧
      Is data.val at_.val (at_.val+4+n) id e := by
  have size := h.length
  obtain ⟨item,t,run,ans⟩ := step ⟨data,at_,false,false⟩ rfl (by simp only; omega)
  have left : (data.val.drop at_.val).length = s.size-at_.val := by simp [size]
  have first : number false ((data.val.drop at_.val).take 4) = n := by
    simp only [number,Bool.false_eq_true,ite_false,h.number _ _ (show at_.val+4 ≤ s.size by omega),len]
  have shape : frame false (data.val.drop at_.val) = .record false 4 4 n := by
    unfold frame
    rw [ite_eq_right (by omega)]
    simp only [first]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),body,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [shape] at ans
  obtain ⟨to_,pos,bytes,x,rfl,rfl,stops,_,holds,value⟩ := ans
  refine ⟨_,to_,run,by simp only at stops; omega,_,rfl,rfl,?_,rfl,?_⟩
  · simp only at value ⊢
    rw [value]
    simp only [number,Bool.false_eq_true,ite_false,List.drop_drop]
    rw [h.number _ _ (by omega),← Nat.add_assoc,ident]
  · simp only at holds ⊢
    rw [holds]; congr 1; omega

theorem fdes {f : FileInfo} (h : Holds file s data) (big : s.size < 2^32-16) {off : Nat} {ps : List Nat}
    (chain : LinkReference.Frame.Chain (LinkBytes.bytes file) f s off ps) : ∀ at_ : Std.Usize, at_.val = off →
    ∃ es, Walk ⟨data,at_,false,false⟩ es ∧ Fdes (LinkBytes.bytes file) s data.val off ps es := by
  induction chain with
  | done => exact fun at_ is => ⟨[],.done (ended _ (.inr (by simp only; rw [h.length]; omega))),rfl,rfl⟩
  | @step off p ps first _ ih =>
    intro at_ is
    subst is
    simp only [LinkObjects.Cfi.record,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at first
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨long_,upto⟩,_⟩,back⟩,_⟩,_⟩,place⟩,_⟩,_⟩ := first
    have stops : LinkObjects.Cfi.stop (LinkBytes.bytes file) s at_.val =
      at_.val+4+Relr.Elf.number (LinkBytes.bytes file) (s.start+at_.val) 4 := rfl
    obtain ⟨e,to_,run,to_is,holds⟩ := one h at_ _ _ rfl back (by omega) (by omega) (by omega)
    obtain ⟨es,walk,rest⟩ := ih to_ (by rw [to_is,stops])
    exact ⟨e :: es,.more run walk,e,es,rfl,by rw [stops]; exact holds,place,by omega,rest⟩

/-- **The reader and the reference split a section alike.** The first record is the CIE. Each FDE after it names that CIE and
holds the place of one relocation, that of its code address. -/
theorem walks {f : FileInfo} {ps : List Nat} (h : Holds file s data) (big : s.size < 2^32-16)
    (valid : LinkObjects.Cfi.valid (LinkBytes.bytes file) f s ps = true) :
    ∃ r e es, records data .Little = ok r ∧ Walk r (e :: es) ∧ Is data.val 0 24 0 e ∧
      Fdes (LinkBytes.bytes file) s data.val 24 ps es := by
  simp only [LinkObjects.Cfi.valid,Bool.and_eq_true] at valid
  obtain ⟨⟨⟨_,some_⟩,cie⟩,rest⟩ := valid
  have chain := LinkReference.Frame.chain.mp rest
  have room : 24 ≤ s.size := by
    cases ps with
    | nil => simp only [LinkObjects.Cfi.records,beq_iff_eq] at rest; omega
    | cons p ps =>
      simp only [LinkObjects.Cfi.records,LinkObjects.Cfi.record,Bool.and_eq_true,decide_eq_true_eq] at rest
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := rest
      omega
  have bytes_ : Relr.Store.read (Relr.Elf.bytes (LinkBytes.bytes file)) s.start 24 = LinkObjects.Cfi.cie := beq_iff_eq.mp cie
  have at_ (i : Nat) (low : i < 24) : Relr.Elf.bytes (LinkBytes.bytes file) (s.start+i) = LinkObjects.Cfi.cie[i]! := by
    have := congrArg (·[i]!) bytes_
    simpa [Relr.Store.read,low] using this
  have len : Relr.Elf.number (LinkBytes.bytes file) (s.start+(0#usize : Std.Usize).val) 4 = 20 := by
    simp only [Relr.Elf.number,Relr.Store.read,List.range,List.range.loop,List.map_cons,List.map_nil,Relr.value]
    have a := at_ 0 (by omega); have b := at_ 1 (by omega); have c := at_ 2 (by omega); have d := at_ 3 (by omega)
    simp [LinkObjects.Cfi.cie] at a b c d ⊢
    simp [a,b,c,d]
  have id : Relr.Elf.number (LinkBytes.bytes file) (s.start+(0#usize : Std.Usize).val+4) 4 = 0 := by
    simp only [Relr.Elf.number,Relr.Store.read,List.range,List.range.loop,List.map_cons,List.map_nil,Relr.value]
    have a := at_ 4 (by omega); have b := at_ 5 (by omega); have c := at_ 6 (by omega); have d := at_ 7 (by omega)
    simp [LinkObjects.Cfi.cie,Nat.add_assoc] at a b c d ⊢
    simp [a,b,c,d]
  obtain ⟨e,to_,run,to_is,holds⟩ := one h 0#usize 20 0 len id (by omega) (by omega) (by simp; omega)
  obtain ⟨es,walk,all⟩ := fdes h big chain to_ (by simpa using to_is)
  exact ⟨_,e,es,start data .Little,.more run walk,by simpa using holds,all⟩

/-- **The relocations are in the order of the records, one in each FDE.** So the reader's table is sorted, and the relocation at `p`
is the only one inside its record. -/
theorem ordered {b : ByteArray} {s : Section} {data : List Std.U8} : ∀ {ps : List Nat} {off : Nat} {es : List Entry},
    Fdes b s data off ps es → (ps.map fun p => Relr.Elf.number b p 8).Pairwise (· < ·) ∧
      (∀ p ∈ ps, off+8 ≤ Relr.Elf.number b p 8) ∧ es.length = ps.length
  | [], _, _, h => by obtain ⟨_,rfl⟩ := h; simp
  | p :: ps, off, _, h => by
    obtain ⟨e,rest,rfl,_,place,inside,more⟩ := h
    obtain ⟨sorted,low,len⟩ := ordered more
    refine ⟨?_,?_,by simp [len]⟩
    · rw [List.map_cons,List.pairwise_cons]
      refine ⟨fun n mem => ?_,sorted⟩
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
      have := low q mq
      omega
    · intro q mq
      rcases List.mem_cons.mp mq with rfl | mq
      · omega
      · have := low q mq
        omega

#print axioms walks
#print axioms ordered
end EhFrame
