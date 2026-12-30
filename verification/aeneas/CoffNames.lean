import CoffSymbols

/-! Names in an object file end at a zero, or fill their eight bytes. Bald and the Lean linker find the same end. -/
open Aeneas Aeneas.Std Result bald_coff
open Stub (field)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffSymbols
namespace CoffNames
set_option linter.unusedSimpArgs false

/-- The bytes before the first zero. -/
def cut (l : List Std.U8) : List Std.U8 := l.takeWhile (· != 0#u8)

/-- Such bytes as text of the Lean linker. -/
def text (l : List Std.U8) : String := CoreLink.spell (bytes l)

private theorem byte_of {l : List Std.U8} {i : Nat} (h : i < l.length) : (bytes l).get! i = LinkBytes.raw l[i] := by
  have : (bytes l).data.toList[i]? = some (LinkBytes.raw l[i]) := by simp [bytes,h]
  change (bytes l).data[i]! = _
  rw [getElem!_def,← Array.getElem?_toList,this]

private theorem raw_zero (x : Std.U8) : LinkBytes.raw x = 0 ↔ x = 0#u8 := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    exact UScalar.eq_of_val_eq (by simpa [LinkBytes.raw] using this)
  · rintro rfl; rfl

theorem cut_split {l a b : List Std.U8} (is : l = a ++ b) (none_ : ∀ x ∈ a, x ≠ 0#u8) (ends : b = [] ∨ b.head? = some 0#u8) : cut l = a := by
  subst is
  unfold cut
  rw [List.takeWhile_append_of_pos (by simpa using none_)]
  rcases ends with rfl | h
  · simp
  · cases b with
    | nil => simp
    | cons x b => cases h; simp

/-- What the Lean linker takes up to a zero. -/
theorem find_cut (l : List Std.U8) {p stop : Nat} (le : p ≤ stop) (fits : stop ≤ l.length) :
    (bytes l).extract p (CoreLink.findZero (bytes l) p stop) = bytes (cut (field l p (stop-p))) := by
  obtain ⟨low,high,before,found⟩ := CoreLink.findZero_exact (bytes l) le
  generalize CoreLink.findZero (bytes l) p stop = e at low high before found
  have split : field l p (stop-p) = field l p (e-p) ++ field l e (stop-e) := by
    rw [field,field,field,show stop-p = (e-p)+(stop-e) by omega,List.take_add,List.drop_drop,show p+(e-p) = e by omega]
  have rest : field l e (stop-e) = [] ∨ (field l e (stop-e)).head? = some 0#u8 := by
    by_cases lt : e < stop
    · right
      have z := found lt
      rw [byte_of (by omega),raw_zero] at z
      rw [field,List.head?_take,List.head?_drop,ite_eq_right (by omega),List.getElem?_eq_getElem (by omega),z]
    · left
      rw [show stop-e = 0 by omega,field,List.take_zero]
  have := cut_split split (fun x hx => by
    obtain ⟨i,hi,is⟩ := List.mem_iff_getElem.mp hx
    have len : i < e-p := by have := hi; rw [field,List.length_take] at this; omega
    have z := before (p+i) (by omega) (by omega)
    rw [byte_of (by omega),Ne,raw_zero] at z
    have : (field l p (e-p))[i] = l[p+i] := by simp [field]
    rw [← is,this]; exact z) rest
  rw [this,← LinkFields.bytes_extract,show p+(e-p) = e by omega]

theorem short_read {l : List Std.U8} {p : Nat} {title : String} (read : PeLink.shortName (bytes l) p 8 = .ok title) : title = text (cut (field l p 8)) := by
  unfold PeLink.shortName at read
  obtain ⟨raw,part,read⟩ := CoreLink.bind_ok.mp read
  cases read
  obtain ⟨room,rfl⟩ := CoreLink.slice_ok part
  rw [LinkBytes.bytes_size] at room
  have len : (field l p 8).length = 8 := by rw [field,List.length_take,List.length_drop]; omega
  rw [LinkFields.bytes_extract,find_cut _ (Nat.zero_le _) (by omega)]
  unfold text
  congr 3
  rw [field,List.drop_zero,List.take_of_length_le (by omega)]

/-- A name of the string table, which has a size in its first four bytes. -/
theorem long_text {l : List Std.U8} {h : PeLink.Header} {offset : Nat} {title : String} (read : PeLink.longName (bytes l) h offset = .ok title) :
    let start := h.table+h.rows*h.width
    let size := number (bytes l) start 4
    start+size ≤ l.length ∧ 4 ≤ offset ∧ offset < size ∧ 0#u8 ∈ field l (start+offset) (size-offset) ∧
      title = text (cut (field l (start+offset) (size-offset))) := by
  unfold PeLink.longName at read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨size,hs,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,fits,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,inside,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,ended,read⟩ := CoreLink.bind_ok.mp read
  have fits := CoreLink.require_ok.mp fits
  have inside := CoreLink.require_ok.mp inside
  have ended := CoreLink.require_ok.mp ended
  have hs := (PeLink.field_ok hs).2
  cases read
  simp only [decide_eq_true_eq,Bool.and_eq_true,LinkBytes.bytes_size] at fits inside ended
  dsimp only
  rw [← hs]
  have rest : h.table+h.rows*h.width+size-(h.table+h.rows*h.width+offset) = size-offset := by omega
  refine ⟨fits,inside.1,by omega,?_,?_⟩
  · obtain ⟨low,_,_,found⟩ := CoreLink.findZero_exact (bytes l) (p := h.table+h.rows*h.width+offset) (stop := h.table+h.rows*h.width+size) (by omega)
    have z := found ended
    generalize CoreLink.findZero (bytes l) (h.table+h.rows*h.width+offset) (h.table+h.rows*h.width+size) = e at low ended z
    rw [byte_of (by omega),raw_zero] at z
    refine List.mem_of_getElem? (i := e-(h.table+h.rows*h.width+offset)) ?_
    rw [field,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,show h.table+h.rows*h.width+offset+(e-(h.table+h.rows*h.width+offset)) = e by omega,
      List.getElem?_eq_getElem (by omega),z]
  · unfold text; rw [find_cut l (by omega) fits,rest]

/-- Bald's search for the end. -/
theorem until_exact (s : Slice Std.U8) : ∃ t, until_nul s = ok t ∧ t.val = cut s.val := by
  have found : s.val.findIdx (· == 0#u8) ≤ s.val.length := List.findIdx_le_length
  have take : cut s.val = s.val.take (s.val.findIdx (· == 0#u8)) := by
    unfold cut
    rw [List.takeWhile_eq_take_findIdx_not]
    congr 2; funext x; cases h : x == 0#u8 <;> simp [bne,h]
  unfold until_nul
  simp only [memchr_1.memchr.memchr,bind_ok,bind_tc_ok,lift]
  split
  · rename_i lt
    obtain ⟨t,run,is⟩ := Stub.head s (Usize.ofNatCore (s.val.findIdx (· == 0#u8)) (by have := lt.le.trans s.property; scalar_tac)) (by simpa using found)
    exact ⟨t,by simpa [core.option.Option.unwrap_or,core.slice.index.Slice.index] using run,by rw [is,take]; simp⟩
  · rename_i ge
    have ge : s.val.length ≤ s.val.findIdx (· == 0#u8) := Nat.le_of_not_lt ge
    obtain ⟨t,run,is⟩ := Stub.head s (Slice.len s) (by simp)
    exact ⟨t,by simpa [core.option.Option.unwrap_or,core.slice.index.Slice.index] using run,by rw [is,take,show s.val.findIdx (· == 0#u8) = s.val.length by omega]; simp⟩

private theorem field_drop (l : List Std.U8) (p n k : Nat) : (field l p n).drop k = field l (p+k) (n-k) := by
  simp only [field,List.drop_take,List.drop_drop]

/-- A name in the record itself. -/
theorem short_name {l : List Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} (read : PeLink.rowAt (bytes l) h place = .ok row)
    (long : ¬ number (bytes l) (h.row place) 4 = 0) : row.name = text (cut (field l (h.row place) 8)) := by
  refine short_read ?_
  unfold PeLink.rowAt at read
  obtain ⟨z,hz,read⟩ := CoreLink.bind_ok.mp read
  dsimp only at read
  have : ¬ z = 0 := fun e => long ((PeLink.field_ok hz).2.symm.trans e)
  simp only [beq_iff_eq,this,ite_false] at read
  obtain ⟨name_,hn,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  cases read
  exact hn

/-- The bytes that Bald takes as the name of a symbol are those of the Lean linker. -/
theorem title_exact {data : Slice Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} {s : bald_coff_types.Symbol} {t : StringTable}
    (strings : Strings data h t) (d : Decoded data h place s) (read : PeLink.rowAt (bytes data.val) h place = .ok row) (fits : h.row place+8 ≤ data.val.length)
    {U : Type} (inst : core.ops.function.FnOnce U Std.Usize (Slice Std.U8)) (f : U)
    (tail : ∀ i : Std.Usize, inst.call_once f i = core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) t.bytes ⟨i⟩) :
    ∃ o u v, bald_coff_types.Symbol.long_name_offset s = ok o ∧ core.option.Option.map_or inst o s.name_raw.to_slice f = ok u ∧ until_nul u = ok v ∧
      row.name = text v.val := by
  obtain ⟨o,off,ov⟩ := offset_exact d.text fits
  by_cases long : number (bytes data.val) (h.row place) 4 = 0
  · have found := long_read read long
    rw [ite_eq_left long] at ov
    obtain ⟨four,⟨n,hn,le⟩,same⟩ := strings _ _ found
    obtain ⟨room,_,inside,_,is⟩ := long_text found
    cases o with
    | none => simp at ov
    | some i =>
    have iv : i.val = _ := Option.some.inj ov
    have len : t.bytes.val.length = number (bytes data.val) (h.table+h.rows*h.width) 4 := by
      rw [same,field,List.length_take,List.length_drop]; omega
    obtain ⟨u,run,uv⟩ := Stub.tail t.bytes i (by rw [len,iv]; omega)
    obtain ⟨v,search,vv⟩ := until_exact u
    refine ⟨some i,u,v,off,(tail i).trans run,search,?_⟩
    rw [is,vv,uv,same,iv,field_drop]
  · rw [ite_eq_right long] at ov
    cases o with
    | some i => simp at ov
    | none =>
    obtain ⟨v,search,vv⟩ := until_exact s.name_raw.to_slice
    have raw : s.name_raw.to_slice.val = field data.val (h.row place) 8 := by simpa using d.text
    refine ⟨none,_,v,off,rfl,search,?_⟩
    · rw [vv,raw]
      exact short_name read long

#print axioms until_exact
#print axioms long_text
#print axioms short_read
#print axioms title_exact
end CoffNames
