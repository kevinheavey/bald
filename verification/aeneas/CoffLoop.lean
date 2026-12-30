import CoffComdats
import CoffDeclare
import CoffIndex
import PeLinkChain

/-! Bald goes through the symbol table of an object as the Lean linker does, and marks what is no symbol. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffSymbols CoffDeclare CoffComdats
namespace CoffLoop
set_option linter.unusedSimpArgs false

/-- What the loop carries from one symbol to the next. -/
structure Walk where
  sections : Sections
  records : symbols.Records
  defined_ : Std.Usize
  index : Indexer
  comdats : comdats.Collector
  declared : alloc.vec.Vec (Std.Usize × bald_coff_types.Symbol)
  place : Std.Usize

/-- The parts that stay the same. -/
structure Fixed where
  text : String
  bytes : Slice Std.U8
  format : SymbolFormat
  strings : StringTable
  nsec : Std.Usize
  nsym : Std.Usize
  /-- Not of Bald: which sections of the file are COMDATs. -/
  flag : Nat → Bool

def comdat (x : bald_coff_types.SectionHeader) : Bool := x.characteristics &&& bald_coff_types.IMAGE_SCN_LNK_COMDAT != 0#u32

def Walk.run (f : Fixed) (w : Walk) := ParsedHeaders.decode_symbols_loop0 f.text w.sections f.bytes f.format f.strings.start f.strings.bytes f.strings.last_nul f.nsec f.nsym
  w.records.bytes w.records.start w.records.count w.records.big w.records.auxiliary w.defined_ w.index w.comdats w.declared w.place

def Walk.body (f : Fixed) (w : Walk) := ParsedHeaders.decode_symbols_loop0.body f.text f.bytes f.format f.strings.start f.strings.bytes f.strings.last_nul f.nsec f.nsym
  w.sections w.records.bytes w.records.start w.records.count w.records.big w.records.auxiliary w.defined_ w.index w.comdats w.declared w.place

/-- One round of the loop. -/
theorem round {f : Fixed} {w v : Walk}
    (h : w.body f = ok (.cont (v.sections,v.records.bytes,v.records.start,v.records.count,v.records.big,v.records.auxiliary,v.defined_,v.index,v.comdats,v.declared,v.place))) :
    w.run f = v.run f := by
  unfold Walk.run ParsedHeaders.decode_symbols_loop0
  exact LoopRounds.more h

/-- What holds before each symbol. -/
structure Going (data : Slice Std.U8) (h : PeLink.Header) (f : Fixed) (w : Walk) : Prop where
  table : Table data h w.records
  room : h.rows ≤ 64*w.records.auxiliary.val.length
  strings : Strings data h f.strings
  raw : f.bytes.val = field data.val h.table (h.rows*h.width)
  flags : ∀ i x, i < h.sections → w.sections.list[i]? = some x → f.flag i = comdat x
  text : ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref f.text = ok t
  format : f.format = if w.records.big then .BigObj else .Regular
  nsec : f.nsec.val = h.sections
  nsym : f.nsym.val = h.rows
  sections : w.sections.list.length = h.sections+w.declared.val.length
  index : Short w.index w.place.val
  comdats : w.comdats.val.length ≤ w.place.val
  /-- A declared section is none. -/
  parts : ∀ d ∈ w.comdats.val.map seen, d.part < h.sections
  declared : w.declared.val.length ≤ w.place.val
  defined_ : w.defined_.val ≤ w.place.val
  inside : w.place.val ≤ h.rows
  /-- A file of 4 GiB has fewer. -/
  few : h.sections+h.rows < 2^31

/-- The symbol at this place can be named `@feat.00`. -/
def named (data : Slice Std.U8) (h : PeLink.Header) (place : Nat) : Bool := CoffIndex.featured (field data.val (h.row place) 8)

/-- What one symbol leaves behind: the marks of its auxiliary records, and what it says of a COMDAT. -/
structure Stepped (data : Slice Std.U8) (h : PeLink.Header) (f : Fixed) (w v : Walk) (row : PeLink.Row) : Prop where
  place : v.place.val = w.place.val+1+row.aux
  same : (v.records.bytes,v.records.start,v.records.count,v.records.big) = (w.records.bytes,w.records.start,w.records.count,w.records.big)
  marks : ∀ k, marked v.records.auxiliary k = (marked w.records.auxiliary k || decide (w.place.val+1 ≤ k ∧ k < v.place.val))
  comdats : v.comdats.val.map seen = track data h f.flag (w.comdats.val.map seen) row
  index : CoffIndex.view v.index = (CoffIndex.view w.index).row (named data h) row

theorem _root_.CoffSymbols.Short.mono {x : Indexer} {k n : Nat} (s : Short x k) (le : k ≤ n) : Short x n :=
  ⟨s.externals.trans le,s.weaks.trans le,s.undefined.trans le,s.features.trans le⟩

/-- What Bald notes of a symbol, whatever it is. -/
private theorem noted {data : Slice Std.U8} {h : PeLink.Header} {f : Fixed} {w : Walk} (g : Going data h f w) (c : Sections) (s : bald_coff_types.Symbol) {o}
    (lt : w.place.val < h.rows) (off : bald_coff_types.Symbol.long_name_offset s = ok o) (inside : s.section_number.val ≤ c.list.length)
    (record : Std.Usize) (wide : record.val = h.width) (more : w.place.val+s.aux_count.val < h.rows) {b : Bool}
    (hb : ∀ (i : Nat) x, s.section_number.val = i+1 → c.list[i]? = some x → b = comdat x) :
    (∃ x, Indexer.note w.index (UScalar.cast .U32 w.place) s = ok x ∧ Short x (w.place.val+1)) ∧
    ∃ y, comdats.Collector.note ParsedHeaders.decode_symbols.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
      ParsedHeaders.decode_symbols.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 w.comdats (UScalar.cast .U32 w.place) s c (f.bytes,w.place,record) = ok y ∧
      y.val.map seen = if 0 < s.section_number.val then
        touch w.place.val (s.section_number.val.toNat-1) (leaderOf s.storage_class.val s.aux_count.val) (w.comdats.val.map seen) ++
          if s.aux_count.val ≠ 0 ∧ s.storage_class.val = 3 ∧ s.value.val = 0 ∧ s.sym_type.val = 0 ∧ b then
            [⟨s.section_number.val.toNat-1,detailAt data.val (h.row (w.place.val+1)) h.width,w.place.val+1+s.aux_count.val,
              number (bytes data.val) (h.row (w.place.val+1)+14) 1,.Elsewhere⟩] else [] else w.comdats.val.map seen := by
  have low := g.table.low
  have pos : h.rows ≤ h.rows*h.width := Nat.le_mul_of_pos_right _ (by rw [g.table.width]; cases w.records.big <;> decide)
  have top : w.place.val < Std.Usize.max := by scalar_tac
  have few := g.few
  have at_ : (UScalar.cast .U32 w.place : Std.U32).val = w.place.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  refine ⟨index_ok g.index top _ off,?_⟩
  by_cases some_ : 0 < s.section_number.val
  case neg =>
    rw [ite_eq_right some_]
    refine ⟨w.comdats,?_,rfl⟩
    have : s.section_number ≤ 0#i32 := by rw [IScalar.le_equiv]; simp; omega
    unfold comdats.Collector.note
    simp [this]
  rw [ite_eq_left some_]
  obtain ⟨i,is⟩ : ∃ i : Nat, s.section_number.val = i+1 := ⟨s.section_number.val.toNat-1,by omega⟩
  have short := g.comdats
  have reads : ∀ j : Std.Usize, j.val = i → ParsedHeaders.decode_symbols.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call c j = ok b := by
    intro j js
    obtain ⟨l,run,lv⟩ := deref_ok c
    obtain ⟨x,found,xv⟩ := Straight.result (Slice.index_usize_spec l j (show j.val < l.val.length by rw [lv]; omega))
    have : b = comdat x := hb i x is (by
      have : l.val[j.val]? = some x := by rw [xv]; exact List.getElem?_eq_getElem _
      rwa [lv,js] at this)
    simp only [ParsedHeaders.decode_symbols.closure.Insts.CoreOpsFunctionFnTupleUsizeBool,
      ParsedHeaders.decode_symbols.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call,run,found,lift,bind_ok,bind_tc_ok,this,comdat]
  have finds : s.aux_count ≠ 0#u8 → ∃ x : Slice Std.U8, ParsedHeaders.decode_symbols.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once
      (f.bytes,w.place,record) () = ok (some x) ∧ x.val.length = h.width ∧ ∀ k < h.width, x.val[k]? = data.val[h.row (w.place.val+1)+k]? := by
    intro some_aux
    have more : w.place.val+2 ≤ h.rows := by
      have : s.aux_count.val ≠ 0 := fun e => some_aux (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨a,a1,a2,av⟩ := Straight.plusSize w.place 1#usize (by scalar_tac)
    obtain ⟨b,b1,b2,bv⟩ := Straight.plusSize w.place 2#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    have top' := data.property
    have room' := g.table.room
    have fit (x : Std.Usize) (l : x.val ≤ h.rows) : x.val*record.val ≤ h.rows*h.width := by rw [wide]; exact Nat.mul_le_mul_right _ l
    have fa := fit a (by omega)
    have fb := fit b (by omega)
    obtain ⟨p,p1,p2,pv⟩ := Straight.timesSize a record (by omega)
    obtain ⟨q,q1,q2,qv⟩ := Straight.timesSize b record (by omega)
    have len : f.bytes.val.length = h.rows*h.width := by rw [g.raw,field,List.length_take,List.length_drop]; omega
    have apart : q.val = p.val+h.width := by rw [pv,qv,bv,av,wide,← Nat.succ_mul]
    obtain ⟨r,run,rv⟩ := Stub.middle f.bytes p q (by omega) (by rw [len]; omega)
    have rl : r.val.length = h.width := by rw [rv,List.length_take,List.length_drop,len]; omega
    refine ⟨r,?_,rl,fun k lt => ?_⟩
    · have ok_ : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) f.bytes ⟨p,q⟩ = ok (some r) := by
        have le : p ≤ q ∧ q ≤ f.bytes.length := ⟨show p.val ≤ q.val by omega,show q.val ≤ f.bytes.val.length by rw [len]; omega⟩
        simp only [core.slice.index.SliceIndexRangeUsizeSlice.index,le.1,le.2,and_self,ite_true] at run
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,le.1,le.2,and_self,ite_true]
        rw [show Slice.from _ _ = r by simpa using run]
      simp only [ParsedHeaders.decode_symbols.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8,
        ParsedHeaders.decode_symbols.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once,uncurry_apply_pair,a1,a2,b1,b2,p1,p2,q1,q2,lift,
        bind_ok,bind_tc_ok,ok_]
    · rw [rv,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,g.raw,field,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
      congr 1
      rw [pv,av,wide,PeLink.Header.row]; omega
  obtain ⟨y,run,yv⟩ := note_exact ParsedHeaders.decode_symbols.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
    ParsedHeaders.decode_symbols.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 w.comdats (by omega) (UScalar.cast .U32 w.place) s c (f.bytes,w.place,record)
    is (flag := b) (l := data.val) (p := h.row (w.place.val+1)) (width := h.width) reads (by rw [g.table.width]; cases w.records.big <;> simp) (by rw [at_]; omega) finds
  refine ⟨y,run,?_⟩
  rw [yv,at_,show s.section_number.val.toNat-1 = i by omega]

private theorem place_cast {data : Slice Std.U8} {h : PeLink.Header} {f : Fixed} {w : Walk} (g : Going data h f w) (lt : w.place.val < h.rows) :
    (UScalar.cast .U32 w.place : Std.U32).val = w.place.val := by
  have := g.few
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

/-- An ordinary symbol. -/
theorem step_plain {data : Slice Std.U8} {h : PeLink.Header} {f : Fixed} {w : Walk} {row : PeLink.Row} (g : Going data h f w) (lt : w.place.val < h.rows)
    (read : PeLink.rowAt (bytes data.val) h w.place.val = .ok row) (room : w.place.val+row.aux < h.rows) (sect : row.sect ≤ h.sections)
    (fits : h.row w.place.val+8 ≤ data.val.length) (plain : row.declares = false) :
    ∃ v, w.run f = v.run f ∧ Going data h f v ∧ Stepped data h f w v row ∧ v.sections = w.sections ∧ v.declared = w.declared := by
  have low := g.table.low
  have pos : h.rows ≤ h.rows*h.width := Nat.le_mul_of_pos_right _ (by rw [g.table.width]; cases w.records.big <;> decide)
  obtain ⟨s,dec,d⟩ := decode_exact g.table w.place lt
  have r := row_exact d read
  obtain ⟨text,deref⟩ := g.text
  obtain ⟨next,ended,nv⟩ := end_exact text g.strings d read g.nsec g.nsym sect room fits
  obtain ⟨o,off,_⟩ := offset_exact d.text fits
  obtain ⟨record,rv,rw_⟩ : ∃ record : Std.Usize, UScalar.cast .Usize (Aeneas.Std.Discriminant.read_discriminant f.format) = record ∧ record.val = h.width := by
    rw [g.format,g.table.width]
    cases w.records.big <;> refine ⟨_,rfl,?_⟩ <;> simp [SymbolFormat.read_discriminant,Discriminant.read_discriminant]
  have count := g.sections
  obtain ⟨⟨x,noteX,sx⟩,y,noteY,sy⟩ := noted g w.sections s lt off (by rw [r.sect]; omega) record rw_ (by rw [r.aux]; exact room) (b := f.flag (row.sect.toNat-1))
    fun i x is hx => by
      rw [r.sect] at is
      rw [show row.sect.toNat-1 = i by omega]; exact g.flags i x (by omega) hx
  have sy : y.val.map seen = track data h f.flag (w.comdats.val.map seen) row := by
    rw [sy,r.sect,r.aux,r.storage,r.value,r.type]; unfold track; rw [PeLink.rowAt_place read]
  have ly : y.val.length ≤ w.place.val+1 := by
    have := track_length (data := data) (h := h) (flag := f.flag) (done := w.comdats.val.map seen) (r := row)
    rw [← sy,List.length_map,List.length_map] at this
    have := g.comdats
    omega
  obtain ⟨p,p1,p2,pv⟩ := Straight.plusSize w.place 1#usize (by scalar_tac)
  obtain ⟨c,c1,c2,cv⟩ := Straight.plusSize w.defined_ 1#usize (by have := g.defined_; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at pv cv
  obtain ⟨m,mark,ml,all⟩ := marks_exact next (next.val-p.val) p w.records.auxiliary rfl (by have := g.room; omega)
  obtain ⟨cnt,counted,cntv⟩ : ∃ cnt : Std.Usize, (if s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL then
      if s.section_number > 0#i32 then ok c else ok w.defined_ else ok w.defined_ : Result Std.Usize) = ok cnt ∧ cnt.val ≤ w.place.val+1 := by
    have := g.defined_
    split
    · split
      · exact ⟨_,rfl,by omega⟩
      · exact ⟨_,rfl,by omega⟩
    · exact ⟨_,rfl,by omega⟩
  refine ⟨⟨w.sections,{ w.records with auxiliary := m },cnt,x,y,w.declared,next⟩,round ?_,?_,?_,rfl,rfl⟩
  · unfold Walk.body ParsedHeaders.decode_symbols_loop0.body
    have inside : w.place < f.nsym := by rw [UScalar.lt_equiv,g.nsym]; exact lt
    have ended : symbol_end text ⟨f.strings.start,f.strings.bytes,f.strings.last_nul⟩ s w.place (f.nsec,f.nsym) = ok (.Ok next) := ended
    have dec : symbols.Records.decode ⟨w.records.bytes,w.records.start,w.records.count,w.records.big,w.records.auxiliary⟩ w.place = ok s := dec
    have aux : symbols.Records.set_auxiliary ⟨w.records.bytes,w.records.start,w.records.count,w.records.big,w.records.auxiliary⟩ ⟨p,next⟩ =
        ok { w.records with auxiliary := m } := by
      unfold symbols.Records.set_auxiliary
      simp only [mark,bind_ok,bind_tc_ok]
    by_cases a : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_SECTION
    · have b : ¬ s.section_number = 0#i32 := by
        intro b
        have st : row.storage = 104 := by rw [← r.storage,a]; simp [bald_coff_types.IMAGE_SYM_CLASS_SECTION]
        have se : row.sect = 0 := by rw [← r.sect,b]; rfl
        simp [PeLink.Row.declares,st,se] at plain
      rw [a] at counted
      simp only [inside,ite_true,dec,deref,ended,core.result.Result.Insts.CoreOpsTry.branch,lift,c1,c2,counted,a,b,ite_false,noteX,noteY,rv,p1,p2,aux,
        bind_ok,bind_tc_ok]
    · simp only [inside,ite_true,dec,deref,ended,core.result.Result.Insts.CoreOpsTry.branch,lift,c1,c2,counted,a,ite_false,noteX,noteY,rv,p1,p2,aux,
        bind_ok,bind_tc_ok]
  · exact { table := ⟨g.table.width,g.table.start,g.table.count,g.table.bytes,g.table.room,g.table.low⟩, room := by show h.rows ≤ 64*m.val.length; rw [ml]; exact g.room
            strings := g.strings, text := g.text, format := g.format, nsec := g.nsec, nsym := g.nsym, sections := g.sections
            index := sx.mono (by show _ ≤ next.val; omega)
            comdats := by show y.val.length ≤ next.val; omega
            raw := g.raw, flags := g.flags, parts := by show ∀ d ∈ y.val.map seen, _; rw [sy]; exact track_parts sect g.parts
            declared := by have := g.declared; show w.declared.val.length ≤ next.val; omega
            few := g.few
            defined_ := by show cnt.val ≤ next.val; omega
            inside := by show next.val ≤ h.rows; omega }
  · refine ⟨nv,rfl,fun k => by rw [all,pv],sy,?_⟩
    show CoffIndex.view x = _
    rw [CoffIndex.note_says noteX,place_cast g lt,r.storage,r.sect,r.value,r.type,r.text,CoffIndex.Says.row,plain,named,PeLink.rowAt_place read]; rfl

/-- A symbol that declares a section. Bald remembers it, now at the start of the new section, which follows the others. -/
theorem step_declares {data : Slice Std.U8} {h : PeLink.Header} {f : Fixed} {w : Walk} {row : PeLink.Row} (g : Going data h f w) (lt : w.place.val < h.rows)
    (read : PeLink.rowAt (bytes data.val) h w.place.val = .ok row) (room : w.place.val+row.aux < h.rows)
    (fits : h.row w.place.val+8 ≤ data.val.length) (declares : row.declares = true) :
    ∃ (v : Walk) (x : bald_coff_types.SectionHeader) (s : bald_coff_types.Symbol) (n : Std.I32), w.run f = v.run f ∧ Going data h f v ∧ Stepped data h f w v row ∧ v.sections.list = w.sections.list ++ [x] ∧ Declared row x ∧
      v.declared.val = w.declared.val ++ [(w.place,{ s with value := 0#u32, section_number := n })] ∧ n.val = (w.sections.list.length : Int)+1 ∧ Row data h row s := by
  have low := g.table.low
  have pos : h.rows ≤ h.rows*h.width := Nat.le_mul_of_pos_right _ (by rw [g.table.width]; cases w.records.big <;> decide)
  obtain ⟨s,dec,d⟩ := decode_exact g.table w.place lt
  have r := row_exact d read
  obtain ⟨st,se⟩ : row.storage = 104 ∧ row.sect = 0 := by simpa [PeLink.Row.declares] using declares
  obtain ⟨text,deref⟩ := g.text
  obtain ⟨next,ended,nv⟩ := end_exact text g.strings d read g.nsec g.nsym (by omega) room fits
  have count := g.sections
  have few := g.few
  have shorter := g.declared
  obtain ⟨c,n,x,made,cl,nv',dx⟩ := declare_exact g.strings d read fits w.sections (by omega)
  obtain ⟨o,off,_⟩ := offset_exact (s := { s with value := 0#u32, section_number := n }) d.text fits
  obtain ⟨record,rv,rw_⟩ : ∃ record : Std.Usize, UScalar.cast .Usize (Aeneas.Std.Discriminant.read_discriminant f.format) = record ∧ record.val = h.width := by
    rw [g.format,g.table.width]
    cases w.records.big <;> refine ⟨_,rfl,?_⟩ <;> simp [SymbolFormat.read_discriminant,Discriminant.read_discriminant]
  obtain ⟨⟨y,noteX,sx⟩,z,noteY,sy⟩ := noted g c { s with value := 0#u32, section_number := n } lt off (by rw [cl,List.length_append]; simp only [nv']; simp)
    record rw_ (by show w.place.val+s.aux_count.val < _; rw [r.aux]; exact room) (b := comdat x) fun i x' is hx => by
      have is : n.val = i+1 := is
      rw [cl,List.getElem?_append_right (by omega),show i-w.sections.list.length = 0 by omega] at hx
      cases hx; rfl
  have listed : CoffIndex.view y = CoffIndex.view w.index := by
    rw [CoffIndex.note_says noteX]
    have positive : n.val ≠ 0 := by omega
    show (CoffIndex.view w.index).add _ s.storage_class.val n.val 0 s.sym_type.val _ = _
    rw [r.storage,st]
    simp [CoffIndex.Says.add,positive,show n.val ≠ -1 by omega]
  have sy : z.val.map seen = w.comdats.val.map seen := by
    rw [sy,ite_eq_left (by show 0 < n.val; omega)]
    have no : ¬ (s.aux_count.val ≠ 0 ∧ s.storage_class.val = 3 ∧ (0#u32 : Std.U32).val = 0 ∧ s.sym_type.val = 0 ∧ comdat x = true) := by
      rw [r.storage,st]; omega
    rw [ite_eq_right no,List.append_nil]
    refine touch_other _ _ _ _ fun d hd => ?_
    have := g.parts d hd
    show _ ≠ n.val.toNat-1
    omega
  have ly : z.val.length ≤ w.place.val := by
    have := congrArg List.length sy
    rw [List.length_map,List.length_map] at this
    have := g.comdats
    omega
  obtain ⟨p,p1,p2,pv⟩ := Straight.plusSize w.place 1#usize (by scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at pv
  obtain ⟨m,mark,ml,all⟩ := marks_exact next (next.val-p.val) p w.records.auxiliary rfl (by have := g.room; omega)
  obtain ⟨more,push,mv⟩ := Straight.result (alloc.vec.Vec.push_spec w.declared (w.place,{ s with value := 0#u32, section_number := n }) (by scalar_tac))
  have sc : s.storage_class = bald_coff_types.IMAGE_SYM_CLASS_SECTION := UScalar.eq_of_val_eq (by rw [r.storage,st]; simp [bald_coff_types.IMAGE_SYM_CLASS_SECTION])
  have sn : s.section_number = 0#i32 := IScalar.eq_of_val_eq (by rw [r.sect,se]; rfl)
  have other : ¬ bald_coff_types.IMAGE_SYM_CLASS_SECTION = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL := by
    simp [bald_coff_types.IMAGE_SYM_CLASS_SECTION,bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL]
  refine ⟨⟨c,{ w.records with auxiliary := m },w.defined_,y,z,more,next⟩,x,s,n,round ?_,?_,?_,cl,dx,mv,nv',r⟩
  · unfold Walk.body ParsedHeaders.decode_symbols_loop0.body
    have inside : w.place < f.nsym := by rw [UScalar.lt_equiv,g.nsym]; exact lt
    have ended : symbol_end text ⟨f.strings.start,f.strings.bytes,f.strings.last_nul⟩ s w.place (f.nsec,f.nsym) = ok (.Ok next) := ended
    have dec : symbols.Records.decode ⟨w.records.bytes,w.records.start,w.records.count,w.records.big,w.records.auxiliary⟩ w.place = ok s := dec
    have aux : symbols.Records.set_auxiliary ⟨w.records.bytes,w.records.start,w.records.count,w.records.big,w.records.auxiliary⟩ ⟨p,next⟩ =
        ok { w.records with auxiliary := m } := by
      unfold symbols.Records.set_auxiliary
      simp only [mark,bind_ok,bind_tc_ok]
    simp only [sc] at push noteX noteY
    simp only [inside,ite_true,dec,deref,ended,core.result.Result.Insts.CoreOpsTry.branch,lift,sc,sn,other,ite_false,made,push,noteX,noteY,rv,p1,p2,aux,
      bind_ok,bind_tc_ok,uncurry_apply_pair]
  · exact { table := ⟨g.table.width,g.table.start,g.table.count,g.table.bytes,g.table.room,g.table.low⟩, room := by show h.rows ≤ 64*m.val.length; rw [ml]; exact g.room
            strings := g.strings, text := g.text, format := g.format, nsec := g.nsec, nsym := g.nsym, few := g.few
            sections := by show (Sections.list c).length = h.sections+more.val.length; rw [cl,mv,List.length_append,List.length_append,count,List.length_singleton,List.length_singleton,Nat.add_assoc]
            index := sx.mono (by show _ ≤ next.val; omega)
            comdats := by show z.val.length ≤ next.val; omega
            raw := g.raw, parts := by show ∀ d ∈ z.val.map seen, _; rw [sy]; exact g.parts
            flags := fun i x' lt hx => g.flags i x' lt (by have hx : (Sections.list c)[i]? = some x' := hx; rwa [cl,List.getElem?_append_left (by omega)] at hx)
            declared := by show more.val.length ≤ next.val; rw [mv,List.length_append,List.length_singleton]; omega
            defined_ := by have := g.defined_; show w.defined_.val ≤ next.val; omega
            inside := by show next.val ≤ h.rows; omega }
  · refine ⟨nv,rfl,fun k => by rw [all,pv],by show z.val.map seen = _; rw [sy,track,ite_eq_right (by omega)],?_⟩
    show CoffIndex.view y = _
    rw [listed,CoffIndex.Says.row,declares]; rfl

#print axioms step_plain
#print axioms round
#print axioms step_declares
end CoffLoop
