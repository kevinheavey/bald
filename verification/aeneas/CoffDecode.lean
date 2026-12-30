import CoffTable

/-! **Bald reads the symbols of an object as the Lean linker does.** -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open LinkBytes (bytes)
open CoffRecords CoffSymbols CoffDeclare CoffComdats CoffLoop CoffWalk CoffTable
namespace CoffDecode
set_option linter.unusedSimpArgs false

/-- What Bald has read before the symbols: `h` is the header as the Lean linker reads it. -/
structure Headers (data : Slice Std.U8) (h : PeLink.Header) (p : ParsedHeaders) : Prop where
  data_ : p.data = data
  sections : (Sections.list p.sections).length = h.sections
  rows : p.header.number_of_symbols.val = h.rows
  table : p.header.pointer_to_symbol_table.val = h.table
  format : p.symbol_format = if h.width = 20 then .BigObj else .Regular
  width : h.width = 18 ∨ h.width = 20
  strings : Strings data h p.strings
  start : p.strings.start.val = h.table+h.rows*h.width
  window : Window data p.strings
  room : h.table+h.rows*h.width ≤ data.val.length
  text : ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref p.name = ok t
  records : p.symbol_records.val = Stub.field data.val h.table (h.rows*h.width)

/-- Each row of the Lean linker is a symbol of Bald with the same fields, at the index where the file has it. The sections that symbols
declare follow the others, in the same order. A symbol table lies in the first 4 GiB of the file. -/
theorem symbols_exact {data : Slice Std.U8} {h : PeLink.Header} {p : ParsedHeaders} {rows : List PeLink.Row} (g : Headers data h p)
    (chain : PeLink.Chain (bytes data.val) h 0 rows) (sects : ∀ r ∈ rows, r.sect ≤ h.sections)
    (low : h.table+h.rows*h.width < 2^32) (few : h.sections+h.rows < 2^31) :
    ∃ s n q new, ParsedHeaders.decode_symbols p = ok (.Ok (s,n),{ p with sections := q }) ∧ Sections.list q = Sections.list p.sections ++ new ∧
      Known data h rows s (Sections.list p.sections) new := by
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  obtain ⟨big,isbig,bw⟩ : ∃ big, SymbolFormat.Insts.CoreCmpPartialEqSymbolFormat.eq p.symbol_format SymbolFormat.BigObj = ok big ∧ h.width = if big then 20 else 18 := by
    rw [g.format]
    rcases g.width with w | w <;> rw [w]
    · exact ⟨false,by simp [SymbolFormat.Insts.CoreCmpPartialEqSymbolFormat.eq,SymbolFormat.read_discriminant,Discriminant.read_discriminant],rfl⟩
    · exact ⟨true,by simp [SymbolFormat.Insts.CoreCmpPartialEqSymbolFormat.eq,SymbolFormat.read_discriminant,Discriminant.read_discriminant],rfl⟩
  obtain ⟨l,view,lv⟩ := deref_ok p.sections
  have zero : (UScalar.cast .Usize p.header.number_of_symbols : Std.Usize) = 0#usize ↔ h.rows = 0 := by
    rw [← g.rows,← wide]; exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  let start : Std.Usize := if h.rows = 0 then 0#usize else UScalar.cast .Usize p.header.pointer_to_symbol_table
  have pick : (if (UScalar.cast .Usize p.header.number_of_symbols : Std.Usize) = 0#usize then ok 0#usize else
      ok (UScalar.cast .Usize p.header.pointer_to_symbol_table) : Result Std.Usize) = ok start := by
    by_cases z : h.rows = 0
    · rw [ite_eq_left (zero.mpr z)]; simp [start,z]
    · rw [ite_eq_right fun e => z (zero.mp e)]; simp [start,z]
  obtain ⟨r,made,table,enough,clean⟩ := new_exact (data := data) (h := h) start (UScalar.cast .Usize p.header.number_of_symbols) big
    (by by_cases z : h.rows = 0 <;> simp only [start,z,ite_true,ite_false]; · rfl
        · rw [wide,g.table]) (by rw [wide,g.rows]) bw g.room low
  let f : Fixed := ⟨p.name,p.symbol_records,p.symbol_format,p.strings,l.len,UScalar.cast .Usize p.header.number_of_symbols,
    fun i => ((Sections.list p.sections)[i]?.map comdat).getD false⟩
  let blank : Indexer := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,false⟩
  let w : Walk := ⟨p.sections,r,0#usize,blank,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize⟩
  have rb : r.big = big := by
    have := table.width.symm.trans bw
    cases h1 : r.big <;> cases big <;> simp_all
  have going : Going data h f w := {
    table, raw := g.records, flags := fun i x _ hx => by show ((Sections.list p.sections)[i]?.map comdat).getD false = _; rw [show (Sections.list p.sections)[i]? = some x from hx]; rfl
    parts := by simp [w], room := enough, strings := g.strings, text := g.text
    format := by show p.symbol_format = _; rw [g.format]; show _ = if r.big then _ else _; rw [rb,bw]; cases big <;> rfl
    nsec := by show l.len.val = _; rw [← g.sections,← lv]; simp
    nsym := by show (UScalar.cast .Usize p.header.number_of_symbols : Std.Usize).val = _; rw [wide,g.rows]
    sections := by show (Sections.list p.sections).length = _; rw [g.sections]; simp [w]
    index := ⟨by simp [w,blank],by simp [w,blank],by simp [w,blank],by simp [w,blank]⟩
    comdats := by simp [w], declared := by simp [w], defined_ := by simp [w], inside := by simp [w], few }
  obtain ⟨v,ds,xs,run,gv,last,_,marks,cv,dv,slots,defs,listed⟩ := all_rounds rows w going chain sects
  obtain ⟨s,done_,known⟩ := finished (old := Sections.list p.sections) (new := xs) gv last chain (fun k => by
    rw [marks,clean]; simp [w]) (by rw [dv]; simpa [w] using slots) (by rw [defs]; simp [w,f]) (by rw [listed]; simp [w,blank,CoffIndex.view])
  refine ⟨s,v.defined_,v.sections,xs,?_,cv,known⟩
  have ran := run.trans done_
  unfold Walk.run at ran
  unfold ParsedHeaders.decode_symbols
  rw [← g.data_] at made
  have d1 : Indexer.Insts.CoreDefaultDefault.default = ok blank := by
    simp only [Indexer.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,bind_ok,bind_tc_ok]
    rfl
  have d2 : comdats.Collector.Insts.CoreDefaultDefault.default = ok (alloc.vec.Vec.new _) := by
    simp only [comdats.Collector.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok]
  simp only [view,lift,isbig,pick,made,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,d1,d2,bind_ok,bind_tc_ok]
  dsimp only [f,w] at ran
  simp only [ran,bind_ok,bind_tc_ok,uncurry_apply_pair]

#print axioms symbols_exact
end CoffDecode
