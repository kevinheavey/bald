import WasmParseReader

/-! Bald reads a symbol table as `WasmLink.Parse.table` does. -/
open Aeneas Aeneas.Std Result bald_wasm_parse
open LinkBytes (raw)
open WasmLink (SymbolKind)
open WasmLink.Parse (Row Read)
namespace WasmParse
set_option linter.unusedSimpArgs false
-- Of `x + y` and `wrapping_add`, each overflow mode has one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Import := bald_wasm_object.object.Import
abbrev Symbol := bald_wasm_object.object.Symbol

/-- The number of a kind of symbol. -/
def code : SymbolKind → Std.U8
  | .func => 0#u8 | .data => 1#u8 | .global => 2#u8 | .section_ => 3#u8 | .tag => 4#u8 | .table => 5#u8

/-- The index space of a kind of symbol. The other two have none. -/
def space (t : symbols.Tables) : SymbolKind → symbols.Space
  | .func => t.functions | .global => t.globals | .tag => t.tags | .table => t.tables
  | .data | .section_ => { t.functions with imports := .new _, defined := 0#usize }

def pair (i : Import) : String × String := (named i.module,named i.name)

/-- What the reader is told of the rest of the file, in plain terms. -/
def plain (t : symbols.Tables) : WasmLink.Parse.Tables where
  imports k := (space t k).imports.val.map pair
  defined k := (space t k).defined.val
  data := t.segments.val.map (·.bytes.val.length)
  wide := t.memory64
  sections := t.sections.val

/-- A symbol and its row say the same. -/
structure Rowed (s : Symbol) (r : Row) : Prop where
  kind : s.kind = code r.kind
  flags : s.flags.val = r.flags
  index : s.index.val = r.index
  offset : s.offset.val = r.offset
  size : s.size.val = r.size
  alignment : s.alignment.val = r.alignment
  called : named s.name = r.name

/-- Each import has a mark of its own among `count`. -/
structure Spread (t : symbols.Tables) (count : Nat) : Prop where
  within : ∀ k, (space t k).base.val + (space t k).imports.val.length ≤ count
  apart : ∀ j k (a b : Nat), a < (space t j).imports.val.length → b < (space t k).imports.val.length →
    (space t j).base.val + a = (space t k).base.val + b → j = k ∧ a = b

/-- The marks say which imports gave a symbol its name. -/
def Marks (t : symbols.Tables) (found : List (SymbolKind × Nat)) (marks : Slice Bool) : Prop :=
  ∀ k (i : Nat), i < (space t k).imports.val.length → marks.val[(space t k).base.val + i]? = some (found.contains (k,i))

/-! ## Flags -/

theorem masked (f m : Std.U32) : (f &&& m).val = f.val &&& m.val := by simp

theorem bit_clear (f : Std.U32) {m : Std.U32} (k : Nat) (h : m.val = 2^k) : (f &&& m = 0#u32) ↔ f.val.testBit k = false := by
  rw [UScalar.eq_equiv,masked,h,Nat.and_two_pow]
  have pos : 0 < 2^k := Nat.two_pow_pos k
  cases f.val.testBit k <;> simp

theorem bit_test (f : Std.U32) {m : Std.U32} (k : Nat) (h : m.val = 2^k) : (f &&& m == 0#u32) = !f.val.testBit k := by
  have := bit_clear f k h
  cases c : f.val.testBit k
  · simpa [c] using this
  · simpa [c] using this

theorem low_is (f m : Std.U32) : (f &&& 3#u32 = m) ↔ f.val &&& 3 = m.val := by
  rw [UScalar.eq_equiv,masked]; rfl

theorem both_set (f : Std.U32) : (f &&& 768#u32 = 768#u32) ↔ (f.val.testBit 8 && f.val.testBit 9) = true := by
  rw [UScalar.eq_equiv,masked]
  change f.val &&& (2^8 ||| 2^9) = 768 ↔ _
  rw [Nat.and_or_distrib_left,Nat.and_two_pow,Nat.and_two_pow]
  cases f.val.testBit 8 <;> cases f.val.testBit 9 <;> decide

theorem undefined_ok (s : Symbol) : bald_wasm_object.object.Symbol.undefined s = ok (s.flags.val.testBit 4) := by
  unfold bald_wasm_object.object.Symbol.undefined
  simp only [lift,bind_ok]
  have := bit_clear s.flags (m := 16#u32) 4 rfl
  cases h : s.flags.val.testBit 4 <;> simp [this,h,bne]

theorem common_ok (s : Symbol) : bald_wasm_object.object.Symbol.common s = ok (decide (s.flags.val &&& 3 = 3)) := by
  unfold bald_wasm_object.object.Symbol.common
  simp only [lift,bind_ok]
  exact congrArg ok (decide_eq_decide.mpr (low_is _ _))

theorem absolute_ok (s : Symbol) : bald_wasm_object.object.Symbol.absolute s = ok (s.flags.val.testBit 9) := by
  unfold bald_wasm_object.object.Symbol.absolute
  simp only [lift,bind_ok]
  have := bit_clear s.flags (m := 512#u32) 9 rfl
  cases h : s.flags.val.testBit 9 <;> simp [this,h,bne]

/-- `ensure!` on a test. -/
theorem not_ok (b : Bool) : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b = ok (!b) := rfl

/-- The error of an `ensure!` whose text has no arguments. -/
theorem told (s : Str) : (do let a ← core.fmt.Arguments.from_str s; anyhow.__private.format_err a) = ok () :=
  (Straight.pass rfl _).trans rfl

/-! ## One symbol -/

/-- The error of an `ensure!` with a name in its text. -/
def Good (t : symbols.Tables) (found : List (SymbolKind × Nat)) (x : Answer (Symbol × Bool) × Reader × Slice Bool) (r : Reader) (w : Read) : Prop :=
  ∃ s marks, x = (.Ok (s,w.constrained),r,marks) ∧ Rowed s w.row ∧ Marks t (found ++ w.named.toList) marks

theorem index_val (v : Std.U32) : (UScalar.cast .Usize v).val = v.val := by
  rw [UScalar.cast_val_eq]
  have := v.hBounds
  rcases Std.Usize.bounds_eq with h | h <;> scalar_tac

/-- What `?` does with an error. -/
theorem passed {β : Type} (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame anyhow.Error)
      (.Err e : core.result.Result Never anyhow.Error) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

macro "quits" : tactic => `(tactic| (
  intro e s
  exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩))

/-- `?` on a method of the reader, and what comes after it. -/
macro "takes" h:term " with " v:ident r:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine Does.bind $h ?_ (by quits)
  intro $v $r $w $same $is
  refine Does.as ?_ (Straight.pass rfl _)
  dsimp only))

theorem quit {ρ : Type} {s : Str} {A : anyhow.Error → Result ρ} {x : ρ} (h : A () = ok x) :
    (do let a ← core.fmt.Arguments.from_str s; let e ← anyhow.__private.format_err a; A e) = ok x :=
  (Straight.pass rfl _).trans ((Straight.pass rfl _).trans h)

theorem mark_set {t : symbols.Tables} {count : Nat} (spread : Spread t count) {found : List (SymbolKind × Nat)} {marks : Slice Bool}
    (m : Marks t found marks) {k : SymbolKind} {i : Nat} (lt : i < (space t k).imports.val.length) {marks' : Slice Bool}
    (is : marks'.val = marks.val.set ((space t k).base.val + i) true) : Marks t (found ++ [(k,i)]) marks' := by
  intro j b lb
  have old := m j b lb
  rw [is,List.getElem?_set]
  by_cases e : (space t k).base.val + i = (space t j).base.val + b
  · obtain ⟨rfl,rfl⟩ := spread.apart k j i b lt lb e
    have := (List.getElem?_eq_some_iff.mp old).1
    simp [this]
  · rw [ite_eq_right e,old]
    have : (j,b) ≠ (k,i) := by rintro ⟨⟩; exact e rfl
    simp [List.contains_iff_mem,this]

theorem named_inj {a b : Str} : named a = named b ↔ a = b := by
  constructor
  · intro h
    have := congrArg CoreLink.plain h
    simp only [named,CoreLink.plain_spell] at this
    have := congrArg (·.data.toList) this
    simp only [LinkBytes.bytes,List.data_toByteArray,List.toList_toArray] at this
    have : a.val = b.val := (List.map_inj_right (f := LinkBytes.raw) fun _ _ => raw_inj).mp this
    exact Slice.eq_iff _ _ |>.mpr this
  · rintro rfl; rfl

theorem str_ne (a b : Str) : core.cmp.impls.PartialEqShared.ne core.cmp.PartialEqStr a b = ok (!decide (a = b)) := by
  simp [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEqStr,core.cmp.PartialEq.ne.default,core.str.traits.PartialEqStr.eq]

theorem indexed_reads {t : symbols.Tables} {count : Nat} (spread : Spread t count) {found : List (SymbolKind × Nat)} {marks : Slice Bool}
    (m : Marks t found marks) (k : SymbolKind) (flags : Std.U32) (r : Reader) :
    Does r (WasmLink.Parse.indexed (plain t) found k flags.val) (Good t found) Fails (symbols.indexed r (code k) flags (space t k) marks) := by
  unfold symbols.indexed WasmLink.Parse.indexed
  takes (u32_reads r) with v r1 index same is
  simp only [Same] at is
  subst is
  have «at» : (UScalar.cast .Usize v).val = v.val := index_val v
  have len : (Slice.len (space t k).imports).val = (space t k).imports.val.length := by simp
  have imports : ((plain t).imports k).length = (space t k).imports.val.length := by simp [plain]
  generalize UScalar.cast .Usize v = i at «at» ⊢
  simp only [lift,bind_ok,bind_tc_ok,bit_clear flags (m := 16#u32) 4 rfl,not_ok]
  cases undefined : flags.val.testBit 4 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,ite_true]
    have test : ∃ b, (if i ≥ Slice.len (space t k).imports then
        (do let d ← i - Slice.len (space t k).imports; ok (decide (d < (space t k).defined))) else ok false : Result Bool) = ok b ∧
        (if i ≥ Slice.len (space t k).imports then
          ok (decide (Std.Usize.wrapping_sub i (Slice.len (space t k).imports) < (space t k).defined)) else ok false : Result Bool) = ok b ∧
        b = decide (((plain t).imports k).length ≤ v.val ∧ v.val < ((plain t).imports k).length + (plain t).defined k) := by
      by_cases ge : i ≥ Slice.len (space t k).imports
      · have ge' : (Slice.len (space t k).imports).val ≤ i.val := ge
        obtain ⟨d,sub,wsub,dv⟩ := Straight.minusSize i (Slice.len (space t k).imports) ge'
        refine ⟨decide (d < (space t k).defined),(ite_eq_left ge).trans (Straight.pass sub _),?_,?_⟩
        · rw [ite_eq_left ge,wsub]
        · rw [imports]
          apply decide_eq_decide.mpr
          change d.val < (space t k).defined.val ↔ _ ∧ _ < _ + (space t k).defined.val
          omega
      · refine ⟨false,ite_eq_right ge,ite_eq_right ge,?_⟩
        have ge' : ¬ (Slice.len (space t k).imports).val ≤ i.val := ge
        symm
        apply decide_eq_false
        rw [imports]; omega
    obtain ⟨b,run,run',is⟩ := test
    first
      | refine Does.as ?_ (Straight.pass run _)
      | refine Does.as ?_ (Straight.pass run' _)
    rw [← is]
    refine Does.check (fun yes => ?_) (fun no => ?_)
    · subst yes
      simp only [Bool.not_true,Bool.false_eq_true,ite_false]
      takes (name_ref_reads r1) with z r2 text same2 called
      refine Does.pure ⟨_,marks,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,called⟩,by simpa using m⟩
    · subst no
      exact ⟨_,quit rfl,_,_,rfl⟩
  | true =>
    simp only [reduceCtorEq,ite_false,ite_true]
    by_cases lt : v.val < (space t k).imports.val.length
    · have lt' : i < Slice.len (space t k).imports := by change i.val < (Slice.len _).val; omega
      have here : ((plain t).imports k)[v.val]? = some (pair (space t k).imports.val[v.val]) := by
        simp [plain,lt]
      have get : Slice.index_usize (space t k).imports i = ok (space t k).imports.val[v.val] := by
        simp only [Slice.index_usize]
        rw [show (space t k).imports[i]? = some (space t k).imports.val[v.val] by
          change (space t k).imports.val[i.val]? = _
          rw [«at»]; exact List.getElem?_eq_getElem lt]
      rw [here]
      simp only [lt',decide_true,Bool.not_true,Bool.false_eq_true,ite_false,bne,bit_test flags (m := 64#u32) 6 rfl]
      refine Does.as ?_ (Straight.pass get _)
      generalize (space t k).imports.val[v.val] = import_
      cases explicit : flags.val.testBit 6 with
      | true =>
        simp only [Bool.not_not,ite_true]
        takes (name_ref_reads r1) with z r2 text same2 called
        exact Does.pure ⟨_,marks,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,called⟩,by simpa using m⟩
      | false =>
        simp only [Bool.not_not,Bool.false_eq_true,ite_false]
        have old := m k v.val lt
        have room := (List.getElem?_eq_some_iff.mp old).1
        have cap := marks.property
        obtain ⟨j,add,wadd,jv⟩ := Straight.plusSize (space t k).base i (by rw [«at»]; scalar_tac)
        rw [«at»] at jv
        have mark : Slice.index_mut_usize marks j = ok (found.contains (k,v.val),Slice.set marks j) := by
          have : marks[j]? = some (found.contains (k,v.val)) := by
            change marks.val[j.val]? = _
            rw [jv]; exact old
          simp only [Slice.index_mut_usize,Slice.index_usize,this]
          exact Straight.pass rfl _
        have marks' : (Slice.set marks j true).val = marks.val.set ((space t k).base.val + v.val) true := by
          rw [← jv]; simp
        have env : (named import_.module != "env") = !decide (import_.module = toStr "env") := by
          have text : named (toStr "env") = "env" := by decide +kernel
          calc (named import_.module != "env") = (named import_.module != named (toStr "env")) := by rw [text]
            _ = _ := by simp only [bne,Bool.beq_eq_decide_eq,named_inj]
        first
          | refine Does.as ?_ (Straight.pass add _)
          | rw [wadd]
        refine Does.as ?_ (Straight.pass mark _)
        simp only [pair,core.mem.replace]
        refine Does.check (fun fresh => ?_) (fun taken => ?_)
        · have fresh : found.contains (k,v.val) = false := by simpa using fresh
          simp only [fresh,Bool.false_eq_true,not_false_eq_true,decide_true,Bool.not_true,ite_false]
          refine (Does.pure ⟨{ kind := code k, flags, index := v, offset := 0#u64, size := 0#u64, alignment := 0#u32, «name» := import_.name },
            _,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,mark_set spread m lt marks'⟩).as ?_
          refine Eq.trans (b := (do
            let c ← core.cmp.impls.PartialEqShared.ne core.cmp.PartialEqStr import_.module (toStr "env")
            ok (.Ok ({ kind := code k, flags, index := v, offset := 0#u64, size := 0#u64, alignment := 0#u32, «name» := import_.name },c),
              r1,Slice.set marks j true))) rfl ?_
          refine (Straight.pass (str_ne _ _) _).trans ?_
          rw [show (!named import_.module == "env") = _ from env]
        · have taken : found.contains (k,v.val) = true := by simpa using taken
          simp only [taken,not_true_eq_false,decide_false,Bool.not_false,ite_true]
          exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)),_,_,rfl⟩
    · have lt' : ¬ i < Slice.len (space t k).imports := by change ¬ i.val < (Slice.len _).val; omega
      have here : ((plain t).imports k)[v.val]? = none := List.getElem?_eq_none (by omega)
      rw [here]
      simp only [lt',decide_false,Bool.not_false,ite_true]
      exact Does.fail ⟨_,quit rfl,_,_,rfl⟩

theorem byte_val (b : Std.U8) : (raw b).toNat = b.val := by simp [raw]

theorem data_reads (t : symbols.Tables) (flags : Std.U32) (r : Reader) :
    Reads r (WasmLink.Parse.data (plain t) flags.val) (fun s w => Rowed s w.row ∧ w.constrained = false ∧ w.named = none)
      (symbols.data r flags t.memory64 t.segments) := by
  unfold symbols.data WasmLink.Parse.data
  takes (name_ref_reads r) with letters r1 text same1 called
  simp only [undefined_ok,common_ok,absolute_ok,bind_ok]
  cases undefined : flags.val.testBit 4 with
  | true =>
    simp only [ite_true]
    exact Does.pure ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,called⟩,rfl,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    by_cases common : flags.val &&& 3 = 3
    · simp only [common,decide_true,ite_true]
      takes (address_reads r1 t.memory64) with size r2 n same2 sized
      takes (byte_reads r2) with b r3 c same3 aligned
      subst aligned
      have value : (core.convert.num.FromU32U8.from b).val = b.val := by simp
      have limit : ∃ i, (if t.memory64 = true then ok 64#u32 else ok 32#u32 : Result Std.U32) = ok i ∧ i.val = if t.memory64 = true then 64 else 32 := by
        cases t.memory64 <;> exact ⟨_,rfl,rfl⟩
      obtain ⟨i,run,iv⟩ := limit
      refine Does.as ?_ (Straight.pass rfl _)
      refine Does.as ?_ (Straight.pass run _)
      simp only [not_ok,bind_ok,byte_val]
      have test : decide (core.convert.num.FromU32U8.from b < i) = decide (b.val < if t.memory64 = true then 64 else 32) := by
        apply decide_eq_decide.mpr
        change (core.convert.num.FromU32U8.from b).val < i.val ↔ _
        rw [value,iv]
      rw [test]
      refine Does.check (fun yes => ?_) (fun no => ?_)
      · have yes : decide (b.val < if t.memory64 = true then 64 else 32) = true := yes
        simp only [yes,Bool.not_true,Bool.false_eq_true,ite_false]
        exact Does.pure ⟨_,rfl,⟨rfl,rfl,rfl,rfl,sized,value,called⟩,rfl,rfl⟩
      · have no : decide (b.val < if t.memory64 = true then 64 else 32) = false := no
        simp only [no,Bool.not_false,ite_true]
        exact ⟨_,quit rfl,_,_,rfl⟩
    · simp only [common,decide_false,Bool.false_eq_true,ite_false]
      takes (u32_reads r1) with index r2 i same2 is
      takes (address_reads r2 t.memory64) with offset r3 o same3 os
      takes (address_reads r3 t.memory64) with size r4 z same4 zs
      simp only [Same,Same64] at is os zs
      subst is os zs
      cases absolute : flags.val.testBit 9 with
      | true =>
        simp only [Bool.true_or,ite_true]
        exact Does.check (fun _ => Does.pure ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,called⟩,rfl,rfl⟩) (fun no => by cases no)
      | false =>
        simp only [Bool.false_or,Bool.false_eq_true,ite_false]
        have «at» := index_val index
        generalize UScalar.cast .Usize index = i at «at» ⊢
        cases here : t.segments.val[index.val]? with
        | none =>
          have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) t.segments i = ok none := by
            have := List.getElem?_eq_none_iff.mp here
            simp [core.slice.Slice.get,core.slice.index.Usize.get,«at»,this]
          have no : ((plain t).data[index.val]?).any (fun size => decide (offset.val ≤ size)) = false := by simp [plain,here]
          refine Does.check (fun yes => ?_) (fun _ => ?_)
          · rw [no] at yes; cases yes
          · exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass get _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans
              ((Straight.pass (passed ()) _).trans rfl)))),_,_,rfl⟩
        | some c =>
          have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) t.segments i = ok (some c) := by
            obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp here
            simp [core.slice.Slice.get,core.slice.index.Usize.get,«at»,lt]
          have width : (UScalar.cast .U64 (Slice.len c.bytes)).val = c.bytes.val.length := by
            rw [UScalar.cast_val_eq]
            have := c.bytes.property
            have len : (Slice.len c.bytes).val = c.bytes.val.length := by simp
            rw [len]
            rcases Std.Usize.bounds_eq with h | h <;> scalar_tac
          have test : ((plain t).data[index.val]?).any (fun size => decide (offset.val ≤ size)) = decide (offset ≤ UScalar.cast .U64 (Slice.len c.bytes)) := by
            simp only [plain,List.getElem?_map,here,Option.map_some,Option.any_some]
            apply decide_eq_decide.mpr
            change _ ↔ offset.val ≤ (UScalar.cast .U64 (Slice.len c.bytes)).val
            rw [width]
          rw [test]
          refine Does.as ?_ ((Straight.pass rfl _).trans ((Straight.pass get _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))))
          simp only [lift,bind_ok,not_ok]
          refine Does.check (fun yes => ?_) (fun no => ?_)
          · simp only [yes,Bool.not_true,Bool.false_eq_true,ite_false]
            exact Does.pure ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,called⟩,rfl,rfl⟩
          · simp only [no,Bool.not_false,ite_true]
            exact ⟨_,quit rfl,_,_,rfl⟩

theorem raw_eq (a b : Std.U8) : (raw a == raw b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h,decide_false]
    exact beq_false_of_ne fun e => h (raw_inj e)

theorem nameless : named (toStr "") = "" := by decide +kernel

theorem body_reads {t : symbols.Tables} {count : Nat} (spread : Spread t count) {found : List (SymbolKind × Nat)} {marks : Slice Bool}
    (m : Marks t found marks) (kind : Std.U8) (flags : Std.U32) (r : Reader) :
    Does r (WasmLink.Parse.body (plain t) found (raw kind) flags.val) (Good t found) Fails (symbols.body r kind flags t marks) := by
  have index (k : SymbolKind) (own : k ≠ .data ∧ k ≠ .section_) (e : kind = code k) :
      WasmLink.Parse.body (plain t) found (raw kind) flags.val = WasmLink.Parse.indexed (plain t) found k flags.val := by
    subst e; cases k <;> first | rfl | exact absurd rfl own.1 | exact absurd rfl own.2
  unfold symbols.body
  split
  · rw [index .func (by decide) rfl]; exact indexed_reads spread m .func flags r
  · change Does r (WasmLink.Parse.data (plain t) flags.val) _ _ _
    obtain ⟨x,run,h⟩ := data_reads t flags r
    rw [run]
    rcases h with ⟨r1,w,same,read,s,rfl,rowed,c,n⟩ | ⟨no,e,s,rfl⟩
    · exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),.inl ⟨r1,w,same,read,s,marks,by rw [c],rowed,by simpa [n] using m⟩⟩
    · exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),.inr ⟨no,_,_,rfl⟩⟩
  · rw [index .global (by decide) rfl]; exact indexed_reads spread m .global flags r
  · change Does r (WasmLink.Parse.section_ (plain t) flags.val) _ _ _
    unfold WasmLink.Parse.section_
    takes (u32_reads r) with v r1 i same1 is
    simp only [Same] at is
    subst is
    have «at» := index_val v
    simp only [lift,bind_ok,not_ok]
    have test : decide (UScalar.cast .Usize v < t.sections) = decide (v.val < (plain t).sections) := by
      apply decide_eq_decide.mpr
      change (UScalar.cast .Usize v).val < t.sections.val ↔ _
      rw [«at»]; rfl
    rw [test]
    refine Does.check (fun yes => ?_) (fun no => ?_)
    · simp only [yes,Bool.not_true,Bool.false_eq_true,ite_false]
      exact Does.pure ⟨_,marks,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,nameless⟩,by simpa using m⟩
    · simp only [no,Bool.not_false,ite_true]
      exact ⟨_,quit rfl,_,_,rfl⟩
  · rw [index .tag (by decide) rfl]; exact indexed_reads spread m .tag flags r
  · rw [index .table (by decide) rfl]; exact indexed_reads spread m .table flags r
  · rename_i a b c d e f
    have none : WasmLink.Parse.kinds.lookup (raw kind) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p mem
      simp only [WasmLink.Parse.kinds,List.mem_cons,List.not_mem_nil,or_false] at mem
      have k (n : Std.U8) (h : kind ≠ n) : (raw kind != raw n) = true := by rw [bne,raw_eq,decide_eq_false h]; rfl
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact k 0#u8 a
      · exact k 1#u8 b
      · exact k 2#u8 c
      · exact k 3#u8 d
      · exact k 4#u8 e
      · exact k 5#u8 f
    unfold WasmLink.Parse.body
    rw [none]
    exact Does.fail ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)),_,_,rfl⟩

/-- The kinds of symbol that need a definition unless they are strong. -/
theorem needs_ok (kind : Std.U8) : (match kind with
    | 2#uscalar => ok true
    | 4#uscalar => ok true
    | 5#uscalar => ok true
    | _ => ok false : Result Bool) = ok (raw kind == 2 || raw kind == 4 || raw kind == 5) := by
  have is2 : (raw kind == 2) = decide (kind = 2#u8) := raw_eq kind 2#u8
  have is4 : (raw kind == 4) = decide (kind = 4#u8) := raw_eq kind 4#u8
  have is5 : (raw kind == 5) = decide (kind = 5#u8) := raw_eq kind 5#u8
  rw [is2,is4,is5]
  split
  · rfl
  · rfl
  · rfl
  · rename_i a b c
    have a : ¬ kind = 2#u8 := a
    have b : ¬ kind = 4#u8 := b
    have c : ¬ kind = 5#u8 := c
    rw [decide_eq_false a,decide_eq_false b,decide_eq_false c]
    rfl

theorem weak_ok (kind : Std.U8) (flags : Std.U32) : (if flags &&& 16#u32 != 0#u32 then do
      let i2 ← lift (flags &&& 3#u32)
      if i2 = 1#u32 then
        match kind with
        | 2#uscalar => ok true
        | 4#uscalar => ok true
        | 5#uscalar => ok true
        | _ => ok false
      else ok false
    else ok false : Result Bool) =
    ok (flags.val.testBit 4 && flags.val &&& 3 == 1 && (raw kind == 2 || raw kind == 4 || raw kind == 5)) := by
  have low1 := low_is flags 1#u32
  rw [show (1#u32 : Std.U32).val = 1 from rfl] at low1
  rw [bne,bit_test flags (m := 16#u32) 4 rfl,Bool.not_not]
  simp only [lift,bind_ok]
  cases flags.val.testBit 4 with
  | false => simp
  | true =>
    by_cases one : flags &&& 3#u32 = 1#u32
    · have one' := low1.mp one
      rw [ite_eq_left rfl,ite_eq_left one,needs_ok kind,one']
      rfl
    · have one' : ¬ flags.val &&& 3 = 1 := fun h => one (low1.mpr h)
      simp [one,one']

theorem symbol_reads {t : symbols.Tables} {count : Nat} (spread : Spread t count) {found : List (SymbolKind × Nat)} {marks : Slice Bool}
    (m : Marks t found marks) (r : Reader) :
    Does r (WasmLink.Parse.symbol (plain t) found) (Good t found) Fails (symbols.symbol r t marks) := by
  unfold symbols.symbol WasmLink.Parse.symbol
  takes (byte_reads r) with kind r1 k same1 is
  subst is
  takes (u32_reads r1) with flags r2 f same2 fs
  simp only [Same] at fs
  subst fs
  have three : (3#u32 : Std.U32).val = 3 := rfl
  have low := low_is flags 3#u32
  rw [three] at low
  have is1 : (raw kind == 1) = decide (kind = 1#u8) := raw_eq kind 1#u8
  have allowed : (if flags &&& 3#u32 != 3#u32 then do
          let i1 ← lift (flags &&& 512#u32)
          let b1 : Bool ← if i1 = 0#u32 then ok true else ok (kind = 1#u8)
          ok (r2,b1)
        else if kind = 1#u8 then do
          let i1 ← lift (flags &&& 16#u32)
          if i1 = 0#u32 then do
            let i2 ← lift (flags &&& 512#u32)
            let b1 : Bool ← if i2 = 0#u32 then ok true else ok (kind = 1#u8)
            ok (r2,b1)
          else ok (r2,false)
        else ok (r2,false) : Result (Reader × Bool)) =
      ok (r2,(flags.val &&& 3 != 3 || raw kind == 1 && !flags.val.testBit 4) && (!flags.val.testBit 9 || raw kind == 1)) := by
    simp only [lift,bind_ok,bit_clear flags (m := 16#u32) 4 rfl,bit_clear flags (m := 512#u32) 9 rfl,is1]
    by_cases l : flags &&& 3#u32 = 3#u32
    · have l' := low.mp l
      by_cases k : kind = 1#u8 <;> cases flags.val.testBit 4 <;> cases flags.val.testBit 9 <;> simp [l,l',k]
    · have l' : ¬ flags.val &&& 3 = 3 := fun h => l (low.mpr h)
      by_cases k : kind = 1#u8 <;> cases flags.val.testBit 9 <;> simp [l,l',k]
  have apart : (if kind != 1#u8 then ok true else do
          let i1 ← lift (flags &&& 768#u32)
          ok (i1 != 768#u32) : Result Bool) = ok (!(raw kind == 1 && flags.val.testBit 8 && flags.val.testBit 9)) := by
    have both := both_set flags
    simp only [lift,bind_ok,is1]
    by_cases k : kind = 1#u8
    · by_cases c : flags &&& 768#u32 = 768#u32
      · have := both.mp c
        simp only [Bool.and_eq_true] at this
        simp [k,c,this]
      · have : (flags.val.testBit 8 && flags.val.testBit 9) = false := by
          cases h : (flags.val.testBit 8 && flags.val.testBit 9)
          · rfl
          · exact absurd (both.mpr h) c
        simp only [k,bne_self_eq_false,Bool.false_eq_true,ite_false,decide_true,Bool.true_and,this]
        simp [c]
    · simp [k]
  have low2 := low_is flags 2#u32
  rw [show (2#u32 : Std.U32).val = 2 from rfl] at low2
  have set : (flags &&& 16#u32 != 0#u32) = flags.val.testBit 4 := by
    rw [bne,bit_test flags (m := 16#u32) 4 rfl,Bool.not_not]
  have local_ : (if flags &&& 16#u32 != 0#u32 then do
          let i2 ← lift (flags &&& 3#u32)
          ok (i2 = 2#u32)
        else ok false : Result Bool) = ok (flags.val.testBit 4 && flags.val &&& 3 == 2) := by
    rw [set]
    simp only [lift,bind_ok,low2]
    cases flags.val.testBit 4 <;> simp <;> rfl
  refine Does.as ?_ (Straight.pass rfl _)
  refine Does.as ?_ (Straight.pass allowed _)
  generalize ((flags.val &&& 3 != 3 || raw kind == 1 && !flags.val.testBit 4) && (!flags.val.testBit 9 || raw kind == 1)) = first
  refine Does.check (fun yes => ?_) (fun no => ?_)
  case refine_2 => subst no; exact ⟨_,(Straight.pass (not_ok _) _).trans (quit rfl),_,_,rfl⟩
  subst yes
  refine Does.as ?_ (Straight.pass (not_ok _) _)
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  refine Does.as ?_ (Straight.pass apart _)
  generalize (raw kind == 1 && flags.val.testBit 8 && flags.val.testBit 9) = second
  refine Does.check (fun yes => ?_) (fun no => ?_)
  case refine_2 => rw [no]; exact ⟨_,(Straight.pass (not_ok _) _).trans (quit rfl),_,_,rfl⟩
  rw [yes]
  refine Does.as ?_ (Straight.pass (not_ok _) _)
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  refine Does.then (body_reads spread m kind flags r2) ?_ ?_
  case refine_2 =>
    rintro _ ⟨e,⟨r3,marks'⟩,rfl⟩
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩
  rintro _ r3 w same3 ⟨s,marks',rfl,good⟩
  refine Does.as ?_ ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass local_ _)))
  refine Does.check (fun yes => ?_) (fun no => ?_)
  case refine_2 =>
    have no : (flags.val.testBit 4 && flags.val &&& 3 == 2) = true := (Bool.not_eq_false' _).mp no
    rw [no]; exact ⟨_,(Straight.pass (not_ok _) _).trans (quit rfl),_,_,rfl⟩
  have yes : (flags.val.testBit 4 && flags.val &&& 3 == 2) = false := (Bool.not_eq_true' _).mp yes
  rw [yes]
  refine Does.as ?_ ((Straight.pass (not_ok _) _).trans ((ite_eq_right (by decide)).trans (Straight.pass (weak_ok kind flags) _)))
  refine Does.check (fun yes => ?_) (fun no => ?_)
  case refine_2 =>
    have no : (flags.val.testBit 4 && flags.val &&& 3 == 1 && (raw kind == 2 || raw kind == 4 || raw kind == 5)) = true := (Bool.not_eq_false' _).mp no
    rw [no]; exact ⟨_,(Straight.pass (not_ok _) _).trans (quit rfl),_,_,rfl⟩
  have yes : (flags.val.testBit 4 && flags.val &&& 3 == 1 && (raw kind == 2 || raw kind == 4 || raw kind == 5)) = false := (Bool.not_eq_true' _).mp yes
  rw [yes]
  refine Does.as ?_ ((Straight.pass (not_ok _) _).trans (ite_eq_right (by decide)))
  exact Does.pure ⟨s,marks',rfl,good⟩

/-! ## The table -/

/-- Where the symbols are that fix the module or field of their import. -/
def constrained (xs : List Read) : List Nat := (xs.zipIdx.filter (·.1.constrained)).map (·.2)

/-- The whole result. -/
structure Table (y : symbols.Symbols) (xs : List Read) : Prop where
  rows : List.Forall₂ (fun s x => Rowed s x.row) y.rows.val xs
  constraints : y.import_constraints.val.map (·.val) = constrained xs
  tables : y.tables.val = xs.countP (·.row.kind = .table)

theorem constrained_snoc (xs : List Read) (x : Read) : constrained (xs ++ [x]) = constrained xs ++ if x.constrained then [xs.length] else [] := by
  cases h : x.constrained <;> simp [constrained,List.zipIdx_append,h]

theorem next_none (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) ∧ j.val = lo.val + 1 := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  refine ⟨UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt),?_,rfl⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]

/-- The state of the loop after the symbols `found`. -/
structure Midway (t : symbols.Tables) (found : List Read) (y : symbols.Symbols) (marks : alloc.vec.Vec Bool) : Prop where
  table : Table y found
  marks : Marks t (found.filterMap (·.named)) marks.slice

abbrev State := core.ops.range.Range Std.Usize × Slice Std.U8 × Std.Usize × alloc.vec.Vec Symbol × alloc.vec.Vec Std.Usize × Std.Usize ×
  alloc.vec.Vec Bool

def body (t : symbols.Tables) : State → Result (ControlFlow State (Answer symbols.Symbols × Reader)) :=
  fun (iter,s,i,rows,constraints,tables,marks) =>
    symbols.read_table_loop.body t.functions.imports t.functions.defined t.functions.base t.globals.imports t.globals.defined t.globals.base
      t.tags.imports t.tags.defined t.tags.base t.tables.imports t.tables.defined t.tables.base t.segments t.memory64 t.sections iter s i rows
      constraints tables marks

/-- One turn of the loop. -/
theorem turn_reads {t : symbols.Tables} {count : Nat} (spread : Spread t count) {found : List Read} {lo hi : Std.Usize} (lt : lo.val < hi.val)
    {y : symbols.Symbols} {marks : alloc.vec.Vec Bool} (m : Midway t found y marks) (at_ : found.length = lo.val) (r : Reader) :
    Does r (WasmLink.Parse.symbol (plain t) (found.filterMap (·.named)))
      (fun x r' w => ∃ j y' marks', x = ControlFlow.cont (⟨j,hi⟩,r'.bytes,r'.pos,y'.rows,y'.import_constraints,y'.tables,marks') ∧
        j.val = lo.val + 1 ∧ Midway t (found ++ [w]) y' marks')
      (fun x => ∃ e s, x = ControlFlow.done (.Err e,s))
      (body t (⟨lo,hi⟩,r.bytes,r.pos,y.rows,y.import_constraints,y.tables,marks)) := by
  obtain ⟨j,next,jv⟩ := next_some lo hi lt
  have rows : y.rows.val.length = lo.val := by rw [m.table.rows.length_eq,at_]
  have top := hi.hBounds
  have most : found.length < Std.Usize.max := by scalar_tac
  unfold body symbols.read_table_loop.body
  refine Does.as ?_ (Straight.pass next _)
  refine Does.as ?_ (Straight.pass rfl _)
  refine Does.map (symbol_reads spread m.marks r) ?_ ?_
  case refine_2 =>
    rintro _ ⟨e,⟨r',marks'⟩,rfl⟩
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩
  rintro _ r' w same ⟨s,marks',rfl,rowed,marked⟩
  have fine : y.import_constraints.val.length < Std.Usize.max := by
    have := congrArg List.length m.table.constraints
    have short : (constrained found).length ≤ found.length := by
      simp only [constrained,List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    simp at this; omega
  have len : (alloc.vec.Vec.len y.rows).val = found.length := by simp [rows,at_]
  obtain ⟨cs,push1,cv⟩ : ∃ cs, (if w.constrained = true then alloc.vec.Vec.push y.import_constraints (alloc.vec.Vec.len y.rows) else ok y.import_constraints) = ok cs ∧
      cs.val.map (·.val) = constrained (found ++ [w]) := by
    rw [constrained_snoc,← m.table.constraints]
    cases w.constrained with
    | true =>
      obtain ⟨cs,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec y.import_constraints (alloc.vec.Vec.len y.rows) fine)
      exact ⟨cs,run,by rw [is]; simp [len]⟩
    | false => exact ⟨_,rfl,by simp⟩
  have few : y.tables.val ≤ found.length := by rw [m.table.tables]; exact List.countP_le_length
  have kind : (s.kind = 5#u8) ↔ w.row.kind = .table := by
    rw [rowed.kind]; cases w.row.kind <;> decide
  obtain ⟨n,add,add',nv⟩ : ∃ n, (if s.kind = 5#u8 then y.tables + 1#usize else ok y.tables) = ok n ∧
      (if s.kind = 5#u8 then ok (Std.Usize.wrapping_add y.tables 1#usize) else ok y.tables) = ok n ∧ n.val = (found ++ [w]).countP (·.row.kind = .table) := by
    rw [List.countP_append,← m.table.tables]
    by_cases k : s.kind = 5#u8
    · obtain ⟨n,run,wrun,is⟩ := Straight.plusSize y.tables 1#usize (by change _ + 1 ≤ _; omega)
      refine ⟨n,(ite_eq_left k).trans run,(ite_eq_left k).trans (congrArg ok wrun),?_⟩
      rw [is]; simp [kind.mp k]
    · refine ⟨_,ite_eq_right k,ite_eq_right k,?_⟩
      have : ¬ w.row.kind = .table := fun h => k (kind.mpr h)
      simp [this]
  obtain ⟨rs,push2,rv⟩ := Straight.result (alloc.vec.Vec.push_spec y.rows s (by omega))
  refine ⟨_,?_,j,⟨rs,cs,n⟩,{ slice := marks' },rfl,jv,⟨⟨?_,cv,nv⟩,?_⟩⟩
  · have both : (if w.constrained = true then do
          let c ← alloc.vec.Vec.push y.import_constraints (alloc.vec.Vec.len y.rows)
          ok (c,({ slice := marks' } : alloc.vec.Vec Bool))
        else ok (y.import_constraints,{ slice := marks' })) = ok (cs,({ slice := marks' } : alloc.vec.Vec Bool)) := by
      cases c : w.constrained with
      | true => rw [c] at push1; exact Straight.pass push1 _
      | false => rw [c] at push1; exact congrArg (fun x => ok (x,_)) (by simpa using push1)
    first
      | exact (Straight.pass rfl _).trans ((Straight.pass both _).trans ((Straight.pass add _).trans ((Straight.pass push2 _).trans rfl)))
      | exact (Straight.pass rfl _).trans ((Straight.pass both _).trans ((Straight.pass add' _).trans ((Straight.pass push2 _).trans rfl)))
  · simp only [rv]
    exact List.rel_append m.table.rows (.cons rowed .nil)
  · have : [w].filterMap (·.named) = w.named.toList := by cases h : w.named <;> simp [h]
    rw [List.filterMap_append,this]
    exact marked

theorem loop_reads {t : symbols.Tables} {count : Nat} (spread : Spread t count) (n : Nat) {found : List Read} {lo hi : Std.Usize}
    (left : lo.val + n = hi.val) {y : symbols.Symbols} {marks : alloc.vec.Vec Bool} (m : Midway t found y marks) (at_ : found.length = lo.val)
    (r : Reader) : Reads r (WasmLink.Parse.symbols (plain t) n found) Table
      (loop (body t) (⟨lo,hi⟩,r.bytes,r.pos,y.rows,y.import_constraints,y.tables,marks)) := by
  induction n generalizing found lo y marks r with
  | zero =>
    rw [loop.eq_def]
    have run : body t (⟨lo,hi⟩,r.bytes,r.pos,y.rows,y.import_constraints,y.tables,marks) = ok (.done (.Ok y,r)) := by
      unfold body symbols.read_table_loop.body
      exact Straight.pass (next_none lo hi (by omega)) _
    refine Does.as ?_ (Straight.pass run _)
    exact Does.pure ⟨y,rfl,m.table⟩
  | succ n ih =>
    rw [loop.eq_def]
    refine Does.then (turn_reads spread (by omega) m at_ r) ?_ ?_
    · rintro _ r' w same ⟨j,y',marks',rfl,jv,m'⟩
      exact ih (by omega) m' (by simp [at_,jv]) r'
    · rintro _ ⟨e,s,rfl⟩
      exact ⟨_,rfl,_,_,rfl⟩

theorem u32_end {b : ByteArray} {p n q : Nat} (h : CoreLink.Codec.u32.get b p = .ok (n,q)) : q ≤ b.size := by
  obtain ⟨_,k,pos,_,rfl,_,spelled⟩ := (CoreLink.getUnsigned_iff 32 (by decide) b p n q).1 h
  have : ∀ (cs : List UInt8) (p : Nat), cs ≠ [] → CoreLink.Spelled b p cs → p + cs.length ≤ b.size := by
    intro cs
    induction cs with
    | nil => intro _ h; exact absurd rfl h
    | cons c cs ih =>
      rintro p - ⟨⟨lt,_⟩,rest⟩
      cases cs with
      | nil => simpa using lt
      | cons d ds => have := ih (p + 1) (by simp) rest; simp at this ⊢; omega
  have := this _ p (by intro e; have := congrArg List.length e; simp at this; omega) spelled
  simpa using this

/-- **Bald reads a symbol table as `Parse.table` does**, and refuses what that refuses. -/
theorem table_reads {t : symbols.Tables} {count : Std.Usize} (spread : Spread t count.val) (r : Reader) :
    Reads r (WasmLink.Parse.table (plain t)) Table (symbols.read_table r t count) := by
  unfold symbols.read_table WasmLink.Parse.table
  refine Does.then (u32_reads r).read ?_ ?_
  case refine_2 =>
    rintro _ ⟨e,s,rfl⟩
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩
  rintro _ r1 n same ⟨⟨v,rfl,is⟩,read⟩
  simp only [Same] at is
  subst is
  have stop : r1.pos.val ≤ (Slice.len r1.bytes).val := by
    have := u32_end read
    rw [size_input,← same] at this
    simpa using this
  obtain ⟨a,sub,wsub,-⟩ := Straight.minusSize _ _ stop
  obtain ⟨b,div,-⟩ : ∃ b, a / 3#usize = ok b ∧ True := by
    obtain ⟨b,run,-⟩ := UScalar.div_spec a (y := 3#usize) (by decide)
    exact ⟨b,run,trivial⟩
  obtain ⟨marks,fill,mv,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool false count rfl)
  refine Does.as ?_ ((Straight.pass rfl _).trans (Straight.pass rfl _))
  first
    | refine Does.as ?_ (Straight.pass sub _)
    | refine Does.as ?_ (Straight.pass (congrArg ok wsub) _)
  refine Does.as ?_ ((Straight.pass div _).trans ((Straight.pass rfl _).trans (Straight.pass fill _)))
  have empty : Midway t [] ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize⟩ marks := by
    refine ⟨⟨by simp,by simp [constrained],by simp⟩,?_⟩
    intro k i lt
    have := spread.within k
    change marks.val[_]? = _
    rw [mv,List.getElem?_replicate]
    simp; omega
  exact loop_reads spread v.val (lo := 0#usize) (hi := UScalar.cast .Usize v) (by rw [index_val]; simp) empty rfl r1

/-! ## What the two linkers hold -/

/-- A symbol of Bald's and one of the Lean linker's say the same. `n` is the file's module as the Lean linker numbers it. -/
structure Holds (n : WasmLink.Numbered) (s : Symbol) (x : WasmLink.Symbol) : Prop where
  kind : s.kind = code x.kind
  flags : s.flags.val = x.flags
  /-- Bald gives section symbols no name. -/
  called : x.kind ≠ .section_ → named s.name = x.name
  undefined : s.flags.val.testBit 4 = true ↔ x.definition = .undefined
  /-- The import of an undefined symbol is the one that Bald counts to in the index space of its kind. -/
  import_ : ∀ i, x.import_ = some i ↔ x.definition = .undefined ∧
    ∃ space, x.kind.space = some space ∧ (WasmLink.importsIn n.module space)[s.index.val]? = some i
  definition : match x.definition with
    | .undefined => True
    | .index i => s.index.val = i
    | .data segment offset size => s.index.val = segment ∧ s.offset.val = offset ∧ s.size.val = size ∧ s.flags.val.testBit 9 = false
    | .absolute address size => s.offset.val = address ∧ s.size.val = size ∧ s.flags.val.testBit 9 = true
    | .custom i => n.customs[s.index.val]? = some (some i)
  bound : WasmLink.Parse.Bound x.kind x.flags

theorem Rowed.holds {n : WasmLink.Numbered} {s : Symbol} {r : Row} {x : WasmLink.Symbol} (h : Rowed s r) (k : WasmLink.Parse.Shows n r x) (bound : WasmLink.Parse.Bound r.kind r.flags) :
    Holds n s x := by
  refine ⟨h.kind.trans (by rw [k.kind]),h.flags.trans k.flags,fun e => h.called.trans (k.name e),by rw [h.flags]; exact k.undefined,?_,?_,k.kind ▸ k.flags ▸ bound⟩
  · intro i
    rw [k.import_ i,h.index,← k.kind]; rfl
  · have := k.definition
    rw [h.index,h.offset,h.size,h.flags]
    exact this

/-- **The symbol table.** If Bald and the Lean linker accept the same symbol table, they hold the same symbols in the same order and end
at the same place. `spread` is how `read` counts imports, and `fits` says that the rest of the file is the same for both. -/
theorem symbols_held {t : symbols.Tables} {count : Std.Usize} (spread : Spread t count.val) {n : WasmLink.Numbered}
    (fits : WasmLink.Parse.Fits (plain t) n) {r r' : Reader} {y : symbols.Symbols} (run : symbols.read_table r t count = ok (.Ok y,r'))
    {ss : Array WasmLink.Symbol} {q : Nat} (reads : WasmLink.vec (WasmLink.symbolEntry n) (input r) r.pos.val = .ok (ss,q)) :
    q = r'.pos.val ∧ List.Forall₂ (Holds n) y.rows.val ss.toList := by
  obtain ⟨x,run',h⟩ := table_reads spread r
  have same : (.Ok y,r') = x := by simpa using run.symm.trans run'
  subst same
  rcases h with ⟨r2,xs,_,plain_,v,e,table⟩ | ⟨_,_,_,e⟩
  · cases e
    obtain ⟨rfl,len,rows⟩ := WasmLink.Parse.symbols_agree fits plain_ reads
    refine ⟨rfl,List.forall₂_iff_get.mpr ⟨by rw [table.rows.length_eq,len],fun i a b => ?_⟩⟩
    have a' : i < xs.length := table.rows.length_eq ▸ a
    obtain ⟨shows_,bound⟩ := rows i _ _ (List.getElem?_eq_getElem a') (List.getElem?_eq_getElem b)
    exact ((List.forall₂_iff_get.mp table.rows).2 i a a').holds shows_ bound
  · cases e

#print axioms table_reads
#print axioms symbols_held
end WasmParse
