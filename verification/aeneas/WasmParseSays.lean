import WasmParseWhole
import WasmLinkSays

/-! What Bald's object says, in plain Lean. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open WasmLink (Fixup ObjectFile SymbolKind)
open WasmLink.Plain (Says Agree SaysSymbol SaysPart)
namespace WasmParse
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

/-! ## Reading Bald's records -/

def kindOf (k : Std.U8) : SymbolKind :=
  match k.val with | 0 => .func | 1 => .data | 2 => .global | 3 => .section_ | 4 => .tag | _ => .table

theorem kindOf_code (k : SymbolKind) : kindOf (code k) = k := by cases k <;> rfl

def fixup (r : Reloc) : Fixup :=
  { offset := r.offset.val, kind := r.kind.val, target := if r.kind = 6#u8 then .type r.index.val else .symbol r.index.val, addend := r.addend.val }

theorem fixup_is {r : Reloc} {f : Fixup} (h : Is r f) : fixup r = f := by
  obtain ⟨a,b,c,d⟩ := h
  unfold fixup
  rw [a,b,← c,d]

/-- The chunk and those of the records that are its own. -/
def plainChunk (rel : Relocations) (c : Part) : WasmLink.Plain.Chunk where
  bytes := bytes c.bytes.val
  fixups := (((listed rel).drop c.relocs.start.val).take (c.relocs.end.val - c.relocs.start.val)).map fixup
  align := UScalar.val (ty := .U8) c.alignment_and_flags % 128
  tabled := (UScalar.val (ty := .U8) c.alignment_and_flags).testBit 7
  retain := c.retain
  threadLocal := c.tls
  grouped := c.grouped
  discarded := c.discarded

def plainSymbol (s : Symbol) : WasmLink.Plain.Symbol :=
  { kind := kindOf s.kind, flags := s.flags.val, index := s.index.val, offset := s.offset.val, size := s.size.val, «name» := named s.name }

def plainImport (item : Std.U32 → WasmLink.External) (i : Import) : WasmLink.Import := { module := named i.module, «name» := named i.name, item := item i.ty }

def plainPart (e : Member) : WasmLink.Part :=
  match e.1 with | .Function => .func e.2.val | .Custom => .custom e.2.val | _ => .data e.2.val

def said (o : Object) : WasmLink.Plain.Object where
  functionImports := o.imports.val.map (plainImport fun t => .func t.val)
  globalImports := o.globals.val.map (plainImport fun t => .global (WasmValues.global t))
  tagImports := o.tag_imports.val.map (plainImport fun t => .tag t.val)
  tableImports := o.tables.val.map fun i => (named i.module,named i.name)
  tables := o.table_types.val.map fun t => ⟨WasmValues.value t.element,t.minimum.val,t.maximum.map (·.val),t.wide⟩
  functions := o.functions.val.map (·.val)
  tags := o.tags.val.map (·.val)
  globalTypes := o.global_types.val.map WasmValues.global
  code := o.code.val.map (plainChunk o.relocations)
  data := o.data.val.map (plainChunk o.relocations)
  globals := o.defined_globals.val.map (plainChunk o.relocations)
  names := o.data_names.val.map named
  strings := o.data_strings.val
  passive := o.data_passive.val
  symbols := o.symbols.val.map plainSymbol
  comdats := o.comdats.val.map fun c => (named c.name,c.entries.val.map plainPart)
  constructors := o.constructors.val.map fun c => (c.1.val,c.2.val)
  custom := o.custom.val.map fun c => (CoreLink.named c.name,c.section.val,plainChunk o.relocations c.chunk)

/-! ## Lists -/

theorem map_same {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (h : ∀ a b, R a b → f a = g b) {l : List α} {l' : List β}
    (all_ : List.Forall₂ R l l') : l.map f = l'.map g := by
  induction all_ with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons,List.map_cons,h _ _ one,ih]

theorem agree_of {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {l : List α} {l' : List β} (all_ : List.Forall₂ R l l') : Agree S l l' :=
  ⟨all_.length_eq,fun i a b ha hb => by
    obtain ⟨la,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨lb,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact h _ _ (List.forall₂_iff_get.mp all_ |>.2 i la lb)⟩

theorem agree_map {α β γ : Type} {R : α → β → Prop} {S : γ → β → Prop} {f : α → γ} (h : ∀ a b, R a b → S (f a) b) {l : List α} {l' : List β}
    (all_ : List.Forall₂ R l l') : Agree S (l.map f) l' :=
  agree_of (fun _ _ x => x) (List.forall₂_map_left_iff.mpr (all_.imp h))

/-! ## The numbers of custom sections -/

theorem rows_have {parts : List WasmLink.Tables.Part} : ∀ {n j : Nat} {p : WasmLink.Tables.Part} {c : WasmLink.Custom}, parts[j]? = some p → p.1 = 0 →
    WasmLink.Tables.customSection.get p.2 = .ok c → ∃ i : Nat, (rows n parts)[i]? = some (n+j,c) := by
  induction parts with
  | nil => intro n j p c h; simp at h
  | cons q parts ih =>
    intro n j p c h zero read
    cases j with
    | zero =>
      cases (by simpa using h : q = p)
      exact ⟨0,by simp [rows,zero,read]⟩
    | succ j =>
      obtain ⟨i,at_⟩ := ih (n := n+1) (by simpa using h) zero read
      rw [show n+1+j = n+(j+1) by omega] at at_
      unfold rows
      split
      · exact ⟨i+1,by simpa using at_⟩
      · exact ⟨i,at_⟩

/-- The numbers of the custom sections among all sections. -/
def numbersOf (ss : _root_.Array WasmLink.Section) : List Nat := (rows 0 (ss.toList.map fun s => (s.id,s.contents))).map (·.1)

theorem numbers_iff {b : ByteArray} {m : WasmLink.Module} {ss : _root_.Array WasmLink.Section} {N : Nat} (laid : Laidout b m ss N) (t i : Nat) :
    (WasmLink.number m ss).customs[t]? = some (some i) ↔ (numbersOf ss)[i]? = some t := by
  constructor
  · intro h
    have h' := h
    rw [← _root_.Array.getElem?_toList,WasmLink.Parse.number_customs] at h'
    obtain ⟨-,s,there,zero⟩ := WasmLink.Parse.counted_at h'
    rw [_root_.Array.getElem?_toList] at there
    obtain ⟨c,read⟩ := laid.each_ s (_root_.Array.mem_of_getElem? there) zero
    obtain ⟨j,at_⟩ := rows_have (n := 0) (parts := ss.toList.map fun s => (s.id,s.contents)) (j := t) (p := (s.id,s.contents))
      (by rw [List.getElem?_map,_root_.Array.getElem?_toList,there]; rfl) zero read
    rw [Nat.zero_add] at at_
    have := laid.numbers j t c at_
    cases (h.symm.trans this)
    unfold numbersOf
    rw [List.getElem?_map,at_]; rfl
  · intro h
    unfold numbersOf at h
    rw [List.getElem?_map] at h
    cases at_ : (rows 0 (ss.toList.map fun s => (s.id,s.contents)))[i]? with
    | none => rw [at_] at h; cases h
    | some x =>
      rw [at_] at h
      cases h
      exact laid.numbers i x.1 x.2 at_

/-! ## Chunks -/

theorem flagged_meta (yes : Bool) (c : Part) : ∃ a, flagged yes c = { c with alignment_and_flags := a } ∧
    (UScalar.val (ty := .U8) c.alignment_and_flags < 128 → UScalar.val (ty := .U8) a % 128 = UScalar.val (ty := .U8) c.alignment_and_flags ∧
      (UScalar.val (ty := .U8) a).testBit 7 = yes) := by
  cases yes with
  | false =>
    refine ⟨_,rfl,fun small => ⟨Nat.mod_eq_of_lt small,Nat.testBit_lt_two_pow small⟩⟩
  | true =>
    refine ⟨_,rfl,fun small => ?_⟩
    have e : UScalar.val (ty := .U8) (c.alignment_and_flags ||| 128#u8) = UScalar.val (ty := .U8) c.alignment_and_flags ||| 128 := by simp
    rw [e]
    generalize UScalar.val (ty := .U8) c.alignment_and_flags = n at small
    interval_cases n <;> decide

/-- The chunk `c` with the relocations `fs`. -/
def withFixups (c : Part) (fs : List Fixup) : WasmLink.Plain.Chunk where
  bytes := bytes c.bytes.val
  fixups := fs
  align := UScalar.val (ty := .U8) c.alignment_and_flags
  tabled := fs.any (WasmLink.Plain.tabled ·.kind)
  retain := c.retain
  threadLocal := c.tls
  grouped := c.grouped
  discarded := c.discarded

theorem chunk_said {rel : Relocations} {fs : List Fixup} {c c' : Part} (h : Holding rel fs c c') (small : UScalar.val (ty := .U8) c.alignment_and_flags < 128) :
    plainChunk rel c' = withFixups c fs := by
  obtain ⟨⟨s,e⟩,-,records⟩ := h
  have list : (((listed rel).drop c'.relocs.start.val).take (c'.relocs.end.val - c'.relocs.start.val)).map fixup = fs := by
    have := map_same (f := fixup) (g := id) (fun _ _ => fixup_is) records
    simpa using this
  unfold plainChunk withFixups
  rw [list,e]
  obtain ⟨a,fe,bits⟩ := flagged_meta (fs.any (tabled ·.kind)) c
  rw [fe]
  obtain ⟨b1,b2⟩ := bits small
  simp only [b1,b2]; rfl

/-- A chunk that has no relocations. -/
theorem fresh_said {rel : Relocations} {c : Part} {at_ : Nat} {w : ByteArray} (h : Fresh c at_ w) : plainChunk rel c = { bytes := w, fixups := [] } := by
  obtain ⟨e,-,b⟩ := h
  rw [e]
  unfold plainChunk
  simp only [b]
  simp

/-! ## Symbols -/

theorem symbol_said {n : WasmLink.Numbered} {file : ObjectFile} {numbers : List Nat} (module_ : n.module = file.module)
    (customs : ∀ t i : Nat, n.customs[t]? = some (some i) ↔ numbers[i]? = some t) {data : Slice Part} {segments : _root_.Array WasmLink.Segment}
    (threads : ∀ (k : Nat), (∃ c, data.val[k]? = some c ∧ c.tls = true) ↔ (segments[k]?).any (·.threadLocal) = true)
    {s s' : Symbol} {x : WasmLink.Symbol} (small : x.flags &&& 3 ≠ 3) {imported : WasmLink.Space → Nat} (good : WasmLink.symbolOk n.module imported x = true)
    (h : Holds n s x) (mark : Marked256 data s s') : SaysSymbol file numbers (plainSymbol s') (x.marked segments) := by
  have on : OnThread data s ↔ ∃ k a b, x.definition = .data k a b ∧ (segments[k]?).any (·.threadLocal) = true := by
    have shape := h.definition
    constructor
    · rintro ⟨kind,u4,u9,-,c⟩
      have kind : x.kind = .data := by
        have := h.kind.symm.trans kind
        cases k : x.kind <;> rw [k] at this <;> exact absurd this (by decide)
      cases d : x.definition with
      | undefined => have := h.undefined.mpr d; rw [u4] at this; cases this
      | index i => rw [WasmLink.symbolOk,d,kind] at good; simp [WasmLink.SymbolKind.space] at good
      | custom i => rw [WasmLink.symbolOk,d,kind] at good; simp at good
      | absolute a b => rw [d] at shape; have := shape.2.2; rw [u9] at this; cases this
      | data k a b =>
        rw [d] at shape
        obtain ⟨rfl,-⟩ := shape
        exact ⟨_,a,b,rfl,(threads _).mp c⟩
    · rintro ⟨k,a,b,d,c⟩
      rw [d] at shape
      obtain ⟨rfl,-,-,u9⟩ := shape
      have kind : x.kind = .data := by
        rw [WasmLink.symbolOk,d] at good
        simp only [Bool.and_eq_true,beq_iff_eq] at good
        exact good.1.2
      refine ⟨by rw [h.kind,kind]; rfl,?_,u9,by rw [h.flags]; exact small,(threads _).mpr c⟩
      cases u4 : s.flags.val.testBit 4 with
      | false => rfl
      | true => have := h.undefined.mp u4; rw [d] at this; cases this
  obtain ⟨k1,k2,k3,k4,-⟩ := WasmLink.Symbol.marked_same segments x
  -- All but the flags is as before.
  have rest : s'.kind = s.kind ∧ s'.name = s.name ∧ s'.index = s.index ∧ s'.offset = s.offset ∧ s'.size = s.size ∧
      s'.flags.val.testBit 4 = s.flags.val.testBit 4 ∧ s'.flags.val.testBit 9 = s.flags.val.testBit 9 ∧ s'.flags.val = (x.marked segments).flags := by
    rcases mark with ⟨rfl,yes⟩ | ⟨rfl,no⟩
    · obtain ⟨k,a,b,d,c⟩ := on.mp yes
      have v : (s.flags ||| 256#u32).val = s.flags.val ||| 256 := by simp
      refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
      · dsimp only; rw [v,Nat.testBit_or,show Nat.testBit 256 4 = false by decide,Bool.or_false]
      · dsimp only; rw [v,Nat.testBit_or,show Nat.testBit 256 9 = false by decide,Bool.or_false]
      · unfold WasmLink.Symbol.marked
        rw [d]
        dsimp only
        rw [ite_eq_left c,v,h.flags]
    · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      rw [h.flags]
      unfold WasmLink.Symbol.marked
      split
      · rename_i k a b d
        rw [ite_eq_right fun c => no (on.mpr ⟨k,a,b,d,c⟩)]
      · rfl
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := rest
  refine ⟨?_,r8,?_,?_,?_,?_⟩
  · change kindOf s'.kind = _; rw [r1,h.kind,kindOf_code,k1]
  · intro no; change named s'.name = _; rw [r2,k2]; exact h.called (k1 ▸ no)
  · change s'.flags.val.testBit 4 = true ↔ _; rw [r6,k3]; exact h.undefined
  · intro i; change _ ↔ _ ∧ ∃ space, _ ∧ (WasmLink.importsIn file.module space)[s'.index.val]? = _
    rw [k4,k3,k1,r3,← module_]; exact h.import_ i
  · have := h.definition
    rw [k3]
    unfold plainSymbol
    cases d : x.definition with
    | undefined => trivial
    | index i => rw [d] at this; dsimp only; rw [r3]; exact this
    | data k a b => rw [d] at this; dsimp only; rw [r3,r4,r5,r7]; exact this
    | absolute a b => rw [d] at this; dsimp only; rw [r4,r5,r7]; exact this
    | custom i => rw [d] at this; dsimp only; rw [r3]; exact (customs _ _).mp this

/-! ## Lists of chunks -/

theorem chunks_said {γ : Type} {T : γ → _root_.Array Fixup → WasmLink.Plain.Chunk} {rel : Relocations} {cs : List Part} {ws : List γ}
    (one : List.Forall₂ (fun c w => UScalar.val (ty := .U8) c.alignment_and_flags < 128 ∧ ∀ fs, withFixups c fs.toList = T w fs) cs ws) :
    ∀ {fs : List (_root_.Array Fixup)} {cs' : List Part}, List.Forall₂ (fun (c : Part × _root_.Array Fixup) c' => Holding rel c.2.toList c.1 c') (cs.zip fs) cs' →
      cs'.map (plainChunk rel) = (ws.zip fs).map fun x => T x.1 x.2 := by
  induction one with
  | nil => intro fs cs' h; rw [List.zip_nil_left] at h; cases h; rfl
  | cons c _ ih =>
    intro fs cs' h
    cases fs with
    | nil => rw [List.zip_nil_right] at h; cases h; rfl
    | cons f fs =>
      rw [List.zip_cons_cons] at h
      cases h with | cons one rest =>
      rw [List.zip_cons_cons,List.map_cons,List.map_cons,ih rest,chunk_said one c.1,c.2]

theorem fresh_filled {c : Part} {at_ : Nat} {w : ByteArray} (h : Fresh c at_ w) : UScalar.val (ty := .U8) c.alignment_and_flags < 128 ∧
    ∀ fs : _root_.Array Fixup, withFixups c fs.toList = WasmLink.Plain.chunk w fs := by
  obtain ⟨e,-,b⟩ := h
  rw [e]
  refine ⟨show UScalar.val 0#u8 < 128 by decide,fun fs => ?_⟩
  unfold withFixups WasmLink.Plain.chunk
  simp only [b,_root_.Array.any_toList]
  rfl

theorem plain_segment (d : WasmLink.Data) (fs : _root_.Array Fixup) :
    WasmLink.Plain.segment d ({ «name» := "", align := 0, flags := 0 } : WasmLink.Segment).marked fs = WasmLink.Plain.chunk d.bytes fs := by
  obtain ⟨-,a,-,r,t⟩ := WasmLink.Plain.marked_segment { «name» := "", align := 0, flags := 0 }
  unfold WasmLink.Plain.segment
  rw [a,r,t]
  rfl

/-- Bald takes the segments for thread-local that the Lean linker does. -/
theorem thread_said {s : Str} {w : WasmLink.Segment} (called : named s = w.name) : (w.flags.testBit 1 || threadName s) = w.threadLocal := by
  have n1 : named (toStr ".tdata") = ".tdata" := by decide +kernel
  have n2 : named (toStr ".tbss") = ".tbss" := by decide +kernel
  unfold threadName WasmLink.Segment.threadLocal
  rw [named_starts,named_starts,n1,n2,called,Bool.or_assoc]

theorem described_filled {c c' : Part} {n : Str} {text : Bool} {w : WasmLink.Segment} (h : Described c c' n text w) {at_ : Nat} {d : WasmLink.Data}
    (fresh : Fresh c at_ d.bytes) : UScalar.val (ty := .U8) c'.alignment_and_flags < 128 ∧
    ∀ fs : _root_.Array Fixup, withFixups c' fs.toList = WasmLink.Plain.segment d w.marked fs := by
  obtain ⟨i,held,rfl,rfl,e⟩ := h
  obtain ⟨f,-,b⟩ := fresh
  obtain ⟨-,a,-,r,t⟩ := WasmLink.Plain.marked_segment w
  have al : UScalar.val (ty := .U8) c'.alignment_and_flags = w.align := by rw [e]; exact held.align
  refine ⟨by rw [al]; have := held.small; omega,fun fs => ?_⟩
  unfold withFixups WasmLink.Plain.segment WasmLink.Plain.chunk
  rw [al,e,f]
  simp only [b,a,r,t,held.tls,thread_said held.called,_root_.Array.any_toList]

/-! ## The segments -/

/-- What Bald has of the segments before their relocations. -/
structure SegmentsSaid (data : List Part) (names : List Str) (strings : List Bool) (ds : List WasmLink.Data) (ws : List WasmLink.Segment) : Prop where
  chunks : List.Forall₂ (fun c (x : WasmLink.Data × WasmLink.Segment) => UScalar.val (ty := .U8) c.alignment_and_flags < 128 ∧
    ∀ fs : _root_.Array Fixup, withFixups c fs.toList = WasmLink.Plain.segment x.1 x.2.marked fs) data (ds.zip ws)
  named_ : names.map named = ws.map (·.name)
  strings_ : strings = ws.map (·.flags.testBit 0)
  count : ds.length = ws.length

theorem zip_same {α β : Type} (l : List α) (b : β) : l.zip (l.map fun _ => b) = l.map fun a => (a,b) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.zip_cons_cons,ih,List.map_cons]

theorem unnamed_said {o : bald_wasm_object_sections.Segments} {at_ : List (Nat × WasmLink.Data)} (h : SegmentsHeld o at_) :
    SegmentsSaid o.chunks.val o.names.val o.strings.val (at_.map (·.2)) ((at_.map (·.2)).map fun _ => { «name» := "", align := 0, flags := 0 }) := by
  refine ⟨?_,?_,?_,by simp⟩
  · rw [zip_same,List.map_map]
    refine List.forall₂_map_right_iff.mpr (h.chunks.imp fun c w fresh => ?_)
    obtain ⟨a,b⟩ := fresh_filled fresh
    exact ⟨a,fun fs => (b fs).trans (plain_segment w.2 fs).symm⟩
  · rw [h.names,List.map_map,List.map_map]; rfl
  · rw [h.strings,List.map_map,List.map_map]; exact List.map_congr_left fun _ _ => by simp only [Function.comp_apply,Nat.zero_testBit]

theorem named_said {o : bald_wasm_object_sections.Segments} {at_ : List (Nat × WasmLink.Data)} (h : SegmentsHeld o at_) {data : List Part} {names : List Str}
    {strings : List Bool} {ws : List WasmLink.Segment} (count : ws.length = o.chunks.val.length) (i : InfosHeld o.chunks.val data names strings ws) :
    SegmentsSaid data names strings (at_.map (·.2)) ws := by
  have l := h.chunks.length_eq
  have each_ (k : Nat) (lt : k < ws.length) : ∃ (c c' : Part) (n : Str) (t : Bool) (w : Nat × WasmLink.Data), at_[k]? = some w ∧ data[k]? = some c' ∧ names[k]? = some n ∧
      strings[k]? = some t ∧ Described c c' n t ws[k] ∧ Fresh c w.1 w.2.bytes := by
    have l1 : k < o.chunks.val.length := by omega
    have l2 : k < at_.length := by omega
    obtain ⟨c',n,t,a,b,c,d⟩ := i.done_ k _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem l1)
    exact ⟨_,c',n,t,at_[k],List.getElem?_eq_getElem l2,a,b,c,d,(List.forall₂_iff_get.mp h.chunks).2 k l1 l2⟩
  refine ⟨?_,?_,?_,by rw [List.length_map]; omega⟩
  · refine List.forall₂_iff_get.mpr ⟨by rw [List.length_zip,List.length_map,i.count]; omega,fun k l1 l2 => ?_⟩
    obtain ⟨c,c',n,t,w,hw,hc,-,-,desc,fresh⟩ := each_ k (by rw [List.length_zip] at l2; omega)
    rw [List.getElem?_eq_getElem l1] at hc
    cases hc
    obtain ⟨lw,rfl⟩ := List.getElem?_eq_some_iff.mp hw
    simp only [List.get_eq_getElem,List.getElem_zip,List.getElem_map]
    exact described_filled desc fresh
  · refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map,List.getElem?_map]
    by_cases lt : k < ws.length
    · obtain ⟨_,_,n,_,_,-,-,hn,-,⟨i,held,rfl,-⟩,-⟩ := each_ k lt
      rw [hn,List.getElem?_eq_getElem lt]
      exact congrArg some held.called
    · rw [List.getElem?_eq_none (by rw [i.named_]; omega),List.getElem?_eq_none (by omega)]; rfl
  · refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map]
    by_cases lt : k < ws.length
    · obtain ⟨_,_,_,t,_,-,-,-,ht,⟨i,-,-,rfl,-⟩,-⟩ := each_ k lt
      rw [ht,List.getElem?_eq_getElem lt]; rfl
    · rw [List.getElem?_eq_none (by rw [i.texted]; omega),List.getElem?_eq_none (by omega)]; rfl

/-! ## Custom sections -/

theorem part_said {n : WasmLink.Numbered} {numbers : List Nat} (customs : ∀ t i : Nat, n.customs[t]? = some (some i) ↔ numbers[i]? = some t)
    (e : Member) (w : WasmLink.Part) (h : Belongs n e w) : SaysPart numbers (plainPart e) w := by
  cases w with
  | data i => obtain ⟨a,rfl⟩ := h; unfold plainPart; rw [a]; rfl
  | func i => obtain ⟨a,rfl⟩ := h; unfold plainPart; rw [a]; rfl
  | custom i => obtain ⟨a,b⟩ := h; unfold plainPart; rw [a]; exact ⟨_,(customs _ _).mp b,rfl⟩

theorem zip_parts {α β : Type} (l : List (α × β)) : (l.map (·.1)).zip (l.map (·.2)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]

theorem import_said {f : Std.U32 → WasmLink.External} {i : Import} {w : WasmLink.Import} (h : Imported (fun t e => e = f t) i w) : plainImport f i = w := by
  obtain ⟨x,y,z⟩ := h
  unfold plainImport
  rw [x,y,show f i.ty = w.item from z.symm]

theorem table_said {t : bald_wasm_types.table_type.TableType} {w : WasmLink.TableType} (h : TableHeld t w) :
    (⟨WasmValues.value t.element,t.minimum.val,t.maximum.map (·.val),t.wide⟩ : WasmLink.Plain.Table) = ⟨w.element,w.limits.min,w.limits.max,w.limits.wide⟩ := by
  obtain ⟨a,-,b,c,d⟩ := h
  rw [a,b,c,d]

theorem table_imports {ts : List bald_wasm_types.table_type.TableType} {ws : List WasmLink.Import}
    (h : List.Forall₂ (fun t w => ∃ x, w.item = .table x ∧ TableHeld t x) ts ws) :
    List.Forall₂ TableHeld ts (ws.filterMap fun i => match i.item with | .table t => some t | _ => none) := by
  induction h with
  | nil => exact .nil
  | @cons t w _ _ one _ ih =>
    obtain ⟨x,e,h⟩ := one
    rw [List.filterMap_cons,e]
    exact .cons h ih

theorem passive_said : ∀ {p : Bool} {q : WasmLink.Placement}, (p = true ↔ q = .passive) → p = (q matches .passive) := by
  intro p q h
  cases q <;> cases p <;> first | rfl | exact absurd (h.mp rfl) (by simp) | exact absurd (h.mpr rfl) (by decide)

theorem split_last {α β : Type} {R : α → β → Prop} {x : α} {l : List α} : ∀ {out : List β}, List.Forall₂ R (l ++ [x]) out →
    ∃ front y, out = front ++ [y] ∧ List.Forall₂ R l front ∧ R x y := by
  induction l with
  | nil => intro out h; cases h with | cons one rest => cases rest; exact ⟨[],_,rfl,.nil,one⟩
  | cons a l ih =>
    intro out h
    cases h with | cons one rest =>
    obtain ⟨front,y,rfl,f,last⟩ := ih rest
    exact ⟨_ :: front,y,rfl,.cons one f,last⟩

theorem indirect_said (i : Std.U32) : plainSymbol (indirect i) = ⟨.table,0x90,i.val,0,0,"__indirect_function_table"⟩ := by
  have : named bald_wasm_types.table_type.INDIRECT = "__indirect_function_table" := by decide +kernel
  unfold plainSymbol indirect
  rw [this]; rfl

theorem importsIn_once (m : WasmLink.Module) (space : WasmLink.Space) {i j k : Nat} (h : (WasmLink.importsIn m space)[i]? = some k)
    (h' : (WasmLink.importsIn m space)[j]? = some k) : i = j := by
  have nodup : (WasmLink.importsIn m space).toList.Nodup := by
    unfold WasmLink.importsIn
    rw [_root_.Array.toList_filter,_root_.Array.toList_range]
    exact List.nodup_range.filter _
  rw [← _root_.Array.getElem?_toList] at h h'
  obtain ⟨li,ei⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨lj,ej⟩ := List.getElem?_eq_some_iff.mp h'
  exact (List.Nodup.getElem_inj_iff nodup).mp (ei.trans ej.symm)

/-- Where Bald adds a symbol, the file has none. -/
theorem omits_said {file : ObjectFile} {ss : _root_.Array WasmLink.Section} {o : Object} {i : Nat} (h : Omits o i)
    (tables : List.Forall₂ (Imported fun _ _ => True) o.tables.val (ofSpace .table file.module.imports.toList))
    (held : List.Forall₂ (Holds (WasmLink.number file.module ss)) o.symbols.val file.symbols.toList) (other : file.symbols.toList.countP (·.kind == .table) ≠ 0) :
    WasmLink.Plain.Unsymboled file.marked i := by
  obtain ⟨⟨im,at_,called⟩,none_⟩ := h
  have same := WasmLink.Symbol.marked_same file.segments
  refine ⟨?_,?_,?_⟩
  · change ((ofSpace .table file.module.imports.toList)[i]?).any _ = true
    obtain ⟨li,ei⟩ := List.getElem?_eq_some_iff.mp at_
    have lt := tables.length_eq ▸ li
    have := ((List.forall₂_iff_get.mp tables).2 i li lt).2.1
    simp only [List.get_eq_getElem] at this
    rw [List.getElem?_eq_getElem lt,Option.any_some,← this,ei,called]
    decide +kernel
  · have := List.countP_pos_iff.mp (Nat.pos_of_ne_zero other)
    obtain ⟨x,mem,kind⟩ := this
    refine _root_.Array.any_eq_true'.mpr ⟨x.marked file.segments,_root_.Array.mem_map.mpr ⟨x,by simpa using mem,rfl⟩,?_⟩
    rw [(same x).1]; exact kind
  · intro y mem kind k import_ found
    obtain ⟨x,there,rfl⟩ := _root_.Array.mem_map.mp mem
    rw [(same x).1] at kind
    rw [(same x).2.2.2.1] at import_
    obtain ⟨j,lj,rfl⟩ := List.getElem_of_mem (_root_.Array.mem_toList_iff.mpr there)
    have lt := held.length_eq ▸ lj
    have one := (List.forall₂_iff_get.mp held).2 j lt lj
    simp only [List.get_eq_getElem] at one
    obtain ⟨-,space,is,at_⟩ := (one.import_ k).mp import_
    rw [kind] at is
    cases is
    refine none_ _ (List.getElem_mem lt) (by rw [one.kind,kind]; rfl) (importsIn_once _ _ at_ found)

theorem customs_said {rel : Relocations} {numbers : List Nat} {cs : List WasmLink.Custom} {fs : List (_root_.Array Fixup)} (up : numbers.Pairwise (· < ·))
    (l1 : numbers.length = cs.length) (l2 : fs.length = cs.length) {old new : List CustomPart}
    (first : List.Forall₂ (fun (k : CustomPart) (c : Nat × WasmLink.Custom) => k.section.val = c.1 ∧ CoreLink.named k.name = c.2.name ∧ Fresh k.chunk 0 c.2.data) old
      ((numbers.zip cs).filter (keeps ·.2)))
    (then_ : List.Forall₂ (fun c c' : CustomPart => c' = { c with chunk := c'.chunk } ∧ ∃ (i : Nat) (f : _root_.Array Fixup), numbers[i]? = some c.section.val ∧
      fs[i]? = some f ∧ Holding rel f.toList c.chunk c'.chunk) old new) :
    new.map (fun c => (CoreLink.named c.name,c.section.val,plainChunk rel c.chunk)) =
      ((numbers.zip (cs.zip fs)).filter fun x => WasmLink.Plain.keeps x.2.1.name).map fun x => (x.2.1.name,x.1,WasmLink.Plain.chunk x.2.1.data x.2.2) := by
  have all_ : (numbers.zip cs) = (numbers.zip (cs.zip fs)).map fun x => (x.1,x.2.1) := by
    refine List.ext_getElem (by simp; omega) fun i a b => ?_
    simp [List.getElem_zip]
  have same : (fun x : Nat × WasmLink.Custom × _root_.Array Fixup => WasmLink.Plain.keeps x.2.1.name) = (fun x => keeps x.2) ∘ fun x => (x.1,x.2.1) := by
    funext x
    simp only [WasmLink.Plain.keeps,keeps,Function.comp_apply,others,WasmLink.Parse.isList,List.contains_cons,Bool.not_or]
    simp only [bne,Bool.and_assoc]
  rw [all_,List.filter_map,← same] at first
  have mine : ∀ x ∈ (numbers.zip (cs.zip fs)).filter (fun x => WasmLink.Plain.keeps x.2.1.name), ∀ (i : Nat) f, numbers[i]? = some x.1 → fs[i]? = some f → f = x.2.2 := by
    intro x mem i f hn hf
    obtain ⟨j,at_⟩ := List.getElem?_of_mem (List.mem_filter.mp mem).1
    obtain ⟨n,c,f'⟩ := x
    simp only [List.getElem?_zip_eq_some] at at_
    obtain ⟨li,ei⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨lj,ej⟩ := List.getElem?_eq_some_iff.mp at_.1
    have : i = j := (List.Nodup.getElem_inj_iff (up.imp fun h => Nat.ne_of_lt h)).mp (ei.trans ej.symm)
    subst this
    exact Option.some.inj (hf.symm.trans at_.2.2)
  replace first := List.forall₂_map_right_iff.mp first
  generalize (numbers.zip (cs.zip fs)).filter (fun x => WasmLink.Plain.keeps x.2.1.name) = xs at first mine
  induction first generalizing new with
  | nil => cases then_; rfl
  | @cons k x old xs one _ ih =>
    cases then_ with | @cons _ k' _ new two rest =>
    rw [List.map_cons,List.map_cons,ih rest fun y mem => mine y (List.mem_cons_of_mem _ mem)]
    obtain ⟨e,i,f,hn,hf,hold⟩ := two
    obtain ⟨s,n,fresh⟩ := one
    obtain rfl := mine x List.mem_cons_self i f (s ▸ hn) hf
    obtain ⟨small,filled⟩ := fresh_filled fresh
    rw [chunk_said hold small,filled,e]
    dsimp only
    rw [s,n]

/-! ## The object -/

set_option hygiene false in
/-- A field that none of the later steps changes. -/
macro "same_field" f:term : tactic => `(tactic| (
  have a5 := congrArg $f e5
  have a4 := congrArg $f relocs.same
  have a3 := congrArg $f e3
  have a2 := congrArg $f e2
  have a1 := congrArg $f customs.same
  exact a5.trans (a4.trans (a3.trans ((seg $f (fun _ _ _ => rfl)).trans (a2.trans a1))))))

/-- **Bald's object says what the file says**, as the Lean linker reads it, if both accept the file. -/
theorem object_says {path nm : String} {b : Slice Std.U8} {file : ObjectFile} (h : WasmLink.readObject path (bytes b.val) = .ok file)
    (short : 4 * b.val.length ≤ Std.Usize.max) {o : Object} (run : parse.parse_checked nm b false = ok (.Ok o)) :
    ∃ numbers, Says file (said o) numbers := by
  obtain ⟨raw_,written,rfl⟩ := WasmLink.readObject_ok.mp h
  obtain ⟨ss,laid,⟨m,o0,o1,o2,o3,o4,found,held,begun,customs,⟨names,e2⟩,linked,relocs,marks,e5⟩⟩ := object_held written short run
  obtain ⟨l,o2',v,segments,linking,known,ext,e3⟩ := linked
  have good := WasmLink.readWritten_wellFormed written
  have seg {β : Type} (f : Object → β) (same : ∀ d n s, f { o2 with data := d, data_names := n, data_strings := s } = f o2) : f o2' = f o2 := by
    have := linking.segments
    cases segments with
    | none => rw [show o2' = o2 from this]
    | some ws => obtain ⟨d,n,s,e,-⟩ := this; rw [e]; exact same d n s
  have f1 : o.imports = o0.imports := by same_field (fun o : Object => o.imports)
  have f2 : o.globals = o0.globals := by same_field (fun o : Object => o.globals)
  have f3 : o.tag_imports = o0.tag_imports := by same_field (fun o : Object => o.tag_imports)
  have f4 : o.tables = o0.tables := by same_field (fun o : Object => o.tables)
  have f5 : o.table_types = o0.table_types := by same_field (fun o : Object => o.table_types)
  have f6 : o.functions = o0.functions := by same_field (fun o : Object => o.functions)
  have f7 : o.tags = o0.tags := by same_field (fun o : Object => o.tags)
  have f8 : o.global_types = o0.global_types := by same_field (fun o : Object => o.global_types)
  have f9 : o.defined_globals = o0.defined_globals := by same_field (fun o : Object => o.defined_globals)
  have f10 : o.data_passive = o0.data_passive := by same_field (fun o : Object => o.data_passive)
  obtain ⟨globals_,g1,g2,-⟩ := held.globals
  obtain ⟨code_,c1,c2,-⟩ := held.code
  obtain ⟨data_,d1,d2,-⟩ := held.data
  have customs_ := numbers_iff laid
  -- The segments, before their relocations.
  have chunks0 : o2.data = m.data.chunks := (congrArg (·.data) e2).trans ((congrArg (·.data) customs.same).trans begun.data.1)
  have names0 : o2.data_names = m.data.names := (congrArg (·.data_names) e2).trans ((congrArg (·.data_names) customs.same).trans begun.data.2.2.1)
  have strings0 : o2.data_strings = m.data.strings :=
    (congrArg (·.data_strings) e2).trans ((congrArg (·.data_strings) customs.same).trans begun.data.2.2.2)
  have segs : SegmentsSaid o2'.data.val o2'.data_names.val o2'.data_strings.val raw_.module.data.toList raw_.segments.toList := by
    have h := linking.segments
    rw [← d2]
    rcases known with rfl | ⟨rfl,e⟩
    · obtain ⟨d,n,s,e,count,infos⟩ := h
      rw [chunks0] at count infos
      rw [e]
      exact named_said d1 count infos
    · rw [show o2' = o2 from h,chunks0,names0,strings0,e,_root_.Array.toList_map,← d2]
      exact unnamed_said d1
  have rel : o.relocations = o4.relocations := congrArg (·.relocations) e5
  have said_data : o.data.val.map (plainChunk o.relocations) =
      ((raw_.module.data.toList.zip raw_.segments.toList).zip raw_.data.toList).map fun x => WasmLink.Plain.segment x.1.1 x.1.2.marked x.2 := by
    rw [rel,show o.data = o4.data from congrArg (·.data) e5]
    refine chunks_said (T := fun (x : WasmLink.Data × WasmLink.Segment) fs => WasmLink.Plain.segment x.1 x.2.marked fs) segs.chunks ?_
    have := relocs.data
    rw [show o3.data = o2'.data from congrArg (·.data) e3] at this
    exact this
  -- The symbols, of which the last may be Bald's own.
  have threads (k : Nat) : (∃ c, (alloc.vec.Vec.deref o4.data).val[k]? = some c ∧ c.tls = true) ↔ (raw_.segments[k]?).any (·.threadLocal) = true := by
    have h := congrArg (fun l => (l.map (·.threadLocal))[k]?) said_data
    rw [show o.data = o4.data from congrArg (·.data) e5] at h
    simp only [List.map_map,List.getElem?_map] at h
    have z : ((raw_.module.data.toList.zip raw_.segments.toList).zip raw_.data.toList)[k]?.map (·.1.2) = raw_.segments[k]? := by
      have a := good.segments
      have b := good.data
      rw [← _root_.Array.getElem?_toList]
      by_cases lt : k < raw_.segments.toList.length
      · rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by simp at lt ⊢; omega)]
        simp [List.getElem_zip]
      · rw [List.getElem?_eq_none (by simp at lt ⊢; omega),List.getElem?_eq_none (by simp at lt ⊢; omega)]; rfl
    rw [deref_val,← z]
    cases ec : o4.data.val[k]? <;> cases ed : ((raw_.module.data.toList.zip raw_.segments.toList).zip raw_.data.toList)[k]? <;> rw [ec,ed] at h <;>
      simp only [Option.map_some,Option.map_none,reduceCtorEq,Option.some.injEq] at h
    · simp
    · rename_i c x
      have h : c.tls = x.1.2.threadLocal := h.trans (WasmLink.Plain.marked_segment x.1.2).2.2.2.2
      simp [h]
  have own (rows_ out : List Symbol) (held_ : List.Forall₂ (Holds (WasmLink.number raw_.module ss)) rows_ raw_.symbols.toList)
      (mark : List.Forall₂ (Marked256 (alloc.vec.Vec.deref o4.data)) rows_ out) :
      Agree (SaysSymbol raw_.marked (numbersOf ss)) (out.map plainSymbol) raw_.marked.symbols.toList := by
    have l1 := held_.length_eq
    have l2 := mark.length_eq
    refine ⟨by simp [WasmLink.ObjectFile.marked] at l1 ⊢; omega,fun i s x hs hx => ?_⟩
    obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    rw [List.length_map] at li
    have lk : i < raw_.symbols.toList.length := by omega
    have mem : raw_.symbols.toList[i] ∈ raw_.symbols := by simp
    have h1 := (List.forall₂_iff_get.mp held_).2 i (by omega) lk
    have h2 := (List.forall₂_iff_get.mp mark).2 i (by omega) li
    have := symbol_said (file := raw_.marked) rfl customs_ threads (WasmLink.Parse.decoded_flags (WasmLink.Parse.written_decoded written laid.layout) _ mem)
      (good.symbols _ mem) h1 h2
    simpa [WasmLink.ObjectFile.marked] using this
  have o3_symbols : o4.symbols = v := (congrArg (·.symbols) relocs.same).trans (congrArg (·.symbols) e3)
  rw [o3_symbols] at marks
  have custom0 : o3.custom = o1.custom := (congrArg (·.custom) e3).trans ((seg (·.custom) (fun _ _ _ => rfl)).trans (congrArg (·.custom) e2))
  have l_customs := congrArg List.length laid.customs
  rw [List.length_map] at l_customs
  have rows_ : rows 0 (ss.toList.map fun s => (s.id,s.contents)) = (numbersOf ss).zip raw_.module.customs.toList := by
    rw [← laid.customs]; unfold numbersOf; exact (zip_parts _).symm
  have up : (numbersOf ss).Pairwise (· < ·) := List.pairwise_map.mpr laid.up
  have count : (numbersOf ss).length = raw_.module.customs.toList.length := by unfold numbersOf; rw [List.length_map]; exact l_customs
  exact ⟨numbersOf ss,{
    functionImports := by
      change o.imports.val.map _ = _
      rw [f1,begun.imports.1]
      exact (map_same (g := id) (fun _ _ h => import_said h) held.imports.functions).trans (List.map_id _)
    globalImports := by
      change o.globals.val.map _ = _
      rw [f2,begun.imports.2.1]
      exact (map_same (g := id) (fun _ _ h => import_said h) held.imports.globals).trans (List.map_id _)
    tagImports := by
      change o.tag_imports.val.map _ = _
      rw [f3,begun.imports.2.2.1]
      exact (map_same (g := id) (fun _ _ h => import_said h) held.imports.tags).trans (List.map_id _)
    tableImports := by
      change o.tables.val.map _ = _
      rw [f4,begun.imports.2.2.2]
      exact map_same (fun a b h => by obtain ⟨x,y,-⟩ := h; rw [x,y]) held.imports.tables
    tables := by
      change o.table_types.val.map _ = _
      rw [f5,begun.table_types,List.map_append,List.map_append,map_same (fun _ _ h => table_said h) (table_imports held.imports.tableTypes),
        map_same (fun _ _ h => table_said h) held.tables]
      rfl
    functions := by
      change o.functions.val.map _ = _
      rw [f6,begun.own.1]
      exact (map_same (g := id) (fun a b h => h) held.functions).trans (List.map_id _)
    tags := by
      change o.tags.val.map _ = _
      rw [f7,begun.own.2.1]
      exact (map_same (g := id) (fun a b h => h) held.tags).trans (List.map_id _)
    globalTypes := by
      change o.global_types.val.map _ = _
      rw [f8,begun.globals.1]
      change _ = raw_.module.globals.toList.map _
      rw [← g2,List.map_map]
      exact map_same (fun a b h => h) g1.types
    code := by
      change o.code.val.map (plainChunk o.relocations) = _
      rw [rel,show o.code = o4.code from congrArg (·.code) e5]
      have := relocs.code
      rw [show o3.code = m.code from (congrArg (·.code) e3).trans ((seg (·.code) (fun _ _ _ => rfl)).trans ((congrArg (·.code) e2).trans
        ((congrArg (·.code) customs.same).trans begun.own.2.2)))] at this
      have one := c1.imp fun c w h => fresh_filled h
      refine (chunks_said (T := fun (x : Nat × ByteArray) fs => WasmLink.Plain.chunk x.2 fs) one this).trans ?_
      change _ = (raw_.module.functions.toList.zip raw_.code.toList).map _
      have e : (code_.toList.zip raw_.code.toList).map (fun x => WasmLink.Plain.chunk x.1.2 x.2) =
          ((code_.toList.map (·.2)).zip raw_.code.toList).map fun x => WasmLink.Plain.chunk x.1 x.2 := by rw [List.zip_map_left,List.map_map]; rfl
      rw [e,c2,List.zip_map_left,List.map_map]; rfl
    data := by
      refine said_data.trans ?_
      change _ = ((raw_.module.data.toList.zip (raw_.segments.map (·.marked)).toList).zip raw_.data.toList).map _
      rw [_root_.Array.toList_map,List.zip_map_right,List.zip_map_left,List.map_map]; rfl
    globals := by
      change o.defined_globals.val.map (plainChunk o.relocations) = _
      rw [f9,begun.globals.2.2]
      change _ = raw_.module.globals.toList.map _
      rw [← g2,List.map_map]
      exact map_same (fun a b h => fresh_said h) g1.chunks
    «names» := by
      change o.data_names.val.map _ = (raw_.segments.map (·.marked)).toList.map _
      rw [show o.data_names = o2'.data_names from (congrArg (·.data_names) e5).trans ((congrArg (·.data_names) relocs.same).trans (congrArg (·.data_names) e3)),
        segs.named_,_root_.Array.toList_map,List.map_map]
      exact List.map_congr_left fun w _ => (WasmLink.Plain.marked_segment w).1.symm
    strings := by
      change o.data_strings.val = (raw_.segments.map (·.marked)).toList.map _
      rw [show o.data_strings = o2'.data_strings from (congrArg (·.data_strings) e5).trans ((congrArg (·.data_strings) relocs.same).trans (congrArg (·.data_strings) e3)),
        segs.strings_,_root_.Array.toList_map,List.map_map]
      exact List.map_congr_left fun w _ => (WasmLink.Plain.marked_segment w).2.2.1.symm
    passive := by
      change o.data_passive.val = _
      rw [f10,begun.data.2.1]
      change _ = raw_.module.data.toList.map _
      rw [← d2,List.map_map]
      exact (List.map_id _).symm.trans (map_same (fun p w h => passive_said h) d1.passive)
    symbols := by
      change ∃ a b, o.symbols.val.map plainSymbol = _ ∧ _
      rcases ext with rfl | ⟨i,idx,e,other,omits,small⟩
      · exact ⟨_,[],(List.append_nil _).symm,own _ _ linking.symbols marks,.inl rfl⟩
      · rw [e] at marks
        obtain ⟨out,last,is,m1,one⟩ := split_last marks
        rcases one with ⟨-,k,-⟩ | ⟨rfl,-⟩
        · exact absurd k (show ¬ (5#u8 = 1#u8) by decide)
        · refine ⟨out.map plainSymbol,[plainSymbol (indirect i)],by rw [is,List.map_append]; rfl,own _ _ linking.symbols m1,.inr ⟨i.val,by rw [indirect_said],?_⟩⟩
          have tables_ : o2'.tables = m.imports.tables := (seg (·.tables) (fun _ _ _ => rfl)).trans ((congrArg (·.tables) e2).trans
            ((congrArg (·.tables) customs.same).trans begun.imports.2.2.2))
          have few : idx < 2^32 := by
            obtain ⟨⟨_,at_,-⟩,-⟩ := omits
            rw [show ({ o2' with symbols := l.symbols.rows } : Object).tables = m.imports.tables from tables_] at at_
            have a : idx < m.imports.tables.val.length := (List.getElem?_eq_some_iff.mp at_).1
            have b : m.imports.tables.val.length = (ofSpace .table raw_.module.imports.toList).length := held.imports.tables.length_eq
            have c : (ofSpace .table raw_.module.imports.toList).length ≤ raw_.module.imports.toList.length := List.length_filter_le _ _
            obtain ⟨-,parts,-,-,read⟩ := laidout laid.layout
            have d : raw_.module.imports.size < 2^32 := imports_few read
            have e : raw_.module.imports.toList.length = raw_.module.imports.size := _root_.Array.length_toList
            omega
          rw [small,Nat.mod_eq_of_lt few]
          refine omits_said (ss := ss) omits ?_ linking.symbols (linking.tables ▸ other)
          rw [show ({ o2' with symbols := l.symbols.rows } : Object).tables = m.imports.tables from tables_]
          exact held.imports.tables
    comdats := by
      change Agree _ (o.comdats.val.map _) _
      rw [show o.comdats = l.comdats from (congrArg (·.comdats) e5).trans ((congrArg (·.comdats) relocs.same).trans (congrArg (·.comdats) e3))]
      exact agree_map (fun c w h => ⟨h.1,agree_map (part_said customs_) h.2⟩) linking.comdats
    constructors := by
      change o.constructors.val.map _ = _
      rw [show o.constructors = l.constructors from (congrArg (·.constructors) e5).trans ((congrArg (·.constructors) relocs.same).trans (congrArg (·.constructors) e3))]
      exact (map_same (g := id) (fun a b h => Prod.ext h.1 h.2) linking.constructors).trans (List.map_id _)
    ordered := ⟨by rw [count]; exact _root_.Array.length_toList,up⟩
    custom := by
      change o.custom.val.map _ = _
      rw [rel,show o.custom = o4.custom from congrArg (·.custom) e5]
      have first := customs.custom
      rw [rows_] at first
      have then_ := relocs.custom
      rw [show ({ o3 with code_ref_funcs := false, custom_type_relocs := false } : Object).custom = o3.custom from rfl,custom0] at then_
      exact customs_said up count (show raw_.custom.toList.length = raw_.module.customs.toList.length by simpa using good.custom) first
        (then_.imp fun c c' h => ⟨h.1,by obtain ⟨-,i,f,a,b,d⟩ := h; exact ⟨i,f,(customs_ _ _).mp a,show raw_.custom.toList[i]? = some f by simpa using b,d⟩⟩) }⟩

#print axioms object_says
end WasmParse
