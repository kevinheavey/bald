import WasmParseObject
import WasmParseModule

/-! The linking section of an object. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec Block)
open WasmLink (Module SymbolKind)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- `run` returns and changes the object. The result is as `P` says, or a refusal. -/
def Changes {β : Type} (run : Result (Answer β × Object)) (P : β → Object → Prop) : Prop :=
  ∃ x o, run = ok (x,o) ∧ ((∃ v, x = .Ok v ∧ P v o) ∨ ∃ e, x = .Err e)

theorem Changes.as {β : Type} {run run' : Result (Answer β × Object)} {P : β → Object → Prop} (h : Changes run P) (e : run' = run) : Changes run' P := e ▸ h
theorem Changes.stop {β : Type} {run : Result (Answer β × Object)} {P : β → Object → Prop} (h : ∃ e o, run = Result.ok (.Err e,o)) : Changes run P := by
  obtain ⟨e,o,run⟩ := h; exact ⟨_,o,run,.inr ⟨e,rfl⟩⟩

theorem Comes.change {α β : Type} {run : Result (Answer α)} {P : α → Prop} {Q : β → Object → Prop} {K : Answer α → Result (Answer β × Object)} (h : Comes run P)
    (more : ∀ v, P v → Changes (K (.Ok v)) Q) (stop : ∀ e, ∃ e' o, K (.Err e) = Result.ok (.Err e',o)) : Changes (Bind.bind run K) Q := by
  obtain ⟨x,run,⟨v,rfl,is⟩ | ⟨e,rfl⟩⟩ := h
  · rw [run,Straight.pass rfl K]; exact more v is
  · rw [run,Straight.pass rfl K]
    exact Changes.stop (stop e)

theorem whole_read {α : Type} {g : Get α} {b : ByteArray} {v : α} (h : WasmLink.whole g b = .ok v) : g b 0 = .ok (v,b.size) := by
  unfold WasmLink.whole at h
  cases got : g b 0 with
  | error => rw [got] at h; cases h
  | ok x =>
    obtain ⟨u,stop⟩ := x
    rw [got] at h
    simp only at h
    split at h
    · rename_i e; cases h; rw [e]
    · cases h

/-- What `decodeObject` gives for a subsection of `linking`. -/
def part_ {α : Type} (parts : List WasmLink.Tables.Part) (id : UInt8) (absent : _root_.Array α) (g : Get α) (vs : _root_.Array α) : Prop :=
  match parts.lookup id with
  | some b => WasmLink.whole (WasmLink.vec g) b = .ok vs
  | none => vs = absent

theorem part_there {α : Type} {parts : List WasmLink.Tables.Part} {id : UInt8} {absent : _root_.Array α} {g : Get α} {vs : _root_.Array α}
    (h : part_ parts id absent g vs) : ∀ b, parts.lookup id = some b → ∃ w, WasmLink.vec g b 0 = .ok (w,b.size) := by
  intro b e
  unfold part_ at h
  rw [e] at h
  exact ⟨vs,whole_read h⟩

theorem part_comes {T α : Type} {d : core.default.Default T} {empty : T} (run : d.default = ok empty) {parts : List WasmLink.Tables.Part} {id : UInt8}
    {g : Get α} {same : T → _root_.Array α → Prop} (none_ : same empty #[]) {vs : _root_.Array α} (found : part_ parts id #[] g vs)
    {o : Option T} (held : Section_ parts id (WasmLink.vec g) same o) : ∃ v, core.option.Option.unwrap_or_default d o = ok v ∧ same v vs := by
  unfold Section_ at held
  unfold part_ at found
  cases e : parts.lookup id with
  | none =>
    rw [e] at held found
    obtain rfl := held
    obtain rfl := found
    exact ⟨empty,run,none_⟩
  | some b =>
    rw [e] at held found
    obtain ⟨v,w,rfl,got,is⟩ := held
    cases got.symm.trans (whole_read found)
    exact ⟨v,rfl,is⟩

/-- **What Bald has of the linking section.** `o` is the object before, and `o'` after. -/
structure LinkingHeld (n : WasmLink.Numbered) (o o' : Object) (l : parse.Linking) (symbols_ : List WasmLink.Symbol) (segments : Option (List WasmLink.Segment))
    (comdats : List WasmLink.Comdat) (inits : List (Nat × Nat)) : Prop where
  symbols : List.Forall₂ (Holds n) l.symbols.rows.val symbols_
  tables : l.symbols.tables.val = symbols_.countP (·.kind == .table)
  comdats : List.Forall₂ (GroupHeld n) l.comdats.val comdats
  constructors : List.Forall₂ (fun x w => x.1.val = w.1 ∧ x.2.val = w.2) l.constructors.val inits
  /-- Only the names and flags of the segments change. -/
  segments : match segments with
    | none => o' = o
    | some ws => ∃ data names strings, o' = { o with data := data, data_names := names, data_strings := strings } ∧
      ws.length = o.data.val.length ∧ InfosHeld o.data.val data.val names.val strings.val ws

theorem linking_held {o : Object} {m : Module} {ss : _root_.Array WasmLink.Section} (refers : Referred o m) (b ids : Slice Std.U8) (count : ids.val.length = ss.size)
    (few : o.imports.val.length + o.globals.val.length + o.tag_imports.val.length + o.tables.val.length ≤ Std.Usize.max)
    {start : Nat} (version : Codec.u32.get (bytes b.val) 0 = .ok (2,start)) {parts : _root_.Array WasmLink.Tables.Part}
    (found : WasmLink.Tables.frames.get ((bytes b.val).extract start (bytes b.val).size) = .ok parts)
    {xs : _root_.Array WasmLink.Symbol} (hx : part_ parts.toList 8 #[] (WasmLink.symbolEntry (WasmLink.number m ss)) xs)
    {absent sg : _root_.Array WasmLink.Segment} (hs : part_ parts.toList 5 absent WasmLink.segmentEntry sg)
    {cs : _root_.Array WasmLink.Comdat} (hc : part_ parts.toList 7 #[] (WasmLink.comdatEntry (WasmLink.number m ss)) cs)
    {is_ : _root_.Array (Nat × Nat)} (hi : part_ parts.toList 6 #[] (do return (← Codec.u32.get,← Codec.u32.get)) is_) :
    Changes (parse.linking_section b ids o) fun l o' => LinkingHeld (WasmLink.number m ss) o o' l xs.toList ((parts.toList.lookup 5).map fun _ => sg.toList) cs.toList is_.toList := by
  have small := WasmLink.Parse.frames_small found
  have r5 : raw 5#u8 = 5 := by decide
  have r6 : raw 6#u8 = 6 := by decide
  have r7 : raw 7#u8 = 7 := by decide
  have r8 : raw 8#u8 = 8 := by decide
  unfold parse.linking_section
  refine Changes.as ?_ (Straight.pass rfl _)
  obtain ⟨x,run,⟨r1,same,at_,v,rfl,two⟩ | ⟨e,s,rfl⟩⟩ := (u32_reads ⟨b,0#usize⟩).meets 2 start version
  swap
  · exact Changes.stop ⟨_,_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl))⟩
  refine Changes.as ?_ (Straight.pass run _)
  refine Changes.as ?_ (Straight.pass rfl _)
  dsimp only
  obtain rfl : v = 2#u32 := UScalar.eq_of_val_eq two
  refine Changes.as ?_ (Straight.pass (not_ok _) _)
  refine Changes.as ?_ (ite_eq_right (by decide))
  obtain ⟨rest,cut,is⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b { start := r1.pos } = ok s ∧
      s.val = b.val.drop r1.pos.val := by
    have inside := u32_end version
    rw [← at_,bytes_size] at inside
    obtain ⟨s,run,is,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := r1.pos } b inside)
    exact ⟨s,run,is⟩
  refine Changes.as ?_ (Straight.pass cut _)
  have found : WasmLink.Tables.frames.get (bytes rest.val) = .ok parts := by
    rw [is,← found,at_,bytes_size,extract_bytes,List.take_length]
  refine Comes.change (P := fun f => Framed f.ids f.bodies parts.toList) ?_ ?_ (fun e => ⟨_,_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)⟩)
  · obtain ⟨x,run,⟨f,rfl,framed⟩ | no⟩ := subsections_read rest found
    · exact ⟨_,run,.inl ⟨f,rfl,framed⟩⟩
    · exact ⟨_,run,.inr no⟩
  intro f framed
  refine Changes.as ?_ (Straight.pass rfl _)
  dsimp only
  refine Comes.change (section_comes framed small 6#u8 (fun b _ => constructors_read _) (by rw [r6]; exact part_there hi)) ?_ (fun e => ⟨_,_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)⟩)
  intro v is1
  refine Changes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r6] at is1
  obtain ⟨v,run1,i1⟩ := part_comes (d := alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U32 × Std.Usize)) rfl .nil hi is1
  refine Changes.as ?_ (Straight.pass run1 _)
  refine Comes.change (section_comes framed small 7#u8 (fun b _ => comdats_read _ _ (WasmLink.number m ss)) (by rw [r7]; exact part_there hc)) ?_ (fun e => ⟨_,_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)⟩)
  intro c is2
  refine Changes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r7] at is2
  obtain ⟨c,run2,i2⟩ := part_comes (d := alloc.vec.Vec.Insts.CoreDefaultDefault bald_wasm_object.object.Comdat) rfl .nil hc is2
  refine Changes.as ?_ (Straight.pass run2 _)
  refine Comes.change (section_comes framed small 8#u8 (fun b _ => object_symbols refers (sections_ := Slice.len ids) (by simpa using count) few _)
    (by rw [r8]; exact part_there hx)) ?_ (fun e => ⟨_,_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)⟩)
  intro y is3
  refine Changes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r8] at is3
  obtain ⟨y,run3,i3⟩ := part_comes (d := symbols.Symbols.Insts.CoreDefaultDefault) (empty := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize⟩)
    ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)) ⟨.nil,rfl⟩ hx is3
  refine Changes.as ?_ (Straight.pass run3 _)
  obtain ⟨o5,known,is5⟩ := known_first framed 5#u8
  refine Changes.as ?_ (Straight.pass known _)
  rw [r5] at is5
  unfold part_ at hs
  cases o5 with
  | none =>
    refine ⟨_,o,rfl,.inl ⟨_,rfl,i3.1,i3.2,i2,i1,?_⟩⟩
    rw [← is5]; rfl
  | some body =>
    have there : parts.toList.lookup 5 = some (bytes body.val) := is5.symm
    rw [there] at hs ⊢
    refine Changes.as ?_ (Straight.pass rfl _)
    obtain ⟨back,split,is⟩ : ∃ back, alloc.vec.Vec.deref_mut o.data = (alloc.vec.Vec.deref o.data,back) ∧ ∀ s, (back s).val = s.val := by
      refine ⟨fun s => { slice := s },?_,fun s => rfl⟩
      unfold alloc.vec.Vec.deref_mut alloc.vec.Vec.deref
      exact congrArg (fun x => (x,fun s => ({ slice := s } : alloc.vec.Vec Part))) (Slice.ext _ _ (Slice.from_val _ _)).symm
    rw [split]
    refine Changes.as ?_ (Straight.pass rfl _)
    obtain ⟨x,run,⟨r2,same2,at2,names,strings,new,rfl,sized,held⟩ | ⟨e,no⟩⟩ :=
      infos_read ⟨body,0#usize⟩ (alloc.vec.Vec.deref o.data) o.memory64 sg _ (whole_read hs)
    · refine Changes.as ?_ (Straight.pass run _)
      refine Changes.as ?_ (Straight.pass rfl _)
      dsimp only
      refine Changes.as ?_ (Straight.pass (finish_ok r2 (by rw [at2,same2]; exact bytes_size _)) _)
      refine Changes.as ?_ (Straight.pass rfl _)
      rw [deref_val] at held sized
      exact ⟨_,_,rfl,.inl ⟨_,rfl,i3.1,i3.2,i2,i1,back new,names,strings,rfl,by simpa using sized,by rw [is]; exact held⟩⟩
    · obtain ⟨a,s,t⟩ := x
      obtain rfl : a = .Err e := no
      exact Changes.stop ⟨_,_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl))⟩

#print axioms linking_held
end WasmParse
