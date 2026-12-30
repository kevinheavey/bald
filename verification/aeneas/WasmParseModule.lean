import WasmParseConstant
import WasmParseFrames
import WasmParseImports

/-! The sections of a file together. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec Block)
open WasmLink.Parse (located located_ok)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- `run` returns, and what it returns is as `P` says or a refusal. -/
def Comes {α : Type} (run : Result (Answer α)) (P : α → Prop) : Prop := ∃ x, run = ok x ∧ ((∃ v, x = .Ok v ∧ P v) ∨ ∃ e, x = .Err e)

theorem Comes.then {α β : Type} {run : Result (Answer α)} {P : α → Prop} {Q : β → Prop} {K : Answer α → Result (Answer β)} (h : Comes run P)
    (more : ∀ v, P v → Comes (K (.Ok v)) Q) (stop : ∀ e, ∃ e', K (.Err e) = ok (.Err e')) : Comes (Bind.bind run K) Q := by
  obtain ⟨x,run,⟨v,rfl,is⟩ | ⟨e,rfl⟩⟩ := h
  · rw [run,Straight.pass rfl K]; exact more v is
  · rw [run,Straight.pass rfl K]
    obtain ⟨e',run'⟩ := stop e
    exact ⟨_,run',.inr ⟨e',rfl⟩⟩

theorem Comes.as {α : Type} {run run' : Result (Answer α)} {P : α → Prop} (h : Comes run P) (e : run' = run) : Comes run' P := e ▸ h
theorem Comes.ok {α : Type} {v : α} {P : α → Prop} (h : P v) : Comes (ok (.Ok v)) P := ⟨_,rfl,.inl ⟨v,rfl,h⟩⟩
theorem Comes.stop {α : Type} {run : Result (Answer α)} {P : α → Prop} (h : ∃ e, run = Result.ok (.Err e)) : Comes run P := by
  obtain ⟨e,run⟩ := h; exact ⟨_,run,.inr ⟨e,rfl⟩⟩

theorem done_ok (r : Reader) : bald_wasm_binary.binary.Reader.done r = ok (decide (r.pos.val = r.bytes.val.length)) := by
  unfold bald_wasm_binary.binary.Reader.done
  change ok (decide (r.pos = Slice.len r.bytes)) = _
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun e => by rw [e]; simp,fun e => UScalar.eq_of_val_eq (by rw [e]; simp)⟩

theorem finish_ok (r : Reader) (over : r.pos.val = r.bytes.val.length) : bald_wasm_binary.binary.Reader.finish r = ok (.Ok ()) := by
  unfold bald_wasm_binary.binary.Reader.finish
  refine (Straight.pass (done_ok r) _).trans ((Straight.pass (not_ok _) _).trans ?_)
  rw [decide_eq_true over]; rfl

/-- What Bald has of section `id`, if `same` compares its values with those of `g`. -/
def Section_ {T α : Type} (parts : List WasmLink.Tables.Part) (id : UInt8) (g : Get α) (same : T → α → Prop) (o : Option T) : Prop :=
  match parts.lookup id with
  | none => o = none
  | some b => ∃ v w, o = some v ∧ g b 0 = .ok (w,b.size) ∧ same v w

theorem section_comes {T T2 α : Type} {inst : core.ops.function.FnOnce T2 Reader (Answer T × Reader)} {f : bald_wasm_object_sections.Frames}
    {parts : List WasmLink.Tables.Part} (framed : Framed f.ids f.bodies parts) (small : ∀ p ∈ parts, p.2.size < 2^32) (id : Std.U8) {read : T2} {g : Get α}
    {same : T → α → Prop} (meets : ∀ b : Slice Std.U8, b.val.length < 2^32 → Meets ⟨b,0#usize⟩ g (Gives same) Fails (inst.call_once read ⟨b,0#usize⟩))
    (good : ∀ b, parts.lookup (raw id) = some b → ∃ w, g b 0 = .ok (w,b.size)) :
    Comes (bald_wasm_object_sections.Frames.section inst f id read) (Section_ parts (raw id) g same) := by
  obtain ⟨o,known,is⟩ := known_first framed id
  unfold bald_wasm_object_sections.Frames.section
  refine Comes.as ?_ (Straight.pass known _)
  cases o with
  | none =>
    refine Comes.ok ?_
    unfold Section_
    rw [← is]; rfl
  | some b =>
    have there : parts.lookup (raw id) = some (bytes b.val) := is.symm
    obtain ⟨w,got⟩ := good _ there
    have size : (bytes b.val).size = b.val.length := bytes_size _
    have short : b.val.length < 2^32 := by
      rw [← size]
      obtain ⟨l1,l2,e,-⟩ := List.lookup_eq_some_iff.mp there
      exact small (raw id,bytes b.val) (by rw [e]; simp)
    dsimp only
    refine Comes.then (P := fun v => same v w) ?_ (fun v is => ?_) (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
    · unfold bald_wasm_object_sections.whole
      refine Comes.as ?_ (Straight.pass rfl _)
      obtain ⟨x,run,⟨r',same',at_,v,rfl,vw⟩ | ⟨e,s,rfl⟩⟩ := meets b short w _ got
      · refine Comes.as ?_ (Straight.pass run _)
        refine Comes.as ?_ (Straight.pass rfl _)
        refine Comes.as ?_ (Straight.pass (finish_ok r' (by rw [at_,size,same'])) _)
        exact (Comes.ok (P := fun v => same v w) vw).as (Straight.pass rfl _)
      · exact Comes.stop ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans (passed e))⟩
    · refine (Comes.ok ?_).as (Straight.pass rfl _)
      unfold Section_
      rw [there]
      exact ⟨v,w,rfl,got,is⟩

/-! ## What a file has in each section -/

/-- The part of a file with items that later steps find by their places. Without its section there are none. -/
def Placed {α β : Type} (parts : List WasmLink.Tables.Part) (id : UInt8) (g : Get α) (bytes_ : α → ByteArray) (held : β → List (Nat × α) → Prop)
    (o : β) (ws : List α) : Prop :=
  ∃ at_ : _root_.Array (Nat × α), held o at_.toList ∧ at_.toList.map (·.2) = ws ∧
    (∀ b, parts.lookup id = some b → WasmLink.vec (located g bytes_) b 0 = .ok (at_,b.size)) ∧ (parts.lookup id = none → at_ = #[])

/-- **Bald's sections are those of the module.** -/
structure ModuleHeld (parts : List WasmLink.Tables.Part) (o : bald_wasm_object_sections.Module) (m : WasmLink.Module) : Prop where
  imports : ImportsHeld o.imports m.imports.toList
  functions : List.Forall₂ Same o.functions.val (m.functions.toList.map (·.type))
  tables : List.Forall₂ TableHeld o.tables.val m.tables.toList
  memory : ∀ l, (l ∈ m.memories ∨ ∃ i ∈ m.imports, i.item = .memory l) → l.wide = o.memory64
  /-- Without a memory, Bald takes addresses for 32-bit ones. -/
  narrow : o.memory64 = true → ∃ l, l ∈ m.memories ∨ ∃ i ∈ m.imports, i.item = .memory l
  tags : List.Forall₂ Same o.tags.val m.tags.toList
  globals : Placed parts 6 WasmLink.Tables.globalEntry.get (·.init) GlobalsHeld o.globals m.globals.toList
  code : Placed parts 10 Codec.blob.get id (fun v ws => List.Forall₂ (fun c w => Fresh c w.1 w.2) v.val ws) o.code (m.functions.toList.map (·.body))
  data : Placed parts 11 WasmLink.Tables.dataEntry.get (·.bytes) SegmentsHeld o.data m.data.toList
  start : m.start = none

/-- A section that is there, or the default. -/
theorem default_comes {T α : Type} {d : core.default.Default T} {empty : T} (run : d.default = ok empty) {parts : List WasmLink.Tables.Part} {id : UInt8}
    {c : Codec (_root_.Array α)} {same : T → _root_.Array α → Prop} (none_ : same empty #[]) {what : String} {vs : _root_.Array α}
    (found : c.block.find what (parts.lookup id) = .ok vs) {o : Option T} (held : Section_ parts id c.get same o) :
    ∃ v, core.option.Option.unwrap_or_default d o = ok v ∧ same v vs := by
  unfold Section_ at held
  rcases WasmLink.Parse.find_whole found with ⟨e,rfl⟩ | ⟨b,e,got⟩ <;> rw [e] at held
  · obtain rfl := held
    exact ⟨empty,run,none_⟩
  · obtain ⟨v,w,rfl,got',is⟩ := held
    cases got.symm.trans got'
    exact ⟨v,rfl,is⟩

theorem option_comes {T α : Type} {parts : List WasmLink.Tables.Part} {id : UInt8} {c : Codec (_root_.Array α)} {same : T → _root_.Array α → Prop}
    {what : String} {vs : _root_.Array α} (found : c.block.find what (parts.lookup id) = .ok vs) {o : Option T} (held : Section_ parts id c.get same o) :
    (o = none ∧ vs = #[]) ∨ ∃ v, o = some v ∧ same v vs := by
  unfold Section_ at held
  rcases WasmLink.Parse.find_whole found with ⟨e,rfl⟩ | ⟨b,e,got⟩ <;> rw [e] at held
  · exact .inl ⟨held,rfl⟩
  · obtain ⟨v,w,rfl,got',is⟩ := held
    cases got.symm.trans got'
    exact .inr ⟨v,rfl,is⟩

theorem placed_comes {T α : Type} {d : core.default.Default T} {empty : T} (run : d.default = ok empty) {parts : List WasmLink.Tables.Part} {id : UInt8}
    {c : Codec α} {bytes_ : α → ByteArray} {held : T → List (Nat × α) → Prop} (none_ : held empty []) {what : String} {vs : _root_.Array α}
    (found : c.vec.block.find what (parts.lookup id) = .ok vs) {o : Option T}
    (is : Section_ parts id (WasmLink.vec (located c.get bytes_)) (fun v (ws : _root_.Array (Nat × α)) => held v ws.toList) o) :
    ∃ v, core.option.Option.unwrap_or_default d o = ok v ∧ Placed parts id c.get bytes_ held v vs.toList := by
  unfold Section_ at is
  rcases WasmLink.Parse.find_whole found with ⟨e,rfl⟩ | ⟨b,e,got⟩ <;> rw [e] at is
  · obtain rfl := is
    exact ⟨empty,run,#[],none_,rfl,by rw [e]; exact ⟨fun b h => by (cases h),fun _ => rfl⟩⟩
  · obtain ⟨v,w,rfl,got',is⟩ := is
    obtain ⟨ws,got2,same⟩ := WasmLink.Parse.locate_vec bytes_ got
    cases got'.symm.trans got2
    exact ⟨v,rfl,w,is,same,by rw [e]; exact ⟨fun b' h => by (cases h; exact got'),fun h => by cases h⟩⟩

theorem whole_there {α : Type} {parts : List WasmLink.Tables.Part} {id : UInt8} {c : Codec (_root_.Array α)} {what : String} {vs : _root_.Array α}
    (found : c.block.find what (parts.lookup id) = .ok vs) : ∀ b, parts.lookup id = some b → ∃ w, c.get b 0 = .ok (w,b.size) := by
  intro b e
  rcases WasmLink.Parse.find_whole found with ⟨e',-⟩ | ⟨b',e',got⟩ <;> rw [e] at e' <;> cases e'
  exact ⟨vs,got⟩

theorem placed_there {α : Type} {parts : List WasmLink.Tables.Part} {id : UInt8} {c : Codec α} (bytes_ : α → ByteArray) {what : String} {vs : _root_.Array α}
    (found : c.vec.block.find what (parts.lookup id) = .ok vs) :
    ∀ b, parts.lookup id = some b → ∃ w, WasmLink.vec (located c.get bytes_) b 0 = .ok (w,b.size) := by
  intro b e
  obtain ⟨w,got⟩ := whole_there found b e
  obtain ⟨ws,got,-⟩ := WasmLink.Parse.locate_vec bytes_ got
  exact ⟨ws,got⟩

theorem maybe_there {α : Type} {parts : List WasmLink.Tables.Part} {id : UInt8} {c : Codec α} {what : String} {v : Option α}
    (found : c.block.findMaybe what (parts.lookup id) = .ok v) : ∀ b, parts.lookup id = some b → ∃ w, c.get b 0 = .ok (w,b.size) := by
  intro b e
  rw [e] at found
  have found := WasmLink.label_ok found
  cases got : c.block.get b with
  | error => rw [got] at found; cases found
  | ok w =>
    obtain ⟨⟨w,stop⟩,read,h⟩ := CoreLink.bind_ok.1 got
    obtain ⟨_,fits,h⟩ := CoreLink.bind_ok.1 h
    have : stop = b.size := by simpa [CoreLink.require] using fits
    exact ⟨w,by rw [read,this]⟩

/-- **Bald's sections are those of the module that the Lean linker reads**, or Bald refuses the file. -/
theorem module_comes {f : bald_wasm_object_sections.Frames} {parts : List WasmLink.Tables.Part} (framed : Framed f.ids f.bodies parts)
    (small : ∀ p ∈ parts, p.2.size < 2^32) {customs : _root_.Array WasmLink.Custom} {m : WasmLink.Module}
    (h : WasmLink.Tables.tables (parts.filter (·.1 != 0)) customs = .ok m) :
    Comes (bald_wasm_object_sections.module f) fun o => ModuleHeld parts o m := by
  unfold WasmLink.Tables.tables at h
  simp only [WasmLink.Parse.lookup_kept parts (show (1 : UInt8) ≠ 0 by decide),WasmLink.Parse.lookup_kept parts (show (2 : UInt8) ≠ 0 by decide),
    WasmLink.Parse.lookup_kept parts (show (3 : UInt8) ≠ 0 by decide),WasmLink.Parse.lookup_kept parts (show (4 : UInt8) ≠ 0 by decide),
    WasmLink.Parse.lookup_kept parts (show (5 : UInt8) ≠ 0 by decide),WasmLink.Parse.lookup_kept parts (show (6 : UInt8) ≠ 0 by decide),
    WasmLink.Parse.lookup_kept parts (show (7 : UInt8) ≠ 0 by decide),WasmLink.Parse.lookup_kept parts (show (8 : UInt8) ≠ 0 by decide),
    WasmLink.Parse.lookup_kept parts (show (9 : UInt8) ≠ 0 by decide),WasmLink.Parse.lookup_kept parts (show (10 : UInt8) ≠ 0 by decide),
    WasmLink.Parse.lookup_kept parts (show (11 : UInt8) ≠ 0 by decide),WasmLink.Parse.lookup_kept parts (show (12 : UInt8) ≠ 0 by decide),
    WasmLink.Parse.lookup_kept parts (show (13 : UInt8) ≠ 0 by decide)] at h
  obtain ⟨_,_,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨types,htypes,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨imports,himports,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨signatures,hsignatures,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨tables,htables,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨memories,hmemories,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨tags,htags,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨globals,hglobals,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨exports,hexports,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨start,hstart,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨elements,helements,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨count,hcount,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨bodies,hbodies,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨data,hdata,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨functions,hfunctions,h⟩ := CoreLink.bind_ok.1 h
  obtain ⟨_,counted,h⟩ := CoreLink.bind_ok.1 h
  cases h
  have r2 : raw 2#u8 = 2 := by decide
  have r3 : raw 3#u8 = 3 := by decide
  have r4 : raw 4#u8 = 4 := by decide
  have r5 : raw 5#u8 = 5 := by decide
  have r6 : raw 6#u8 = 6 := by decide
  have r8 : raw 8#u8 = 8 := by decide
  have r10 : raw 10#u8 = 10 := by decide
  have r11 : raw 11#u8 = 11 := by decide
  have r12 : raw 12#u8 = 12 := by decide
  have r13 : raw 13#u8 = 13 := by decide
  unfold bald_wasm_object_sections.module
  refine Comes.then (section_comes framed small 2#u8 (same := fun o (ws : _root_.Array WasmLink.Import) => ImportsHeld o ws.toList) (fun b _ => imports_read _)
    (by rw [r2]; exact whole_there himports)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro i is1
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r2] at is1
  obtain ⟨i,run1,i1⟩ := default_comes (empty := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,none⟩)
    (d := bald_wasm_object_sections.Imports.Insts.CoreDefaultDefault)
    ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))) ⟨.nil,.nil,.nil,.nil,.nil,rfl⟩ himports is1
  refine Comes.as ?_ (Straight.pass run1 _)
  refine Comes.then (section_comes framed small 3#u8 (fun b _ => functions_read _) (by rw [r3]; exact whole_there hsignatures)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro fs is2
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r3] at is2
  obtain ⟨fs,run2,i2⟩ := default_comes (d := alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) rfl .nil hsignatures is2
  refine Comes.as ?_ (Straight.pass run2 _)
  refine Comes.then (section_comes framed small 4#u8 (fun b _ => tables_read _) (by rw [r4]; exact whole_there htables)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro ts is3
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r4] at is3
  obtain ⟨ts,run3,i3⟩ := default_comes (d := alloc.vec.Vec.Insts.CoreDefaultDefault bald_wasm_types.table_type.TableType) rfl .nil htables is3
  refine Comes.as ?_ (Straight.pass run3 _)
  refine Comes.then (section_comes framed small 5#u8 (fun b _ => memory_read _) (by rw [r5]; exact whole_there hmemories)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro mem is4
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r5] at is4
  have i4 := option_comes hmemories is4
  by_cases both : i.memory.isSome = true ∧ mem.isSome = true
  · obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp both.1
    obtain ⟨w',e'⟩ := Option.isSome_iff_exists.mp both.2
    rw [e,e']
    exact Comes.stop ⟨(),(Straight.pass (x := false) rfl _).trans ((Straight.pass (not_ok _) _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _)))⟩
  have one : (if core.option.Option.is_none i.memory = true then ok true else ok (core.option.Option.is_none mem)) = ok true := by
    cases c : i.memory with
    | none => rfl
    | some w =>
      cases c' : mem with
      | none => rfl
      | some w' => exact absurd ⟨by rw [c]; rfl,by rw [c']; rfl⟩ both
  refine Comes.as ?_ (Straight.pass one _)
  refine Comes.as ?_ (Straight.pass (not_ok _) _)
  refine Comes.as ?_ (Straight.pass (x := mem.or i.memory) rfl _)
  refine Comes.as ?_ (Straight.pass (x := (mem.or i.memory).getD false) (by unfold lift core.option.Option.unwrap_or; cases mem.or i.memory <;> rfl) _)
  generalize wideIs : (mem.or i.memory).getD false = wide
  have widths : (∀ l, (l ∈ memories ∨ ∃ i ∈ imports, i.item = .memory l) → l.wide = wide) ∧
      (wide = true → ∃ l, l ∈ memories ∨ ∃ i ∈ imports, i.item = .memory l) := by
    have imported (l : WasmLink.Limits) : (∃ x ∈ imports, x.item = .memory l) ↔ ∃ x ∈ ofSpace .memory imports.toList, x.item = .memory l := by
      constructor
      · rintro ⟨x,mem,e⟩; exact ⟨x,by simp [ofSpace,mem,e,WasmLink.External.space],e⟩
      · rintro ⟨x,mem,e⟩; exact ⟨x,by simpa using (List.mem_filter.mp mem).1,e⟩
    simp only [imported]
    have kept := i1.memory
    rw [← wideIs]
    rcases i4 with ⟨rfl,rfl⟩ | ⟨v,rfl,w,rfl,rfl⟩
    · cases c : i.memory with
      | none => rw [c] at kept; simp only at kept; simp [kept]
      | some u =>
        rw [c] at kept
        obtain ⟨mn,nn,l,single_,rfl⟩ := kept
        simp only [single_]
        refine ⟨?_,fun _ => ⟨l,.inr ⟨_,List.mem_singleton.mpr rfl,rfl⟩⟩⟩
        rintro l' (h | ⟨x,h,e⟩)
        · simp at h
        · obtain rfl : x = _ := by simpa using h
          cases e; rfl
    · have c : i.memory = none := by
        cases c : i.memory with
        | none => rfl
        | some u => exact absurd ⟨by rw [c]; rfl,rfl⟩ both
      rw [c] at kept
      simp only at kept
      simp [kept]
  refine Comes.then (section_comes framed small 13#u8 (fun b _ => tags_read _) (by rw [r13]; exact whole_there htags)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro tg is5
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r13] at is5
  obtain ⟨tg,run5,i5⟩ := default_comes (d := alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) rfl .nil htags is5
  refine Comes.as ?_ (Straight.pass run5 _)
  refine Comes.then (section_comes framed small 6#u8 (fun b _ => globals_read _ ‹_›) (by rw [r6]; exact placed_there (·.init) hglobals)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro gl is6
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r6] at is6
  obtain ⟨gl,run6,i6⟩ := placed_comes (held := GlobalsHeld) (empty := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩)
    (d := bald_wasm_object_sections.Globals.Insts.CoreDefaultDefault)
    ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))) ⟨.nil,.nil,.nil⟩ hglobals is6
  refine Comes.as ?_ (Straight.pass run6 _)
  obtain ⟨o8,known8,is8⟩ := known_first framed 8#u8
  refine Comes.as ?_ (Straight.pass known8 _)
  refine Comes.as ?_ (Straight.pass (not_ok _) _)
  rw [r8] at is8
  cases o8 with
  | some b => exact Comes.stop ⟨(),(ite_eq_left rfl).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))⟩
  | none =>
  have begins : start = none := by
    rw [← is8] at hstart
    cases hstart; rfl
  refine Comes.as ?_ (ite_eq_right (by decide))
  refine Comes.then (section_comes framed small 10#u8 (fun b _ => bodies_read _ ‹_›) (by rw [r10]; exact placed_there id hbodies)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro cs is7
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r10] at is7
  obtain ⟨cs,run7,i7⟩ := placed_comes (held := fun (v : alloc.vec.Vec Part) ws => List.Forall₂ (fun c w => Fresh c w.1 w.2) v.val ws)
    (empty := alloc.vec.Vec.new Part)
    (d := alloc.vec.Vec.Insts.CoreDefaultDefault Part) rfl .nil hbodies is7
  refine Comes.as ?_ (Straight.pass run7 _)
  refine Comes.then (section_comes framed small 11#u8 (fun b _ => segments_read _ ‹_› wide) (by rw [r11]; exact placed_there (·.bytes) hdata)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro ds is9
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r11] at is9
  obtain ⟨ds,run9,i9⟩ := placed_comes (held := SegmentsHeld) (empty := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩)
    (d := bald_wasm_object_sections.Segments.Insts.CoreDefaultDefault)
    ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))) ⟨.nil,.nil,rfl,rfl⟩ hdata is9
  refine Comes.as ?_ (Straight.pass run9 _)
  refine Comes.then (section_comes framed small 12#u8 (fun b _ => (u32_reads _).meets) (by rw [r12]; exact maybe_there hcount)) ?_ (fun e => ⟨_,(Straight.pass rfl _).trans (passed e)⟩)
  intro n is10
  refine Comes.as ?_ (Straight.pass rfl _)
  dsimp only
  rw [r12] at is10
  obtain ⟨yes,test⟩ : ∃ yes, core.option.Option.is_none_or bald_wasm_object_sections.module.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32Bool n ds.chunks = ok yes := by
    cases n with
    | none => exact ⟨_,rfl⟩
    | some v => exact ⟨_,Straight.pass rfl _⟩
  refine Comes.as ?_ (Straight.pass test _)
  refine Comes.as ?_ (Straight.pass (not_ok _) _)
  cases yes with
  | false => exact Comes.stop ⟨(),(ite_eq_left rfl).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))⟩
  | true =>
  refine Comes.as (Comes.ok ?_) (ite_eq_right (by decide))
  have pair : functions.toList.map (·.type) = signatures.toList ∧ functions.toList.map (·.body) = bodies.toList := by
    unfold WasmLink.Tables.functions at hfunctions
    obtain ⟨_,sized,made⟩ := CoreLink.bind_ok.1 hfunctions
    have sized : signatures.toList.length = bodies.toList.length := by simpa [CoreLink.require] using sized
    cases made
    rw [Array.toList_zipWith]
    exact ⟨List.ext_getElem (by simp at sized ⊢; omega) (by intros; simp),List.ext_getElem (by simp at sized ⊢; omega) (by intros; simp)⟩
  exact ⟨i1,by rw [pair.1]; exact i2,i3,widths.1,widths.2,i5,i6,by rw [pair.2]; exact i7,i9,begins⟩

/-- The same from the bytes after the header. -/
theorem sections_read (b : Slice Std.U8) {parts : _root_.Array WasmLink.Tables.Part} (found : WasmLink.Tables.frames.get (bytes b.val) = .ok parts)
    {customs : _root_.Array WasmLink.Custom} {m : WasmLink.Module} (h : WasmLink.Tables.tables (parts.toList.filter (·.1 != 0)) customs = .ok m) :
    Comes (bald_wasm_object_sections.frames b) fun f => Framed f.ids f.bodies parts.toList ∧
      Comes (bald_wasm_object_sections.module f) fun o => ModuleHeld parts.toList o m := by
  obtain ⟨x,run,⟨f,rfl,framed⟩ | no⟩ := frames_read b found
  · exact ⟨_,run,.inl ⟨f,rfl,framed,module_comes framed (WasmLink.Parse.frames_small found) h⟩⟩
  · exact ⟨_,run,.inr no⟩

#print axioms sections_read
end WasmParse
