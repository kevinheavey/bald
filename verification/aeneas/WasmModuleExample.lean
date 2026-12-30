import WasmModuleRun
import WasmSectionTidy
import WasmExportClaim

/-! What the proofs say of the module of WasmModuleRun.lean. It comes from one file with an empty function `f`, a variable `x` and a global
that starts with 7. The link exports `f` and `x`, and the address of `f` is taken. -/
open Aeneas Aeneas.Std Result bald_wasm_image_sections LinkBytes ParseRun WasmModuleRun
open WasmLink.Meaning (Link Image Assigned Selected)
namespace WasmModuleExample

def seven_ : ByteArray := ⟨#[65,7,11]⟩
def there : ByteArray := ⟨#[65,128,8,11]⟩
def body : ByteArray := ⟨#[0,11]⟩
def variable' : ByteArray := ⟨#[42,0,0,0]⟩

def object_ : WasmLink.ObjectFile where
  path := "a.o"
  module := {
    types := #[⟨[],[]⟩]
    functions := #[⟨0,body⟩]
    globals := #[⟨⟨.i32,false⟩,seven_⟩]
    data := #[⟨.active 0 (WasmLink.Tables.expression [.i32 0]),variable'⟩] }
  symbols := #[⟨"f",.func,.index 0,none,0⟩,⟨"x",.data,.data 0 0 4,none,0⟩]
  segments := #[⟨".data.x",2,0⟩]
  code := #[#[]]
  data := #[#[]]
  custom := #[]
  comdats := []
  inits := []
  features := []

def link : WasmLink.Meaning.Link where
  options := {entry := none, exports := ["f","x"]}
  files := #[object_]
  listed := [0]
  direct := [0]
  groups := {}
  chosen := (({} : Std.HashMap String WasmLink.Meaning.Row).insert "f" (0,0)).insert "x" (0,1)

/-- The table's first entry is 1, since 0 is null. The stack is below 1024. -/
def out : WasmLink.Module where
  types := #[⟨[],[]⟩]
  functions := #[⟨0,body⟩]
  tables := #[⟨.ref true (-16),⟨2,some 2,false,false,none⟩⟩]
  memories := #[⟨2,none,false,false,none⟩]
  globals := #[⟨⟨.i32,true⟩,there⟩,⟨⟨.i32,false⟩,seven_⟩,⟨⟨.i32,false⟩,there⟩]
  exports := #[⟨"memory",.memory,0⟩,⟨"f",.func,0⟩,⟨"x",.global,2⟩]
  elements := #[⟨.active 0 ⟨#[65,1,11]⟩,WasmLink.Tables.functionType,#[WasmLink.Tables.functionRef 0]⟩,
    ⟨.declared,WasmLink.Tables.functionType,#[WasmLink.Tables.functionRef 0]⟩]
  data := #[⟨.active 0 there,variable'⟩]

theorem globals_ : out.globals = WasmTail.moduleGlobals (vec [stack,seven,variable_]).val := by
  rw [show (vec [stack,seven,variable_]).val = _ from Slice.from_val _ _]
  unfold WasmTail.moduleGlobals stack seven variable_
  simp only [List.map_cons,List.map_nil,show ∀ (l : List Std.U8) h, (vec l h).val = l from fun l h => Slice.from_val l h]
  rw [show WasmValues.global 383#u32 = ⟨.i32,true⟩ by decide +kernel,show WasmValues.global 127#u32 = ⟨.i32,false⟩ by decide +kernel]
  rfl
theorem exports_ : out.exports = WasmTail.moduleExports rows.val := by
  rw [show rows.val = _ from Slice.from_val _ _]
  decide +kernel
theorem imports_ : WasmTableEntries.Imported out [] := by with_unfolding_all rfl

/-! ### The table -/

def table : elements.Elements := ⟨slice [],slice [0#u64],some 0#u32,false,false⟩
def filled : List WasmLink.Element := [WasmElementSection.active 0 ⟨#[65,1,11]⟩ [0#u64]]

theorem taken_ : WasmElementSection.Taken table (slice []) input.patcher filled := by
  refine .inr ⟨by simp [table,slice],0#u32,vec [65#u8,1#u8,11#u8],rfl,?_,by simp [table,slice],?_⟩
  · unfold table; goes
  · rw [show (vec [65#u8,1#u8,11#u8]).val = _ from Slice.from_val _ _,show table.functions.val = _ from Slice.from_val _ _]; rfl

theorem pic : bald_wasm_options.Options.pic input.patcher.opts = ok (WasmLink.Meaning.isMovable out) := by
  rw [show WasmLink.Meaning.isMovable out = false by with_unfolding_all rfl]
  goes

theorem functions_ : table.functions.val = [0#u64] := Slice.from_val _ _

/-- **Entry 1 of the table has the function**, and the segment fits. -/
theorem table_filled : WasmLink.Meaning.entryAt out 0 1 = some 0 ∧
    ∀ s ∈ out.elements, WasmLink.Meaning.Idle s ∨ WasmLink.Meaning.Lands out (WasmLink.Meaning.tableSize out) s.items.size s.placement := by
  obtain ⟨-,entries,fits⟩ := WasmTableEntries.entries_exact taken_ (cs := []) (rest := [WasmElementSection.declared 1]) (m := out) (by with_unfolding_all rfl)
    (by intro c mem t o e; obtain rfl := List.mem_singleton.mp mem; cases e) (by simp [slice]) (by rw [show (slice ([] : List WasmElementSection.Import)).val = _ from Slice.from_val _ _]; exact imports_)
    pic (fun e => by cases (show WasmLink.Meaning.isMovable out = false by with_unfolding_all rfl).symm.trans e)
  refine ⟨?_,fits fun t is => ?_⟩
  · obtain ⟨t,is,at_⟩ := entries 0 0#u64 (by rw [functions_]; rfl)
    cases is
    rw [show WasmLink.Meaning.isMovable out = false by with_unfolding_all rfl] at at_
    exact at_
  · cases is
    rw [functions_]
    with_unfolding_all decide

/-- **Both segments are well typed**: the one that fills the table, and the one that declares the function. -/
theorem segments_valid : (WasmElementSection.active 0 ⟨#[65,1,11]⟩ [0#u64]).Valid (out.context false) ∧ (WasmElementSection.declared 1).Valid (out.context false) := by
  refine ⟨WasmSectionTidy.taken_valid taken_ (fun x mem => ?_) (by simp [slice]) (by rw [show (slice ([] : List WasmElementSection.Import)).val = _ from Slice.from_val _ _]; exact imports_)
    (by rw [functions_]; simp; with_unfolding_all decide) ⟨fun t is => ?_,by simp [slice]⟩ _ (.head _),
    WasmSectionTidy.declared_valid (Array.mem_toList_iff.mp (by with_unfolding_all exact .tail _ (.head _))) (by with_unfolding_all decide) (by decide)⟩
  · obtain rfl := List.mem_singleton.mp mem; exact Array.mem_toList_iff.mp (by with_unfolding_all exact .head _)
  · cases is; exact ⟨_,by with_unfolding_all rfl,by with_unfolding_all rfl,by with_unfolding_all rfl⟩

/-! ### The globals -/

theorem pointer : addresses.pointer_type.val = if addresses.memory64 then 0x7e else 0x7f := rfl

/-- The stack pointer is well typed. -/
theorem stack_valid : WasmLink.Global.Valid (out.context false) 0 ⟨⟨.i32,true⟩,there⟩ := by
  have valid := WasmSectionTidy.made_valid made pointer (out.context false) 0 (k := 0) (g := stack) (by
    rw [show (vec [stack,seven]).val = _ from Slice.from_val _ _]; rfl) (.inl (by decide +kernel))
  exact valid

theorem objects_ : bald_wasm_object.numbering.FinalInputs.objects rest.patcher.inputs = ok (vec [file]) := rfl
theorem rows_ : bald_wasm_object.numbering.FinalInputs.rows rest.patcher.inputs = ok (slice [vec [0#u32]]) := rfl
theorem patched_ {source} : bald_wasm_patch.PatchSource.patch source rest.code_offsets = ok (.Ok (vec [65#u8,7#u8,11#u8])) := rfl

/-- What the reader of objects says of the global. -/
theorem read : WasmGlobalSpace.Reads rest.patcher rest.code_offsets (0#usize,0#usize) ⟨⟨.i32,false⟩,seven_⟩ where
  type := by
    intro objects o ty rows row ty' h1 h2 h3 h4 h5 h6
    cases Result.ok_injective (objects_.symm.trans h1)
    cases Result.ok_injective (rows_.symm.trans h4)
    rw [show (vec [file]).val = _ from Slice.from_val _ _] at h2
    rw [show (slice [vec [0#u32]]).val = _ from Slice.from_val _ _] at h5
    cases h2
    cases h5
    rw [show file.global_types.val = _ from Slice.from_val _ _] at h3
    cases h3
    have : bald_wasm_value_types.remap_value 127#u32 (vec [0#u32]).deref = ok (.Ok 127#u32) := by goes
    cases Result.ok_injective (this.symm.trans h6)
    decide +kernel
  refs := by
    intro objects o refs h1 h2 h3
    cases Result.ok_injective (objects_.symm.trans h1)
    rw [show (vec [file]).val = _ from Slice.from_val _ _] at h2
    cases h2
    rw [show file.global_refs.val = _ from Slice.from_val _ _] at h3
    cases h3
    exact Slice.from_val _ _
  init := by
    intro source patched h1 h2
    cases Result.ok_injective (patched_.symm.trans h2)
    rw [show (vec [65#u8,7#u8,11#u8]).val = _ from Slice.from_val _ _]
    exact .inl (by with_unfolding_all exact ⟨rfl,rfl⟩)

def image : WasmLink.Meaning.Image where
  place := (((({} : Std.HashMap WasmLink.Meaning.Thing Nat).insert (.func 0 0) 0).insert (.data 0 0 0) 1024).insert (.global 0 0) 1).insert (.slot (.func 0 0)) 1
  live := [0]
  tableBase := 1
  stackTop := some 1024

/-- **The file's global has number 1**, behind the stack pointer. -/
theorem global_there : link.Placed out image 1 (.global 0 0) := by
  have placed := WasmGlobalSpace.global_placed made (m := out) (imports := []) imports_ (more := [variable_]) (by
    rw [globals_,show (vec [stack,seven,variable_]).val = _ from Slice.from_val _ _,show (vec [stack,seven]).val = _ from Slice.from_val _ _]; rfl)
    (l := link) (im := image) (f := 0) (i := 0) (k := 0) (r := (0#usize,0#usize)) (o := object_) (g := ⟨⟨.i32,false⟩,seven_⟩) rfl (by with_unfolding_all rfl) (by
      rw [show rest.live_globals.val = _ from Slice.from_val _ _]; rfl) read
  have one : rest.synthetic_globals.val.length = 1 := by rw [show rest.synthetic_globals.val = _ from Slice.from_val _ _]; rfl
  rw [one] at placed
  exact placed

/-! ### The exports -/

/-- Bald keeps the file as its object 0, and each symbol stands for itself. -/
def selected : WasmLink.Meaning.Selected := ⟨id,fun _ => none,id,fun _ => none⟩
def assigned : WasmLink.Meaning.Assigned where
  item k r := if r = (0,0) then match k with | .func => some 0 | .global => some 1 | _ => none else none
  data r := if r = (0,0) then some 1024 else none
  string _ _ _ := none
  made _ := none
  outside _ _ _ := none
  slot t := if t = .func 0 0 then some 1 else none
  command _ := none
  value r := if r = (0,0) then some 0 else if r = (0,1) then some 1024 else none
  live := [0]
  table := 0
  tableBase := 1
  threadBase := 0
  threadSize := 0
  threadAlign := 0
  stackTop := some 1024

theorem around : WasmExportClaim.Around out addresses (vec [stack,seven,variable_]).val where
  globals := globals_
  imported := by with_unfolding_all rfl
  wide := by with_unfolding_all rfl
  pointer := rfl
  few := by rw [show (vec [stack,seven,variable_]).val = _ from Slice.from_val _ _]; decide

theorem symbol_f : link.symbol? (0,0) = some ⟨"f",.func,.index 0,none,0⟩ := by with_unfolding_all rfl
theorem symbol_x : link.symbol? (0,1) = some ⟨"x",.data,.data 0 0 4,none,0⟩ := by with_unfolding_all rfl
theorem chosen_f : link.chosen["f"]? = some (0,0) := by
  unfold link
  simp only [Std.HashMap.getElem?_insert]
  rfl
theorem chosen_x : link.chosen["x"]? = some (0,1) := by simp [link]
theorem exported_f : link.exported "f" = [.thing (.func 0 0) 0] := by
  unfold WasmLink.Meaning.Link.exported
  rw [chosen_f,show link.chosen.contains "f" = true by simp [link]]
  with_unfolding_all rfl
theorem exported_x : link.exported "x" = [.thing (.data 0 0 0) 0] := by
  unfold WasmLink.Meaning.Link.exported
  rw [chosen_x,show link.chosen.contains "x" = true by simp [link]]
  with_unfolding_all rfl
theorem referent_of {l : WasmLink.Meaning.Link} {f i o s r d} (file_ : l.files[f]? = some o) (symbol : o.symbols[i]? = some s) (global : WasmLink.Meaning.Symbol.isLocal s = false)
    (chosen : l.chosen[l.options.means s.name]? = some r) (there : l.symbol? r = some d) (kind : d.kind = s.kind) : l.referent f i = l.definition r.1 d := by
  unfold WasmLink.Meaning.Link.referent
  rw [file_]
  show (do
    let s ← WasmLink.Meaning.must o.symbols[i]? _
    _) = _
  rw [symbol]
  show (if WasmLink.Meaning.Symbol.isLocal s = true then _ else _) = _
  rw [global,chosen]
  show (do
    let d ← WasmLink.Meaning.must (l.symbol? r) _
    _) = _
  rw [there]
  show (do
    CoreLink.require (decide (d.kind = s.kind)) _
    _) = _
  rw [kind]
  simp [CoreLink.require]
  rfl
theorem referent_f : link.referent 0 0 = .ok (.thing (.func 0 0) 0) :=
  (referent_of (o := object_) (s := ⟨"f",.func,.index 0,none,0⟩) rfl rfl (by decide +kernel) ((congrArg (link.chosen[·]?) (show link.options.means "f" = "f" by decide +kernel)).trans chosen_f) symbol_f rfl).trans rfl
theorem referent_x : link.referent 0 1 = .ok (.thing (.data 0 0 0) 0) :=
  (referent_of (o := object_) (s := ⟨"x",.data,.data 0 0 4,none,0⟩) rfl rfl (by decide +kernel) ((congrArg (link.chosen[·]?) (show link.options.means "x" = "x" by decide +kernel)).trans chosen_x) symbol_x rfl).trans
    (by with_unfolding_all rfl)

/-- No other symbol means anything. -/
theorem referents {f i r} (h : link.referent f i = .ok r) : (f = 0 ∧ i = 0 ∧ r = .thing (.func 0 0) 0) ∨ (f = 0 ∧ i = 1 ∧ r = .thing (.data 0 0 0) 0) := by
  match f, i with
  | 0, 0 => exact .inl ⟨rfl,rfl,by rw [referent_f] at h; cases h; rfl⟩
  | 0, 1 => exact .inr ⟨rfl,rfl,by rw [referent_x] at h; cases h; rfl⟩
  | 0, i+2 => exact absurd h (by rw [show link.referent 0 (i+2) = .error _ from rfl]; nofun)
  | f+1, _ => exact absurd h (by rw [show link.referent (f+1) _ = .error _ from rfl]; nofun)

theorem required_ : link.required = ["memory","f","x"] := by
  have asked {n : String} {r s} (h : link.chosen[n]? = some r) (h' : link.symbol? r = some s) (none_ : link.namesOf r s = [n]) : link.asked n = [n] := by
    unfold WasmLink.Meaning.Link.asked
    rw [h]
    show (match (link.symbol? r).map (r,·) with | some (r,s) => link.namesOf r s | none => [n]) = _
    rw [h']
    exact none_
  have f_ := asked chosen_f symbol_f (by with_unfolding_all rfl)
  have x_ := asked chosen_x symbol_x (by with_unfolding_all rfl)
  have there_f : link.chosen.contains "f" = true := by simp [link]
  have there_x : link.chosen.contains "x" = true := by simp [link]
  have lent (n : String) : link.lent n = false := by
    unfold WasmLink.Meaning.Link.lent
    rw [show link.supplied.contains n = false by simp [link]]; rfl
  have absent {n : String} (h : link.chosen.contains n = true) : link.absent n = false := by
    unfold WasmLink.Meaning.Link.absent
    rw [h]; rfl
  have plain (s : WasmLink.Symbol) (r : WasmLink.Meaning.Row) (flags : s.flags = 0) : (if (!link.defines r) = true ∨ WasmLink.Meaning.Symbol.isLocal s = true ∨ link.chosen[s.name]? ≠ some r then []
      else if WasmLink.Meaning.Symbol.exported s = true ∨ link.options.exportAll = true ∨ link.options.exportDynamic = true ∧ (!WasmLink.Meaning.Symbol.hidden s) = true then
        link.namesOf r s else []) = [] := by
    split
    · rfl
    · simp [WasmLink.Meaning.Symbol.exported,flags,link]
  unfold WasmLink.Meaning.Link.required
  rw [show link.rows = [(0,0),(0,1)] from rfl,show link.options.exports = ["f","x"] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,symbol_f,symbol_x,plain ⟨"f",.func,.index 0,none,0⟩ _ rfl,plain ⟨"x",.data,.data 0 0 4,none,0⟩ _ rfl,
    List.filter_cons,List.filter_nil,lent,absent there_f,absent there_x]
  simp only [show link.options.memoryNames = ["memory"] from rfl,show link.options.entry = none from rfl,show link.options.exportAll = false from rfl,
    show link.options.ignoreExports = false from rfl,show link.options.exportsIfDefined = [] from rfl]
  simp [f_,x_]

theorem at_ (t : WasmLink.Meaning.Thing) : image.at t = if .slot (.func 0 0) = t then some 1 else if .global 0 0 = t then some 1 else if .data 0 0 0 = t then some 1024 else
    if .func 0 0 = t then some 0 else none := by
  unfold WasmLink.Meaning.Image.at image
  simp only [Std.HashMap.getElem?_insert]
  simp

theorem fits : assigned.Fits selected link image where
  number t := by
    rw [at_]
    have none_ {k : WasmLink.SymbolKind} {f i : Nat} (h : ¬(f = 0 ∧ i = 0)) : WasmLink.Meaning.Assigned.number.item assigned selected link k f i = none := by
      match f, i with
      | 0, 0 => exact absurd ⟨rfl,rfl⟩ h
      | f+1, _ => rfl
      | 0, i+1 => cases k <;> rfl
    cases t with
    | data f s p =>
      match f, s with
      | f+1, _ => rfl
      | 0, s+1 => cases s <;> rfl
      | 0, 0 => cases p <;> with_unfolding_all rfl
    | outside | made | command => rfl
    | slot t => simp [WasmLink.Meaning.Assigned.number,assigned,eq_comm]
    | func f i =>
      by_cases h : f = 0 ∧ i = 0
      · obtain ⟨rfl,rfl⟩ := h; rfl
      · rw [show assigned.number selected link (.func f i) = none from none_ h]; simp [eq_comm,h]
    | global f i =>
      by_cases h : f = 0 ∧ i = 0
      · obtain ⟨rfl,rfl⟩ := h; rfl
      · rw [show assigned.number selected link (.global f i) = none from none_ h]; simp [eq_comm,h]
    | table f i =>
      by_cases h : f = 0 ∧ i = 0
      · obtain ⟨rfl,rfl⟩ := h; rfl
      · rw [show assigned.number selected link (.table f i) = none from none_ h]; simp
    | tag f i =>
      by_cases h : f = 0 ∧ i = 0
      · obtain ⟨rfl,rfl⟩ := h; rfl
      · rw [show assigned.number selected link (.tag f i) = none from none_ h]; simp
  live := rfl
  table := rfl
  tableBase := rfl
  threadBase := rfl
  threadSize := rfl
  threadAlign := rfl
  stackTop := rfl
  means := by
    intro f i t offset v n h _ value at__
    rw [at_] at at__
    rcases referents h with ⟨rfl,rfl,r⟩ | ⟨rfl,rfl,r⟩ <;> cases r <;> cases value <;> cases at__ <;> rfl
  there := by
    intro f i t offset h _ _ _
    rw [at_]
    rcases referents h with ⟨rfl,rfl,r⟩ | ⟨rfl,rfl,r⟩ <;> cases r <;> rfl
  fixed := by
    intro f i n v h
    rcases referents h with ⟨rfl,rfl,r⟩ | ⟨rfl,rfl,r⟩ <;> cases r
  null := by
    intro f i s v _ _ h
    rcases referents h with ⟨rfl,rfl,r⟩ | ⟨rfl,rfl,r⟩ <;> cases r

theorem unwrapped : link.wrapsCommands image.live image.has = false := by
  have none_ : link.destructors = none := by
    unfold WasmLink.Meaning.Link.destructors
    rw [show link.chosen["__wasm_call_dtors"]? = none by simp [link]]; rfl
  have empty : link.running image.live image.has = [] := by with_unfolding_all rfl
  unfold WasmLink.Meaning.Link.wrapsCommands
  rw [none_,empty]; simp

/-- Nothing sets the globals later. -/
theorem holds {n : Nat} {a} (value : WasmLink.Meaning.Effects.global? {} out n = some a) : (WasmLink.Meaning.startup out).global? out n = some a := value
theorem starts : WasmLink.Meaning.Effects.global? {} out 1 = some ⟨.fixed,7⟩ ∧ WasmLink.Meaning.Effects.global? {} out 2 = some ⟨.fixed,1024⟩ := by
  unfold WasmLink.Meaning.Effects.global?
  simp only [Std.HashMap.getElem?_empty]
  constructor <;> with_unfolding_all rfl
theorem interface : bald_wasm_output_kind.memory.Interface.export (core.convert.AsRefBox Str) rest.patcher.opts.memory_interface = ok (some (toStr "memory")) := by goes
theorem unexported : bald_wasm_output_kind.table.Policy.exported rest.patcher.opts.table rest.patcher.opts.export_all = ok false := by goes

/-- **The exports mean `f` and `x`**, and are all that the options ask for. -/
theorem exported : WasmLink.Meaning.Exports {options := link.options} link image out := by
  refine WasmExportClaim.exports_right (n := assigned) (x := selected) chosen around exports_ fun memory own asked table runtime symbols c same_ => ?_
  obtain ⟨v,objects,rfl_⟩ := c.objects
  cases Result.ok_injective (objects_.symm.trans objects)
  cases Result.ok_injective (interface.symm.trans c.interface)
  cases Result.ok_injective (unexported.symm.trans c.exported)
  have no_table := c.owned
  simp only [Bool.false_eq_true,ite_false] at no_table
  subst no_table
  refine ⟨{
    fits
    base := by rw [same_]; rfl
    symbols := ?_
    fixed := ?_
    memory := ?_
    all := rfl
    made := by intro n k i mem; cases mem
    flag := by intro address _ h; cases h
    internal := by intro h; cases h
    relocates := by intro h; cases h
    runtime := by intro e k i n s mem; cases mem },{
    required := ?_
    table := by intro h; cases h }⟩
  · intro e mem o y v ho hy hv
    rw [c.wrappers]
    rw [rfl_,show (alloc.vec.Vec.deref (vec [file])).val = (vec [file]).val by simp [alloc.vec.Vec.deref],show (vec [file]).val = _ from Slice.from_val _ _] at ho
    rw [show input.exports.entries = [("f",(0#usize,0#usize)),("x",(0#usize,1#usize))] from rfl] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · cases ho
      rw [show file.symbols.val = _ from Slice.from_val _ _] at hy
      cases hy
      cases Result.ok_injective (show ok (some 0#u64) = _ from hv)
      refine .inr ⟨0,0,_,_,symbol_f,referent_f,?_,rfl,rfl,?_,?_,by nofun,by nofun,by nofun,by nofun,by nofun⟩
      · rw [show CoreLink.named ("f",0#usize,0#usize).1 = "f" by decide +kernel,exported_f]; exact .head _
      · intro g j _; rw [unwrapped]; rfl
      · intro g j _ h; cases unwrapped.symm.trans h
    · cases ho
      rw [show file.symbols.val = _ from Slice.from_val _ _] at hy
      cases hy
      cases Result.ok_injective (show ok (some 1024#u64) = _ from hv)
      refine .inr ⟨0,1,_,_,symbol_x,referent_x,?_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [show CoreLink.named ("x",0#usize,1#usize).1 = "x" by decide +kernel,exported_x]; exact .head _
      · nofun
      · nofun
      · nofun
      · rintro t offset ⟨⟩ _; with_unfolding_all rfl
      · nofun
      · intro h; exact absurd h (by decide +kernel)
      · rintro g i p offset ⟨⟩; rw [at_]; rfl
  · rintro n v ⟨g,at_,type,value⟩
    match n with
    | 0 => cases at_; cases type
    | 1 =>
      cases at_
      cases (show WasmLink.Meaning.constant? seven_ = some 7 by with_unfolding_all rfl).symm.trans value
      exact ⟨holds starts.1,_,rfl,by with_unfolding_all rfl⟩
    | 2 =>
      cases at_
      cases (show WasmLink.Meaning.constant? there = some 1024 by with_unfolding_all rfl).symm.trans value
      exact ⟨holds starts.2,_,rfl,by with_unfolding_all rfl⟩
    | n+3 => cases at_
  · intro n s is named
    cases is
    rw [WasmExportClaim.named_str named]
    decide +kernel
  · rw [required_]
    intro n mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inr ⟨"memory",by decide +kernel,.inl ⟨_,rfl,by unfold WasmExportOwn.Named; decide +kernel⟩⟩
    · exact .inl ⟨("f",0#usize,0#usize),.head _,by decide +kernel⟩
    · exact .inl ⟨("x",0#usize,1#usize),.tail _ (.head _),by decide +kernel⟩

/-! ### The file -/

open WasmLink.Tables (Laid Frame Fits customParts)

def code : ByteArray := ⟨#[1,2,0,11]⟩
def data : ByteArray := ⟨#[1,0,65,128,8,11,4,42,0,0,0]⟩

theorem laid : Laid (bytes (vec early (by simp [early]; scalar_tac)).val) (customParts [] ++ WasmLink.Tables.early out) := by
  refine ⟨[.plain 1 ⟨#[1,96,0,0]⟩,.plain 3 ⟨#[1,0]⟩,.plain 4 ⟨#[1,112,1,2,2]⟩,.plain 5 ⟨#[1,0,2]⟩],?_,?_,?_⟩
  · intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact Frame.plain_good (by decide +kernel)
  · rw [show (vec early (by simp [early]; scalar_tac)).val = _ from Slice.from_val _ _]; decide +kernel
  · with_unfolding_all rfl

theorem whole : Fits out (some 1) (some code) (some data) := by
  constructor
  all_goals first | decide +kernel | with_unfolding_all rfl

theorem offset_ : elements.Elements.offset (WasmSectionSteps.segments input) (alloc.vec.Vec.deref input.global_imports) input.patcher = ok (.Ok (vec [65#u8,1#u8,11#u8])) := by
  unfold WasmSectionSteps.segments
  goes

theorem declares : elements.declares_functions input.patcher = ok true := by goes

/-- The count of data segments comes last. -/
theorem counted : ∃ p, ∀ q, write_data_count 1#u32 true (vec (early ++ later) (by simp [early,later]; scalar_tac)) q =
    ok (vec (early ++ later ++ [12#u8,1#u8,1#u8]) (by simp [early,later]; scalar_tac),p) := by
  refine ⟨vec [1#u8],fun q => ?_⟩
  goes

theorem same_rest : ({input with exports := rest.exports, runtime_exports := rest.runtime_exports} : Input) = rest := rfl
theorem same_addresses : WasmSectionSteps.addresses input (UScalar.cast .U32 (alloc.vec.Vec.len input.global_imports)) = WasmModuleRun.addresses := by
  unfold WasmSectionSteps.addresses WasmModuleRun.addresses
  rw [show UScalar.cast .U32 (alloc.vec.Vec.len input.global_imports) = 0#u32 from UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq,show (alloc.vec.Vec.len input.global_imports).val = 0 from rfl]; rfl)]
  rfl

/-- What `emit` has chosen is what WasmModuleRun.lean says. -/
theorem same_choice {gs0 gs : alloc.vec.Vec WasmExportRow.Global} {rows' : alloc.vec.Vec WasmExportRow.Row}
    (h3 : make_globals {input with exports := rest.exports, runtime_exports := rest.runtime_exports}
      (WasmSectionSteps.addresses input (UScalar.cast .U32 (alloc.vec.Vec.len input.global_imports))) = ok (.Ok gs0))
    (h4 : choose_exports {input with exports := rest.exports, runtime_exports := rest.runtime_exports} input.exports input.runtime_exports
      (WasmSectionSteps.addresses input (UScalar.cast .U32 (alloc.vec.Vec.len input.global_imports))) gs0 = ok (.Ok rows',gs)) : gs = vec [stack,seven,variable_] ∧ rows' = rows := by
  rw [same_rest,same_addresses] at h3 h4
  rw [made] at h3
  have e := Result.ok_injective h3
  injection e with e
  subst e
  rw [chosen] at h4
  obtain ⟨e,rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
  injection e with e
  exact ⟨rfl,e.symm⟩

/-- **The bytes that Bald writes are an encoding of the module**, with the first sections before them and code and data behind them. -/
theorem written {s : WasmLink.Settings} : ∃ o p seen, emit input (vec early (by simp [early]; scalar_tac)) (vec []) = ok (.Ok seen,o,p) ∧
    ∃ o' p', write_data_count 1#u32 true o p = ok (o',p') ∧
      WasmLink.Meaning.Encoded s link out ⟨0,#[2],WasmLink.Meaning.partStarts (link.joins s.strip)⟩ (bytes o'.val ++ WasmFileWhole.frame 10 (some code) ++ WasmFileWhole.frame 11 (some data)) := by
  obtain ⟨p,run⟩ := emitted
  obtain ⟨p',count⟩ := counted
  refine ⟨_,_,_,run,_,_,count p,?_⟩
  obtain ⟨exports1,bm,runtime,bs,gs0,gs,rows',d,a,h1,h2,h3,h4,h5,h6,all_⟩ := WasmFileWhole.file_encoded run (count p) (by decide +kernel)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (taken.1.symm.trans h1))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (taken.2.symm.trans h2))
  obtain ⟨rfl,rfl⟩ := same_choice h3 h4
  clear h1 h2 h3 h4
  obtain rfl := Result.ok_injective (declares.symm.trans h5)
  have a_ : a = filled := by
    rcases h6 with ⟨no,_⟩ | ⟨_,t,v,is,off,_,rfl⟩
    · rw [show (WasmSectionSteps.segments input).functions.val = [0#u64] from Slice.from_val _ _] at no; cases no
    · cases is
      have e := Result.ok_injective (offset_.symm.trans off)
      injection e with e
      subst e
      rw [show (WasmSectionSteps.segments input).functions.val = [0#u64] from Slice.from_val _ _,show (vec [65#u8,1#u8,11#u8]).val = _ from Slice.from_val _ _]
      rfl
  subst a_
  have out_ : (vec (early ++ later) (by simp [early,later]; scalar_tac)).val.length ≤ 100 := by rw [show (vec (early ++ later) _).val = _ from Slice.from_val _ _]; decide
  refine all_ (before := []) (after := []) (cs := []) (total := 100) laid ?_ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ h => ?_) whole ?_ ?_ rfl ?_
  · exact .nil
  · refine ⟨?_,?_,?_,by decide,?_⟩
    · rw [show (vec [stack,seven,variable_]).val = _ from Slice.from_val _ _]
      intro g mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> exact .inl (by decide)
    · rw [show rows.val = _ from Slice.from_val _ _]
      intro r mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> decide +kernel
    · rw [show rows.val = _ from Slice.from_val _ _,show (vec [stack,seven,variable_]).val = _ from Slice.from_val _ _]; decide
    · rw [← globals_,← exports_]
      with_unfolding_all decide +kernel
  · rw [show (vec early _).val = _ from Slice.from_val _ _]; exact Nat.le_trans (show _ ≤ 1000 by decide) (by scalar_tac)
  · scalar_tac
  · exact globals_
  · exact exports_
  · rfl
  · with_unfolding_all rfl
  · rintro c ⟨⟩; decide +kernel
  · rintro c ⟨⟩; decide +kernel
  · rw [show customParts [] = [] from rfl,List.append_nil]; exact h
  · rfl
  · with_unfolding_all rfl
  · refine .inr ⟨_,rfl,rfl,?_⟩
    intro y mem
    rw [show (#[2] : Array Nat).toList.zip (out.functions.map (·.body)).toList = [(2,body)] by with_unfolding_all rfl] at mem
    cases List.mem_singleton.mp mem
    unfold WasmLink.Stands
    decide +kernel

#print axioms table_filled
#print axioms segments_valid
#print axioms stack_valid
#print axioms global_there
#print axioms exported
#print axioms written
end WasmModuleExample
