import ArgsState

/-! Small states of the parser, where each error is a number. -/
open Aeneas Aeneas.Std Result
open bald_args_state
namespace ArgsStateCases
open bald_layout_control (ShortSection LayoutControl)
set_option linter.unusedVariables false

instance : Foreign Unit := by
  constructor
  case type0 => exact Nat
  all_goals exact Unit

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def text (s : Str) : List Nat := (Slice.val s).map (·.val)

/-- The path read after some requests, `none` for a conflict or no file. -/
def order (requests : List (Bool × Str)) (sort : bald_call_graph_types.CallGraphProfileSort) : Option (Option (Bool × List Nat)) := got (do
  let r ← requests.foldlM (fun (r : ordering.Requests) (graph,path) => if graph then r.call_graph path else r.symbols path) none
  let (file,_) ← r.take sort
  ok (match file with | some (.Symbols path) => some (false,text path) | some (.CallGraph path) => some (true,text path) | _ => none))

def OrderLast := order [(false,toStr "a"),(false,toStr "b")] .Hfsort
def OrderConflict := order [(false,toStr "a"),(true,toStr "b")] .Hfsort
def OrderUnsorted := order [(true,toStr "a")] .None

def SizeFirst : Option (Option Nat) := got (do
  let (r,_) ← pe_sizes.SizeErrors.finish ⟨some (1 : Nat),some (2 : Nat)⟩
  ok (match r with | .Ok _ => none | .Err e => some e))

def source (e : bald_args_common.EntryPoint) : Nat :=
  match e with | .DriverDefault => 0 | .ScriptFallback => 1 | .CommandLine _ => 2 | .Script _ => 3

def EntryAugmented := got (do
  let named : alloc.vec.Vec Std.U8 := alloc.vec.Vec.new _
  let gnu ← precedence.entry .DriverDefault (some named) (.Augmented true) false false
  let replaced ← precedence.entry .DriverDefault (some named) (.Augmented true) true false
  let lld ← precedence.entry .DriverDefault (some named) (.Augmented true) false true
  ok (source gnu,source replaced,source lld))

def FormatFirst := got (do
  let first ← precedence.script_format (Slice.from [1#u8,2#u8] (by simp; scalar_tac)) false
  ok (first.map (·.val)))

def FormatOption := got (do
  let gnu ← precedence.raw_format (some none) (some 1#u8) false
  let lld ← precedence.raw_format (some none) (some 1#u8) true
  ok (gnu.map (·.val),lld.map (·.val)))

deriving instance Inhabited for bald_args_elf.SectionOrder, bald_args_elf.Magic, bald_args_elf.DebugCompress,
  bald_args_elf.HashStyle, bald_args_elf.ContentOptions, LayoutControl, bald_args_build_id.Selection

def control : LayoutControl := { (default : LayoutControl) with short_segment_starts := Array.make 3#usize [none,none,none] }

instance : Inhabited (@bald_symbol_list.SymbolList Unit _) := ⟨()⟩

def arguments : bald_args_elf.LayoutArgs := by
  constructor <;> exact default

def layout : ElfLayoutState :=
  ⟨{ arguments with control := control, section_start := alloc.vec.Vec.new _ },false,.Disabled,false,false,
    none,Array.make 3#usize [none,none,none]⟩

/-- The addresses in order after some options, and the operand that LLD reports. -/
def starts (lld : Bool) (options : List (Option ShortSection × String × Option Nat)) : Option (List Nat × Option (List Nat)) := got (do
  let l ← options.foldlM (fun (l : ElfLayoutState) (short,name_,address) =>
    let address : Option Std.U64 := address.map fun a => ⟨a⟩
    match short with
    | some s => do
      let (_,l) ← l.set_short_section_start s (match address with | some a => .Ok a | none => .Err ⟨toStr "bad",none⟩) lld
      ok l
    | none => l.set_section_start (name_,address.getD 0#u64) lld) layout
  let (r,_) ← l.check_short_section_starts
  ok (l.args.section_start.val.map fun p => p.2.val,match r with | .Ok _ => none | .Err e => some (text e.address)))

def StartShort := (starts true [(some .Data,"",some 1),(none,".data",some 2)],starts false [(some .Data,"",some 1),(none,".data",some 2)])
def StartRepaired := starts true [(some .Bss,"",none),(some .Bss,"",some 1)]
def StartNamed := starts false [(none,"a",some 1),(none,"b",some 2),(none,"a",some 3)]

/-- Three `--default-script`s for LLD: how many characters the path and the earlier ones have. -/
def DefaultScripts := got (do
  let s ← ["a","bb","ccc"].foldlM (fun slot path => DefaultScript.choose slot path true) none
  ok (s.map fun s => (s.path.length,s.superseded.val.map (·.length))))

/-- The INSERTs 0 and 1, of which only 1 names a section. -/
def InsertAnchors := got (do
  let named : core.ops.function.FnMut Unit Std.U8 Bool := ⟨⟨fun _ x => ok (decide (x = 1#u8))⟩,fun _ x => ok (decide (x = 1#u8),())⟩
  let (kept,pending) ← require_anchors named (alloc.vec.Vec.from [0#u8,1#u8] (by simp; scalar_tac)) false ()
  ok (kept.val.map (·.val),pending))

end ArgsStateCases
