import ResolveDsoCommons

/-! Tentative storage of four names, two libraries and two objects in LLD mode. The first library has 32 zeros for `a`, a value for `b` and 16 zeros for `c`, and the
second one has 64 bytes with a value for `a` and 12 zeros for `c`. An object defines `c` weakly before the storage. -/
open Aeneas Aeneas.Std Result bald_resolve_dso_commons
namespace GrownStorageCases

/-- A library lists its definitions by the first letter of the name, and a short name is its text. -/
instance kinds : Foreign Unit := ⟨List (Std.U8 × bald_dso_definitions.DsoSym),Unit,Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

instance calls : Calls Unit where
  function0 u n := ok (match n.val with | x :: _ => (u.defs.find? fun d => d.1 = x).map (·.2) | [] => none)
  function1 n := ok n
  function2 _ _ := ok (some .Base)
  function3 _ _ := ok false

def list {α : Type} (xs : List α) (h : xs.length ≤ 100 := by decide) : Slice α := Slice.from xs (by scalar_tac)
def vec {α : Type} (xs : List α) (h : xs.length ≤ 100 := by decide) : alloc.vec.Vec α := .from xs (by scalar_tac)

/-- Leaves fields that nothing reads empty. -/
local macro "unused_fields" : tactic => `(tactic| repeat' first | exact () | exact none | exact false | exact [] | exact 0#usize | exact Slice.new _ | exact alloc.vec.Vec.new _ | exact default | constructor!)

/-- A variable of this size at an address that is a multiple of 8, in section 1 with zeros or in section 2 with values. -/
def variable_ (size : Std.U64) («section» : Std.U16) : bald_dso_definitions.DsoSym := ⟨0#u8,false,false,false,1#u8,false,«section»,size,0x1008#u64,none⟩

def head (type : Std.U32) : bald_elf_abi.Shdr := ⟨0#u32,type,3#u64,0x1000#u64,0#u64,64#u64,0#u32,0#u32,16#u64,0#u64⟩

def sections : bald_dynamic.warnings.Sections := ⟨0#u8,false,list [head 0#u32,head 8#u32,head 1#u32],list [],list []⟩

def library (defs : List (Std.U8 × bald_dso_definitions.DsoSym)) : bald_dynamic.SharedObject (σ := Unit) :=
  { (by unused_fields : bald_dynamic.SharedObject (σ := Unit)) with defs, sections }

def object (symbols : List bald_elf_abi.Sym) (h : symbols.length ≤ 100 := by decide) : bald_input_types.ObjectFile (σ := Unit) :=
  { (by unused_fields : bald_input_types.ObjectFile (σ := Unit)) with symbols := list symbols h, first_global := 1#usize }

def none_ : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
/-- A weak definition in section 1, and tentative storage. -/
def weak (size : Std.U64) : bald_elf_abi.Sym := ⟨1#u32,0x21#u8,0#u8,1#u16,0#u64,size⟩
def common (size align : Std.U64) : bald_elf_abi.Sym := ⟨1#u32,0x11#u8,0#u8,0xfff2#u16,align,size⟩

/-- A name of one letter. -/
def global (letter : Std.U8) (def_ : bald_resolve_types.Definition) : bald_resolve_types.Global (σ := Unit) :=
  ⟨list [letter] (by simp),0#u32,def_,2#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def libraries : Slice (bald_dynamic.SharedObject (σ := Unit)) :=
  list [library [(97#u8,variable_ 32#u64 1#u16),(98#u8,variable_ 8#u64 2#u16),(99#u8,variable_ 16#u64 1#u16)],library [(97#u8,variable_ 64#u64 2#u16),(99#u8,variable_ 12#u64 1#u16)]]

def objects : Slice (bald_input_types.ObjectFile (σ := Unit)) :=
  list [object [none_,weak 4#u64],object [none_,common 4#u64 4#u64,common 8#u64 8#u64,common 8#u64 4#u64]]

/-- The names `a`, `b`, `c` and `d`. The walk has noted that `c` had a weak definition. -/
def names : bald_resolve_types.Resolution (σ := Unit) :=
  { (by unused_fields : bald_resolve_types.Resolution (σ := Unit)) with
    globals := vec [global 97#u8 (.Common 8#u64 8#u64),global 98#u8 (.Common 8#u64 4#u64),global 99#u8 (.Common 4#u64 4#u64),global 100#u8 (.WeakUndef)]
    file_globals := vec [list [2#u32],list [2#u32,0#u32,1#u32]]
    positional_history := vec [.WeakDefinition 2#u32 0#u32] }

/-- The command has the first object, the first library, the second object and the second library. -/
def ranks : bald_layout_dyn_demand.ranks.InputRanks := ⟨list [0#usize,2#usize],list [1#usize,3#usize]⟩

/-- Size and alignment of storage, or the library and its size. -/
def shown (g : bald_resolve_types.Global (σ := Unit)) : List Nat := match g.def with
  | .Common s a => [s.val,a.val]
  | .Dynamic source _ size _ => [0,source.val,size.val]
  | _ => []

def after : Option (List (List Nat)) := match (lld.grow .alone names libraries objects ranks none).match with
  | .ok (r,_) => some (r.globals.val.map shown)
  | _ => none

def GrowSize := after
def GrowAlign := after
def GiveFit := after
def LibraryEvents := after
def SymbolEvents := after
def ReplaySize := after
def InterruptedNames := after

/-- The names for which the output asks a library. -/
def NotedNames : Option (List Nat) := match (lld.grow .alone names libraries objects ranks none).match with
  | .ok (r,_) => some (r.strong_dynamic_references.val.map fun k => (show Std.U32 from k).val)
  | _ => none

end GrownStorageCases
