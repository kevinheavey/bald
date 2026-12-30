import WasmImportRows

/-! One file with undefined symbols of each kind, two of them with one name, and with weak definitions. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result bald_wasm_import_rows
namespace WasmUseCases

instance : Foreign Unit := by constructor <;> (intros; exact Unit)

/-- Names and types stay what they are. -/
instance : Calls Unit := by
  constructor <;> intros <;> first | assumption | exact ok (by assumption) | exact ok (.Ok (by assumption)) | exact ok (.Ok 0#u32) | exact ok true | exact ok () | exact fail .panic

/-- Nothing in particular. -/
macro "blank" : tactic => `(tactic| repeat' (first | exact () | exact false | exact none | exact 0#u8 | exact 0#u32 | exact 0#u64 | exact 0#usize | exact "" | exact [] | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | constructor!))

def options : bald_wasm_options.Options := by blank
def nothing : bald_wasm_object.object.Object := by blank

def named (n : Str) (ty : Std.U32) : bald_wasm_object.object.Import := ⟨toStr "env",n,ty⟩
def none_ : bald_wasm_object.object.Symbol := by blank
def symbol (n : Str) (kind : Std.U8) (flags index : Std.U32) : bald_wasm_object.object.Symbol :=
  { none_ with «name» := n, kind := kind, flags := flags, index := index }

def vec {α : Type} (l : List α) (h : l.length ≤ 11 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

def object : bald_wasm_object.object.Object := { nothing with
  imports := vec [named (toStr "a") 0#u32,named (toStr "b") 1#u32,named (toStr "o") 0#u32]
  globals := vec [named (toStr "x") 127#u32]
  global_types := vec [126#u32,125#u32]
  tag_imports := vec [named (toStr "e") 1#u32]
  tags := vec [0#u32]
  symbols := vec [symbol (toStr "a") 0#u8 16#u32 0#u32,symbol (toStr "a") 0#u8 16#u32 1#u32,symbol (toStr "b") 0#u8 16#u32 1#u32,symbol (toStr "x") 2#u8 16#u32 0#u32,
    symbol (toStr "e") 4#u8 16#u32 0#u32,symbol (toStr "d") 1#u8 16#u32 0#u32,symbol (toStr "w") 2#u8 1#u32 1#u32,symbol (toStr "v") 4#u8 1#u32 1#u32,
    symbol (toStr "f") 0#u8 1#u32 3#u32,symbol (toStr "x") 2#u8 16#u32 0#u32,symbol (toStr "o") 0#u8 16#u32 2#u32] }

def symbols : Symbols := ⟨options,.from [object] (by simp; scalar_tac),.from [vec [5#u32,6#u32]] (by simp; scalar_tac),[],127#u8⟩

def refs : Slice (Std.Usize × Std.Usize) :=
  .from [(0#usize,0#usize),(0#usize,1#usize),(0#usize,2#usize),(0#usize,3#usize),(0#usize,4#usize),(0#usize,5#usize),(0#usize,6#usize),(0#usize,7#usize),(0#usize,8#usize),
    (0#usize,9#usize),(0#usize,10#usize)] (by simp; scalar_tac)

def use (r : Std.Usize × Std.Usize) : Use :=
  if r.2.val < 3 ∨ r.2.val = 10 then .Function else if r.2.val = 3 ∨ r.2.val = 9 then .Global else if r.2.val = 4 then .Tag else .Address

def decide_ : core.ops.function.FnMut Unit (Std.Usize × Std.Usize) (core.result.Result Use anyhow.Error) :=
  ⟨⟨fun _ r => ok (.Ok (use r))⟩,fun _ r => ok (.Ok (use r),())⟩

/-- The last letters of the module and the name, and the type. -/
def row (x : bald_wasm_object.object.Import) (ty : Std.U32) : String × Nat :=
  let last (s : Str) := (s.val.getLast?.map fun b => Char.ofNat b.val).toList
  (String.ofList (last x.module ++ last x.name),ty.val)

def shown (m : Result Rows) : Option (List (String × Nat) × List (String × Nat) × List (String × Nat) × List (Nat × Nat) × List (Nat × Nat) × Nat) :=
  match m.match with
  | .ok t => some (t.functions.val.map (fun x => row x.1 x.2),t.globals.val.map (fun x => row x x.ty),t.tags.val.map (fun x => row x.1 x.2),
      (t.values : List _).map (fun p => (p.1.2.val,p.2.val)),t.addresses.entries.map (fun p => (p.1.2.val,p.2.val)),t.mismatches.val.length)
  | _ => none

def undefined := do
  let t ← Rows.new []
  let t ← Rows.own_function t (toStr "o") 4#u32
  let t ← Rows.base t (toStr "p") 383#u32
  let (_,t) ← Rows.add_undefined decide_ t symbols refs ()
  ok t

def All := shown undefined

def weak := shown do
  let t ← Rows.new []
  let (_,t) ← Rows.weak_definitions t symbols refs
  let (_,t) ← Rows.weak_calls t symbols refs ()
  ok t

/-- Whether there are weak globals. -/
def more : Option Bool :=
  match (do let t ← Rows.new []; let (r,_) ← Rows.weak_definitions t symbols refs; ok r).match with
  | .ok (.Ok b) => some b
  | _ => none

def RowType := All
def RowNumber := All
def RowSymbol := All
def RowFirst := All
def RowModule := All
def RowTag := All
def RowGlobal := All
def RowOwn := All
def WeakAny := more
def WeakGlobal := weak
def WeakFunction := weak

end WasmUseCases
