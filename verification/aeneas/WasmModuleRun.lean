import ParLaws
import RunForward
import WasmFileWhole
import WasmExportClaim

/-! A small module for the examples about globals, exports and segments, and what Bald writes for it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections RunForward
namespace WasmModuleRun

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

instance types : Foreign Unit := by constructor <;> (intros; exact Unit)

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact false | exact none | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u8 | exact alloc.vec.Vec.new _ | exact default | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

def object : bald_wasm_object.object.Object := by any
def symbol : bald_wasm_object.object.Symbol := by any
def chunk : bald_wasm_object.object.Chunk := by any
def some_ : Input := by any

/-- A function and a variable, and a global of type `i32`. -/
def file : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with kind := 0#u8 }, { symbol with kind := 1#u8 }]
  global_types := vec [127#u32]
  global_refs := vec [vec []] }

/-- What the functions say that have no model. The function has number 0, the variable is at 1024, and the global starts with 7. All names have the same rank. -/
instance calls : Calls Unit := by
  constructor <;> first
    | exact fun _ (r : Std.Usize × Std.Usize) => ok (if r = (0#usize,0#usize) then some 0#u64 else some 1024#u64)
    | exact fun _ _ (_ : Std.Usize × Std.Usize) => ok (0#u8,0#usize,0#usize)
    | exact fun (_ : bald_wasm_object.object.Object) => ok true
    | exact fun inst o f => match o with | some x => ok x | none => inst.call_once f ()
    | (intros; first
        | exact ok (vec [file]) | exact ok (slice [vec [0#u32]]) | exact ok (slice [true]) | exact ok (.Ok (vec [65#u8,7#u8,11#u8]))
        | exact ok chunk | exact ok (0#u8,0#usize,0#usize) | exact ok false | exact ok 0#usize | exact ok () | exact ok none | exact ok (none,()) | exact ok default | exact ok ⟨[],false⟩ | exact fail .panic)

def input : Input := { some_ with
  synthetic_globals := vec [(.StackPointer,true)]
  stack_top := 1024#u64
  pointer_type := 127#u8
  live_globals := slice [(0#usize,0#usize)]
  exports := ⟨[("f",(0#usize,0#usize)),("x",(0#usize,1#usize))],true⟩
  tables := { some_.tables with indirect := some 0#u32 }
  table_functions := vec [0#u64]
  function_layout := { some_.function_layout with function_count := 1#u32 }
  patcher := { some_.patcher with opts := { some_.patcher.opts with
    module := { some_.patcher.opts.module with table_base := 1#u64 }
    memory_interface := .ExportedDefinition .Standard } } }

def addresses : exports.Addresses := ⟨0#u32,127#u8,false,0#u64⟩
def stack : Std.U32 × alloc.vec.Vec Std.U8 := (383#u32,vec [65#u8,128#u8,8#u8,11#u8])
def seven : Std.U32 × alloc.vec.Vec Std.U8 := (127#u32,vec [65#u8,7#u8,11#u8])
def variable_ : Std.U32 × alloc.vec.Vec Std.U8 := (127#u32,vec [65#u8,128#u8,8#u8,11#u8])

theorem bit {h} : (num .U32 1 h <<< 8#i32 : Result Std.U32) = ok 256#u32 := by
  obtain ⟨m,run,is,-⟩ := Straight.result (UScalar.ShiftLeft_IScalar_spec (num .U32 1 h) 8#i32 _ (by decide) (by decide) rfl)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq]; simp [Std.U32.size,Std.U32.numBits]))
theorem no_bit {h} : (num .U32 0 h <<< 8#i32 : Result Std.U32) = ok 0#u32 := by
  obtain ⟨m,run,is,-⟩ := Straight.result (UScalar.ShiftLeft_IScalar_spec (num .U32 0 h) 8#i32 _ (by decide) (by decide) rfl)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq]; simp [Std.U32.size,Std.U32.numBits]))

theorem f_ : "f".toByteArray.data.toList = [102] := by decide +kernel
/-- No export has the name of the table. -/
theorem after : compare [(⟨102#8⟩ : Std.U8).val] (List.map UScalar.val exports.TABLE.val) = .gt := by
  unfold exports.TABLE
  decide +kernel

theorem before_memory {h} : compare [(⟨102#8⟩ : Std.U8).val] (List.map UScalar.val (toStr "memory" h).val) = .lt :=
  (by decide +kernel : compare [(⟨102#8⟩ : Std.U8).val] (List.map UScalar.val (toStr "memory").val) = .lt)
theorem after_memory {h} : compare [(⟨120#8⟩ : Std.U8).val] (List.map UScalar.val (toStr "memory" h).val) = .gt :=
  (by decide +kernel : compare [(⟨120#8⟩ : Std.U8).val] (List.map UScalar.val (toStr "memory").val) = .gt)
theorem memory_ {h} : String.fromUTF8? ⟨(List.map (fun b : Std.U8 => UInt8.ofNat b.val) (toStr "memory" h).val).toArray⟩ = some "memory" :=
  (by decide +kernel : String.fromUTF8? ⟨(List.map (fun b : Std.U8 => UInt8.ofNat b.val) (toStr "memory").val).toArray⟩ = some "memory")
theorem wide {n : Nat} (h : n ≤ 4294967295) : (n < 2^System.Platform.numBits) = True := eq_true (below_two h)
theorem not_tls {h h'} : (@Eq Str (Slice.from [(⟨102#8⟩ : Std.U8)] h) (toStr "__wasm_init_tls" h')) = False := eq_false fun e => by
  have e : [(⟨102#8⟩ : Std.U8)].length = (toStr "__wasm_init_tls").val.length := by rw [← Slice.from_val _ h]; exact congrArg (fun s : Slice Std.U8 => s.val.length) e
  exact absurd e (by decide +kernel)
theorem not_relocs {h h'} : (@Eq Str (Slice.from [(⟨102#8⟩ : Std.U8)] h) (toStr "__wasm_apply_data_relocs" h')) = False := eq_false fun e => by
  have e : [(⟨102#8⟩ : Std.U8)].length = (toStr "__wasm_apply_data_relocs").val.length := by rw [← Slice.from_val _ h]; exact congrArg (fun s : Slice Std.U8 => s.val.length) e
  exact absurd e (by decide +kernel)
theorem m_ : "memory".toByteArray.data.toList = [109,101,109,111,114,121] := by decide +kernel
theorem no : core.convert.num.FromUsizeBool.from false = 0#usize := by rfl
theorem x_ : "x".toByteArray.data.toList = [120] := by decide +kernel

/-- The input without what `emit` takes from it first. -/
def rest : Input := { input with exports := ⟨[],false⟩, runtime_exports := ⟨[],false⟩ }

/-- With equal keys, a stable sort keeps the order. -/
theorem kept {T : Type} {cmp : T → T → Result Ordering} {s : Slice T} (same_ : ∀ a ∈ s.val, ∀ b ∈ s.val, cmp a b = ok .eq) : bald_par.sort.stable cmp s = ok s := by
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok (cmp := cmp) (s := s) (below := fun _ _ => false)
    ⟨fun a ha b hb => ⟨_,same_ a ha b hb,by simp⟩,by simp,by simp⟩
  rw [run]
  refine congrArg ok ((Slice.eq_iff ..).mpr (is.trans (List.mergeSort_of_pairwise ?_)))
  exact List.pairwise_of_forall fun _ _ => rfl

theorem ranked {T : Type} {cmp : T → T → Result Ordering} {l : List T} {h} (same_ : ∀ a ∈ l, ∀ b ∈ l, cmp a b = ok .eq) :
    bald_par.sort.stable cmp (.from l h) = ok (.from l h) := kept (by rw [Slice.from_val]; exact same_)

theorem high {a : Nat} {h} : (num .U32 a h >>> 8#i32 : Result Std.U32) = ok (num .U32 (a/256) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)) := by
  obtain ⟨m,run,is,-⟩ := Straight.result (UScalar.ShiftRight_IScalar_spec (num .U32 a h) 8#i32 (by decide) (by decide))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,Nat.shiftRight_eq_div_pow]; rfl))

/-- The file up to the memory: its header, a type, the function's type, the table and the memory. -/
def early : List Std.U8 := [0#u8,97#u8,115#u8,109#u8,1#u8,0#u8,0#u8,0#u8, 1#u8,4#u8,1#u8,96#u8,0#u8,0#u8, 3#u8,2#u8,1#u8,0#u8,
  4#u8,5#u8,1#u8,112#u8,1#u8,2#u8,2#u8, 5#u8,3#u8,1#u8,0#u8,2#u8]
/-- The globals, the exports and the segments of the table. -/
def later : List Std.U8 := [6#u8,18#u8,3#u8, 127#u8,1#u8,65#u8,128#u8,8#u8,11#u8, 127#u8,0#u8,65#u8,7#u8,11#u8, 127#u8,0#u8,65#u8,128#u8,8#u8,11#u8,
  7#u8,18#u8,3#u8, 6#u8,109#u8,101#u8,109#u8,111#u8,114#u8,121#u8,2#u8,0#u8, 1#u8,102#u8,0#u8,0#u8, 1#u8,120#u8,3#u8,2#u8,
  9#u8,11#u8,2#u8, 0#u8,65#u8,1#u8,11#u8,1#u8,0#u8, 3#u8,0#u8,1#u8,0#u8]

/-- Run the program of the goal. -/
macro "goes" : tactic => `(tactic| set_option maxRecDepth 100000 in
  forward [bit,no_bit,high,no,not_tls,not_relocs,wide,memory_,f_,x_,m_,after,before_memory,after_memory,ranked,rest,input,vec,slice,addresses,calls,file,some_,object,
    symbol,stack,seven,early,later,Discriminant.read_discriminant,bald_wasm_output_kind.OutputKind.read_discriminant,bald_wasm_output_kind.Threading.read_discriminant])

theorem made : make_globals rest addresses = ok (.Ok (vec [stack,seven])) := by
  goes

def rows : alloc.vec.Vec (String × Std.U8 × Std.U32) := vec [("memory",2#u8,0#u32),("f",0#u8,0#u32),("x",3#u8,2#u32)]

theorem chosen : choose_exports rest input.exports input.runtime_exports addresses (vec [stack,seven]) = ok (.Ok rows,vec [stack,seven,variable_]) := by
  goes
  exact ⟨rfl,rfl⟩

theorem taken : core.mem.take (alloc.collections.btree.map.BTreeMap.instDefault String (Std.Usize × Std.Usize)) input.exports = ok (input.exports,rest.exports) ∧
    core.mem.take (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault bald_wasm_options.RuntimeExport) input.runtime_exports =
      ok (input.runtime_exports,rest.runtime_exports) := by
  constructor <;> goes

/-- **What Bald writes after the memory.** -/
theorem emitted : ∃ p, emit input (vec early (by simp [early]; scalar_tac)) (vec []) = ok (.Ok (3#usize,0#u8),vec (early ++ later) (by simp [early,later]; scalar_tac),p) := by
  refine ⟨vec [2#u8, 0#u8,65#u8,1#u8,11#u8,1#u8,0#u8, 3#u8,0#u8,1#u8,0#u8],?_⟩
  goes
  rfl

#print axioms made
#print axioms chosen
#print axioms emitted

end WasmModuleRun
