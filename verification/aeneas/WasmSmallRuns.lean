import RunForward
import WasmSmallLink

/-! The small link of `WasmSmallLink` runs to its end: Lean takes Bald's steps one after the other, from the numbers of the names to the objects in
wasm-ld's order. So what `linked` and `ready` say holds for something. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun WasmModel
namespace WasmSmallLink
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! ## Facts that `forward` asks for -/

theorem max_num {a : Nat} (lt : a < 100) : (Std.Usize.max = a) = False := eq_false (by scalar_tac)
theorem cast_max : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) = RunForward.num .Usize 4294967295 (RunForward.below_two (by decide)) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (RunForward.below_two (by decide))
theorem few {l : List Std.U8} (h : l.length ≤ 100) : l.length ≤ Std.Usize.max := by scalar_tac
theorem read {s : String} {p} {l : List Std.U8} (is : (toStr s p).val = l) (h : l.length ≤ Std.Usize.max) : toStr s p = .from l h := by
  apply (Slice.eq_iff _ _).mpr; rw [is,Slice.from_val]
theorem f_text {p} : toStr "f" p = .from [102#u8] (few (by decide)) := read (by unfold toStr; rw [Slice.from_val]; decide +kernel) _
theorem g_text {p} : toStr "g" p = .from [103#u8] (few (by decide)) := read (by unfold toStr; rw [Slice.from_val]; decide +kernel) _
theorem m_text {p} : toStr "main" p = .from [109#u8,97#u8,105#u8,110#u8] (few (by decide)) := read (by unfold toStr; rw [Slice.from_val]; decide +kernel) _
theorem e_text {p} : toStr "env" p = .from [101#u8,110#u8,118#u8] (few (by decide)) := read (by unfold toStr; rw [Slice.from_val]; decide +kernel) _
theorem c_text {p} : toStr "__wasm_call_ctors" p = .from [95#u8,95#u8,119#u8,97#u8,115#u8,109#u8,95#u8,99#u8,97#u8,108#u8,108#u8,95#u8,99#u8,116#u8,111#u8,114#u8,115#u8] (few (by decide)) := read (by unfold toStr; rw [Slice.from_val]; decide +kernel) _
theorem from_eq {α : Type} {l m : List α} {h k} : (Slice.from l h = Slice.from m k) = (l = m) := by
  apply propext
  rw [Slice.eq_iff,Slice.from_val,Slice.from_val]
theorem str_eq {l m : List Std.U8} {h k} : (@Eq Str (Slice.from l h) (Slice.from m k)) = (l = m) := from_eq

/-! ## The runs -/

/-- The whole link ends, and leaves a table of definitions. -/
theorem runs : ∃ r t, whole = ok r ∧ r.placed.known.slots = some t := by
  forward [whole,offers.number_all,offers.rows,state.State.new,state.State.select,state.State.record,state.State.load,done,arrange.arrange,arrange.insert,
    vec,slice,library,unnamed,known,context,rules,order,nothing,caller,inline,callee,object,function,body,f_,g_,main_,max_num,cast_max,Std.U32.rMax,↓f_text,↓g_text,↓m_text,↓e_text,↓c_text,from_eq,str_eq,List.resize]

/-- **On this link Bald's table is the Lean linker's**, and the call in `main` goes to the member's function. -/
theorem small_linked : ∃ r t look, whole = ok r ∧ r.placed.known.slots = some t ∧ WasmSelected.Table (setting r.met r.rows.val) small [0,2,1] [2,0,1] look ∧
    let x := WasmSelected.selected r.objects.val look [2,0,1] [0,2,1]
    x.to 0 1 = (0,0) ∧ x.symbol (x.to 0 1) = some (.item .func 0) := by
  obtain ⟨r,t,run,some_⟩ := runs
  obtain ⟨look,h⟩ := linked run t some_
  exact ⟨r,t,look,run,some_,h⟩

/-- **The choice of COMDAT groups ends too**, and the object with the group is as the Lean linker has it. -/
theorem small_ready : ∃ os s o, bald_wasm_resolution.comdat.select_comdats (slice [caller,inline]) (slice [true,true]) (show List Str from []) = ok (os,s) ∧
    os.val[1]? = some o ∧ WasmRounds.Holds inline' o := by
  have ran : ∃ os s o, bald_wasm_resolution.comdat.select_comdats (slice [caller,inline]) (slice [true,true]) (show List Str from []) = ok (os,s) ∧ os.val[1]? = some o := by
    forward [bald_wasm_resolution.comdat.select_comdats,vec,slice,caller,inline,object,function,body,f_,g_,main_,↓f_text,↓g_text,↓m_text,↓e_text,from_eq,str_eq]
  obtain ⟨os,s,o,run,at_⟩ := ran
  exact ⟨os,s,o,run,at_,ready run at_⟩

#print axioms small_linked
#print axioms small_ready
end WasmSmallLink
