import WasmRuntimeCode
import WasmLinkPrepareLoad

/-! The code that Bald writes for a module that a loader places: `apply_relocations` sets globals and stores addresses, and `init_bss`
clears the parts of memory that have no segment. `Home.Loaded.loads` proves what that does. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_runtime LinkBytes
open WasmLink.Meaning WasmLinkerBodies
namespace WasmRuntimeCode

/-- Rows of a number and an address, as the claim has them. -/
def rows {t} (l : List (UScalar t × bald_wasm_shared.shared.Address)) : List (Nat × Computed) := l.map fun p => (p.1.val,computed p.2)

theorem set_globals_tells (out : Buffer) (globals : Slice (Std.U32 × bald_wasm_shared.shared.Address)) (wide : Bool)
    (fits : ∀ s ∈ globals.val, Holds wide s.2) :
    Tells out (setOps wide (rows globals.val)) (runtime.set_globals out globals wide) := by
  have := Does.loop (body := runtime.set_globals_loop.body wide)
    (ops := fun p : Std.U32 × bald_wasm_shared.shared.Address => (computed p.2).ops wide++[.globalSet p.1.val])
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.set_globals_loop.body,h,bind_ok,uncurry])
    (fun s m i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      obtain ⟨index,value⟩ := s
      simp only [runtime.set_globals_loop.body,h,bind_ok,uncurry]
      refine Does.bind (emit_tells w value wide (fits _ m)) fun w => ?_
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      exact Does.number rfl fun w => Does.done w _)
    (slice_yields globals) out
  refine Does.as (cast (congrArg (Tells out · _) ?_) this) ?_
  · simp only [setOps,rows,List.flatMap_map]
  · simp only [runtime.set_globals,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rfl

theorem sets_fit {globals : List (Std.U32 × bald_wasm_shared.shared.Address)} {wide : Bool} (fits : ∀ s ∈ globals, Holds wide s.2) :
    AllFit (setOps wide (rows globals)) := by
  intro o m
  simp only [setOps,rows,List.flatMap_map,List.mem_flatMap,List.mem_append,List.mem_singleton] at m
  obtain ⟨s,m,m' | rfl⟩ := m
  · exact computed_fits (fits s m) o m'
  · exact s.1.hBounds

theorem stores_fit {stores : List (Std.U64 × bald_wasm_shared.shared.Address)} {base : Option Std.U32} {wide : Bool}
    (fits : ∀ s ∈ stores, Fits wide s.1 ∧ Holds wide s.2) : AllFit (storeOps wide (base.map (·.val)) (rows stores)) := by
  intro o m
  simp only [storeOps,rows,List.flatMap_map,List.mem_flatMap] at m
  obtain ⟨s,m,m'⟩ := m
  obtain ⟨one,two⟩ := fits s m
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m'
  rcases m' with rfl | (m' | m') | rfl
  · exact Fits.op one
  · cases base with
    | none => cases m'
    | some g =>
      simp only [Option.map_some,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at m'
      rcases m' with rfl | rfl
      · exact g.hBounds
      · trivial
  · exact computed_fits two o m'
  · exact (by decide : 0 < 2^64)

/-- **`apply_relocations` sets these globals and stores these addresses.** The relocator and the start function consist of it. -/
theorem apply_relocations_reads (globals : Slice (Std.U32 × bald_wasm_shared.shared.Address)) (stores : Slice (Std.U64 × bald_wasm_shared.shared.Address))
    (base : Option Std.U32) (wide : Bool) (first : ∀ s ∈ globals.val, Holds wide s.2) (second : ∀ s ∈ stores.val, Fits wide s.1 ∧ Holds wide s.2)
    (room : ((setOps wide (rows globals.val)++storeOps wide (base.map (·.val)) (rows stores.val)).flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, runtime.apply_relocations globals stores base wide = ok (.Ok w) ∧
      (bytes w.val).toList = 0::((setOps wide (rows globals.val)++storeOps wide (base.map (·.val)) (rows stores.val)).flatMap Op.code++[0x0b]) ∧
      ops? (bytes w.val).toList = some (setOps wide (rows globals.val)++storeOps wide (base.map (·.val)) (rows stores.val)) := by
  refine finished ?_ ((sets_fit first).append (stores_fit second)) room
  unfold runtime.apply_relocations
  simp only [lift,bind_ok]
  rw [List.append_assoc]
  refine Does.bind (set_globals_tells start globals wide first) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine Does.bind (emit_stores_tells w stores base wide second) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  exact Does.push (o := .«end») (by decide) fun w => Does.done w _

#print axioms apply_relocations_reads

theorem clear_omitted_tells (out : Buffer) (segments : Slice runtime.Segment) (p : runtime.Place) (fits : ∀ s ∈ segments.val, Fits p.memory64 s.address) :
    Tells out ((home p).clearOps (segments.val.map piece)) (runtime.clear_omitted out segments p.memory64 p.base) := by
  have := Does.loop (body := runtime.clear_omitted_loop.body p.memory64 p.base)
    (ops := fun s : runtime.Segment => if s.index.isNone then
      (home p).addressOps s.address.val++[.const false 0,.const p.memory64 s.size.val,.fill] else [])
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.clear_omitted_loop.body,h,bind_ok,uncurry])
    (fun s m i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      obtain ⟨into,value⟩ := size_wide s.size
      have small : Fits p.memory64 (core.convert.num.FromU64U32.from s.size) := .inr (by rw [value]; exact s.size.hBounds)
      simp only [runtime.clear_omitted_loop.body,h,bind_ok,uncurry]
      cases k : s.index with
      | some _ => exact Does.done w _
      | none =>
        simp only [core.option.Option.is_none,Option.isNone_none,ite_true]
        refine Does.bind (address_tells w p s.address (fits s m)) fun w => ?_
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,← value]
        refine Does.i32 (n := 0#u32) fun w => ?_
        rw [into,bind_ok]
        refine Does.ptr small fun w => ?_
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        exact Does.fixed fill_code fun w => Does.done w _)
    (slice_yields segments) out
  refine Does.as (cast (congrArg (Tells out · _) ?_) this) ?_
  · unfold Home.clearOps
    induction segments.val with
    | nil => rfl
    | cons s l ih =>
      rw [List.map_cons,List.flatMap_cons,ih]
      cases k : s.index <;> simp [piece,k,home]
  · simp only [runtime.clear_omitted,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rfl

theorem clears_fit {segments : List runtime.Segment} {p : runtime.Place} (fits : ∀ s ∈ segments, Fits p.memory64 s.address) :
    AllFit ((home p).clearOps (segments.map piece)) := by
  intro o m
  obtain ⟨q,mq,m⟩ := List.mem_flatMap.mp m
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mq).1
  obtain ⟨_,value⟩ := size_wide s.size
  have size : (Op.const p.memory64 s.size.val).Fits := by
    have := Fits.op (wide := p.memory64) (v := core.convert.num.FromU64U32.from s.size) (.inr (by rw [value]; exact s.size.hBounds))
    rwa [value] at this
  revert m
  suffices AllFit ((home p).addressOps s.address.val++[.const false 0,.const p.memory64 s.size.val,.fill]) from this o
  refine .append ?_ (.cons (by decide : 0 < 2^32) (.cons size (.cons trivial .nil)))
  unfold Home.addressOps home
  cases p.base with
  | none => exact .cons (Fits.op (fits s ms)) .nil
  | some g => exact .cons (Fits.op (fits s ms)) (.cons g.hBounds (.cons trivial .nil))

/-- **`init_bss` clears what has no segment**, and only that. -/
theorem init_bss_reads (segments : Slice runtime.Segment) (p : runtime.Place) (fits : ∀ s ∈ segments.val, Fits p.memory64 s.address)
    (room : (((home p).clearOps (segments.val.map piece)).flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, runtime.init_bss segments p.memory64 p.base = ok (.Ok w) ∧
      (bytes w.val).toList = 0::(((home p).clearOps (segments.val.map piece)).flatMap Op.code++[0x0b]) ∧
      ops? (bytes w.val).toList = some ((home p).clearOps (segments.val.map piece)) := by
  refine finished ?_ (clears_fit fits) room
  unfold runtime.init_bss
  simp only [lift,bind_ok]
  refine Does.bind (clear_omitted_tells start segments p fits) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  exact Does.push (o := .«end») (by decide) fun w => Does.done w _

#print axioms init_bss_reads

end WasmRuntimeCode
