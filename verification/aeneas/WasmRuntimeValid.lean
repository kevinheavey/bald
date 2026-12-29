import WasmRuntimeLoad

/-! The functions with which Bald prepares memory and globals are valid WebAssembly, if the numbers that Bald passes in name what they
should (`Block.Named`). -/
namespace WasmRuntimeCode
open Aeneas Aeneas.Std Result bald_wasm_runtime LinkBytes
open WasmLink WasmLink.Meaning WasmLinkerBodies

/-- A function of the finished module with these bytes. -/
theorem spelled {os : List Meaning.Op} {head : List UInt8} : (head.toByteArray ++ codes (os++[.«end»])).toList = head++(os.flatMap Meaning.Op.code++[0x0b]) := by
  rw [toList_data]
  simp [codes,Meaning.Op.code]

/-- **`__wasm_init_tls` is valid.** -/
theorem init_tls_valid {out : WasmLink.Module} {n c} {f : WasmLink.Function} {segments : Slice runtime.Segment} {tls : runtime.Tls} {wide : Bool} {w : Buffer}
    (ran : runtime.init_tls segments tls wide = ok (.Ok w)) (ready : Ready segments tls wide)
    (room : (((block tls).threadOps wide (segments.val.map piece)).flatMap Meaning.Op.code).length + 2 ≤ Std.Usize.max)
    (defined : defined? out isFunc out.functions n = some f) (there : functionAt out n = some (⟨[word wide],[]⟩,(bytes w.val).toList))
    (named : (block tls).Named (out.context c) wide (segments.val.map piece)) : f.Valid (out.context c) := by
  obtain ⟨v,run,is,_⟩ := init_tls_reads segments tls wide ready room
  rw [ran] at run
  obtain rfl : w = v := by simpa using run
  exact (block tls).thread_valid defined there is (threadOps_fits ready) named

/-- **`__wasm_init_memory` is valid.** -/
theorem init_memory_valid {out : WasmLink.Module} {n c} {f : WasmLink.Function} {segments : Slice runtime.Segment} {flag : Std.U64} {tls : runtime.Tls}
    {p : runtime.Place} {w : Buffer} (ran : runtime.init_memory segments flag tls p.memory64 p.base = ok (.Ok w)) (ready : Filled segments flag tls p)
    (room : (((block tls).startOps (home p) flag.val (segments.val.map piece)).flatMap Meaning.Op.code).length + 4 ≤ Std.Usize.max)
    (defined : defined? out isFunc out.functions n = some f) (there : functionAt out n = some (⟨[],[]⟩,(bytes w.val).toList))
    (named : (block tls).Named (out.context c) p.memory64 (segments.val.map piece))
    (loader : ∀ g, p.base = some g → Context.Holds (out.context c) p.memory64 false g.val) : f.Valid (out.context c) := by
  obtain ⟨v,run,is,_⟩ := init_memory_reads segments flag tls p ready room
  rw [ran] at run
  obtain rfl : w = v := by simpa using run
  rw [is,spelled] at there
  refine (block tls).start_valid defined there ?_ (startOps_fits ready) named fun g e => ?_
  · unfold header Home.head home
    cases p.base <;> rfl
  · obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact loader i h

/-- **A start function is valid** if the functions that it calls are there. -/
theorem start_valid {out : WasmLink.Module} {n c} {f : WasmLink.Function} {functions : Slice Std.U32} {w : Buffer} (ran : runtime.start functions = ok w)
    (room : ((functions.val.map fun n => Meaning.Op.call n.val).flatMap Meaning.Op.code).length + 2 ≤ Std.Usize.max)
    (defined : defined? out isFunc out.functions n = some f) (there : functionAt out n = some (⟨[],[]⟩,(bytes w.val).toList))
    (each : ∀ i ∈ functions.val, (out.context c).funcType i.val = some ⟨[],[]⟩) : f.Valid (out.context c) := by
  obtain ⟨v,run,is,_⟩ := start_reads functions room
  rw [ran] at run
  obtain rfl : w = v := by simpa using run
  rw [show (functions.val.map fun n => Meaning.Op.call n.val) = (functions.val.map fun n => n.val).map Meaning.Op.call by simp] at is
  refine calls_valid defined there is (fun i m => ?_) fun i m => ?_
  all_goals obtain ⟨i,m',rfl⟩ := List.mem_map.mp m
  · exact i.hBounds
  · exact each i m'

/-- **The relocator is valid**, and so is a start function that sets globals. -/
theorem apply_relocations_valid {out : WasmLink.Module} {n c} {f : WasmLink.Function} {globals : Slice (Std.U32 × bald_wasm_shared.shared.Address)}
    {stores : Slice (Std.U64 × bald_wasm_shared.shared.Address)} {base : Option Std.U32} {wide : Bool} {w : Buffer}
    (ran : runtime.apply_relocations globals stores base wide = ok (.Ok w)) (first : ∀ s ∈ globals.val, Holds wide s.2)
    (second : ∀ s ∈ stores.val, Fits wide s.1 ∧ Holds wide s.2)
    (room : ((setOps wide (rows globals.val)++storeOps wide (base.map (·.val)) (rows stores.val)).flatMap Meaning.Op.code).length + 2 ≤ Std.Usize.max)
    (defined : defined? out isFunc out.functions n = some f) (there : functionAt out n = some (⟨[],[]⟩,(bytes w.val).toList))
    (memory : Context.Memory (out.context c) wide) (loader : ∀ g, base = some g → Context.Holds (out.context c) wide false g.val)
    (set : ∀ s ∈ globals.val, Context.Holds (out.context c) wide true s.1.val ∧ (computed s.2).Named (out.context c) wide)
    (stored : ∀ s ∈ stores.val, (computed s.2).Named (out.context c) wide) : f.Valid (out.context c) := by
  obtain ⟨v,run,is,_⟩ := apply_relocations_reads globals stores base wide first second room
  rw [ran] at run
  obtain rfl : w = v := by simpa using run
  refine sets_stores_valid defined there is ((sets_fit first).append (stores_fit second)) memory (fun g e => ?_) (fun s m => ?_) fun s m => ?_
  · obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact loader i h
  · obtain ⟨s,m',rfl⟩ := List.mem_map.mp m
    exact set s m'
  · obtain ⟨s,m',rfl⟩ := List.mem_map.mp m
    exact stored s m'

/-- **A start function that clears memory is valid.** -/
theorem init_bss_valid {out : WasmLink.Module} {n c} {f : WasmLink.Function} {segments : Slice runtime.Segment} {p : runtime.Place} {w : Buffer}
    (ran : runtime.init_bss segments p.memory64 p.base = ok (.Ok w)) (fits : ∀ s ∈ segments.val, Fits p.memory64 s.address)
    (room : (((home p).clearOps (segments.val.map piece)).flatMap Meaning.Op.code).length + 2 ≤ Std.Usize.max)
    (defined : defined? out isFunc out.functions n = some f) (there : functionAt out n = some (⟨[],[]⟩,(bytes w.val).toList))
    (memory : Context.Memory (out.context c) p.memory64) (loader : ∀ g, p.base = some g → Context.Holds (out.context c) p.memory64 false g.val) :
    f.Valid (out.context c) := by
  obtain ⟨v,run,is,_⟩ := init_bss_reads segments p fits room
  rw [ran] at run
  obtain rfl : w = v := by simpa using run
  refine (home p).clear_valid defined there is (clears_fit fits) memory fun g e => ?_
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp e
  exact loader i h

#print axioms init_tls_valid
#print axioms init_memory_valid
#print axioms start_valid
#print axioms apply_relocations_valid
#print axioms init_bss_valid

end WasmRuntimeCode
