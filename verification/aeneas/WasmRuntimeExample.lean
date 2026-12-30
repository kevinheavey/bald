import WasmRuntimeValid
import WasmLinkLibraryExample

/-! Start-up code for a shared library whose threads share memory, for which the assumptions of these proofs hold together. `WasmLinkLibraryExample` has
the module and the link. Its functions are the bytes that Bald gives. -/
open Aeneas Aeneas.Std Result bald_wasm_runtime LinkBytes
open WasmLink.Meaning (Link Image functionAt defined? isFunc)
open WasmLink.Meaning.LibraryExample
namespace WasmRuntimeExample
open WasmRuntimeCode
set_option linter.unusedSimpArgs false

def segments : Slice runtime.Segment := (Array.make 3#usize [⟨some 0#u32,0#u64,8#u32,false⟩,⟨some 1#u32,8#u64,8#u32,true⟩,⟨none,16#u64,8#u32,false⟩]).to_slice

/-- Global 2 has the block, and global 3 its first address. The data's address is stored in its second half. -/
def tls : runtime.Tls := ⟨8#u64,8#u64,2#u32,none,(Array.make 1#usize [(3#u32,0#u64)]).to_slice,(Array.make 1#usize [(4#u64,.BasePlus 0#u32 0#u64)]).to_slice⟩
def place : runtime.Place := ⟨false,some 0#u32⟩
def functions : Slice Std.U32 := (Array.make 2#usize [1#u32,2#u32]).to_slice
def globals : Slice (Std.U32 × bald_wasm_shared.shared.Address) := (Array.make 1#usize [(4#u32,.BasePlus 0#u32 0#u64)]).to_slice
def data : Slice (Std.U64 × bald_wasm_shared.shared.Address) := (Array.make 1#usize [(4#u64,.BasePlus 0#u32 0#u64)]).to_slice
def nothing {α : Type} : Slice α := (Array.make 0#usize []).to_slice

theorem block_ : WasmRuntimeCode.block tls = WasmLink.Meaning.LibraryExample.block := rfl
theorem home_ : WasmRuntimeCode.home place = WasmLink.Meaning.LibraryExample.home := rfl
theorem pieces_ : segments.val.map piece = pieces := rfl

theorem few {n : Nat} (h : n ≤ 1000) : n ≤ Std.Usize.max := Nat.le_trans h (by scalar_tac)

theorem ready : Ready segments tls false := ready_of rfl (by rw [block_,pieces_]; exact WasmLink.Meaning.LibraryExample.good)

theorem filled_ : Filled segments 24#u64 tls place where
  flag := .inr (by decide +kernel)
  segments := by intro s m; exact .inr (Nat.lt_of_le_of_lt (m := 100) (by revert s; decide +kernel) (by decide))
  base := .inr (by decide +kernel)
  pointers := by intro s m; exact .inr (Nat.lt_of_le_of_lt (m := 100) (by revert s; decide +kernel) (by decide))
  stores h := by cases h

theorem sets_fit_ : ∀ s ∈ globals.val, Holds false s.2 := by intro s m; obtain rfl := List.mem_singleton.mp m; exact .inr (by decide +kernel)
theorem data_fit : ∀ s ∈ data.val, Fits false s.1 ∧ Holds false s.2 := by
  intro s m; obtain rfl := List.mem_singleton.mp m; exact ⟨.inr (by decide +kernel),.inr (by decide +kernel)⟩

/-- The five functions, as Bald writes them. -/
theorem written : ∃ start sets memory thread data_ : alloc.vec.Vec Std.U8, runtime.start functions = ok start ∧
    runtime.apply_relocations globals nothing (some 0#u32) false = ok (.Ok sets) ∧
    runtime.init_memory segments 24#u64 tls place.memory64 place.base = ok (.Ok memory) ∧ runtime.init_tls segments tls false = ok (.Ok thread) ∧
    runtime.apply_relocations nothing data (some 0#u32) false = ok (.Ok data_) ∧
    out = output (bytes start.val).toList (bytes sets.val).toList (bytes memory.val).toList (bytes thread.val).toList (bytes data_.val).toList := by
  obtain ⟨start,r1,b1,_⟩ := start_reads functions (few (by decide +kernel))
  obtain ⟨sets,r2,b2,_⟩ := apply_relocations_reads globals nothing (some 0#u32) false sets_fit_ nofun (few (by decide +kernel))
  obtain ⟨memory,r3,b3,_⟩ := init_memory_reads segments 24#u64 tls place filled_ (few (by decide +kernel))
  obtain ⟨thread,r4,b4,_⟩ := init_tls_reads segments tls false ready (few (by decide +kernel))
  obtain ⟨data_,r5,b5,_⟩ := apply_relocations_reads nothing data (some 0#u32) false nofun data_fit (few (by decide +kernel))
  refine ⟨start,sets,memory,thread,data_,r1,r2,r3,r4,r5,?_⟩
  rw [b1,b2,b3,spelled,b4,b5]
  rfl

theorem at_functions (a b d e f) : functionAt (output a b d e f) 0 = some (⟨[],[]⟩,a) ∧ functionAt (output a b d e f) 1 = some (⟨[],[]⟩,b) ∧
    functionAt (output a b d e f) 2 = some (⟨[],[]⟩,d) ∧ functionAt (output a b d e f) 3 = some (⟨[.i32],[]⟩,e) ∧
    functionAt (output a b d e f) 4 = some (⟨[],[]⟩,f) := by
  have none_ : (WasmLink.Meaning.importsOf (output a b d e f) isFunc).size = 0 := by simp [WasmLink.Meaning.importsOf,output,isFunc]
  have t0 : WasmLink.Meaning.typeAt (output a b d e f) 0 = some ⟨[],[]⟩ := rfl
  have t1 : WasmLink.Meaning.typeAt (output a b d e f) 1 = some ⟨[.i32],[]⟩ := rfl
  have fs : (output a b d e f).functions = #[⟨0,⟨a.toArray⟩⟩,⟨0,⟨b.toArray⟩⟩,⟨0,⟨d.toArray⟩⟩,⟨1,⟨e.toArray⟩⟩,⟨0,⟨f.toArray⟩⟩] := rfl
  simp only [functionAt,defined?,none_,fs]
  simp [t0,t1,WasmLink.Meaning.toList_data]

/-- **What a new thread calls is what the claim asks for.** -/
theorem made : link.Made out image 3 "__wasm_init_tls" := by
  obtain ⟨start,sets,memory,thread,data_,_,_,_,ran,_,is⟩ := written
  refine init_tls_made ran rfl (few (by decide +kernel)) boot_ ?_ WasmLink.Meaning.LibraryExample.good (fun _ => ?_) rfl (fun s m => ?_) same
  · rw [is]; exact (at_functions _ _ _ _ _).2.2.2.1
  · rw [at_]; simp; rfl
  · obtain rfl := List.mem_singleton.mp m
    exact stored

section
variable (a b d e f : WasmLink.Meaning.Bytes)
theorem memories_ : ((output a b d e f).context true).memories = #[⟨1,some 1,true,false,none⟩] := by simp [WasmLink.Module.context,output]
theorem globals_ : ((output a b d e f).context true).globals = #[⟨.i32,false⟩,⟨.i32,false⟩,⟨.i32,true⟩,⟨.i32,true⟩,⟨.i32,true⟩] := by
  simp [WasmLink.Module.context,output]
theorem functions_ : ((output a b d e f).context true).funcs = #[0,0,0,1,0] := by simp [WasmLink.Module.context,output]
theorem data_ : ((output a b d e f).context true).data = 2 := by simp [WasmLink.Module.context,output]
theorem memory_ : WasmLink.Meaning.Context.Memory ((output a b d e f).context true) false := by unfold WasmLink.Meaning.Context.Memory; rw [memories_]; rfl
theorem base_ : WasmLink.Meaning.Context.Holds ((output a b d e f).context true) false false 0 := by unfold WasmLink.Meaning.Context.Holds; rw [globals_]; exact ⟨_,rfl,rfl,nofun⟩
theorem mutable_ {g : Nat} (h : g ∈ [2,3,4]) : WasmLink.Meaning.Context.Holds ((output a b d e f).context true) false true g := by
  unfold WasmLink.Meaning.Context.Holds
  rw [globals_]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_,rfl,rfl,fun _ => rfl⟩

theorem named_ : (WasmRuntimeCode.block tls).Named ((output a b d e f).context true) false (segments.val.map piece) where
  memory := memory_ ..
  own _ := mutable_ _ _ _ _ _ (by decide)
  pointers := by intro p m; obtain rfl := List.mem_singleton.mp m; exact mutable_ _ _ _ _ _ (by decide)
  segments := by rw [pieces_]; intro p m s h; rw [data_]; revert s; revert p; decide +kernel
  stores := by intro p m; obtain rfl := List.mem_singleton.mp m; exact base_ ..
end

/-- **All of these functions are valid**, and so is one that clears the memory which no segment has. The module has a data
count section. -/
theorem valid : (∀ (k : Nat) f, defined? out isFunc out.functions k = some f → f.Valid (out.context true)) ∧
    ∃ bss, runtime.init_bss segments place.memory64 place.base = ok (.Ok bss) ∧
      let m := output (body [.call 1,.call 4]) (body (WasmLink.Meaning.setOps false sets)) memoryBody (body (block.threadOps false pieces)) (bytes bss.val).toList
      ∀ f, defined? m isFunc m.functions 4 = some f → f.Valid (m.context true) := by
  constructor
  · obtain ⟨start,sets,memory,thread,data_,r1,r2,r3,r4,r5,is⟩ := written
    rw [is]
    obtain ⟨a0,a1,a2,a3,a4⟩ := at_functions (bytes start.val).toList (bytes sets.val).toList (bytes memory.val).toList (bytes thread.val).toList (bytes data_.val).toList
    intro k f h
    match k with
    | 0 => exact start_valid r1 (few (by decide +kernel)) h a0 (by
        intro i m
        have m : i ∈ [1#u32,2#u32] := m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        unfold WasmLink.Context.funcType
        rw [functions_]
        rcases m with rfl | rfl <;> rfl)
    | 1 => exact apply_relocations_valid r2 sets_fit_ nofun (few (by decide +kernel)) h a1 (memory_ ..) (by rintro g h; cases h; exact base_ ..) (by
        intro s m; obtain rfl := List.mem_singleton.mp m; exact ⟨mutable_ _ _ _ _ _ (by decide),base_ ..⟩) nofun
    | 2 => exact init_memory_valid r3 filled_ (few (by decide +kernel)) h a2 (named_ ..) (by rintro g h; cases h; exact base_ ..)
    | 3 => exact init_tls_valid r4 ready (few (by decide +kernel)) h a3 (named_ ..)
    | 4 => exact apply_relocations_valid r5 nofun data_fit (few (by decide +kernel)) h a4 (memory_ ..) (by rintro g h; cases h; exact base_ ..) nofun (by
        intro s m; obtain rfl := List.mem_singleton.mp m; exact base_ ..)
    | k+5 =>
      simp [defined?,WasmLink.Meaning.importsOf,isFunc,output] at h
  · have fits : ∀ s ∈ segments.val, Fits place.memory64 s.address := by
      intro s m; exact .inr (Nat.lt_of_le_of_lt (m := 100) (by revert s; decide +kernel) (by decide))
    have room := few (n := (((home place).clearOps (segments.val.map piece)).flatMap WasmLink.Meaning.Op.code).length + 2) (by decide +kernel)
    obtain ⟨bss,run,_⟩ := init_bss_reads segments place fits room
    exact ⟨bss,run,fun f h => init_bss_valid run fits room h (at_functions _ _ _ _ _).2.2.2.2 (memory_ ..) (by rintro g h; cases h; exact base_ ..)⟩

#print axioms written
#print axioms made
#print axioms valid
end WasmRuntimeExample
