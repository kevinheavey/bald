import WasmLinkStarted
import WasmLinkPrepareValid

/-! A movable module with shared memory, for which the assumptions about start-up code hold together. It has data and a thread-local with an address in
them that only start-up code knows, and zeros that no segment has. -/
namespace WasmLink.Meaning.LibraryExample

def pieces : List Chunk := [⟨some 0,0,8,false⟩,⟨some 1,8,8,true⟩,⟨none,16,8,false⟩]

/-- Global 3 has the address of the thread-local. Its second half has the address of the data. -/
def block : Block := ⟨8,8,2,[(3,0)],[(4,.plus 0 0)]⟩
/-- Global 0 has the start of the module's memory. -/
def home : Home := ⟨false,some 0⟩
def flag : Nat := 24

/-- Global 4 has the address of the data. -/
def sets : List (Nat × Computed) := [(4,.plus 0 0)]
/-- The data's second half has an address too. -/
def stores : List (Nat × Computed) := [(4,.plus 0 0)]

def body (os : List Op) : Bytes := 0::(os.flatMap Op.code ++ [0x0b])
def memoryBody : Bytes := home.head true ++ ((block.startOps home flag pieces).flatMap Op.code ++ [0x0b])

/-- Functions: the start function, what sets the globals, `__wasm_init_memory`, `__wasm_init_tls` and `__wasm_apply_data_relocs`. -/
def output (start globals memory thread data : Bytes) : Module where
  types := #[⟨[],[]⟩,⟨[.i32],[]⟩]
  imports := #[⟨"env","__memory_base",.global ⟨.i32,false⟩⟩,⟨"env","__table_base",.global ⟨.i32,false⟩⟩,⟨"env","memory",.memory ⟨1,some 1,true,false,none⟩⟩]
  functions := #[⟨0,⟨start.toArray⟩⟩,⟨0,⟨globals.toArray⟩⟩,⟨0,⟨memory.toArray⟩⟩,⟨1,⟨thread.toArray⟩⟩,⟨0,⟨data.toArray⟩⟩]
  globals := #[⟨⟨.i32,true⟩,⟨#[0x41,0,0x0b]⟩⟩,⟨⟨.i32,true⟩,⟨#[0x41,0,0x0b]⟩⟩,⟨⟨.i32,true⟩,⟨#[0x41,0,0x0b]⟩⟩]
  exports := #[⟨"__wasm_init_tls",.func,3⟩,⟨"__wasm_apply_data_relocs",.func,4⟩]
  start := some 0
  data := #[⟨.passive,⟨#[7,0,0,0,0,0,0,0]⟩⟩,⟨.passive,⟨#[9,0,0,0,0,0,0,0]⟩⟩]
  customs := #[⟨"dylink.0",⟨#[1,4,32,4,0,0]⟩⟩]

def out : Module := output (body [.call 1,.call 2]) (body (setOps false sets)) memoryBody (body (block.threadOps false pieces)) (body (storeOps false (some 0) stores))

theorem size_ : memorySize out = 32 := by decide +kernel

theorem ready : block.Ready out home flag pieces where
  home := ⟨by decide +kernel,by decide +kernel,by
    show homeBase out = .memory ∧ (bootFrame out).look 0 = some ⟨.memory,0⟩
    decide +kernel⟩
  small := by decide +kernel
  filled := by
    intro p m
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    all_goals refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun s h => ?_⟩
    · cases h; exact ⟨_,rfl,by decide +kernel,by decide⟩
    · cases h; exact ⟨_,rfl,by decide +kernel,by decide⟩
    · cases h
  other := by rintro g h; cases h; decide +kernel
  base := by decide +kernel
  pointers := by decide +kernel
  plain h := by cases h
  aligned := by decide +kernel
  apart := by decide +kernel

theorem laid : Laid out block pieces where
  apart := by unfold Chunk.Apart; decide +kernel
  inside := by decide +kernel
  distinct := by decide +kernel
  shared := by decide +kernel
  passive := by
    intro d m i e
    have m : d ∈ [(⟨.passive,⟨#[7,0,0,0,0,0,0,0]⟩⟩ : WasmLink.Data),⟨.passive,⟨#[9,0,0,0,0,0,0,0]⟩⟩] := Array.mem_toList_iff.mpr m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> intro h <;> cases h

theorem starts : functionAt out 0 = some (⟨[],[]⟩,body [.call 1,.call 2]) := by decide +kernel
theorem inlined : inlined? out (body [.call 1,.call 2]) = some (setOps false sets ++ block.startOps home flag pieces) := by decide +kernel

theorem opens : Opens out home (setOps false sets) [(4,⟨.memory,0⟩)] where
  plain := by decide +kernel
  runs := by
    have all : Sets out false sets := by
      intro s m
      obtain rfl := List.mem_singleton.mp m
      refine ⟨⟨⟨.memory,0⟩,by decide +kernel,by decide +kernel⟩,fun t m' => ?_⟩
      obtain rfl := List.mem_singleton.mp m'
      unfold Computed.Reads
      decide +kernel
    have := runs_sets rfl all
    rwa [show (valuesOf out sets).reverse = [(4,⟨.memory,0⟩)] by decide +kernel] at this
  kept := by rintro g h; cases h; decide +kernel

/-- **Memory has what the pieces say.** -/
theorem fills : writes out = (pieces.map (·.store out)).reverse.map Store.write := ready.writes laid opens rfl starts inlined

/-! ## The link -/

/-- One file, whose thread-local points to its variable. -/
def file : ObjectFile := {(default : ObjectFile) with
  module := {data := #[⟨.passive,⟨#[7,0,0,0,0,0,0,0]⟩⟩,⟨.passive,⟨#[9,0,0,0,0,0,0,0]⟩⟩]}
  symbols := #[⟨"variable",.data,.data 0 0 4,none,2⟩]
  segments := #[⟨".data.variable",2,0⟩,⟨".tdata.pointer",2,2⟩]
  data := #[#[⟨4,5,.symbol 0,0⟩],#[⟨4,5,.symbol 0,0⟩]]}

def link : Link where
  options := {output := .library, shared := true}
  files := #[file]
  listed := [0]
  direct := [0]
  groups := {}
  chosen := {}

def image : Image where
  place := (((({} : Std.HashMap Thing Nat).insert (.data 0 0 0) 0).insert (.data 0 1 0) 8).insert (.made "__tls_base") 2).insert (.made threadName) 3
  threadBase := 8
  threadSize := 8

theorem at_ (t : Thing) : image.at t = if t = .made threadName then some 3 else if t = .made "__tls_base" then some 2 else
    if t = .data 0 1 0 then some 8 else if t = .data 0 0 0 then some 0 else none := by
  unfold image Image.at
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := t)]

theorem claimed : link.claim image 0 (some 8) ⟨4,5,.symbol 0,0⟩ = .ok (.stored 12 (.data 0 0 0) 0) := by rfl

theorem stored : link.StoredIn image 12 :=
  ⟨0,1,0,8,_,_,_,⟨4,5,.symbol 0,0⟩,_,by simp [at_],rfl,by decide +kernel,claimed,rfl⟩

theorem boot : (boot? out).isSome = true := by decide +kernel
theorem boot_ : boot? out = some ((boot? out).get boot) := (Option.some_get _).symm

/-- What the start function does in every thread. -/
theorem others : ((boot? out).get boot).others.sets.reverse = [(4,⟨.memory,0⟩)] := by decide +kernel

theorem start_ : startEffects? out = some {globals := .ofList [(4,⟨.memory,0⟩)]} := by
  unfold startEffects?
  rw [ite_eq_left (by decide +kernel),boot_,← others]; rfl

theorem look : ({globals := .ofList [(4,⟨.memory,0⟩)]} : Effects).global? out 0 = some ⟨.memory,0⟩ := by
  have none_ : (Std.HashMap.ofList [(4,(⟨.memory,0⟩ : Address))])[0]? = none := by
    rw [Std.HashMap.getElem?_ofList_of_contains_eq_false (by decide)]
  simp only [Effects.global?,none_]
  decide +kernel

theorem threads : (Computed.plus 0 0).value (Work.global? {sets := block.sets} out (threadFrame out image)) = some ⟨.memory,0⟩ := by
  unfold Computed.value Work.global?
  have frame : (threadFrame out image).look 0 = some ⟨.memory,0⟩ := by
    show ((startEffects? out).bind (·.global? out 0)) = _
    rw [start_]; exact look
  simp only [frame,show List.lookup 0 block.sets = none by decide +kernel,Option.map_some]
  decide +kernel

theorem good : block.Good out (threadFrame out image) false ((boot? out).get boot).first.drops pieces where
  width := by decide +kernel
  room := by decide +kernel
  small := by decide +kernel
  pointers := by decide +kernel
  copied := by
    intro p m local_ s is
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · cases local_
    · cases is; exact ⟨⟨_,rfl,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
    · cases local_
  stores := by
    intro s m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by decide +kernel,by decide +kernel,⟨.memory,0⟩,threads,by decide +kernel⟩
  apart := List.pairwise_singleton _ _

/-- Each thread's block starts like that of the first. -/
theorem same : block.Same out pieces := by
  unfold Block.Same
  decide +kernel

theorem value_ : (Computed.plus 0 0).value (({globals := .ofList [(4,⟨.memory,0⟩)]} : Effects).global? out) = some ⟨.memory,0⟩ := by
  simp only [Computed.value,look,Option.map_some]

/-- The relocator stores the address in the data, not the one in the thread-local. -/
theorem relocated : Relocates link image out home stores {globals := .ofList [(4,⟨.memory,0⟩)]} where
  code := .inr ⟨⟨"__wasm_apply_data_relocs",.func,4⟩,_,by decide +kernel,(by decide +kernel : functionAt out 4 = some (⟨[],[]⟩,body (storeOps false (some 0) stores))),by decide +kernel⟩
  base := by
    change Effects.global? _ out 0 = some ⟨homeBase out,0⟩
    rw [show homeBase out = .memory by decide +kernel]; exact look
  fits := by
    intro s m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by decide,⟨.memory,0⟩,value_,by decide +kernel⟩
  apart := List.pairwise_singleton _ _
  stored := by
    intro s m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨0,0,0,0,_,_,_,⟨4,5,.symbol 0,0⟩,_,by simp [at_],rfl,by decide +kernel,(by rfl : link.claim image 0 (some 0) ⟨4,5,.symbol 0,0⟩ = .ok (.stored 4 (.data 0 0 0) 0)),rfl⟩

/-- Both addresses are there before the program needs them. -/
theorem holds : storedAt? out image 4 = some (4,⟨.memory,0⟩) ∧ storedAt? out image 12 = some (4,⟨.memory,0⟩) := by
  constructor
  · unfold storedAt? Preparation.storedAt?
    rw [ite_eq_right (by decide +kernel)]
    obtain ⟨e,body,found,there,code⟩ := relocated.code.resolve_left nofun
    obtain ⟨e',does,is⟩ := relocates found there code rfl relocated.base relocated.fits relocated.apart
    show ((startEffects? out).bind (relocate? out)).bind (·.stores[4]?) = _
    rw [start_,Option.bind_some,does,Option.bind_some,is]
    exact ⟨rfl,_,.head _,rfl,value_⟩
  · unfold storedAt? Preparation.storedAt?
    rw [ite_eq_left (by decide +kernel)]
    show (setup out image).bind _ = _
    have at_ : image.at (.made threadName) = some 3 := by simp [at_]
    unfold setup
    rw [at_,Option.bind_some,block.setup_reads boot_ (by decide +kernel : functionAt out 3 = some (⟨[pointerType out],[]⟩,body (block.threadOps false pieces)))
      (by decide +kernel) good]
    simp only [Option.bind_some,fieldsOf,block,List.filterMap_cons,List.filterMap_nil]
    have := threads
    simp only [block] at this
    rw [this]
    decide +kernel

#print axioms same
#print axioms holds
end WasmLink.Meaning.LibraryExample
