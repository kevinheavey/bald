import WasmLinkerOrder
import WasmLinkerParts
import WasmLinkerWraps

/-! A program with start-up code, for which the assumptions of these proofs hold together. Its one file has two constructors, a third that is missing
and weak, a destructor, and an exported command with a parameter. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_linker_code LinkBytes
open WasmLink.Meaning (Link Image Thing functionAt typeAt ops?)
namespace WasmLinkerExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The link as the Lean linker has it -/

/-- Function 0 is an import, for the missing constructor. `second` has a result. -/
def file : WasmLink.ObjectFile := {(default : WasmLink.ObjectFile) with
  module := {types := #[⟨[],[]⟩,⟨[.i32],[.i32]⟩,⟨[],[.i32]⟩], imports := #[⟨"env","absent",.func 0⟩], functions := #[⟨0,⟨#[]⟩⟩,⟨2,⟨#[]⟩⟩,⟨1,⟨#[]⟩⟩,⟨0,⟨#[]⟩⟩]}
  symbols := #[⟨"first",.func,.index 1,none,2⟩,⟨"second",.func,.index 2,none,2⟩,⟨"run",.func,.index 3,none,0⟩,⟨"__wasm_call_dtors",.func,.index 4,none,0⟩,
    ⟨"absent",.func,.undefined,some 0,0x11⟩]
  inits := [(101,0),(100,1),(102,4)]}

def small : Link where
  options := {exports := ["run"]}
  files := #[file]
  listed := [0]
  direct := [0]
  groups := {}
  chosen := (({} : Std.HashMap String WasmLink.Meaning.Row).insert "__wasm_call_dtors" (0,3)).insert "run" (0,2)

def image : Image where
  place := ((((((({} : Std.HashMap Thing Nat).insert (.made "__wasm_call_ctors") 0).insert (.func 0 1) 2).insert (.func 0 2) 3).insert (.func 0 3) 4).insert
    (.func 0 4) 5).insert (.command (.func 0 3)) 6)
  live := [0]

/-- What Bald writes: the calls of the constructors, and the functions around commands. -/
def output (constructors : List UInt8) (wraps : List (Nat × List UInt8)) : WasmLink.Module :=
  {types := file.module.types, functions := #[⟨0,⟨constructors.toArray⟩⟩,⟨0,⟨#[0,0,11]⟩⟩,⟨0,⟨#[0,11]⟩⟩,⟨2,⟨#[0,65,0,11]⟩⟩,⟨1,⟨#[0,32,0,11]⟩⟩,⟨0,⟨#[0,11]⟩⟩] ++
    (wraps.map fun w => ⟨w.1,⟨w.2.toArray⟩⟩).toArray}

theorem at_ (t : Thing) : image.at t = if t = .command (.func 0 3) then some 6 else if t = .func 0 4 then some 5 else if t = .func 0 3 then some 4 else
    if t = .func 0 2 then some 3 else if t = .func 0 1 then some 2 else if t = .made "__wasm_call_ctors" then some 0 else none := by
  unfold image Image.at
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := t)]

theorem chosen_ (z : String) : small.chosen[z]? = if z = "run" then some (0,2) else if z = "__wasm_call_dtors" then some (0,3) else none := by
  unfold small
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := z)]

theorem lists_ : ∀ i ∈ [0,1,4], small.lists (0,i) = true := by
  intro i m
  fin_cases m <;> simp [small,file,Link.lists,Link.defines,Link.symbol?,Link.keeps] <;> decide +kernel

theorem running_ : small.running image.live image.has = [(0,1),(0,0),(0,4)] := by
  have a := lists_ 0 (by simp)
  have b := lists_ 1 (by simp)
  have c := lists_ 4 (by simp)
  have : small.constructors = [(0,1),(0,0),(0,4)] := by
    unfold Link.constructors
    simp [show small.listed = [0] from rfl,show small.files[0]? = some file from rfl,show file.inits = [(101,0),(100,1),(102,4)] from rfl,a,b,c,
      List.mergeSort,List.MergeSort.Internal.splitInTwo,List.merge]
  unfold Link.running
  rw [this]
  simp [Link.runs,show image.live = [0] from rfl]

theorem means_ (z : String) : small.options.means z = z := by simp [small,WasmLink.Meaning.Options.means]

/-- The missing constructor is function 1, which traps. -/
def stub (r : WasmLink.Meaning.Row) : Option Nat := if r = (0,4) then some 1 else none

theorem absent_ : small.callee 0 4 = .ok (.trap ⟨[],[]⟩) := by
  have none_ : small.chosen["absent"]? = none := by rw [chosen_]; simp
  have there : small.files[0]? = some file := rfl
  have means : small.options.means "absent" = "absent" := means_ _
  have undefined : small.undefined 0 4 ⟨"absent",.func,.undefined,some 0,0x11⟩ "absent" = .ok .null := by
    have h : small.makes .func "absent" = false := by decide +kernel
    have s : small.supplied["absent"]? = none := by simp [small]
    have w : small.wanted["absent"]? = none := by simp [small]
    unfold Link.undefined
    simp only [h,s,w,show WasmLink.Meaning.Symbol.weak ⟨"absent",.func,.undefined,some 0,0x11⟩ = true by decide +kernel,
      show small.options.movable = false by decide +kernel,show small.options.dynamic = false by decide +kernel]
    simp
  have here : file.symbols[4]? = some ⟨"absent",.func,.undefined,some 0,0x11⟩ := rfl
  have open_ : WasmLink.Meaning.Symbol.isLocal ⟨"absent",.func,.undefined,some 0,0x11⟩ = false := by decide +kernel
  unfold Link.callee Link.referent
  simp only [there,show small.declared 0 4 = some ⟨[],[]⟩ by decide +kernel,WasmLink.Meaning.must,Bind.bind,Except.bind]
  rw [here]
  simp only [open_,means,none_,undefined,Bool.false_eq_true,ite_false]

theorem calls_ : (small.running image.live image.has).map (small.construct image stub) =
    [(3,1),(2,0),(1,0)].map fun c => some (WasmLink.Meaning.callOps c.1 c.2) := by
  rw [running_]
  have a : small.callee 0 0 = .ok (.thing (.func 0 1) 0) := by rfl
  have b : small.callee 0 1 = .ok (.thing (.func 0 2) 0) := by rfl
  have a' : small.typeOf (.func 0 1) = some ⟨[],[]⟩ := by decide +kernel
  have b' : small.typeOf (.func 0 2) = some ⟨[],[.i32]⟩ := by decide +kernel
  simp [Link.construct,a,b,absent_,a',b',at_,stub,WasmLink.Meaning.callOps]

theorem ends_ : small.destructors = some (.func 0 4) := by
  unfold Link.destructors
  rw [chosen_]
  simp [small,file,Link.symbol?,Link.definition]

theorem command_ {t : Thing} {n : Nat} (h : image.at (.command t) = some n) : t = .func 0 3 ∧ n = 6 := by
  rw [at_] at h
  simp only [Thing.command.injEq,reduceCtorEq,ite_false] at h
  split at h
  · next e => cases h; exact ⟨e,rfl⟩
  · cases h

/-! ## The same for Bald -/

def calls : Slice (Std.U32 × Std.Usize) := (Array.make 3#usize [(3#u32,1#usize),(2#u32,0#usize),(1#u32,0#usize)]).to_slice

/-- The function around the command. -/
def wrap (_ : Unit) (r : Std.Usize × Std.Usize) : Result (core.result.Result (Std.U32 × alloc.vec.Vec Std.U8) Unit) := do
  let w ← command (some 0#u32) 1#u32 4#u32 (some 5#u32)
  ok (if r = (0#usize,3#usize) then .Ok (1#u32,w) else .Err ())

def wrap_ : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (core.result.Result (Std.U32 × alloc.vec.Vec Std.U8) Unit) :=
  ⟨⟨⟨wrap⟩,fun u r => do let w ← wrap u r; ok (w,())⟩,wrap⟩

/-- The command is exported by two names. -/
def commands : Slice (Std.Usize × Std.Usize) := (Array.make 2#usize [(0#usize,3#usize),(0#usize,3#usize)]).to_slice

/-- One step of a loop, and its last. -/
theorem go {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def,h]; simpa using rest
theorem fin {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_def,h]; simp

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < 100) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem wraps_ {w} (ran : command (some 0#u32) 1#u32 4#u32 (some 5#u32) = ok w) :
    ∃ fs, wrappers wrap_ commands 6#u32 () = ok (.Ok (fs,[((0#usize,3#usize),6#u32)])) ∧ fs.val = [(1#u32,w)] := by
  have called : wrap () (0#usize,3#usize) = ok (.Ok (1#u32,w)) := by simp [wrap,ran]
  obtain ⟨o,put⟩ := WasmLinkerWraps.add_key [] (0#usize,3#usize) 6#u32
  obtain ⟨fs,push,is⟩ := pushes (alloc.vec.Vec.new _) (1#u32,w) (by simp)
  have six : (6#u32 + 0#u32 : Result Std.U32) = ok 6#u32 := by
    obtain ⟨n,run,is,_⟩ := Straight.result (U32.add_bv_spec (x := 6#u32) (y := 0#u32) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq is)
  have six' : Std.U32.wrapping_add 6#u32 0#u32 = 6#u32 := by decide +kernel
  refine ⟨fs,?_,is⟩
  have next (i : Nat) (h : i < 2) : core.slice.iter.IteratorSliceIter.next (⟨commands,i⟩ : core.slice.iter.Iter _) =
      ok (some (0#usize,3#usize),⟨commands,i+1⟩) := by
    match i, h with
    | 0, _ => rfl
    | 1, _ => rfl
  have stop : core.slice.iter.IteratorSliceIter.next (⟨commands,2⟩ : core.slice.iter.Iter _) = ok (none,⟨commands,2⟩) := rfl
  unfold wrappers wrappers_loop
  have zero : lift (UScalar.cast .U32 (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × alloc.vec.Vec Std.U8)))) = ok 0#u32 :=
    congrArg ok (UScalar.eq_of_val_eq (by simp))
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,hashbrown_1.map.HashMapKVRandomStateGlobal.new,bind_ok]
  refine go (y := ((⟨commands,1⟩ : core.slice.iter.Iter _),fs,[((0#usize,3#usize),6#u32)])) ?_ (go (y := ((⟨commands,2⟩ : core.slice.iter.Iter _),fs,[((0#usize,3#usize),6#u32)])) ?_ (fin ?_))
  · simp only [wrappers_loop.body,next 0 (by decide),bind_ok,uncurry,WasmLinkerWraps.has_key,List.map_nil,List.not_mem_nil,decide_false,
      Bool.false_eq_true,ite_false,zero]
    first | rw [six] | rw [six',lift]
    simp only [bind_ok,put,uncurry,wrap_,called,core.result.Result.Insts.CoreOpsTry.branch,push]
  · simp only [wrappers_loop.body,next 1 (by decide),bind_ok,uncurry,WasmLinkerWraps.has_key]
    rfl
  · simp only [wrappers_loop.body,stop,bind_ok,uncurry]

theorem type_ (bs ws) : typeAt (output bs ws) 1 = some ⟨[.i32],[.i32]⟩ := rfl

theorem none_ (bs ws) : (WasmLink.Meaning.importsOf (output bs ws) WasmLink.Meaning.isFunc).size = 0 := by
  simp [WasmLink.Meaning.importsOf,output]

theorem first_ (bs ws) : functionAt (output bs ws) 0 = some (⟨[],[]⟩,bs) := by
  simp only [functionAt,WasmLink.Meaning.defined?,none_]
  simp [output,show ∀ out : WasmLink.Module, out.types = file.module.types → typeAt out 0 = some ⟨[],[]⟩ from fun out h => by rw [typeAt,h]; rfl,
    WasmLink.Meaning.toList_data]

theorem second_ (bs ws) : functionAt (output bs ws) 1 = some (⟨[],[]⟩,[0,0,11]) := by
  simp only [functionAt,WasmLink.Meaning.defined?,none_]
  simp [output,show ∀ out : WasmLink.Module, out.types = file.module.types → typeAt out 0 = some ⟨[],[]⟩ from fun out h => by rw [typeAt,h]; rfl,
    WasmLink.Meaning.toList_data]

theorem last_ (bs b) : functionAt (output bs [(1,b)]) 6 = some (⟨[.i32],[.i32]⟩,b) := by
  simp only [functionAt,WasmLink.Meaning.defined?,none_]
  simp [output,show ∀ out : WasmLink.Module, out.types = file.module.types → typeAt out 1 = some ⟨[.i32],[.i32]⟩ from fun out h => by rw [typeAt,h]; rfl,
    WasmLink.Meaning.toList_data]

theorem starts : ∃ c fs ns, call_constructors calls = ok c ∧ wrappers wrap_ commands 6#u32 () = ok (.Ok (fs,ns)) ∧
    let out := output (bytes c.val).toList (fs.val.map fun w => (w.1.val,(bytes w.2.val).toList))
    small.Made out image 0 "__wasm_call_ctors" ∧ ∀ t n, image.at (.command t) = some n → small.Placed out image n (.command t) := by
  have few : 100 ≤ Std.Usize.max := by scalar_tac
  have room : ((WasmLinkerBodies.asked calls).flatMap WasmLink.Meaning.Op.code).length + 2 ≤ Std.Usize.max := Nat.le_trans (by decide +kernel) few
  have room' : ((WasmLinkerBodies.commandOps (some 0#u32) 1#u32 4#u32 (some 5#u32)).flatMap WasmLink.Meaning.Op.code).length + 2 ≤ Std.Usize.max :=
    Nat.le_trans (by decide +kernel) few
  obtain ⟨c,ran,_⟩ := WasmLinkerBodies.call_constructors_reads calls room
  obtain ⟨w,made,_⟩ := WasmLinkerBodies.command_reads (some 0#u32) 1#u32 4#u32 (some 5#u32) room'
  obtain ⟨fs,run,is⟩ := wraps_ made
  refine ⟨c,fs,_,ran,run,?_,?_⟩
  · refine WasmLinkerBodies.call_constructors_made ran room (stub := stub) (first_ _ _) ?_ calls_
    intro r mem t n callee_ stub_
    rw [running_] at mem
    simp only [stub] at stub_
    split at stub_
    · next e =>
      subst e; cases stub_
      rw [absent_] at callee_; cases callee_
      exact ⟨by decide,[0,0,11],second_ _ _,by decide +kernel⟩
    · cases stub_
  · refine WasmLinkerWraps.wrapped_ok (thing := fun c => .func c.1.val c.2.val) (WasmLinkerWraps.wrappers_ok run (by decide +kernel)).1 ?_ ?_ ?_
    · intro t n h
      obtain ⟨rfl,rfl⟩ := command_ h
      exact ⟨_,_,.head _,rfl,rfl⟩
    · intro r v called
      by_cases e : r = (0#usize,3#usize)
      · subst e
        have : v = (1#u32,w) := by simpa [wrap_,wrap,made,eq_comm] using called
        subst this
        obtain ⟨code,read,is⟩ := WasmLinkerBodies.command_made (l := small) (im := image) (t := .func 0 3) (type := ⟨[.i32],[.i32]⟩) made room' rfl
          (by simp [at_]) (by simp [at_]) (by rw [ends_]; simp [at_])
        exact ⟨_,code,by decide +kernel,type_ _ _,read,is⟩
      · simp [wrap_,wrap,made,e] at called
    · intro i v there
      rw [is] at there ⊢
      match i with
      | 0 => cases there; exact (last_ _ _).trans (congrArg (Option.map (·,(bytes w.val).toList)) (type_ _ _).symm)
      | _+1 => cases there

/-! ## The order of the constructors -/

/-- What the file lists, and the function that the link has for each. -/
def listed : Slice (Std.Usize × Slice (Std.U32 × Std.Usize)) :=
  (Array.make 1#usize [(0#usize,(Array.make 3#usize [(101#u32,0#usize),(100#u32,1#usize),(102#u32,4#usize)]).to_slice)]).to_slice

def answer (r : Std.Usize × Std.Usize) : Option (Std.Usize × Std.Usize) :=
  if r.2 = 0#usize then some (0#usize,1#usize) else if r.2 = 1#usize then some (0#usize,2#usize) else some (1#usize,0#usize)

def ask : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (core.result.Result (Option (Std.Usize × Std.Usize)) Unit) :=
  ⟨⟨⟨fun _ r => ok (.Ok (answer r))⟩,fun _ r => ok (.Ok (answer r),())⟩,fun _ r => ok (.Ok (answer r))⟩

theorem order : ∃ v, ∃ rows : List (Std.Usize × Std.Usize), constructors (core.iter.traits.iterator.IteratorSliceIter _) ask ⟨listed,0⟩ () = ok (.Ok v) ∧
    small.running image.live image.has = rows.map WasmLinkerOrder.row ∧ rows.map answer = v.val.map fun c => some c.2 := by
  have runs : ∃ v, constructors (core.iter.traits.iterator.IteratorSliceIter _) ask ⟨listed,0⟩ () = ok (.Ok v) := by
    obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new _) (101#u32,0#usize,1#usize) (by simp)
    obtain ⟨b,pb,ib⟩ := pushes a (100#u32,0#usize,2#usize) (by simp [ia])
    obtain ⟨c,pc,ic⟩ := pushes b (102#u32,1#usize,0#usize) (by simp [ia,ib])
    obtain ⟨out,sort,_⟩ := ParLaws.stable_ok (s := c.slice) (ParLaws.order_nat (fun c : Std.U32 × Std.Usize × Std.Usize => c.1.val)
      (cmp := fun a b => do
        let (x,_) ← (constructors.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32PairUsizeUsizeU32 (core.iter.traits.iterator.IteratorSliceIter _) ask).call_mut () a
        let (y,_) ← (constructors.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32PairUsizeUsizeU32 (core.iter.traits.iterator.IteratorSliceIter _) ask).call_mut () b
        core.cmp.OrdU32.cmp x y)
      fun ⟨_,_⟩ _ ⟨_,_⟩ _ => by
        simp only [constructors.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32PairUsizeUsizeU32.call_mut,bind_ok,uncurry])
    let list : Slice (Std.U32 × Std.Usize) := (Array.make 3#usize [(101#u32,0#usize),(100#u32,1#usize),(102#u32,4#usize)]).to_slice
    have inner : constructors_loop0_loop0 ask ⟨list,0⟩ () (alloc.vec.Vec.new _) 0#usize = ok (c,none) := by
      refine go (y := ((⟨list,1⟩ : core.slice.iter.Iter _),a)) ?_ (go (y := ((⟨list,2⟩ : core.slice.iter.Iter _),b)) ?_
        (go (y := ((⟨list,3⟩ : core.slice.iter.Iter _),c)) ?_ (fin ?_)))
      · simp only [constructors_loop0_loop0.body,show core.slice.iter.IteratorSliceIter.next (⟨list,0⟩ : core.slice.iter.Iter _) = ok (some (101#u32,0#usize),⟨list,1⟩) from rfl,
          bind_ok,uncurry,ask,core.result.Result.Insts.CoreOpsTry.branch,show answer (0#usize,0#usize) = some (0#usize,1#usize) from rfl,pa]
      · simp only [constructors_loop0_loop0.body,show core.slice.iter.IteratorSliceIter.next (⟨list,1⟩ : core.slice.iter.Iter _) = ok (some (100#u32,1#usize),⟨list,2⟩) from rfl,
          bind_ok,uncurry,ask,core.result.Result.Insts.CoreOpsTry.branch,show answer (0#usize,1#usize) = some (0#usize,2#usize) from rfl,pb]
      · simp only [constructors_loop0_loop0.body,show core.slice.iter.IteratorSliceIter.next (⟨list,2⟩ : core.slice.iter.Iter _) = ok (some (102#u32,4#usize),⟨list,3⟩) from rfl,
          bind_ok,uncurry,ask,core.result.Result.Insts.CoreOpsTry.branch,show answer (0#usize,4#usize) = some (1#usize,0#usize) from rfl,pc]
      · simp only [constructors_loop0_loop0.body,show core.slice.iter.IteratorSliceIter.next (⟨list,3⟩ : core.slice.iter.Iter _) = ok (none,⟨list,3⟩) from rfl,bind_ok,uncurry]
    refine ⟨(alloc.vec.Vec.deref_mut c).2 out,go (y := ((⟨listed,1⟩ : core.slice.iter.Iter _),c)) ?_ (fin ?_)⟩
    · simp only [constructors_loop0.body,show core.slice.iter.IteratorSliceIter.next (⟨listed,0⟩ : core.slice.iter.Iter _) = ok (some (0#usize,list),⟨listed,1⟩) from rfl,
        bind_ok,uncurry,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,inner]
    · simp only [constructors_loop0.body,show core.slice.iter.IteratorSliceIter.next (⟨listed,1⟩ : core.slice.iter.Iter _) = ok (none,⟨listed,1⟩) from rfl,
        bind_ok,uncurry,alloc.vec.Vec.deref_mut,lift,alloc.slice.Slice.sort_by_key]
      erw [sort]
      simp only [bind_ok]
  obtain ⟨v,ran⟩ := runs
  obtain ⟨rows,is,all⟩ := WasmLinkerOrder.constructors_running (answer := answer) (fun r a h => by simpa [ask,eq_comm] using h) (files := listed.val)
    (.cons (t := ⟨listed,1⟩) rfl (.nil (t := ⟨listed,1⟩) rfl)) ran (l := small) (live := image.live) (kept := image.has) rfl (by
      intro f m c n
      obtain rfl : f = (0#usize,(Array.make 3#usize [(101#u32,0#usize),(100#u32,1#usize),(102#u32,4#usize)]).to_slice) := List.mem_singleton.mp m
      have a := lists_ 0 (by simp)
      have b := lists_ 1 (by simp)
      have d := lists_ 4 (by simp)
      have runs (i) : small.runs image.live image.has (0,i) = true := by simp [Link.runs,show image.live = [0] from rfl]
      have n : c ∈ [(101#u32,0#usize),(100#u32,1#usize),(102#u32,4#usize)] := n
      simp only [List.mem_cons,List.not_mem_nil,or_false] at n
      rcases n with rfl | rfl | rfl
      · exact (congrArg₂ and a (runs 0)).symm
      · exact (congrArg₂ and b (runs 1)).symm
      · exact (congrArg₂ and d (runs 4)).symm)
  exact ⟨v,rows,ran,is,all⟩

/-! ## The bodies in the code section -/

/-- A body of one byte. -/
def body (n : Std.U8) : Option (alloc.vec.Vec Std.U8) := some (alloc.slice.Slice.into_vec (Array.make 1#usize [n]).to_slice)

/-- One of each, and two functions that nothing defines. -/
def bodies : Bodies := ⟨body 1#u8,body 2#u8,2#usize,body 3#u8,body 4#u8,body 5#u8,body 6#u8⟩

theorem written : ∃ u v, Bodies.parts bodies = ok (u,v) ∧ bytes u.val = WasmLinkerParts.section_ (WasmLinkerParts.before bodies) ∧
    bytes v.val = WasmLinkerParts.section_ (WasmLinkerParts.after bodies) :=
  WasmLinkerParts.parts_ok bodies (by decide +kernel) (Nat.le_trans (m := 100) (by decide +kernel) (by scalar_tac))

/-- With an import, and three functions of a file, the first of which adapts a signature. -/
def numbers : WasmFunctionSpace.Before := ⟨1,true,true,1,2,true,true,true⟩

/-- The second function that nothing defines is number 5 of the module, and what fills memory is number 7. -/
theorem placed : ∃ t u, (WasmLinkerParts.before bodies ++ [[7#u8]] ++ WasmLinkerParts.after bodies ++ [[8#u8],[9#u8]] ++ [[10#u8]])[4]? = some t ∧
    WasmLinkerParts.Is bodies (.missing 1) t ∧
    (WasmLinkerParts.before bodies ++ [[7#u8]] ++ WasmLinkerParts.after bodies ++ [[8#u8],[9#u8]] ++ [[10#u8]])[6]? = some u ∧ WasmLinkerParts.Is bodies (.own .memory) u := by
  have all {n f} := WasmLinkerParts.parts_placed (p := numbers) (b := bodies) (fs := [(0,2),(0,0),(0,1)]) (ts := [[7#u8]]) (us := [[8#u8],[9#u8]]) (last := [[10#u8]]) (n := n) (f := f)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl
  obtain ⟨t,a,b⟩ := all (n := 5) (f := .missing 1) (by decide +kernel) (by decide)
  obtain ⟨u,c,d⟩ := all (n := 7) (f := .own .memory) (by decide +kernel) (by decide)
  exact ⟨t,u,a,b,c,d⟩

#print axioms starts
#print axioms order
#print axioms written
#print axioms placed
end WasmLinkerExample
