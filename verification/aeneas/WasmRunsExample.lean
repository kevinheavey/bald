import WasmReachRuns
import WasmReachCases

/-! Two files with the same constructor in a COMDAT group, for which the assumptions about them hold together. The second file isn't live, but its
constructor is the first file's function, which the module has. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk WasmReachCases WasmReach
open WasmLink.Meaning (Link Image Thing)
namespace WasmRunsExample
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## For the Lean linker -/

def file : WasmLink.ObjectFile := {(default : WasmLink.ObjectFile) with
  module := {types := #[⟨[],[]⟩], functions := #[⟨0,⟨#[0,11]⟩⟩]}, symbols := #[⟨"setup",.func,.index 0,none,1⟩], code := #[#[]], comdats := [⟨"g",[.func 0]⟩], inits := [(1,0)]}

def link : Link where
  options := default
  files := #[file,file]
  listed := [0,1]
  direct := [0,1]
  groups := ({} : Std.HashMap String Nat).insert "g" 0
  chosen := ({} : Std.HashMap String WasmLink.Meaning.Row).insert "setup" (0,0)

theorem chosen_ (z : String) : link.chosen[z]? = if z = "setup" then some (0,0) else none := by
  unfold link
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq,Std.HashMap.getElem?_empty,eq_comm (a := z)]

theorem means_ (z : String) : link.options.means z = z := rfl

theorem defines_ : link.defines (0,0) = true ∧ link.defines (1,0) = false := by
  simp [link,file,WasmLink.Meaning.Link.defines,WasmLink.Meaning.Link.symbol?,WasmLink.Meaning.Link.keeps,WasmLink.Meaning.Definition.part?]
  trace_state

theorem rows_ {f i s} (h : link.symbol? (f,i) = some s) : (f = 0 ∨ f = 1) ∧ i = 0 ∧ s = ⟨"setup",.func,.index 0,none,1⟩ := by
  match f, i with
  | 0, 0 => cases h; exact ⟨.inl rfl,rfl,rfl⟩
  | 1, 0 => cases h; exact ⟨.inr rfl,rfl,rfl⟩
  | 0, _+1 => cases h
  | 1, _+1 => cases h
  | _+2, _ => cases h

theorem offers_ {z r} (h : link.offers z r = true) : z = "setup" ∧ r = (0,0) := by
  obtain ⟨f,i⟩ := r
  unfold WasmLink.Meaning.Link.offers at h
  cases e : link.symbol? (f,i) with
  | none => rw [e] at h; simp at h
  | some s =>
    obtain ⟨hf,rfl,rfl⟩ := rows_ e
    rw [e] at h
    rcases hf with rfl | rfl
    · simp at h; exact ⟨h.2.1.symm,rfl⟩
    · rw [defines_.2] at h; cases h

theorem chosen : WasmLink.Meaning.Chosen link where
  offered := by
    intro z r h
    rw [chosen_] at h
    split at h
    · next e =>
      subst e; cases h
      unfold WasmLink.Meaning.Link.offers
      rw [defines_.1]; decide +kernel
    · cases h
  best := by
    intro z r s h hs
    obtain ⟨rfl,rfl⟩ := offers_ h
    exact .inl ⟨(0,0),s,by simp [chosen_],hs,rfl,fun _ => rfl⟩

/-! ## For Bald -/

def setup : Str := toStr "setup"
def constructor_ (discarded : Bool) : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with kind := 0#u8, flags := 1#u32, «name» := setup }]
  code := vec [{ chunk with discarded }]
  comdats := vec [⟨toStr "g",.new _,discarded⟩]
  constructors := vec [(1#u32,0#usize)] }

def both : Slice bald_wasm_object.object.Object := slice [constructor_ false,constructor_ true]
def look : core.ops.function.Fn Unit Str (Option (Std.Usize × Std.Usize)) :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok (some (0#usize,0#usize)) }, call_mut := fun _ _ => ok (some (0#usize,0#usize), ()) },
    call := fun _ _ => ok (some (0#usize,0#usize)) }
def same : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Std.Usize × Std.Usize) :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok (0#usize,0#usize) }, call_mut := fun _ _ => ok ((0#usize,0#usize), ()) }, call := fun _ _ => ok (0#usize,0#usize) }

/-- Both names lead to the first file's function. -/
def res (_ : Std.Usize × Std.Usize) : Std.Usize × Std.Usize := (0#usize,0#usize)

/-- Only the first file's function is live. -/
def live : reach.Marks := { marks 0#u64 0#u64 with code := bits [(0#usize,1#usize),(1#usize,1#usize)] [1#u64,0#u64] }

theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val l h
theorem both_ : both.val = [constructor_ false,constructor_ true] := Slice.from_val _ _
theorem symbols_ (d) : (constructor_ d).symbols.val = [{ symbol with kind := 0#u8, flags := 1#u32, «name» := setup }] := vec_val _ _
theorem code_ (d) : (constructor_ d).code.val = [{ chunk with discarded := d }] := vec_val _ _
theorem comdats_ (d) : (constructor_ d).comdats.val = [⟨toStr "g",.new _,d⟩] := vec_val _ _
theorem constructors_ (d) : (constructor_ d).constructors.val = [(1#u32,0#usize)] := vec_val _ _

theorem each {o : bald_wasm_object.object.Object} (m : o ∈ both.val) : ∃ d, o = constructor_ d := by
  rw [both_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨_,rfl⟩

theorem dropped (d) {s} (m : s ∈ (constructor_ d).symbols.val) : Dropped (constructor_ d) s ↔ d = true := by
  rw [symbols_,List.mem_singleton] at m
  subst m
  unfold Dropped Undefined Loose
  rw [comdats_]
  have : (constructor_ d).imports.val = [] := rfl
  simp [code_,this,symbol]

theorem at_slice {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : s.val[i.val]? = some x) : Slice.index_usize s i = ok x := by
  unfold Slice.index_usize
  simp [h]
theorem at_index {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_usize v i = ok x :=
  at_slice (s := v.slice) h

abbrev named : bald_wasm_object.object.Symbol := { symbol with kind := 0#u8, flags := 1#u32, «name» := setup }

theorem defined : bald_wasm_object.object.Symbol.undefined named = ok false ∧ bald_wasm_object.object.Symbol.common named = ok false ∧
    bald_wasm_object.object.Symbol.absolute named = ok false ∧ bald_wasm_object.object.Symbol.local named = ok false := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [bald_wasm_object.object.Symbol.undefined,bald_wasm_object.object.Symbol.common,bald_wasm_object.object.Symbol.absolute,
    bald_wasm_object.object.Symbol.local,lift] <;> decide +kernel

theorem index_ : (UScalar.cast .Usize named.index : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp [symbol])
theorem length_ (d) : (constructor_ d).imports.len = 0#usize := rfl
theorem zero : ((0#usize : Std.Usize) - (0#usize : Std.Usize) : Result Std.Usize) = ok 0#usize := by
  obtain ⟨n,run,is⟩ := Straight.result (Usize.sub_spec (x := 0#usize) (y := 0#usize) (Nat.le_refl _))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by simpa using is))
theorem zero' : Std.Usize.wrapping_sub (0#usize) (0#usize) = 0#usize := UScalar.eq_of_val_eq (by simp [Usize.wrapping_sub_val_eq])

theorem run : constructor.runs same look both live.code (1#usize,0#usize) false () () = ok (some (0#usize,0#usize)) := by
  have o1 : Slice.index_usize both 1#usize = ok (constructor_ true) := at_slice (by rw [both_]; rfl)
  have o0 : Slice.index_usize both 0#usize = ok (constructor_ false) := at_slice (by rw [both_]; rfl)
  have s1 : alloc.vec.Vec.index_usize (constructor_ true).symbols 0#usize = ok named := at_index (by rw [symbols_]; rfl)
  have s0 : alloc.vec.Vec.index_usize (constructor_ false).symbols 0#usize = ok named := at_index (by rw [symbols_]; rfl)
  obtain ⟨d1,d2,d3,d4⟩ := defined
  have some_ : alloc.vec.Vec.is_empty (constructor_ true).comdats = ok false := by simp [alloc.vec.Vec.is_empty,comdats_]
  have code1 : alloc.vec.Vec.index_usize (constructor_ true).code 0#usize = ok { chunk with discarded := true } := at_index (by rw [code_]; rfl)
  have grouped : bald_wasm_object.object.Object.groupable (constructor_ true) named = ok (some { chunk with discarded := true }) := by
    unfold bald_wasm_object.object.Object.groupable
    simp only [some_,bind_ok,Bool.false_eq_true,ite_false,d1,d2,d3]
    first
    | change (do
        let i ← lift (UScalar.cast .Usize named.index)
        let i2 ← (i - (constructor_ true).imports.len : Result Std.Usize)
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) (constructor_ true).code i2
        ok (some c)) = _
      rw [show (UScalar.cast .Usize named.index : Std.Usize) = 0#usize from index_,length_]
      simp [lift,zero,code1]
    | change (do
        let i ← lift (UScalar.cast .Usize named.index)
        let i2 ← lift (Std.Usize.wrapping_sub i (constructor_ true).imports.len)
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) (constructor_ true).code i2
        ok (some c)) = _
      rw [show (UScalar.cast .Usize named.index : Std.Usize) = 0#usize from index_,length_]
      simp [lift,zero',code1]
  have gone : bald_wasm_object.object.Object.discarded (constructor_ true) named = ok true := by
    unfold bald_wasm_object.object.Object.discarded
    rw [grouped]
    change (do
      let o ← ok (some { chunk with discarded := true })
      core.option.Option.is_some_and bald_wasm_object.object.Object.discarded.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ChunkBool o ()) = _
    simp [core.option.Option.is_some_and,bald_wasm_object.object.Object.discarded.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ChunkBool.call_once]
  have stays : constructor.stays both live.code (0#usize,0#usize) = ok true := by
    unfold constructor.stays
    simp only [uncurry,o0,s0,bind_ok,alloc.vec.Vec.index_slice_index,d1,Bool.false_eq_true,ite_false,lift]
    rw [ite_eq_left (by trivial),show (UScalar.cast .Usize symbol.index : Std.Usize) = 0#usize from index_,length_]
    first | rw [zero] | rw [zero']
    try simp only [bind_ok]
    have row : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Std.Usize × Std.Usize)) (vec [(0#usize,1#usize),(1#usize,1#usize)]).slice 0#usize = ok (some (0#usize,1#usize)) := by
      have : (vec [(0#usize,1#usize),(1#usize,1#usize)]).slice.val = _ := vec_val _ _
      simp [core.slice.Slice.get,this]
    show bald_wasm_values.reachable.Reachable.contains (.Bits (vec [(0#usize,1#usize),(1#usize,1#usize)]) (vec [1#u64,0#u64]) 0#usize) (0#usize,0#usize) = _
    simp only [bald_wasm_values.reachable.Reachable.contains,uncurry]
    rw [show alloc.vec.Vec.deref (vec [(0#usize,1#usize),(1#usize,1#usize)]) = (vec [(0#usize,1#usize),(1#usize,1#usize)]).slice from rfl,row]
    have divide : (0#usize / 64#usize : Result Std.Usize) = ok 0#usize := by
      obtain ⟨n,run,is⟩ := Straight.result (Usize.div_spec 0#usize (y := 64#usize) (by decide))
      rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using is))
    have rest : (0#usize % 64#usize : Result Std.Usize) = ok 0#usize := by
      obtain ⟨n,run,is⟩ := Straight.result (Usize.rem_spec 0#usize (y := 64#usize) (by decide))
      rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using is))
    have word : alloc.vec.Vec.index_usize (vec [1#u64,0#u64]) 0#usize = ok 1#u64 := at_index (by rw [vec_val]; rfl)
    have tested : (1#u64 &&& 1#u64 : Std.U64) = 1#u64 := by decide +kernel
    have sum : (0#usize + 0#usize : Result Std.Usize) = ok 0#usize := by
      obtain ⟨n,run,is⟩ := Straight.result (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
      rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using is))
    have sum' : Std.Usize.wrapping_add 0#usize 0#usize = 0#usize := UScalar.eq_of_val_eq (by simp [Usize.wrapping_add_val_eq])
    have shifted : (1#u64 <<< 0#usize : Result Std.U64) = ok 1#u64 := by
      obtain ⟨n,run,is⟩ := Straight.result (U64.ShiftLeft_spec 1#u64 0#usize (by decide))
      rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (is.1.trans (by simp [U64.size,U64.numBits])))
    have shifted' : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 0#usize) = 1#u64 := by
      rw [show (UScalar.cast .U32 0#usize : Std.U32) = 0#u32 from UScalar.eq_of_val_eq (by simp)]
      decide +kernel
    simp [core.option.Option.is_some_and,bald_wasm_values.reachable.Reachable.contains.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2PairUsizeUsizeBool.call_once,
      divide,rest,sum,sum',shifted,shifted',word,lift,tested]
  unfold constructor.runs
  simp only [uncurry,o1,s1,bind_ok,alloc.vec.Vec.index_slice_index,gone,ite_true,d4,Bool.false_eq_true,ite_false,look,core.option.Try.branch,stays]

theorem agreed : link.beyond = none := by
  have rows : link.rows = [(0,0),(1,0)] := by decide +kernel
  have s0 : link.symbol? (0,0) = some ⟨"setup",.func,.index 0,none,1⟩ := rfl
  have s1 : link.symbol? (1,0) = some ⟨"setup",.func,.index 0,none,1⟩ := rfl
  have speaks : link.speaks ⟨"setup",.func,.index 0,none,1⟩ = ["setup"] := by decide +kernel
  have types : link.split link.signature = none := by
    unfold WasmLink.Meaning.Link.split
    cases h : link.signature (0,0) <;>
      simp [rows,s0,s1,speaks,show link.signature (1,0) = link.signature (0,0) from rfl,h,Std.HashMap.getElem?_insert]
  have none_ {α : Type} [DecidableEq α] (f : WasmLink.Meaning.Row → Option α) (h0 : f (0,0) = none) (h1 : f (1,0) = none) : link.split f = none := by
    unfold WasmLink.Meaning.Link.split
    simp [rows,s0,s1,h0,h1]
  have imports := none_ link.imports (by decide +kernel) (by decide +kernel)
  have threads := none_ link.perThread (by decide +kernel) (by decide +kernel)
  have disputed : link.disputed = none := by unfold WasmLink.Meaning.Link.disputed; rw [threads]; rfl
  unfold WasmLink.Meaning.Link.beyond
  rw [types,imports,disputed,show link.hides = none by decide +kernel,show link.numbered = none by decide +kernel,show link.mismarked = none by decide +kernel,
    show link.stretched = none by decide +kernel]
  rfl

theorem fits : (selected both.val res id fun _ => none).Fits link where
  apart _ _ _ _ h := h
  defined := by
    intro f i o s hf hs _ d
    have both : link.symbol? (f,i) = some s := by simp [WasmLink.Meaning.Link.symbol?,hf,hs]
    obtain ⟨which,rfl,rfl⟩ := rows_ both
    rcases which with rfl | rfl
    · cases hf
      show ((WasmRunsExample.both.val)[0]?).bind (fun o => (o.symbols.val[0]?).bind (standing o)) = _
      rw [both_]
      show ((constructor_ false).symbols.val[0]?).bind (standing (constructor_ false)) = _
      rw [symbols_]
      decide +kernel
    · rw [defines_.2] at d; cases d
  undefined := by intro f i s h u; obtain ⟨_,_,rfl⟩ := rows_ h; cases u
  own := by intro f i s h _ l; obtain ⟨_,_,rfl⟩ := rows_ h; exact absurd l (by decide +kernel)
  chosen := by
    intro f i s c h _ _ hc
    obtain ⟨which,rfl,rfl⟩ := rows_ h
    rw [means_,chosen_,ite_eq_left rfl] at hc
    cases hc
    have leads : (selected both.val res id fun _ => none).to f 0 = (0,0) := by
      have : 2 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      exact ite_eq_left (show f < 2^System.Platform.numBits ∧ 0 < 2^System.Platform.numBits by omega)
    rw [leads]
    exact ⟨rfl,rfl,fun _ => rfl⟩
  rest := by
    intro f i s h _ _ hc
    obtain ⟨_,_,rfl⟩ := rows_ h
    rw [means_,chosen_,ite_eq_left rfl] at hc
    cases hc
  agreed := agreed
  made _ _ _ := rfl

theorem sources : Sources both.val res (fun _ => some (0#usize,0#usize)) link id (fun _ => none) := by
  refine ⟨fits,?_,chosen,?_,nofun⟩
  · intro f o i s n hf hs hd
    obtain ⟨which,rfl,rfl⟩ := rows_ (i := i) (s := s) (f := f) (by simp [WasmLink.Meaning.Link.symbol?,hf,hs])
    cases hd
    rcases which with rfl | rfl <;> cases hf <;> decide +kernel
  · intro f p o s same_ ho hs _
    have mo := List.mem_of_getElem? ho
    have ms := List.mem_of_getElem? hs
    obtain ⟨d,rfl⟩ := each mo
    have gone := dropped d ms
    have file : p.1.val = f := congrArg Prod.fst same_
    rw [file,both_] at ho
    rw [symbols_] at hs
    obtain ⟨zero_,rfl⟩ : p.2.val = 0 ∧ named = s := by
      match h : p.2.val with
      | 0 => rw [h] at hs; cases hs; exact ⟨rfl,rfl⟩
      | _+1 => rw [h] at hs; cases hs
    rw [zero_]
    have kinds : (named.flags.val &&& 3 = 2 ↔ WasmLink.Meaning.Symbol.isLocal ⟨"setup",.func,.index 0,none,1⟩ = true) := by decide +kernel
    match f, ho with
    | 0, ho =>
      have : d = false := by
        have := congrArg (fun o => (o.map fun o => o.comdats.val.map (·.discarded)).getD []) ho
        simpa [comdats_,eq_comm] using this
      subst this
      exact ⟨_,rfl,rfl,kinds,fun h => (by simpa using gone.mp h),fun _ _ => defines_.1,fun h => (by simpa using gone.mp h)⟩
    | 1, ho =>
      have : d = true := by
        have := congrArg (fun o => (o.map fun o => o.comdats.val.map (·.discarded)).getD []) ho
        simpa [comdats_,eq_comm] using this
      subst this
      exact ⟨_,rfl,rfl,kinds,fun _ => defines_.2,fun h => absurd (gone.mpr rfl) h,fun _ _ => ⟨(0,0),(0#usize,0#usize),by rw [means_,chosen_]; rfl,rfl,rfl,rfl⟩⟩

/-- **The constructor of the file that isn't live runs too.** -/
theorem counted : (link.lists (1,0) && link.runs [0] ((marksOf live).marks (selected both.val res id fun _ => none) link [0]).holds (1,0)) = true := by
  refine (runs_counted (p := (1#usize,0#usize)) sources rfl ?_ (b := false) rfl ?_ ?_ ?_ ?_ ?_ run).symm.trans rfl
  · intro o h
    rw [both_] at h
    cases h
    exact ⟨_,by rw [constructors_]; exact .head _,rfl⟩
  · intro o m s h _
    obtain ⟨d,rfl⟩ := each m
    rw [symbols_,List.mem_singleton] at h
    subst h
    exact ⟨nofun,fun _ => ⟨fun _ => Nat.zero_le _,nofun⟩⟩
  · intro o m s h _
    obtain ⟨d,rfl⟩ := each m
    rw [symbols_,List.mem_singleton] at h
    subst h
    unfold Loose
    decide +kernel
  · show Rows.Good (vec [(0#usize,1#usize),(1#usize,1#usize)]).val ∧ Rows.Fits (vec [(0#usize,1#usize),(1#usize,1#usize)]).val (vec [1#u64,0#u64]).val.length
    rw [vec_val,vec_val]
    unfold Rows.Good Rows.Fits
    decide +kernel
  · intro r r' h; simpa [same,res,eq_comm] using h
  · intro n r h; simpa [look,eq_comm] using h

#print axioms counted
end WasmRunsExample
