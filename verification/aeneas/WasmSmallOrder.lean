import WasmSmallLink

/-! The replay of the small link's order, next to the Lean linker's selection of the same files. The archive comes first in the command, so its
member is loaded in the middle of the file that calls it. -/
open WasmLink WasmLink.Meaning CoreLink
open WasmSmallLink (caller' callee' inline' files small)
namespace WasmSmallOrder

/-! ## Bald's replay -/

section
open Aeneas Aeneas.Std Aeneas.Std.Result ParseRun
open WasmSmallLink (slice vec setting provider)

instance : bald_wasm_load_order.Foreign WasmModel.Plain := ⟨Unit,fun _ _ => Unit,Unit,Unit,Unit⟩

/-- Nothing is asked for a trace, and no name has two signatures, so little of this runs. -/
instance : bald_wasm_load_order.Calls WasmModel.Plain where
  function0 _ _ h := ok h
  function1 _ _ := ok ⟨[]⟩
  function2 _ := ok ()
  function3 _ _ _ _ _ _ _ _ := fail .panic
  function4 _ _ _ _ _ _ := fail .panic
  function5 _ _ _ _ _ _ _ _ := fail .panic
  function6 _ := ok (none,())
  function7 _ _ := fail .panic
  function8 _ := ok ⟨[]⟩
  function9 s := ok s.keys.isEmpty
  function10 _ := ok 7#u64
  function11 h _ := ok h
  function12 _ := ok ()
  function13 _ _ _ := ok none
  function14 := ok ()
  function15 v _ _ _ _ := ok v
  function16 _ := ok false
  function17 f v := f v
  function18 := ok 0#u32
  function19 := ok ()
  function20 v _ _ _ := ok (none,v)
  function21 v _ := ok v
  function22 _ := fail .panic
  function23 _ _ := ok none
  function24 f _ := ok (none,f)

def told (s : bald_wasm_archive_rounds.bald_wasm_load_symbols.Symbol) : bald_wasm_load_order.bald_wasm_load_symbols.Symbol :=
  ⟨s.id,s.index,s.definition,s.weak,s.grouped⟩

def members (rows : List (Slice Std.Usize)) : Dyn (fun d => core.ops.function.Fn d Std.Usize (Option Std.Usize)) :=
  ⟨Unit,⟨⟨⟨fun _ _ => ok none⟩,fun _ _ => ok (none,())⟩,fun _ id => ok (if provider rows id.val = some 0 then some 0#usize else none)⟩,()⟩

/-- What the replay gets after the last round. -/
def input (st : bald_wasm_archive_rounds.state.State) (rows : alloc.vec.Vec (Slice Std.Usize)) : bald_wasm_load_order.bald_wasm_load_order_types.Input where
  trace := false
  eager := 2#usize
  positions := slice [0#usize]
  definitions := alloc.vec.Vec.deref rows
  provider := members rows.val
  members := alloc.vec.Vec.deref st.members
  symbols := ⟨.from (st.symbols.symbols.val.map told) (by simp),st.symbols.ranges⟩
  bitcode := ⟨.new _,.new _⟩
  bitcode_positions := slice []
  bitcode_members := slice []
  selected_for := slice []
  roots := slice []
  complete := true
  generated := slice []
  active := alloc.vec.Vec.deref st.active
  names := alloc.vec.Vec.len st.known.names.values
  libraries := slice []
  variants := slice []
  met := slice []
  met_names := ⟨[]⟩
  groups := none

variable {rows : alloc.vec.Vec (Slice Std.Usize)} {st : bald_wasm_archive_rounds.state.State} {file : Nat → ObjectFile}

theorem native (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [WasmSmallLink.caller,WasmSmallLink.inline,WasmSmallLink.callee] file 3 3) :
    WasmReplay.Native (input st rows) where
  members := by simp [input]
  small := by rw [show (input st rows).active.val = st.active.val from WasmSteps.deref_val _,kept.admitted.size,kept.length_]; decide
  symbols := by simp [input]
  files := by simp [input]
  libraries := by simp [input]
  generated := by simp [input]
  live := by
    intro f lt
    have lt : f < 2 := lt
    rw [show (input st rows).active.val = st.active.val from WasmSteps.deref_val _]
    exact kept.admitted.all f (by rw [kept.length_]; exact Nat.lt_of_lt_of_le lt (by decide))
  trace := rfl
  variants := by simp [input]
  met := by intro b h; exact (same h).symm
  groups := rfl

theorem provides (one : rows.val.length = 1) : WasmReplay.Provides (input st rows) (provider rows.val) := by
  intro id r h
  have := same h
  subst this
  have small_ : ∀ m, provider rows.val id.val = some m → m = 0 := by
    intro m h
    have := List.mem_of_find?_eq_some h
    rw [List.mem_range,one] at this
    omega
  cases e : provider rows.val id.val with
  | none => simp
  | some m => cases small_ m e; simp

theorem world_ (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [WasmSmallLink.caller,WasmSmallLink.inline,WasmSmallLink.callee] file 3 3) :
    (setting st rows.val).w = WasmReplay.world (input st rows) (provider rows.val) := by
  have size : st.active.val.length = 3 := kept.admitted.size.trans kept.length_
  have one : rows.val.length = 1 := kept.offers_.length_eq.symm
  have rows_ : ∀ f, (WasmReorder.symsOf st.symbols f).map WasmChosen.replayed = (WasmReplay.rows (input st rows) f).map WasmReplay.sym := by
    intro f
    unfold WasmReorder.symsOf WasmReplay.rows
    simp only [input]
    rw [alloc.vec.Vec.from_val]
    simp only [List.slice,List.map_take,List.map_drop,List.map_map]
    rfl
  unfold WasmReplay.world setting
  simp only [rows_]
  have first : (rows.val.map fun _ => 0) = [0] := by obtain ⟨x,e⟩ := List.length_eq_one_iff.mp one; rw [e]; rfl
  simp [input,size,first,WasmSteps.deref_val]

/-- **What `definitions_right` asks holds of this link.** -/
theorem ordered_by (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [WasmSmallLink.caller,WasmSmallLink.inline,WasmSmallLink.callee] file 3 3)
    {o : bald_wasm_load_order.bald_wasm_load_order_types.Order} (ran : bald_wasm_load_order.load_order.order (input st rows) = ok o) (all : o.unselected.val = []) :
    (∃ parsed listed others, o.list.val.map (·.val) = listed ++ others ∧ o.parse.val.map (·.val) = parsed ++ others ∧
      (setting st rows.val).Found small parsed listed (o.first_definitions.val.map WasmReplay.pair)) ∧
    (∃ begun others, o.parse.val.map (·.val) = begun ++ others ∧ [caller',callee',inline'] = begun.map files) ∧ (o.parse.val.map (·.val)).Perm (List.range 3) := by
  have one : rows.val.length = 1 := kept.offers_.length_eq.symm
  obtain ⟨s,pool',run,files_,groups,chosen⟩ := selected
  have lists : (setting st rows.val).Lists inputs 0 0 0 [.member,.object,.object] :=
    .archive (n := 1) (.kept rfl .nil) (.object rfl (.object rfl .nil))
  have fresh : WasmReplay.NewIsEmpty WasmModel.Plain := by
    intro m b new_ empty
    cases same new_
    exact (same empty).symm
  have placed : (setting st rows.val).w.Placed [.member,.object,.object] 0 0 0 := by rw [world_ kept]; simp [WasmReplay.World.Placed,WasmReplay.world,input]
  have roots : (setting st rows.val).w.roots = List.filterMap (·.1) ([] : List (Option Nat × String)) := by rw [world_ kept]; simp [WasmReplay.world,input]
  have run : Loading.walk.run {multiple := false} pool _ = .ok (s,pool') := run
  have good := WasmSmallLink.good kept
  obtain ⟨a,b,c,h1,h2,h3,_⟩ := WasmReplay.definitions_right ran (native kept) (provides one) fresh all (world_ kept) rfl good lists placed (by simp) roots shelved
    (by simpa [work] using run) files_.symm groups (fun z => (chosen z).symm) right
  obtain ⟨begun,_,others,p,_,q,_⟩ := WasmReplay.order_right ran (native kept) (provides one) fresh all (world_ kept) rfl good lists placed (by simp) roots shelved
    (by simpa [work] using run)
  have every := (WasmReplay.order_layout ran (native kept) (provides one) fresh all (world_ kept) rfl good lists placed (by simp) roots shelved
    (by simpa [work] using run)).1
  rw [show (input st rows).active.val = st.active.val from WasmSteps.deref_val _,kept.admitted.size,kept.length_] at every
  exact ⟨⟨a,b,c,h1,h2,h3⟩,⟨begun,others,p,by rw [files_] at q; exact q⟩,every⟩

/-- The rounds, and then the replay. -/
def replayed : Aeneas.Std.Result (WasmSmallLink.Run × bald_wasm_load_order.bald_wasm_load_order_types.Order) := do
  let r ← WasmSmallLink.whole
  let o ← bald_wasm_load_order.load_order.order (input r.met r.rows)
  if o.unselected.val = [] then ok (r,o) else fail .panic

/-- **Bald's replay finds what the Lean linker selects.** -/
theorem ordered {r o} (run : replayed = ok (r,o)) : (∃ parsed listed others, o.list.val.map (·.val) = listed ++ others ∧ o.parse.val.map (·.val) = parsed ++ others ∧
      (setting r.met r.rows.val).Found small parsed listed (o.first_definitions.val.map WasmReplay.pair)) ∧
    (∃ begun others, o.parse.val.map (·.val) = begun ++ others ∧ [caller',callee',inline'] = begun.map files) ∧ (o.parse.val.map (·.val)).Perm (List.range 3) := by
  unfold replayed at run
  obtain ⟨r,whole_,run⟩ := bind_ok.mp run
  obtain ⟨o,ran,run⟩ := bind_ok.mp run
  rcases tested run with ⟨all,run⟩ | ⟨_,run⟩
  · cases same run
    obtain ⟨_,_,_,_,_,_,_,_,_,_,numbers,cut,new_,select1,record1,load_,select2,record2,_⟩ := WasmSmallLink.parts whole_
    obtain ⟨_,kept⟩ := WasmSmallLink.loaded numbers cut new_ select1 record1 load_ select2 record2
    exact ordered_by kept ran all
  · cases failed run

-- There is such a run. Its orders are those of `WasmSmallLink.order`.
#guard (match replayed.match with | .ok (_,o) => o.parse.val.map (·.val) == [0,2,1] && o.list.val.map (·.val) == [2,0,1] | _ => false)
#print axioms ordered
end
end WasmSmallOrder
