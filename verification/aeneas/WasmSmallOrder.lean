import WasmSmallLink

/-! The replay of the small link's order, next to the Lean linker's selection of the same files. The archive comes first in the command, so its
member is loaded in the middle of the file that calls it. -/
open WasmLink WasmLink.Meaning CoreLink
open WasmSmallLink (caller' callee' inline' files small)
namespace WasmSmallOrder

/-! ## The Lean linker -/

def inputs : List Input := [.archive "library.a" #[callee'] false,.object caller',.object inline']

theorem does {s t : Loading} {pool : Pool Task} {e : Task} {asked : List Nat} {work : List Task} {r} (one : Loading.step s e = .ok (t,asked))
    (more : Loading.walk.run t (pool.take asked).1 ((pool.take asked).2 ++ work) = .ok r) : Loading.walk.run s pool (e::work) = .ok r := by
  unfold Walk.run at more ⊢
  rw [Walk.go]
  simp only [Loading.walk] at more ⊢
  rw [one]
  exact more

def pool : Pool Task := #[some (Meaning.read callee' false)]
def work : List Task := .offer "f" 0 :: (Meaning.read caller' true ++ Meaning.read inline' true)

theorem shelved : WasmReplay.shelveAll (#[],[]) inputs = .ok (pool,[Meaning.read inline' true,Meaning.read caller' true,[.offer "f" 0]]) := by
  simp only [WasmReplay.shelveAll,inputs,List.foldlM_cons,List.foldlM_nil,shelve]
  rw [show (#[] ++ Array.map (fun o => some (Meaning.read o false)) #[callee'] : Pool Task) = pool by simp [pool]]
  show Except.ok (pool,[Meaning.read inline' true,Meaning.read caller' true,WasmReplay.offersOf callee' 0 ++ []]) = _
  rw [WasmReplay.offersOf_eq,show ((WasmReplay.seenOf callee').filter WasmReplay.isDefinition).map (·.name) = ["f"] by decide +kernel]
  rfl

theorem taken : ∃ s : Loading, Loading.walk.run {} pool work = .ok (s,#[none]) ∧ s.files = #[caller',callee',inline'] ∧ small.groups = s.groups ∧
    ∀ z : String, (s.names.getD z {}).row = small.chosen[z]? := by
  let s1 : Loading := {names := ({} : Std.HashMap String Known).insert "f" {member := some 0}}
  let s2 := s1.start caller' true
  let s3 : Loading := {s2 with names := s2.names.insert "main" {row := some (0,0)}}
  let s4 : Loading := {s3 with wanted := s3.wanted.insertIfNew "f" (0,1), names := s3.names.insert "f" {needed := true, member := some 0}}
  let s5 := s4.start callee' false
  let s6 : Loading := {s5 with names := s5.names.insert "f" {needed := true, member := some 0, row := some (1,0)}}
  let s7 : Loading := {s6 with listed := s6.listed.push 1, reading := [0]}
  let s8 : Loading := {s7 with listed := s7.listed.push 0, reading := []}
  let s9 := s8.start inline' true
  let s10 : Loading := {s9 with names := s9.names.insert "g" {row := some (2,0)}}
  let s11 : Loading := {s10 with listed := s10.listed.push 2, reading := []}
  have known : ∀ (z : String) (w : String) (k : Known) (m : Std.HashMap String Known), (m.insert w k).getD z {} = if w = z then k else m.getD z {} := by
    intro z w k m; rw [Std.HashMap.getD_insert]; simp only [beq_iff_eq]
  refine ⟨s11,?_,rfl,?_,?_⟩
  · refine does (t := s1) (asked := []) (by simp [s1,Loading.step,Loading.offer,Known.found]) ?_
    refine does (t := s2) (asked := []) rfl ?_
    refine does (t := s3) (asked := []) ?_ ?_
    · show Loading.symbol s2 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',WasmSmallLink.file,Link.defines,Definition.part?,s3,Link.keeps,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s4) (asked := [0]) ?_ ?_
    · show Loading.symbol s3 1 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',WasmSmallLink.file,Link.defines,s3,s4,Symbol.isLocal,Symbol.weak,Loading.need,Known.found,known,pure,Except.pure]
    refine does (t := s5) (asked := []) rfl ?_
    refine does (t := s6) (asked := []) ?_ ?_
    · show Loading.symbol s5 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',callee',WasmSmallLink.file,Link.defines,Definition.part?,s3,s4,s5,s6,Link.keeps,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s7) (asked := []) rfl ?_
    refine does (t := s8) (asked := []) rfl ?_
    refine does (t := s9) (asked := []) rfl ?_
    refine does (t := s10) (asked := []) ?_ ?_
    · show Loading.symbol s9 0 = _
      simp [Loading.symbol,s2,s1,Loading.start,Link.symbol?,caller',callee',inline',WasmSmallLink.file,Link.defines,Definition.part?,s3,s4,s5,s6,s7,s8,s9,s10,Link.keeps,Std.HashMap.getElem_insertIfNew,known,Symbol.isLocal,pure,Except.pure,bind,Except.bind]
    refine does (t := s11) (asked := []) rfl ?_
    unfold Walk.run; rw [Walk.go.eq_def]; rfl
  · rfl
  · intro z
    simp only [WasmSmallLink.chosen_,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Loading.start,known,eq_comm (b := z)]
    repeat' split
    all_goals simp_all

theorem selected : ∃ (s : Loading) (pool' : Pool Task), Loading.walk.run {} pool work = .ok (s,pool') ∧ s.files = #[caller',callee',inline'] ∧ small.groups = s.groups ∧
    ∀ z : String, (s.names.getD z {}).row = small.chosen[z]? := by obtain ⟨s,h⟩ := taken; exact ⟨s,_,h⟩

/-- What a symbol of the link offers. -/
theorem offers_ {z : String} {r : Row} (h : small.offers z r = true) : z = "main" ∧ r = (0,0) ∨ z = "f" ∧ r = (1,0) ∨ z = "g" ∧ r = (2,0) := by
  obtain ⟨f,i⟩ := r
  simp only [Link.offers,Link.defines,Bool.and_eq_true] at h
  match f, i with
  | 0, 0 => simp [small,Link.symbol?,caller',WasmSmallLink.file] at h; exact .inl ⟨h.2.1.symm,rfl⟩
  | 0, 1 => simp [small,Link.symbol?,caller',WasmSmallLink.file] at h
  | 0, i+2 => simp [small,Link.symbol?,caller',WasmSmallLink.file] at h
  | 1, 0 => simp [small,Link.symbol?,callee',WasmSmallLink.file] at h; exact .inr (.inl ⟨h.2.1.symm,rfl⟩)
  | 1, i+1 => simp [small,Link.symbol?,callee',WasmSmallLink.file] at h
  | 2, 0 => simp [small,Link.symbol?,inline',WasmSmallLink.file] at h; exact .inr (.inr ⟨h.2.1.symm,rfl⟩)
  | 2, i+1 => simp [small,Link.symbol?,inline',WasmSmallLink.file] at h
  | f+3, i => simp [small,Link.symbol?] at h

theorem right : Chosen small where
  offered := by
    intro z r h
    rw [WasmSmallLink.chosen_] at h
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,small,Link.symbol?,caller',WasmSmallLink.file,Symbol.isLocal,Definition.part?]
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,small,Link.symbol?,callee',WasmSmallLink.file,Symbol.isLocal,Definition.part?]
    split at h
    · rename_i e; cases h; subst e
      simp [Link.offers,Link.defines,Link.keeps,small,Link.symbol?,inline',WasmSmallLink.file,Symbol.isLocal,Definition.part?,Std.HashMap.getElem_insertIfNew]
    · cases h
  best := by
    intro z r s h hs
    refine .inl ⟨r,s,?_,hs,rfl,fun _ => rfl⟩
    rw [WasmSmallLink.chosen_]
    rcases offers_ h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

/-- Uses of a name agree if all have one value. -/
theorem split_none {α : Type} [DecidableEq α] {l : Link} {f : Row → Option α} {pairs : List (String × α)}
    (all_ : (l.rows.flatMap fun r => match l.symbol? r, f r with | some s, some x => (l.speaks s).map (·, x) | _, _ => []) = pairs)
    (one : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p.2 = q.2) : l.split f = none := by
  have : ∀ (ps : List (String × α)) (m : Std.HashMap String α), (∀ p ∈ ps, p ∈ pairs) → (∀ n x, m[n]? = some x → (n,x) ∈ pairs) →
      (ps.foldl (fun (s : Std.HashMap String α × Option String) (p : String × α) => match s.1[p.1]? with | some y => (s.1,if p.2 = y then s.2 else s.2 <|> some p.1) | none => (s.1.insert p.1 p.2,s.2)) (m,none)).2 = none := by
    intro ps
    induction ps with
    | nil => intros; rfl
    | cons p ps ih =>
      intro m sub held
      have mp := sub p (List.mem_cons_self ..)
      rw [List.foldl_cons]
      simp only
      cases e : m[p.1]? with
      | some y =>
        simp only
        rw [ite_eq_left (one _ mp _ (held _ _ e) rfl)]
        exact ih m (fun q m => sub q (List.mem_cons_of_mem _ m)) held
      | none =>
        refine ih _ (fun q m => sub q (List.mem_cons_of_mem _ m)) fun n x h => ?_
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i c; cases h; rw [← beq_iff_eq.mp c]; exact mp
        · exact held n x h
  have := this pairs ∅ (fun _ m => m) (by simp)
  rw [← all_] at this
  exact this

/-- The claim is about this link. -/
theorem agreed : small.beyond = none := by
  have a : small.split small.signature = none := split_none rfl (by decide +kernel)
  have b : small.split small.imports = none := split_none rfl (by decide +kernel)
  have c : small.hides = none := by decide +kernel
  have d : small.numbered = none := by decide +kernel
  have e : small.split small.perThread = none := split_none rfl (by decide +kernel)
  have f : small.mismarked = none := by decide +kernel
  have g : small.stretched = none := by decide +kernel
  simp [Link.beyond,a,b,c,d,f,g,Link.disputed,e]

/-! ## Bald's replay -/

section
open Aeneas Aeneas.Std Aeneas.Std.Result ParseRun
open WasmSmallLink (slice vec setting)
open WasmSetting (provider)

instance : bald_wasm_load_order.Foreign WasmModel.Plain := ⟨Unit,fun _ _ => Unit,Unit,Unit,Unit⟩

/-- Nothing is asked for a trace, and no name has two signatures, so little of this runs. -/
instance : bald_wasm_load_order.Calls WasmModel.Plain where
  function0 _ _ h := ok h
  function1 _ _ := ok ⟨[]⟩
  function2 _ := ok ()
  function3 _ _ _ _ _ _ _ _ := fail .panic
  function4 _ _ _ _ _ _ _ _ := fail .panic
  function5 _ := ok (none,())
  function6 _ _ := fail .panic
  function7 _ := ok ⟨[]⟩
  function8 s := ok s.keys.isEmpty
  function9 _ := ok 7#u64
  function10 h _ := ok h
  function11 _ := ok ()
  function12 _ _ _ := ok none
  function13 := ok ()
  function14 v _ _ _ _ := ok v
  function15 _ := ok false
  function16 f v := f v
  function17 := ok 0#u32
  function18 := ok ()
  function19 v _ _ _ := ok (none,v)
  function20 v _ := ok v
  function21 _ := fail .panic
  function22 _ _ := ok none
  function23 f _ := ok (none,f)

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

theorem symbols (st : bald_wasm_archive_rounds.state.State) (rows) (f : Nat) :
    (WasmReplay.rows (input st rows) f).map WasmReplay.sym = (WasmReorder.symsOf st.symbols f).map WasmChosen.replayed := by
  unfold WasmReorder.symsOf WasmReplay.rows
  simp only [input]
  rw [alloc.vec.Vec.from_val]
  simp only [List.slice,List.map_take,List.map_drop,List.map_map]
  rfl

theorem world_ (kept : WasmSteps.Kept WasmModel.has files (fun _ => callee') 2 [WasmSmallLink.library] rows.val st [WasmSmallLink.caller,WasmSmallLink.inline,WasmSmallLink.callee] file 3 3) :
    (setting st rows.val).w = WasmReplay.world (input st rows) (provider rows.val) := by
  have size : st.active.val.length = 3 := kept.admitted.size.trans kept.length_
  have one : rows.val.length = 1 := kept.offers_.length_eq.symm
  have rows_ : ∀ f, (WasmReorder.symsOf st.symbols f).map WasmChosen.replayed = (WasmReplay.rows (input st rows) f).map WasmReplay.sym := fun f => (symbols st rows f).symm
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
