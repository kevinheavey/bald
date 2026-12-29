import WasmReorder

/-! The definitions that wasm-ld met first (`bald_wasm_resolution::reorder::first_definitions`). The replay names them by file and name; Bald looks
up the symbol, for a file that is asked often in a map. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_resolve bald_wasm_archive_resolve.bald_wasm_resolution ParseRun
namespace WasmFirsts
open WasmReorder (Sym Syms symsOf get_syms)
set_option linter.unusedSectionVars false
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Map (K V : Type) := hashbrown_1.map.HashMap K V foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global
abbrev Pairs := Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU32
abbrev PairHash {σ : Type} [Foreign σ] [Calls σ] := Pair.Insts.CoreHashHash (Usize.Insts.CoreHashHash (σ := σ)) (U32.Insts.CoreHashHash (σ := σ))

/-- What inserting into a hash map has to do. -/
def Inserts {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (look : Map K V → K → Option V) : Prop :=
  ∀ {m k v o m'}, hashbrown_1.map.HashMap.insert eq hash foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator m k v = ok (o,m') →
      o = look m k ∧ ∀ j, look m' j = if j = k then some v else look m j

/-- What finding something in a hash map has to do. -/
def Finds {K V : Type} (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (look : Map K V → K → Option V) : Prop :=
  ∀ {m k o}, hashbrown_1.map.HashMap.get eq hash foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator hash
    (equivalent.Equivalent.Blanket eq (core.borrow.Borrow.Blanket K)) m k = ok o → o = look m k

/-- What Bald's three hash maps have to do. -/
structure Maps (last : Map Std.Usize Std.Usize → Std.Usize → Option Std.Usize) (asked : Map Std.Usize Std.U32 → Std.Usize → Option Std.U32)
    (first : Map (Std.Usize × Std.U32) Std.U32 → Std.Usize × Std.U32 → Option Std.U32) : Prop where
  new : ∀ {m}, hashbrown_1.map.HashMapKVRandomStateGlobal.new Std.Usize Std.Usize = ok m → ∀ k, last m k = none
  asked_new : ∀ {i m}, reorder.DefinitionIndex.Insts.CoreDefaultDefault.default = ok i → m = i.asked → ∀ k, asked m k = none
  first_new : ∀ {i m}, reorder.DefinitionIndex.Insts.CoreDefaultDefault.default = ok i → m = i.first → ∀ k, first m k = none
  last_insert : Inserts core.cmp.EqUsize Usize.Insts.CoreHashHash last
  asked_insert : Inserts core.cmp.EqUsize Usize.Insts.CoreHashHash asked
  first_insert : Inserts Pairs PairHash first
  asked_get : Finds core.cmp.EqUsize Usize.Insts.CoreHashHash asked
  first_get : Finds Pairs PairHash first

/-- The first definition of a name in a file. -/
def firstOf (l : List Sym) (id : Nat) : Option Sym := l.find? fun s => s.definition && decide (s.id.val = id)

theorem scan_exact {s : Slice Sym} {id : Std.Usize} {o it}
    (run : core.slice.iter.IteratorSliceIter.find reorder.DefinitionIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SymbolBool ⟨s,0⟩ id = ok (o,it)) :
    o = firstOf s.val id.val := by
  unfold core.slice.iter.IteratorSliceIter.find core.iter.traits.iterator.Iterator.find.default at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = s ∧ x.2 = id ∧ firstOf (s.val.take x.1.i) id.val = none)
    (post := fun r => r.1 = firstOf s.val id.val) ?_ ⟨rfl,rfl,by simp [firstOf]⟩ run
  rintro ⟨it,p⟩ r ⟨rfl,p_,sofar⟩ one
  simp only at p_ sofar one
  subst p_
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at sofar
    exact sofar.symm
  | some x =>
    obtain ⟨at_,step_⟩ := some_ x rfl
    obtain ⟨⟨b,p'⟩,call,one⟩ := bind_ok.mp one
    have call : (b,p') = (x.definition && decide (x.id.val = p.val),p) := by
      simp only [reorder.DefinitionIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SymbolBool.call_mut] at call
      rcases tested call with ⟨d,call⟩ | ⟨d,call⟩
      · obtain ⟨i,cast,call⟩ := bind_ok.mp call
        have i_ : i.val = x.id.val := by rw [← same cast]; exact widened _
        rw [← same call]
        have : (i = p) ↔ x.id.val = p.val := by rw [← i_]; exact ⟨fun e => by rw [e],fun e => UScalar.eq_of_val_eq e⟩
        simp [d,this]
      · rw [← same call]; simp [d]
    simp only [Prod.mk.injEq] at call
    obtain ⟨rfl,rfl⟩ := call
    have split_ : it.slice.val = it.slice.val.take it.i ++ x :: it.slice.val.drop (it.i+1) := by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
      rw [← e,← List.drop_eq_getElem_cons lt,List.take_append_drop]
    rcases tested one with ⟨y,one⟩ | ⟨n,one⟩
    · cases same one
      simp only
      rw [split_]
      unfold firstOf at sofar ⊢
      rw [List.find?_append,sofar,List.find?_cons,y]; rfl
    · cases same one
      refine ⟨slice_,rfl,?_⟩
      simp only [step_,List.take_add_one,at_,Option.toList_some]
      unfold firstOf at sofar ⊢
      rw [List.find?_append,sofar]
      simpa using n

variable {last : Map Std.Usize Std.Usize → Std.Usize → Option Std.Usize} {asked : Map Std.Usize Std.U32 → Std.Usize → Option Std.U32}
  {first : Map (Std.Usize × Std.U32) Std.U32 → Std.Usize × Std.U32 → Option Std.U32}

theorem fill_exact {s : Slice Sym} {m m' : Map (Std.Usize × Std.U32) Std.U32} {file : Std.Usize} (maps : Maps last asked first)
    (run : reorder.DefinitionIndex.find_loop ⟨⟨s,0⟩⟩ m file = ok m') (g : Std.Usize) (id : Std.U32) :
    first m' (g,id) = if g = file then ((firstOf s.val id.val).map (·.index)).or (first m (g,id)) else first m (g,id) := by
  unfold reorder.DefinitionIndex.find_loop at run
  refine PartialLoop.returns (inv := fun x => ∃ done_ : List Sym, x.1.iter.i = 0 ∧ s.val = x.1.iter.slice.val ++ done_ ∧
      first x.2 (g,id) = if g = file then ((firstOf done_ id.val).map (·.index)).or (first m (g,id)) else first m (g,id))
    (post := fun r => first r (g,id) = if g = file then ((firstOf s.val id.val).map (·.index)).or (first m (g,id)) else first m (g,id))
    ?_ ⟨[],rfl,by simp,by simp [firstOf]⟩ run
  rintro ⟨⟨it⟩,w⟩ r ⟨done_,i_,all,sofar⟩ one
  simp only at i_ all sofar one
  unfold reorder.DefinitionIndex.find_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨⟨o',it2⟩,back,next⟩ := bind_ok.mp next
  have := same next
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  change core.slice.iter.IteratorSliceIter.next_back it = _ at back
  by_cases lt : it.i < it.slice.val.length
  · have spec := core.slice.iter.IteratorSliceIter.next_back.spec it lt
    rw [back] at spec
    have spec : o' = it.slice.val.getLast? ∧ it2.slice.val = it.slice.val.take (it.slice.val.length-1) ∧ it2.i = it.i := by simpa using spec
    obtain ⟨e1,e2,e3⟩ := spec
    have ne : it.slice.val ≠ [] := by intro c; rw [c] at lt; simp at lt
    have e1' : o' = some (it.slice.val.getLast ne) := by rw [e1,List.getLast?_eq_some_getLast ne]
    subst e1'
    generalize hx : it.slice.val.getLast ne = x at one
    have all' : s.val = it2.slice.val ++ x :: done_ := by
      rw [e2,← List.dropLast_eq_take,all]
      conv => lhs; rw [← List.dropLast_append_getLast ne,hx]
      simp
    rcases tested one with ⟨d,one⟩ | ⟨d,one⟩
    · obtain ⟨⟨u,w'⟩,put,one⟩ := bind_ok.mp one
      cases same one
      refine ⟨x::done_,by rw [e3]; exact i_,all',?_⟩
      simp only
      rw [(maps.first_insert put).2,sofar]
      unfold firstOf
      rw [List.find?_cons]
      by_cases a : g = file <;> by_cases b : id = x.id
      · subst a b; simp [d]
      · have : ¬x.id.val = id.val := fun c => b (UScalar.eq_of_val_eq c.symm)
        simp [a,b,d,this]
      · simp [a]
      · simp [a]
    · cases same one
      refine ⟨x::done_,by rw [e3]; exact i_,all',?_⟩
      simp only
      rw [sofar]
      unfold firstOf
      rw [List.find?_cons]
      simp [d]
  · unfold core.slice.iter.IteratorSliceIter.next_back at back
    rw [dite_eq_right lt] at back
    have := same back
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    cases same one
    have : it.slice.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [all,this]
    simpa using sofar

/-- What the index knows: a file that was asked more often than it is scanned has all its definitions in the map. -/
def Knows (asked : Map Std.Usize Std.U32 → Std.Usize → Option Std.U32) (first : Map (Std.Usize × Std.U32) Std.U32 → Std.Usize × Std.U32 → Option Std.U32)
    (syms : Syms) (i : reorder.DefinitionIndex) : Prop :=
  ∀ file : Std.Usize, ∀ id : Std.U32, first i.first (file,id) =
    if ((asked i.asked file).getD 0#u32).val ≤ 32 then none else (firstOf (symsOf syms file.val) id.val).map (·.index)

theorem find_exact {syms : Syms} {i i' : reorder.DefinitionIndex} {file id : Std.Usize} {o} (maps : Maps last asked first) (knows : Knows asked first syms i)
    (small : id.val < 2^32) (run : reorder.DefinitionIndex.find i syms file id = ok (o,i')) :
    Knows asked first syms i' ∧ o.map (·.val) = (firstOf (symsOf syms file.val) id.val).map (·.index.val) := by
  unfold reorder.DefinitionIndex.find at run
  obtain ⟨s,get_,run⟩ := bind_ok.mp run
  have get_ := get_syms get_
  obtain ⟨o0,got,run⟩ := bind_ok.mp run
  have got := maps.asked_get got
  obtain ⟨o1,copy,run⟩ := bind_ok.mp run
  cases same copy
  obtain ⟨n,un,run⟩ := bind_ok.mp run
  have n_ : n = (asked i.asked file).getD 0#u32 := by
    rw [← same un,got]; cases asked i.asked file <;> rfl
  have cast_ : (UScalar.cast .U32 id : Std.U32).val = id.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  have asks : ∀ {m : Std.U32}, (n + 1#u32 = ok m ∨ lift (Std.U32.wrapping_add n 1#u32) = ok m) → n.val ≤ 32 → m.val = n.val+1 := by
    intro m h le
    rcases h with h | h
    · simpa using plus h
    · rw [← same h,Std.U32.wrapping_add_val_eq]
      have : UScalar.size .U32 = 4294967296 := by simp [Std.U32.size,Std.U32.numBits]
      exact Nat.mod_eq_of_lt (by have : (1#u32).val = 1 := rfl; omega)
  rcases tested run with ⟨few,run⟩ | ⟨many,run⟩
  · have few : n.val < 32 := by simpa [reorder.DefinitionIndex.SCANS] using few
    obtain ⟨m,add,run⟩ := bind_ok.mp run
    have m_ := asks (by first | exact .inl add | exact .inr add) (by omega)
    obtain ⟨⟨u,hm⟩,put,run⟩ := bind_ok.mp run
    obtain ⟨it,start,run⟩ := bind_ok.mp run
    cases same start
    obtain ⟨⟨o2,it2⟩,scan,run⟩ := bind_ok.mp run
    have scan := scan_exact scan
    have still : Knows asked first syms {i with asked := hm} := by
      intro f z
      rw [knows f z]
      simp only
      rw [(maps.asked_insert put).2]
      by_cases e : f = file
      · subst e
        rw [ite_eq_left rfl,Option.getD_some,← n_,ite_eq_left (by omega),ite_eq_left (by omega)]
      · rw [ite_eq_right e]
    rw [get_] at scan
    rw [← scan]
    obtain ⟨cf,branch,run⟩ := bind_ok.mp run
    cases o2 with
    | none =>
      cases same branch
      obtain ⟨o3,none_,run⟩ := bind_ok.mp run
      cases same none_
      cases same run
      exact ⟨still,rfl⟩
    | some x =>
      cases same branch
      obtain ⟨j,index_,run⟩ := bind_ok.mp run
      cases same run
      refine ⟨still,?_⟩
      simp only [Option.map_some,Option.some.injEq]
      rw [← same index_]; exact widened _
  · have map_ : ∀ {x : Option Std.U32} {y}, core.option.Option.map reorder.DefinitionIndex.find.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U32Usize x () = ok y →
        y.map (·.val) = x.map (·.val) := by
      intro x y h
      cases x with
      | none => cases same h; rfl
      | some x =>
        have : y = some (UScalar.cast .Usize x) := by simpa [core.option.Option.map,
          reorder.DefinitionIndex.find.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U32Usize.call_once,eq_comm] using h
        rw [this]; simp only [Option.map_some,Option.some.injEq]; exact widened _
    have many : 32 ≤ n.val := by simpa [reorder.DefinitionIndex.SCANS] using many
    rcases tested run with ⟨now,run⟩ | ⟨later,run⟩
    · have now : n.val = 32 := by rw [now]; simp [reorder.DefinitionIndex.SCANS]
      obtain ⟨m,add,run⟩ := bind_ok.mp run
      have m_ := asks (by first | exact .inl add | exact .inr add) (by omega)
      obtain ⟨⟨u,hm⟩,put,run⟩ := bind_ok.mp run
      obtain ⟨it,start,run⟩ := bind_ok.mp run
      cases same start
      obtain ⟨it2,start,run⟩ := bind_ok.mp run
      cases same start
      obtain ⟨hm1,fill,run⟩ := bind_ok.mp run
      have fill := fill_exact maps fill
      have still : Knows asked first syms ⟨hm,hm1⟩ := by
        intro f z
        simp only
        rw [fill f z,(maps.asked_insert put).2,knows f z]
        by_cases e : f = file
        · subst e
          rw [ite_eq_left rfl,ite_eq_left rfl,Option.getD_some,← n_,ite_eq_left (by omega),ite_eq_right (by omega),get_]
          simp
        · rw [ite_eq_right e,ite_eq_right e]
      obtain ⟨id',cast2,run⟩ := bind_ok.mp run
      obtain ⟨o2,look,run⟩ := bind_ok.mp run
      obtain ⟨o3,map2,run⟩ := bind_ok.mp run
      cases same run
      refine ⟨still,?_⟩
      have := still file id'
      simp only at this
      rw [(maps.asked_insert put).2,ite_eq_left rfl,Option.getD_some,ite_eq_right (by omega)] at this
      rw [map_ map2,maps.first_get look,this,← same cast2,cast_,Option.map_map]
      rfl
    · have later : n.val ≠ 32 := fun c => later (UScalar.eq_of_val_eq (by rw [c]; simp [reorder.DefinitionIndex.SCANS]))
      obtain ⟨id',cast2,run⟩ := bind_ok.mp run
      obtain ⟨o2,look,run⟩ := bind_ok.mp run
      obtain ⟨o3,map2,run⟩ := bind_ok.mp run
      cases same run
      refine ⟨knows,?_⟩
      have := knows file id'
      rw [← n_,ite_eq_right (by omega)] at this
      rw [map_ map2,maps.first_get look,this,← same cast2,cast_,Option.map_map]
      rfl

theorem firsts_exact {syms : Syms} {entries : Slice (Std.Usize × Std.Usize)} {found} (maps : Maps last asked first)
    (small : ∀ e ∈ entries.val, e.1.val < 2^32) (run : reorder.first_definitions syms entries = ok found) (r : Std.Usize × Std.Usize) :
    r ∈ found.val ↔ ∃ id, (id,r.1) ∈ entries.val ∧ (firstOf (symsOf syms r.1.val) id.val).map (·.index.val) = some r.2.val := by
  unfold reorder.first_definitions at run
  obtain ⟨m0,new_,run⟩ := bind_ok.mp run
  obtain ⟨i0,default_,run⟩ := bind_ok.mp run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨entries,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  unfold reorder.first_definitions_loop at run
  -- What the entries up to one say.
  let Says (l : List (Std.Usize × Std.Usize)) : Prop := ∃ id, (id,r.1) ∈ l ∧ (firstOf (symsOf syms r.1.val) id.val).map (·.index.val) = some r.2.val
  refine PartialLoop.returns (inv := fun x => x.1.slice = entries ∧ (∀ id f, last x.2.1 id = some f → (id,f) ∈ entries.val.take x.1.i) ∧
      Knows asked first syms x.2.2.1 ∧ (r ∈ x.2.2.2.val ↔ Says (entries.val.take x.1.i)))
    (post := fun v => r ∈ v.val ↔ Says entries.val) ?_
    (by exact ⟨rfl,fun id f h => (by rw [maps.new new_] at h; cases h),fun f z => (by rw [maps.first_new default_ rfl,maps.asked_new default_ rfl]; simp),by simp [Says]⟩) run
  rintro ⟨it,m,i,v⟩ x ⟨rfl,known,knows,sofar⟩ one
  simp only at known knows sofar one
  unfold reorder.first_definitions_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at sofar
    exact sofar
  | some e =>
    obtain ⟨at_,step_⟩ := some_ e rfl
    obtain ⟨id,file⟩ := e
    have so : it.slice.val.take it'.i = it.slice.val.take it.i ++ [(id,file)] := by rw [step_,List.take_add_one,at_]; rfl
    have whole_ : Says (it.slice.val.take it'.i) ↔ Says (it.slice.val.take it.i) ∨
        file = r.1 ∧ (firstOf (symsOf syms file.val) id.val).map (·.index.val) = some r.2.val := by
      simp only [Says,so,List.mem_append,List.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨z,h | ⟨rfl,h⟩,w⟩
        · exact .inl ⟨z,h,w⟩
        · exact .inr ⟨h.symm,h ▸ w⟩
      · rintro (⟨z,h,w⟩ | ⟨h,w⟩)
        · exact ⟨z,.inl h,w⟩
        · exact ⟨id,.inr ⟨rfl,h.symm⟩,h ▸ w⟩
    obtain ⟨⟨o1,m'⟩,put,one⟩ := bind_ok.mp one
    obtain ⟨old_,new2⟩ := maps.last_insert put
    have known' : ∀ z f, last m' z = some f → (z,f) ∈ it.slice.val.take it'.i := by
      intro z f h
      rw [new2] at h
      rw [so]
      split at h
      · rename_i c; cases h; simp [c]
      · exact List.mem_append_left _ (known z f h)
    obtain ⟨b,ne_,one⟩ := bind_ok.mp one
    have ne_ : b = true ↔ o1 ≠ some file := by
      simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq] at ne_
      cases o1 with
      | none =>
        have : b = true := by simpa [eq_comm] using ne_
        simp [this]
      | some f =>
        have : b = !decide (f = file) := by simpa [eq_comm] using ne_
        rw [this]; simp
    rcases tested one with ⟨y,one⟩ | ⟨n,one⟩
    · obtain ⟨⟨o2,i'⟩,find,one⟩ := bind_ok.mp one
      obtain ⟨knows',find⟩ := find_exact maps knows (small _ (List.mem_of_getElem? at_)) find
      cases o2 with
      | none =>
        cases same one
        refine ⟨slice_,known',knows',?_⟩
        simp only
        rw [whole_,sofar,← find]; simp
      | some z =>
        obtain ⟨v',push,one⟩ := bind_ok.mp one
        have push := PartialLoop.pushed _ push
        cases same one
        refine ⟨slice_,known',knows',?_⟩
        simp only
        rw [whole_,push,List.mem_append,sofar,← find,List.mem_singleton]
        refine or_congr Iff.rfl ?_
        obtain ⟨r1,r2⟩ := r
        simp only [Prod.mk.injEq,Option.map_some,Option.some.injEq]
        exact ⟨fun ⟨a,b⟩ => ⟨a.symm,by rw [b]⟩,fun ⟨a,b⟩ => ⟨a.symm,(UScalar.eq_of_val_eq b).symm⟩⟩
    · cases same one
      refine ⟨slice_,known',knows,?_⟩
      simp only
      rw [whole_,sofar]
      refine ⟨.inl,fun h => h.elim (fun x => x) fun ⟨a,w⟩ => ?_⟩
      -- The same entry came before.
      have : o1 = some file := Classical.not_not.mp fun c => n (ne_.mpr c)
      rw [old_] at this
      exact ⟨id,a ▸ known id file this,a ▸ w⟩

/-! ## The maps

`crates-aeneas-wasm.toml` says what a hash map is: the list of its insertions, the latest first. -/

def look {K V : Type} [DecidableEq K] (m : Map K V) (k : K) : Option V := (List.find? (fun e => decide (k = e.1)) m).map (·.2)

theorem folded {K V : Type} [DecidableEq K] {eq : K → K → Result Bool} (same_ : ∀ a b, eq a b = ok (decide (a = b))) (m : List (K × V)) (k : K) :
    m.foldr (fun (l,w) rest => do let same ← eq k l; if same then ok (some w) else rest) (ok none) = ok ((m.find? fun e => decide (k = e.1)).map (·.2)) := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨l,w⟩ := e
    rw [List.foldr_cons,ih,List.find?_cons]
    by_cases h : k = l <;> simp [same_,h]

theorem inserts {K V : Type} [DecidableEq K] {eq : core.cmp.Eq K} {hash : core.hash.Hash K} (same_ : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) :
    Inserts (V := V) eq hash look := by
  intro m k v o m' run
  unfold hashbrown_1.map.HashMap.insert at run
  rw [folded same_] at run
  obtain ⟨old,find,run⟩ := bind_ok.mp run
  cases same find
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  refine ⟨rfl,fun j => ?_⟩
  unfold look
  rw [List.find?_cons]
  by_cases h : j = k <;> simp [h]

theorem finds {K V : Type} [DecidableEq K] {eq : core.cmp.Eq K} {hash : core.hash.Hash K} (same_ : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) :
    Finds (V := V) eq hash look := by
  intro m k o run
  unfold hashbrown_1.map.HashMap.get at run
  have same' : ∀ a b, (equivalent.Equivalent.Blanket eq (core.borrow.Borrow.Blanket K)).equivalent a b = ok (decide (a = b)) := by
    intro a b
    simp [equivalent.Equivalent.Blanket.equivalent,core.borrow.Borrow.Blanket.borrow,same_]
  rw [folded same'] at run
  exact (same run).symm

theorem numbers (a b : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq a b = ok (decide (a = b)) := by simp

theorem both (a b : Std.Usize × Std.U32) : Pairs.partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  simp only [core.tuple.PartialEqPair.eq]
  by_cases h : a1 = b1 <;> simp [h]

theorem new_index {i} (run : reorder.DefinitionIndex.Insts.CoreDefaultDefault.default (σ := σ) = ok i) : i = ⟨[],[]⟩ := by
  unfold reorder.DefinitionIndex.Insts.CoreDefaultDefault.default at run
  obtain ⟨a,h,run⟩ := bind_ok.mp run
  obtain ⟨b,h',run⟩ := bind_ok.mp run
  cases same h; cases same h'
  exact (same run).symm

theorem maps : Maps (σ := σ) look look look where
  new h k := by cases same h; rfl
  asked_new h e k := by rw [e,new_index h]; rfl
  first_new h e k := by rw [e,new_index h]; rfl
  last_insert := inserts numbers
  asked_insert := inserts numbers
  first_insert := inserts both
  asked_get := finds numbers
  first_get := finds both

/-- **Each definition that the replay noted is there with its symbol, and nothing else.** -/
theorem firsts_right {syms : Syms} {entries : Slice (Std.Usize × Std.Usize)} {found} (small : ∀ e ∈ entries.val, e.1.val < 2^32)
    (run : reorder.first_definitions syms entries = ok found) (r : Std.Usize × Std.Usize) :
    r ∈ found.val ↔ ∃ id, (id,r.1) ∈ entries.val ∧ (firstOf (symsOf syms r.1.val) id.val).map (·.index.val) = some r.2.val :=
  firsts_exact maps small run r

#print axioms firsts_right
end WasmFirsts
