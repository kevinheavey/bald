import WasmPermute

/-! The table of definitions follows the objects into another order (`bald_wasm_resolution::reorder`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
namespace WasmReorder
open WasmWinner (Each Object Row row Table winnerOf Records Native Counts definers records force best learn)
open WasmPermute (Layout next_enum)
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Sym := bald_wasm_load_symbols.Symbol
abbrev Syms := bald_wasm_load_symbols.Symbols
abbrev Call := Nat × (Std.Usize × Std.Usize)

/-- The global symbols of a file. -/
def symsOf (t : Syms) (f : Nat) : List Sym :=
  let r := (t.ranges.val[f]?).getD (0#u32,0#u32)
  t.symbols.val.slice r.1.val r.2.val

theorem get_syms {t : Syms} {f : Std.Usize} {s} (h : bald_wasm_load_symbols.Symbols.get t f = ok s) : s.val = symsOf t f.val := by
  unfold bald_wasm_load_symbols.Symbols.get at h
  obtain ⟨o,at_,h⟩ := bind_ok.mp h
  obtain ⟨o1,copy,h⟩ := bind_ok.mp h
  cases same copy
  have at_ : t.ranges.val[f.val]? = o := by
    simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,alloc.vec.Vec.deref] using at_
  obtain ⟨⟨from_,until_⟩,both,h⟩ := bind_ok.mp h
  have both : o.getD (0#u32,0#u32) = (from_,until_) := by
    have := same both
    cases o <;> simpa [core.option.Option.unwrap_or] using this
  obtain ⟨a,first,h⟩ := bind_ok.mp h
  obtain ⟨z,last,h⟩ := bind_ok.mp h
  cases same first
  cases same last
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases same h
    simp [symsOf,at_,both]
    rfl
  · simp at h

/-- A definition is recorded under the number of its name, for the object with number `p`. -/
def callOf (p : Nat) (s : Sym) : Option (Nat × Row) := if s.definition = true then some (s.id.val,(p,s.index.val)) else none

/-- What is recorded if the objects have this order. -/
def callsOf (t : Syms) (active : List Bool) (order : List Nat) : List (Nat × Row) :=
  order.zipIdx.flatMap fun x => if active[x.2]? = some true then (symsOf t x.1).filterMap (callOf x.2) else []

def plain (c : Call) : Nat × Row := (c.1,row c.2)

theorem together {α β : Type} {R : β → α → β → Prop} {b c d l m} (h : Each R b l c) (k : Each R c m d) : Each R b (l ++ m) d := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a (ih k)

theorem file_exact {os : Slice Object} {ss : Slice Sym} {t t' : Table} {b hs g} {p : Std.Usize} {o}
    (run : reorder.replay_definitions_loop0_loop0 ⟨ss,0⟩ t os b hs g p = ok (t',o)) (native : Native ⟨b,hs,g⟩) :
    o ≠ some (.Ok ()) ∧ (o = none → ∃ calls : List Call, Each (Records os) (winnerOf t) calls (winnerOf t') ∧ calls.map plain = ss.val.filterMap (callOf p.val)) := by
  unfold reorder.replay_definitions_loop0_loop0 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = ss ∧ ∃ calls : List Call, Each (Records os) (winnerOf t) calls (winnerOf x.2) ∧
      calls.map plain = (ss.val.take x.1.i).filterMap (callOf p.val))
    (post := fun r => r.2 ≠ some (.Ok ()) ∧ (r.2 = none → ∃ calls : List Call, Each (Records os) (winnerOf t) calls (winnerOf r.1) ∧
      calls.map plain = ss.val.filterMap (callOf p.val))) ?_ ⟨rfl,[],.nil,by simp⟩ run
  rintro ⟨it,w⟩ r ⟨rfl,calls,each,made⟩ one
  simp only at each made one
  unfold reorder.replay_definitions_loop0_loop0.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at made
    exact ⟨by simp,fun _ => ⟨calls,each,made⟩⟩
  | some s =>
    obtain ⟨at_,step_⟩ := some_ s rfl
    have so : (it.slice.val.take it'.i).filterMap (callOf p.val) = (it.slice.val.take it.i).filterMap (callOf p.val) ++ (callOf p.val s).toList := by
      rw [step_,List.take_add_one,at_,List.filterMap_append]; cases h : callOf p.val s <;> simp [h]
    rcases tested one with ⟨d,one⟩ | ⟨d,one⟩
    · obtain ⟨i,id_,one⟩ := bind_ok.mp one
      obtain ⟨j,index_,one⟩ := bind_ok.mp one
      obtain ⟨⟨o1,w'⟩,record,one⟩ := bind_ok.mp one
      obtain ⟨cf,branch,one⟩ := bind_ok.mp one
      cases o1 with
      | Err e =>
        cases same branch
        obtain ⟨o2,stops,one⟩ := bind_ok.mp one
        cases same one
        refine ⟨fun h => ?_,by simp⟩
        cases Option.some.inj h
        exact residual stops
      | Ok u =>
        cases same branch
        cases same one
        have i_ : i.val = s.id.val := by rw [← same id_]; exact widened _
        have j_ : j.val = s.index.val := by rw [← same index_]; exact widened _
        refine ⟨slice_,calls ++ [(i.val,(p,j))],each.snoc (records record native),?_⟩
        simp only [so,List.map_append,made,List.map_cons,List.map_nil,callOf,d,ite_true,Option.toList_some,plain,row,i_,j_]
    · cases same one
      refine ⟨slice_,calls,each,?_⟩
      simp only [so,made,callOf,d,Bool.false_eq_true,ite_false,Option.toList_none,List.append_nil]

/-- **When Bald records the definitions again, it does so in the new order.** -/
theorem replay_exact {os : Slice Object} {t t' : Table} {order : Slice Std.Usize} {syms : Syms} {active : Slice Bool} {rules : winner.Rules}
    (run : reorder.replay_definitions t order true syms os active rules = ok (.Ok (),t')) (native : Native rules) :
    ∃ calls : List Call, Each (Records os) (fun _ => none) calls (winnerOf t') ∧ calls.map plain = callsOf syms active.val (order.val.map (·.val)) := by
  unfold reorder.replay_definitions at run
  simp only [ite_true] at run
  obtain ⟨t0,clear,run⟩ := bind_ok.mp run
  have clear : winnerOf t0 = fun _ => none := by
    have : t0.val = [] := by rw [← same clear]; simp
    funext i; simp [winnerOf,this]
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  rw [← clear]
  unfold reorder.replay_definitions_loop0 at run
  refine PartialLoop.returns (inv := fun x => ∃ k, x.1.iter = ⟨order,k⟩ ∧ x.1.count.val = k ∧ ∃ calls : List Call,
      Each (Records os) (winnerOf t0) calls (winnerOf x.2) ∧ calls.map plain = callsOf syms active.val ((order.val.take k).map (·.val)))
    (post := fun r => r.1 = .Ok () → ∃ calls : List Call, Each (Records os) (winnerOf t0) calls (winnerOf r.2) ∧
      calls.map plain = callsOf syms active.val (order.val.map (·.val))) ?_ ⟨0,rfl,rfl,[],.nil,by simp [callsOf]⟩ run rfl
  rintro ⟨⟨it,c⟩,w⟩ r ⟨k,rfl,c_,calls,each,made⟩ one
  simp only at c_ each made one
  unfold reorder.replay_definitions_loop0.body at one
  obtain ⟨⟨o,e'⟩,next,one⟩ := bind_ok.mp one
  rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨x,c',at_,rfl,rfl,c2⟩
  · cases same one
    rw [List.take_of_length_le full] at made
    exact fun _ => ⟨calls,each,made⟩
  · have long : (order.val.take k).length = k := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp; omega
    have so : callsOf syms active.val ((order.val.take (k+1)).map (·.val)) = callsOf syms active.val ((order.val.take k).map (·.val)) ++
        if active.val[c.val]? = some true then (symsOf syms x.val).filterMap (callOf c.val) else [] := by
      rw [List.take_add_one,at_,Option.toList_some,List.map_append,callsOf,List.zipIdx_append,List.flatMap_append]
      have : min k order.val.length = k := by simpa using long
      simp [callsOf,this,c_]
    obtain ⟨b1,on_,one⟩ := bind_ok.mp one
    have on_ := WasmWinner.index_slice on_
    rcases tested one with ⟨on,one⟩ | ⟨off,one⟩
    · obtain ⟨ss,get_,one⟩ := bind_ok.mp one
      obtain ⟨it2,into_,one⟩ := bind_ok.mp one
      have : it2 = ⟨ss,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
      subst this
      obtain ⟨⟨w',o1⟩,file,one⟩ := bind_ok.mp one
      obtain ⟨not_,done_⟩ := file_exact file native
      cases o1 with
      | none =>
        cases same one
        obtain ⟨more,each',made'⟩ := done_ rfl
        refine ⟨k+1,rfl,c2,calls ++ more,together each each',?_⟩
        rw [so,ite_eq_left (by rw [on_,on]),List.map_append,made,made',get_syms get_]
      | some o2 =>
        cases same one
        intro e
        simp only at e
        exact absurd (congrArg some e) not_
    · cases same one
      refine ⟨k+1,rfl,c2,calls,each,?_⟩
      rw [so,ite_eq_right (by rw [on_]; simpa using off),List.append_nil,made]

/-! ## Moving the definitions -/

/-- The slot of a definition that moves, with the new number of its object. -/
def moveOf (t : List (Option (Str × (Std.Usize × Std.Usize)))) (old new : Nat) (s : Sym) : Option (Nat × Nat) :=
  if s.definition = true ∧ (t[s.id.val]?).join.map (fun e => row e.2) = some (old,s.index.val) then some (s.id.val,new) else none

def pair (m : Std.Usize × Std.Usize) : Nat × Nat := (m.1.val,m.2.val)

theorem same_row {a b : Std.Usize × Std.Usize} {c} (run : core.tuple.PartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize a b = ok c) :
    c = true ↔ row a = row b := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  simp only [row,Prod.mk.injEq]
  obtain ⟨x,first,run⟩ := bind_ok.mp run
  have first : x = decide (a1 = b1) := by simpa [eq_comm] using first
  rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
  · have second : c = decide (a2 = b2) := by simpa [eq_comm] using run
    have : a1 = b1 := by simpa [first] using y
    subst this
    simp only [second,decide_eq_true_eq,true_and]
    exact ⟨fun e => congrArg _ e,fun e => UScalar.eq_of_val_eq e⟩
  · cases same run
    have : a1 ≠ b1 := by simpa [first] using n
    simp only [Bool.false_eq_true,false_iff,not_and]
    exact fun e => absurd (UScalar.eq_of_val_eq e) this

theorem collect_file {ss : Slice Sym} {t : Slice (Option (Str × (Std.Usize × Std.Usize)))} {ms ms' : alloc.vec.Vec (Std.Usize × Std.Usize)} {new old : Std.Usize}
    (run : reorder.move_definitions_loop0_loop0 ⟨ss,0⟩ t ms new old = ok ms') :
    ms'.val.map pair = ms.val.map pair ++ ss.val.filterMap (moveOf t.val old.val new.val) := by
  unfold reorder.move_definitions_loop0_loop0 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = ss ∧ x.2.val.map pair = ms.val.map pair ++ (ss.val.take x.1.i).filterMap (moveOf t.val old.val new.val))
    (post := fun r => r.val.map pair = ms.val.map pair ++ ss.val.filterMap (moveOf t.val old.val new.val)) ?_ ⟨rfl,by simp⟩ run
  rintro ⟨it,w⟩ r ⟨rfl,made⟩ one
  simp only at made one
  unfold reorder.move_definitions_loop0_loop0.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at made
    exact made
  | some s =>
    obtain ⟨at_,step_⟩ := some_ s rfl
    have so : (it.slice.val.take it'.i).filterMap (moveOf t.val old.val new.val) =
        (it.slice.val.take it.i).filterMap (moveOf t.val old.val new.val) ++ (moveOf t.val old.val new.val s).toList := by
      rw [step_,List.take_add_one,at_,List.filterMap_append]; cases h : moveOf t.val old.val new.val s <;> simp [h]
    suffices one_ : ∃ w', r = ControlFlow.cont (it',w') ∧ w'.val.map pair = w.val.map pair ++ (moveOf t.val old.val new.val s).toList by
      obtain ⟨w',rfl,e⟩ := one_
      exact ⟨slice_,by simp only [so,e,made,List.append_assoc]⟩
    obtain ⟨i,id_,one⟩ := bind_ok.mp one
    have i_ : i.val = s.id.val := by rw [← same id_]; exact widened _
    rcases tested one with ⟨d,one⟩ | ⟨d,one⟩
    · obtain ⟨o1,got,one⟩ := bind_ok.mp one
      have got : t.val[s.id.val]? = o1 := by
        rw [← i_]
        simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get] using got
      cases o1 with
      | none => exact ⟨w,(same one).symm,by simp [moveOf,got]⟩
      | some o2 =>
        cases o2 with
        | none => exact ⟨w,(same one).symm,by simp [moveOf,got]⟩
        | some e =>
          obtain ⟨z,def_⟩ := e
          simp only at one
          obtain ⟨j,index_,one⟩ := bind_ok.mp one
          have j_ : j.val = s.index.val := by rw [← same index_]; exact widened _
          obtain ⟨c,eq_,one⟩ := bind_ok.mp one
          have eq_ := same_row eq_
          have old_ : row (old,j) = (old.val,s.index.val) := by simp [row,j_]
          rcases tested one with ⟨y,one⟩ | ⟨n,one⟩
          · obtain ⟨w',push,one⟩ := bind_ok.mp one
            have push := PartialLoop.pushed _ push
            exact ⟨w',(same one).symm,by simp [moveOf,d,got,push,(eq_.mp y).trans old_,pair,i_]⟩
          · exact ⟨w,(same one).symm,by have := fun c => n (eq_.mpr c); rw [old_] at this; simp [moveOf,d,got]; exact this⟩
    · exact ⟨w,(same one).symm,by simp [moveOf,d]⟩

def movesOf (syms : Syms) (t : List (Option (Str × (Std.Usize × Std.Usize)))) (order : List Nat) : List (Nat × Nat) :=
  order.zipIdx.flatMap fun x => if x.2 ≠ x.1 then (symsOf syms x.1).filterMap (moveOf t x.1 x.2) else []

/-- One slot learns the new number of its object. -/
def goes (w : Nat → Option Row) (m : Nat × Nat) (i : Nat) : Option Row := if i = m.1 then (w i).map fun r => (m.2,r.2) else w i

def seen (t : List (Option (Str × (Std.Usize × Std.Usize)))) (id : Nat) : Option Row := (t[id]?).join.map fun e => row e.2

theorem moves_exact {t t' : Slice (Option (Str × (Std.Usize × Std.Usize)))} {order : Slice Std.Usize} {syms : Syms}
    (run : reorder.move_definitions t order syms = ok t') :
    seen t'.val = (movesOf syms t.val (order.val.map (·.val))).foldl goes (seen t.val) := by
  unfold reorder.move_definitions at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨ms,collect,run⟩ := bind_ok.mp run
  have collect : ms.val.map pair = movesOf syms t.val (order.val.map (·.val)) := by
    unfold reorder.move_definitions_loop0 at collect
    refine PartialLoop.returns (inv := fun x => ∃ k, x.1.iter = ⟨order,k⟩ ∧ x.1.count.val = k ∧ x.2.val.map pair = movesOf syms t.val ((order.val.take k).map (·.val)))
      (post := fun r => r.val.map pair = movesOf syms t.val (order.val.map (·.val))) ?_ ⟨0,rfl,rfl,by simp [movesOf]⟩ collect
    rintro ⟨⟨it,c⟩,w⟩ r ⟨k,rfl,c_,made⟩ one
    simp only at c_ made one
    unfold reorder.move_definitions_loop0.body at one
    obtain ⟨⟨o,e'⟩,next,one⟩ := bind_ok.mp one
    rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨x,c',at_,rfl,rfl,c2⟩
    · cases same one
      rw [List.take_of_length_le full] at made
      exact made
    · have long : min k order.val.length = k := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        omega
      have so : movesOf syms t.val ((order.val.take (k+1)).map (·.val)) = movesOf syms t.val ((order.val.take k).map (·.val)) ++
          if c.val ≠ x.val then (symsOf syms x.val).filterMap (moveOf t.val x.val c.val) else [] := by
        rw [List.take_add_one,at_,Option.toList_some,List.map_append,movesOf,List.zipIdx_append,List.flatMap_append]
        simp [movesOf,long,c_]
      rcases tested one with ⟨ne,one⟩ | ⟨eq_,one⟩
      · obtain ⟨ss,get_,one⟩ := bind_ok.mp one
        obtain ⟨it2,into_,one⟩ := bind_ok.mp one
        have : it2 = ⟨ss,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
        subst this
        obtain ⟨w',file,one⟩ := bind_ok.mp one
        cases same one
        refine ⟨k+1,rfl,c2,?_⟩
        rw [so,ite_eq_left (fun c => (by simpa using ne : ¬_) (UScalar.eq_of_val_eq c)),← made]
        simp only
        rw [collect_file file,get_syms get_]
      · cases same one
        refine ⟨k+1,rfl,c2,?_⟩
        rw [so,ite_eq_right (fun n => n (by simpa using eq_)),List.append_nil]
        exact made
  obtain ⟨it1,into_,run⟩ := bind_ok.mp run
  have into_ : it1 = ⟨alloc.vec.Vec.deref ms,0⟩ := by
    have : core.slice.Slice.iter (alloc.vec.Vec.deref ms) = ok it1 := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter] using into_
    exact (same this).symm
  subst into_
  have ms_ : (alloc.vec.Vec.deref ms).val = ms.val := by simp [alloc.vec.Vec.deref]
  rw [← collect,← ms_]
  generalize alloc.vec.Vec.deref ms = l at run
  unfold reorder.move_definitions_loop1 at run
  refine PartialLoop.returns (inv := fun x => x.1.slice = l ∧ seen x.2.val = ((l.val.take x.1.i).map pair).foldl goes (seen t.val))
    (post := fun r => seen r.val = (l.val.map pair).foldl goes (seen t.val)) ?_ ⟨rfl,by simp⟩ run
  rintro ⟨it,w⟩ r ⟨rfl,made⟩ one
  simp only at made one
  unfold reorder.move_definitions_loop1.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at made
    exact made
  | some m =>
    obtain ⟨at_,step_⟩ := some_ m rfl
    simp only at one
    obtain ⟨⟨slot,back⟩,got,one⟩ := bind_ok.mp one
    obtain ⟨slot',follow,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨here,put⟩ := WasmGroups.index_mut_slice got
    refine ⟨slice_,?_⟩
    simp only [step_,List.take_add_one,at_,Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [← made]
    funext i
    have lt := (List.getElem?_eq_some_iff.mp here).1
    unfold goes seen
    rw [put,List.getElem?_set]
    by_cases e : i = m.1.val
    · subst e
      simp only [ite_true,lt,here,pair]
      cases slot with
      | none => cases same follow; rfl
      | some x => cases same follow; rfl
    · rw [ite_eq_right (Ne.symm e),ite_eq_right (by simpa [pair] using e)]

theorem goes_all {l : List (Nat × Nat)} {id p : Nat} : ∀ {w : Nat → Option Row}, (∀ m ∈ l, m.1 = id → m.2 = p) →
    ((∃ m ∈ l, m.1 = id) → l.foldl goes w id = (w id).map fun r => (p,r.2)) ∧ ((∀ m ∈ l, m.1 ≠ id) → l.foldl goes w id = w id) := by
  induction l with
  | nil => intro w _; simp
  | cons m l ih =>
    intro w to_
    obtain ⟨a,b⟩ := ih (w := goes w m) fun m' h => to_ m' (List.mem_cons_of_mem _ h)
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [List.foldl_cons]
      by_cases mine : m.1 = id
      · have first : goes w m id = (w id).map fun r => (p,r.2) := by
          unfold goes; rw [ite_eq_left mine.symm,to_ m (List.mem_cons_self ..) mine]
        by_cases more : ∃ m ∈ l, m.1 = id
        · rw [a more,first]; cases w id <;> rfl
        · rw [b (fun m h e => more ⟨m,h,e⟩),first]
      · obtain ⟨m',h,e⟩ := h
        rcases List.mem_cons.mp h with rfl | h
        · exact absurd e mine
        · rw [a ⟨m',h,e⟩]; unfold goes; rw [ite_eq_right (Ne.symm mine)]
    · rw [List.foldl_cons,b (fun m' h' => h m' (List.mem_cons_of_mem _ h'))]
      unfold goes; rw [ite_eq_right (Ne.symm (h m (List.mem_cons_self ..)))]

theorem unplain {l : List (Nat × Row)} (fits : ∀ x ∈ l, x.2.1 ≤ Std.Usize.max ∧ x.2.2 ≤ Std.Usize.max) : ∃ calls : List Call, calls.map plain = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨calls,rfl⟩ := ih fun y m => fits y (List.mem_cons_of_mem _ m)
    obtain ⟨a,b⟩ := fits x (List.mem_cons_self ..)
    exact ⟨(x.1,(Std.Usize.ofNatCore x.2.1 (by scalar_tac),Std.Usize.ofNatCore x.2.2 (by scalar_tac))) :: calls,by simp [plain,row]⟩

theorem each_any {os : Slice Object} (calls : List Call) : ∀ w : Nat → Option Row, ∃ w', Each (Records os) w calls w' := by
  induction calls with
  | nil => exact fun w => ⟨w,.nil⟩
  | cons c calls ih =>
    intro w
    by_cases h : Counts os c.2
    · obtain ⟨w',rest⟩ := ih (learn os.val w c.1 (row c.2))
      exact ⟨w',.cons (.inl ⟨h,rfl⟩) rest⟩
    · obtain ⟨w',rest⟩ := ih w
      exact ⟨w',.cons (.inr ⟨h,rfl⟩) rest⟩

/-- A definition that no COMDAT group takes away, by numbers. -/
def Here (os : List Object) (r : Row) : Prop :=
  ∃ o s, os[r.1]? = some o ∧ o.symbols.val[r.2]? = some s ∧ bald_wasm_object.object.Object.discarded o s = ok false

open Classical in
noncomputable def wanted (os : List Object) (l : List (Nat × Row)) (id : Nat) : List Row := (l.filter fun c => decide (c.1 = id ∧ Here os c.2)).map (·.2)

theorem definers_plain {os : Slice Object} {calls : List Call} {id : Nat} : (definers os calls id).map row = wanted os.val (calls.map plain) id := by
  unfold definers wanted
  rw [List.filter_map,List.map_map,List.map_map]
  rfl

theorem in_calls {syms : Syms} {active : List Bool} {order : List Nat} {c : Nat × Row} (m : c ∈ callsOf syms active order) :
    ∃ a s, order[c.2.1]? = some a ∧ s ∈ symsOf syms a ∧ s.definition = true ∧ s.id.val = c.1 ∧ s.index.val = c.2.2 := by
  obtain ⟨⟨a,p⟩,mx,m⟩ := List.mem_flatMap.mp m
  simp only at m
  split at m
  · obtain ⟨s,ms,e⟩ := List.mem_filterMap.mp m
    unfold callOf at e
    split at e
    · rename_i d
      cases e
      exact ⟨a,s,List.mem_zipIdx_iff_getElem?.mp mx,ms,d,rfl,rfl⟩
    · cases e
  · cases m

/-- What is recorded for a file, wherever it is. -/
def ofFile (syms : Syms) (active : List Bool) (a : Nat) : List (Nat × Row) := if active[a]? = some true then (symsOf syms a).filterMap (callOf a) else []

theorem calls_moved {syms : Syms} {active0 active : List Bool} {order : List Nat} {n : Nat} (once : order.Nodup) (perm : order.Perm (List.range n))
    (moved : ∀ (p a : Nat), order[p]? = some a → active[p]? = active0[a]?) :
    (callsOf syms active order).Perm ((callsOf syms active0 (List.range n)).map fun c => (c.1,(order.idxOf c.2.1,c.2.2))) := by
  have first : callsOf syms active0 (List.range n) = (List.range n).flatMap (ofFile syms active0) := by
    unfold callsOf
    have : (List.range n).zipIdx = (List.range n).map fun a => (a,a) := by
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_zipIdx,List.getElem?_map]
      by_cases h : i < n <;> simp [h]
    rw [this,List.flatMap_map]
    rfl
  have second : callsOf syms active order = (order.flatMap (ofFile syms active0)).map fun c => (c.1,(order.idxOf c.2.1,c.2.2)) := by
    unfold callsOf
    rw [List.map_flatMap]
    conv => rhs; rw [← List.zipIdx_map_fst 0 order]
    rw [List.flatMap_map]
    refine List.flatMap_congr fun ⟨a,p⟩ m => ?_
    have at_ := List.mem_zipIdx_iff_getElem?.mp m
    simp only at at_ ⊢
    rw [moved p a at_]
    unfold ofFile
    split
    · rw [List.map_filterMap]
      refine List.filterMap_congr fun s _ => ?_
      unfold callOf
      split
      · have : order.idxOf a = p := by
          obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
          rw [← e]; exact List.Nodup.idxOf_getElem once p lt
        simp [this]
      · rfl
    · rfl
  rw [first,second]
  exact (perm.flatMap_right _).map _

/-- **When Bald moves the definitions instead, each keeps its symbol and gets the new number of its object.** `backed` says that the table holds
definitions of the files. -/
theorem move_exact {os : Slice Object} {t t' : Table} {order : Slice Std.Usize} {n : Nat} {syms : Syms} {active : Slice Bool} {rules : winner.Rules} {o}
    (run : reorder.replay_definitions t order false syms os active rules = ok (o,t')) (once : (order.val.map (·.val)).Nodup)
    (backed : ∀ id a i, winnerOf t id = some (a,i) → a < n ∧ ∃ s ∈ symsOf syms a, s.definition = true ∧ s.id.val = id ∧ s.index.val = i)
    (perm : (order.val.map (·.val)).Perm (List.range n)) (id : Nat) :
    winnerOf t' id = (winnerOf t id).map fun r => ((order.val.map (·.val)).idxOf r.1,r.2) := by
  unfold reorder.replay_definitions at run
  simp only [Bool.false_eq_true,ite_false] at run
  obtain ⟨⟨s,back⟩,d,run⟩ := bind_ok.mp run
  have := same d
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨s1,moves,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨_,rfl⟩ := this
  have moves := congrFun (moves_exact moves) id
  change winnerOf _ id = _ at moves
  rw [moves]
  generalize order.val.map (·.val) = l at once perm
  change List.foldl goes (winnerOf t) (movesOf syms t.val l) id = _
  have mem : ∀ m ∈ movesOf syms t.val l, ∃ a s, l[m.2]? = some a ∧ m.2 ≠ a ∧ s ∈ symsOf syms a ∧ s.definition = true ∧ winnerOf t s.id.val = some (a,s.index.val) ∧ m.1 = s.id.val := by
    intro m h
    obtain ⟨⟨a,p⟩,mx,h⟩ := List.mem_flatMap.mp h
    simp only at h
    split at h
    · rename_i ne
      obtain ⟨s,ms,e⟩ := List.mem_filterMap.mp h
      unfold moveOf at e
      split at e
      · rename_i c
        cases e
        exact ⟨a,s,List.mem_zipIdx_iff_getElem?.mp mx,ne,ms,c.1,c.2,rfl⟩
      · cases e
    · cases h
  have place : ∀ {p a : Nat}, l[p]? = some a → l.idxOf a = p := by
    intro p a h
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
    rw [← e]; exact List.Nodup.idxOf_getElem once p lt
  cases w : winnerOf t id with
  | none =>
    rw [(goes_all (id := id) (p := 0) fun m h e => ?_).2 fun m h e => ?_,w]; rfl
    all_goals
      obtain ⟨a,s,_,_,_,_,c,f⟩ := mem m h
      rw [← f,e,w] at c; cases c
  | some r =>
    obtain ⟨a,i⟩ := r
    obtain ⟨lt,s,ms,d,si,sx⟩ := backed id a i w
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mpr (List.mem_range.mpr lt))
    have all := goes_all (l := movesOf syms t.val l) (id := id) (p := p) (w := winnerOf t) fun m h e => by
      obtain ⟨a',s',at_,_,_,_,c,f⟩ := mem m h
      rw [← f,e,w] at c
      cases c
      exact (place at_).symm.trans (place hp)
    simp only [Option.map_some,place hp]
    by_cases c : p = a
    · subst c
      by_cases some_ : ∃ m ∈ movesOf syms t.val l, m.1 = id
      · rw [all.1 some_,w]; rfl
      · rw [all.2 fun m h e => some_ ⟨m,h,e⟩,w]
    · rw [all.1 ⟨(id,p),?_,rfl⟩,w]; rfl
      refine List.mem_flatMap.mpr ⟨(a,p),List.mem_zipIdx_iff_getElem?.mpr hp,?_⟩
      rw [ite_eq_left c]
      refine List.mem_filterMap.mpr ⟨s,ms,?_⟩
      unfold moveOf
      rw [ite_eq_left ⟨d,by rw [si,sx]; exact w⟩,si]

/-- **The table is what Bald would have recorded in the new order,** also when it only moved the definitions. It does that if no name has
two that count. `before` and `alone` are about the old order. -/
theorem follows {os0 os : Slice Object} {t t' : Table} {order : Slice Std.Usize} {syms : Syms} {active0 active : Slice Bool} {rules : winner.Rules} {rebind : Bool}
    {calls0 : List Call} (run : reorder.replay_definitions t order rebind syms os active rules = ok (.Ok (),t')) (native : Native rules)
    (layout : Layout order.val os0.val.length) (before : Each (Records os0) (fun _ => none) calls0 (winnerOf t))
    (all : calls0.map plain = callsOf syms active0.val (List.range os0.val.length)) (alone : rebind = false → ∀ id, (definers os0 calls0 id).length ≤ 1)
    (moved : ∀ (p : Nat) (s : Std.Usize), order.val[p]? = some s → os.val[p]? = os0.val[s.val]? ∧ active.val[p]? = active0.val[s.val]?) :
    ∃ calls : List Call, Each (Records os) (fun _ => none) calls (winnerOf t') ∧ calls.map plain = callsOf syms active.val (order.val.map (·.val)) := by
  cases rebind with
  | true => exact replay_exact run native
  | false =>
  have alone := alone rfl
  have perm : (order.val.map (·.val)).Perm (List.range os0.val.length) := by
    refine (layout.once.subperm fun x m => ?_).perm_of_length_le (by simp [layout.length])
    obtain ⟨s,there,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (layout.within s there)
  have moved' : ∀ (p a : Nat), (order.val.map (·.val))[p]? = some a → os.val[p]? = os0.val[a]? ∧ active.val[p]? = active0.val[a]? := by
    intro p a h
    rw [List.getElem?_map] at h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact moved p s hs
  have held : ∀ id, winnerOf t id = (wanted os0.val (callsOf syms active0.val (List.range os0.val.length)) id).head? := by
    intro id
    have f := WasmWinner.filled (id := id) (start := none) before rfl
    have a := alone id
    rw [← all,← definers_plain,f]
    match h : definers os0 calls0 id with
    | [] => rfl
    | [c] => rfl
    | _ :: _ :: _ => rw [h] at a; simp at a
  have backed : ∀ id a i, winnerOf t id = some (a,i) → a < os0.val.length ∧ ∃ s ∈ symsOf syms a, s.definition = true ∧ s.id.val = id ∧ s.index.val = i := by
    intro id a i h
    rw [held] at h
    obtain ⟨c,m,e⟩ := List.mem_map.mp (List.mem_of_mem_head? h)
    obtain ⟨m,w⟩ := List.mem_filter.mp m
    simp only [decide_eq_true_eq] at w
    have w := w.1
    obtain ⟨a',s,at_,ms,d,si,sx⟩ := in_calls m
    rw [e] at at_ sx
    obtain ⟨lt,e'⟩ := List.getElem?_eq_some_iff.mp at_
    simp at e' lt
    subst e'
    exact ⟨lt,s,ms,d,si.trans w,sx⟩
  have moves := move_exact run layout.once backed perm
  have fits : ∀ x ∈ callsOf syms active.val (order.val.map (·.val)), x.2.1 ≤ Std.Usize.max ∧ x.2.2 ≤ Std.Usize.max := by
    intro x m
    obtain ⟨a,s,at_,_,_,_,e⟩ := in_calls m
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := order.property
    simp only [List.length_map] at *
    exact ⟨by scalar_tac,by rw [← e]; scalar_tac⟩
  obtain ⟨calls,calls_⟩ := unplain fits
  obtain ⟨w,each⟩ := each_any (os := os) calls fun _ => none
  refine ⟨calls,?_,calls_⟩
  suffices w = winnerOf t' by rw [← this]; exact each
  funext id
  have shift := calls_moved (syms := syms) layout.once perm fun p a h => (moved' p a h).2
  rw [← calls_] at shift
  -- The definitions that count are the same.
  have same_ : (wanted os.val (calls.map plain) id).Perm ((wanted os0.val (callsOf syms active0.val (List.range os0.val.length)) id).map
      fun r => ((order.val.map (·.val)).idxOf r.1,r.2)) := by
    unfold wanted
    refine ((shift.filter _).map _).trans (List.Perm.of_eq ?_)
    rw [List.filter_map,List.map_map,List.map_map]
    refine congrArg _ (List.filter_congr fun c m => ?_)
    obtain ⟨a,s,at_,_⟩ := in_calls m
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
    simp at e lt
    subst e
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mpr (List.mem_range.mpr lt))
    have place : (order.val.map (·.val)).idxOf c.2.1 = p := by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hp
      rw [← e]; exact List.Nodup.idxOf_getElem layout.once p lt
    have here_ : Here os.val ((order.val.map (·.val)).idxOf c.2.1,c.2.2) = Here os0.val c.2 := by
      rw [place]; unfold Here; rw [(moved' p _ hp).1]
    simp only [Function.comp]
    exact decide_eq_decide.mpr (by rw [here_])
  rw [← definers_plain] at same_
  have f := WasmWinner.filled (id := id) (start := none) each rfl
  rw [f,moves id,held id]
  have a := alone id
  have b : (wanted os0.val (callsOf syms active0.val (List.range os0.val.length)) id).length ≤ 1 := by rw [← all,← definers_plain]; simpa using a
  match h : wanted os0.val (callsOf syms active0.val (List.range os0.val.length)) id with
  | [] =>
    rw [h] at same_
    have := List.map_eq_nil_iff.mp (List.perm_nil.mp same_)
    rw [this]; rfl
  | [c] =>
    rw [h] at same_
    obtain ⟨c',e,e'⟩ := List.map_eq_singleton_iff.mp (List.perm_singleton.mp same_)
    rw [e]
    simp only [List.foldl_cons,List.foldl_nil,best,Option.map_some,List.head?_cons,e']
  | _ :: _ :: _ => rw [h] at b; simp at b

#print axioms follows
end WasmReorder
