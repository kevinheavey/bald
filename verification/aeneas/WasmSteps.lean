import WasmRounds

/-! What the rounds of archive resolution keep (`bald_wasm_archive_rounds::rounds`), whatever their steps decide. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_archive_rounds ParseRun
open WasmChosen (Spelled Stands Read)
open WasmGroups (Next Grouped Sets)
open WasmNamed (Made Spells)
open WasmWinner (Each)
open WasmRounds (Object Names Recorded)
open WasmOffers (Lazy namesOf)
namespace WasmSteps
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ] [bald_wasm_archive_rounds.Calls σ]

/-! The state of the steps can be a large type, so these are for all types. -/

universe u v

theorem onward {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β} (run : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,by simpa using run⟩
  | vis e k => simp at run
  | div => simp at run

theorem alike {α : Type u} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem tested_ {α : Type u} {c : Prop} [Decidable c] {a b : Result α} {r} (h : (if c then a else b) = ok r) : (c ∧ a = ok r) ∨ (¬c ∧ b = ok r) := by
  split at h
  · exact .inl ⟨‹_›,h⟩
  · exact .inr ⟨‹_›,h⟩

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

/-! Lists of objects that grow. -/

theorem Each.append {α β : Type} {R : β → α → β → Prop} {b c l} (h : Each R b l c) : ∀ {d m}, Each R c m d → Each R b (l ++ m) d := by
  induction h with
  | nil => exact fun k => k
  | cons one _ ih => exact fun k => .cons one (ih k)

/-- Objects before the others don't matter. -/
theorem behind {active : List Bool} {l : List Nat} {x y : List Object × (Str → Prop)} {pre : List Object} (h : Each (Next (active.drop pre.length)) x l y) :
    Each (Next active) (pre ++ x.1,x.2) (l.map (pre.length + ·)) (pre ++ y.1,y.2) := by
  induction h with
  | nil => exact .nil
  | @cons b c d i l one _ ih =>
    refine .cons ?_ ih
    unfold Next at one ⊢
    rw [List.getElem?_drop] at one
    split
    · rename_i on
      rw [ite_eq_left on] at one
      obtain ⟨o,o',a,e,t⟩ := one
      refine ⟨o,o',by rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]; exact a,?_,t⟩
      show pre ++ c.1 = _
      rw [e,List.set_append_right _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    · rename_i off
      rw [ite_eq_right off] at one
      rw [one]

/-- Neither does one that comes later. -/
theorem before {active : List Bool} {l : List Nat} {x y : List Object × (Str → Prop)} {o : Object} (h : Each (Next active) x l y) :
    (∀ i ∈ l, i < active.length) → active.length = x.1.length → Each (Next (active ++ [true])) (x.1 ++ [o],x.2) l (y.1 ++ [o],y.2) := by
  induction h with
  | nil => exact fun _ _ => .nil
  | @cons b c d i l one _ ih =>
    intro within size
    have lt := within i (List.mem_cons_self ..)
    have long : c.1.length = b.1.length := by
      unfold Next at one
      split at one
      · obtain ⟨_,_,_,e,_⟩ := one; rw [e,List.length_set]
      · rw [one]
    refine .cons ?_ (ih (fun i m => within i (List.mem_cons_of_mem _ m)) (size.trans long.symm))
    unfold Next at one ⊢
    rw [List.getElem?_append_left lt]
    split
    · rename_i on
      rw [ite_eq_left on] at one
      obtain ⟨o,o',a,e,t⟩ := one
      refine ⟨o,o',by rw [List.getElem?_append_left (by omega)]; exact a,?_,t⟩
      show c.1 ++ _ = _
      rw [e,List.set_append_left _ _ (by omega)]
    · rename_i off
      rw [ite_eq_right off] at one
      rw [one]

theorem calls_same {syms syms' : WasmReorder.Syms} {active active' : List Bool} {n : Nat} (rows : ∀ f < n, WasmReorder.symsOf syms' f = WasmReorder.symsOf syms f)
    (on : ∀ f < n, active'[f]? = active[f]?) : WasmReorder.callsOf syms' active' (List.range n) = WasmReorder.callsOf syms active (List.range n) := by
  unfold WasmReorder.callsOf
  refine List.flatMap_congr fun x m => ?_
  obtain ⟨a,i⟩ := x
  have h := List.mem_zipIdx_iff_getElem?.mp m
  have lt : i < n := by simpa using (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_range lt] at h
  have h : i = a := Option.some.inj h
  subst h
  simp only [rows i lt,on i lt]

theorem calls_next {syms : WasmReorder.Syms} {active : List Bool} {n : Nat} (on : active[n]? = some true) : WasmReorder.callsOf syms active (List.range (n+1)) =
    WasmReorder.callsOf syms active (List.range n) ++ (WasmReorder.symsOf syms n).filterMap (WasmReorder.callOf n) := by
  unfold WasmReorder.callsOf
  rw [List.range_succ,List.zipIdx_append,List.flatMap_append]
  simp [on]

theorem in_range {calls : List WasmReorder.Call} {syms active n} (h : calls.map WasmReorder.plain = WasmReorder.callsOf syms active (List.range n)) :
    ∀ c ∈ calls, c.2.1.val < n := by
  intro c m
  have m : WasmReorder.plain c ∈ WasmReorder.callsOf syms active (List.range n) := h ▸ List.mem_map_of_mem m
  obtain ⟨a,_,h,_⟩ := WasmReorder.in_calls m
  have : (WasmReorder.plain c).2.1 < n := by simpa using (List.getElem?_eq_some_iff.mp h).1
  exact this

/-- A table of definitions in the first files says nothing about later ones, which can come and change. -/
theorem ahead {os os' : Slice Object} {n : Nat} {calls : List WasmReorder.Call} {w w' : Nat → Option WasmWinner.Row}
    {clean : Prop} (h : Each (WasmMeet.Entered clean os) w calls w') (within : ∀ c ∈ calls, c.2.1.val < n) (same_ : ∀ f < n, os'.val[f]? = os.val[f]?)
    (start : ∀ id r, w id = some r → r.1 < n := by simp) : Each (WasmMeet.Entered clean os') w calls w' := by
  induction h with
  | nil => exact .nil
  | @cons w w1 w2 c l one _ ih =>
    have lt := within c (List.mem_cons_self ..)
    have counts : WasmWinner.Counts os' c.2 ↔ WasmWinner.Counts os c.2 := by unfold WasmWinner.Counts; rw [same_ _ lt]
    have learned : WasmWinner.learn os'.val w c.1 (WasmWinner.row c.2) = WasmWinner.learn os.val w c.1 (WasmWinner.row c.2) := by
      funext i
      unfold WasmWinner.learn
      split
      · cases e : w c.1 with
        | none => rfl
        | some old =>
          have a := same_ _ (start _ _ e)
          have b : os'.val[(WasmWinner.row c.2).1]? = os.val[(WasmWinner.row c.2).1]? := same_ _ lt
          have a' : WasmWinner.symbol? os'.val old = WasmWinner.symbol? os.val old := by simp only [WasmWinner.symbol?,a]
          have b' : WasmWinner.symbol? os'.val (WasmWinner.row c.2) = WasmWinner.symbol? os.val (WasmWinner.row c.2) := by simp only [WasmWinner.symbol?,b]
          simp only [a',b']
      · rfl
    refine .cons (by unfold WasmMeet.Entered WasmWinner.Records at one ⊢; rw [counts,learned]; exact one) (ih (fun c m => within c (List.mem_cons_of_mem _ m)) ?_)
    rcases one.1 with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · intro id r e
      unfold WasmWinner.learn at e
      split at e
      · split at e
        · cases e; exact lt
        · rename_i old h
          simp only [Option.some.injEq] at e
          split at e
          · rw [← e]; exact lt
          · rw [← e]; exact start _ _ h
      · exact start _ _ e
    · exact start

section
variable (has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop)
  (first member : Nat → WasmLink.ObjectFile) (eager : Nat) (lazy : List Lazy) (rows : List (Slice Std.Usize))

/-- **What holds between the steps.** `os0` has the objects as they were read, and `file` the file of each. The COMDAT groups of the first `picked`
objects are decided on, and the symbols of the first `upto` are recorded. -/
structure Kept (st : state.State) (os0 : List Object) (file : Nat → WasmLink.ObjectFile) (picked upto : Nat) : Prop where
  first_ : ∀ f < eager, file f = first f
  member_ : ∀ m f, WasmActive.Holds st.members.val f m → file f = member m
  read_ : ∀ (f : Nat) o, os0[f]? = some o → Stands (file f) o ∧ Read (file f) o
  length_ : st.objects.val.length = os0.length
  picked_ : Each (Next st.active.val) (os0,fun _ => False) (List.range picked) (st.objects.val,has st.comdats)
  within : picked ≤ os0.length
  recorded : Recorded file st.known.names st.symbols st.objects.val upto
  admitted : WasmAdmitted.Admitted (fun _ _ => True) eager st.objects.val st.active.val st.members.val
  /-- Each member has a place for its object. -/
  room : st.members.val.length = lazy.length
  last_ : st.last.1.val < os0.length → WasmActive.Holds st.members.val st.last.1.val st.last.2.val
  offers_ : List.Forall₂ (fun l (row : Slice Std.Usize) => WasmOffers.Row st.known.names (namesOf l) row.val) lazy rows
  /-- While there is a table of definitions, it has those of the recorded files. -/
  table_ : ∀ t, st.known.slots = some t → ∃ calls : List WasmReorder.Call, Each (WasmMeet.Entered (st.known.learned.duplicate_definitions = false) (alloc.vec.Vec.deref st.objects)) (fun _ => none) calls (WasmWinner.winnerOf t) ∧
    calls.map WasmReorder.plain = WasmReorder.callsOf st.symbols st.active.val (List.range upto)

/-- The names that have numbers keep them, and no definition is recorded. -/
def Grows (k k' : meet.Known) : Prop :=
  k'.slots = k.slots ∧ k'.learned.duplicate_definitions = k.learned.duplicate_definitions ∧ (Made k.names → Made k'.names ∧ ∀ i z, Spells k.names i z → Spells k'.names i z)

/-- **What a link without bitcode asks of the steps.** `ours s` says that the state `s` of the steps belongs to this link, which each step keeps true.
The types in Rust say the rest: most steps don't get what they must not change. -/
structure Native {S : Type u} {Order Done : Type} (steps : Steps S Order Done) (ours : S → Prop) : Prop where
  /-- No group is left to generated code. -/
  reject : ∀ {s os p os' s'}, ours s → steps.reject s os p = ok (s',os') → os' = os ∧ ours s'
  direct : ∀ {s st s'}, ours s → steps.direct s st = ok (.Ok none,s') → ours s'
  /-- `offers_exact` says of `offers::intern` what these are. -/
  context : ∀ {s c}, ours s → steps.context s = ok c → c.offers.val = rows ∧ WasmWinner.Native c.rules
  choose : ∀ {s k h r k' s' h'}, ours s → steps.choose s k h = ok (.Ok r,s',k',h') → Grows k k' ∧ ours s'
  /-- This is what the reader of objects makes of the member. -/
  load : ∀ {s m os on k r k' s'}, ours s → steps.load s m os on k = ok (.Ok r,s',k') →
    Grows k k' ∧ ours s' ∧ ∀ o, r = some o → Stands (member m.val) o ∧ Read (member m.val) o
  widen : ∀ {s os on k b k' s'}, ours s → steps.widen s os on k = ok (b,s',k') → Grows k k' ∧ ours s'
  /-- There is nothing to compile. -/
  generate : ∀ {s st r st' s'}, ours s → steps.generate s st = ok (.Ok r,s',st') → st' = st ∧ ours s' ∧ ∀ d, r ≠ .Done d
  order : ∀ {s st s'}, ours s → steps.order s st = ok (.Ok none,s') → ours s'
end

section
variable {has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop}
  {first member : Nat → WasmLink.ObjectFile} {eager : Nat} {lazy : List Lazy} {rows : List (Slice Std.Usize)}

/-- Names may be added. -/
theorem Kept.grow {st : state.State} {os0 file p u k h} (kept : Kept has first member eager lazy rows st os0 file p u) (grows : Grows st.known k) :
    Kept has first member eager lazy rows {st with known := k, stubs := h} os0 file p u := by
  obtain ⟨made,later⟩ := grows.2.2 kept.recorded.made
  exact ⟨kept.first_,kept.member_,kept.read_,kept.length_,kept.picked_,kept.within,⟨made,kept.recorded.sound,fun f lt => by
    obtain ⟨o,a,b,c⟩ := kept.recorded.rows f lt
    exact ⟨o,a,b,c.imp fun x e row => ⟨later _ _ row.number,row.index,row.definition,row.weak,row.grouped⟩⟩⟩,
    kept.admitted,kept.room,kept.last_,kept.offers_.imp fun _ _ r => r.later later,fun t e => by
      rw [show ({st with known := k, stubs := h} : state.State).known.learned.duplicate_definitions = _ from grows.2.1]
      exact kept.table_ t (by rw [← grows.1]; exact e)⟩

/-- Once its groups are decided on, an object is ready to be recorded. -/
theorem Kept.holds {st : state.State} {os0 file p u} (kept : Kept has first member eager lazy rows st os0 file p u) {f : Nat} {o : Object} (lt : f < p)
    (ho : st.objects.val[f]? = some o) : WasmRounds.Holds (file f) o := by
  obtain ⟨_,_,c⟩ := WasmGroups.settled kept.picked_ List.nodup_range
  have lt' := (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨o0,h,same_,marked_,there_,alone_,g,g1,_⟩ := c f f o (List.getElem?_range lt) (kept.admitted.all f lt') ho
  obtain ⟨a,b⟩ := kept.read_ f o0 h
  refine ⟨o0,a,b,same_,by rw [g1,List.length_map],fun c m q mp np => ?_,alone_,there_⟩
  refine marked_.grouped {c with discarded := g c.«name»} (by rw [g1]; exact List.mem_map_of_mem m) q ?_ np
  rw [same_.members]; exact mp

/-- The new objects get their COMDAT groups decided on. -/
theorem Kept.select {st st' : state.State} {os0 file} (sets : Sets has) (kept : Kept has first member eager lazy rows st os0 file st.processed.val st.processed.val)
    (run : state.State.select st = ok st') : Kept has first member eager lazy rows st' os0 file os0.length st.processed.val ∧ st'.processed = st.processed := by
  unfold state.State.select at run
  obtain ⟨⟨s,back⟩,cut,run⟩ := bind_ok.mp run
  obtain ⟨s1,cut1,run⟩ := bind_ok.mp run
  obtain ⟨⟨s2,hs⟩,select_,run⟩ := bind_ok.mp run
  cases same run
  have le := kept.within
  have size := kept.admitted.size
  have long := kept.length_
  -- The part from `processed` on.
  have cut : s.val = st.objects.val.drop st.processed.val ∧ ∀ z, (back z).val = st.objects.val.setSlice! st.processed.val z.val := by
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at cut
    obtain ⟨⟨a,b⟩,cut,rest⟩ := bind_ok.mp cut
    rcases tested cut with ⟨_,cut⟩ | ⟨_,cut⟩
    · have := same cut
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      have := same rest
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      exact ⟨by simp [alloc.vec.Vec.val],fun z => by simp [alloc.vec.Vec.val]⟩
    · cases failed cut
  have cut1 : s1.val = st.active.val.drop st.processed.val := by
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut1
    rcases tested cut1 with ⟨_,cut1⟩ | ⟨_,cut1⟩
    · rw [← same cut1]; simp [alloc.vec.Vec.val]
    · cases failed cut1
  have old := (WasmGroups.settled kept.picked_ List.nodup_range).2.1
  have fresh : ∀ (f : Nat), st.processed.val ≤ f → st.objects.val[f]? = os0[f]? := fun f h => old f (.inl (by simpa using h))
  have each := WasmGroups.objects_exact sets select_ (by rw [cut.1,cut1,List.length_drop,List.length_drop,size]) (fun o m => by
    rw [cut.1] at m
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
    rw [List.getElem?_drop,fresh _ (Nat.le_add_right ..)] at hi
    exact (kept.read_ _ o hi).1.tidy)
  have size2 : s2.val.length = s.val.length := (WasmGroups.settled each List.nodup_range).1
  have made : (back s2).val = st.objects.val.take st.processed.val ++ s2.val := by
    rw [cut.2]
    have : s2.val.length = st.objects.val.length - st.processed.val := by rw [size2,cut.1,List.length_drop]
    refine List.ext_getElem? fun i => ?_
    simp only [List.setSlice!]
    grind
  have long2 : (st.objects.val.take st.processed.val).length = st.processed.val := by rw [List.length_take]; omega
  have front : ∀ f < st.processed.val, (back s2).val[f]? = st.objects.val[f]? := fun f lt => by
    rw [made,List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
  have total : (back s2).val.length = st.objects.val.length := by
    rw [made,List.length_append,long2,size2,cut.1,List.length_drop]; omega
  refine ⟨⟨kept.first_,kept.member_,kept.read_,total.trans long,?_,Nat.le_refl _,kept.recorded.onward front,?_,kept.room,kept.last_,kept.offers_,fun t e => ?_⟩,rfl⟩
  · rw [cut1,cut.1] at each
    have moved := behind (pre := st.objects.val.take st.processed.val) (active := st.active.val) (by rw [long2]; exact each)
    rw [long2,List.take_append_drop,← made] at moved
    have := Each.append kept.picked_ moved
    rw [List.length_drop,← List.range_add,show st.processed.val + (st.objects.val.length - st.processed.val) = os0.length by omega] at this
    exact this
  · obtain ⟨a,b,c,d,e,g⟩ := kept.admitted
    show WasmAdmitted.Admitted _ eager (back s2).val st.active.val st.members.val
    refine ⟨by omega,by omega,fun f h => c f (by omega),fun m f h => ?_,e,fun f a h => g f a (by omega)⟩
    obtain ⟨a,o,b,_⟩ := d m f h
    have lt := (List.getElem?_eq_some_iff.mp b).1
    exact ⟨a,_,List.getElem?_eq_getElem (by omega),trivial⟩
  · obtain ⟨calls,a,b⟩ := kept.table_ t e
    exact ⟨calls,ahead a (in_range b) (fun f lt => by rw [deref_val,deref_val]; exact front f lt),b⟩

theorem asserted {b : Prop} [Decidable b] {α : Type} {k : Unit → Result α} {r} (h : (massert b >>= k) = ok r) : b ∧ k () = ok r := by
  obtain ⟨_,a,h⟩ := bind_ok.mp h
  unfold massert at a
  rcases tested a with ⟨c,_⟩ | ⟨_,a⟩
  · exact ⟨c,h⟩
  · cases failed a

theorem minus {a b c : Std.Usize} (h : a - b = ok c ∨ lift (Std.Usize.wrapping_sub a b) = ok c) (le : b.val ≤ a.val) : c.val = a.val - b.val := by
  rcases h with h | h
  · have := UScalar.sub_equiv a b
    rw [h] at this
    simp at this
    omega
  · rw [← same h]
    have a_ : a.val < UScalar.size .Usize := by simp only [UScalar.size]; exact a.hBounds
    simp only [Std.Usize.wrapping_sub_val_eq]
    rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem plus {a b : Std.Usize} (h : a + 1#usize = ok b ∨ lift (Std.Usize.wrapping_add a 1#usize) = ok b) {m : Std.Usize} (lt : a.val < m.val) : b.val = a.val + 1 := by
  rcases h with h | h
  · simpa using ParseRun.plus h
  · simpa using wrapped h (m := m) (by simpa using lt)

/-- **One more object is recorded.** If Bald takes the numbers that the object's archive member offered, they are those of its definitions. -/
theorem Kept.one {st st' : state.State} {os0 file} {i : Std.Usize} {c : state.Context} (kept : Kept has first member eager lazy rows st os0 file os0.length i.val)
    (lt : i.val < os0.length) (rows_ : c.offers.val = rows) (native : WasmWinner.Native c.rules)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (namesOf l)
      (((WasmReplay.seenOf (member m)).filter WasmReplay.isDefinition).map (·.name)))
    (run : state.State.record_object st i c = ok (.Ok (),st')) :
    Kept has first member eager lazy rows st' os0 file os0.length (i.val+1) ∧ st'.objects = st.objects := by
  unfold state.State.record_object at run
  obtain ⟨o,ho,run⟩ := bind_ok.mp run
  have ho := WasmWinner.index_vec ho
  obtain ⟨⟨hm,w⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨provided,offered,run⟩ := bind_ok.mp run
  obtain ⟨most,most_,run⟩ := bind_ok.mp run
  obtain ⟨some_,run⟩ := asserted run
  obtain ⟨s1,all_,run⟩ := bind_ok.mp run
  cases same all_
  obtain ⟨left_v,minus_,run⟩ := bind_ok.mp run
  obtain ⟨room,run⟩ := asserted run
  obtain ⟨⟨r,k,s2⟩,record_,run⟩ := bind_ok.mp run
  obtain ⟨cf,branch_,run⟩ := bind_ok.mp run
  rcases branched.mp branch_ with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · obtain ⟨_,bad,run⟩ := bind_ok.mp run
    have := same run
    simp only [Prod.mk.injEq] at this
    rw [this.1] at bad
    exact (residual bad).elim
  obtain ⟨count,count_,run⟩ := bind_ok.mp run
  cases same count_
  obtain ⟨few,run⟩ := asserted run
  have := same run
  simp only [Prod.mk.injEq,true_and] at this
  subst this
  have most_ : most.val = 2^32-1 := by
    unfold state.MOST at most_
    rw [← same most_,ParseRun.widened]; rfl
  have holds := kept.holds lt ho
  have file_ : ∀ ids, provided = some ids → o.comdats.val = [] ∧
      List.Forall₂ (fun z (j : Std.Usize) => Spells st.known.names j.val z) (WasmMeet.definedFrom o 0) ids.val := by
    rintro ids rfl
    unfold state.State.offered at offered
    obtain ⟨exact_,test,offered⟩ := bind_ok.mp offered
    rcases tested offered with ⟨yes,offered⟩ | ⟨_,offered⟩
    swap
    · cases same offered
    rcases tested test with ⟨here,test⟩ | ⟨_,test⟩
    swap
    · rw [← same test] at yes; cases yes
    rcases tested test with ⟨_,test⟩ | ⟨_,test⟩
    swap
    · rw [← same test] at yes; cases yes
    obtain ⟨o',ho',test⟩ := bind_ok.mp test
    have ho' := WasmWinner.index_vec ho'
    rw [ho] at ho'; cases ho'
    have empty_ : o.comdats.val = [] := by
      rw [yes] at test
      simpa [alloc.vec.Vec.is_empty] using same test
    obtain ⟨ids',at_,offered⟩ := bind_ok.mp offered
    cases same offered
    have at_ := WasmWinner.index_slice at_
    rw [rows_] at at_
    have mine := kept.last_ (by rw [here]; exact lt)
    rw [here] at mine
    have lt' := (List.getElem?_eq_some_iff.mp at_).1
    have lt2 : st.last.2.val < lazy.length := by rw [kept.offers_.length_eq]; exact lt'
    have row := (List.forall₂_iff_get.mp kept.offers_).2 _ lt2 lt'
    simp only [List.get_eq_getElem] at row
    rw [(List.getElem?_eq_some_iff.mp at_).2] at row
    have names := scanned _ _ (List.getElem?_eq_getElem lt2)
    rw [← kept.member_ _ _ mine] at names
    exact ⟨empty_,WasmRounds.offered_right holds row names⟩
  have left_ := minus (by first | exact .inl minus_ | exact .inr minus_) (by simpa using some_)
  have space : st.symbols.symbols.val.length + o.symbols.val.length < 2^32 := by
    have a : o.symbols.val.length ≤ most.val := by simpa using some_
    have b : st.symbols.symbols.val.length ≤ left_v.val := by simpa [deref_val] using room
    simp at left_ a
    omega
  have before : Recorded file st.known.names st.symbols (alloc.vec.Vec.deref st.objects).val i.val := by rw [deref_val]; exact kept.recorded
  obtain ⟨recorded,later,others,table⟩ := WasmRounds.Recorded.next (m := {st.known with waiting_stubs := w}) before (run := record_)
    (ho := by rw [← deref_val] at ho; exact ho) holds space (by
      have : k.names.values.val.length ≤ most.val := by simpa using few
      omega) native file_
  simp only [deref_val] at recorded
  refine ⟨⟨kept.first_,kept.member_,kept.read_,kept.length_,kept.picked_,kept.within,recorded,kept.admitted,kept.room,kept.last_,
    kept.offers_.imp fun _ _ r => r.later later,fun w' e => ?_⟩,rfl⟩
  obtain ⟨w,e1,more,a,less,b⟩ := table w' e
  obtain ⟨calls,a',b'⟩ := kept.table_ w e1
  refine ⟨calls ++ more,Each.append (WasmMeet.Each.imp (fun _ _ _ h => ⟨h.1,fun c => h.2 (less c)⟩) a') a,?_⟩
  have on := kept.admitted.all i.val (by rw [kept.length_]; exact lt)
  rw [List.map_append,b,b']
  show _ = WasmReorder.callsOf s2 st.active.val _
  rw [calls_next on,calls_same (fun f lt => others f (Nat.ne_of_lt lt)) (fun _ _ => rfl)]

/-- **All new objects are recorded.** -/
theorem Kept.record {st st' : state.State} {os0 file} {c : state.Context} (kept : Kept has first member eager lazy rows st os0 file os0.length st.processed.val)
    (rows_ : c.offers.val = rows) (native : WasmWinner.Native c.rules)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (namesOf l)
      (((WasmReplay.seenOf (member m)).filter WasmReplay.isDefinition).map (·.name)))
    (upto : st.processed.val ≤ os0.length)
    (run : state.State.record st c = ok (.Ok (),st')) :
    Kept has first member eager lazy rows st' os0 file os0.length os0.length ∧ st'.processed.val = os0.length := by
  unfold state.State.record state.State.record_loop at run
  refine PartialLoop.returns (inv := fun x : state.State × Std.Usize => x.2.val ≤ os0.length ∧ Kept has first member eager lazy rows x.1 os0 file os0.length x.2.val)
    (post := fun r => r.1 = .Ok () → Kept has first member eager lazy rows r.2 os0 file os0.length os0.length ∧ r.2.processed.val = os0.length) ?_
    ⟨upto,kept⟩ run rfl
  rintro ⟨s,i⟩ r ⟨le,kept⟩ one
  simp only at le kept one
  unfold state.State.record_loop.body at one
  have long := kept.length_
  rcases tested one with ⟨lt,one⟩ | ⟨full,one⟩
  · have lt : i.val < os0.length := by rw [← long]; simpa using lt
    obtain ⟨on,on_,one⟩ := bind_ok.mp one
    have on_ := WasmWinner.index_vec on_
    rw [kept.admitted.all i.val (by omega)] at on_
    cases on_
    simp only [ite_true] at one
    obtain ⟨⟨r1,s1⟩,run1,one⟩ := bind_ok.mp one
    obtain ⟨cf,branch_,one⟩ := bind_ok.mp one
    rcases branched.mp branch_ with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · obtain ⟨j,next,one⟩ := bind_ok.mp one
      cases same one
      have next := plus (by first | exact .inl next | exact .inr next) (m := alloc.vec.Vec.len s.objects) (by simp; omega)
      obtain ⟨a,_⟩ := kept.one lt (by exact rows_) (by exact native) scanned run1
      exact ⟨by simp only; omega,by simp only [next]; exact a⟩
    · obtain ⟨_,bad,one⟩ := bind_ok.mp one
      cases same one
      rintro rfl
      exact (residual bad).elim
  · cases same one
    have : i.val = os0.length := by
      have : ¬i.val < s.objects.val.length := by simpa using full
      omega
    intro _
    rw [this] at kept
    exact ⟨⟨kept.first_,kept.member_,kept.read_,kept.length_,kept.picked_,kept.within,kept.recorded,kept.admitted,kept.room,kept.last_,kept.offers_,kept.table_⟩,this⟩

/-- **The object of an archive member comes last.** -/
theorem Kept.load {st st' : state.State} {os0 file} {m : Std.Usize} {o : Object} (kept : Kept has first member eager lazy rows st os0 file os0.length os0.length)
    (stands : Stands (member m.val) o) (read : Read (member m.val) o) (run : state.State.load st m o = ok st') :
    ∃ file', Kept has first member eager lazy rows st' (os0 ++ [o]) file' os0.length os0.length ∧ st'.processed = st.processed := by
  unfold state.State.load at run
  obtain ⟨old,at_,run⟩ := bind_ok.mp run
  have at_ := WasmWinner.index_vec at_
  obtain ⟨free,run⟩ := asserted run
  obtain ⟨⟨s,back⟩,view,run⟩ := bind_ok.mp run
  have := same view
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨v,v1,s1⟩,admit_,run⟩ := bind_ok.mp run
  cases same run
  have free : st.members.val[m.val]? = some none := by
    cases old with
    | none => exact at_
    | some _ => simp [core.option.Option.is_none] at free
  obtain ⟨admitted,objects_,active_,holds⟩ := WasmAdmitted.admit_exact admit_ kept.admitted free trivial
  have long := kept.length_
  have size := kept.admitted.size
  have early := kept.admitted.eager_
  let file' : Nat → WasmLink.ObjectFile := fun f => if f = os0.length then member m.val else file f
  have same_ : ∀ {f}, f < os0.length → file' f = file f := fun h => ite_eq_right (Nat.ne_of_lt h)
  refine ⟨file',⟨fun f lt => ?_,fun m' f h => ?_,fun f o' h => ?_,?_,?_,?_,?_,admitted,(WasmAdmitted.admit_length admit_).trans kept.room,fun _ => ?_,kept.offers_,fun t e => ?_⟩,rfl⟩
  · rw [same_ (by omega)]; exact kept.first_ f lt
  · have h := (holds f m').mp h
    split at h
    · rename_i e; rw [h,e]
      exact ite_eq_left long
    · obtain ⟨_,_,b,_⟩ := kept.admitted.member m' f h
      rw [same_ (by rw [← long]; exact (List.getElem?_eq_some_iff.mp b).1)]
      exact kept.member_ m' f h
  · by_cases e : f < os0.length
    · rw [List.getElem?_append_left e] at h
      rw [same_ e]; exact kept.read_ f o' h
    · have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [List.length_append,List.length_singleton] at lt
      have e : f = os0.length := by omega
      subst e
      rw [List.getElem?_concat_length] at h
      cases h
      rw [show file' os0.length = member m.val from ite_eq_left rfl]
      exact ⟨stands,read⟩
  · show v.val.length = _
    rw [objects_,List.length_append,List.length_append,long]
  · show Each (Next v1.val) _ _ (v.val,_)
    rw [objects_,active_]
    exact before kept.picked_ (fun i mi => by rw [size,long]; simpa using mi) (by rw [size,long])
  · rw [List.length_append]; exact Nat.le_add_right ..
  · show Recorded file' _ _ v.val _
    obtain ⟨a,b,c⟩ := kept.recorded
    refine ⟨a,b,fun f lt => ?_⟩
    obtain ⟨o',h1,h2,h3⟩ := c f lt
    rw [objects_,List.getElem?_append_left (by omega),same_ lt]
    exact ⟨o',h1,h2,h3⟩
  · show WasmActive.Holds s1.val (alloc.vec.Vec.len st.objects).val m.val
    rw [holds,ite_eq_left rfl]
    simp
  · obtain ⟨calls,a,b⟩ := kept.table_ t e
    refine ⟨calls,ahead a (in_range b) (fun f lt => by rw [deref_val,deref_val]; show v.val[f]? = _; rw [objects_,List.getElem?_append_left (by omega)]),?_⟩
    show _ = WasmReorder.callsOf st.symbols v1.val _
    rw [b,active_]
    exact (calls_same (fun _ _ => rfl) fun f lt => List.getElem?_append_left (by omega)).symm

/-- **When the rounds end,** all objects of the command and of the archive members that were loaded are known, in the order in which they came:
either no member could matter, or the order of the inputs asks for no other member, and what the last step gets is recorded. -/
def Ended {S : Type u} {Order Done : Type} (steps : Steps S Order Done) (done : Done) (s' : S) (st' : state.State) : Prop :=
  ∃ (st : state.State) (os0 : List Object) (file : Nat → WasmLink.ObjectFile) (s1 s2 : S),
    Kept has first member eager lazy rows st os0 file os0.length st.processed.val ∧
    (steps.direct s1 st = ok (.Ok (some done),s') ∧ st' = st ∨
     st.processed.val = os0.length ∧ ∃ order, steps.order s1 st = ok (.Ok (some order),s2) ∧ steps.finish s2 st order = ok (.Ok done,s',st'))

/-- An error ends the rounds without a result. -/
theorem stopped {β ε : Type} {γ δ : Type u} {e : ε} {y : δ} {r : ControlFlow γ (core.result.Result β ε × δ)} {inst : core.convert.From ε ε}
    (h : (do let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst (.Err e); ok (done (r,y))) = ok r) :
    ∃ x, r = .done x ∧ ∀ d, x.1 ≠ .Ok d := by
  obtain ⟨_,bad,h⟩ := onward h
  cases alike h
  refine ⟨_,rfl,?_⟩
  rintro d rfl
  exact (residual bad).elim

/-- **Whatever the steps choose, the rounds load, decide on groups and record in turn.** -/
theorem rounds_right {S : Type u} {Order Done : Type} {steps : Steps S Order Done} (sets : Sets has) {ours : S → Prop} (native : Native member rows steps ours)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (namesOf l)
      (((WasmReplay.seenOf (member m)).filter WasmReplay.isDefinition).map (·.name)))
    {s s' : S} {st st' : state.State} {done : Done} {os0 file} (kept : Kept has first member eager lazy rows st os0 file st.processed.val st.processed.val)
    (mine : ours s) (run : rounds steps s st = ok (core.result.Result.Ok done,s',st')) : Ended (has := has) (first := first) (member := member) (eager := eager) (lazy := lazy) (rows := rows) steps done s' st' := by
  unfold rounds rounds_loop at run
  refine PartialLoop.returns_any (inv := fun x : S × state.State => ours x.1 ∧ ∃ os0 file, Kept has first member eager lazy rows x.2 os0 file x.2.processed.val x.2.processed.val)
    (post := fun r : core.result.Result Done anyhow.Error × S × state.State => ∀ done : Done, r.1 = core.result.Result.Ok done → Ended (has := has) (first := first) (member := member) (eager := eager) (lazy := lazy) (rows := rows) steps done r.2.1 r.2.2) ?_
    ⟨mine,os0,file,kept⟩ run done rfl
  rintro ⟨s,st⟩ r ⟨mine,os0,file,kept⟩ one
  simp only at mine kept one
  unfold rounds_loop.body at one
  obtain ⟨⟨os,back⟩,view,one⟩ := onward one
  have := alike view
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨s1,os1⟩,reject_,one⟩ := onward one
  obtain ⟨rfl,mine⟩ := native.reject mine reject_
  obtain ⟨st2,select_,one⟩ := onward one
  obtain ⟨kept2,processed_⟩ := Kept.select sets kept select_
  rw [← processed_] at kept2
  obtain ⟨⟨r1,s2⟩,direct_,one⟩ := onward one
  obtain ⟨cf,branch_,one⟩ := onward one
  rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · obtain ⟨_,rfl,no⟩ := stopped one; exact fun d e => absurd e (no d)
  cases v with
  | some d =>
    cases alike one
    rintro done ⟨⟩
    exact ⟨st2,os0,file,s1,s1,kept2,.inl ⟨direct_,rfl⟩⟩
  | none =>
  have mine := native.direct mine direct_
  obtain ⟨c,context_,one⟩ := onward one
  obtain ⟨⟨r2,st3⟩,record_,one⟩ := onward one
  obtain ⟨cf,branch_,one⟩ := onward one
  rcases branched.mp branch_ with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · obtain ⟨_,rfl,no⟩ := stopped one; exact fun d e => absurd e (no d)
  obtain ⟨kept3,all_⟩ := kept2.record (native.context mine context_).1 (native.context mine context_).2 scanned (by rw [processed_]; exact kept.within) record_
  obtain ⟨⟨r3,s3,k,h⟩,choose_,one⟩ := onward one
  obtain ⟨cf,branch_,one⟩ := onward one
  rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · obtain ⟨_,rfl,no⟩ := stopped one; exact fun d e => absurd e (no d)
  obtain ⟨grows,mine⟩ := native.choose mine choose_
  have kept4 := kept3.grow (h := h) grows
  cases v with
  | some m =>
    obtain ⟨⟨r4,s4,k1⟩,load_,one⟩ := onward one
    obtain ⟨cf,branch_,one⟩ := onward one
    rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    swap
    · obtain ⟨_,rfl,no⟩ := stopped one; exact fun d e => absurd e (no d)
    obtain ⟨grows,mine,object_⟩ := native.load mine load_
    have kept5 := kept4.grow (h := h) grows
    cases v with
    | none =>
      cases alike one
      exact ⟨mine,os0,file,by simp only [all_]; exact kept5⟩
    | some o =>
      obtain ⟨st5,place_,one⟩ := onward one
      cases alike one
      obtain ⟨a,b⟩ := object_ o rfl
      obtain ⟨file',kept6,e⟩ := kept5.load a b place_
      have e : st5.processed.val = os0.length := by rw [e]; exact all_
      exact ⟨mine,_,file',by simp only [e]; exact kept6⟩
  | none =>
    obtain ⟨⟨b,s4,k1⟩,widen_,one⟩ := onward one
    obtain ⟨grows,mine⟩ := native.widen mine widen_
    have kept5 := kept4.grow (h := h) grows
    rcases tested_ one with ⟨_,one⟩ | ⟨_,one⟩
    · cases alike one
      exact ⟨mine,os0,file,by simp only [all_]; exact kept5⟩
    obtain ⟨⟨r4,s5,st4⟩,generate_,one⟩ := onward one
    obtain ⟨cf,branch_,one⟩ := onward one
    rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    swap
    · obtain ⟨_,rfl,no⟩ := stopped one; exact fun d e => absurd e (no d)
    obtain ⟨rfl,mine,no⟩ := native.generate mine generate_
    cases v with
    | Done d => exact absurd rfl (no d)
    | Again =>
      cases alike one
      exact ⟨mine,os0,file,by simp only [all_]; exact kept5⟩
    | Nothing =>
      obtain ⟨⟨r5,s6⟩,order_,one⟩ := onward one
      obtain ⟨cf,branch_,one⟩ := onward one
      rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      swap
      · obtain ⟨_,rfl,no⟩ := stopped one; exact fun d e => absurd e (no d)
      cases v with
      | none =>
        cases alike one
        exact ⟨native.order mine order_,os0,file,by simp only [all_]; exact kept5⟩
      | some order =>
        obtain ⟨⟨r6,s7,st5⟩,finish_,one⟩ := onward one
        cases alike one
        rintro done rfl
        refine ⟨_,os0,file,s5,s6,?_,.inr ⟨?_,order,order_,finish_⟩⟩
        · simp only [all_]; exact kept5
        · exact all_

/-- **At first** all objects are new, and no archive member is loaded. -/
theorem started {objects : alloc.vec.Vec Object} {members : Std.Usize} {known : meet.Known} {stubs} {st : state.State}
    (run : state.State.new objects members known stubs = ok st) (fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z)
    (eager_ : objects.val.length = eager) (room : members.val = lazy.length) (read_ : ∀ (f : Nat) o, objects.val[f]? = some o → Stands (first f) o ∧ Read (first f) o) (made : Made known.names) (table_ : ∀ t, known.slots = some t → t.val = [])
    (offers_ : List.Forall₂ (fun l (row : Slice Std.Usize) => WasmOffers.Row known.names (namesOf l) row.val) lazy rows) :
    Kept has first member eager lazy rows st objects.val first st.processed.val st.processed.val := by
  unfold state.State.new at run
  obtain ⟨v,ons,run⟩ := bind_ok.mp run
  obtain ⟨v1,nones,run⟩ := bind_ok.mp run
  obtain ⟨sy,empty_,run⟩ := bind_ok.mp run
  obtain ⟨hs,set_,run⟩ := bind_ok.mp run
  cases same run
  obtain ⟨_,a,ons_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool true (alloc.vec.Vec.len objects) rfl)
  rw [ons] at a; cases same a
  obtain ⟨_,a,nones_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption core.clone.CloneUsize) none members (by rfl))
  rw [nones] at a; cases same a
  have empty_ : sy = ⟨.new _,.new _⟩ := by
    simp only [bald_wasm_load_symbols.Symbols.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default] at empty_
    exact (same (by simpa using empty_)).symm
  subst empty_
  have nobody : has hs = fun _ => False := funext fun z => eq_false (fresh hs z set_)
  subst eager_
  have admitted : WasmAdmitted.Admitted (fun _ _ => True) objects.val.length objects.val v.val v1.val := WasmAdmitted.start (by rw [ons_]; simp)
    (fun f lt => by rw [ons_,List.getElem?_replicate]; simp [lt]) (fun m h => by rw [nones_] at h; exact List.eq_of_mem_replicate h)
  refine ⟨fun _ _ => rfl,fun m f ⟨s,h,_⟩ => ?_,read_,rfl,?_,Nat.zero_le _,WasmRounds.Recorded.start made,admitted,by rw [nones_,List.length_replicate]; exact room,fun h => ?_,offers_,fun t e => ⟨[],?_,rfl⟩⟩
  · rw [nones_] at h
    cases List.eq_of_mem_replicate (List.mem_of_getElem? h)
  · show Each _ _ (List.range 0) (objects.val,has hs)
    rw [nobody]; exact .nil
  · exact absurd h (by have := objects.property; simp)
  · have : WasmWinner.winnerOf t = fun _ => none := by funext i; simp [WasmWinner.winnerOf,table_ t e]
    rw [this]; exact .nil

/-- What the proof of the order asks of COMDAT groups, once all are decided on. -/
theorem Kept.settled {st : state.State} {os0 file u} (kept : Kept has first member eager lazy rows st os0 file os0.length u) :
    WasmGroups.Settled st.active.val os0 st.objects.val (List.range os0.length) := by
  obtain ⟨a,_,c⟩ := WasmGroups.settled kept.picked_ List.nodup_range
  exact ⟨a,fun hj on ho => by simpa only [false_or] using c _ _ _ hj on ho⟩

/-- The rounds end with such a state (`rounds_right`), in the terms of the replay. -/
theorem Kept.named {g : WasmReplay.Setting} {st : state.State} {os0 file} (kept : Kept has first g.member g.w.eager lazy rows st os0 file os0.length os0.length)
    (handed : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows) (first_ : ∀ f < g.w.eager, g.file f = first f) :
    Kept has first g.member g.w.eager lazy rows st os0 g.file os0.length os0.length := by
  have same_ : ∀ f < os0.length, g.file f = file f := by
    intro f lt
    by_cases e : f < g.w.eager
    · rw [first_ f e,kept.first_ f e]
    · obtain ⟨m,h⟩ := kept.admitted.covers f (Nat.le_of_not_lt e) (by rw [kept.length_]; exact lt)
      rw [kept.member_ m f h]
      refine handed.file_ m f ?_
      obtain ⟨s,a,b⟩ := h
      rw [handed.member_,a]
      simp [b]
  have early := kept.admitted.eager_
  refine ⟨first_,fun m f h => ?_,fun f o h => ?_,kept.length_,kept.picked_,kept.within,⟨kept.recorded.made,kept.recorded.sound,fun f lt => ?_⟩,kept.admitted,kept.room,kept.last_,kept.offers_,kept.table_⟩
  · obtain ⟨_,_,b,_⟩ := kept.admitted.member m f h
    rw [same_ f (by rw [← kept.length_]; exact (List.getElem?_eq_some_iff.mp b).1)]
    exact kept.member_ m f h
  · rw [same_ f (List.getElem?_eq_some_iff.mp h).1]
    exact kept.read_ f o h
  · rw [same_ f lt]
    exact kept.recorded.rows f lt

/-- **So what the rounds hand to the replay is what the proof of the order asks for.** -/
theorem Kept.replays {g : WasmReplay.Setting} {st : state.State} {os0 file} (kept : Kept has first g.member g.w.eager lazy rows st os0 file os0.length os0.length)
    (handed : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows) (first_ : ∀ f < g.w.eager, g.file f = first f)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (namesOf l)
      (((WasmReplay.seenOf (g.member m)).filter WasmReplay.isDefinition).map (·.name)))
    (once : ∀ f, f < g.w.objects → ((WasmReplay.seenOf (g.file f)).filter WasmReplay.isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < g.w.objects → f < g.w.objects → e ≠ f → WasmReplay.Agree (g.file e) (g.file f))
    (apart : ∀ m m', g.place m = g.place m' → m = m') : g.Good := by
  have kept := kept.named handed first_
  have recorded := kept.recorded
  rw [← kept.length_] at recorded
  exact WasmRounds.good handed recorded kept.admitted kept.offers_ scanned once agree apart

#print axioms started
#print axioms Kept.named
#print axioms Kept.settled
#print axioms Kept.replays
#print axioms Kept.select
#print axioms Kept.record
#print axioms Kept.load
#print axioms rounds_right
end
end WasmSteps
