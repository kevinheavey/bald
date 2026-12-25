import ResolveExtractWorklist
import DynRestart

/-! When a selection of archive members stops early, and when it is given up for one in the final order. The decisions are those
of `DynRestart`, whose theorems show that the final selection does not depend on the ones that were given up. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic.Restart (Watch Pick Event Source.early signal apply)
open std.collections.hash.map
namespace LldWatch
open Relr.Dynamic.Restart
open bald_resolve_extract_worklist bald_resolve_extract_worklist.bald_resolve_extract_chosen
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Name := bald_resolve_lazy_table.EntryRef

/-- What the watch knows: the last member that was loaded, the first one for each name that several define, and a conflict. -/
def table (entries : List (Std.Usize × Std.Usize)) (key : Nat) : Option Nat := (entries.find? (·.1.val == key)).map (·.2.val)
def watch (c : Chosen) : Watch := ⟨c.last_lld_load.map (·.val),table c.lld_picks.entries,c.lld_conflict.1⟩

private theorem found (es : List (Std.Usize × Std.Usize)) (k : Std.Usize) :
    ((es.find? fun e => decide (k = e.1)).map Prod.snd).map (·.val) = table es k.val := by
  have : (fun e : Std.Usize × Std.Usize => decide (k = e.1)) = fun e => e.1.val == k.val := by
    funext e
    by_cases h : k = e.1
    · simp [h]
    · have : e.1.val ≠ k.val := fun v => h (UScalar.eq_of_val_eq v.symm)
      simp [h,this]
  rw [this,Option.map_map]
  rfl

private theorem beyond (es : List (Std.Usize × Std.Usize)) {n : Nat} (big : ¬ n ≤ Std.Usize.max) : table es n = none := by
  have : es.find? (·.1.val == n) = none := List.find?_eq_none.mpr fun e _ => by
    have := e.1.hBounds
    simp only [beq_iff_eq]
    intro h
    exact big (by scalar_tac)
  simp [table,this]

/-- What `entry` and `or_insert` leave: the member that was there, or else the new one. -/
private theorem kept {es new : List (Std.Usize × Std.Usize)} {key member : Std.Usize}
    (after : ∀ k, (new.find? fun e => decide (k = e.1)).map Prod.snd =
      if k = key then some (((es.find? fun e => decide (key = e.1)).map Prod.snd).getD member)
      else (es.find? fun e => decide (k = e.1)).map Prod.snd) :
    table new = fun k => if key.val == k then (table es k).orElse (fun _ => some member.val) else table es k := by
  funext n
  by_cases big : n ≤ Std.Usize.max
  · obtain ⟨k,rfl⟩ : ∃ k : Std.Usize, k.val = n := ⟨Std.Usize.ofNatCore n (by scalar_tac),by simp⟩
    rw [← found new,after k]
    by_cases h : k = key
    · subst h
      rw [← found es]
      cases (es.find? fun e => decide (k = e.1)).map Prod.snd <;> simp
    · have : key.val ≠ k.val := fun v => h (UScalar.eq_of_val_eq v.symm)
      simp [h,this,found es k]
  · have : key.val ≠ n := fun h => big (h ▸ by scalar_tac)
    simp [beyond _ big,this]

theorem scans_exact {F G : Type} (f : core.ops.function.FnOnce F Unit Bool) (g : core.ops.function.FnOnce G Unit Bool)
    (k : restarts.Known) (script : F) (large : G) {s l : Bool} (hs : f.call_once script () = ok s) (hl : g.call_once large () = ok l) :
    restarts.Known.scans_first f g k script large =
      ok (Source.direct k.lld k.groups k.loads s false false false k.forced k.partitioned l) := by
  unfold restarts.Known.scans_first Source.direct
  cases k.lld <;> cases k.groups <;> cases k.loads <;> cases s <;> cases k.forced <;> cases k.partitioned <;> simp [hs,hl]

theorem compact_exact (k : restarts.Known) (globs host report conditional : Bool) :
    k.compact (Source.compact globs host k.lld report) conditional =
      ok (Source.small (Source.compact globs host k.lld report) k.partitioned k.forced conditional k.loads) := by
  unfold restarts.Known.compact Source.small
  cases Source.compact globs host k.lld report <;> cases k.partitioned <;> cases k.forced <;> cases conditional <;> simp

theorem stops_exact {F : Type} (f : core.ops.function.FnOnce F Unit Bool) (host : F) (globs lld report : Bool) {h : Bool}
    (run : f.call_once host () = ok h) : restarts.stops_early f globs host (lld && report) = ok (Source.compact globs h lld report) := by
  unfold restarts.stops_early Source.compact
  cases globs <;> cases h <;> simp [run]

/-- The mode of `DynRestart` for the order that a selection follows. -/
def mode : DrainOrder → Mode
  | .Speculative => .speculative
  | .Scan _ => .scan
  | .LldDepthFirst => .depth
  | .LldWatched => .watched

/-- **The first selection that does not follow GNU ld's scan** has the order of the model, and stops at a conflict where the
model does. The rest of it is as in every new selection. -/
theorem initial_exact (lld compact : Bool) {c : Chosen} (new : Chosen.Insts.CoreDefaultDefault.default = ok c) :
    ∃ order, initial_choice lld compact = ok { c with order := order, restart_on_conflict := permitted (mode order) compact } ∧
      mode order = choice lld false compact := by
  unfold initial_choice
  cases lld <;> cases compact <;> simp [new,mode,choice,permitted,Source.depth,Source.permission]

/-- A name and what the table of archives says about it. -/
structure Known (lazy : bald_resolve_lazy_table.LazyTable) (entry : Name) (key : Std.Usize) (several defined : Bool) : Prop where
  key : bald_resolve_lazy_table.EntryRef.key entry = ok key
  several : ∃ multi dup, bald_resolve_lazy_table.EntryRef.multi entry = ok multi ∧
    bald_resolve_lazy_table.EntryRef.dup entry = ok dup ∧ several = (multi || dup)
  defined : ∃ d, bald_resolve_lazy_table.EntryRef.definition_state entry lazy = ok d ∧ (defined = true ↔ d ≠ .None)

private theorem differs {d : bald_resolve_lazy_table.Definition} {defined : Bool} (h : defined = true ↔ d ≠ .None) :
    core.cmp.PartialEq.ne.trait_default bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition d .None = ok defined := by
  have : core.cmp.PartialEq.ne.trait_default bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition d .None =
      ok (match d with | .None => false | _ => true) := by
    cases d <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition,
      bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition.eq] <;> decide
  rw [this]
  cases d
  · cases defined
    · rfl
    · exact (h.mp rfl rfl).elim
  all_goals exact congrArg ok (h.mpr (by simp)).symm

/-- **A pick changes the watch as in `DynRestart`**: a member loaded out of order, a name that was defined meanwhile, and a name
that another member was loaded for are conflicts. -/
theorem pick_exact (c : Chosen) (lazy : bald_resolve_lazy_table.LazyTable) (entry : bald_resolve_extract_queue.QueueEntry)
    (member key : Std.Usize) {several defined : Bool} (known : Known lazy entry.entry key several defined) (watched : c.order = .LldWatched) :
    ∃ ps cell, Chosen.note_lld_pick c lazy entry member =
        ok { c with lld_picks := ps, lld_conflict := cell, last_lld_load := some member } ∧
      watch { c with lld_picks := ps, lld_conflict := cell, last_lld_load := some member } =
        apply (watch c) (.pick ⟨key.val,member.val,entry.after_provider,entry.upgrade_common,
          decide (key ∈ c.lld_shadowed.keys),several,defined⟩) := by
  obtain ⟨keyed,⟨multi,dup,hm,hd,sv⟩,d,hs,dv⟩ := known
  obtain ⟨e,put,entered,inserted,after⟩ := HashMap.entry_or_insert.spec core.cmp.EqUsize c.lld_picks key member
    (fun x => by simp [core.cmp.EqUsize,core.cmp.PartialEqUsize])
  have shadowed : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize c.lld_shadowed key =
      ok (decide (key ∈ c.lld_shadowed.keys)) := by
    rw [std.collections.hash.set.HashSet.contains.spec _ _ _ _ id (fun _ _ => rfl) (fun x => by simp [core.cmp.EqUsize,core.cmp.PartialEqUsize])]
    simp
  have back : core.option.Option.is_some_and Chosen.note_lld_pick.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool c.last_lld_load member =
      ok ((c.last_lld_load.map (·.val)).any (fun i => member.val < i)) := by
    cases c.last_lld_load <;>
      simp [core.option.Option.is_some_and,Chosen.note_lld_pick.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once]
  have old := found c.lld_picks.entries key
  unfold Chosen.note_lld_pick Chosen.lld_watch
  simp only [watched,bind_ok,ite_true,keyed,hm,hd,hs,entered,inserted,differs dv,shadowed,back,core.sync.atomic.AtomicBoolAlign1U8.get_mut]
  have now := kept (member := member) (es := c.lld_picks.entries) (after (((c.lld_picks.entries.find? fun e => decide (key = e.1)).map Prod.snd).getD member))
  have other : (((c.lld_picks.entries.find? fun e => decide (key = e.1)).map Prod.snd).getD member != member) =
      (table c.lld_picks.entries key.val).any (· != member.val) := by
    rw [← old]
    cases (c.lld_picks.entries.find? fun e => decide (key = e.1)).map Prod.snd with
    | none => simp
    | some m =>
      by_cases h : m = member
      · simp [h]
      · have : m.val ≠ member.val := fun v => h (UScalar.eq_of_val_eq v)
        rw [Option.getD_some,Option.map_some,Option.any_some,bne_iff_ne.mpr h,bne_iff_ne.mpr this]
  simp only [inserted,other,bind_ok,uncurry]
  generalize ((c.lld_picks.entries.find? fun e => decide (key = e.1)).map Prod.snd).getD member = pick at *
  generalize firstly : (c.last_lld_load.map (·.val)).any (fun i => decide (member.val < i)) = b
  generalize another : (table c.lld_picks.entries key.val).any (· != member.val) = o
  generalize hidden : decide (key ∈ c.lld_shadowed.keys) = h
  subst sv
  cases late : entry.after_provider <;> cases b <;> cases up : entry.upgrade_common <;> cases h <;> cases multi <;> cases dup <;>
    cases o <;> cases defined <;> simp only [Bool.false_eq_true,ite_true,ite_false,Bool.or_true,Bool.or_false,bind_ok] <;> refine ⟨_,_,rfl,?_⟩ <;>
    simp [watch,apply,signal,Source.reverseLoad,Source.provider,firstly,another,now]

theorem pick_unwatched (c : Chosen) (lazy : bald_resolve_lazy_table.LazyTable) (entry : bald_resolve_extract_queue.QueueEntry)
    (member : Std.Usize) (other : c.order ≠ .LldWatched) : Chosen.note_lld_pick c lazy entry member = ok c := by
  have : Chosen.lld_watch c = ok false := by
    unfold Chosen.lld_watch
    cases h : c.order <;> first | rfl | exact (other h).elim
  unfold Chosen.note_lld_pick
  rw [this]
  simp

open core.iter.traits.iterator in
private theorem zipped {A B : Type} (a : Slice A) (b : Slice B) : ∀ (r n : Nat), a.val.length - n = r →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (IteratorSliceIter A) (IteratorSliceIter B)).Yields
      ⟨⟨a,n⟩,⟨b,n⟩⟩ ((a.val.drop n).zip (b.val.drop n)) := by
  intro r
  induction r with
  | zero =>
    intro n total
    rw [List.drop_eq_nil_of_le (by omega),List.zip_nil_left]
    refine .nil (t := ⟨⟨a,n⟩,⟨b,n⟩⟩) ?_
    change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
    have : ¬ n < a.len.val := by simp; omega
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,
      dite_eq_right this,bind_ok]
    rfl
  | succ r ih =>
    intro n total
    have ha : n < a.val.length := by omega
    have ta : n < a.len.val := ha
    by_cases hb : n < b.val.length
    · rw [List.drop_eq_getElem_cons ha,List.drop_eq_getElem_cons hb,List.zip_cons_cons]
      refine .cons (t := ⟨⟨a,n+1⟩,⟨b,n+1⟩⟩) ?_ (ih (n+1) (by omega))
      change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      have tb : n < b.len.val := hb
      simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,
        dite_eq_left ta,dite_eq_left tb,bind_ok]
      rfl
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hb),List.zip_nil_right]
      refine .nil (t := ⟨⟨a,n+1⟩,⟨b,n⟩⟩) ?_
      change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      have tb : ¬ n < b.len.val := hb
      simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,
        dite_eq_left ta,dite_eq_right tb,bind_ok]
      rfl

open core.iter.traits.iterator in
private theorem all {A B : Type} (a : Slice A) (b : Slice B) :
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (IteratorSliceIter A) (IteratorSliceIter B)).Yields
      ⟨⟨a,0⟩,⟨b,0⟩⟩ (a.val.zip b.val) := by
  simpa using zipped a b _ 0 rfl

def gives : bald_input_facts.member.LazySym → Bool
  | .Def _ | .StrongDef _ | .Common _ => true
  | _ => false

/-- What the symbols of a member that was just loaded do to the watch. -/
def events (key : Name → Std.Usize) (several : Name → Bool) (member : Std.Usize)
    (rows : List (bald_input_facts.member.LazySym × Option Name)) : List Event :=
  rows.filterMap fun (s,entry) => entry.map fun n => .symbol (key n).val member.val (gives s) (several n)

private theorem listed (c : Chosen) (k : Std.Usize) :
    HashMap.get (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize c.lld_picks k =
      ok ((c.lld_picks.entries.find? fun e => decide (k = e.1)).map Prod.snd) :=
  HashMap.get.spec _ _ _ _ id (fun _ _ => rfl) (fun x => by simp [core.cmp.EqUsize,core.cmp.PartialEqUsize])

/-- **The definitions of a member are a conflict exactly if they are one in `DynRestart`**: it defines a name that several members
define, and another member was loaded for that name. -/
theorem definitions_exact (c : Chosen) (member : Std.Usize) (symbols : Slice bald_input_facts.member.LazySym)
    (hashes : Slice bald_input_facts.member.GsymMeta) (resolved : Slice (Option Name)) (key : Name → Std.Usize) (several : Name → Bool)
    (known : ∀ n, bald_resolve_lazy_table.EntryRef.key n = ok (key n) ∧ ∃ multi dup, bald_resolve_lazy_table.EntryRef.multi n = ok multi ∧
      bald_resolve_lazy_table.EntryRef.dup n = ok dup ∧ several n = (multi || dup)) :
    c.note_lld_definitions member (symbols,hashes,resolved) =
      if (events key several member (symbols.val.zip resolved.val)).any (signal (watch c))
      then core.sync.atomic.AtomicBoolAlign1U8.store c.lld_conflict true .Relaxed else ok () := by
  have each : ∀ n, Chosen.lld_picked_another c n member = ok (several n && (table c.lld_picks.entries (key n).val).any (· != member.val)) := by
    intro n
    obtain ⟨hk,multi,dup,hm,hd,hs⟩ := known n
    have picked : core.option.Option.is_some_and Chosen.lld_picked_another.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool
        ((c.lld_picks.entries.find? fun e => decide (key n = e.1)).map Prod.snd) member =
        ok ((table c.lld_picks.entries (key n).val).any (· != member.val)) := by
      rw [← found c.lld_picks.entries (key n)]
      cases (c.lld_picks.entries.find? fun e => decide (key n = e.1)).map Prod.snd with
      | none => rfl
      | some m =>
        change ok (m != member) = ok (m.val != member.val)
        by_cases h : m = member
        · simp [h]
        · have : m.val ≠ member.val := fun v => h (UScalar.eq_of_val_eq v)
          rw [bne_iff_ne.mpr h,bne_iff_ne.mpr this]
    unfold Chosen.lld_picked_another
    cases multi <;> cases dup <;> simp [hk,hm,hd,hs,listed,picked]
  have one : ∀ e ∈ symbols.val.zip resolved.val,
      Chosen.note_lld_definitions.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4LazySymShared6OptionEntryRefBool.call_mut (c,member) e =
        ok ((e.2.map fun n => signal (watch c) (.symbol (key n).val member.val (gives e.1) (several n))).getD false,(c,member)) := by
    rintro ⟨s,entry⟩ _
    unfold Chosen.note_lld_definitions.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4LazySymShared6OptionEntryRefBool.call_mut
    cases s <;> cases entry <;> simp [bald_resolve_extract_queue.defines,core.option.Option.is_some_and,signal,gives,watch,
      Chosen.note_lld_definitions.closure.closure.Insts.CoreOpsFunctionFnOnceTupleEntryRefBool.call_once,each] <;> rfl
  obtain ⟨rest,run,_⟩ := (all symbols resolved).any
    Chosen.note_lld_definitions.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4LazySymShared6OptionEntryRefBool (c,member) _ one
  have joined : (symbols.val.zip resolved.val).any (fun e => (e.2.map fun n => signal (watch c)
      (.symbol (key n).val member.val (gives e.1) (several n))).getD false) =
      (events key several member (symbols.val.zip resolved.val)).any (signal (watch c)) := by
    unfold events
    rw [List.any_filterMap]
    congr 1
    funext ⟨s,entry⟩
    cases entry <;> rfl
  rw [joined] at run
  unfold Chosen.note_lld_definitions
  simp only [HashMap.is_empty,bind_ok]
  cases empty : c.lld_picks.entries with
  | nil =>
    have none_ : (events key several member (symbols.val.zip resolved.val)).any (signal (watch c)) = false := by
      rw [List.any_eq_false]
      intro e m
      obtain ⟨⟨s,entry⟩,_,eq⟩ := List.mem_filterMap.mp m
      cases entry with
      | none => cases eq
      | some n =>
        cases eq
        simp [signal,watch,table,empty]
    simp [none_]
  | cons p ps =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,bind_ok]
    have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter resolved = ok ⟨resolved,0⟩ := rfl
    simp [into,run]

/-- The atomic flags of a selection, as a thread reads them. -/
structure Flags (c : Chosen) (conflict contest : Bool) : Prop where
  conflict : core.sync.atomic.AtomicBoolAlign1U8.load c.lld_conflict .Relaxed = ok conflict
  contest : core.sync.atomic.AtomicBoolAlign1U8.load c.contested .Relaxed = ok contest

/-- **A selection stops at a conflict of the kind that its order looks for**, if its owner will replace it. -/
theorem restart_exact (c : Chosen) {conflict contest : Bool} (flags : Flags c conflict contest) :
    c.needs_restart = ok (Source.early c.restart_on_conflict (mode c.order == .watched) conflict contest) := by
  unfold Chosen.needs_restart Chosen.lld_watch Chosen.impl.lld_conflict Chosen.impl.contested Source.early
  cases c.restart_on_conflict <;> cases h : c.order <;> simp [flags.conflict,flags.contest,mode]

/-- A selection goes on as long as its last step released references, and stops at a conflict. -/
theorem ends_exact (c : Chosen) (released : Bool) {conflict contest : Bool} (flags : Flags c conflict contest) :
    restarts.ends c released = ok (Source.finish (Source.early c.restart_on_conflict (mode c.order == .watched) conflict contest) released) := by
  unfold restarts.ends Source.finish
  rw [restart_exact c flags]
  cases Source.early c.restart_on_conflict (mode c.order == .watched) conflict contest <;> simp

theorem may_stand_exact (c : Chosen) (sorted : Bool) : restarts.may_stand c sorted = ok (sorted || !c.released_needed) := by
  unfold restarts.may_stand
  cases sorted <;> cases c.released_needed <;> rfl

theorem replays_lld_exact (c : Chosen) (lld : Bool) {conflict contest : Bool} (flags : Flags c conflict contest) :
    restarts.replays_lld c lld = ok (Source.lldReplay lld conflict) := by
  unfold restarts.replays_lld Chosen.impl.lld_conflict Source.lldReplay
  cases lld <;> simp [flags.conflict]

theorem replays_gnu_exact {F : Type} (f : core.ops.function.FnOnce F Unit Bool) (in_order : F) (c : Chosen) (lld : Bool)
    {conflict contest sorted : Bool} (flags : Flags c conflict contest) (run : f.call_once in_order () = ok sorted) :
    restarts.replays_gnu f c lld in_order = ok (Source.gnuReplay lld (mode c.order == .scan) contest sorted) := by
  unfold restarts.replays_gnu Chosen.in_order Chosen.impl.contested Source.gnuReplay
  cases lld <;> cases h : c.order <;> cases contest <;> simp [flags.contest,run,mode]

/-- References that were released late are drawn in again if one was missed or the files are out of order. -/
theorem out_of_order_exact {F : Type} (f : core.ops.function.FnOnce F Unit Bool) (in_order : F) (c : Chosen) {sorted : Bool}
    (run : f.call_once in_order () = ok sorted) :
    restarts.out_of_order f c in_order = ok (c.missed_late || c.released_late && !sorted) := by
  unfold restarts.out_of_order
  cases c.missed_late <;> cases c.released_late <;> simp [run]

/-- **A new attempt starts with every name undefined and with the reports from before the first one.** -/
theorem forget_exact (par : bald_par.Par) (lazy : bald_resolve_lazy_table.LazyTable)
    (why : Option (alloc.vec.Vec bald_resolve_extract_types.WhyExtract)) (recorded : Std.Usize) :
    ∃ kept, forget_attempt par lazy why recorded = (do bald_resolve_lazy_table.LazyTable.reset_states lazy par; ok kept) ∧
      kept.map (·.val) = why.map (·.val.take recorded.val) := by
  cases why with
  | none => exact ⟨none,rfl,rfl⟩
  | some records =>
    refine ⟨some (.from (records.val.take recorded.val) (by rw [List.length_take]; exact (min_le_right _ _).trans records.property)),?_,by simp⟩
    simp only [forget_attempt,alloc.vec.Vec.truncate,bind_ok]

#print axioms initial_exact
#print axioms scans_exact
#print axioms compact_exact
#print axioms stops_exact
#print axioms pick_exact
#print axioms definitions_exact
#print axioms restart_exact
#print axioms ends_exact
#print axioms may_stand_exact
#print axioms replays_lld_exact
#print axioms replays_gnu_exact
#print axioms out_of_order_exact
#print axioms forget_exact
end LldWatch
