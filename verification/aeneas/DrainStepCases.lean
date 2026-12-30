import ResolveExtractPipeline

/-! Tables of archive names, and what the archive drain does with them. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_extract_worklist
namespace DrainStepCases

/-! Two archives in one group and a later one that provide the same name. -/
namespace Providers
open bald_resolve_lazy_table bald_resolve_lazy_providers

def words (l : List Std.U32) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Std.U32 := alloc.vec.Vec.from l h

/-- Input `n - 1`. -/
def member (n : Std.U32) (h : n.val ≠ 0 := by decide) : MemberIndex := ⟨⟨n,by scalar_tac⟩⟩

/-- Input 0 is an object, 1 and 2 belong to archives in one group, and 3 to a later archive. -/
def order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder :=
  ⟨words [2#u32,4#u32,4#u32,10#u32],none,alloc.vec.Vec.from [] (by scalar_tac),words [0#u32,1#u32,2#u32,3#u32],
    false,false,false,false⟩

/-- Only the later two have a strong definition. -/
def providers : Slice Provider :=
  Slice.from [⟨member 2#u32,none⟩,⟨member 3#u32,some (member 3#u32)⟩,⟨member 4#u32,some (member 4#u32)⟩] (by scalar_tac)

/-- Entry 0 has the listed providers, and entry 1 only the last. -/
def table : LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨alloc.vec.Vec.from [] (by scalar_tac),
    alloc.vec.Vec.from [some ⟨member 2#u32,some (member 3#u32)⟩,some ⟨member 4#u32,none⟩] (by scalar_tac)⟩
  shards := alloc.vec.Vec.from [] (by scalar_tac)
  key_ranges := none
  shard_mask := 0#usize
  bloom := alloc.vec.Vec.from [] (by scalar_tac)
  providers := ⟨[(1#usize,providers)]⟩
  later_definers := none
  order := order

def entry (n : Std.Usize) (h : n.val ≠ 0 := by scalar_tac) : EntryRef := ⟨⟨⟨n,by scalar_tac⟩⟩,()⟩

def shared : EntryRef := entry 5#usize
def alone : EntryRef := entry 8#usize

def number (m : MemberIndex) : Nat := m.inner.val.val - 1

def picked (e : EntryRef) (r : Std.Usize) : Option Nat :=
  match (table.pick e r).match with
  | .ok m => some (number m)
  | _ => none

def upgraded (e : EntryRef) (r : Std.Usize) : Option (Option Nat) :=
  match (table.pick_strong e r).match with
  | .ok m => some (m.map number)
  | _ => none

def PickFirst := [picked shared 0#usize,picked shared 2#usize,picked shared 3#usize]
def PickOnly := (picked alone 0#usize,upgraded alone 0#usize)
def PickUpgrade := [upgraded shared 0#usize,upgraded shared 1#usize,upgraded shared 3#usize]

/-- The provider that a member's reference waits for, with the inputs loaded so far. -/
def queued (e : EntryRef) (r : Std.Usize) (live : List Bool) (h : live.length ≤ Usize.max := by scalar_tac) : Option (Option Nat) :=
  match (bald_resolve_extract_queue.QueueEntry.from_member table e r (Slice.from live h) false).match with
  | .ok q => some (q.bind fun q => q.member.map number)
  | _ => none

def MemberLoaded := [queued shared 2#usize [true,false,true,false],queued shared 0#usize [true,true,false,false]]
def MemberFrom := [queued shared 3#usize [true,false,false,false],queued shared 0#usize [true,false,true,false]]

/-- The member for a reference of a named file, and whether the reference is blocked. -/
def seeded (e : EntryRef) (r : Std.Usize) : Option (Option Nat × Bool) :=
  match (bald_resolve_extract_queue.QueueEntry.reference_from table e r).match with
  | .ok q => some (q.member.map number,q.blocked)
  | _ => none

def SeedFrom := [seeded shared 0#usize,seeded shared 3#usize]

end Providers

/-! Ordinary references, hidden ones and tentative definitions, for each
strongest definition of the name. -/
namespace References

def words {T : Type} (l : List T) (h : l.length ≤ Usize.max) : alloc.vec.Vec T := alloc.vec.Vec.from l h

def pair (b : Std.U8) : bald_resolve_lazy_buffers.StatePair := ⟨(b,id),(0#u8,id)⟩

/-- Four names: undefined, weak, tentative and strong. -/
def table : bald_resolve_lazy_table.LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨words [pair 0#u8,pair 1#u8,pair 2#u8,pair 3#u8] (by scalar_tac),words [] (by scalar_tac)⟩
  shards := words [] (by scalar_tac)
  key_ranges := none
  shard_mask := 0#usize
  bloom := words [] (by scalar_tac)
  providers := ⟨[]⟩
  later_definers := none
  order := ⟨words [] (by scalar_tac),none,words [] (by scalar_tac),words [] (by scalar_tac),false,false,false,false⟩

def entry (n : Std.Usize) (up hidden : Bool) (h : n.val ≠ 0 := by scalar_tac) : bald_resolve_extract_queue.QueueEntry :=
  { entry := ⟨⟨⟨n,by scalar_tac⟩⟩,()⟩, member := none, fallback := ⟨⟨1#u32,by scalar_tac⟩⟩, upgrade_common := up,
    after_provider := false, in_group := false, «local» := hidden, early := false, blocked := false,
    expression := false, late_expression := false }

def kept (up hidden : Bool) : List (Option Bool) :=
  [entry 4#usize up hidden,entry 8#usize up hidden,entry 12#usize up hidden,entry 16#usize up hidden].map fun e =>
    match (keeps_seed table e).match with
    | .ok b => some b
    | _ => none

def SeedPlain := kept false false
def SeedUpgrade := kept true false
def SeedHidden := kept false true

/-- An ordinary reference, one after its provider's archive, one from a script and a blocked one. -/
def dropped (after script blocked : Bool) : List (Option Bool) :=
  [4#usize,8#usize,16#usize].attach.map fun ⟨n,h⟩ =>
    match (bald_resolve_extract_queue.QueueEntry.settled
        {entry n false false (by simp at h; rcases h with h | h | h <;> subst h <;> scalar_tac) with
          after_provider := after, expression := script, blocked := blocked} table).match with
    | .ok b => some b
    | _ => none

def LateAfter := [dropped false false false,dropped true false false]
def LateScript := dropped false true false

/-- A reference to input 1 for each strongest definition, with that input loaded or not. -/
def chosen (after loaded : Bool) : List (Option (Option Nat)) :=
  [4#usize,8#usize,16#usize].attach.map fun ⟨n,h⟩ =>
    match (bald_resolve_extract_queue.QueueEntry.wanted
        {entry n false false (by simp at h; rcases h with h | h | h <;> subst h <;> scalar_tac) with
          member := some ⟨⟨2#u32,by scalar_tac⟩⟩, after_provider := after} table
        (Slice.from [true,loaded] (by scalar_tac))).match with
    | .ok m => some (m.map fun x : Std.Usize => x.val)
    | _ => none

def DrainWanted := [chosen false false,chosen true false,chosen false true]
def DrainUnmet := [4#usize,8#usize,16#usize].attach.map fun ⟨n,h⟩ =>
    match (bald_resolve_lazy_table.EntryRef.unmet (T1 := Unit) ⟨fun _ _ => ok true⟩
        (entry n false false (by simp at h; rcases h with h | h | h <;> subst h <;> scalar_tac)).entry table ()).match with
    | .ok b => some b
    | _ => none

/-- The definition of each kind of symbol, and what it stores over a byte. -/
def WriteKinds : List (Option (Option Nat)) :=
  let empty : Slice Std.U8 := Slice.from [] (by scalar_tac)
  [bald_input_facts.member.LazySym.StrongUndef empty,.WeakUndef empty,.Def empty,.Common empty,.StrongDef empty].map fun s =>
    match (bald_resolve_extract_queue.defines s).match with
    | .ok d => some (d.map fun d => match d with | .None => 0 | .Weak => 1 | .Common => 2 | .Real => 3)
    | _ => none

def WriteRaise : List (List (Option (Option Nat))) :=
  [bald_resolve_lazy_table.Definition.Weak,.Common,.Real].map fun d => [0#u8,2#u8,3#u8].map fun b =>
    match (d.promotion b).match with
    | .ok r => some (r.map fun x : Std.U8 => x.val)
    | _ => none

/-- An early reference and two late ones: how many go apart, and how many stay. -/
def LateSplit : Option (Nat × Nat) :=
  let q := entry 4#usize false false
  let late := { q with after_provider := true }
  match (bald_resolve_extract_drain.take_late_references (words [late,q,late] (by scalar_tac)) (words [] (by scalar_tac)) false false).match with
  | .ok (apart,_,kept) => some (apart.val.length,kept.val.length)
  | _ => none

/-- Foreign items that no case reaches. -/
instance : Foreign Unit := by constructor <;> intros <;> exact Unit
instance : Calls Unit := by constructor <;> intros <;> exact fail .undef

/-- No input has rows. -/
def nothing : core.ops.function.Fn Unit Std.Usize (Option (Slice bald_input_facts.member.LazySym × Slice bald_input_facts.member.GsymMeta ×
    Slice (Option bald_resolve_lazy_table.EntryRef))) := ⟨⟨⟨fun _ _ => ok none⟩,fun f _ => ok (none,f)⟩,fun _ _ => ok none⟩

/-- References to inputs 1, 2, 3 and 1, of which 2 is loaded: those that want a member, and the places of their members. -/
def SegmentWants : Option (List (Nat × Nat) × List Nat × List Nat) :=
  let wants (n : Std.U32) (h : n.val ≠ 0) := { entry 4#usize false false with member := some ⟨⟨n,h⟩⟩ }
  match (bald_resolve_extract_speculate.segment_wants (σ := Unit) nothing .alone
      (Slice.from [wants 2#u32 (by decide),wants 3#u32 (by decide),wants 4#u32 (by decide),wants 2#u32 (by decide)] (by scalar_tac))
      (Slice.from [true,false,true,false] (by scalar_tac)) table ()).match with
  | .ok w => some (w.tentative.val.map fun x => (x.1.val,x.2.val),w.slots.val.map (·.val),w.members.val.map (·.val))
  | _ => none

end References

/-! The queue of references in the order of GNU ld's scan. -/
namespace Queue
open bald_resolve_extract_waiting.scan bald_resolve_extract_pipeline.bald_resolve_scan_order

/-- Archive `a` in the group of rank `r`. -/
def at_ (r a : Std.U32) : Visit := ⟨r,0#u32,a⟩

def all : Nat → Waiting → Result (List Nat)
  | 0, _ => ok []
  | n + 1, w => do
    let (o, w) ← w.pop
    match o with
    | none => ok []
    | some (_, _, i) => do
      let rest ← all n w
      ok (i.val :: rest)

def shown (r : Result (List Nat)) : Option (List Nat) := match r.match with | .ok l => some l | _ => none

/-- Positions 0 to 6 with a visit that comes back after others: the references in the order in which they have their turn. -/
def Turns : Option (List Nat) := shown do
  let w ← Waiting.Insts.CoreDefaultDefault.default
  let w ← w.push (at_ 10#u32 1#u32,0#u32) 1#usize 0#usize
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 3#usize 1#usize
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 2#usize 2#usize
  let (_, w) ← w.pop
  let (_, w) ← w.pop
  let w ← w.push (at_ 5#u32 0#u32,1#u32) 1#usize 3#usize
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 4#usize 4#usize
  let (_, w) ← w.pop
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 2#usize 5#usize
  all 5 w

/-- References that come while their visit is served, to members before and after one that waited. -/
def Least : Option (List Nat) := shown do
  let w ← Waiting.Insts.CoreDefaultDefault.default
  let w ← w.push (at_ 10#u32 1#u32,0#u32) 1#usize 0#usize
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 3#usize 1#usize
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 5#usize 2#usize
  let (_, w) ← w.pop
  let (_, w) ← w.pop
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 4#usize 3#usize
  let w ← w.push (at_ 20#u32 2#u32,0#u32) 6#usize 4#usize
  all 5 w

/-- Three references of one visit, two of them to member 1, which is dropped. -/
def Drops : Option (List Nat) := shown do
  let w ← Waiting.Insts.CoreDefaultDefault.default
  let w ← w.push (at_ 10#u32 1#u32,0#u32) 1#usize 0#usize
  let w ← w.push (at_ 10#u32 1#u32,0#u32) 2#usize 1#usize
  let w ← w.push (at_ 10#u32 1#u32,0#u32) 1#usize 2#usize
  let w ← w.discard_current 1#usize
  all 3 w

/-- Two references to members that are not loaded, the second to the earlier one. -/
def Waits : Option (List Nat) := shown do
  let w ← Waiting.Insts.CoreDefaultDefault.default
  let live := Slice.from [false,false,false,false] (by scalar_tac)
  let (w, _) ← bald_resolve_extract_drain.wait (σ := Unit) w () live (at_ 10#u32 1#u32,0#u32) 3#usize 4#usize
  let (w, _) ← bald_resolve_extract_drain.wait (σ := Unit) w () live (at_ 10#u32 1#u32,0#u32) 2#usize 5#usize
  all 3 w

open bald_resolve_lazy_buffers.seen in
/-- Whether a set with the names 1, 2 and 65 has them, and names 0 and 1 after it is cleared. -/
def Seen : Option (List Bool × List Bool) :=
  let r : Result (List Bool × List Bool) := do
    let d := Mode.Dense (alloc.vec.Vec.from [0#u64,0#u64] (by scalar_tac)) (alloc.vec.Vec.from [] (by scalar_tac))
    let (_, d) ← DefinitionSet.insert d 1#usize
    let (_, d) ← d.insert 2#usize
    let (_, d) ← d.insert 65#usize
    let full ← [1#usize,2#usize,65#usize].mapM d.contains
    let d ← d.clear
    let empty ← [0#usize,1#usize].mapM d.contains
    ok (full,empty)
  match r.match with | .ok x => some x | _ => none

/-- The next visits and sweeps after input 2 of `Providers.order`, for references to inputs 1 to 3. -/
def Next : Option (List (Nat × Nat × Nat)) :=
  let next (i : Std.Usize) := match (Providers.order.next_sweep i (⟨4#u32,0#u32,2#u32⟩,0#u32) 2#usize).match with
    | .ok (v,s) => some (v.rank.val,v.pass.val,s.val)
    | _ => none
  [1#usize,2#usize,3#usize].mapM next

/-- Input 1 is before input 2 in one archive, and input 3 after it. -/
def Sweeps : Option (List Nat) :=
  let order := { Providers.order with rank := Providers.words [2#u32,4#u32,4#u32,4#u32], start := Providers.words [0#u32,1#u32,1#u32,1#u32] }
  let next (i : Std.Usize) := match (order.next_sweep i (⟨4#u32,0#u32,1#u32⟩,0#u32) 2#usize).match with
    | .ok (_,s) => some s.val
    | _ => none
  [1#usize,3#usize].mapM next

/-- Foreign items that find nothing. -/
@[instance_reducible] def quiet : Calls Unit := by constructor <;> intros <;> first | exact ok none | exact ok () | exact ok false | exact ok ⟨0#u32⟩ | exact fail .undef

/-- What a prepared list of a strong definition, one of a name with several providers and a common one writes down. -/
def Listed : Option (List (Nat × Bool)) :=
  letI := quiet
  let write : bald_resolve_extract_symbols.Record Unit (List (Nat × Bool)) Unit :=
    ⟨fun _ a b e k => ok (a ++ [(e.ordinal.inner.val.val,k matches .Real)],b)⟩
  let of := fun (n : Std.Usize) (h : n.val ≠ 0) => (References.entry n false false h).entry
  match (bald_resolve_extract_symbols.raise_and_record_listed (σ := Unit) write References.table
      (Slice.from [(of 4#usize (by decide),.Real),(of 5#usize (by decide),.Real),(of 6#usize (by decide),.Common)] (by scalar_tac)) () [] ()).match with
  | .ok (a,_) => some a
  | _ => none

def claims : bald_resolve_extract_chosen.Chosen (σ := Unit) where
  shared_commons := ()
  reasons := none
  causal_only := false
  triggers := none
  read_at := 0#usize
  library_passes := References.words [] (by scalar_tac)
  drawing := References.words [] (by scalar_tac)
  followed := References.words [] (by scalar_tac)
  released_late := false
  missed_late := false
  released_needed := false
  load_at := References.words [] (by scalar_tac)
  restart_on_conflict := false
  map_walk := ⟨none,none,(),(),0#usize,(),none,none⟩
  group_passes := .Inactive
  weak_definers := ⟨[]⟩
  weak_pairs := References.words [] (by scalar_tac)
  weak_order := ⟨[]⟩
  providers := ⟨[]⟩
  contested := (false,id)
  order := .Speculative
  lld_frontiers := none
  lld_omit_member_causes := false
  lld_picks := ⟨[]⟩
  lld_conflict := (false,id)
  last_lld_load := none
  lld_shadowed := ⟨[]⟩
  walked := ⟨[]⟩
  drains := 0#u32
  seeds := 0#usize
  redefined := References.words [] (by scalar_tac)
  unproved := ⟨References.words [] (by scalar_tac)⟩
  sweeps := ⟨[]⟩
  group_shadows := ⟨[]⟩
  visit := ⟨0#u32,0#u32,0#u32⟩
  strong_definers := ⟨[]⟩

/-- Without a linker script: whether it loads something at a visit, and whether it lets a reference through. -/
def Script : Option (Bool × Bool) :=
  letI := quiet
  match (do
    let (loads,w) ← bald_resolve_map_walk.MapWalk.script_visit (σ := Unit) claims.map_walk Providers.table ⟨4#u32,0#u32,1#u32⟩
    let (lets,_) ← bald_resolve_map_walk.MapWalk.script_allows w Providers.table (References.entry 4#usize false false) none
    ok (loads,lets)).match with
  | .ok r => some r
  | _ => none

/-- `GroupPasses` skips every visit here. -/
@[instance_reducible] def skipping : Calls Unit := by constructor <;> intros <;> first | exact ok (false,()) | exact ok none | exact ok () | exact ok false | exact ok ⟨0#u32⟩ | exact fail .undef

/-- Whether the one reference has its turn in a visit that `GroupPasses` skips. -/
def Skipped : Option Bool :=
  letI := skipping
  let members : core.ops.function.Fn Unit Std.Usize (Option (Slice bald_input_facts.member.LazySym × Slice bald_input_facts.member.GsymMeta × Slice (Option bald_resolve_lazy_table.EntryRef))) :=
    ⟨⟨⟨fun _ _ => ok none⟩,fun f _ => ok (none,f)⟩,fun _ _ => ok none⟩
  match (do
    let w ← Waiting.Insts.CoreDefaultDefault.default
    bald_resolve_extract_drain.has_turn (σ := Unit) members Providers.table { claims with group_passes := .Dense () } ()
      (Slice.from [{ References.entry 4#usize false false with member := some (Providers.member 2#u32) }] (by scalar_tac),Slice.from [] (by scalar_tac),
        Slice.from [true,false,false,false] (by scalar_tac)) (Slice.from [] (by scalar_tac)) ⟨w,(),none,⟨0#u32,0#u32,0#u32⟩,.Sparse ⟨[]⟩⟩ (⟨4#u32,0#u32,1#u32⟩,0#u32,0#usize)).match with
  | .ok r => some r.1
  | _ => none

/-- One symbol of a named file, a strong reference in the first pass of group 4. -/
def first : bald_resolve_scan_order.Visit := ⟨4#u32,0#u32,1#u32⟩
def text : Slice Std.U8 := Slice.from [120#u8] (by scalar_tac)
def eager : bald_resolve_group_passes.GroupPasses := ⟨⟨[]⟩,alloc.vec.Vec.from [(first,⟨text,0#u64⟩,.StrongReference)] (by scalar_tac),0#usize,⟨[]⟩,none⟩

/-- How many symbols of named files `GroupPasses` has read at the visit of the first. -/
def Passed : Option Nat :=
  letI := quiet
  match (bald_resolve_group_passes.GroupPasses.allows (σ := Unit) eager first).match with
  | .ok r => some r.2.read.val
  | _ => none

/-- How many passes a strong reference adds if nothing else is noted of its name, but a loaded member defines it. -/
def Replays : Option Nat :=
  letI := quiet
  match (bald_resolve_group_passes.deferred.GroupPasses.replay_event (σ := Unit) eager first text .DefinedReference).match with
  | .ok g => some g.changed.keys.length
  | _ => none

/-- Whether a group defines a name later, if it is known of none. -/
def Shadow : Option Bool :=
  letI := quiet
  let hidden : core.ops.function.FnOnce Unit Unit Bool := ⟨fun _ _ => fail .panic⟩
  match (bald_resolve_extract_chosen.Chosen.group_shadow (σ := Unit) hidden claims Providers.order (References.entry 4#usize false false).entry 1#usize ()).match with
  | .ok b => some b
  | _ => none

/-- Whether a file of the group, input 2, is read before input 1 is loaded: in the first pass, in the second, and for a name that only an object can define. -/
def Read : List (Option Bool) :=
  letI := quiet
  let noted : Array Std.Usize 2#usize := Array.make 2#usize [2#usize,core.num.Usize.MAX]
  [(0#u32,false),(1#u32,false),(1#u32,true)].map fun (pass,«local») =>
    match (bald_resolve_extract_chosen.Chosen.group_shadow (σ := Unit) (T1 := Unit) ⟨fun _ _ => ok «local»⟩
        { claims with group_shadows := ⟨[(1#usize,noted)]⟩, order := .Scan (References.words [] (by scalar_tac)), visit := ⟨4#u32,pass,1#u32⟩ }
        Providers.order (References.entry 4#usize false false).entry 1#usize ()).match with
    | .ok b => some b
    | _ => none

/-- What a pick for LLD's order changes: its last member, and whether a reference came late. -/
def Pick : Option (Option Nat × Bool) :=
  letI := quiet
  match (bald_resolve_extract_chosen.Chosen.note_lld_pick (σ := Unit) { claims with order := .LldWatched } Providers.table (References.entry 4#usize false false) 1#usize).match with
  | .ok c => some (c.last_lld_load.map (·.val),c.released_late)
  | _ => none

/-- The references after the first, to inputs 3 and 1. -/
def First : Option (List Nat) :=
  letI := quiet
  let asks (n : Std.U32) (h : n.val ≠ 0 := by decide) := { References.entry 4#usize false false with member := some (Providers.member n h) }
  shown do
    let w ← Waiting.Insts.CoreDefaultDefault.default
    let scan ← bald_resolve_extract_drain.wait_for_first_visits (σ := Unit) Providers.table claims
      (Slice.from [asks 2#u32,asks 4#u32,asks 2#u32] (by scalar_tac)) (Slice.from [] (by scalar_tac)) (Slice.from [true,false,false,false] (by scalar_tac))
      ⟨w,(),none,⟨0#u32,0#u32,0#u32⟩,.Sparse ⟨[]⟩⟩ 1#usize
    all 3 scan.pending

/-- A member whose list has only its second row, which is a reference. -/
def Rows : Option Nat :=
  letI := quiet
  let spelt : Slice Std.U8 := Slice.from [] (by scalar_tac)
  let names : core.ops.function.Fn Unit (Slice Std.U8) (Option (Slice Std.U8)) := ⟨⟨⟨fun _ _ => ok none⟩,fun f _ => ok (none,f)⟩,fun _ _ => ok none⟩
  match (bald_resolve_extract_walks.append (σ := Unit) false names none (some (Slice.from [1#u32] (by scalar_tac)))
      { Providers.table with slots := { Providers.table.slots with states := References.words [References.pair 0#u8,References.pair 0#u8] (by scalar_tac) } } claims
      (Slice.from [.Def spelt,.StrongUndef spelt] (by scalar_tac),Slice.from [] (by scalar_tac),
        Slice.from [none,some Providers.alone] (by scalar_tac)) ((),false) 0#usize (Slice.from [true,false,false,false] (by scalar_tac))
      (References.words [] (by scalar_tac),References.words [] (by scalar_tac))).match with
  | .ok (_,_,queue) => some queue.val.length
  | _ => none

/-- Which member of an archive of three has the name behind the first. Only the last does. -/
def Behind : Option (Option Nat) :=
  letI := quiet
  let spelt : Slice Std.U8 := Slice.from [] (by scalar_tac)
  let e := References.entry 4#usize false false
  let order : ScanOrder := { Providers.order with
    rank := Providers.words [2#u32,4#u32,4#u32,4#u32], start := Providers.words [0#u32,1#u32,1#u32,1#u32] }
  let row (i : Std.Usize) := (Slice.from [bald_input_facts.member.LazySym.Def spelt] (by scalar_tac),Slice.from [] (by scalar_tac),
    Slice.from [if i.val = 2 then none else some e.entry] (by simp only [List.length_singleton]; scalar_tac))
  let members : core.ops.function.Fn Unit Std.Usize (Option (Slice bald_input_facts.member.LazySym × Slice bald_input_facts.member.GsymMeta × Slice (Option bald_resolve_lazy_table.EntryRef))) :=
    ⟨⟨⟨fun _ i => ok (some (row i))⟩,fun f i => ok (some (row i),f)⟩,fun _ i => ok (some (row i))⟩
  match (bald_resolve_extract_chosen.later_provider members () order e 1#usize).match with
  | .ok r => some (r.map (·.val))
  | _ => none

/-- The index of input 3. -/
def Index : Option (Option Nat) :=
  letI := quiet
  match (bald_resolve_lazy_providers.MemberIndex.new 3#usize).match with
  | .ok r => some (r.map fun m => m.inner.val.val - 1)
  | _ => none

/-- Whether two members of one archive have the name that several archives have. -/
def Twice : Option Bool :=
  match Providers.shared.dup.match with
  | .ok b => some b
  | _ => none

/-- A contested name stays on record when the member that a tentative definition loads is let through. -/
def Contest : Option Bool :=
  letI := quiet
  match (bald_resolve_extract_chosen.Chosen.admits (σ := Unit) { claims with contested := (true,id) } Providers.table
      { References.entry 4#usize false false with upgrade_common := true } 1#usize).match with
  | .ok (_,c) => some c.contested.1
  | _ => none

/-- The file that is named as the cause when the first of two references loads member 1. -/
def Cause : Option (Option Nat) :=
  letI := quiet
  let spelt : Slice Std.U8 := Slice.from [] (by scalar_tac)
  let members : core.ops.function.Fn Unit Std.Usize (Option (Slice bald_input_facts.member.LazySym × Slice bald_input_facts.member.GsymMeta × Slice (Option bald_resolve_lazy_table.EntryRef))) :=
    ⟨⟨⟨fun _ _ => ok none⟩,fun f _ => ok (none,f)⟩,fun _ _ => ok none⟩
  match (bald_resolve_extract_chosen.reasons.Chosen.extraction_cause (σ := Unit) members { claims with causal_only := true } Providers.table 1#usize ()
      (Slice.from [] (by scalar_tac),Slice.from [(spelt,.File 5#u32),(spelt,.File 6#u32)] (by scalar_tac)) 0#usize).match with
  | .ok (o,_) => some (o.bind fun c => match c.2 with | .File f => some f.val | _ => none)
  | _ => none

/-- Whether a reference from input 0 to the archive after it is blocked, and one from the last archive to the first. -/
def Near : Option (Bool × Bool) :=
  let order := { Providers.order with skip_backward := true }
  match (do ok (← order.blocks 3#usize 0#usize,← order.blocks 1#usize 3#usize)).match with
  | .ok r => some r
  | _ => none

/-- Whether a pick of input 1 and one of input 2 differ from what LLD loads for the name that both have. -/
def Leading : Option (Bool × Bool) :=
  letI := quiet
  let q := { References.entry 4#usize false false with entry := Providers.shared }
  match (do ok (← bald_resolve_extract_chosen.Chosen.scan_pick Providers.table q 1#usize,
      ← bald_resolve_extract_chosen.Chosen.scan_pick Providers.table q 2#usize)).match with
  | .ok r => some r
  | _ => none

/-- Three members with a reference to one name each, which the second defines: how many references stay. -/
def Dropped : Option (List Nat) :=
  let member : core.ops.function.Fn Unit Std.Usize (Option (Slice bald_input_facts.member.LazySym × Slice bald_input_facts.member.GsymMeta ×
      Slice (Option bald_resolve_lazy_table.EntryRef))) :=
    let row (i : Std.Usize) := if i.val = 2 then some (Slice.from [.Def (Slice.from [] (by scalar_tac))] (by scalar_tac),Slice.from [] (by scalar_tac),
      Slice.from [some (References.entry 16#usize false false).entry] (by scalar_tac)) else none
    ⟨⟨⟨fun _ i => ok (row i)⟩,fun f i => ok (row i,f)⟩,fun _ i => ok (row i)⟩
  let asks := (References.words [References.entry 16#usize false false] (by scalar_tac),References.words [] (by scalar_tac))
  match (bald_resolve_extract_speculate.drop_defined_earlier (σ := Unit) member .alone () (References.table,claims,Slice.from [] (by scalar_tac))
      (Slice.from [(0#usize,1#usize),(1#usize,2#usize),(2#usize,3#usize)] (by scalar_tac)) (Slice.from [asks,asks,asks] (by scalar_tac)) false).match with
  | .ok s => some (s.val.map (·.1.val.length))
  | _ => none

/-- Two runs behind a list. -/
def Appended : Option (List Nat) :=
  let run (l : List Std.U8) (h : l.length ≤ Usize.max) := Slice.from l h
  match (bald_parallel_write.append_runs (σ := Unit) core.marker.CopyU8 (core.iter.traits.iterator.IteratorSliceIter (Slice Std.U8)) .alone none
      (References.words [7#u8] (by scalar_tac)) ⟨Slice.from [run [1#u8] (by scalar_tac),run [2#u8,3#u8] (by scalar_tac)] (by scalar_tac),0⟩).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- The entry of a name whose hash leads to the second of two shards. -/
def Found : Option (Option Nat) :=
  let shards : List (List bald_resolve_extract_pipeline.bald_resolve_lazy_shard.LazyEntry) := [[],[⟨7#u64,(References.entry 4#usize false false).entry.ordinal,1#u32⟩]]
  match (bald_resolve_lazy_table.LazyTable.entry { References.table with
      shards := References.words shards (by simp only [shards,List.length_cons,List.length_nil]; scalar_tac), shard_mask := 1#usize,
      bloom := References.words [1#u64] (by scalar_tac) } 1#u64 7#u64 1#usize).match with
  | .ok e => some (e.map (·.ordinal.inner.val.val))
  | _ => none

/-- Whether the tracker takes a strong and a weak undefined symbol of an object for a strong reference. -/
def Heard : Option (Bool × Bool) :=
  let told (info : Std.U8) : Result Bool := do
    let kind ← bald_resolve_group_growing.eager.object_event ⟨0#u32,info,0#u8,0#u16,0#u64,0#u64⟩
    ok (match kind with | .StrongReference => true | _ => false)
  match (do ok (← told 0x10#u8,← told 0x20#u8)).match with
  | .ok r => some r
  | _ => none

/-- How many events the tracker gets for one reference if it asks for every name. -/
def Noted : Option Nat :=
  let same : core.ops.function.Fn Unit (Slice Std.U8) (Option (Slice Std.U8)) := ⟨⟨⟨fun _ _ => ok none⟩,fun f _ => ok (none,f)⟩,fun _ _ => ok none⟩
  let every : core.ops.function.Fn Unit bald_resolve_group_growing.EagerName Bool := ⟨⟨⟨fun _ _ => ok true⟩,fun f _ => ok (true,f)⟩,fun _ _ => ok true⟩
  match (bald_resolve_group_growing.eager.add_event same every text .StrongReference none first (none,(),()) (alloc.vec.Vec.new _)).match with
  | .ok v => some v.val.length
  | _ => none

/-- How many references a strong and a weak undefined symbol of input 0 add. -/
def Seeded : Option (Nat × Nat) :=
  let told (info : Std.U8) : Result Nat := do
    let none_ ← bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default
    let seed ← bald_resolve_extract_seed_inputs.record_object_hit false Providers.table 0#usize ⟨0#u32,info,0#u8,0#u16,0#u64,0#u64⟩ text
      (References.entry 8#usize false false).entry none_
    ok seed.queue.val.length
  match (do ok (← told 0x10#u8,← told 0x20#u8)).match with
  | .ok r => some r
  | _ => none

/-- How many names a definition notes in input 0, before all archives, and in input 9. -/
def Marked : Option (Nat × Nat) :=
  let table := {Providers.table with slots := ⟨alloc.vec.Vec.from [References.pair 0#u8,References.pair 0#u8] (by scalar_tac),Providers.table.slots.metadata⟩}
  let told (file : Std.Usize) : Result Nat := do
    let none_ ← bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default
    let seed ← bald_resolve_extract_seed_inputs.record_object_hit false table file ⟨0#u32,0x20#u8,0#u8,1#u16,0#u64,0#u64⟩ text
      (References.entry 8#usize false false).entry none_
    ok seed.shadows.val.length
  match (do ok (← told 0#usize,← told 9#usize)).match with
  | .ok r => some r
  | _ => none

/-- How strong a strong and a weak definition of input 0 are, which comes before all archives. -/
def Raised : Option (List Nat) :=
  let table := {Providers.table with slots := ⟨alloc.vec.Vec.from [References.pair 0#u8,References.pair 0#u8] (by scalar_tac),Providers.table.slots.metadata⟩}
  let strong (d : bald_resolve_lazy_table.Definition) : Nat := match d with | .None => 0 | .Weak => 1 | .Common => 2 | .Real => 3
  let told (info : Std.U8) : Result (List Nat) := do
    let none_ ← bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default
    let seed ← bald_resolve_extract_seed_inputs.record_object_hit false table 0#usize ⟨0#u32,info,0#u8,1#u16,0#u64,0#u64⟩ text
      (References.entry 8#usize false false).entry none_
    ok (seed.definitions.val.map fun d => strong d.state)
  match (do ok ((← told 0x10#u8) ++ (← told 0x20#u8))).match with
  | .ok r => some r
  | _ => none

/-- Which of an object, an archive with two members, another archive in its group and a later input stand in a group with an archive. -/
def Grouped : Option (List Bool) :=
  let number (l : List Std.U32) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Std.U32 := alloc.vec.Vec.from l h
  let order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder :=
    ⟨number [2#u32,4#u32,4#u32,4#u32,10#u32],none,alloc.vec.Vec.from [] (by scalar_tac),number [0#u32,1#u32,1#u32,3#u32,4#u32],false,false,false,false⟩
  match ([0#usize,1#usize,2#usize,3#usize,4#usize].mapM (bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.grouped order)).match with
  | .ok l => some l
  | _ => none

/-- The list of a member with a strong reference, a weak definition, a weak reference, a common symbol and a strong definition. A definition is 1 if it is weak, 2 if common and 3 if strong. -/
def Rowed : Option (List (Nat × Nat) × List Nat) :=
  let fact (flags : Std.U32) : bald_input_facts.member.GsymMeta := ⟨1#u32,flags,0#u64,0#u64⟩
  let entry (n : Std.Usize) (h : n.val ≠ 0 := by decide) : Option bald_resolve_lazy_table.EntryRef := some ⟨⟨⟨n,by scalar_tac⟩⟩,()⟩
  let facts : Slice bald_input_facts.member.GsymMeta := Slice.from [fact 0x200000#u32,fact 0x600000#u32,fact 0x400000#u32,fact 0xA00000#u32,fact 0x800000#u32] (by scalar_tac)
  let entries : Slice (Option bald_resolve_lazy_table.EntryRef) := Slice.from [entry 1#usize,entry 2#usize,none,entry 3#usize,entry 4#usize] (by scalar_tac)
  match (bald_resolve_extract_walks.lists.list References.table (.Ready (Slice.from [] (by scalar_tac)),facts,entries)
      ⟨alloc.vec.Vec.from [] (by scalar_tac),alloc.vec.Vec.from [] (by scalar_tac),alloc.vec.Vec.from [] (by scalar_tac)⟩).match with
  | .ok (true,out) => some (out.rows.val.map fun p => (p.1.ordinal.inner.val,match p.2 with | .None => 0 | .Weak => 1 | .Common => 2 | .Real => 3),out.references.val.map (·.val))
  | _ => none

/-- The walk that `grouped` returns. -/
abbrev GroupWalk := core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorChain
    (core.iter.traits.iterator.IteratorMap (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV Std.Usize Std.Usize)
      bald_resolve_extract_shadows.DsoShadows.grouped.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2UsizeShared3UsizeTupleUsizeUsizeBool)
    (core.iter.traits.iterator.IteratorMap (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV Std.Usize Std.Usize)
      bald_resolve_extract_shadows.DsoShadows.grouped.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared2UsizeShared3UsizeTupleUsizeUsizeBool))
  bald_resolve_extract_shadows.DsoShadows.grouped.closure_2.Insts.CoreOpsFunctionFnMutTupleShared3TupleUsizeUsizeBoolBool

/-- What is written down for the name 5 with the files 7 and 3 and the object 4. -/
def Written : Option (List (Nat × List Nat)) :=
  match (do
    let c ← bald_resolve_extract_chosen.Chosen.note_group_shadow (σ := Unit) { claims with group_shadows := ⟨[]⟩ } 5#usize 7#usize false
    let c ← c.note_group_shadow 5#usize 3#usize false
    let c ← c.note_group_shadow 5#usize 4#usize true
    ok c.group_shadows.entries).match with
  | .ok l => some (l.map fun e => (e.1.val,e.2.val.map (·.val)))
  | _ => none

/-- The first file with the name 5 is input 2, the first object is input 1, and both stand in one group. -/
def Walked : Option (List (Nat × Nat × Bool)) :=
  let number (l : List Std.U32) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Std.U32 := alloc.vec.Vec.from l h
  let shadows : bald_resolve_extract_shadows.DsoShadows :=
    { original_ir := ⟨[]⟩, plugin_inputs := ⟨[]⟩, native_plugin_references := ⟨[]⟩, plugin_version_aliases := ⟨[]⟩, codegen_version_aliases := ⟨[]⟩,
      first_read_libraries := ⟨[]⟩, first := ⟨[(5#usize,2#usize)]⟩, after_group := ⟨[]⟩, active_inputs := alloc.vec.Vec.from [] (by scalar_tac), regular := ⟨[(5#usize,1#usize)]⟩,
      lto_objects := ⟨0#usize,0#usize⟩, lto_references := ⟨[]⟩, codegen := ⟨[]⟩, needed := ⟨[]⟩ }
  let order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder := ⟨number [1#u32,2#u32,2#u32,3#u32],none,alloc.vec.Vec.from [] (by scalar_tac),number [0#u32,1#u32,2#u32,3#u32],false,false,false,false⟩
  match (do
    let it ← shadows.grouped order
    let (a,it) ← GroupWalk.next it
    let (b,it) ← GroupWalk.next it
    let (c,_) ← GroupWalk.next it
    ok [a,b,c]).match with
  | .ok l => some (l.reduceOption.map fun x => (x.1.val,x.2.1.val,x.2.2))
  | _ => none

/-- The queue of a chunk of symbols behind that of the chunk before it. -/
def Chained : Option (List Nat) :=
  let part (q : bald_resolve_extract_pipeline.bald_resolve_extract_queue.QueueEntry) : Result bald_resolve_extract_seed_inputs.FileSeed := do
    let none_ ← bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default
    bald_resolve_extract_seed_inputs.FileSeed.push none_ q text
  match (do bald_resolve_extract_seed_inputs.FileSeed.append_symbol_hits (← part (References.entry 4#usize false false)) (← part (References.entry 8#usize false false))).match with
  | .ok s => some (s.queue.val.map (·.entry.ordinal.inner.val.val))
  | _ => none

end Queue

abbrev PickFirst := Providers.PickFirst
abbrev PickOnly := Providers.PickOnly
abbrev PickUpgrade := Providers.PickUpgrade
abbrev MemberLoaded := Providers.MemberLoaded
abbrev MemberFrom := Providers.MemberFrom
abbrev SeedFrom := Providers.SeedFrom
abbrev SeedPlain := References.SeedPlain
abbrev SeedUpgrade := References.SeedUpgrade
abbrev SeedHidden := References.SeedHidden
abbrev LateAfter := References.LateAfter
abbrev LateScript := References.LateScript
abbrev LateSplit := References.LateSplit
abbrev SegmentWants := References.SegmentWants
abbrev SegmentPlaces := References.SegmentWants
abbrev DrainWanted := References.DrainWanted
abbrev DrainUnmet := References.DrainUnmet
abbrev WriteKinds := References.WriteKinds
abbrev WriteRaise := References.WriteRaise

abbrev ScanTurns := Queue.Turns
abbrev ScanLeast := Queue.Least
abbrev ScanDrops := Queue.Drops
abbrev ScanWaits := Queue.Waits
abbrev ScanSeen := Queue.Seen
abbrev ScanClear := Queue.Seen
abbrev ScanPass := Queue.Next
abbrev ScanSweep := Queue.Sweeps
abbrev ScanList := Queue.Listed
abbrev ScanFirstly := Queue.First
abbrev ScanPlace := Queue.Rows
abbrev ScriptOpens := Queue.Script
abbrev ScriptHolds := Queue.Script
abbrev ShadowNone := Queue.Shadow
abbrev ShadowRead := Queue.Read
abbrev ShadowLocal := Queue.Read
abbrev PickLate := Queue.Pick
abbrev LaterNext := Queue.Behind
abbrev MemberNew := Queue.Index
abbrev EntryDup := Queue.Twice
abbrev DrainContest := Queue.Contest
abbrev PickLeads := Queue.Leading
abbrev SkipNear := Queue.Near
abbrev DropFirst := Queue.Dropped
abbrev AppendEmpty := Queue.Appended
abbrev LookShard := Queue.Found
abbrev SeedWeak := Queue.Seeded
abbrev SeedAppend := Queue.Chained
abbrev SeedBehind := Queue.Marked
abbrev SeedStrong := Queue.Raised
abbrev ScanGroups := Queue.Grouped
abbrev ListState := Queue.Rowed
abbrev ListCommon := Queue.Rowed
abbrev ShadeLeast := Queue.Written
abbrev ShadeLane := Queue.Walked
abbrev EagerWeak := Queue.Heard
abbrev EagerKeep := Queue.Noted
abbrev WitnessRound := Queue.Cause
abbrev WitnessDrain := Queue.Cause
abbrev TurnSkipped := Queue.Skipped
abbrev GroupReads := Queue.Passed
abbrev GroupReplays := Queue.Replays

end DrainStepCases
