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

end DrainStepCases
