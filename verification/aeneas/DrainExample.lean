import SeedExample
import LateLoop

/-! The drain of the queue that `SeedExample` makes, in no particular order of visits. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace SeedExample

def chosen : bald_resolve_extract_chosen.Chosen (σ := Unit) where
  shared_commons := ()
  reasons := none
  causal_only := true
  triggers := none
  read_at := 0#usize
  library_passes := vec []
  drawing := vec []
  followed := vec []
  released_late := false
  missed_late := false
  released_needed := false
  load_at := vec []
  restart_on_conflict := false
  map_walk := ⟨none,none,(),(),0#usize,(),some ⟨[]⟩,none⟩
  group_passes := .Inactive
  weak_definers := ⟨[]⟩
  weak_pairs := vec []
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
  redefined := vec []
  unproved := ⟨vec []⟩
  sweeps := ⟨[]⟩
  group_shadows := ⟨[]⟩
  visit := ⟨0#u32,0#u32,0#u32⟩
  strong_definers := ⟨[]⟩

/-- Input 2 defines the name. -/
def members : core.ops.function.Fn Unit Std.Usize (Option ServeStep.Member) :=
  let row : ServeStep.Member := (list [.StrongDef a],metas,list [some first_])
  let read (i : Std.Usize) : Option ServeStep.Member := if i.val = 2 then some row else none
  ⟨⟨⟨fun _ i => ok (read i)⟩,fun f i => ok (read i,f)⟩,fun _ i => ok (read i)⟩
def extract : core.ops.function.FnMut Unit (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit :=
  ⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩
def busy : bald_resolve_extract_drain.DrainState (σ := Unit) :=
  ⟨table,seed1.queue,vec [(a,.File (0#u32))],list [true,false,false],chosen,(),list [],none⟩
private theorem less_ : UScalar.sub 1#usize 0#usize = ok 1#usize := by
  obtain ⟨z,run,is⟩ := Straight.result (Std.Usize.sub_spec (x := 1#usize) (y := 0#usize) (by decide))
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq (by have := is.1; simp at this ⊢; omega)))
run_def place_ : first_.ordinal.index using key_
run_def input_ : (mem 3#u32).index
run_def drained : bald_resolve_extract_drain.drain_with_threshold 4#usize members names extract .alone () () false busy () using may_, key_, place__run, input__run, less_

/-- **What `whole_exact` says about this drain**: the only reference is a late one, since the object comes after the archive. The drain
serves it at the end, and loads input 2. -/
theorem served : ∃ chosen', ∃ queue : alloc.vec.Vec SeedNeeds.Entry, ∃ causes, bald_resolve_extract_chosen.Chosen.start_drain chosen queue.len = ok chosen' ∧ queue.val = [] ∧
    (∀ W, LateLoop.Visits members names () () false table seed1.queue.val W → W ⟨0#usize,chosen',queue,causes,list [true,false,false]⟩ →
      LateLoop.Drained members names () () false table ⟨0#usize,chosen',queue,causes,list [true,false,false]⟩ seed1.queue.val drained) ∧
    drained.2.live.val = [true,false,true] := by
  obtain ⟨c,queue,causes,begun,kept,all⟩ := LateLoop.whole_exact members names extract () () false (d := busy) rfl ⟨rfl,rfl⟩ drained_run
  exact ⟨c,queue,causes,begun,kept.trans rfl,fun W => all W,by decide⟩

/-! The split of the queue in GNU ld's order of visits. -/
/-- A reference that comes after the first provider, whose group the scan reads again if `again`. -/
def behind (again : Bool) : bald_resolve_extract_queue.QueueEntry := ⟨first_,none,mem 3#u32,false,true,again,false,false,false,false,false⟩
run_def split : bald_resolve_extract_drain.take_late_references (vec [behind false,behind true]) (vec []) false true
/-- The one whose provider the scan has passed for good leaves the queue. -/
theorem one_stays : split.2.2.val = [behind true] := (LateRefs.split_exact split_run).1.trans (by simp [LateRefs.goes,behind,vec])
theorem stays_right : (split.2.2.val.all fun q => !q.after_provider || q.in_group) = true := by
  have := LateRefs.ordered_stays split_run
  rw [List.all_eq_true]
  intro q mem
  specialize this q mem
  cases h : q.after_provider
  · rfl
  · simpa using this h

#print axioms one_stays
#print axioms served
end SeedExample
