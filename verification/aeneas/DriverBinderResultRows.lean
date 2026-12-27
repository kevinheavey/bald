import DriverBinderResultWalk
import SymbolStepCases
import LoopRounds

/-! Exercise a real symbol visit in each branch, changing only SHN_COMMON. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk.DriverBinderResult.Rows
open SymbolStepCases (list file table reports)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def strong (sh : Std.U16) := { SymbolStepCases.symbol 0x10#u8 with st_shndx := sh }

private def object (sh : Std.U16) :=
  { file 0#u32 (strong sh) with origin := ⟨0#u32,0#u32,0#u32⟩ }

private def source (sh : Std.U16) : Inputs (σ := Unit) :=
  ⟨list [object sh] (by simp),list [none],⟨false,false⟩⟩

private def initial : ShardNotes :=
  ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩

private theorem runBind {α β : Type} {m : Result α} {k : α → Result β} {x y}
    (one : m = ok x) (two : k x = ok y) : (m >>= k) = ok y := by
  rw [one,bind_tc_ok,two]

private theorem taken (sh : Std.U16) (b : Bool) (h : sh = if b then 65522#u16 else 1#u16) :
    ∃ out, visit table reports (source sh) (0#usize,object sh) 0#usize (none,false)
      none (list []) initial [] = ok out ∧ out.2.2.1.saw_common = b ∧
      out.1.map (·.rank.val) = some (if b then 2 else 3) ∧ out.2.2.2 = [] := by
  subst sh
  cases b
  all_goals
    apply Exists.intro
    apply And.intro
    · repeat' first
        | with_reducible rfl
        | with_reducible_and_instances apply runBind
        | with_unfolding_all apply runBind
        | with_unfolding_all rfl
        | simp [bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
    · exact ⟨rfl,by with_unfolding_all rfl,rfl⟩

#print axioms taken

private theorem nextRound {α β : Type} {body : α → Result (ControlFlow α β)}
    {x y z} (first : body x = ok (.cont y)) (rest : loop body y = ok z) :
    loop body x = ok z := (LoopRounds.more first).trans rest

/-- A successful one-file, one-name walk in both branches. Changing only
the section index sets the flag and changes the stored global's rank. -/
theorem singleton (sh : Std.U16) (b : Bool) (h : sh = if b then 65522#u16 else 1#u16) :
    ∃ out, walk_shard table reports (source sh) none (list []) initial [] = ok out ∧
      out.2.2.1.saw_common = b ∧
      out.1.map (·.rank.val) = some (if b then 2 else 3) ∧ out.2.2.2 = [] := by
  obtain ⟨⟨t,s,n,r⟩,ran,flag⟩ := taken sh b h
  obtain ⟨i,iv,one⟩ := LoopRounds.number 0#usize 1#usize (by simp)
  have last := LoopRounds.noNumber i 1#usize (by simp [iv])
  refine ⟨(t,s,n,r),?_,flag⟩
  unfold walk_shard walk_shard_loop
  apply nextRound
  · apply runBind one
    apply runBind
    · apply runBind rfl
      apply runBind rfl
      apply runBind rfl
      apply runBind rfl
      apply runBind rfl
      apply nextRound
      · apply runBind one
        apply runBind ran
        rfl
      · apply LoopRounds.last
        apply runBind last
        rfl
    · rfl
  · apply LoopRounds.last
    apply runBind last
    rfl

#print axioms singleton

theorem accepted : NoCommon (source 1#u16) ∧
    bald_elf_abi.Sym.is_common (strong 1#u16) = ok false := by
  refine ⟨?_,by with_unfolding_all rfl⟩
  intro f hf x hx
  change f ∈ [object 1#u16] at hf
  obtain rfl := List.mem_singleton.mp hf
  change x ∈ [strong 1#u16] at hx
  obtain rfl := List.mem_singleton.mp hx
  change 1 ≠ 65522
  decide

theorem rejected : ¬ NoCommon (source 65522#u16) ∧
    bald_elf_abi.Sym.is_common (strong 65522#u16) = ok true :=
  ⟨fun h => h (object 65522#u16) (.head _) (strong 65522#u16) (.head _) rfl,by with_unfolding_all rfl⟩

/-- The weaker table-indexed condition also rejects the changed input.
Use the actual successful walk to refute flag preservation. -/
theorem rejected_numbered : ¬ Numbered table (source 65522#u16) := by
  intro free
  obtain ⟨_,ran,changed,_⟩ := singleton 65522#u16 true rfl
  have eq := changed.symm.trans (walk_numbered free ran)
  cases eq

#print axioms rejected_numbered
#print axioms accepted
#print axioms rejected
end bald_resolve_walk.DriverBinderResult.Rows
