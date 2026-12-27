import ResolveWalk
import PartialLoop

/-! The only writes of true to the shard COMMON flag in a symbol visit
are guarded by the symbol's own section index test. -/
open Aeneas Aeneas.Std Result PartialLoop
namespace bald_resolve_walk.DriverBinderResult
open bald_input_types (ObjectFile)
open bald_resolve_types (Global Definition)
variable {σ : Type} [Foreign σ]

theorem index_mem {α : Type} {s : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : x ∈ s.val := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    have eq : x = y := by simpa using h.symm.trans run
    rw [eq,is]
    exact List.getElem_mem inside
  · simp [Slice.index_usize,inside] at h

/-- The TLS branch repacks the global and notes together. Check the flag
on every return from that branch before inspecting the rest of the step. -/
private theorem tls {α : Type}
    {m : Result (bald_global_name.ShortBytes (σ := σ) × Std.U32 × Definition × Std.U8 × Std.U8 ×
      Std.U8 × Std.U8 × bald_resolve_types.LostCopy × Bool × Bool × bald_resolve_types.UniqueState × ShardNotes)}
    {post : α → Prop} {k : _ → Result α} (flag : Bool)
    (one : Gives m fun x => x.2.2.2.2.2.2.2.2.2.2.2.saw_common = flag)
    (two : ∀ x, x.2.2.2.2.2.2.2.2.2.2.2.saw_common = flag → Gives (k x) post) :
    Gives (m >>= k) post := Gives.step fun x h => two x (one x h)

private theorem either {α : Type} {p : Prop} [Decidable p] {a b : Result α} {post : α → Prop}
    (one : Gives a post) (two : Gives b post) : Gives (if p then a else b) post := by
  split <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem symbol {files : Slice (ObjectFile (σ := σ))} {fi i : Std.Usize} {f : ObjectFile (σ := σ)}
    {mask : Option (Slice Bool)} {excludes wrapped : Bool} {g : Global (σ := σ)}
    {policy : bald_resolve_binding.DefinitionPolicy}
    {gidx : bald_resolve_shard_state.ShardGlobalId} {sections : Slice Std.U32} {notes : ShardNotes}
    (free : ∀ x, Slice.index_usize f.symbols i = ok x → x.st_shndx.val ≠ 0xfff2) :
    Gives (resolve_symbol files policy (fi,f) i mask excludes wrapped g gidx sections notes)
      fun out => out.2.2.2.saw_common = notes.saw_common := by
  unfold resolve_symbol
  refine Gives.step fun x read => ?_
  have ne : x.st_shndx ≠ bald_elf_abi.SHN_COMMON := by
    intro eq
    apply free x read
    rw [eq,bald_elf_abi.SHN_COMMON]
    rfl
  have ordinary : bald_elf_abi.Sym.is_common x = ok false := by
    simp [bald_elf_abi.Sym.is_common,ne]
  simp only [ordinary,bind_ok,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible exact Gives.ret rfl
    | with_reducible refine Gives.ret ?_; assumption
    | with_reducible_and_instances refine tls notes.saw_common ?_ (fun _ _ => ?_)
    | with_reducible_and_instances refine Gives.step fun _ _ => ?_
    | with_reducible_and_instances refine either ?_ ?_
    | dsimp only [uncurry]
    | split

#print axioms symbol
end bald_resolve_walk.DriverBinderResult
