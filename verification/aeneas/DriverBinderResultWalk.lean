import DriverBinderResultStep

/-! Lift the symbol's flag preservation through the actual table, report,
file and shard calls. Successful calls suffice, with no assumptions on
winner selection, report contents or the initial flag. -/
open Aeneas Aeneas.Std Result PartialLoop
namespace bald_resolve_walk.DriverBinderResult
open bald_input_types (ObjectFile)
variable {σ : Type} [Foreign σ] {T R : Type}

/-- A file-level sufficient condition, independent of the shard split. -/
def NoCommon (inputs : Inputs (σ := σ)) : Prop :=
  ∀ f ∈ inputs.files.val, ∀ x ∈ f.symbols.val, x.st_shndx.val ≠ 0xfff2

/-- Alternatively it suffices to exclude COMMON only at indices that
the shard table can supply. Unnumbered local symbols are immaterial. -/
def Numbered (inst : Table (σ := σ) T) (inputs : Inputs (σ := σ)) : Prop :=
  ∀ file f, Slice.index_usize inputs.files file = ok f →
    ∀ t a occ t', inst.number t file a = ok (occ,t') →
      ∀ x, Slice.index_usize f.symbols occ.symbol = ok x → x.st_shndx.val ≠ 0xfff2

variable {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {inputs : Inputs (σ := σ)}
  {t : T} {s : Slice Std.U32} {notes : ShardNotes} {r : R}

private theorem visiting {file a : Std.Usize} {f : ObjectFile (σ := σ)}
    {mask : Option (Slice Bool)} {excludes : Bool}
    (free : Numbered inst inputs) (read : Slice.index_usize inputs.files file = ok f) :
    Gives (visit inst hears inputs (file,f) a (mask,excludes) t s notes r)
      fun out => out.2.2.1.saw_common = notes.saw_common := by
  unfold visit
  refine Gives.step fun (occ,t') numbered => ?_
  refine Gives.step fun (g,back) _ => ?_
  refine Gives.step fun (collision,g',s',notes') ran => ?_
  have same := symbol (free file f read t a occ t' numbered) _ ran
  cases collision
  · exact Gives.ret same
  · exact Gives.step fun _ _ => Gives.ret same

set_option maxRecDepth 4096 in
private theorem in_file {file : Std.Usize} (free : Numbered inst inputs) :
    Gives (walk_file inst hears inputs file t s notes r)
      fun out => out.2.2.1.saw_common = notes.saw_common := by
  unfold walk_file
  refine Gives.step fun ((lo,hi),t') _ => ?_
  dsimp only [uncurry]
  split
  · exact Gives.ret rfl
  refine Gives.step fun f read => ?_
  refine Gives.step fun _ _ => ?_
  refine Gives.step fun mask _ => ?_
  refine Gives.step fun excludes _ => ?_
  unfold walk_file_loop
  refine Gives.loops (fun st => st.2.2.2.1.saw_common = notes.saw_common) ?_ rfl
  rintro ⟨iter,table,sections,n,clashes⟩ inv
  dsimp only [walk_file_loop.body]
  refine Gives.step fun (next,iter') _ => ?_
  cases next
  · exact Gives.ret inv
  · refine Gives.step fun (table',sections',n',clashes') ran => ?_
    have same := visiting free read _ ran
    exact Gives.ret (same.trans inv)

theorem walk_numbered {out : T × Slice Std.U32 × ShardNotes × R}
    (free : Numbered inst inputs) (ran : walk_shard inst hears inputs t s notes r = ok out) :
    out.2.2.1.saw_common = notes.saw_common := by
  revert out
  change Gives (walk_shard inst hears inputs t s notes r)
    fun out => out.2.2.1.saw_common = notes.saw_common
  unfold walk_shard walk_shard_loop
  refine Gives.loops (fun st => st.2.2.2.1.saw_common = notes.saw_common) ?_ rfl
  rintro ⟨iter,table,sections,n,clashes⟩ inv
  dsimp only [walk_shard_loop.body]
  refine Gives.step fun (next,iter') _ => ?_
  cases next
  · exact Gives.ret inv
  · refine Gives.step fun (table',sections',n',clashes') run => ?_
    exact Gives.ret ((in_file free _ run).trans inv)

theorem walk {out : T × Slice Std.U32 × ShardNotes × R}
    (free : NoCommon inputs) (ran : walk_shard inst hears inputs t s notes r = ok out) :
    out.2.2.1.saw_common = notes.saw_common :=
  walk_numbered (fun _ f read _ _ _ _ _ x got => free f (index_mem read) x (index_mem got)) ran

#print axioms walk_numbered
#print axioms walk
end bald_resolve_walk.DriverBinderResult
