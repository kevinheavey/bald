import ElfReplaceChurn
import ParseRun
import PartialLoop
import MapRun
import RelinkOrder

/-! A relink whose command differs from the cached one in rustc's codegen units only. -/
open Aeneas Aeneas.Std Result ParseRun MapRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
namespace bald_elf_replace_churn
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_input_cache_notes (CachePathView CacheNotesCursor)
open bald_fast_relink_plan (CacheRenamePlan)

/-! ### What the cache has -/

/-- What holds of the state after each of `count` steps. -/
theorem repeated_known {S T : Type} {inst : core.ops.function.Fn T S (Option S)} {step : T} {count state out}
    (run : bald_fast_relink_cache.manifest.repeated inst count state step = ok (some out)) (holds : Nat → S → Prop)
    (first : holds 0 state) (more : ∀ n s t, holds n s → inst.call step s = ok (some t) → holds (n + 1) t) :
    holds count.val out := by
  unfold bald_fast_relink_cache.manifest.repeated bald_fast_relink_cache.manifest.repeated_loop at run
  refine PartialLoop.returns (fun (iter,state) => iter.«end» = count ∧ iter.start.val ≤ count.val ∧ holds iter.start.val state)
    (fun r => ∀ out, r = some out → holds count.val out) ?_ ⟨rfl,by simp,by simpa using first⟩ run out rfl
  rintro ⟨iter,state⟩ r ⟨stop,fits,known⟩ step
  unfold bald_fast_relink_cache.manifest.repeated_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨⟨i,rfl⟩,inside,same,moved⟩ := range_next taken
  · cases ParseRun.same step
    rintro _ ⟨⟩
    rw [stop] at over
    rw [Nat.le_antisymm over fits]
    exact known
  peel step with o1 called
  peel step with flow going
  obtain ⟨next,rfl,rfl⟩ | ⟨rfl,rfl⟩ := ParseRun.tried.mp going
  · cases ParseRun.same step
    exact ⟨same.trans stop,by rw [moved]; rw [stop] at inside; exact inside,by rw [moved]; exact more _ _ _ known called⟩
  · peel step with bad left
    cases ParseRun.same step
    cases ParseRun.same left
    simp

/-- Reading these paths one after the other leads from one place in the cache to another. -/
inductive Paths : CacheNotesCursor → List CachePathView → CacheNotesCursor → Prop where
  | nil {c} : Paths c [] c
  | snoc {a b c paths path} (before : Paths a paths b) (next : CacheNotesCursor.next_path b = ok (some path,c)) :
      Paths a (paths ++ [path]) c

/-- What a path stands for that the cache has beside the inputs. -/
inductive Kind (absent : Absent) (path : Str) : Prop where
  /-- A setting of the environment, which the hash of the command has. -/
  | probe (is : bald_input_cache_notes.environment.is_probe path = ok true)
  | plugin (is : bald_input_cache_notes.null_only.is_marker path = ok true) (told : absent.plugin = true)
  /-- A file of the toolchain, a symbol whose use GNU ld warns of, or what the link took from a library. -/
  | reserved (other : bald_input_cache_notes.null_only.is_marker path = ok false)
      (is : bald_input_cache_notes.null_only.is_reserved path = ok true)
  | warning {text} (is : bald_input_cache_notes.replayed_warning path = ok (some text)) (here : text ∈ absent.warnings.val)
  /-- The link looked for this file in vain. -/
  | missing (here : .Borrowed path ∈ absent.misses.val)

private theorem with_known {absent path next} (run : absent.with path = ok next) :
    Kind next path ∧ ∀ other, Kind absent other → Kind next other := by
  unfold Absent.with at run
  peel run with probe asked
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · cases ParseRun.same run
    exact ⟨.probe (yes ▸ asked),fun _ => id⟩
  peel run with marker marked
  obtain ⟨yes,run⟩ | ⟨no,run⟩ := tested run
  · cases ParseRun.same run
    refine ⟨.plugin (yes ▸ marked) rfl,fun other kind => ?_⟩
    cases kind with
    | probe is => exact .probe is
    | plugin is _ => exact .plugin is rfl
    | reserved other is => exact .reserved other is
    | warning is here => exact .warning is here
    | missing here => exact .missing here
  peel run with reserved kept
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · cases ParseRun.same run
    exact ⟨.reserved (Bool.eq_false_iff.mpr no ▸ marked) (yes ▸ kept),fun _ => id⟩
  peel run with o warned
  cases o with
  | none =>
    dsimp only at run
    peel run with v pushed
    cases ParseRun.same run
    have grown := PartialLoop.pushed _ pushed
    refine ⟨.missing (by simp [grown]),fun other kind => ?_⟩
    cases kind with
    | probe is => exact .probe is
    | plugin is told => exact .plugin is told
    | reserved other is => exact .reserved other is
    | warning is here => exact .warning is here
    | missing here => exact .missing (by simp [grown,here])
  | some text =>
    dsimp only at run
    peel run with v pushed
    cases ParseRun.same run
    have grown := PartialLoop.pushed _ pushed
    refine ⟨.warning warned (by simp [grown]),fun other kind => ?_⟩
    cases kind with
    | probe is => exact .probe is
    | plugin is told => exact .plugin is told
    | reserved other is => exact .reserved other is
    | warning is here => exact .warning is (by simp [grown,here])
    | missing here => exact .missing here

theorem absent_known {cursor count absent rest} (run : decode_absent cursor count = ok (some (absent,rest))) :
    ∃ paths, Paths cursor paths rest ∧ paths.length = count.val ∧ ∀ path ∈ paths, Kind absent path.path := by
  refine repeated_known run (fun n (absent,rest) => ∃ paths, Paths cursor paths rest ∧ paths.length = n ∧
    ∀ path ∈ paths, Kind absent path.path) ⟨[],.nil,rfl,by simp⟩ ?_
  rintro n ⟨absent,rest⟩ ⟨absent1,rest1⟩ ⟨paths,past,length,known⟩ step
  obtain ⟨⟨o,cursor1⟩,read,step⟩ := ParseRun.bind_ok.mp step
  pick step with path is
  subst is
  peel step with absent2 sorted
  cases ParseRun.same step
  obtain ⟨new,old⟩ := with_known sorted
  refine ⟨paths ++ [path],.snoc past read,by simp [length],fun other mem => ?_⟩
  obtain mem | mem := List.mem_append.mp mem
  · exact old _ (known other mem)
  · cases List.mem_singleton.mp mem
    exact new

theorem direct_known {cursor count old} (run : decode_direct cursor count = ok (some old)) :
    ∃ paths rest, Paths cursor paths rest ∧ paths.length = count.val ∧ old.val = paths.map (·.path) ∧
      CacheNotesCursor.is_finished rest = ok true := by
  unfold decode_direct at run
  peel run with o read
  pick run with pair is
  subst is
  obtain ⟨old1,rest⟩ := pair
  peel run with over asked
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr => simp at run
  cases ParseRun.same run
  subst yes
  obtain ⟨paths,past,length,is⟩ := repeated_known read (fun n (old,rest) => ∃ paths, Paths cursor paths rest ∧
    paths.length = n ∧ old.val = paths.map (·.path)) ⟨[],.nil,rfl,by simp [alloc.vec.Vec.with_capacity]⟩ (by
      rintro n ⟨old,rest⟩ ⟨old1,rest1⟩ ⟨paths,past,length,is⟩ step
      obtain ⟨⟨o,cursor1⟩,read,step⟩ := ParseRun.bind_ok.mp step
      pick step with path is1
      subst is1
      peel step with old2 pushed
      cases ParseRun.same step
      have grown := PartialLoop.pushed _ pushed
      exact ⟨paths ++ [path],.snoc past read,by simp [length],by simp [grown,is]⟩)
  exact ⟨paths,rest,past,length,is,asked⟩

/-! ### Which inputs came and went -/

theorem names_exact : Exact (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) := by
  intro a b
  change ok _ = ok _
  congr

omit [Foreign σ] [Calls σ] in
theorem got {V : Type} (names : HashMap Str V) (key : Str) :
    HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq names key = ok (stands names key) :=
  HashMap.get.spec _ _ names _ id (fun _ _ => rfl) fun x => names_exact _ x

/-- `named` has each path under its name, and no name twice. -/
structure Named {N P : Type} [DecidableEq N] (paths : List P) (names : List N) (named : HashMap N P) : Prop where
  known : ∀ (i : Nat) path, paths[i]? = some path → ∃ name_, names[i]? = some name_ ∧ stands named name_ = some path
  sole : ∀ name_ path, stands named name_ = some path → ∃ i : Nat, paths[i]? = some path ∧ names[i]? = some name_
  apart : ∀ (i j : Nat) name_, i < paths.length → j < paths.length → names[i]? = some name_ → names[j]? = some name_ → i = j

theorem named_known {N P : Type} [DecidableEq N] {copy : core.marker.Copy N} {eq : core.cmp.Eq N} {hash : core.hash.Hash N}
    {copy1 : core.marker.Copy P} (exact : Exact eq) {paths : Slice P} {names : Slice N} {named}
    (run : by_name copy eq hash copy1 paths names = ok (some named)) : Named paths.val names.val named := by
  unfold by_name at run
  peel run with start fresh
  cases ParseRun.same fresh
  peel run with start1 fresh
  cases ParseRun.same fresh
  peel run with i sliced
  cases ParseRun.same sliced
  peel run with iter counted
  cases ParseRun.same counted
  unfold by_name_loop at run
  refine PartialLoop.returns (fun (iter,named) => iter.iter.slice = paths ∧ iter.count.val = iter.iter.i ∧
      iter.iter.i ≤ paths.val.length ∧
      (∀ (i : Nat) path, i < iter.iter.i → paths.val[i]? = some path → ∃ name_, names.val[i]? = some name_ ∧ stands named name_ = some path) ∧
      (∀ name_ path, stands named name_ = some path → ∃ i : Nat, i < iter.iter.i ∧ paths.val[i]? = some path ∧ names.val[i]? = some name_) ∧
      ∀ (i j : Nat) name_, i < iter.iter.i → j < iter.iter.i → names.val[i]? = some name_ → names.val[j]? = some name_ → i = j)
    (fun r => ∀ named, r = some named → Named paths.val names.val named) ?_
    ⟨rfl,rfl,by simp,by simp,by simp [stands],by simp⟩ run named rfl
  rintro ⟨iter,named⟩ r ⟨rfl,count,fits,known,sole,apart⟩ step
  unfold by_name_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨path,rfl,here,moved,counts⟩ := enumerated taken
  · cases ParseRun.same step
    rintro _ ⟨⟩
    refine ⟨fun i path at_ => known i path (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_,?_,
      fun i j n a b => apart i j n (Nat.lt_of_lt_of_le a over) (Nat.lt_of_lt_of_le b over)⟩
    intro n path found
    obtain ⟨i,_,at_⟩ := sole n path found
    exact ⟨i,at_⟩
  peel step with name_ indexed
  have place := index_got indexed
  rw [count] at place
  obtain ⟨⟨before,named1⟩,putting,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨before1,looked,putting⟩ := ParseRun.bind_ok.mp putting
  cases ParseRun.same putting
  cases ParseRun.same ((get exact named name_).symm.trans looked)
  obtain ⟨_,step⟩ | ⟨new,step⟩ := tested step
  · cases ParseRun.same step
    simp
  cases ParseRun.same step
  have new : stands named name_ = none := by
    cases found : stands named name_ <;> simp_all [core.option.Option.is_some]
  have put := newest named name_ path
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have fresh {i : Nat} (before : i < iter.iter.i) : iter.iter.slice.val[i]? ≠ none ∧ names.val[i]? ≠ some name_ := by
    have there : i < iter.iter.slice.val.length := Nat.lt_trans before inside
    refine ⟨by simp [there],fun same => ?_⟩
    obtain ⟨n,named_,found⟩ := known i _ before (List.getElem?_eq_getElem there)
    cases same.symm.trans named_
    simp [new] at found
  refine ⟨by rw [moved],by rw [moved,counts,count],by rw [moved]; exact inside,?_,?_,?_⟩
  · intro i other before at_
    rw [moved] at before
    obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
    · obtain ⟨n,named_,found⟩ := known i other earlier at_
      refine ⟨n,named_,?_⟩
      rw [put,ite_eq_right]
      · exact found
      · rintro rfl
        exact (fresh earlier).2 named_
    · cases here.symm.trans at_
      exact ⟨_,place,by rw [put,ite_eq_left rfl]⟩
  · intro n other found
    rw [put] at found
    rw [moved]
    split at found
    · rename_i same
      cases found
      exact ⟨_,Nat.lt_succ_self _,here,same ▸ place⟩
    · obtain ⟨i,before,at_⟩ := sole n other found
      exact ⟨i,Nat.lt_succ_of_lt before,at_⟩
  · intro i j n a b one two
    rw [moved] at a b
    obtain a | rfl := Nat.lt_succ_iff_lt_or_eq.mp a <;> obtain b | rfl := Nat.lt_succ_iff_lt_or_eq.mp b
    · exact apart i j n a b one two
    · cases place.symm.trans two
      exact absurd one (fresh a).2
    · cases place.symm.trans one
      exact absurd two (fresh b).2
    · rfl

/-- A codegen unit of rustc by its name. -/
def IsUnit (path : Str) : Prop := core.str.Str.ends_with core.str.pattern.PatternStr path (toStr ".rcgu.o") = ok true

private theorem unit_known {path text} (run : unit path = ok (.Ok text)) :
    IsUnit path ∧ Str.Insts.AllocBorrowToOwnedString.to_owned path = ok text := by
  unfold unit at run
  peel run with yes asked
  obtain ⟨is,run⟩ | ⟨_,run⟩ := tested run
  · peel run with s owned
    cases ParseRun.same run
    subst is
    exact ⟨asked,owned⟩
  · peel run with s owned
    simp at run

/-- A codegen unit that is in the list. -/
def Unit_ (list : List String) (path : Str) : Prop :=
  IsUnit path ∧ ∃ text ∈ list, Str.Insts.AllocBorrowToOwnedString.to_owned path = ok text

omit [Foreign σ] [Calls σ] in
theorem stepped {T : Type} {iter next : core.slice.iter.Iter T} {o}
    (run : core.slice.iter.IteratorSliceIter.next iter = ok (o,next)) :
    (o = none ∧ iter.slice.val.length ≤ iter.i) ∨
      ∃ x, o = some x ∧ iter.slice.val[iter.i]? = some x ∧ next = ⟨iter.slice,iter.i+1⟩ := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run
  · rename_i inside
    cases ParseRun.same run
    refine .inr ⟨_,rfl,?_,rfl⟩
    simp at inside ⊢
    rw [List.getElem?_eq_getElem inside]
    rfl
  · rename_i outside
    cases ParseRun.same run
    exact .inl ⟨rfl,by simpa using outside⟩

/-- Only codegen units came: inputs under a name that the cached link has not. -/
theorem came_known {current names : Slice Str} {was : HashMap Str Str} {added} (run : came current names was = ok (.Ok added)) :
    ∀ (i : Nat) path name_, current.val[i]? = some path → names.val[i]? = some name_ → stands was name_ = none →
      Unit_ added.val path := by
  unfold came at run
  peel run with i sliced
  cases ParseRun.same sliced
  peel run with iter counted
  cases ParseRun.same counted
  unfold came_loop at run
  refine PartialLoop.returns (fun (iter,added) => iter.iter.slice = current ∧ iter.count.val = iter.iter.i ∧
      ∀ (i : Nat) path name_, i < iter.iter.i → current.val[i]? = some path → names.val[i]? = some name_ →
        stands was name_ = none → Unit_ added.val path)
    (fun r => ∀ added, r = .Ok added → ∀ (i : Nat) path name_, current.val[i]? = some path → names.val[i]? = some name_ →
      stands was name_ = none → Unit_ added.val path) ?_ ⟨rfl,rfl,by simp⟩ run added rfl
  rintro ⟨iter,added⟩ r ⟨rfl,count,known⟩ step
  unfold came_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨path,rfl,here,moved,counts⟩ := enumerated taken
  · cases ParseRun.same step
    rintro _ ⟨⟩ i path n at_
    exact known i path n (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_
  peel step with name_ indexed
  have place := index_got indexed
  rw [count] at place
  peel step with there looked
  obtain ⟨_,search,looked⟩ := ParseRun.bind_ok.mp looked
  cases ParseRun.same ((got was name_).symm.trans search)
  cases ParseRun.same looked
  have more {added1 : alloc.vec.Vec String} (kept : ∀ x, Unit_ added.val x → Unit_ added1.val x)
      (new : stands was name_ = none → Unit_ added1.val path) :
      iter1.iter.slice = iter.iter.slice ∧ iter1.count.val = iter1.iter.i ∧
      ∀ (i : Nat) other n, i < iter1.iter.i → iter.iter.slice.val[i]? = some other → names.val[i]? = some n →
        stands was n = none → Unit_ added1.val other := by
    refine ⟨by rw [moved],by rw [moved,counts,count],fun i other n before at_ named gone => ?_⟩
    rw [moved] at before
    obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
    · exact kept _ (known i other n earlier at_ named gone)
    · cases here.symm.trans at_
      cases place.symm.trans named
      exact new gone
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  · cases ParseRun.same step
    refine more (fun _ => id) fun gone => ?_
    simp [gone] at yes
  · peel step with r1 checked
    peel step with flow going
    obtain ⟨text,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
    · peel step with added1 pushed
      cases ParseRun.same step
      have grown := PartialLoop.pushed _ pushed
      obtain ⟨is,owned⟩ := unit_known checked
      refine more ?_ fun _ => ⟨is,text,by simp [grown],owned⟩
      rintro x ⟨is,text,mem,owned⟩
      exact ⟨is,text,by simp [grown,mem],owned⟩
    · peel step with r2 left
      cases ParseRun.same step
      obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
      cases ParseRun.same left
      simp

/-! ### What is written down of the new names -/

/-- A plan has an input under its old and its new name. The checks of names read this list. -/
def Listed (plan : CacheRenamePlan) (old new : Str) : Prop :=
  ∃ pair ∈ plan.renamed.val, Str.Insts.AllocBorrowToOwnedString.to_owned old = ok pair.1 ∧
    Str.Insts.AllocBorrowToOwnedString.to_owned new = ok pair.2

private theorem record_known {loaded old new plan out} (run : rename_record loaded old new plan = ok (.Ok out)) :
    Listed out old new ∧ ∀ x y, Listed plan x y → Listed out x y := by
  unfold rename_record at run
  peel run with s owned
  peel run with s1 owned1
  peel run with v pushed
  have grown := PartialLoop.pushed _ pushed
  have finish (same : out.renamed = v) : Listed out old new ∧ ∀ x y, Listed plan x y → Listed out x y := by
    refine ⟨⟨(s,s1),by simp [same,grown],owned,owned1⟩,?_⟩
    rintro x y ⟨pair,mem,both⟩
    exact ⟨pair,by simp [same,grown,mem],both⟩
  peel run with s2 bytes
  peel run with o found
  cases o with
  | none =>
    cases ParseRun.same run
    exact finish rfl
  | some entry =>
    dsimp only at run
    peel run with i length
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with s3 text
      simp at run
    peel run with v1 wrote
    peel run with s3 bytes1
    peel run with o1 checked
    peel run with r supplied
    pass run with key is
    peel run with v2 kept
    cases ParseRun.same run
    exact finish rfl

/-- What was done about the fate of an input. -/
structure Followed (fates : HashMap Str (Option Str)) (removed : List String) (plan : CacheRenamePlan) (path : Str) : Prop where
  /-- Only codegen units are gone. -/
  gone : stands fates path = some none → Unit_ removed path
  /-- The plan lists every input that has a new name. -/
  listed : ∀ new, stands fates path = some (some new) → Listed plan path new

theorem followed_known {loaded} {old : Slice Str} {fates plan removed out}
    (run : followed loaded old fates plan = ok (.Ok (removed,out))) : ∀ path ∈ old.val, Followed fates removed.val out path := by
  unfold followed at run
  peel run with iter into
  cases ParseRun.same into
  unfold followed_loop at run
  refine PartialLoop.returns (fun (iter,removed,plan) => iter.slice = old ∧ ∀ (i : Nat) path, i < iter.i → old.val[i]? = some path →
      Followed fates removed.val plan path)
    (fun r => ∀ removed out, r = .Ok (removed,out) → ∀ path ∈ old.val, Followed fates removed.val out path) ?_
    ⟨rfl,by simp⟩ run removed out rfl
  rintro ⟨iter,removed,plan⟩ r ⟨rfl,known⟩ step
  unfold followed_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨path,rfl,here,rfl⟩ := stepped taken
  · cases ParseRun.same step
    rintro _ _ ⟨⟩ path mem
    obtain ⟨i,inside,rfl⟩ := List.getElem_of_mem mem
    exact known i _ (Nat.lt_of_lt_of_le inside over) (List.getElem?_eq_getElem inside)
  peel step with fate looked
  cases ParseRun.same ((got fates path).symm.trans looked)
  have more {removed1 : alloc.vec.Vec String} {plan1} (units : ∀ x, Unit_ removed.val x → Unit_ removed1.val x)
      (kept : ∀ x y, Listed plan x y → Listed plan1 x y) (new : Followed fates removed1.val plan1 path) :
      ∀ (i : Nat) other, i < iter.i + 1 → iter.slice.val[i]? = some other → Followed fates removed1.val plan1 other := by
    intro i other before at_
    obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.mp before
    · have was := known i other earlier at_
      exact ⟨fun h => units _ (was.gone h),fun new h => kept _ _ (was.listed new h)⟩
    · cases here.symm.trans at_
      exact new
  rcases found : stands fates path with _ | _ | new <;> rw [found] at step
  · cases ParseRun.same step
    exact ⟨rfl,more (fun _ => id) (fun _ _ => id) ⟨by simp [found],by simp [found]⟩⟩
  · peel step with r1 checked
    peel step with flow going
    obtain ⟨text,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
    · peel step with removed1 pushed
      cases ParseRun.same step
      have grown := PartialLoop.pushed _ pushed
      obtain ⟨is,owned⟩ := unit_known checked
      refine ⟨rfl,more ?_ (fun _ _ => id) ⟨fun _ => ⟨is,text,by simp [grown],owned⟩,by simp [found]⟩⟩
      rintro x ⟨is,text,mem,owned⟩
      exact ⟨is,text,by simp [grown,mem],owned⟩
    · peel step with r2 left
      cases ParseRun.same step
      obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
      cases ParseRun.same left
      simp
  · peel step with r1 checked
    peel step with flow going
    obtain ⟨plan1,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
    · cases ParseRun.same step
      obtain ⟨one,kept⟩ := record_known checked
      refine ⟨rfl,more (fun _ => id) kept ⟨by simp [found],fun new1 is => ?_⟩⟩
      cases found.symm.trans is
      exact one
    · peel step with r2 left
      cases ParseRun.same step
      obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
      cases ParseRun.same left
      simp

/-! ### The order of the inputs that stay -/

private theorem retained_known {N P : Type} [DecidableEq N] {copy : core.marker.Copy N} {eq : core.cmp.Eq N}
    {hash : core.hash.Hash N} (exact : Exact eq) {names : Slice N} {other : HashMap N P} {out}
    (run : retained copy eq hash names other = ok out) :
    out.val = names.val.filter fun name_ => (stands other name_).isSome := by
  unfold retained at run
  peel run with iter into
  cases ParseRun.same into
  unfold retained_loop at run
  refine PartialLoop.returns (fun (iter,out) => iter.slice = names ∧
      out.val = (names.val.take iter.i).filter fun name_ => (stands other name_).isSome)
    (fun out => out.val = names.val.filter fun name_ => (stands other name_).isSome) ?_ ⟨rfl,by simp⟩ run
  rintro ⟨iter,out⟩ r ⟨rfl,known⟩ step
  unfold retained_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,over⟩ | ⟨name_,rfl,here,rfl⟩ := stepped taken
  · cases ParseRun.same step
    simpa [List.take_of_length_le over] using known
  peel step with there looked
  obtain ⟨_,search,looked⟩ := ParseRun.bind_ok.mp looked
  cases ParseRun.same ((get exact other name_).symm.trans search)
  cases ParseRun.same looked
  have more : iter.slice.val.take (iter.i + 1) = iter.slice.val.take iter.i ++ [name_] := by
    rw [List.take_add_one,here]
    rfl
  obtain ⟨yes,step⟩ | ⟨no,step⟩ := tested step
  · peel step with out1 pushed
    cases ParseRun.same step
    have grown := PartialLoop.pushed _ pushed
    exact ⟨rfl,by rw [more,List.filter_append,← known,grown]; simp [yes]⟩
  · cases ParseRun.same step
    exact ⟨rfl,by rw [more,List.filter_append,← known]; simp [no]⟩

private theorem equal : ∀ {xs ys : List Str}, xs.length = ys.length →
    List.allM (fun (x,y) => (core.cmp.PartialEqShared core.cmp.PartialEqStr).eq x y) (List.zip xs ys) = ok true → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, run => by
    simp only [List.zip_cons_cons,List.allM] at run
    peel run with b same
    cases ParseRun.same ((names_exact x y).symm.trans same)
    by_cases is : x = y
    · simp only [is,decide_true] at run
      rw [is,equal (by simpa using h) run]
    · simp only [is,decide_false] at run
      exact absurd (ParseRun.same (show ok false = ok true from run)) (by simp)

/-- Two inputs of both commands that swapped their places are `.rlib`s with nothing in common. -/
def Ordered (old now : List Str) (paths : HashMap Str Str) : Prop := ∀ x y, RelinkOrder.Before old x y → RelinkOrder.Before now y x →
  RelinkOrder.IsRlib x ∧ RelinkOrder.IsRlib y ∧ RelinkOrder.Independent paths y x

theorem ordered_known {old now : Slice Str} {was is : HashMap Str Str} (single : old.val.Nodup) (single1 : now.val.Nodup)
    (mine : ∀ name_ ∈ old.val, (stands was name_).isSome) (theirs : ∀ name_ ∈ now.val, (stands is name_).isSome)
    (run : same_order old now was is = ok (.Ok ())) : Ordered old.val now.val is := by
  unfold same_order at run
  peel run with old1 left
  peel run with now1 right
  peel run with same compared
  have left := retained_known names_exact left
  have right := retained_known names_exact right
  intro x y before after
  have one := RelinkOrder.member before
  have two := RelinkOrder.member after
  have before : RelinkOrder.Before old1.val x y := by rw [left]; exact RelinkOrder.before_filter (theirs x two.2) (theirs y two.1) before
  have after : RelinkOrder.Before now1.val y x := by rw [right]; exact RelinkOrder.before_filter (mine y one.2) (mine x one.1) after
  have alone : old1.val.Nodup := by rw [left]; exact single.filter _
  have alone1 : now1.val.Nodup := by rw [right]; exact single1.filter _
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · subst yes
    unfold alloc.vec.partial_eq.PartialEqVec.eq at compared
    obtain ⟨length,compared⟩ | ⟨_,compared⟩ := tested compared
    · rw [equal length compared] at before
      exact (RelinkOrder.not_both alone1 before after).elim
    · simp at compared
  · exact RelinkOrder.reordered_known (by simpa [alloc.vec.Vec.deref] using alone) (by simpa [alloc.vec.Vec.deref] using alone1) run
      (by simpa [alloc.vec.Vec.deref] using before) (by simpa [alloc.vec.Vec.deref] using after)

/-! ### The whole -/

/-- Paths and their stable names. -/
def Stable (paths names : List Str) : Prop :=
  List.Forall₂ (fun path name_ => ∃ own, bald_input_name.stable_input_name path = ok own ∧
    alloc.borrow.Cow.deref Str.Insts.AllocBorrowToOwnedString own = ok name_) paths names

omit [Foreign σ] [Calls σ] in
private theorem flat {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

private theorem appended {T : Type} {v w out : alloc.vec.Vec T}
    (run : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v w = ok out) : out.val = v.val ++ w.val := by
  obtain ⟨_,into,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same into
  refine PartialLoop.returns (fun (out,iter) => v.val ++ w.val = out.val ++ iter.val) (fun out => out.val = v.val ++ w.val) ?_
    rfl run
  rintro ⟨out,iter⟩ r whole step
  obtain ⟨⟨o,rest⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  replace taken : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (o,rest) := taken
  unfold alloc.vec.into_iter.IteratorIntoIter.next at taken
  split at taken <;> cases ParseRun.same taken
  · cases ParseRun.same step
    simpa [‹iter.val = []›] using whole.symm
  · peel step with out1 pushed
    cases ParseRun.same step
    have grown := PartialLoop.pushed _ pushed
    simpa [grown,‹iter.val = _›] using whole

omit [Foreign σ] [Calls σ] in
private theorem mapped_ok {T E F O : Type} {inst : core.ops.function.FnOnce O E F} {r : core.result.Result T E} {op} {x}
    (run : core.result.Result.map_err inst r op = ok (.Ok x)) : r = .Ok x := by
  cases r with
  | Ok v => cases ParseRun.same run; rfl
  | Err e =>
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp run
    simp at h

theorem proved_known {par cache inputs x} (run : proved par cache inputs = ok (.Ok x)) :
    bald_fast_relink_cache.foreign_relink_manifest par cache inputs = ok (.Ok x) := by
  unfold proved at run
  peel run with r asked
  rw [asked,mapped_ok run]

omit [Foreign σ] [Calls σ] in
private theorem sliced {T U F : Type} {fn : core.ops.function.FnMut F T U} {f : F} {s : Slice T} {out : alloc.vec.Vec U}
    (still : ∀ {x o f'}, fn.call_mut f x = ok (o,f') → f' = f)
    (run : (do
      let i ← core.slice.Slice.iter s
      let m ← Iterator.map.default (IteratorSliceIter T) fn i f
      Iterator.collect.default (IteratorMap (IteratorSliceIter T) fn) (core.iter.traits.collect.FromIteratorVec U) m) = ok out) :
    List.Forall₂ (fun x y => fn.call_mut f x = ok (y,f)) s.val out.val := by
  peel run with i start
  cases ParseRun.same start
  peel run with m mapped
  cases ParseRun.same mapped
  obtain ⟨_,into,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same into
  obtain ⟨list,gathered,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨ys,made,whole⟩ := collected (fn := fn) still (Iterator.Yields.ofSlice s 0) gathered
  rw [List.reverse_nil,List.nil_append] at whole
  split at run
  case' isFalse => simp at run
  rw [← ParseRun.same run,alloc.vec.Vec.from_val,whole]
  simpa using made

theorem stable_known {paths : Slice Str} {owned names} (one : stable_names paths = ok owned)
    (two : borrowed owned.deref = ok names) : Stable paths.val names.val := by
  have first := sliced (fun h => by obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h; cases ParseRun.same h; rfl) one
  have second := sliced (fun h => by obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h; cases ParseRun.same h; rfl) two
  rw [flat] at second
  refine joined first second fun path own name_ a b => ?_
  obtain ⟨_,a,h⟩ := ParseRun.bind_ok.mp a
  cases ParseRun.same h
  obtain ⟨_,b,h⟩ := ParseRun.bind_ok.mp b
  cases ParseRun.same h
  exact ⟨own,a,b⟩

/-- Inputs with stable names of their own have paths of their own. -/
private theorem distinct {paths names : List Str} {named : HashMap Str Str} (stable : Stable paths names)
    (known : Named paths names named) : paths.Nodup := by
  refine List.nodup_iff_injective_get.mpr fun a b same => Fin.ext ?_
  have fits (i : Fin paths.length) : i.val < names.length := by rw [← stable.length_eq]; exact i.isLt
  obtain ⟨_,x,x1⟩ := stable.get a.isLt (fits a)
  obtain ⟨_,y,y1⟩ := stable.get b.isLt (fits b)
  simp only [List.get_eq_getElem] at x x1 y y1 same
  rw [same] at x
  cases ParseRun.same (x.symm.trans y)
  have eq := ParseRun.same (x1.symm.trans y1)
  exact known.apart a b _ a.isLt b.isLt (List.getElem?_eq_getElem (fits a)) (by rw [eq]; exact List.getElem?_eq_getElem (fits b))

/-- Names of inputs that were found by their names. -/
private theorem alone {paths names : List Str} {named : HashMap Str Str} (stable : Stable paths names)
    (known : Named paths names named) : names.Nodup ∧ ∀ name_ ∈ names, (stands named name_).isSome := by
  have length := stable.length_eq
  constructor
  · refine List.nodup_iff_injective_get.mpr fun a b same => Fin.ext ?_
    have h : names[a.val]? = names[b.val]? := by
      rw [List.getElem?_eq_getElem a.isLt,List.getElem?_eq_getElem b.isLt]
      exact congrArg some same
    exact known.apart a b _ (by rw [length]; exact a.isLt) (by rw [length]; exact b.isLt) (List.getElem?_eq_getElem a.isLt)
      (h.symm.trans (List.getElem?_eq_getElem a.isLt))
  · intro name_ mem
    obtain ⟨i,inside,rfl⟩ := List.getElem_of_mem mem
    obtain ⟨n,here,found⟩ := known.known i _ (List.getElem?_eq_getElem (by rw [length]; exact inside))
    rw [List.getElem?_eq_getElem inside] at here
    cases here
    simp [found]

/-- The command is that of the cached link, `record`, but for its codegen units. -/
def SameUnits (loaded : bald_input_cache_format.Loaded) (now : bald_cache_metadata_types.ArgumentIdentity) (record : Record) : Prop :=
  ∃ command strict, bald_input_cache_format.Loaded.recorded_command loaded = ok command ∧
    bald_input_cache_format.recorded.RecordedCommand.strict command = ok (some strict) ∧
    core.num.nonzero.NonZero.get core.num.nonzero.ZeroablePrimitiveU64 strict = ok record.strict ∧
    bald_cache_metadata_types.ArgumentIdentity.churn_args_hash now = ok record.churn ∧ record.churn ≠ 0#u64

/-- How the inputs of the cached command, `old`, became those of `current`. -/
structure Pairs (old current : List Str) (fates : HashMap Str (Option Str)) (plan : CacheRenamePlan) (removed added : List String)
    (old_names now_names : List Str) (was now : HashMap Str Str) : Prop where
  stable : Stable old old_names ∧ Stable current now_names
  named : Named old old_names was ∧ Named current now_names now
  apart : old.Nodup
  order : Ordered old_names now_names now
  followed : ∀ path ∈ old, Followed fates removed plan path
  came : ∀ (i : Nat) path name_, current[i]? = some path → now_names[i]? = some name_ → stands was name_ = none → Unit_ added path

/-- A relink with other codegen units goes ahead only if the rest of the command is the same, no plugin saw
the inputs and all that is left of them was proved. The premises of `RelinkJoin.churn_allowed` are among
these: `fates` pairs the inputs, and the ones to prove are `churned files fates`. -/
theorem units_known {par cache previous current changes} (run : churned_paths par cache previous current = ok (.Ok changes)) :
    ∃ loaded now record region decoded files cursor absent rest old,
      bald_input_cache_state.CacheRead.loaded cache = ok (some loaded) ∧ bald_input_cache_state.args_identity cache = ok (some now) ∧
      previous = some record ∧ SameUnits loaded now record ∧ bald_input_cache_state.CacheRead.chroot cache = ok none ∧
      bald_input_cache_format.Loaded.Insts.CoreOpsDerefDerefNotesRegion.deref loaded = ok region ∧
      bald_input_cache_notes.NotesRegion.decode_notes region = ok (some decoded) ∧
      bald_fast_relink_cache.manifest.decode_files decoded.cursor decoded.counts.notes = ok (some (files,cursor)) ∧
      (∃ paths, Paths cursor paths rest ∧ paths.length = decoded.counts.misses.val ∧ ∀ path ∈ paths, Kind absent path.path) ∧
      absent.plugin = false ∧
      (∃ paths rest1, Paths rest paths rest1 ∧ paths.length = decoded.counts.direct_inputs.val ∧ old = paths.map (·.path) ∧
        CacheNotesCursor.is_finished rest1 = ok true) ∧
      ∃ (names : Slice Str) (old1 : Slice Str) (now1 : HashMap Str Str) (fates : HashMap Str (Option Str)) (plan : CacheRenamePlan)
          (now_names : List Str) (was : HashMap Str Str) (removed added : alloc.vec.Vec String) (left : alloc.vec.Vec bald_fast_relink_plan.input.FileCheck)
          (changed : alloc.vec.Vec bald_fast_relink_plan.ChangedInput) (direct : alloc.vec.Vec String),
        old1.val = old ∧
        bald_fast_relink_cache.manifest.fates (Shared0T.Insts.CoreMarkerCopy Str) (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
          (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
          (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) old1 names now1 = ok fates ∧
        Pairs old current.val fates plan removed.val added.val names.val now_names was now1 ∧
        bald_fast_relink_cache.manifest.churned files fates = ok left ∧
        bald_fast_relink_cache.foreign_relink_manifest par cache ⟨left,absent.misses,absent.warnings,some plan,false⟩ =
          ok (.Ok (changes.cache,changed)) ∧
        (∃ more, read_all par added.deref = ok (.Ok more) ∧ changes.files.val = changed.val ++ more.val) ∧
        changes.churn = some ⟨direct,removed,added⟩ := by
  unfold churned_paths at run
  peel run with o read
  peel run with r supplied
  pass run with loaded is
  subst is
  cases ParseRun.supplied supplied
  peel run with o1 read1
  peel run with r1 supplied
  pass run with now is
  subst is
  cases ParseRun.supplied supplied
  peel run with r2 supplied
  pass run with record is
  subst is
  cases ParseRun.supplied supplied
  peel run with churn hashed
  peel run with rename hashed1
  peel run with command recorded
  peel run with strict recorded1
  peel run with units asked
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr =>
    peel run with s text
    simp at run
  subst yes
  peel run with root rooted
  obtain ⟨_,run⟩ | ⟨free,run⟩ := tested run
  · peel run with s text
    simp at run
  have free : root = none := by cases root <;> simp_all [core.option.Option.is_some]
  subst free
  peel run with region entered
  peel run with o4 opened
  peel run with r3 supplied
  pass run with decoded is
  subst is
  cases ParseRun.supplied supplied
  peel run with o5 filed
  peel run with r4 supplied
  pass run with pair is
  subst is
  cases ParseRun.supplied supplied
  obtain ⟨files,cursor⟩ := pair
  peel run with o6 missed
  peel run with r5 supplied
  pass run with pair is
  subst is
  cases ParseRun.supplied supplied
  obtain ⟨absent,rest⟩ := pair
  obtain ⟨_,run⟩ | ⟨plugin,run⟩ := tested run
  · peel run with s text
    simp at run
  peel run with o7 named
  peel run with r6 supplied
  pass run with old is
  subst is
  cases ParseRun.supplied supplied
  peel run with old_stable one
  peel run with now_stable two
  peel run with old_names one1
  peel run with now_names two1
  peel run with o8 paired
  peel run with r7 supplied
  pass run with was is
  subst is
  cases ParseRun.supplied supplied
  peel run with o9 paired1
  peel run with r8 supplied
  pass run with is_ is
  subst is
  cases ParseRun.supplied supplied
  peel run with r9 ordered
  pass run with _u is
  subst is
  peel run with fates fated
  peel run with hash hashed2
  peel run with r10 recording
  pass run with pair is
  subst is
  obtain ⟨removed,plan⟩ := pair
  peel run with r11 coming
  pass run with added is
  subst is
  peel run with left leaving
  peel run with r13 proving
  pass run with pair is
  subst is
  obtain ⟨cache_plan,changed⟩ := pair
  peel run with r14 reading
  pass run with more is
  subst is
  peel run with all extended
  peel run with i sliced1
  peel run with m mapped
  peel run with direct gathered
  cases ParseRun.same run
  have stable := stable_known one one1
  have stable1 := stable_known two two1
  have pairs := named_known names_exact paired
  have pairs1 := named_known names_exact paired1
  have followed := followed_known recording
  have come := came_known coming
  have order := ordered_known (by rw [flat] at stable ⊢; exact (alone stable (by simpa [flat] using pairs)).1)
    (by rw [flat] at stable1 ⊢; exact (alone stable1 (by simpa [flat] using pairs1)).1)
    (by rw [flat] at stable ⊢; exact (alone stable (by simpa [flat] using pairs)).2)
    (by rw [flat] at stable1 ⊢; exact (alone stable1 (by simpa [flat] using pairs1)).2) ordered
  simp only [flat] at stable stable1 pairs pairs1 come followed order
  refine ⟨loaded,now,record,region,decoded,files,cursor,absent,rest,old.val,read,read1,rfl,?same,rooted,entered,opened,filed,
    absent_known missed,by simpa using plugin,direct_known named,old_names.deref,_,_,fates,plan,now_names.val,was,removed,added,left,changed,direct,flat old,
    fated,?pairs,leaving,proved_known proving,⟨more,reading,appended extended⟩,rfl⟩
  case pairs =>
    rw [flat]
    exact ⟨⟨stable,stable1⟩,⟨pairs,pairs1⟩,distinct stable pairs,order,followed,come⟩
  · unfold only_units_differ at asked
    obtain ⟨some_,asked⟩ | ⟨_,asked⟩ := tested asked
    case' inr => simp at asked
    obtain ⟨_,asked⟩ | ⟨_,asked⟩ := tested asked
    case' inr => simp at asked
    peel asked with same compared
    obtain ⟨yes,asked⟩ | ⟨_,asked⟩ := tested asked
    case' inr => simp at asked
    subst yes
    have same : record.churn = churn := by simpa using asked
    cases strict with
    | none => simp [core.option.Option.is_some_and] at compared
    | some strict =>
      peel compared with word got
      have : word = record.strict := by simpa using compared
      refine ⟨command,strict,recorded,recorded1,this ▸ got,same ▸ hashed,?_⟩
      rw [same]
      simpa using some_

#print axioms named_known
#print axioms came_known
#print axioms followed_known
#print axioms ordered_known
/-- What Bald calls hands over the inputs that the command names. -/
theorem churned_known {par cache previous inputs changes} (run : churned par cache previous inputs = ok (.Ok changes)) :
    ∃ current, churned_paths par cache previous current = ok (.Ok changes) := by
  unfold churned at run
  peel run with first asked
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with paths direct
    peel run with current gathered
    exact ⟨current,run⟩
  · peel run with s text
    simp at run

#print axioms units_known
#print axioms churned_known
end bald_elf_replace_churn
