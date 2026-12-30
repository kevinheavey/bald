import RequiredNames
import RetainedLibrary
import SkippedLibraries

/-! Examples for `settled`, `skipping`, `settles`, `settles_open` and `reports`, so that their assumptions can hold together: an import was bound to the first of three libraries, which `--as-needed` left out.
Of the other two, only the last has the name. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace bald_dso_selection_policy
open bald_resolve_types (Global)
open bald_input_types (DsoId)
open bald_dynamic (SharedObject)
open bald_dso_definitions (DsoSym)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Example
set_option maxRecDepth 8192

/-- A world in which a library has the names, if any, that it has as a library with versions. A short name is its text. -/
inductive World : Type

local instance kinds : Foreign World := ⟨Unit,Slice Std.U8⟩

/-- The absolute symbol that `DsoByHand` has, too. -/
def symbol : DsoSym := ⟨0#u8,false,false,false,1#u8,false,0xfff1#u16,4#u64,7#u64,none⟩

/-- What a library has for the name. -/
def has (u : SharedObject (σ := World)) : Option DsoSym := if u.has_version_definitions then some symbol else none

/-- An iterator gives one list. -/
private theorem once {I T : Type} {next : I → Result (Option T × I)} {i : I} {xs : List T} (one : IteratorStream.Reads next i xs) :
    ∀ {ys}, IteratorStream.Reads next i ys → xs = ys := by
  induction one with
  | nil stop =>
    intro ys two
    cases two with
    | nil _ => rfl
    | cons step _ => rw [stop] at step; simp at step
  | cons step _ ih =>
    intro ys two
    cases two with
    | nil stop => rw [step] at stop; simp at stop
    | cons again rest =>
      rw [step] at again
      simp only [ok.injEq,Prod.mk.injEq,Option.some.injEq] at again
      obtain ⟨rfl,rfl⟩ := again
      rw [ih rest]

open Classical in
/-- `first_definition` as `first_exact` describes it. -/
noncomputable def search {K T I : Type} (into : core.iter.traits.collect.IntoIterator T (K × SharedObject (σ := World)) I) (dsos : T) :
    Result (Option (K × DsoSym)) :=
  if h : ∃ it xs, into.into_iter dsos = ok it ∧ IteratorStream.Reads into.iteratorInst.next it xs then
    ok (h.choose_spec.choose.findSome? fun x => (has x.2).map (x.1,·)) else fail .undef

noncomputable local instance calls : Calls World := ⟨fun into dsos _ => search into dsos,fun n => ok n⟩

/-- The name `f`. -/
def x : Slice Std.U8 := .from [102#u8] (by simp; scalar_tac)

theorem searches (dsos : List (SharedObject (σ := World))) : Searches dsos x has := by
  intro I inst it xs reads _
  have h : ∃ it' xs, (core.iter.traits.collect.IntoIterator.Blanket inst).into_iter it = ok it' ∧ IteratorStream.Reads inst.next it' xs := ⟨it,xs,rfl,reads⟩
  show search _ _ = _
  unfold search
  rw [dite_eq_left h]
  obtain ⟨start,all⟩ := h.choose_spec.choose_spec
  have same : it = h.choose := by simpa [core.iter.traits.collect.IntoIterator.Blanket] using start
  have reads' : IteratorStream.Reads inst.next h.choose xs := by rw [← same]; exact reads
  rw [once all reads']

def library (defines : Bool) : SharedObject (σ := World) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := defines
  «name» := ""
  soname := alloc.vec.Vec.new _
  defs := ()
  strong_undefs := alloc.vec.Vec.new _
  extraction_resolved := ⟨[]⟩
  needed := alloc.vec.Vec.new _
  audit := alloc.vec.Vec.new _
  runpath := alloc.vec.Vec.new _
  refs := alloc.vec.Vec.new _
  as_needed := false
  common_checked := false
  indirect := false
  archive_mode := none
  copy_needed := false
  copied_dependency := false
  is_pie := false
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  sections := ⟨0#u8,false,.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

private theorem step_ {α : Type} {β : Type} {m : Result α} {f : α → Result β} {y : α} (h : m = ok y) (k : ∃ z, f y = ok z) : ∃ z, Std.bind m f = ok z := by
  obtain ⟨z,is⟩ := k
  exact ⟨z,by rw [h]; simpa using is⟩

private theorem below_ {n : Std.U32} (low : n.val ≤ 2) : n < core.num.U32.MAX := by
  have : U32.rMax = 4294967295 := by simp [U32.rMax]
  simp [core.num.U32.MAX,this]
  omega

def libraries : Slice (SharedObject (σ := World)) := .from [library true,library false,library true] (by simp; scalar_tac)
def left : Slice DsoId := .from [1#u32,2#u32] (by simp; scalar_tac)

/-- An import of `f` from the first library. -/
def wanted : Global (σ := World) := ⟨x,1#u32,.Dynamic 1#u32 1#u8 4#u64 false,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

/-- The import is bound to the first library. -/
private theorem own : bald_resolve_types.DynamicSource.dso 1#u32 = ok (some (0#u32 : Std.U32)) := by
  unfold bald_resolve_types.DynamicSource.dso
  rw [ite_eq_right (show ¬ (1#u32 : Std.U32) = 0#u32 by decide)]
  first
    | rfl
    | (obtain ⟨z,run,is,_⟩ := Straight.result (Std.U32.sub_spec (x := 1#u32) (y := 1#u32) (by simp))
       have : z = 0#u32 := UScalar.eq_of_val_eq (by simpa using is)
       rw [this] at run
       exact (Straight.pass run _).trans (Straight.pass (x := (0#u32 : Std.U32)) rfl _))

end Example
open Example
attribute [local instance] Example.kinds Example.calls

/-- **The assumptions of `settled` hold together.** In this link, the import goes to the third library. -/
theorem Example.settled_holds : ∃ out, selected_metadata libraries wanted left false = ok out ∧ (show Std.U32 from out.1).val = 3 := by
  have all : libraries.val = [library true,library false,library true] := Slice.from_val _ _
  have rest : left.val = [1#u32,2#u32] := Slice.from_val _ _
  have inside : ∀ id ∈ left.val, place id < libraries.val.length := by
    rw [all,rest]; intro id mem
    rcases List.mem_pair.mp mem with rfl | rfl <;> decide
  obtain ⟨out,ran⟩ : ∃ out, selected_metadata libraries wanted left false = ok out := by
    obtain ⟨it,o,mapped_,first_,what⟩ := searched inside (searches libraries.val)
    have gone : core.option.Option.is_some_and selected_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleDsoIdBool (some (0#u32 : Std.U32)) left = ok false := by
      refine (contains_ok left (0#u32 : Std.U32)).trans ?_
      rw [rest]; rfl
    unfold selected_metadata
    simp only [wanted,Bool.false_eq_true,ite_false]
    refine step_ own (step_ gone ?_)
    simp only [Bool.false_eq_true,ite_false]
    refine step_ (y := ⟨left,0⟩) rfl (step_ mapped_ (step_ (y := x) rfl (step_ first_ ?_)))
    rcases what with ⟨rfl,none_⟩ | ⟨k,id,u,d,rfl,at_,_,yes,_⟩
    · rw [all,rest] at none_
      have := none_ (2#u32 : Std.U32) (by simp) (library true) rfl
      simp [has,library] at this
    · have small : id = (1#u32 : Std.U32) ∨ id = (2#u32 : Std.U32) := by
        have := List.mem_of_getElem? at_
        rw [rest] at this
        exact List.mem_pair.mp this
      have source : ∃ s, bald_resolve_types.DynamicSource.provider id = ok s := by
        have low : (show Std.U32 from id).val ≤ 2 := by rcases small with rfl | rfl <;> decide
        unfold bald_resolve_types.DynamicSource.provider
        refine step_ (y := id) rfl ?_
        first
          | exact step_ (y := Std.U32.wrapping_add (show Std.U32 from id) 1#u32) rfl ⟨_,rfl⟩
          | (obtain ⟨z,run,_⟩ := Straight.result (Std.U32.add_spec (x := (show Std.U32 from id)) (y := 1#u32) (by
               rw [show (1#u32 : Std.U32).val = 1 from rfl]; scalar_tac))
             refine step_ (y := ()) ?_ (step_ (y := z) run ⟨_,rfl⟩)
             have room := below_ low
             have room : id < core.num.U32.MAX := room
             simp [massert,room])
      obtain ⟨s,source⟩ := source
      have kind : ∃ t, bald_dso_definitions.DsoSym.import_type d = ok t := by
        unfold bald_dso_definitions.DsoSym.import_type
        split <;> exact ⟨_,rfl⟩
      obtain ⟨t,kind⟩ := kind
      dsimp only
      exact step_ source (step_ kind ⟨_,rfl⟩)
  refine ⟨out,ran,?_⟩
  have takes := settled inside (by rw [all]; decide) (show wanted.def = .Dynamic 1#u32 1#u8 4#u64 false from rfl) (show _ = ok x from rfl) (searches _)
    (by rw [rest]; simp [place])
    ⟨(0#u32 : Std.U32),library true,symbol,by simp [Bound,place],by simp [all,place],rfl,by simp [importType,symbol,bald_elf_types.STT_GNU_IFUNC],
      fun y less => absurd less (Nat.not_lt_zero _)⟩ ran
  rw [all,rest] at takes
  rcases takes with ⟨_,_,none_⟩ | ⟨k,id,u,d,at_,lib,yes,source,_,_⟩
  · have := none_ (2#u32 : Std.U32) (by simp) (library true) rfl
    simp [has,library] at this
  · rcases k with _ | _ | k
    · cases (Option.some.inj at_ : (1#u32 : Std.U32) = id)
      cases (Option.some.inj lib : library false = u)
      simp [has,library] at yes
    · cases (Option.some.inj at_ : (2#u32 : Std.U32) = id)
      rw [source]; rfl
    · simp at at_

/-- **The assumptions of `skipping` hold together.** Bald may leave the second library out, which hasn't the name. -/
theorem Example.skipping_holds : selected_metadata libraries wanted (.from [2#u32] (by simp; scalar_tac)) false = selected_metadata libraries wanted left false := by
  have all : libraries.val = [library true,library false,library true] := Slice.from_val _ _
  refine skipping (skipped := [(1#u32 : Std.U32)]) (text := x) (has := has) (by rw [Slice.from_val]; exact Slice.from_val _ _) ?_ rfl (searches _) ⟨?_,?_⟩ ?_
  · rw [all,show left.val = [1#u32,2#u32] from Slice.from_val _ _]
    intro id mem
    rcases List.mem_pair.mp mem with rfl | rfl <;> decide
  · intro id mem u at_
    obtain rfl := List.mem_singleton.mp mem
    rw [all] at at_
    cases (Option.some.inj at_ : library false = u)
    rfl
  · intro _ id mem u at_
    obtain rfl := List.mem_singleton.mp mem
    rw [all] at at_
    cases (Option.some.inj at_ : library false = u)
    rfl
  · intro source kind size weak is
    refine .inr fun id mem own => ?_
    obtain rfl := List.mem_singleton.mp mem
    cases is
    simp [Bound,place] at own

/-- The second library, which Bald skips, hasn't the name. -/
theorem Example.idle : Idle libraries x has (left.val.take (1#usize : Std.Usize).val) (left.val.drop (1#usize : Std.Usize).val) := by
  have all : libraries.val = [library true,library false,library true] := Slice.from_val _ _
  have rest : left.val = [1#u32,2#u32] := Slice.from_val _ _
  refine ⟨?_,?_⟩
  · intro id mem u at_
    obtain rfl : id = (1#u32 : Std.U32) := by simpa [rest] using mem
    rw [all] at at_
    cases (Option.some.inj at_ : library false = u)
    rfl
  · intro _ id mem u at_
    obtain rfl : id = (1#u32 : Std.U32) := by simpa [rest] using mem
    rw [all] at at_
    cases (Option.some.inj at_ : library false = u)
    rfl

/-- **The assumptions of `settles` hold together.** Bald skips the second library, which hasn't the name. The import was bound to the first one, which is gone,
so it goes to the third. -/
theorem Example.settles_holds : ∃ out, settled_metadata libraries wanted (left,false) 1#usize false = ok out ∧ Takes libraries.val has left.val out ∧
    (show Std.U32 from out.1).val = 3 := by
  have all : libraries.val = [library true,library false,library true] := Slice.from_val _ _
  have rest : left.val = [1#u32,2#u32] := Slice.from_val _ _
  obtain ⟨out,ran,third⟩ := Example.settled_holds
  let front : Slice DsoId := .from [1#u32] (by simp; scalar_tac)
  let last : Slice DsoId := .from [2#u32] (by simp; scalar_tac)
  have cut : core.slice.Slice.split_at left 1#usize = ok (front,last) := by
    unfold core.slice.Slice.split_at
    rw [dite_eq_left (show (1#usize : Std.Usize) ≤ left.length by simp [Slice.length,rest])]
    refine congrArg ok (Prod.ext (Slice.ext _ _ ?_) (Slice.ext _ _ ?_)) <;> simp [front,last,rest,Slice.from_val]
  have asked : core.option.Option.is_some_and settled_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleDsoIdBool (some (0#u32 : Std.U32)) (last,front) = ok false :=
    (behind_ok last front (0#u32 : Std.U32)).trans (congrArg ok (decide_eq_false (by simp [front,last,Slice.from_val])))
  have run : settled_metadata libraries wanted (left,false) 1#usize false = ok out := by
    refine Eq.trans ?_ (Example.skipping_holds.trans ran)
    unfold settled_metadata
    refine (Straight.pass (x := last) ?_ _).trans rfl
    rw [ite_eq_left (by decide)]
    exact (Straight.pass cut _).trans ((Straight.pass ((Straight.pass own _).trans ((Straight.pass asked _).trans rfl)) _).trans rfl)
  refine ⟨out,run,?_,third⟩
  refine settles (by rw [all,rest]; intro id mem; rcases List.mem_pair.mp mem with rfl | rfl <;> decide) (by rw [all]; decide)
    (show wanted.def = .Dynamic 1#u32 1#u8 4#u64 false from rfl) (show _ = ok x from rfl) (searches _) (by simp [rest]) Example.idle (fun _ => by rw [rest]; simp [place])
    ⟨(0#u32 : Std.U32),library true,symbol,by simp [Bound,place],by simp [all,place],rfl,by simp [importType,symbol,bald_elf_types.STT_GNU_IFUNC],
      fun y less => absurd less (Nat.not_lt_zero _)⟩ run

/-- A reference to `f` that no library defined when names were bound. -/
def Example.open_ : Global (σ := World) := ⟨x,1#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private theorem Example.third : ∃ s, bald_resolve_types.DynamicSource.provider (2#u32 : Std.U32) = ok s := by
  unfold bald_resolve_types.DynamicSource.provider
  refine step_ (y := (2#u32 : Std.U32)) rfl ?_
  first
    | exact step_ (y := Std.U32.wrapping_add 2#u32 1#u32) rfl ⟨_,rfl⟩
    | (obtain ⟨z,run,_⟩ := Straight.result (Std.U32.add_spec (x := 2#u32) (y := 1#u32) (by scalar_tac))
       refine step_ (y := ()) ?_ (step_ (y := z) run ⟨_,rfl⟩)
       have room := below_ (n := 2#u32) (by decide)
       simp [massert,room])

/-- **The assumptions of `settles_open` hold together.** The first library went under `--as-needed`. Of the two that stay, Bald skips the one without the name,
and the reference goes to the other one. -/
theorem Example.settles_open_holds : ∃ out, settled_metadata libraries Example.open_ (left,false) 1#usize false = ok out ∧ Takes libraries.val has left.val out ∧
    (show Std.U32 from out.1).val = 3 := by
  have all : libraries.val = [library true,library false,library true] := Slice.from_val _ _
  have rest : left.val = [1#u32,2#u32] := Slice.from_val _ _
  let front : Slice DsoId := .from [1#u32] (by simp; scalar_tac)
  let last : Slice DsoId := .from [2#u32] (by simp; scalar_tac)
  have single : last.val = [2#u32] := Slice.from_val _ _
  have cut : core.slice.Slice.split_at left 1#usize = ok (front,last) := by
    unfold core.slice.Slice.split_at
    rw [dite_eq_left (show (1#usize : Std.Usize) ≤ left.length by simp [Slice.length,rest])]
    refine congrArg ok (Prod.ext (Slice.ext _ _ ?_) (Slice.ext _ _ ?_)) <;> simp [front,last,rest,Slice.from_val]
  obtain ⟨out,run⟩ : ∃ out, search_ libraries Example.open_ last = ok out := by
    rw [search_exact (text := x) (has := has) (by rw [all,single]; intro id mem; cases List.mem_singleton.mp mem; decide) rfl (searches _)]
    have named : named_in libraries has last.val = some ((2#u32 : Std.U32),symbol) := by simp [named_in,single,all,place,has,library]
    unfold choose_
    rw [named]
    obtain ⟨s,source⟩ := Example.third
    have kind : ∃ t, bald_dso_definitions.DsoSym.import_type symbol = ok t := by
      unfold bald_dso_definitions.DsoSym.import_type
      split <;> exact ⟨_,rfl⟩
    obtain ⟨t,kind⟩ := kind
    exact step_ source (step_ kind ⟨_,rfl⟩)
  have ran : settled_metadata libraries Example.open_ (left,false) 1#usize false = ok out := by
    refine Eq.trans ?_ run
    unfold settled_metadata
    refine (Straight.pass (x := last) ?_ _).trans rfl
    rw [ite_eq_left (by decide)]
    exact (Straight.pass cut _).trans ((Straight.pass (x := false) rfl _).trans rfl)
  have takes := settles_open (by rw [all,rest]; intro id mem; rcases List.mem_pair.mp mem with rfl | rfl <;> decide) (by rw [all]; decide)
    (.inl rfl) (show _ = ok x from rfl) (searches _) (by simp [rest]) Example.idle ran
  refine ⟨out,ran,takes,?_⟩
  rw [all,rest] at takes
  rcases takes with ⟨_,_,none_⟩ | ⟨k,id,u,d,at_,lib,yes,source,_,_⟩
  · have := none_ (2#u32 : Std.U32) (by simp) (library true) rfl
    simp [has,library] at this
  · rcases k with _ | _ | k
    · cases (Option.some.inj at_ : (1#u32 : Std.U32) = id)
      cases (Option.some.inj lib : library false = u)
      simp [has,library] at yes
    · cases (Option.some.inj at_ : (2#u32 : Std.U32) = id)
      rw [source]; rfl
    · simp at at_

def Example.f : Str := .from [102#u8] (by simp; scalar_tac)
def Example.ff : Str := .from [102#u8,102#u8] (by simp; scalar_tac)

def Example.names : core.iter.traits.double_ended.DoubleEndedIterator (List Str) Str where
  iteratorInst := { next := fun xs => ok (xs.head?,xs.tail) }
  next_back := fun xs => ok (xs.getLast?,xs.dropLast)

/-- Names of two letters are defined. -/
def Example.defined_ : core.ops.function.FnMut Unit Str Bool where
  FnOnceInst := { call_once := fun _ s => ok (s.val.length == 2) }
  call_mut := fun _ s => ok (s.val.length == 2,())

def Example.tell : core.ops.function.FnMut (List Str) Str Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun w s => ok ((),w ++ [s])

/-- **The assumptions of `reports` hold together.** Of the names `f`, `ff` and `f` only `ff` is defined, so `f` is reported twice and the link fails. -/
theorem Example.reports_holds : ∃ w', required.visit_missing Example.names Example.defined_ Example.tell [Example.f,Example.ff,Example.f] () false [] = ok (false,w') ∧
    w' = [Example.f,Example.f] := by
  obtain ⟨w',run,told⟩ := RequiredNames.reports Example.names Example.defined_ Example.tell () [] false [Example.f,Example.ff,Example.f] [Example.f,Example.ff,Example.f]
    (.cons rfl (.cons rfl (.cons rfl (.nil rfl)))) (fun s => s.val.length == 2) (fun _ _ => rfl) id (fun w s => ⟨w ++ [s],rfl,rfl⟩)
  have : Example.f.val.length = 1 := by simp [Example.f]
  have : Example.ff.val.length = 2 := by simp [Example.ff]
  exact ⟨w',by rw [run]; simp [*],told.trans (by simp [*])⟩

#print axioms Example.settles_holds
#print axioms Example.settled_holds
#print axioms Example.skipping_holds
#print axioms Example.settles_open_holds
#print axioms Example.reports_holds
end bald_dso_selection_policy
