import ArgsOutputMode

/-! The kind of output that repeated `-shared`, `-pie`, `-no-pie` and `-r` requests select. -/
open Aeneas Aeneas.Std Result
namespace bald_args_output_mode
open bald_args_elf (OutputKind)
set_option linter.unusedSimpArgs false

/-- GNU ld refuses to combine `-r` with a dynamic kind, in either order. -/
def clash : OutputKind → OutputKind → Option Str
  | .Relocatable,.Shared | .Shared,.Relocatable => some (toStr "-r and -shared may not be used together")
  | .Relocatable,.Pie | .Pie,.Relocatable => some (toStr "-r and -pie may not be used together")
  | _,_ => none

/-- The kind in force and whether `-shared` was ever accepted, after one GNU request. -/
def request : OutputKind × Bool → OutputKind → OutputKind × Bool
  | (kind,shared),next => if (clash kind next).isSome then (kind,shared) else (next,shared || next matches .Shared)

/-- What the rest of the linker sees of a mode. -/
def Shows (m : OutputMode) (s : OutputKind × Bool) : Prop :=
  (∃ g, m = .Gnu g) ∧ (∀ macho, OutputMode.resolve m macho = ok (.Ok s.1)) ∧ OutputMode.saw_shared m = ok s.2

private def shown : Gnu → OutputKind × Bool
  | .Executable w => (.Executable,w)
  | .Pie w => (.Pie,w)
  | .Shared => (.Shared,true)
  | .Relocatable w => (.Relocatable,w)

private def after (g : Gnu) (next : OutputKind) : Gnu :=
  if (clash (shown g).1 next).isSome then g else
    match next with
    | .Executable => .Executable (shown g).2
    | .Pie => .Pie (shown g).2
    | .Shared => .Shared
    | .Relocatable => .Relocatable (shown g).2

private theorem named (g : Gnu) : Shows (.Gnu g) (shown g) :=
  ⟨⟨g,rfl⟩,fun _ => by cases g <;> simp [shown,OutputMode.resolve,Gnu.kind],
    by cases g <;> simp [shown,OutputMode.saw_shared,Gnu.was_shared]⟩

theorem gnu_starts : ∃ m, OutputMode.new false = ok m ∧ Shows m (.Executable,false) :=
  ⟨.Gnu (.Executable false),by simp [OutputMode.new],⟨_,rfl⟩,fun _ => by simp [OutputMode.resolve,Gnu.kind],
    by simp [OutputMode.saw_shared,Gnu.was_shared]⟩

/-- One GNU request, from any state: a conflict names the kind in force and changes nothing. -/
theorem gnu_request (m : OutputMode) (s : OutputKind × Bool) (h : Shows m s) (next : OutputKind) :
    ∃ m', OutputMode.select m next false = ok ((match clash s.1 next with | some why => .Err why | none => .Ok ()),m') ∧
      Shows m' (request s next) ∧ ((clash s.1 next).isSome → m' = m) := by
  obtain ⟨⟨g,rfl⟩,kind,saw⟩ := h
  obtain ⟨_,kind',saw'⟩ := named g
  obtain rfl : shown g = s := by
    have k := (kind' false).symm.trans (kind false)
    have w := saw'.symm.trans saw
    simp only [ok.injEq,core.result.Result.Ok.injEq] at k w
    exact Prod.ext k w
  refine ⟨.Gnu (after g next),?_,?_,?_⟩
  · cases g <;> cases next <;>
      simp [OutputMode.select,Gnu.select,Gnu.kind,Gnu.was_shared,shown,clash,after]
  · have : request (shown g) next = shown (after g next) := by
      cases g <;> cases next <;> simp [request,shown,clash,after]
    rw [this]
    exact named _
  · intro bad
    simp [after,bad]

/-- Read any number of requests, going on after a conflict. -/
def requests (m : OutputMode) (kinds : List OutputKind) : Result OutputMode :=
  kinds.foldlM (fun m kind => do let (_,m) ← OutputMode.select m kind false; ok m) m

theorem gnu_history (kinds : List OutputKind) : ∃ m,
    (do let m ← OutputMode.new false; requests m kinds) = ok m ∧ Shows m (kinds.foldl request (.Executable,false)) := by
  obtain ⟨m,start,shows⟩ := gnu_starts
  rw [start]
  simp only [bind_ok,bind_tc_ok]
  refine (?_ : ∀ s m, Shows m s → ∃ m', requests m kinds = ok m' ∧ Shows m' (kinds.foldl request s)) _ m shows
  clear start shows m
  induction kinds with
  | nil => exact fun s m h => ⟨m,rfl,h⟩
  | cons kind kinds ih =>
    intro s m h
    obtain ⟨m',run,h',_⟩ := gnu_request m s h kind
    obtain ⟨m'',rest,h''⟩ := ih _ m' h'
    refine ⟨m'',?_,h''⟩
    simp only [requests,List.foldlM_cons,run,bind_ok,bind_tc_ok,uncurry] at rest ⊢
    exact rest

/-- LLD only records requests. `-shared` and `-r` stay, and the last of `-pie` and `-no-pie` counts. -/
def lld (kinds : List OutputKind) : Requests where
  shared := kinds.any (· matches .Shared)
  relocatable := kinds.any (· matches .Relocatable)
  pie := (kinds.filter (fun k => k matches .Pie || k matches .Executable)).getLast? matches some .Pie

theorem lld_history (kinds : List OutputKind) :
    (do let m ← OutputMode.new true; requests m kinds) = ok (.Lld (lld kinds)) := by
  have start : OutputMode.new true = ok (.Lld ⟨false,false,false⟩) := by
    simp [OutputMode.new,Requests.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default]
  rw [start]
  simp only [bind_ok,bind_tc_ok]
  induction kinds using List.reverseRecOn with
  | nil => rfl
  | append_singleton kinds kind ih =>
    simp only [requests,List.foldlM_append] at ih ⊢
    rw [ih]
    cases kind <;> simp [OutputMode.select,lld,OutputKind.is_pie,List.filter_append]

/-- Conflicts surface once all requests are known. Two dynamic kinds clash first. -/
theorem lld_resolves (kinds : List OutputKind) :
    OutputMode.resolve (.Lld (lld kinds)) false = ok (
      let r := lld kinds
      if r.shared ∧ r.pie then .Err (toStr "-shared and -pie may not be used together")
      else if r.relocatable ∧ (r.shared ∨ r.pie) then .Err (toStr "-r cannot be combined with -shared or -pie")
      else .Ok (if r.relocatable then .Relocatable else if r.shared then .Shared else if r.pie then .Pie else .Executable)) := by
  generalize lld kinds = r
  obtain ⟨s,p,rel⟩ := r
  cases s <;> cases p <;> cases rel <;>
    simp [OutputMode.resolve,OutputMode.check_shared_pie,OutputMode.lld,OutputMode.shared,OutputMode.pie,OutputMode.requests,
      OutputKind.resolve,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

#print axioms gnu_request
#print axioms gnu_history
#print axioms lld_history
#print axioms lld_resolves
end bald_args_output_mode
