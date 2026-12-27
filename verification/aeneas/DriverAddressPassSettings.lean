import StackPolicy
import ImageStageJoin
import DriverAddressPassSections

/-! GNU final links on x86-64. No stack size or nognustack override.
`elf-link-options` uses the GNU verdict unless the command specifies
the permission. In both cases binning receives Some(exec), so its
fallback scan cannot override the decision. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning SystemLink.Stages
namespace DriverAddressPass
open bald_elf_stack_policy

def notes : core.iter.traits.iterator.Iterator (List Note) Note where
  next := fun xs => ok (xs.head?,xs.tail)

theorem stream (ns : List Note) : notes.Yields ns ns := by
  induction ns with
  | nil => exact .nil (t := []) rfl
  | cons n ns ih => exact .cons rfl ih

def stack (explicit : Option Bool) (ns : List Note) : Result (Option Std.U64 × Bool) :=
  match explicit with
  | some b => ok (some 0#u64,b)
  | none => do
    let implied ← default_execstack 62#u16
    let v ← verdict notes ns implied 0#u64
    match v with
    | .Absent => ok (none,false)
    | .NonExecutable => ok (some 0#u64,false)
    | .Executable _ => ok (some 0#u64,true)

/-- Correspondence at the input note boundary. A missing note on a real
file silences the reference's request. An executable note alone does
not set the command's execStack flag. -/
structure Command (p : Selection) (explicit : Option Bool) (ns : List Note) : Prop where
  kind : p.options.kind = .exec
  page : p.options.pageSize = 4096
  off : p.options.relro = false
  permission : p.options.execStack = explicit.getD false
  room : ns.length ≤ Std.Usize.max
  quiet : explicit = none → .Executable ∉ ns
  missing : explicit = none → silent p = false → .Missing ∉ ns
  speaks : explicit = none → silent p = false → .Plain ∈ ns

theorem request {p : Selection} {explicit : Option Bool} {ns : List Note}
    (cmd : Command p explicit ns) (still : Bool) :
    ∃ pair, stack explicit ns = ok pair ∧
      ∀ code, (Setting.of p still).stack = some code → pair.1.isSome ∧ pair.2 = code := by
  have perm := cmd.permission
  cases explicit with
  | some b =>
    refine ⟨(some 0#u64,b),rfl,fun code h => ?_⟩
    cases b <;> cases e : silent p <;> simp [Setting.of,perm,e] at h ⊢ <;> assumption
  | none =>
    have mach : default_execstack 62#u16 = ok true := by rw [StackPolicy.default_exact]; rfl
    obtain ⟨v,run,d⟩ := StackPolicy.verdict_exact notes ns ns (stream ns) rfl cmd.room true 0#u64
    unfold stack
    simp only [mach,bind_ok,run]
    cases e : silent p with
    | true =>
      cases v <;> exact ⟨_,rfl,fun code h => by simp [Setting.of,perm,e] at h⟩
    | false =>
      have eq : v = .NonExecutable := by
        simpa [StackPolicy.Decides,cmd.quiet rfl,cmd.speaks rfl e,cmd.missing rfl e] using d
      subst v
      exact ⟨(some 0#u64,false),rfl,fun code h => by simp [Setting.of,perm,e] at h; exact ⟨rfl,h.symm⟩⟩

open bald_layout_default_addresses in
/-- Even a cursor with a pending RELRO start cannot produce protection
when the option is off. This follows from assign itself without any
hypothesis about the layout arithmetic. -/
theorem unprotected {xs ys : Slice DefaultCalls.Given.Section} {order : Slice LoadBody.Id}
    {gs : alloc.vec.Vec DefaultCalls.Given.Segment} {o : Options} {a : Addresses}
    (off : o.relro = false) (run : assign (σ := Unit) xs order gs o = ok (.Ok a,ys)) :
    a.relro.address = 0#u64 ∧ a.relro.size = 0#u64 := by
  unfold assign at run
  simp only [lift,bind_ok] at run
  cases sum : U64.checked_add o.base o.headers with
  | none => rw [sum] at run; simp at run
  | some address =>
    rw [sum] at run
    simp only at run
    obtain ⟨_,_,run⟩ := DefaultStage.bound run
    obtain ⟨⟨res,_,_,_,at_⟩,_,run⟩ := DefaultStage.bound run
    cases res with
    | Err e => simp at run
    | Ok u =>
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_,_⟩,_,run⟩ := DefaultStage.bound run
      simp only [uncurry_apply_pair] at run
      obtain ⟨range,prot,run⟩ := DefaultStage.bound run
      have eq : range = some (0#u64,0#u64) := by
        unfold «protected» at prot
        cases h : at_.relro_start <;> simpa [h,off] using prot.symm
      subst range
      simp only [uncurry_apply_pair] at run
      obtain ⟨_,_,run⟩ := DefaultStage.bound run
      simp only [bald_address_domains.FileOffset.get,bind_ok] at run
      obtain ⟨⟨r,_,_⟩,_,run⟩ := DefaultStage.bound run
      cases r with
      | Err e => simp at run
      | Ok u =>
        simp only [uncurry_apply_pair,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        exact ⟨rfl,rfl⟩

#print axioms stream
#print axioms request
#print axioms unprotected
end DriverAddressPass
