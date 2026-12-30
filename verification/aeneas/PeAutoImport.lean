import ArgsPeMingw
import CliText
import LiteralText
import Straight

/-! `/auto-import` in a MinGW link: the last explicit switch wins, on either side of `/lldmingw`. -/
open Aeneas Aeneas.Std Result bald_args_pe_mingw
namespace PeAutoImport
set_option linter.unusedSimpArgs false

abbrev Pe := bald_args_pe.PeArgs

/-- What an operand asks for: the bare switch turns it on and `NO` in any case off. -/
def choice : Option Str → Option Bool
  | none => some true
  | some v => if (Slice.val v).map core.str.lowerAscii = (Slice.val (toStr "no")).map core.str.lowerAscii then some false else none

/-- A word `/auto-import` or `/auto-import:VALUE`, in any case. -/
structure Spelled (word : Str) (value : Option Str) : Prop where
  slash : (Slice.val word).head? = some 47#u8
  parts : ∃ rest key, core.str.traits.Str.index core.str.traits.SliceIndexRangeFromUsizeStr word { start := 1#usize } = ok rest ∧
    bald_args_pe.split_value rest ':' = ok (key,value) ∧
    (Slice.val key).map core.str.lowerAscii = (Slice.val (toStr "auto-import")).map (·.val)

/-- An explicit switch stores its choice and changes nothing else. -/
theorem switch_exact (word : Str) (value : Option Str) (on : Bool) (pe : Pe) (wrapped : alloc.vec.Vec String) (native : Bool)
    (h : Spelled word value) (chosen : choice value = some on) :
    take word pe wrapped native = ok (.Ok true,{pe with auto_import := some on},wrapped) := by
  obtain ⟨slash,rest,key,cut,parts,named⟩ := h
  have slash_byte : core.str.pattern.character '/' = [47#u8] := by decide +kernel
  have lead : core.str.Str.starts_with core.str.pattern.PatternChar word '/' = ok true := by
    rw [CliText.startsChar,slash_byte]
    cases e : Slice.val word with
    | nil => simp [e] at slash
    | cons b bs => simp [e] at slash; subst slash; simp [CliText.bytes,e]
  have total : ∃ b, core.str.Str.starts_with core.str.pattern.PatternChar word '-' = ok b := ⟨_,rfl⟩
  obtain ⟨dash,dashed⟩ := total
  obtain ⟨s,low,back⟩ := LiteralText.lowered key "auto-import" (by rw [U32.max_eq]; decide +kernel) (by decide +kernel) named
  have low : alloc.str.Str.to_ascii_lowercase key = ok s := low
  have back : alloc.string.String.as_str s = ok (toStr "auto-import") := back
  have on_ : flag word key value = ok (.Ok on) := by
    unfold flag
    cases value with
    | none => obtain rfl : true = on := by simpa [choice] using chosen
              rfl
    | some v =>
      simp only [choice] at chosen
      split at chosen
      · rename_i h
        obtain rfl : false = on := by simpa using chosen
        simp [core.str.Str.eq_ignore_ascii_case,h]
      · contradiction
  unfold take
  refine (Straight.pass lead _).trans ((Straight.pass dashed _).trans ?_)
  have any : ∃ d, (if dash = true then do
      let b1 ← core.str.Str.starts_with core.str.pattern.PatternStr word (toStr "--")
      ok (decide ¬b1 = true) else ok false : Result Bool) = ok d := by
    cases dash
    · exact ⟨_,rfl⟩
    · exact ⟨_,Straight.pass rfl _⟩
  obtain ⟨d,any⟩ := any
  refine (Straight.pass any _).trans ?_
  rw [ite_eq_left rfl]
  refine (Straight.pass cut _).trans ((Straight.pass parts _).trans ((Straight.pass low _).trans ((Straight.pass back _).trans ?_)))
  simp [on_,core.result.Result.Insts.CoreOpsTry.branch]

inductive Event where
  | explicit (on : Bool)
  | mode

/-- The switches as the last theorem gives them, and `use_lld_mingw`, which `/lldmingw` calls. -/
def Event.apply (pe : Pe) : Event → Result Pe
  | .explicit on => ok {pe with auto_import := some on}
  | .mode => bald_args_pe.PeArgs.use_lld_mingw pe

/-- The last explicit switch, or the earlier setting. -/
def request (before : Option Bool) (history : List Event) : Option Bool :=
  (history.reverse.findSome? fun | .explicit on => some on | .mode => none).or before

def Event.selects : Event → Bool
  | .mode => true
  | .explicit _ => false

/-- The mode turns automatic imports on only where nothing was asked before, and a later switch replaces that. -/
theorem last_request (pe : Pe) (history : List Event) : ∃ after, history.foldlM Event.apply pe = ok after ∧
    after.auto_import = (request pe.auto_import history).or (if history.any Event.selects then some true else none) ∧
    after.lld_mingw = (pe.lld_mingw || history.any Event.selects) ∧
    after.disable_runtime_pseudo_reloc = pe.disable_runtime_pseudo_reloc := by
  induction history generalizing pe with
  | nil => exact ⟨pe,rfl,by simp [request],by simp,rfl⟩
  | cons e history ih =>
    cases e with
    | explicit on =>
      obtain ⟨after,run,a,b,c⟩ := ih {pe with auto_import := some on}
      refine ⟨after,(Straight.pass (x := {pe with auto_import := some on}) rfl _).trans run,?_,by simpa [Event.selects] using b,c⟩
      rw [a]
      simp only [request,List.reverse_cons,List.findSome?_append,List.any_cons,Event.selects,Bool.false_or]
      cases (history.reverse.findSome? fun | .explicit on => some on | .mode => none) <;> simp
    | mode =>
      have run : bald_args_pe.PeArgs.use_lld_mingw pe = ok {pe with
          auto_import := some (pe.auto_import.getD true)
          lld_mingw := true
          stdcall := {pe.stdcall with mingw := true}
          lld_link := true} := by
        unfold bald_args_pe.PeArgs.use_lld_mingw
        cases h : pe.auto_import <;> simp [core.option.Option.get_or_insert,h]
      obtain ⟨after,rest,a,b,c⟩ := ih {pe with
          auto_import := some (pe.auto_import.getD true)
          lld_mingw := true
          stdcall := {pe.stdcall with mingw := true}
          lld_link := true}
      refine ⟨after,(Straight.pass run _).trans rest,?_,by simpa [Event.selects] using b,c⟩
      rw [a]
      simp only [request,List.reverse_cons,List.findSome?_append,List.any_cons,Event.selects,Bool.true_or,ite_true]
      cases (history.reverse.findSome? fun | .explicit on => some on | .mode => none) <;> cases pe.auto_import <;> simp

/-- `/Auto-Import:NO` -/
theorem switch_example (pe : Pe) (wrapped : alloc.vec.Vec String) :
    take (toStr "/Auto-Import:NO") pe wrapped true = ok (.Ok true,{pe with auto_import := some false},wrapped) := by
  have rest : core.str.traits.Str.index core.str.traits.SliceIndexRangeFromUsizeStr (toStr "/Auto-Import:NO") { start := 1#usize } =
      ok (toStr "Auto-Import:NO") := by
    have cut : core.str.Str.split_at (toStr "/Auto-Import:NO") 1#usize = ok (toStr "/",toStr "Auto-Import:NO") := by
      have edge : Str.boundary (toStr "/Auto-Import:NO") (1#usize : Std.Usize).val = true := by decide +kernel
      unfold core.str.Str.split_at
      rw [ite_eq_left edge]
      refine congrArg ok (Prod.ext (CliText.same.mpr ?_) (CliText.same.mpr ?_)) <;>
        simp only [CliText.bytes,Slice.from_val,Slice.drop] <;> decide +kernel
    exact (Straight.pass cut _).trans rfl
  have parts : bald_args_pe.split_value (toStr "Auto-Import:NO") ':' = ok (toStr "Auto-Import",some (toStr "NO")) := by
    obtain ⟨v,run,is⟩ := CliText.split (toStr "Auto-Import:NO") ':' 58#u8 (by decide +kernel)
    have cut : CliText.partition 58#u8 (CliText.bytes (toStr "Auto-Import:NO")) =
        some (CliText.bytes (toStr "Auto-Import"),CliText.bytes (toStr "NO")) := by decide +kernel
    rw [cut] at is
    obtain ⟨⟨a,b⟩,rfl,eq⟩ := Option.map_eq_some_iff.mp is
    simp only [Prod.mk.injEq] at eq
    unfold bald_args_pe.split_value
    refine (Straight.pass run _).trans ?_
    rw [CliText.same.mpr eq.1,CliText.same.mpr eq.2]
    rfl
  exact switch_exact _ (some (toStr "NO")) false pe wrapped true ⟨by decide +kernel,_,_,rest,parts,by decide +kernel⟩ (by decide +kernel)

#print axioms switch_exact
#print axioms last_request
#print axioms switch_example
end PeAutoImport
