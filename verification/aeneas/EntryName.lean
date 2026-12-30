import ArgsCommon

/-! The entry symbol and where it came from. -/
open Aeneas Aeneas.Std Result
namespace bald_args_common
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

/-- What the rest of the linker sees of an entry: the bytes and the text of its name, whether an option named it
and whether a script did. -/
structure Entry (e : EntryPoint) (symbol : Str) (option script : Bool) : Prop where
  bytes : EntryPoint.as_bytes e = ok symbol
  text : EntryPoint.text e = ok symbol
  byOption : EntryPoint.explicit e = ok option
  byScript : EntryPoint.from_script e = ok script
  requested : EntryPoint.requested e = ok (option || script)

private theorem named (e : EntryPoint) (symbol : Str) (valid : symbol.utf8.IsValidUTF8) :
    ∃ e', EntryPoint.set_explicit e symbol = ok e' ∧ Entry e' symbol true false := by
  obtain ⟨t,make,view⟩ := Str.owned_borrow symbol valid
  have text : EntryPoint.text (.CommandLine t) = ok symbol := view
  refine ⟨.CommandLine t,?_,?_,text,rfl,rfl,rfl⟩
  · unfold EntryPoint.set_explicit
    have make : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str symbol = ok t := make
    rw [make]
    simp only [bind_ok,bind_tc_ok]
  · unfold EntryPoint.as_bytes
    exact view

/-- An option replaces whatever chose the entry before, and keeps every byte of its operand. For LLD's `-e`, an
empty operand restores the driver's default. -/
theorem cli (e : EntryPoint) (symbol : Str) (valid : symbol.utf8.IsValidUTF8) (lld : Bool) :
    (∃ e', EntryPoint.set_explicit e symbol = ok e' ∧ Entry e' symbol true false) ∧
    ∃ e', EntryPoint.set_cli e symbol lld = ok e' ∧
      if lld ∧ symbol.val = [] then e' = .DriverDefault else Entry e' symbol true false := by
  refine ⟨named e symbol valid,?_⟩
  obtain ⟨e',run,entry⟩ := named e symbol valid
  have none_ : core.str.Str.is_empty symbol = ok (decide (symbol.val = [])) := by
    cases h : symbol.val <;> simp [core.str.Str.is_empty,h]
  unfold EntryPoint.set_cli
  cases lld with
  | false => exact ⟨e',by simpa using run,by simpa using entry⟩
  | true =>
    by_cases h : symbol.val = []
    · exact ⟨.DriverDefault,by simp [none_,h],by simp [h]⟩
    · exact ⟨e',by simpa [none_,h] using run,by simpa [h] using entry⟩

/-- The names that no option chose. A script's name may be any bytes. -/
theorem shown : Entry .DriverDefault (toStr "_start") false false ∧ Entry .ScriptFallback (toStr "start") false false ∧
    ∀ symbol, EntryPoint.as_bytes (.Script symbol) = ok (alloc.vec.Vec.deref symbol) ∧ EntryPoint.explicit (.Script symbol) = ok false ∧
      EntryPoint.from_script (.Script symbol) = ok true ∧ EntryPoint.requested (.Script symbol) = ok true := by
  refine ⟨⟨?_,?_,rfl,rfl,rfl⟩,⟨?_,?_,rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩ <;>
    simp [EntryPoint.as_bytes,EntryPoint.text,DEFAULT_ENTRY,FALLBACK_ENTRY,core.str.Str.as_bytes]

/-- `-e main` -/
theorem cli_example : ∃ e, EntryPoint.set_cli .DriverDefault (toStr "main") true = ok e ∧ Entry e (toStr "main") true false := by
  have full : Slice.val (toStr "main") ≠ [] := by decide +kernel
  simpa [full] using (cli .DriverDefault (toStr "main") (by decide +kernel) true).2

#print axioms cli
#print axioms shown
#print axioms cli_example
end bald_args_common
