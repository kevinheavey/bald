import ArgsZSwitches

/-! The `-z` keywords that turn one setting on or off. -/
open Aeneas Aeneas.Std Result
namespace bald_args_z_switches
open bald_args_state (ZOptions)
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

deriving instance DecidableEq for Switch

/-- A keyword, its setting, whether it turns the setting on, and whether only LLD knows it. -/
def table : List (Str × Switch × Bool × Bool) := [
  (toStr "combreloc",.CombineRelocs,true,false),(toStr "nocombreloc",.CombineRelocs,false,false),
  (toStr "copyreloc",.CopyRelocs,true,true),(toStr "nocopyreloc",.CopyRelocs,false,false),
  (toStr "now",.Now,true,false),(toStr "lazy",.Now,false,false),
  (toStr "relro",.Relro,true,false),(toStr "norelro",.Relro,false,false),
  (toStr "text",.PureText,true,false),(toStr "notext",.PureText,false,false),(toStr "textoff",.PureText,false,false),
  (toStr "sectionheader",.SectionHeaders,true,false),(toStr "nosectionheader",.SectionHeaders,false,false),
  (toStr "keep-text-section-prefix",.TextSectionPrefix,true,false),(toStr "nokeep-text-section-prefix",.TextSectionPrefix,false,false),
  (toStr "pack-relative-relocs",.RelativeRelocs,true,false),(toStr "nopack-relative-relocs",.RelativeRelocs,false,false),
  (toStr "dynamic-undefined-weak",.DynamicUndefinedWeak,true,false),(toStr "nodynamic-undefined-weak",.DynamicUndefinedWeak,false,false),
  (toStr "rel",.ImplicitAddends,true,false),(toStr "rela",.ImplicitAddends,false,false),
  (toStr "start-stop-gc",.StartStopGc,true,false),(toStr "nostart-stop-gc",.StartStopGc,false,false),
  (toStr "execstack",.ExecutableStack,true,false),(toStr "noexecstack",.ExecutableStack,false,false)]

private theorem first {β : Type} (k : Str) (r : Str × Switch × Bool × Bool) (rs) (f : Str × Switch × Bool × Bool → Option β) :
    ((r :: rs).find? fun r => decide (k = r.1)).bind f = if k = r.1 then f r else (rs.find? fun r => decide (k = r.1)).bind f := by
  by_cases h : k = r.1 <;> simp [List.find?_cons,h]

/-- The keywords are exactly those of the table. -/
theorem words (keyword : Str) (lld : Bool) : Switch.parse keyword lld =
    ok ((table.find? fun r => decide (keyword = r.1)).bind fun r => if r.2.2.2 && !lld then none else some (r.2.1,r.2.2.1)) := by
  unfold Switch.parse table
  simp only [core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq,first,List.find?_nil,Option.bind_none,
    Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,apply_ite ok]
  cases lld <;> rfl

/-- A setting, or none where the user has made no choice and the target has a default. -/
def get (z : ZOptions) : Switch → Option Bool
  | .CombineRelocs => some !z.flags.no_combreloc
  | .CopyRelocs => some !z.flags.no_copy_reloc
  | .Now => some z.now
  | .Relro => some z.relro
  | .PureText => z.flags.notext.map (!·)
  | .SectionHeaders => some !z.no_section_headers
  | .TextSectionPrefix => some z.keep_text_section_prefix
  | .RelativeRelocs => some z.pack_relative_relocs
  | .DynamicUndefinedWeak => z.flags.symbols.dynamic_undefined_weak
  | .ImplicitAddends => z.flags.dynamic_rela.map (!·)
  | .StartStopGc => some z.flags.symbols.start_stop_gc
  | .ExecutableStack => z.execstack

/-- Everything but these settings. -/
def rest (z : ZOptions) : ZOptions := { z with
  now := false, relro := false, relro_explicit := false, no_section_headers := false, keep_text_section_prefix := false,
  pack_relative_relocs := false, execstack := none, flags := { z.flags with
    no_combreloc := false, no_copy_reloc := false, notext := none, dynamic_rela := none, nognustack := false, symbols := { z.flags.symbols with
      dynamic_undefined_weak := none, start_stop_gc := false } } }

theorem one (s : Switch) (z : ZOptions) (on : Bool) : ∃ z', s.set z on = ok z' ∧
    (∀ t, get z' t = if s = t then some on else get z t) ∧ z'.relro_explicit = (z.relro_explicit || decide (s = .Relro)) ∧
      z'.flags.nognustack = (z.flags.nognustack && decide (s ≠ .ExecutableStack)) ∧
      rest z' = rest z := by
  cases s <;> refine ⟨_,rfl,fun t => ?_,by simp,by simp,rfl⟩ <;> cases t <;> simp [get]

/-- After any switches in any order the last one of each setting counts, and nothing else has changed. -/
theorem history (switches : List (Switch × Bool)) (z : ZOptions) :
    ∃ z', switches.foldlM (fun (z : ZOptions) s => Switch.set s.1 z s.2) z = ok z' ∧
      (∀ t, get z' t = ((switches.filter (·.1 = t)).getLast?.map (·.2)).or (get z t)) ∧ rest z' = rest z := by
  induction switches using List.reverseRecOn with
  | nil => exact ⟨z,rfl,fun t => by simp,rfl⟩
  | append_singleton switches s ih =>
    obtain ⟨m,run,is,same⟩ := ih
    obtain ⟨z',step,now,_,_,same'⟩ := one s.1 m s.2
    refine ⟨z',?_,fun t => ?_,same'.trans same⟩
    · rw [List.foldlM_append,run]
      simp [step]
    · rw [now,is]
      by_cases e : s.1 = t <;> simp [e,List.filter_append]

#print axioms words
#print axioms one
#print axioms history
end bald_args_z_switches
