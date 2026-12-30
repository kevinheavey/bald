import MachoRelocLookups
import MachoRelocStrings

/-! Where an offset from a symbol leads if that is another string. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
namespace MachoRelocApart
open MachoTargets (Entry Object Sect type shared at_vec at_slice)
open MachoKnown MachoRelocLookups MachoRelocStrings
open MachoRelocSites (ok_inj)
set_option linter.unusedSimpArgs false

/-- How the reader leaves an object: its sections are cut in order, and the bytes of strings are in the file. -/
structure Cut (x : Object) : Prop where
  sorted : Sorted x
  many : x.sections.val.length ≤ U32.max
  small : ∀ s ∈ x.sections.val, s.size.val < 2^62
  held : ∀ s ∈ x.sections.val, s.flags.val % 256 = 2 → ∃ bytes, bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ bytes.val.length = s.size.val

/-- A piece of the object has a place in the output or none. -/
def Settled (C : RelocContext) (o : bald_macho_ids.ObjectId) (x : Object) : Prop := ∀ q : bald_macho_ids.InputSectionId, q.val < x.sections.val.length →
  bald_macho_core.MachoPlacements.get C.placements ⟨o,q⟩ = ok none ∨ ∃ b, MachoTargets.Went (targets C) o q b

/-- The symbol's offset can lead to other strings: it is defined here, and no other definition can take its place. On x86-64 it must be local. -/
def Counts (x : Object) (y : Entry) : Prop := type y = 7 ∧ ¬(shared y ∧ (MachoTargets.weak y ∨ x.cputype.val = 16777223))

/-- An address `t` of the object is in another string than the symbol with address `a` in piece `k`, and that string went to `b`. -/
def Leads (C : RelocContext) (o : bald_macho_ids.ObjectId) (x : Object) (k : bald_macho_ids.InputSectionId) (a t b : Nat) : Prop :=
  ∃ s bytes q p start, x.sections.val[k.val]? = some s ∧ s.flags.val % 256 = 2 ∧ bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧
    ¬Stays s bytes.val a t ∧ q ≠ k ∧ Holds x s t q.val ∧ x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q start ∧
    b = start+(t-p.addr.val)

private theorem goes_out {C : RelocContext} {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {b : Nat}
    (went : MachoTargets.Went (targets C) o q b) : ∃ u, bald_macho_reloc_target.section_out_addr C.out_secs C.placements o q = ok (some u) ∧ u.val = b := by
  obtain ⟨p,out,placed,inside,rfl,low⟩ := went
  replace placed : bald_macho_core.MachoPlacements.get C.placements ⟨o,q⟩ = ok (some p) := placed
  replace inside : C.out_secs.val[p.out_sec.val]? = some out := inside
  obtain ⟨u,run,wraps,vu⟩ := Straight.plus64 out.addr p.offset (by scalar_tac)
  rw [← MachoTargets.wide] at inside
  exact ⟨u,by simp [bald_macho_reloc_target.section_out_addr,bald_macho_ids.AtomId.new,placed,core.option.Try.branch,
    bald_macho_ids.OutputSectionId.index,at_slice inside,run,wraps,lift],vu⟩

private theorem went_one {T : bald_macho_reloc_target.RelocTargetContext} {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {a b : Nat}
    (one : MachoTargets.Went T o q a) (two : MachoTargets.Went T o q b) : a = b := by
  obtain ⟨p,out,placed,inside,rfl,_⟩ := one
  obtain ⟨p',out',placed',inside',rfl,_⟩ := two
  rw [placed] at placed'
  cases Option.some.inj (ok_inj placed')
  rw [inside] at inside'
  cases Option.some.inj inside'
  rfl

/-- **An offset from a symbol.** Bald takes it to another string exactly if it leads there. -/
theorem plus_is {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : Object} {i : Std.U32} {y : Entry} (row : Row (targets C) o x i y)
    (cut : Cut x) (settled : Settled C o x) (a : Std.I64)
    (inside : ∀ k s, x.sym_sect.val[i.val]? = some k → x.sections.val[k.val]? = some s → y.n_value.val ≤ s.addr.val+s.size.val) :
    ∃ u, RelocContext.symbol_plus C o (some i) a = ok u ∧ ∀ v, u = some v ↔ a ≠ 0#i64 ∧ Counts x y ∧
      ∃ k, x.sym_sect.val[i.val]? = some k ∧ Leads C o x k y.n_value.val (Std.U64.wrapping_add_signed y.n_value a).val v.val := by
  obtain ⟨object,entry,_,here⟩ := row
  replace object : C.objects.val[o.val]? = some x := object
  have object' := object
  have entry' := entry
  rw [← MachoTargets.wide] at object' entry'
  obtain ⟨def_,defined,hdef⟩ := MachoTargets.defined_is y
  obtain ⟨e,ext,he⟩ := MachoTargets.shared_is y
  obtain ⟨w,weak,hw⟩ := MachoTargets.weak_is y
  have x86 : x.cputype = bald_macho_types.CPU_TYPE_X86_64 ↔ x.cputype.val = 16777223 := by
    rw [IScalar.eq_equiv,bald_macho_types.CPU_TYPE_X86_64]; rfl
  by_cases zero : a = 0#i64
  · exact ⟨none,by simp [RelocContext.symbol_plus,zero],by simp [zero]⟩
  by_cases counts : Counts x y
  swap
  · refine ⟨none,?_,by simp [counts]⟩
    simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',core.option.Try.branch,
      bald_macho_ids.SymbolId.index,at_vec entry',defined,ext,weak]
    unfold Counts at counts
    rw [← hdef,← he,← hw,← x86] at counts
    cases def_ <;> cases e <;> cases w <;> simp_all
  obtain ⟨k,s,own,⟨x',object'',sect⟩,start,_⟩ := here counts.1
  cases Option.some.inj (object.symm.trans object'')
  have own' := own
  rw [← MachoTargets.wide] at own'
  obtain ⟨bytes,held⟩ : ∃ bytes, s.flags.val % 256 = 2 → bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ bytes.val.length = s.size.val := by
    by_cases strings : s.flags.val % 256 = 2
    · obtain ⟨bytes,h⟩ := cut.held s (List.mem_of_getElem? sect) strings
      exact ⟨bytes,fun _ => h⟩
    · exact ⟨Slice.new _,fun h => absurd h strings⟩
  generalize t_is : Std.U64.wrapping_add_signed y.n_value a = t
  obtain ⟨r,other,which⟩ := other_is (t := t) cut.sorted cut.many sect held start (inside k s own sect)
  have continue_ {A : Type} (y : A) : core.option.Try.branch (some y) = ok (.Continue y) := rfl
  have break_ {A : Type} : core.option.Try.branch (none : Option A) = ok (.Break none) := rfl
  -- Local and external symbols take the same way.
  have gates : def_ = true ∧ (e = false ∨ w = false ∧ ¬x.cputype = bald_macho_types.CPU_TYPE_X86_64) := by
    unfold Counts at counts
    rw [← hdef,← he,← hw,← x86] at counts
    cases e <;> cases w <;> simp_all
  have leads (v : Nat) : (∃ k, x.sym_sect.val[i.val]? = some k ∧ Leads C o x k y.n_value.val t.val v) ↔
      ∃ q p b, r = some q ∧ x.sections.val[q.val]? = some p ∧ MachoTargets.Went (targets C) o q b ∧ v = b+(t.val-p.addr.val) := by
    constructor
    · rintro ⟨k',own'',s',bytes',q,p,b,sect',strings,content,leaves,ne,holds,at_,went,rfl⟩
      cases Option.some.inj (own.symm.trans own'')
      cases Option.some.inj (sect.symm.trans sect')
      cases ok_inj ((held strings).1.symm.trans content)
      exact ⟨q,p,b,(which q).mpr ⟨strings,leaves,ne,holds⟩,at_,went,rfl⟩
    · rintro ⟨q,p,b,is,at_,went,rfl⟩
      obtain ⟨strings,leaves,ne,holds⟩ := (which q).mp is
      exact ⟨k,own,s,bytes,q,p,b,sect,strings,(held strings).1,leaves,ne,holds,at_,went,rfl⟩
  simp only [leads,ne_eq,zero,not_false_eq_true,counts,true_and]
  cases r with
  | none =>
    refine ⟨none,?_,by simp⟩
    simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',continue_,break_,
      bald_macho_ids.SymbolId.index,at_vec entry',defined,ext,weak,lift,at_vec own',other,t_is,gates.1,core.option.FromResidual.from_residual]
    rcases gates.2 with rfl | ⟨rfl,arch⟩
    · simp
    · cases e <;> simp [arch]
  | some q =>
  obtain ⟨_,_,_,p,at_,_,low,high,_⟩ := (which q).mp rfl
  have q_in := (List.getElem?_eq_some_iff.mp at_).1
  rcases settled q q_in with none_ | ⟨b,went⟩
  · refine ⟨none,?_,fun v => ⟨nofun,?_⟩⟩
    · have out : bald_macho_reloc_target.section_out_addr C.out_secs C.placements o q = ok none := by
        simp only [bald_macho_reloc_target.section_out_addr,bald_macho_ids.AtomId.new,none_,bind_ok,break_,core.option.FromResidual.from_residual]
      simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',continue_,break_,out,
        bald_macho_ids.SymbolId.index,at_vec entry',defined,ext,weak,lift,at_vec own',other,t_is,gates.1,core.option.FromResidual.from_residual]
      rcases gates.2 with rfl | ⟨rfl,arch⟩
      · simp
      · cases e <;> simp [arch]
    · rintro ⟨q',p',b,⟨⟩,_,⟨p'',_,placed,_⟩,_⟩
      exact absurd (ok_inj (none_.symm.trans placed)) nofun
  · obtain ⟨u,out,vu⟩ := goes_out went
    have small := cut.small p (List.mem_of_getElem? at_)
    have below : b < 2^62 := by obtain ⟨_,_,_,_,_,h⟩ := went; exact h
    obtain ⟨d,sub,sub',vd⟩ := Straight.minus64 t p.addr low
    obtain ⟨v,add,add',vv⟩ := Straight.plus64 u d (by scalar_tac)
    have at' := at_
    rw [← MachoTargets.wide] at at'
    refine ⟨some v,?_,fun v' => ⟨?_,?_⟩⟩
    · simp only [RelocContext.symbol_plus,zero,ite_false,bald_macho_ids.ObjectId.index,bind_ok,at_slice object',continue_,out,
        bald_macho_ids.SymbolId.index,at_vec entry',defined,ext,weak,lift,at_vec own',other,t_is,gates.1,bald_macho_ids.InputSectionId.index,
        at_vec at',sub,sub',add,add']
      rcases gates.2 with rfl | ⟨rfl,arch⟩
      · simp
      · cases e <;> simp [arch]
    · rintro ⟨⟩
      exact ⟨q,p,b,rfl,at_,went,by omega⟩
    · rintro ⟨q',p',b',⟨⟩,at'',went',is⟩
      cases Option.some.inj (at_.symm.trans at'')
      cases went_one went went'
      exact congrArg some (UScalar.eq_of_val_eq (by omega))

#print axioms plus_is

end MachoRelocApart
