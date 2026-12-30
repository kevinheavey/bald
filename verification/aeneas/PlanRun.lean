import PeImageRelocations
import ParseRun

/-! What `plan` decides for a relocation of a section that the loader maps. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
namespace PlanRun
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

abbrev Target := bald_pe_write_types.RelocTarget

/-- The target is a number and not an address. -/
def fixed (t : Target) : Bool := match t.kind with | .Image _ => false | _ => true

theorem absolute_is (t : Target) : bald_pe_write_types.RelocTarget.absolute t = ok (fixed t) := by
  unfold bald_pe_write_types.RelocTarget.absolute fixed
  cases t.kind <;> simp

/-- SECTION and SECREL, whose value depends on an output section. -/
def inSection (r : Std.U16) : Prop := r.val = 10 ∨ r.val = 11

/-- A target that is an address or a known number. -/
def Known (t : Target) : Prop := t.kind ≠ .Unresolved

theorem section_target_is {t u : Target} {r : Std.U16} {base : Std.U64} (h : bald_pe_image_relocations.bald_pe_gnu_reach.section_target t r base = ok u) :
    u = t ∨ (inSection r ∧ Known u ∧ t.kind = .Image none) := by
  unfold bald_pe_image_relocations.bald_pe_gnu_reach.section_target at h
  obtain ⟨b,hb,h⟩ := bound h
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  swap
  · exact .inl (ok_inj h).symm
  subst yes
  have kind : inSection r := by
    unfold inSection
    split at hb
    · exact .inl rfl
    · exact .inr rfl
    · cases ok_inj hb
  rw [absolute_is] at h
  obtain ⟨_,ha,h⟩ := bound h
  rcases tested h with ⟨_,h⟩ | ⟨moving,h⟩
  · exact .inl (ok_inj h).symm
  obtain ⟨o,ho,h⟩ := bound h
  rcases tested h with ⟨alone,h⟩ | ⟨_,h⟩
  · rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · refine .inr ⟨kind,by cases ok_inj h; simp [Known],?_⟩
      cases ok_inj ha
      unfold bald_pe_write_types.RelocTarget.out at ho
      cases k : t.kind with
      | Image x =>
        rw [k] at ho
        cases ok_inj ho
        cases o with
        | none => rfl
        | some => cases alone
      | _ => simp [fixed,k] at moving
    · exact .inl (ok_inj h).symm
  · exact .inl (ok_inj h).symm

/-- What a loaded field is written from. -/
structure Decided (self : relocations.Decide) (target : Target) (rtype : Std.U16) (p : relocations.Plan) : Prop where
  same : p.target = target ∨ (self.inputs.opts.gnu = true ∧ inSection rtype ∧ target.kind = .Image none)
  bound : p.gnu_unresolved = false
  base : p.unresolved_base = none
  loaded : p.debug_target = false
  home : if p.gnu_section_relative = true then self.inputs.opts.gnu = true ∧ inSection rtype ∧ fixed p.target = true else
    bald_pe_relocation_routing.target_section p.target self.inputs.prepared self.machine rtype = ok (.Ok (p.target_section_offset,p.target_section_number))
  fast : p.fast = .No ∨ (self.machine = bald_coff_types.IMAGE_FILE_MACHINE_AMD64 ∧ fixed p.target = false ∧
    bald_pe_image_relocations.bald_pe_fast_reloc.loaded_amd64 rtype p.target.rva self.inputs.opts.image_base = ok p.fast)

theorem plan_run {self : relocations.Decide} {target : Target} {rtype : Std.U16} {p : relocations.Plan} (loaded : self.dwarf = false)
    (found : Known target) (run : relocations.Decide.plan self target rtype = ok (.Ok p)) : Decided self target rtype p := by
  unfold relocations.Decide.plan at run
  obtain ⟨t1,h1,run⟩ := bound run
  have same : t1 = target ∨ (self.inputs.opts.gnu = true ∧ inSection rtype ∧ Known t1 ∧ target.kind = .Image none) := by
    rcases tested h1 with ⟨gnu,h1⟩ | ⟨_,h1⟩
    · rcases tested h1 with ⟨_,h1⟩ | ⟨_,h1⟩
      · exact (section_target_is h1).imp_right fun h => ⟨gnu,h⟩
      · exact .inl (ok_inj h1).symm
    · exact .inl (ok_inj h1).symm
  have found : Known t1 := by
    rcases same with rfl | h
    · exact found
    · exact h.2.2.1
  obtain ⟨⟨t2,un⟩,h2,run⟩ := bound run
  obtain ⟨rfl,rfl⟩ : t2 = t1 ∧ un = false := by
    rcases tested h2 with ⟨_,h2⟩ | ⟨_,h2⟩
    swap
    · cases ok_inj h2; exact ⟨rfl,rfl⟩
    obtain ⟨_,_,h2⟩ := bound h2
    rcases tested h2 with ⟨_,h2⟩ | ⟨_,h2⟩
    swap
    · cases ok_inj h2; exact ⟨rfl,rfl⟩
    obtain ⟨_,_,h2⟩ := bound h2
    obtain ⟨_,_,h2⟩ := bound h2
    obtain ⟨_,_,h2⟩ := bound h2
    obtain ⟨⟨a,b⟩,h3,h2⟩ := bound h2
    cases ok_inj h2
    unfold bald_pe_image_relocations.bald_pe_gnu_reach.bind_unresolved bald_pe_write_types.RelocTarget.unresolved at h3
    unfold Known at found
    cases k : t1.kind with
    | Unresolved => exact absurd k found
    | _ => simp [k] at h3; exact ⟨h3.2.symm,h3.1⟩
  obtain ⟨o,_,run⟩ := bound run
  obtain ⟨out,_,run⟩ := bound run
  obtain ⟨defers,_,run⟩ := bound run
  obtain ⟨code,_,run⟩ := bound run
  obtain ⟨rel,hrel,run⟩ := bound run
  have rel_is : rel = true → self.inputs.opts.gnu = true ∧ inSection rtype ∧ fixed t2 = true := by
    rintro rfl
    rcases tested hrel with ⟨gnu,hrel⟩ | ⟨_,hrel⟩
    swap
    · cases ok_inj hrel
    obtain ⟨b,hb,hrel⟩ := bound hrel
    rw [absolute_is] at hb
    refine ⟨gnu,(?_ : inSection rtype ∧ fixed t2 = true)⟩
    rcases tested hrel with ⟨yes,hrel⟩ | ⟨_,hrel⟩
    swap
    · simp at hrel
    rcases tested hrel with ⟨_,hrel⟩ | ⟨_,hrel⟩
    swap
    · cases ok_inj hrel
    refine ⟨?_,(ok_inj hb).trans yes⟩
    unfold inSection
    split at hrel
    · exact .inl rfl
    · exact .inr rfl
    · cases ok_inj hrel
  have same : t2 = target ∨ (self.inputs.opts.gnu = true ∧ inSection rtype ∧ target.kind = .Image none) := same.imp_right fun h => ⟨h.1,h.2.1,h.2.2.2⟩
  -- The short form comes last in both branches.
  have last : ∀ {off num ab de} {b1 : Bool} {x : Result Bool} {y z : Result (core.result.Result relocations.Plan anyhow.Error)}, bald_pe_write_types.RelocTarget.absolute t2 = ok b1 →
      (if rel = true then self.inputs.opts.gnu = true ∧ inSection rtype ∧ fixed t2 = true else
        bald_pe_relocation_routing.target_section t2 self.inputs.prepared self.machine rtype = ok (.Ok (off,num))) →
      (if self.dwarf = true then x else ok false) = ok de →
      ((if false = true then y else
        if (self.machine != bald_coff_types.IMAGE_FILE_MACHINE_AMD64) = true then ok (core.result.Result.Ok (⟨t2,false,rel,off,num,none,ab,de,defers,code,.No⟩ : relocations.Plan)) else
        if self.dwarf = true then z else
        if b1 = true then ok (.Ok ⟨t2,false,rel,off,num,none,ab,de,defers,code,.No⟩) else do
          let fast ← bald_pe_image_relocations.bald_pe_fast_reloc.loaded_amd64 rtype t2.rva self.inputs.opts.image_base
          ok (.Ok ⟨t2,false,rel,off,num,none,ab,de,defers,code,fast⟩)) : Result (core.result.Result relocations.Plan anyhow.Error)) = ok (.Ok p) →
      Decided self target rtype p := by
    intro off num ab de b1 x y z number home debug run
    rw [loaded] at debug run
    have debug := (ok_inj debug).symm
    simp only [Bool.false_eq_true,ite_false] at run
    rcases tested run with ⟨_,run⟩ | ⟨x64,run⟩
    · cases ok_inj run; exact ⟨same,rfl,rfl,debug,home,.inl rfl⟩
    rcases tested run with ⟨_,run⟩ | ⟨moving,run⟩
    · cases ok_inj run; exact ⟨same,rfl,rfl,debug,home,.inl rfl⟩
    obtain ⟨f,hf,run⟩ := bound run
    cases ok_inj run
    rw [absolute_is] at number
    exact ⟨same,rfl,rfl,debug,home,.inr ⟨UScalar.eq_of_val_eq (by simpa using x64),by rw [ok_inj number]; simpa using moving,hf⟩⟩
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · obtain ⟨base,hbase,run⟩ := bound run
    cases ok_inj (show ok (none : Option Std.U16) = ok base from hbase)
    obtain ⟨i,_,run⟩ := bound run
    obtain ⟨o1,_,run⟩ := bound run
    obtain ⟨ab,_,run⟩ := bound run
    obtain ⟨de,hde,run⟩ := bound run
    obtain ⟨b1,hb1,run⟩ := bound run
    obtain ⟨routed,_,run⟩ := bound run
    exact last hb1 (by rw [ite_eq_left yes]; exact rel_is yes) hde run
  · obtain ⟨r,hr,run⟩ := bound run
    obtain ⟨cf,hcf,run⟩ := bound run
    cases r with
    | Err e =>
      cases ok_inj hcf
      obtain ⟨_,_,run⟩ := bound run
      cases ok_inj run
    | Ok v =>
      cases ok_inj hcf
      obtain ⟨off,num⟩ := v
      obtain ⟨ab,_,run⟩ := bound run
      obtain ⟨de,hde,run⟩ := bound run
      obtain ⟨b1,hb1,run⟩ := bound run
      obtain ⟨routed,_,run⟩ := bound run
      exact last hb1 (by rw [ite_eq_right no]; exact hr) hde run

/-- The target is in an output section. -/
def Housed (t : Target) : Prop := ∃ o, t.kind = .Image (some o)

/-- Then the plan has the target that it got. -/
theorem kept {self : relocations.Decide} {target : Target} {rtype : Std.U16} {p : relocations.Plan} (h : Decided self target rtype p)
    (plain : self.inputs.opts.gnu = true → inSection rtype → Housed target) : p.target = target ∧ p.gnu_section_relative = false := by
  obtain ⟨same,_,_,_,home,_⟩ := h
  have same : p.target = target := same.resolve_right fun ⟨gnu,kind,alone⟩ => by
    obtain ⟨o,is⟩ := plain gnu kind
    rw [is] at alone
    cases alone
  refine ⟨same,?_⟩
  cases e : p.gnu_section_relative with
  | false => rfl
  | true =>
    rw [ite_eq_left e,same] at home
    obtain ⟨gnu,kind,number⟩ := home
    obtain ⟨o,is⟩ := plain gnu kind
    rw [fixed,is] at number
    cases number

#print axioms plan_run
end PlanRun
