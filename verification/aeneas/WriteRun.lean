import PeImageRelocations
import ParseRun

/-! Which part of `write` wrote a field. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
namespace WriteRun
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem handed {e : anyhow.Error} {x : core.result.Result Unit anyhow.Error}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) (.Err e) = ok x) :
    ∃ e', x = .Err e' := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨e',_,h⟩ := bound h
  exact ⟨e',(ok_inj h).symm⟩

theorem interval (x : Std.U16) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 ⟨15#u16,20#u16,false⟩ x =
      ok (decide (15 ≤ x.val ∧ x.val ≤ 20)) := by
  unfold core.ops.range.RangeInclusive.contains
  change Aeneas.Std.bind (ok (decide (15 ≤ x.val))) (fun b => if !b then ok false else ok (decide (x.val ≤ 20))) = _
  rw [bind_ok,Bool.decide_and]
  cases decide (15 ≤ x.val) <;> simp

abbrev Moves := alloc.vec.Vec (Std.U64 × Std.U16)

variable (output : bald_parallel_write.SharedMut Std.U8) (inputs : relocations.RelocationInputs) (object : bald_coff.CoffObject)
  (machine : Std.U16) (site : relocations.FieldSite) (plan : relocations.Plan)

/-- What the shared writer gets for an address or number. -/
def input (aim : Std.U64 × Bool) : bald_pe_image_relocations.bald_pe_reloc_field.RelocInput where
  target_absolute := aim.2
  machine := machine
  field := UScalar.cast .Usize site.reloc.virtual_address
  rtype := site.reloc.rtype
  target_rva := aim.1
  target_section_offset := plan.target_section_offset
  target_section_number := plan.target_section_number
  site_rva := site.rva
  image_base := inputs.opts.image_base

/-- The writers that can have written the field, after the short form didn't. -/
inductive Full (file : Slice Std.U8) (base : Moves) (aim : Std.U64 × Bool) (file' : Slice Std.U8) (base' : Moves) : Prop
  | relative (gnu : inputs.opts.gnu = true) (moving : aim.2 = false) (x64 : machine = bald_coff_types.IMAGE_FILE_MACHINE_AMD64)
      (did : bald_pe_image_relocations.bald_pe_gnu_reach.apply_relative file site.reloc (aim.1,site.rva) = ok (true,file')) (same : base' = base)
  | narrow (gnu : inputs.opts.gnu = true) (kind : 15 ≤ site.reloc.rtype.val ∧ site.reloc.rtype.val ≤ 20)
      (did : bald_pe_write_reloc.gnu_extensions.apply file (input inputs machine site plan aim) base inputs.opts.fixed = ok (.Ok true,file',base'))
  | shared (did : bald_pe_write_reloc.apply_reloc_with_weak relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool file
      (input inputs machine site plan aim) base (inputs,object,site.section,site.reloc.symbol) = ok (.Ok (),file',base'))
  | refused {f b e} (first : bald_pe_write_reloc.apply_reloc_with_weak relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool file
      (input inputs machine site plan aim) base (inputs,object,site.section,site.reloc.symbol) = ok (.Err e,f,b))
      (did : relocations.refused inputs f (input inputs machine site plan aim) site plan.target b e = ok (.Ok (),file',base'))

/-- **What `write` did,** if it succeeds. -/
theorem write_run (still : ∀ f r x g, bald_pe_image_relocations.bald_pe_gnu_reach.apply_relative f r x = ok (false,g) → g = f)
    (untouched : ∀ f i b fixed g c, bald_pe_write_reloc.gnu_extensions.apply f i b fixed = ok (.Ok false,g,c) → g = f ∧ c = b) {file file' : Slice Std.U8} {base base' : Moves} (plain : plan.unresolved_base = none)
    (run : relocations.write output inputs object machine file site plan base = ok (.Ok (),file',base')) :
    bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast plan.fast file (UScalar.cast .Usize site.reloc.virtual_address) site.rva base = ok (true,file',base') ∨
    ∃ f b aim, bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast plan.fast file (UScalar.cast .Usize site.reloc.virtual_address) site.rva base = ok (false,f,b) ∧
      relocations.aim { output with borrow := () } inputs.prepared site plan = ok (.Ok aim) ∧
      Full inputs object machine site plan f b aim file' base' := by
  unfold relocations.write at run
  simp only [lift,plain,bind_ok,bind_tc_ok] at run
  obtain ⟨⟨done,f,b⟩,fast,run⟩ := bound run
  rw [fast]
  cases done with
  | true => left; simp at run ⊢; exact run
  | false =>
    right
    obtain ⟨⟨r,f2,b2,b3,b4⟩,inner,run⟩ := bound run
    obtain ⟨aimed,ha,inner⟩ := bound inner
    cases aimed with
    | Err e =>
      exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_ok,bind_tc_ok] at inner
      cases ok_inj inner
      cases ok_inj run
    | Ok aim =>
      obtain ⟨goal,fixed⟩ := aim
      refine ⟨f,b,(goal,fixed),rfl,ha,?_⟩
      obtain ⟨cf,hc,inner⟩ := bound inner
      cases ok_inj hc
      dsimp only at inner
      obtain ⟨⟨r2,f3,b5,early⟩,first,inner⟩ := bound inner
      obtain ⟨⟨r3,f4,b6,e2⟩,second,inner⟩ := bound inner
      obtain ⟨e3,_,inner⟩ := bound inner
      cases ok_inj inner
      have run : r = .Ok () ∧ f2 = file' ∧ b2 = base' := by
        rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        · cases ok_inj run; exact ⟨rfl,rfl,rfl⟩
        rcases tested run with ⟨_,run⟩ | ⟨_,run⟩ <;> (cases ok_inj run; exact ⟨rfl,rfl,rfl⟩)
      obtain ⟨rfl,rfl,rfl⟩ := run
      have first : (early = true ∧ (r2 = .Ok () → Full inputs object machine site plan f b (goal,fixed) f3 b5)) ∨
          (early = false ∧ r2 = .Ok () ∧ f3 = f ∧ b5 = b) := by
        rcases tested first with ⟨gnu,first⟩ | ⟨_,first⟩
        swap
        · cases ok_inj first; exact .inr ⟨rfl,rfl,rfl,rfl⟩
        obtain ⟨c,_,first⟩ := bound first
        rcases tested first with ⟨_,first⟩ | ⟨_,first⟩
        swap
        · cases ok_inj first; exact .inr ⟨rfl,rfl,rfl,rfl⟩
        obtain ⟨⟨g,b7,done⟩,try_,first⟩ := bound first
        obtain ⟨⟨r4,b8⟩,reached,first⟩ := bound first
        obtain ⟨b9,flag,first⟩ := bound first
        cases ok_inj first
        have tried : (done = true ∧ Full inputs object machine site plan f b (goal,fixed) f3 b5) ∨ (done = false ∧ f3 = f ∧ b5 = b) := by
          rcases tested try_ with ⟨_,try_⟩ | ⟨moving,try_⟩
          · cases ok_inj try_; exact .inr ⟨rfl,rfl,rfl⟩
          rcases tested try_ with ⟨x64,try_⟩ | ⟨_,try_⟩
          swap
          · cases ok_inj try_; exact .inr ⟨rfl,rfl,rfl⟩
          obtain ⟨⟨d,g⟩,did,try_⟩ := bound try_
          cases ok_inj try_
          cases done with
          | true => exact .inl ⟨rfl,.relative gnu (by simpa using moving) x64 did rfl⟩
          | false => exact .inr ⟨rfl,still _ _ _ _ did,rfl⟩
        rcases tested reached with ⟨_,reached⟩ | ⟨no,reached⟩
        · cases ok_inj reached
          cases ok_inj flag
          rcases tried with ⟨_,h⟩ | ⟨rfl,_⟩
          · exact .inl ⟨rfl,fun _ => h⟩
          · contradiction
        obtain ⟨_,rfl,rfl⟩ : done = false ∧ f3 = f ∧ b5 = b := tried.resolve_left fun h => no h.1
        obtain ⟨r5,_,reached⟩ := bound reached
        obtain ⟨cf,hc,reached⟩ := bound reached
        cases r5 with
        | Ok _ => cases ok_inj hc; cases ok_inj reached; cases ok_inj flag; exact .inr ⟨rfl,rfl,rfl,rfl⟩
        | Err e =>
          cases ok_inj hc
          obtain ⟨_,no,reached⟩ := bound reached
          obtain ⟨_,rfl⟩ := handed no
          cases ok_inj reached; cases ok_inj flag; exact .inl ⟨rfl,by rintro ⟨⟩⟩
      rcases first with ⟨rfl,h⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · cases ok_inj second; exact h rfl
      simp only [Bool.false_eq_true,ite_false] at second
      obtain ⟨⟨r4,f5,b7,early⟩,narrow,third⟩ := bound second
      have narrow : (early = true ∧ (r4 = .Ok () → Full inputs object machine site plan f3 b5 (goal,fixed) f5 b7)) ∨ (early = false ∧ f5 = f3 ∧ b7 = b5) := by
        rcases tested narrow with ⟨gnu,narrow⟩ | ⟨_,narrow⟩
        swap
        · cases ok_inj narrow; exact .inr ⟨rfl,rfl,rfl⟩
        obtain ⟨range,made,narrow⟩ := bound narrow
        obtain ⟨c,within,narrow⟩ := bound narrow
        rcases tested narrow with ⟨inside,narrow⟩ | ⟨_,narrow⟩
        swap
        · cases ok_inj narrow; exact .inr ⟨rfl,rfl,rfl⟩
        have kind : 15 ≤ site.reloc.rtype.val ∧ site.reloc.rtype.val ≤ 20 := by
          subst inside
          cases ok_inj made
          rw [interval] at within
          exact of_decide_eq_true (ok_inj within)
        obtain ⟨⟨r5,f6,b8⟩,did,narrow⟩ := bound narrow
        obtain ⟨cf,hc,narrow⟩ := bound narrow
        obtain ⟨⟨r6,f7,b9,more⟩,last,narrow⟩ := bound narrow
        obtain ⟨b10,flag,narrow⟩ := bound narrow
        cases ok_inj narrow
        cases r5 with
        | Ok yes =>
          cases ok_inj hc
          obtain ⟨⟨r7,b11⟩,chosen,last⟩ := bound last
          cases ok_inj last
          cases yes with
          | true => cases ok_inj chosen; cases ok_inj flag; exact .inl ⟨rfl,fun _ => .narrow gnu kind did⟩
          | false => cases ok_inj chosen; cases ok_inj flag; exact .inr ⟨rfl,untouched _ _ _ _ _ _ did⟩
        | Err e =>
          cases ok_inj hc
          obtain ⟨_,no,last⟩ := bound last
          obtain ⟨_,rfl⟩ := handed no
          cases ok_inj last
          cases ok_inj flag
          exact .inl ⟨rfl,by rintro ⟨⟩⟩
      rcases narrow with ⟨rfl,h⟩ | ⟨rfl,rfl,rfl⟩
      · cases ok_inj third; exact h rfl
      simp only [uncurry,Bool.false_eq_true,ite_false] at third
      obtain ⟨⟨done,f6,b8⟩,did,third⟩ := bound third
      obtain ⟨⟨r5,f7,b9⟩,last,third⟩ := bound third
      cases ok_inj third
      cases done with
      | Ok _ => cases ok_inj last; exact .shared did
      | Err e => exact .refused did last

#print axioms write_run
end WriteRun
