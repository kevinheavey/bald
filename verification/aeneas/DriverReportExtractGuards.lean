import ResolveWalk

/-! Guard projections of DriverProductionDuplicateWalk, on the types extracted
with the reporter. Both table reads are justified by a successful return. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_input_types bald_resolve_types bald_args_diagnostics region
namespace DriverReportExtract
variable {σ : Type} [Foreign σ]

/-- region.rs, just_section. The checked subtraction and short metadata
both yield false when there is no per-global flag. -/
def justSection (inputs : Inputs (σ := σ)) (f j : Nat) : Bool :=
  inputs.files.val[f]?.any fun v =>
    v.first_global.val ≤ j && v.gsym_meta.val[j - v.first_global.val]?.any
      fun m => m.flags.val &&& 32 != 0

def absolute (inputs : Inputs (σ := σ)) (f j : Nat) : Option Nat := do
  let v ← inputs.files.val[f]?
  let x ← v.symbols.val[j]?
  guard (x.st_shndx.val = 0xfff1)
  return x.st_value.val

/-- The GNU branch of the suppression test, where both LLD-only tests
short circuit. The caller uses this equation for completed calls only. -/
def suppressed (inputs : Inputs (σ := σ)) (prev : Definition) (f j : Nat) : Bool :=
  justSection inputs f j ||
    match prev with
    | .Section old =>
      let a := (show Std.U32 from old.file).val
      let b := (show Std.U32 from old.sym).val
      justSection inputs a b || (absolute inputs f j).any fun x => absolute inputs a b == some x
    | _ => false

theorem just_exact {inputs : Inputs (σ := σ)} {f j : Std.Usize} {v : ObjectFile (σ := σ)}
    (hv : inputs.files.val[f.val]? = some v) :
    just_section v j = ok (justSection inputs f.val j.val) := by
  have sub := Usize.checked_sub_bv_spec j v.first_global
  simp only [justSection,hv,Option.any_some]
  cases e : Usize.checked_sub j v.first_global with
  | none =>
    rw [e] at sub
    simp [just_section,lift,e,core.option.Option.and_then,core.option.Option.is_some_and,Nat.not_le.mpr sub]
  | some i =>
    rw [e] at sub
    simp only [just_section,lift,e,bind_ok,core.option.Option.and_then,
      just_section.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared1GsymMeta.call_once,
      ObjectFile.gsym_meta_all,core.slice.Slice.get,sub.1,decide_true,Bool.true_and,← sub.2.1]
    change core.option.Option.is_some_and _ v.gsym_meta.val[i.val]? () = _
    cases m : v.gsym_meta.val[i.val]? with
    | none => simp [core.option.Option.is_some_and]
    | some row =>
      simp [core.option.Option.is_some_and,
        just_section.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1GsymMetaBool.call_once,
        bald_input_facts.member.GsymMeta.JUST_SYMBOLS_SECTION,lift]
      rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]; simp [UScalar.eq_equiv]

private theorem unpack {α β : Type} {m : Result α} {k : α → Result β} {y : β}
    (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := by
  cases m <;> simp_all

private theorem atIndex {α : Type} {s : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  change s[i]? = _
  cases e : s[i]? <;> simp [e] at h ⊢
  exact h

theorem absolute_exact {inputs : Inputs (σ := σ)} {f j : Std.Usize} {v : ObjectFile (σ := σ)}
    {p : InputSymbolId} {b : Bool} (hv : inputs.files.val[f.val]? = some v)
    (ran : same_absolute inputs.files (.Section p) v j false = ok b) :
    b = ((absolute inputs f.val j.val).any fun x =>
      absolute inputs (show Std.U32 from p.file).val (show Std.U32 from p.sym).val == some x) := by
  simp only [same_absolute,FileId.index,SymbolId.index,bind_ok] at ran
  obtain ⟨old,h₁,ran⟩ := unpack ran
  obtain ⟨a,h₂,ran⟩ := unpack ran
  obtain ⟨c,h₃,ran⟩ := unpack ran
  have oldFile := atIndex h₁
  have oldSym := atIndex h₂
  have sym := atIndex h₃
  simp only [U32.cast_Usize_val_eq] at oldFile oldSym
  simp [absolute,hv,oldFile,oldSym,sym]
  simp [bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,UScalar.eq_equiv] at ran
  by_cases ha : a.st_shndx.val = 65521 <;> by_cases hc : c.st_shndx.val = 65521 <;>
    by_cases he : a.st_value.val = c.st_value.val <;> simp [ha,hc,he,guard] at ran ⊢ <;>
    first | exact ran | exact ran.trans (beq_eq_false_iff_ne.mpr he).symm

private def priorFlag (inputs : Inputs (σ := σ)) (d : Definition) : Bool :=
  match d with
  | .Section p => justSection inputs (show Std.U32 from p.file).val (show Std.U32 from p.sym).val
  | _ => false

variable [Calls σ]

/-- The vector equation of DriverProductionDuplicate.Clashes on the reporter’s own
extracted types. The borrowed inputs are preserved for the next call.
Every successful GNU call is covered, including arbitrary previous definitions,
unique collisions, missing metadata and either kind of suppression. -/
theorem gnu_push (c : Clashes (σ := σ)) (g : Global (σ := σ)) (f j : Std.Usize)
    (collision : bald_resolve_binding.Collision) (out : Clashes (σ := σ))
    (gnu : c.inputs.policy.lld_duplicates = false)
    (ran : Clashes.Insts.Bald_resolve_walkReport.report c g f j collision = ok out) :
    out.inputs = c.inputs ∧
    if suppressed c.inputs g.def f.val j.val then out.errors = c.errors
    else ∃ e : ResolveError, e.kind = .Duplicate ∧ alloc.vec.Vec.push c.errors e = ok out.errors := by
  unfold Clashes.Insts.Bald_resolve_walkReport.report at ran
  obtain ⟨v,read,ran⟩ := unpack ran
  have hv := atIndex read
  simp only [gnu,Bool.false_eq_true,ite_false,just_exact (inputs := c.inputs) (j := j) hv,bind_ok] at ran
  cases cur : justSection c.inputs f.val j.val with
  | true =>
    simp only [cur,ite_true,ok.injEq] at ran
    subst out
    simp [suppressed,cur]
  | false =>
    simp only [cur,Bool.false_eq_true,ite_false] at ran
    obtain ⟨b,prior,ran⟩ := unpack ran
    have old : priorFlag c.inputs g.def = b := by
      cases defn : g.def <;> rw [defn] at prior
      case Section p =>
        simp only [FileId.index,SymbolId.index,bind_ok] at prior
        obtain ⟨obj,at_,prior⟩ := unpack prior
        have h := just_exact (inputs := c.inputs) (j := UScalar.cast .Usize p.sym) (atIndex at_)
        simp only [h,bind_ok] at prior
        simp only [priorFlag]
        simp only [U32.cast_Usize_val_eq] at prior
        cases t : justSection c.inputs (show Std.U32 from p.file).val (show Std.U32 from p.sym).val <;> simpa [t] using prior
      all_goals simpa [priorFlag] using prior
    cases b
    · simp only [Bool.false_eq_true,ite_false] at ran
      obtain ⟨eq,ab,ran⟩ := unpack ran
      have guard : suppressed c.inputs g.def f.val j.val = eq := by
        cases defn : g.def <;> rw [defn] at old ab
        case Section p =>
          simp only [priorFlag] at old
          simpa [suppressed,cur,old] using (absolute_exact (inputs := c.inputs) hv ab).symm
        all_goals simpa [suppressed,cur,same_absolute] using ab
      rw [guard]
      cases eq
      · simp only [Bool.false_eq_true,ite_false] at ran ⊢
        obtain ⟨⟨src,place⟩,_,ran⟩ := unpack ran
        obtain ⟨_,_,ran⟩ := unpack ran
        obtain ⟨_,_,ran⟩ := unpack ran
        simp only [core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,alloc.fmt.format,
          core.hint.must_use,ResolveError.new,core.fmt.Arguments,core.fmt.rt.Argument,bind_ok] at ran
        obtain ⟨es,push,ran⟩ := unpack ran
        obtain ⟨ps,_,ran⟩ := unpack ran
        have h := ok_injective ran
        subst out
        exact ⟨rfl,_,rfl,push⟩
      · simp only [ite_true,ok.injEq] at ran
        subst out
        exact ⟨rfl,rfl⟩
    · simp only [ite_true,ok.injEq] at ran
      subst out
      have guard : suppressed c.inputs g.def f.val j.val = true := by
        cases defn : g.def <;> rw [defn] at old <;> simp [priorFlag] at old
        simp [suppressed,old]
      simp [guard]

#print axioms just_exact
#print axioms absolute_exact
#print axioms gnu_push
end DriverReportExtract
