import LinkPicDirectLoad

/-! Check the input bytes and the selected x86-64 register of each
alternate encoding. The opcode and ModRM fields come from the input
data, independently of the candidate output image. -/
namespace LinkReference.Pic.DirectLoad
open LinkObjects LinkPlan LinkResolve Relr.Elf

variable {p : Part} {a : Site} {c : Change} {src : Fixed.Resolution} {relax : Bool} {opcode : Site → Option Nat}

theorem decoded (ok : decode src relax opcode p a = some c) :
    let n := a.offset
    c.site = a ∧ a.kind = .pc32 ∧ permitted src relax a ∧ opcode a ≠ some 0x8b ∧
    partPermissions p = 5 ∧ a.addend = -4 ∧ 3 ≤ n ∧ flat p (n-3) = true ∧
    ∃ rex rm, literalAt p (n-3) = some rex ∧ (rex = 0x48 ∨ rex = 0x4c) ∧
      literalAt p (n-2) = some 0x8b ∧ literalAt p (n-1) = some rm ∧ rm &&& 0xc7 = 5 ∧
      (((p.got.lookup n = some 9 ∨ (p.got.lookup n = some 42 ∧ relax = true)) ∧
        c.immediate = false ∧ c.edits = [⟨n-2,0x8d⟩]) ∨
       (p.got.lookup n = some 42 ∧ c.immediate = true ∧ c.edits = immediateEdits n rex rm)) := by
  unfold decode at ok
  obtain ⟨_,site,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rex,atRex,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rm,atRm,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bytes,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at site bytes
  obtain ⟨kind,code,perm,addend,span,pfx,name,changed⟩ := site
  obtain ⟨r,op,valid⟩ := bytes
  split at ok <;> rename_i choice <;> cases ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at choice
    refine ⟨rfl,kind,name,changed,perm,addend,span,pfx,rex,rm,atRex,r,op,atRm,valid,.inl ⟨?_,rfl,rfl⟩⟩
    exact code.imp_right fun h => ⟨h,by simp [h] at choice; exact choice.1⟩
  · simp only [Bool.or_eq_true,beq_iff_eq,not_or] at choice
    exact ⟨rfl,kind,name,changed,perm,addend,span,pfx,rex,rm,atRex,r,op,atRm,valid,
      .inr ⟨code.resolve_left choice.1,rfl,rfl⟩⟩

theorem permitted_target (ok : decode src relax opcode p a = some c) :
    ((src.weakDynamic = true ∧ a.key = some (key WeakDynamic.name.bytes)) ∨
      (a.weakUndef = true ∧ ∃ k, a.key = some k ∧ lookup src.job.source.input k = none ∧
        weakOnly src.job.source.input k = true)) ∨
    (relax = true ∧ ((∃ k, a.key = some k ∧ boundary src k = true) ∨
      relaxable src.job a.key = true)) := by
  have h := (decoded ok).2.2.1
  simpa only [permitted,absentKey,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Option.any_eq_true,Option.isNone_iff_eq_none] using h

end LinkReference.Pic.DirectLoad
