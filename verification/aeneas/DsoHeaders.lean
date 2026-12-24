import DsoSymtab

/-! The headers of a shared library. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open bald_elf_abi (Ehdr Shdr)
variable {σ : Type} [Foreign σ] [Calls σ]

structure EhdrOf (l : List Std.U8) (e : Ehdr) : Prop where
  ident : e.e_ident.val = l.take 16
  kind : e.e_type.val = unsigned (field l 16 2)
  machine : e.e_machine.val = unsigned (field l 18 2)
  phoff : e.e_phoff.val = unsigned (field l 32 8)
  shoff : e.e_shoff.val = unsigned (field l 40 8)
  phentsize : e.e_phentsize.val = unsigned (field l 54 2)
  phnum : e.e_phnum.val = unsigned (field l 56 2)
  shentsize : e.e_shentsize.val = unsigned (field l 58 2)
  shnum : e.e_shnum.val = unsigned (field l 60 2)

/-- The headers of a 64-bit little-endian shared library. A count of sections that does not fit its field is in the first of them. -/
structure Headers (d : List Std.U8) (e : Ehdr) (hs : List Shdr) : Prop where
  fits : 64 ≤ d.length
  file : EhdrOf (field d 0 64) e
  shared : e.e_type.val = 3
  sections : Table 64 ShdrOf d e.e_shoff.val hs
  count : hs.length = if e.e_shnum.val = 0 ∧ e.e_shoff.val ≠ 0 then unsigned (field d (e.e_shoff.val+32) 8) else e.e_shnum.val

theorem headers_ok (host : Host σ) (file : Casts σ Ehdr.Insts.BytemuckPodPod 64 EhdrOf) (section_ : Casts σ Shdr.Insts.BytemuckPodPod 64 ShdrOf)
    {nm : Str} {d : Slice Std.U8} {e hs} (run : headers (σ := σ) nm d = ok (.Ok (e,hs))) : Headers d.val e hs.val := by
  unfold headers at run
  peel run with r first
  pass run with val e_
  subst e_
  peel run with eh read
  obtain ⟨fits,eh_⟩ := record_ok host file first (by decide) read
  have zero : (0#u64 : Std.U64).val = 0 := rfl
  rw [zero] at fits eh_
  peel run with s cut
  peel run with b magic
  skip run with elf
  peel run with i class_
  skip run with wide
  peel run with i1 data_
  skip run with little
  skip run with kind
  have kind_ : eh.e_type.val = 3 := by
    have : eh.e_type.val = bald_elf_types.ET_DYN.val := by simpa using kind
    rw [this,bald_elf_types.ET_DYN]; rfl
  peel run with o arch
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · peel run with e_ no
    cases same run
  peel run with b2 stride
  need run with yes
  -- The table, once the number of its entries is known.
  have table {r r1 : core.result.Result (Slice Shdr) anyhow.Error} {n : Std.Usize} {what C ext display} {f : core.ops.function.FnOnce C Unit String} {c : C}
      (cast : cast_slice (σ := σ) Shdr.Insts.BytemuckPodPod d eh.e_shoff n what = ok r)
      (kept : core.result.Result.Insts.AnyhowContext.with_context ext display f r c = ok r1)
      (rest : (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (eh,val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Ehdr × (Slice Shdr))
            (core.convert.FromSame anyhow.Error) residual) = ok (.Ok (e,hs)))
      (count : n.val = if eh.e_shnum.val = 0 ∧ eh.e_shoff.val ≠ 0 then unsigned (field d.val (eh.e_shoff.val+32) 8) else eh.e_shnum.val) :
      Headers d.val e hs.val := by
    pass rest with t e_
    subst e_
    have is := in_context kept
    subst is
    cases same rest
    obtain ⟨len,rows⟩ := cast_ok host section_ cast (by decide)
    exact ⟨by omega,eh_,kind_,rows,len.trans count⟩
  rcases tested run with ⟨none_,run⟩ | ⟨some_,run⟩
  · have none_ : eh.e_shnum.val = 0 := by rw [none_]; rfl
    rcases tested run with ⟨far,run⟩ | ⟨near,run⟩
    · have far : eh.e_shoff.val ≠ 0 := fun h => by simp [UScalar.eq_of_val_eq (h.trans zero.symm)] at far
      peel run with r1 one
      peel run with r2 kept
      pass run with t e_
      subst e_
      have is := in_context kept
      subst is
      peel run with x at_
      obtain ⟨room,x_⟩ := record_ok host section_ one (by decide) at_
      peel run with n cast
      peel run with r3 rows
      peel run with r4 kept
      refine table rows kept run ?_
      rw [ite_eq_left ⟨none_,far⟩,← same cast,host.kept,x_.size,field_field _ _ _ _ _ (by decide)]
    · have near : eh.e_shoff.val = 0 := by simpa using near
      peel run with n cast
      peel run with r3 rows
      peel run with r4 kept
      refine table rows kept run ?_
      rw [ite_eq_right fun h => h.2 near,← same cast]; simp
  · have some_ : eh.e_shnum.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
    peel run with n cast
    peel run with r3 rows
    peel run with r4 kept
    refine table rows kept run ?_
    rw [ite_eq_right fun h => some_ h.1,← same cast]; simp

#print axioms headers_ok

end bald_dynamic.bald_dso_tables
