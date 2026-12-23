import SectionRows

/-! Where the section names and the header table go in the file. -/
open Aeneas Aeneas.Std Result
namespace SectionBytes
open bald_output_section_headers FileParts SectionRows
set_option linter.unusedSimpArgs false
-- The two builds subtract offsets in different ways.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

def shdrBytes (h : Shdr) : List Std.U8 :=
  little 4 h.sh_name.val ++ little 4 h.sh_type.val ++ little 8 h.sh_flags.val ++ little 8 h.sh_addr.val ++
    little 8 h.sh_offset.val ++ little 8 h.sh_size.val ++ little 4 h.sh_link.val ++ little 4 h.sh_info.val ++
    little 8 h.sh_addralign.val ++ little 8 h.sh_entsize.val

theorem shdr_length (h : Shdr) : (shdrBytes h).length = 64 := by simp [shdrBytes,little_length]

theorem table_length (rows : List Shdr) : (rows.flatMap shdrBytes).length = 64 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [List.flatMap_cons,List.length_append,ih,shdr_length,List.length_cons]; omega

theorem shdr_run (rows : Slice Shdr) (fits : 64 * rows.val.length ≤ Std.Usize.max) :
    ∃ s, shdr_bytes rows = ok s ∧ s.val = rows.val.flatMap shdrBytes := by
  have fits : (rows.val.flatMap shdrBytes).length ≤ Std.Usize.max := by rwa [table_length]
  refine ⟨.from (rows.val.flatMap shdrBytes) fits,?_,by simp⟩
  unfold shdr_bytes
  exact dite_eq_left fits

theorem size64 (s : Slice Std.U8) : (UScalar.cast .U64 (Slice.len s)).val = s.val.length := by
  rw [UScalar.cast_val_eq,Slice.len_val]
  exact Nat.mod_eq_of_lt (length64 s)

/-- The part of the file at an offset, if it lies in the tail. -/
theorem part (tail : Slice Std.U8) (base at_ len : Std.U64) (lo : base.val ≤ at_.val)
    (hi : at_.val - base.val + len.val ≤ tail.val.length) : ∃ s back, region tail base at_ len = ok (some s,back) ∧
      s.val.length = len.val ∧ ∀ t : Slice Std.U8, t.val.length = len.val →
        (back (some t)).val = tail.val.take (at_.val - base.val) ++ t.val ++ tail.val.drop (at_.val - base.val + len.val) := by
  have size := size64 tail
  obtain ⟨d,one,one',vd⟩ := Straight.minus64 at_ base lo
  obtain ⟨e,two,two',ve⟩ := Straight.minus64 (UScalar.cast .U64 (Slice.len tail)) len (by rw [size]; omega)
  have top := tail.property
  have narrow (x : Std.U64) (h : x.val ≤ tail.val.length) : (UScalar.cast .Usize x).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h top) (by scalar_tac))
  obtain ⟨f,three,three',vf⟩ := Straight.plusSize (UScalar.cast .Usize d) (UScalar.cast .Usize len)
    (by rw [narrow d (by omega),narrow len (by omega)]; omega)
  rw [narrow d (by omega),narrow len (by omega)] at vf
  obtain ⟨s,back,get,ls,keep⟩ := middle tail (UScalar.cast .Usize d) f (by rw [narrow d (by omega)]; omega) (by omega)
  rw [narrow d (by omega)] at ls keep
  refine ⟨s,back,?_,by omega,fun t ht => ?_⟩
  · have a : ¬at_ < base := by change ¬at_.val < base.val; omega
    have b : ¬len > UScalar.cast .U64 (Slice.len tail) := by change ¬(UScalar.cast .U64 (Slice.len tail)).val < len.val; omega
    have c : ¬d > e := by change ¬e.val < d.val; omega
    unfold region
    simp only [a,b,c,ite_false,lift,bind_ok,one,one',two,two',three,three',get]
  · rw [keep t (by omega),vf,vd]

theorem placed (tail : Slice Std.U8) (base at_ : Std.U64) (bytes : Slice Std.U8) (outside : Str) (lo : base.val ≤ at_.val)
    (hi : at_.val - base.val + bytes.val.length ≤ tail.val.length) : ∃ v, put tail base at_ bytes outside = ok (.Ok (),v) ∧
      v.val = tail.val.take (at_.val - base.val) ++ bytes.val ++ tail.val.drop (at_.val - base.val + bytes.val.length) := by
  have size := size64 bytes
  obtain ⟨s,back,run,ls,keep⟩ := part tail base at_ (UScalar.cast .U64 (Slice.len bytes)) lo (by omega)
  refine ⟨back (some bytes),?_,by rw [keep bytes (by omega),size]⟩
  unfold put
  simp only [lift,bind_ok,run,uncurry_apply_pair,copied s bytes (by omega)]

/-- The file from `base` on. The symbol tables stay, and the names and the header table follow. -/
theorem wrote (tail : Slice Std.U8) (base : Std.U64) (l : TailLayout) (plan : SectionHeaderPlan) (t : SymbolTables) (ret : Returns σ l)
    (arch : l.arch = .X86_64)
    (size : plan.name_offsets.val.length = l.order.val.length) (valid : ∀ id ∈ l.order.val, number id < l.outsecs.val.length)
    (few : l.order.val.length < 2 ^ 31) (sources : l.emit_relocs.val.length + l.link_order_targets.val.length ≤ Std.Usize.max)
    (lo : base.val ≤ plan.shstrtab_off.val) (order : plan.shstrtab_off.val + plan.shstrtab.val.length ≤ plan.shoff.val)
    (fits : plan.shoff.val - base.val +
      64 * (l.order.val.length + SectionRows.one plan.symtab_name + SectionRows.one plan.strtab_name + SectionRows.one plan.symtab_shndx + 2) = tail.val.length) :
    ∃ v rows, write (σ := σ) tail base l plan t = ok (.Ok (),v) ∧ Table l plan rows ∧
      v.val = tail.val.take (plan.shstrtab_off.val - base.val) ++ plan.shstrtab.val ++
        List.replicate (plan.shoff.val - plan.shstrtab_off.val - plan.shstrtab.val.length) 0#u8 ++ rows.flatMap shdrBytes := by
  obtain ⟨rows,run,good⟩ := table (σ := σ) l plan t ret size valid few sources
  have count : rows.val.length = l.order.val.length + SectionRows.one plan.symtab_name + SectionRows.one plan.strtab_name +
      SectionRows.one plan.symtab_shndx + 2 := by
    obtain ⟨_,outs,side,_,is,_,_,_,n,_,m,_⟩ := good.parts
    rw [is]
    simp only [List.length_cons,List.length_append,List.length_nil,n,m]
    omega
  rw [← count] at fits
  have top := tail.property
  have total := length64 plan.shstrtab
  let e := core.num.U64.saturating_add plan.shstrtab_off (UScalar.cast .U64 (Slice.len plan.shstrtab))
  have ve : e.val = plan.shstrtab_off.val + plan.shstrtab.val.length := by
    have := saturates plan.shstrtab_off (UScalar.cast .U64 (Slice.len plan.shstrtab)) (by rw [size64]; have := plan.shoff.hBounds; scalar_tac)
    rwa [size64] at this
  obtain ⟨v1,run1,e1⟩ := placed tail base plan.shstrtab_off plan.shstrtab (toStr "section-name table lies outside the tail buffer") lo (by omega)
  have l1 : v1.val.length = tail.val.length := by
    rw [e1]; simp only [List.length_append,List.length_take,List.length_drop]; omega
  obtain ⟨g,gap,gap',vg⟩ := Straight.minus64 plan.shoff e (by omega)
  obtain ⟨pad,back,run2,lp,keep⟩ := part v1 base e g (by omega) (by omega)
  obtain ⟨z,fill,vz⟩ : ∃ z : Slice Std.U8, core.slice.Slice.fill core.clone.CloneU8 pad 0#u8 = ok z ∧ z.val = List.replicate pad.val.length 0#u8 := by
    obtain ⟨z,h1,_,h2⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 pad 0#u8 (by simp [core.clone.CloneU8]))
    exact ⟨z,h1,by simpa using h2⟩
  have e2 := keep z (by rw [vz,List.length_replicate]; exact lp)
  have l2 : (back (some z)).val.length = tail.val.length := by
    rw [e2]; simp only [List.length_append,List.length_take,List.length_drop,vz,List.length_replicate]; omega
  have de : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨b,run3,vb⟩ := shdr_run (alloc.vec.Vec.deref rows) (by rw [de]; omega)
  rw [de] at vb
  have lb : b.val.length = 64 * rows.val.length := by rw [vb,table_length]
  obtain ⟨v3,run4,e3⟩ := placed (back (some z)) base plan.shoff b write.OUTSIDE (by omega) (by omega)
  have narrow : bald_elf_types.Arch.is_32bit l.arch = ok false := by rw [arch]; simp [bald_elf_types.Arch.is_32bit]
  refine ⟨v3,rows.val,?_,good,?_⟩
  · unfold write
    have order' : ¬e > plan.shoff := by change ¬plan.shoff.val < e.val; omega
    simp only [run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift]
    change (if e > plan.shoff then _ else _) = _
    rw [ite_eq_right order']
    simp only [run1,bind_ok,uncurry_apply_pair]
    first
    | change Std.bind (plan.shoff - e) _ = _
      simp only [gap,bind_ok]
    | change Std.bind (region v1 base e (plan.shoff.wrapping_sub e)) _ = _
      rw [gap']
    change Std.bind (region v1 base e g) _ = _
    simp only [run2,bind_ok,uncurry_apply_pair]
    change Std.bind (core.slice.Slice.fill core.clone.CloneU8 pad 0#u8) _ = _
    simp only [fill,bind_ok]
    simp only [narrow,bind_ok]
    change Std.bind (shdr_bytes (alloc.vec.Vec.deref rows)) _ = _
    simp only [run3,bind_ok]
    exact run4
  · rw [e3,List.drop_of_length_le (by omega),List.append_nil,vb]
    congr 1
    have a : plan.shoff.val - base.val = (plan.shstrtab_off.val - base.val) + plan.shstrtab.val.length + g.val := by omega
    rw [e2,ve]
    have h1 : plan.shstrtab_off.val + plan.shstrtab.val.length - base.val = (plan.shstrtab_off.val - base.val) + plan.shstrtab.val.length := by omega
    have h2 : v1.val.take (plan.shstrtab_off.val - base.val + plan.shstrtab.val.length) = tail.val.take (plan.shstrtab_off.val - base.val) ++ plan.shstrtab.val := by
      rw [e1,List.take_append_of_le_length (by simp only [List.length_append,List.length_take]; omega),List.take_of_length_le (by simp only [List.length_append,List.length_take]; omega)]
    rw [h1,h2,vz,lp,List.take_append_of_le_length (by simp only [List.length_append,List.length_take,List.length_replicate]; omega),
      List.take_of_length_le (by simp only [List.length_append,List.length_take,List.length_replicate]; omega)]
    rw [show g.val = plan.shoff.val - plan.shstrtab_off.val - plan.shstrtab.val.length by omega]

#print axioms wrote
end SectionBytes
