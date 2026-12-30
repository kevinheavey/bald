import CoffStrings

/-! **What Bald reads before the symbols, if both linkers accept the object.** -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffSymbols CoffNames CoffDeclare CoffHeader CoffStrings CoffDecode
namespace CoffOpen
set_option linter.unusedSimpArgs false

local macro "dead" h:ident : tactic => `(tactic| (exfalso; (repeat (obtain ⟨_,_,$h⟩ := back $h)); (simp at $h:ident)))

theorem array_end_ok (data : Slice Std.U8) (p n w : Std.Usize) (room : p.val+n.val*w.val ≤ data.val.length) :
    ∃ e, bald_binary_read.array_end data p n w = ok (some e) ∧ e.val = p.val+n.val*w.val := by
  have top := data.property
  obtain ⟨z,mul,zv⟩ : ∃ z : Std.Usize, Usize.checked_mul n w = some z ∧ z.val = n.val*w.val := by
    have spec := Usize.checked_mul_bv_spec n w
    cases e : Usize.checked_mul n w with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  obtain ⟨e,run,ev⟩ := range_end_ok data p z (by omega)
  exact ⟨e,by simp only [bald_binary_read.array_end,lift,mul,core.option.Try.branch,run,bind_ok,bind_tc_ok],by rw [ev,zv]⟩

theorem open_exact {name_ : String} {data : Slice Std.U8} {p : ParsedHeaders} {h : PeLink.Header}
    (run : ParsedHeaders.read name_ data = ok (.Ok p)) (lean : PeLink.header (bytes data.val) = .ok h) :
    ∃ first f nsec, Same h p.header first f ∧ nsec.val = h.sections ∧ section_headers.SectionHeaders.read data first nsec = ok (some p.sections) ∧
      ((Sections.list p.sections).length = h.sections → Headers data h p) := by
  obtain ⟨_,_,fits,order,room⟩ := lean_parts lean
  rw [LinkBytes.bytes_size] at fits room
  unfold ParsedHeaders.read at run
  obtain ⟨text,deref,run⟩ := back run
  obtain ⟨r,head,run⟩ := back run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok r =>
  obtain ⟨o,first,f⟩ := r
  have same := header_exact head lean
  simp only [core.result.Result.Insts.CoreOpsTry.branch,lift,core.mem.size_of,bind_ok,bind_tc_ok,uncurry_apply_pair] at run
  obtain ⟨stop,_,run⟩ := back run
  cases stop with
  | none => dead run
  | some stop =>
  obtain ⟨c,got,run⟩ := back run
  obtain ⟨cr,context,run⟩ := back run
  obtain ⟨cf,branch,run⟩ := back run
  cases cr with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sh =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  have cs : c = some sh := by
    cases c <;> simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at context
    rw [context]
  rw [cs] at got
  dsimp only at run
  obtain ⟨l,view,run⟩ := back run
  obtain ⟨cr,_,run⟩ := back run
  obtain ⟨cf,branch,run⟩ := back run
  cases cr with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  -- The rest, however the first conditions turn out.
  have rest : ∀ {e : Std.Usize} {present : Bool} {st : StringTable} {rec : Slice Std.U8}, StringTable.read text data e present = ok (.Ok st) →
      p = ⟨name_,data,o,sh,rec,f,st⟩ → e.val = h.table+h.rows*h.width → (h.table ≠ 0 → present = true) →
      rec.val = Stub.field data.val h.table (h.rows*h.width) →
      ∃ first f nsec, Same h p.header first f ∧ nsec.val = h.sections ∧ section_headers.SectionHeaders.read data first nsec = ok (some p.sections) ∧
        ((Sections.list p.sections).length = h.sections → Headers data h p) := by
    rintro e present st rec table rfl ev there cut
    refine ⟨first,f,_,same,?_,got,fun len => ⟨rfl,len,same.rows,same.table,same.format,same.width,strings_exact table ev there,by rw [(start_exact table (by omega)).1]; exact ev,(start_exact table (by omega)).2,room,⟨text,deref⟩,cut⟩⟩
    rw [UScalar.cast_val_eq,← same.sections]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le o.number_of_sections.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  have record : (UScalar.cast .Usize (Aeneas.Std.Discriminant.read_discriminant f) : Std.Usize).val = h.width := by
    rw [same.format]
    rcases same.width with w | w <;> rw [w] <;> simp [SymbolFormat.read_discriminant,Discriminant.read_discriminant]
  obtain ⟨e,table,ev⟩ := array_end_ok data (UScalar.cast .Usize o.pointer_to_symbol_table) (UScalar.cast .Usize o.number_of_symbols)
    (UScalar.cast .Usize (Aeneas.Std.Discriminant.read_discriminant f)) (by rw [wide,wide,record,same.table,same.rows]; exact room)
  rw [wide,wide,record,same.table,same.rows] at ev
  simp only [table,bind_ok,bind_tc_ok] at run
  have there : h.table ≠ 0 → ((UScalar.cast .Usize o.pointer_to_symbol_table : Std.Usize) != 0#usize) = true := by
    intro given
    rw [bne_iff_ne]
    intro z
    have := congrArg UScalar.val z
    rw [wide,same.table] at this
    exact given this
  have last : ∀ {m : Result Bool} {rec : Slice Std.U8} {k : core.ops.control_flow.ControlFlow (core.result.Result Never anyhow.Error) StringTable →
        Result (core.result.Result ParsedHeaders anyhow.Error)}, (∀ st, k (.Continue st) = ok (.Ok ⟨name_,data,o,sh,rec,f,st⟩)) → (∀ e, k (.Break (.Err e)) = ok (.Err e)) →
      (∀ present, m = ok present → h.table ≠ 0 → present = true) → rec.val = Stub.field data.val h.table (h.rows*h.width) →
      (m >>= fun present =>
          StringTable.read text data e present >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k) = ok (.Ok p) →
      ∃ first f nsec, Same h p.header first f ∧ nsec.val = h.sections ∧ section_headers.SectionHeaders.read data first nsec = ok (some p.sections) ∧
        ((Sections.list p.sections).length = h.sections → Headers data h p) := by
    intro m rec k good bad there cut run
    obtain ⟨present,is,run⟩ := back run
    obtain ⟨r,got,run⟩ := back run
    obtain ⟨cf,branch,run⟩ := back run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp [bad] at run
    | Ok st =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    have run : (⟨name_,data,o,sh,rec,f,st⟩ : ParsedHeaders) = p := by simpa [good] using run
    exact rest got run.symm ev (there _ is) cut
  have part {rec : Slice Std.U8} (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
      ⟨UScalar.cast .Usize o.pointer_to_symbol_table,e⟩ = ok rec) : rec.val = Stub.field data.val h.table (h.rows*h.width) := by
    obtain ⟨r,run,rv⟩ := Stub.middle data (UScalar.cast .Usize o.pointer_to_symbol_table) e (by rw [wide,same.table,ev]; omega) (by omega)
    have : r = rec := by
      have := run.symm.trans cut
      simpa using this
    rw [← this,rv,ev,wide,same.table,Nat.add_sub_cancel_left]; rfl
  split at run
  · split at run
    · dead run
    split at run
    · dead run
    obtain ⟨rec,cut,run⟩ := back run
    have cut := part cut
    obtain ⟨_,_,run⟩ := back run
    obtain ⟨⟨long,_⟩,_,run⟩ := back run
    simp only [uncurry_apply_pair] at run
    split at run
    · exact last (fun _ => rfl) (fun _ => by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]) (fun _ is _ => by simpa using is.symm) cut run
    · exact last (fun _ => rfl) (fun _ => by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]) (fun _ is _ => by simpa using is.symm) cut run
  · obtain ⟨rec,cut,run⟩ := back run
    have cut := part cut
    obtain ⟨_,_,run⟩ := back run
    obtain ⟨⟨long,_⟩,_,run⟩ := back run
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · dead run
      · exact last (fun _ => rfl) (fun _ => by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]) (fun _ is given => by have := there given; rw [this] at is; simpa using is.symm) cut run
    · exact last (fun _ => rfl) (fun _ => by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]) (fun _ is given => by have := there given; rw [this] at is; simpa using is.symm) cut run

#print axioms open_exact
end CoffOpen
