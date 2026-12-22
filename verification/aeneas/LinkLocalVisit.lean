import LinkLocalFlags

/-! Match the translated visitor to the target used at the very
same ELF row, even when no relocation ever queries that symbol. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals LinkPlan LinkObjects LinkLayout LinkResolve Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Extracted
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.LocalValue
set_option maxHeartbeats 4400000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {l : Layout} {out b : ByteArray} {idx : Nat} {f : FileInfo}
    {s : Symbols} {choose : SelectorFn} {g : Global} {o : Object} {i : Std.Usize}

/-- The all-zero null entry is the one local for which collection
takes the anonymous target path. -/
private theorem null_address {sym : Objects.Symbol} {a : Binding.Sym} {key : Binding.Bytes}
    (decl : Declarations idx b f o) (slot : f.symbols[i.val]? = some sym)
    (same : Binding.SameSymbol a key sym) (zero : i.val = 0) :
    (symbol a).st_shndx = 0#u16 := by
  rw [zero] at slot
  rcases decl.zero with ⟨_,empty,_⟩ | ⟨_,first,null⟩
  · have := (Array.getElem?_eq_some_iff.mp slot).choose
    omega
  rw [slot] at first
  cases first
  simp only [nullEntry,Bool.and_eq_true,beq_iff_eq] at null
  have undef : a.shndx = 0#u32 := UScalar.eq_of_val_eq (same.sect.zero.mpr null.1.1.2)
  simp [symbol,undef]
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem file_row (ready : prepare r = .ok j) (image : Implements j l out)
    {a : Binding.Sym} {sec : Nat} (small : i.val < 2^32)
    (row : (source b f).symbols.val[i.val]? = some (symbol a))
    (field : Binding.SectionField (Binding.extra b f) i.val a.shndx.val sec) :
    OneRow (fileLayout j l idx f) (tabulate f (fileCell j l idx)) (source b f) i := by
  refine oneRow row rfl (by simp [Std.U32.rMax]; omega) ?_ ?_
  · exact fun escape => ⟨scalar sec,field.cast.escape escape⟩
  intro k p atRow
  have bound := (List.getElem?_eq_some_iff.mp atRow).choose
  have inside : k < sectionCount f := by simpa [tabulate] using bound
  rw [atPos (fileCell j l idx) inside] at atRow
  cases atRow
  exact ordinary_cell ready image idx k f

theorem evaluate_file (ready : prepare r = .ok j) (image : Implements j l out)
    {a : Binding.Sym} {sec : Nat} (small : i.val < 2^32)
    (row : (source b f).symbols.val[i.val]? = some (symbol a))
    (field : Binding.SectionField (Binding.extra b f) i.val a.shndx.val sec) :
    Evaluated (fileLayout j l idx f) 0#usize (source b f) i :=
  (file_row ready image small row field).atSlot (by decide) rfl

theorem visit_row (ready : prepare r = .ok j) (image : Implements j l out)
    (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    (decl : Declarations idx b f o)
    (same : SameRows s (collect choose j l g idx b f))
    (null : choose j l g none false = ok (.resolved Binding.nullTarget))
    (wide : Bool) (before : i.val < s.firstGlobal.val) (inside : i.val < s.rows.length) :
    ∃ info flag,
      eager.visit wide (fileLayout j l idx f) 0#usize (source b f) i 0#u64 0#u8 =
        ok (info,(Slots.targetAt s i.val).address,flag) ∧ Slots.DirectFlag flag := by
  have valid : i.val < Batch.count f := by simpa only [same.rows,collect,List.length_map,
    List.length_range] using inside
  have bound := (Nat.lt_min.mp valid).2
  have slot := Array.getElem?_eq_getElem bound
  have pre : i.val < firstNonlocal f := by
    rw [same.boundary] at before
    exact before.trans_le ((BitVec.toNat_ofNat ..).le.trans (Nat.mod_le _ _))
  obtain ⟨a,key,decoded,matchRow,field,_⟩ := Binding.read_projected size read slot
  have row := loaded decoded valid
  have calculation := evaluate_file (idx := idx) ready image (i := i)
    (Nat.lt_of_lt_of_le bound decl.count) row field
  obtain ⟨info,v,flag,run,observed,plain⟩ := visit wide row calculation 0#u64 0#u8
  obtain ⟨t,found,addr⟩ := read_value row observed
  have zero : i.val = 0 → t.address = 0#u64 := by
    intro z
    have undef := null_address decl slot matchRow z
    rw [addr]
    have eq := observed.symm.trans (undefined _ _ row undef)
    simpa using eq
  have eq : (Slots.targetAt s i.val).address = v := by
    rw [Slots.targetAt,same.rows]
    exact (local_decision choose j l g idx b f null pre valid found zero).trans addr
  exact ⟨info,flag,by rw [eq]; exact run,plain⟩

end LinkReference.LocalValue
