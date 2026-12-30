import RunForward
import MachoKnownTables

/-! An object with one section, whose symbol the tables know after the section has moved. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_reloc bald_macho_reloc_target RunForward
open bald_macho_known_addresses (KnownAddresses find_moves find_address UNKNOWN moved_to)
namespace MachoKnownExample
open MachoTargets MachoKnown MachoKnownTables

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨slice l h⟩

/-- The section is at 0x100 in its object. -/
def section_ : Sect := ⟨slice [],slice [],0x100#u64,0x20#u64,0#u32,2#u32,0#u64,0#u32,0#u32,vec [],none⟩
def object : Object := {
  copy_hashes := none, «name» := "a.o", data := slice [], cputype := 0x100000c#i32, cpusubtype := 0#i32, flags := 0#u32, layout_order := 0#u32, platform := 1#u8
  minimum_os := 0#u32, has_weak_definitions := false, lto_generated := false, lto_mtime := 0#u32, lto_weak_losers := none, sections := vec [section_]
  symbols := vec [], references := (), has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice []
  linker_options := vec [], optimization_hints := vec [], data_in_code := (0#u32,0#u32), sym_sect := vec [], strtab_off := 0#usize, strtab_len := 0#usize }
def out : Out := ⟨"","",0#u32,2#u32,⟨0x100#u64,0#u64⟩,0x10000#u64,4#u32,false,0#u32,0#u32,vec []⟩
def places : Slice (Option Place) := slice [some ⟨0#u32,0x20#u64⟩]

def starts : Slice Std.Usize := slice [0#usize,1#usize]
/-- The section moved to 0x10020. The table has one name, 8 bytes into it. -/
def context : RelocTargetContext := ⟨slice [out],⟨⟨starts,⟨places⟩⟩⟩,slice [object],⟨vec [],vec []⟩,⟨vec [1#u32],vec [(0#u32,.Section 0#u32 0#u32 0x108#u64)]⟩,false⟩
def known : KnownAddresses := ⟨vec [0x10028#u64],⟨starts,vec [0xff20#u64]⟩⟩

theorem moves : find_moves (slice [UNKNOWN]) (slice [section_]) places (slice [out]) = ok (slice [0xff20#u64]) := by
  set_option maxRecDepth 100000 in
  forward [slice,places,section_,out,vec,bald_macho_types.S_THREAD_LOCAL_VARIABLES,bald_macho_types.SECTION_TYPE,Slice.setAtNat]

theorem found : (0xff20#u64 = UNKNOWN) = False := by rw [unknown_is]; decide
theorem names : find_address known.atoms (slice []) (.Section 0#u32 0#u32 0x108#u64) = ok 0x10028#u64 := by
  set_option maxRecDepth 100000 in
  forward [slice,known,starts,vec,found,core.option.Option.unwrap_or]

theorem place_row : bald_ragged_table.RaggedTable.get context.placements.entries 0#usize = ok (some places) := by
  set_option maxRecDepth 100000 in
  forward [slice,context,places,starts,vec]

theorem atom_row : bald_ragged_table.RaggedTable.get known.atoms 0#usize = ok (some (slice [0xff20#u64])) := by
  set_option maxRecDepth 100000 in
  forward [slice,known,starts,vec]

/-- There is no second row. -/
theorem outside {α : Type} {l : alloc.vec.Vec α} {o : bald_macho_ids.ObjectId} (h : 1 ≤ o.val) :
    bald_ragged_table.RaggedTable.get ⟨starts,l⟩ (UScalar.cast .Usize o) = ok none := by
  have count : bald_ragged_table.RaggedTable.row_count ⟨starts,l⟩ = ok 1#usize := by forward [slice,starts,bald_ragged_table.RaggedTable.row_count]
  have high : ¬(UScalar.cast .Usize o : Std.Usize) < 1#usize := by
    rw [UScalar.lt_equiv,wide]; exact Nat.not_lt.mpr h
  simp only [bald_ragged_table.RaggedTable.get,count,bind_ok,high,ite_false]
theorem zero : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (wide _)

theorem defined (id : bald_macho_names.NameId) : lookup context id = if id = 0#u32 then some (.Section 0#u32 0#u32 0x108#u64) else none := by
  have : context.globals.entries.val = [(0#u32,.Section 0#u32 0#u32 0x108#u64)] := Slice.from_val _ _
  unfold lookup entry
  rw [this]
  by_cases h : id = 0#u32 <;> simp [h]

theorem filled : Filled known context (slice []) := by
  have objects : context.objects.val = [object] := Slice.from_val _ _
  have one_ {o : bald_macho_ids.ObjectId} {x} (at_ : context.objects.val[o.val]? = some x) : o = 0#u32 ∧ x = object := by
    rw [objects] at at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have : o.val = 0 := by simpa using lt
    exact ⟨UScalar.eq_of_val_eq this,by simpa [this] using is.symm⟩
  refine ⟨fun o x at_ => ?_,fun o h => outside (Nat.pos_of_ne_zero (by simpa [objects] using h)),fun id a at_ _ => ?_⟩
  · obtain ⟨rfl,rfl⟩ := one_ at_
    exact ⟨slice [UNKNOWN],slice [0xff20#u64],places,fun m h => by simpa [slice,Slice.from_val] using h,zero ▸ place_row,moves,zero ▸ atom_row⟩
  · have : known.names.val = [0x10028#u64] := Slice.from_val _ _
    rw [this] at at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have first : id.val = 0 := by simpa using lt
    obtain rfl : id = 0#u32 := UScalar.eq_of_val_eq first
    exact ⟨_,defined _,by rw [← is]; exact names⟩

theorem lies : Lies context := by
  have outs : context.out_secs.val = [out] := Slice.from_val _ _
  constructor
  · intro o ps got p mem
    obtain rfl : p = ⟨0#u32,0x20#u64⟩ := by
      by_cases first : o.val = 0
      · obtain rfl : o = 0#u32 := UScalar.eq_of_val_eq first
        rw [zero,place_row] at got
        obtain rfl := Option.some.inj (ParseRun.same got)
        simpa [places,slice,Slice.from_val] using mem
      · cases ParseRun.same ((outside (by omega)).symm.trans got)
    exact ⟨out,by rw [outs]; rfl,by decide⟩
  · intro id o k v at_
    rw [defined] at at_
    split at at_
    · cases at_
      refine ⟨section_,⟨object,?_,?_⟩,by decide,by decide⟩
      · rw [show context.objects.val = [object] from Slice.from_val _ _]; rfl
      · rw [show object.sections.val = [section_] from Slice.from_val _ _]; rfl
    · cases at_

theorem here : (0x10028#u64 != UNKNOWN) = true := by rw [unknown_is]; decide
theorem named : KnownAddresses.name known 0#u32 = ok (some 0x10028#u64) := by
  set_option maxRecDepth 100000 in
  forward [KnownAddresses.name,known,vec,slice,here,core.option.Option.filter,core.option.Option.map]

/-- The table says that the symbol, which was 8 bytes into the section, is at 0x10028. It is. -/
theorem told : KnownAddresses.name known 0#u32 = ok (some 0x10028#u64) ∧ Put context (.Section 0#u32 0#u32 0x108#u64) 0x10028 := by
  have tells := tells filled lies
  obtain ⟨d,at_,put⟩ := tells.names _ _ named
  rw [defined] at at_
  cases at_
  exact ⟨named,put⟩

#print axioms told

end MachoKnownExample
