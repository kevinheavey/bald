import ReaderFile

/-! Transport the two physical representations of a relocation table. The
stage observes the same row at each position through its own translated
Relocations::get, including the first position beyond the table. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse.DriverProductionCarry
open bald_elf_abi (Rela)
open bald_reloc_records (Relocations CompactRela)

def across {α β : Type} (f : α → β) (s : Slice α) : Slice β :=
  .from (s.val.map f) (by rw [List.length_map]; exact s.property)

def compact (x : CompactRela) : bald_output_apply_types.bald_reloc_records.CompactRela :=
  ⟨x.offset,x.addend,x.info⟩

def table : Relocations → bald_output_apply_types.bald_reloc_records.Relocations
  | .Full s => .Full (across rela s)
  | .Compact s => .Compact (across compact s)

def tables (t : bald_input_relocations.RelaTables) : bald_output_apply_types.bald_input_relocations.RelaTables :=
  ⟨t.slots,across table t.tables,t.deferred⟩

/-- A nonzero section slot names the physical table in the output object.
The one-based index is justified by the successful parser-side getter. -/
theorem stored {t : bald_input_relocations.RelaTables} {i : Std.Usize} {r v}
    (slot : bald_input_relocations.RelaTables.get t i = ok r)
    (at_ : (tables t).slots.val[i.val]? = some v) (pos : v.val ≠ 0) :
    (tables t).tables.val[v.val-1]? = some (table r) := by
  change t.slots.val[i.val]? = some v at at_
  unfold bald_input_relocations.RelaTables.get at slot
  peel slot with o there
  cases got there
  rw [at_] at slot
  dsimp only at slot
  obtain ⟨_,slot⟩ | ⟨no,_⟩ := tested slot
  · peel slot with j cast_
    peel slot with k less
    have val : j.val = v.val := by rw [← same cast_]; simp
    have index : k.val = v.val - 1 := by
      rw [← val]
      have nz : j.val ≠ 0 := by omega
      less1 less using nz
    simp only [tables,across,Slice.from_val]
    rw [← index,List.getElem?_map,at_ok slot]
    rfl
  · simp at no
    exact (pos (by rw [no])).elim

/-- The failure arm is unreachable by expands. -/
def expand (x : CompactRela) : Rela :=
  match (CompactRela.decode x).match with
  | .ok r => r
  | _ => ⟨0#u64,0#u64,0#i64⟩

theorem decode (x : CompactRela) : CompactRela.decode x = ok (expand x) := by
  obtain ⟨r,h⟩ := bald_elf_crel.expands x
  simp [expand,h]

def entries : Relocations → List Rela
  | .Full s => s.val
  | .Compact s => s.val.map expand

theorem listed (t : Relocations) (l : List Rela) : Listed t l ↔ l = entries t := by
  cases t with
  | Full s => rfl
  | Compact s =>
    change List.Forall₂ (fun c x => CompactRela.decode c = ok x) s.val l ↔ l = s.val.map expand
    generalize s.val = cs
    induction cs generalizing l with
    | nil => cases l <;> simp
    | cons c cs ih =>
      cases l <;> simp [decode c,ih,eq_comm (a := expand c)]

private theorem get_slice {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get]

/-- Both generated decoders perform the same operations on the three words. -/
theorem decode_across (x : CompactRela) :
    bald_output_apply_types.bald_reloc_records.CompactRela.decode (compact x) = ok (rela (expand x)) := by
  have h := decode x
  unfold CompactRela.decode at h
  unfold bald_output_apply_types.bald_reloc_records.CompactRela.decode
  simp only [compact,bald_output_apply_types.bald_reloc_records.KIND_BITS]
  unfold bald_reloc_records.KIND_BITS at h
  generalize expand x = r at h ⊢
  repeat' (peel h with v step; refine (Straight.pass step _).trans ?_)
  cases same h
  rfl

/-- The stage's get agrees with the entire ordered list, even for repeated
rows and unsuccessful indices. -/
theorem get (t : Relocations) (i : Std.Usize) :
    bald_output_apply_types.bald_reloc_records.Relocations.get (table t) i =
      ok (entries t |>.map rela)[i.val]? := by
  cases t with
  | Full s =>
    simp only [table,bald_output_apply_types.bald_reloc_records.Relocations.get,get_slice,Std.bind_ok,entries,
      across,Slice.from_val,List.getElem?_map]
    cases s.val[i.val]? <;> rfl
  | Compact s =>
    simp only [table,bald_output_apply_types.bald_reloc_records.Relocations.get,get_slice,Std.bind_ok,entries,
      across,Slice.from_val,List.getElem?_map]
    cases s.val[i.val]? with
    | none => rfl
    | some c =>
      simp only [Option.map,core.option.Option.map,
        bald_output_apply_types.bald_reloc_records.Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,
        decode_across,bind_tc_ok]

#print axioms stored
#print axioms listed
#print axioms decode_across
#print axioms get
end bald_input_parse.DriverProductionCarry
