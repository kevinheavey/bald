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
  x

def table : Relocations → bald_output_apply_types.bald_reloc_records.Relocations
  | .Full s => .Full (across rela s)
  | .Compact s => .Compact (across compact s)

def tables (t : bald_input_relocations.RelaTables) : bald_output_apply_types.bald_input_relocations.RelaTables :=
  ⟨t.slots,across table t.tables,t.deferred,across compact t.compact⟩

private theorem compact_id (s : Slice CompactRela) : across compact s = s := by
  apply Slice.ext
  simp [across,show compact = id from rfl]

/-- An ordinary slot names a physical table. A packed slot selects the
interval given by its low 24 and high 8 bits in the shared rows. -/
def Stored (t : bald_output_apply_types.bald_input_relocations.RelaTables) (v : Std.U32)
    (r : bald_output_apply_types.bald_reloc_records.Relocations) : Prop :=
  (v.val ≤ t.tables.val.length ∧ t.tables.val[v.val-1]? = some r) ∨
  (t.tables.val.length < v.val ∧ ∃ (i k : Std.Usize) (s : Slice CompactRela),
    i.val = v.val % 2^24 ∧ k.val = i.val + v.val / 2^24 ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice CompactRela)
      t.compact {start := i, «end» := k} = ok s ∧ r = .Compact s)

set_option linter.unusedSimpArgs false in
/-- Each occupied slot on the output side contains exactly the rows
observed by the parser, including tables held in shared storage. -/
theorem stored {t : bald_input_relocations.RelaTables} {i : Std.Usize} {r v}
    (slot : bald_input_relocations.RelaTables.get t i = ok r)
    (at_ : (tables t).slots.val[i.val]? = some v) (pos : v.val ≠ 0) :
    Stored (tables t) v (table r) := by
  change t.slots.val[i.val]? = some v at at_
  unfold bald_input_relocations.RelaTables.get at slot
  have lookup : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) t.slots i = ok (some v) :=
    congrArg ok at_
  have step : core.option.Option.copied core.marker.CopyU32 (some v) = ok (some v) := rfl
  have pick : lift (core.option.Option.unwrap_or (some v) 0#u32) = ok v := rfl
  rw [lookup,Std.bind_ok,step,Std.bind_ok,pick,Std.bind_ok] at slot
  have ne : v ≠ 0#u32 := fun h => pos (by rw [h]; rfl)
  rw [ite_eq_right ne] at slot
  peel slot with x cast_
  cases same cast_
  by_cases small : UScalar.cast .Usize v ≤ t.tables.len
  · rw [ite_eq_left small] at slot
    left
    rw [UScalar.le_equiv,Slice.len_val,widened] at small
    simp only [tables,across,Slice.from_val,List.length_map,small,true_and]
    peel slot with j cast_
    peel slot with k less
    have val : j.val = v.val := by rw [← same cast_]; simp
    have index : k.val = v.val - 1 := by
      rw [← val]
      have nz : j.val ≠ 0 := by omega
      less1 less using nz
    rw [← index,List.getElem?_map,at_ok slot]
    rfl
  · rw [ite_eq_right small] at slot
    right
    rw [UScalar.le_equiv,Slice.len_val,widened] at small
    obtain ⟨m,k,sub,wrap,shr,wrapped,add,sum,start,stop⟩ := ShortTables.split_slot v
    simp only [ShortTables.first_range.1,sub,wrap,shr,wrapped,add,sum,lift,Std.bind_ok] at slot
    peel slot with s ran
    cases same slot
    refine ⟨?_,_,k,s,start,by rw [start,stop],?_,?_⟩
    · simpa [tables,across] using Nat.lt_of_not_ge small
    · rw [tables,compact_id]
      exact ran
    · rw [table,compact_id]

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
  simp only [compact,bald_output_apply_types.bald_reloc_records.CompactRela.INFO]
  unfold bald_reloc_records.CompactRela.INFO at h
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
