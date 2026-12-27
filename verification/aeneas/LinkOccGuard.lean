import LinkOccGuardRows
import LinkReferenceTables

/-! Application to NamesOccur.Sorted. For an object with global rows
we can recover a NUL from the ELF reader and correspondence of the
linked string table. Empty suffixes require no string table hypothesis. -/
open Aeneas Aeneas.Std Result bald_resolve_shards
namespace LinkReference.Occurrence.Guard
set_option maxHeartbeats 2500000

variable {σ : Type} [bald_output_apply_types.Foreign σ]
  {u : BaldStage.Parsed σ} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo}
  {look : BaldStage.Lookup} {ρ K : Type} [Foreign ρ]
  {keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32}
  {sketch : Option (bald_cardinality.AtomicSketches (σ := ρ))} {key : K}

/-- The parsed slice contains the bytes of the section linked from
the symbol table. ReadsTables alone only identifies the spellings. -/
def Linked (u : BaldStage.Parsed σ) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) :=
  ∀ st strings, f.sections[f.table]? = some st → f.sections[st.link]? = some strings →
    ∀ i < strings.size, (u.file.strtab.val[i]?).map (·.val) = some (Relr.Elf.bytes b (strings.start+i))

theorem table_nul (read : BaldStage.ReadsTables u b f) (indexed : BaldStage.Indexed look u b f)
    (linked : Linked u b f) (nonempty : u.file.gsym_meta.val ≠ []) : 0#u8 ∈ u.file.strtab.val := by
  obtain ⟨m,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,s,_,slot,_⟩ := aligned read indexed row
  obtain ⟨_,_,_,st,strings,tab,_,_,_,link,_,_,_,symbol⟩ := LinkObjects.tables read.read
  obtain ⟨_,bound,nul,_⟩ := (symbol _ s slot).2.1
  rw [Nat.add_assoc] at bound nul
  have atNul := linked st strings tab link _ (Nat.lt_of_add_lt_add_left bound)
  rw [nul] at atNul
  obtain ⟨v,hit,zero⟩ := Option.map_eq_some_iff.mp atNul
  have eq : v = 0#u8 := UScalar.eq_of_val_eq zero
  exact eq ▸ List.mem_of_getElem? hit

/-- Discharge the count, marker, routing and local/global split fields
of Sorted. Starts and the actual scatter return are still inputs. -/
theorem sorted (read : BaldStage.ReadsTables u b f) (indexed : BaldStage.Indexed look u b f)
    (linked : Linked u b f) (ordered : LinkObjects.orderedBindings f = true)
    (pass : Passed u) {offsets : Std.Array Std.U32 17#usize}
    (starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧
      x.val = _root_.bald_resolve_names.base ((rows u sketch key).metas.val.map (·.h.val % 16)) s)
    {old : Slice bald_resolve_occ.Occ} {slots : Slice Std.U32} {out}
    (ran : _root_.bald_resolve_names.scatter.scatter (shared keys) (rows u sketch key)
      (rows u sketch key).metas.len offsets old slots = ok out) :
    bald_resolve_walk.Sorted keys look.route f (rows u sketch key) offsets out.2.2.1 := by
  obtain ⟨eq,fits⟩ := extent (sketch := sketch) (key := key) pass
  refine ⟨eq.trans_lt fits,safe read indexed (fun _ => table_nul read indexed linked) pass,
    ?_,?_,starts,old,slots,out,ran,rfl⟩
  · simp only [rows,project,Slice.from_val,List.forall₂_map_left_iff,first_eq,read.symbols.1]
    have suffix : f.symbols.toList.drop (min u.file.first_global.val f.symbols.size) =
        f.symbols.toList.drop u.file.first_global.val := by
      by_cases le : u.file.first_global.val ≤ f.symbols.size
      · rw [min_eq_left le]
      rw [min_eq_right (by omega),List.drop_eq_nil_of_le (by simp),
        List.drop_eq_nil_of_le (by simp; omega)]
    rw [suffix]
    exact List.Forall₂.imp (fun _ _ h => h.2.2) indexed.metas
  · intro i x atSym
    rw [Array.getElem?_toList] at atSym
    have inside := (Array.getElem?_eq_some_iff.mp atSym).1
    simp only [bne_iff_ne,ne_eq,read.globals ordered i x atSym,rows,first_eq,read.symbols.1]
    omega

#print axioms table_nul
#print axioms sorted
end LinkReference.Occurrence.Guard
