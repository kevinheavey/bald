import DriverReadJoinGNU
import DriverRefusalRowsBytes

/-! Recover the particular parser execution and the eager RELA lookup in
the GNU production path. The provider is the unmodified second object. -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std Result bald_input_parse DriverReadJoin
open DriverGnuDomain.MissingPair DriverProductionRoot
open Relr.Elf.Objects (FileInfo)
open DriverProductionCarry (entries)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
variable {τ ρ : Type} [bald_output_apply_types.Foreign τ] [Foreign ρ] [Calls ρ]
  {r : Reader ρ τ} {u : BaldStage.Parsed τ}

omit [Calls ρ] in
private theorem noIndex {d hs scan t} {a : bald_input_types.ObjectFile (σ := ρ)}
    (h : BaldStage.Reads u first caller) (carry : Carried a u.file)
    (o : ObjectOf d hs scan t a) : u.file.shndx_ext.val = [] := by
  have none : scan.shndx_ext = none := by
    cases eq : scan.shndx_ext with
    | none => rfl
    | some p =>
      obtain ⟨j,n⟩ := p
      obtain ⟨_,x,at_,kind,_⟩ := o.seen.extra j n eq
      have atU : u.file.sections.val[j.val]? = some (shdr x) := by
        rw [carry.sections,List.getElem?_map,at_]; rfl
      obtain ⟨len,get⟩ := List.forall₂_iff_get.mp h.sections
      obtain ⟨lt,hx⟩ := List.getElem?_eq_some_iff.mp atU
      have lt' := len ▸ lt
      have same := get _ lt lt'
      simp only [List.get_eq_getElem,hx] at same
      have small : ∀ s ∈ caller.sections.toList, s.kind ≠ 18 := by
        simp [caller,text]
      exact (small _ (List.getElem_mem lt') (same.kind.symm.trans kind)).elim
  rw [carry.shndx_ext,o.shndx_ext]
  cases eq : scan.symtab with
  | none => exact (o.tables.none_ eq).2
  | some i =>
    obtain ⟨_,_,_,_,_,_,empty,_⟩ := o.tables.some_ i eq
    exact empty none

omit [Calls ρ] in
theorem undefinedSymbol (h : BaldStage.Reads u first caller) (empty : u.file.shndx_ext.val = []) :
    ∃ x, u.file.symbols.val[2]? = some x ∧ x.st_info = 16#u8 ∧ x.st_shndx = 0#u16 ∧
      BaldStage.text u.file.strtab x.st_name.val = [103] := by
  obtain ⟨x,at_,info,spelling,k,run,index⟩ := symbolAt h
  refine ⟨x,at_,info,?_,spelling⟩
  have get : u.file.symbols.index_usize 2#usize = ok x := by
    simp [Slice.index_usize,at_]
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx at run
  rw [get,bind_ok] at run
  split at run
  · simp [Slice.index_usize,empty] at run
  · have cast : UScalar.cast .U32 x.st_shndx = k := by simpa using run
    have wide : (UScalar.cast .U32 x.st_shndx : Std.U32).val = x.st_shndx.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.st_shndx.hBounds (by decide))
    unfold BaldStage.index at index
    rw [← cast,wide] at index
    split at index
    · omega
    · exact UScalar.eq_of_val_eq index

/-- Retain the actual disk slice, parser result and positive table access.
All of these are derived from Delivered, before any diagnostic calls. -/
structure Source (r : Reader ρ τ) (u : BaldStage.Parsed τ) where
  raw : bald_input_types.ObjectFile (σ := ρ)
  short : "a.o".toByteArray.size ≤ Std.U32.max
  data : LinkBytes.bytes raw.data.val = first
  run : object_file r.par r.storage (toStr "a.o" short) raw.data (options r) = ok (.Ok (some raw))
  validation : raw.storage.lld_input_validation = ok false
  wide : raw.elf32 = false
  little : raw.big_endian = false
  stamped : u = DriverProductionRoot.Bald.stamp r.origin 0 (DriverProductionCarry.materialize r.views raw)
  read : BaldStage.Reads u first caller
  empty : u.file.shndx_ext.val = []
  table : bald_reloc_records.Relocations
  lookup : bald_input_types.ObjectFile.relas_for raw 1#usize = ok (.Ok table)
  slot : bald_input_relocations.RelaTables.get raw.relas 1#usize = ok table
  entriesAt : u.rows 1 = (entries table).map rela
  each : ∀ k : Std.Usize, bald_output_apply_types.bald_reloc_records.Relocations.get
    (DriverProductionCarry.table table) k = ok (u.rows 1)[k.val]?

theorem source (laws : Contracts r) (given : Delivered r 0 "a.o" first caller u) :
    Nonempty (Source r u) := by
  obtain ⟨h,short,d,a,data,_,run,_,eq,stamp,carry,_,each⟩ := given
  obtain ⟨_,_,_,o,_⟩ := object_run laws.layouts (by rfl) run (by rw [data]; exact caller_read)
  obtain ⟨a',eq',_,_,storage,wide,little,_⟩ := DriverProductionParse.present laws.layouts
    rfl rfl (f := caller) (by rw [data]; exact caller_read)
    (by rw [data]; decide +kernel) (by rw [data]; unfold BaldStage.Unmarked; decide +kernel) run
  cases Option.some.inj eq'
  have valid : a.storage.lld_input_validation = ok false := by
    rw [storage,DriverProductionParse.validation,laws.gnu]
  obtain ⟨s,at_,same⟩ := textAt h
  rw [carry.sections,List.getElem?_map,Option.map_eq_some_iff] at at_
  obtain ⟨x,hx,rfl⟩ := at_
  have flags : x.sh_flags = 6#u64 := UScalar.eq_of_val_eq same.flags
  have loaded : Loaded x := by rw [Loaded,flags]; decide
  obtain ⟨t,lookup,slot,records,get⟩ := each 1#usize x hx loaded
  exact ⟨⟨a,short,by rw [eq,data],by rw [eq];exact run,valid,wide,little,stamp,h,noIndex h carry o,
    t,lookup,slot,records,get⟩⟩

variable {cmd : Command} {i : BaldStage.Inner} {settings : BaldStage.Settings}
    {us : Inputs (BaldStage.Parsed τ)}

theorem pair (laws : Contracts r)
    (b : Batch r cmd i files settings ["a.o","b.o"] us) :
    ∃ u v, us.map Raw.object = [u,v] ∧ Nonempty (Source r u) ∧
      BaldStage.Reads v LinkShared.second LinkShared.info₂ := by
  obtain ⟨a,f,u,ha,_,ua,da⟩ := b.each 0 (by decide)
  obtain ⟨c,g,v,hc,_,vc,dc⟩ := b.each 1 (by decide)
  have ea : first = a := Option.some.inj ha
  have ec : LinkShared.second = c := Option.some.inj hc
  subst a c
  cases Except.ok.inj (caller_read.symm.trans da.1.read)
  cases Except.ok.inj (LinkShared.read₂.1.symm.trans dc.1.read)
  refine ⟨u,v,?_,source laws da,dc.1⟩
  have len := congrArg List.length b.names
  simp only [List.length_map,List.length_cons,List.length_nil] at len
  apply List.ext_getElem?
  intro n
  match n with
  | 0 => rw [List.getElem?_map,ua]; rfl
  | 1 => rw [List.getElem?_map,vc]; rfl
  | n+2 => rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp)]

#print axioms undefinedSymbol
#print axioms source
#print axioms pair
end LinkReference.Equivalence.DriverRefusalRows
