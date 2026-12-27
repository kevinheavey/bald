import DriverProviderTablesRows
import DriverScanTextRows

/-! A site with the exact parser-returned table and singleton row. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [bald_input_parse.Foreign σ] [ScanTypes σ]
open bald_reloc_scan_x86_64.bald_reloc_scan_loop (FileCx Site)
open bald_reloc_scan_x86_64.bald_reloc_records (Relocations)
open Scan.Static (row)

theorem lookup (cx : FileCx (σ := Kept σ)) {id}
    (one : cx.obj.first_global.val = 1) (slot : cx.globals.val[1]? = some id) :
    FileCx.global cx 2#usize = ok (some id) := by
  have sub := Usize.checked_sub_bv_spec 2#usize cx.obj.first_global
  unfold FileCx.global
  simp only [lift,bind_ok]
  cases e : Usize.checked_sub 2#usize cx.obj.first_global with
  | none => rw [e] at sub; scalar_tac
  | some v =>
    rw [e] at sub
    have eq : v.val = 1 := by scalar_tac
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        SharedTypes.bald_input_types.GlobalId) cx.globals v = ok cx.globals.val[v.val]? := rfl
    simp only [core.option.Try.branch,get,bind_ok,eq,slot,core.option.Option.copied]

theorem gidx (cx : FileCx (σ := Kept σ)) (rs : Relocations) {rel id}
    (pc_ : row rel = pc) (got : FileCx.global cx 2#usize = ok (some id)) :
    Site.gidx ⟨cx,1#usize,rs,0#usize,rel,true⟩ = ok (some id) := by
  obtain ⟨n,read,num⟩ := Scan.Static.symbol rel
  rw [pc_] at num
  have eq : (UScalar.cast .Usize n : Std.Usize) = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,num]
    change 2 % _ = 2
    rw [Nat.mod_eq_of_lt (by scalar_tac)]
  simp only [Site.gidx,Site.si,read,bald_reloc_scan_x86_64.bald_input_types.SymbolId.from_u32,
    bald_reloc_scan_x86_64.bald_input_types.SymbolId.index,bind_ok,eq,got]

open bald_input_parse (Loaded)
open bald_input_parse.DriverProductionCarry (table)
variable {α : Type} [bald_input_parse.Foreign α] [bald_input_parse.Calls α]
  {r : DriverReadJoin.Reader α (Kept α)} {settings i tail strip} {us : Population α}

theorem physical (h : DriverBoundPair.Reached r settings i tail strip us)
    {u rel} (pos : us.val[0]? = some u) (single : u.rows 1 = [rel]) :
    ∃ t, bald_reloc_scan_x86_64.bald_input_relocations.RelaTables.get u.file.relas 1#usize = ok (table t) ∧
      bald_reloc_scan_x86_64.bald_reloc_records.Relocations.get (table t) 0#usize = ok (some rel) ∧
      bald_reloc_scan_x86_64.bald_reloc_records.Relocations.get (table t) 1#usize = ok none ∧
      ∃ d a, bald_input_parse.object_file r.par r.storage
        (toStr "a.o") d (DriverReadJoin.options r) = ok (.Ok (some a)) ∧
        bald_input_parse.bald_input_types.ObjectFile.relas_for a 1#usize = ok (.Ok t) ∧
        u = DriverProductionRoot.Bald.stamp r.origin 0 (bald_input_parse.DriverProductionCarry.materialize r.views a) := by
  obtain ⟨b,f,v,at_,good,given,idx,_⟩ := h.joined.atFile 0 (by decide)
  cases Option.some.inj (idx.symm.trans pos)
  change some DriverPositiveExample.PC.first = some b at at_
  cases Option.some.inj at_
  cases Except.ok.inj (good.2.1.symm.trans left.read)
  obtain ⟨reads,_,d,a,_,_,run,_,_,stamp,carry,_,each⟩ := given
  obtain ⟨s,sec,ordinary⟩ := left.text
  rw [← Array.getElem?_toList] at sec
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp sec
  obtain ⟨len,pair⟩ := List.forall₂_iff_get.mp reads.sections
  have hv : 1 < u.file.sections.val.length := by omega
  have same := pair 1 hv lt
  simp only [List.get_eq_getElem,is] at same
  have hit := List.getElem?_eq_getElem hv
  generalize u.file.sections.val[1] = hdr at hit same
  rw [carry.sections,List.getElem?_map] at hit
  obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hit
  rw [← he] at same
  have flags : x.sh_flags.val = s.flags := same.flags
  have load : Loaded x := by
    rw [Loaded,Ne,UScalar.eq_equiv,UScalar.val_and,flags]
    exact ordinary.alloc
  obtain ⟨t,got,slot,_,get⟩ := each 1#usize x hx load
  rw [show (1#usize).val = 1 from rfl,single] at get
  rw [← DriverScanText.get_same] at get
  refine ⟨t,?_,get 0#usize,get 1#usize,d,a,run,got,stamp⟩
  rw [stamp]
  exact DriverScanText.slot_scan slot

#print axioms lookup
#print axioms gidx
#print axioms physical
end LinkReference.Equivalence.DriverProviderTables
