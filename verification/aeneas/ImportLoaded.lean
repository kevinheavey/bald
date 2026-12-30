import ImportMixed
import PeLinkLoaded

/-! **The claim's view of a file has the imports that Bald planned**, if its table is in a section and the headers lead to it. -/
open Aeneas Aeneas.Std Result bald_pe_import
open PeBytes (raw)
open ImportPlanned ImportTables
namespace ImportLoaded

/-- A new table, whose directory is at its front. -/
theorem table_loads {needed : List Needed} {t : Idata} {rva : Std.U64} {b : ByteArray} {v : PeLink.View} (loads_ : Loads v.machine needed rva t) (front : t.dir_off.val = 0)
    (sound : PeLink.Sound b v) {r : CoreLink.Region} (mem : r ∈ v.regions.toList) {off : Nat} (there : r.address+off = rva.val)
    (room : off+t.size.val ≤ min r.size r.stored)
    (stored : ∀ buf, write_inner t rva = ok (.Ok buf) → ∀ i (lt : i < (raw buf.val).length), Relr.Elf.bytes b (r.offset+off+i) = (raw buf.val)[i].toNat)
    (directory : (v.directory 1).1 = rva.val) (some_ : v.directory 1 ≠ (0,0)) :
    ∃ now later, v.imports.toList = now ++ later ∧ Given v.machine.width now needed (rva.val+t.iat_off.val) t ∧ ∀ i ∈ later, i.delayed = true := by
  obtain ⟨buf,run,len,reads⟩ := loads_
  have holds := PeLink.loads_holds sound mem (at_ := off) (k := 0) (bs := raw buf.val) (by rw [PeBytes.raw_length,len]; omega) fun i lt => by
    simpa using stored buf run i lt
  rw [Nat.add_zero,there] at holds
  obtain ⟨libraries,read,given_,own,_,stop⟩ := reads _ holds
  rw [front,Nat.add_zero] at own stop
  have same : libraries = _ := Except.ok.inj (read.symm.trans own)
  obtain ⟨later,all,_,two⟩ := PeLink.loads_imports sound some_ (by rw [directory]; exact read) (by rw [directory,same,List.length_map]; exact stop)
  refine ⟨libraries,_,all,given_,fun i hi => ?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact PeLink.Listed.all_late two p hp

/-- **A table with the rows of older libraries before Bald's.** The loader finds those libraries, `older`, and then Bald's own. -/
theorem mixed_loads {gnu : Bool} {needed : Slice Needed} {dir iat body entry : Std.U64} {t} (ran : plan_mixed_inner needed dir iat body entry gnu = ok (.Ok t))
    (there : needed.val ≠ []) (good : Good needed.val) {b : ByteArray} {v : PeLink.View} (width : entry.val = v.machine.width) (rows : dir.val+t.dir_size.val ≤ iat.val)
    (before : iat.val+t.iat_size.val ≤ body.val) {rva : Std.U64} (above : 0 < rva.val) (below : rva.val+t.size.val < 2^31) {buf out : Slice Std.U8}
    (wrote : write_into_inner t rva buf = ok (.Ok (),out)) (sound : PeLink.Sound b v) {r : CoreLink.Region} (mem : r ∈ v.regions.toList) (at_ : r.address = rva.val)
    (room : out.val.length ≤ min r.size r.stored) (stored : ∀ i (lt : i < (raw out.val).length), Relr.Elf.bytes b (r.offset+i) = (raw out.val)[i].toNat)
    {older : List (String × Nat × List PeLink.ImportName)} (some_ : v.directory 1 ≠ (0,0)) (behind_ : (v.directory 1).1+20*older.length = rva.val+dir.val)
    (pieces : ∀ (k : Nat) q, older[k]? = some q → PeLink.Offered (v.mapped b) v.machine.width ((v.directory 1).1+20*k) q.1 q.2.1 q.2.2 ∧ 0 < q.2.1 ∧
      (v.mapped b).Covers ((v.directory 1).1+20*k) 20) :
    ∃ now later, v.imports.toList = older.map (fun q => PeLink.offer v.machine.width q.1 q.2.1 q.2.2) ++ now ++ later ∧ Given v.machine.width now needed.val (rva.val+iat.val) t ∧
      ∀ i ∈ later, i.delayed = true := by
  have holds := PeLink.loads_holds sound mem (at_ := 0) (k := 0) (bs := raw out.val) (by rw [PeBytes.raw_length]; omega) fun i lt => by simpa using stored i lt
  rw [Nat.add_zero,at_] at holds
  obtain ⟨read,stop,given_⟩ := (ImportMixed.mixed_reads ran there good width rows before above below wrote).2 _ holds
  have few : older.length+t.dlls.val.length < v.imageSize := by
    obtain ⟨_,first,_⟩ := CoreLink.bind_ok.mp stop
    have : _ < v.imageSize := PeLink.Tables.Memory.get_lt first
    omega
  have whole := ImportMixed.behind (m := v.loads b) (machine := v.machine) (a := (v.directory 1).1) (older := older.map fun q => PeLink.offer v.machine.width q.1 q.2.1 q.2.2)
    (fun k lt => by
      rw [List.length_map] at lt
      obtain ⟨o,first,covers⟩ := pieces k _ (List.getElem?_eq_getElem lt)
      rw [PeLink.loads_offered sound o covers first (by cases v.machine <;> decide),List.getElem_map])
    (by rw [List.length_map,behind_]; exact read) (by rw [List.length_map,List.length_map]; exact few)
  obtain ⟨later,all,_,two⟩ := PeLink.loads_imports sound some_ whole (by
    rw [List.length_append,List.length_map,List.length_map,Nat.mul_add,← Nat.add_assoc,behind_]; exact stop)
  refine ⟨_,_,all,given_,fun i hi => ?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact PeLink.Listed.all_late two p hp

#print axioms mixed_loads
#print axioms table_loads
end ImportLoaded
