import DriverIpltRelaRecords

/-! Recover the loader lookup from DT_JMPREL. Only the tail has to be
free of COPY relocations, and this follows from the bytes written. -/
namespace DriverIpltRela
open SystemLink SystemLink.Meaning

private theorem suffix (b : ByteArray) (offset first count : Nat) :
    FileRows.rows b offset (24*(first+count)) =
      FileRows.rows b offset (24*first) ++ FileRows.rows b (offset+24*first) (24*count) := by
  simp [FileRows.rows]
  simp [List.range_add,List.filterMap_map,
    Nat.mul_add,Nat.add_assoc]

open Aeneas Aeneas.Std bald_iplt_table in
theorem listed (l : Layout) (g : Igot) (rs : List Std.U64) (b : ByteArray)
    (base : g.address.val = l.igot) (word : g.word.val = 8)
    (indices : rs.length ≤ 2^UScalarTy.Usize.numBits)
    (room : l.start + 24*rs.length ≤ b.size)
    (slots : l.igot + 8*rs.length ≤ 2^64)
    {ws out} (ran : loop g 0 l.start rs = Result.ok ws)
    (written : Relr.ByteStore.batch b ws = some out)
    {f : File} {startup} (opened : File.open out startup = .ok f)
    {a : Nat} (tag : f.view.tags.lookup 23 = some a)
    (size : f.view.tags.lookup 2 = some (24*(l.pltSymbols + l.tlsdesc.getD 0 + rs.length)))
    (mapped : f.view.offset out a (24*(l.pltSymbols + l.tlsdesc.getD 0 + rs.length)) = some l.offset)
    {i r} (hit : rs[i]? = some r) :
    f.view.sites[l.igot+i*8]? = some ⟨l.igot+i*8,37,0,r.val⟩ := by
  obtain ⟨_,_,run,wrote,_,_,rows⟩ := records l g rs b base word indices room slots
  have eq := run.symm.trans ran
  simp only [Result.ok.injEq] at eq
  cases eq
  cases Option.some.inj (wrote.symm.trans written)
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨machine,_,_,_,tables⟩ := FileRows.tables opened
  obtain ⟨o,at_,eq⟩ := tables.calls _ _ tag size (by omega)
  have loc := Option.some.inj (at_.symm.trans mapped)
  have all := tables.all
  rw [eq,loc,suffix,← List.append_assoc,Nat.mul_comm 24 (l.pltSymbols + l.tlsdesc.getD 0)] at all
  refine FileRows.last f.read machine all ?_ (FileRows.row_in (by omega) (rows i r hit))
  intro e mem
  obtain ⟨j,inside,read⟩ := FileRows.mem_rows mem
  have bound : j < rs.length := by omega
  have same := rows j rs[j] (List.getElem?_eq_getElem bound)
  cases Option.some.inj (read.symm.trans same)
  exact (by decide : (37 : Nat) ≠ 5)

#print axioms listed
end DriverIpltRela
