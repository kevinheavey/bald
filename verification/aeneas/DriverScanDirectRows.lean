import DriverPCNumber
import LinkPreparedRows
import SystemLinkScanProofs

/-! Match the raw scan ordinal to the reference's active ordinal. A section
can have several RELA tables, repeated rows and intervening NONE records. -/
namespace LinkReference.Equivalence.DriverScanDirect
open SystemLink Relr.Elf.Objects

private theorem tables (b : ByteArray) (f : FileInfo) (ts : List Section)
    (ordinary : ∀ t ∈ ts, t.kind = 4 ∧ t.stride = 24) :
    ∃ rs, (do return (← ts.mapM (Edited.rowsIn b f)).flatten : Option _) = some rs ∧
      ts.flatMap (fun t => Reader.active (Reader.rows b b f t)) = Reader.active rs := by
  induction ts with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons t ts ih =>
    obtain ⟨kind,stride⟩ := ordinary t List.mem_cons_self
    obtain ⟨tail,got,eq⟩ := ih (fun u h => ordinary u (List.mem_cons_of_mem _ h))
    refine ⟨Reader.ordinary b t ++ tail,?_,?_⟩
    · simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at got
      obtain ⟨xs,ok,rfl⟩ := got
      simp [List.mapM_cons,Edited.rowsIn,kind,stride,ok,Reader.ordinary]
    · rw [List.flatMap_cons,eq]
      simp [Reader.rows,kind,crelKind,Reader.active]

/-- The selected code has exactly the active subsequence of the records
read by the scan's object contract. -/
theorem records {file raw : ObjectFile} {f : FileInfo} {d : SystemLink.Contribution} {s : Section}
    (sel : Selected file raw f) (plain : DriverPCNumber.plain file = true)
    (sec : file.sections[d.index]? = some d) (live : d.alloc = true)
    (index : s.index = d.index)
    (ordinary : ∀ t ∈ LinkObjects.tablesFor f s, t.kind = 4 ∧ t.stride = 24) :
    ∃ rs, Edited.rowsFor file.bytes f s = some rs ∧ d.relocs.toList = Reader.active rs := by
  obtain ⟨rs,read,active⟩ := tables file.bytes f _ ordinary
  refine ⟨rs,read,?_⟩
  rw [sel.relocations (DriverPCNumber.unchanged sel plain) sec (.inl live),← active]
  simp only [directoryRows,LinkObjects.tablesFor,index,Bool.and_comm]

def ordinal (rs : List LinkCrel.Record) (i : Nat) := (Reader.active (rs.take i)).length

theorem activeAt {rs : List LinkCrel.Record} {i : Nat} {r : LinkCrel.Record}
    (at_ : rs[i]? = some r) (pc : r.code = 2) :
    (Reader.active rs)[ordinal rs i]? = some (Reloc.ofCrel r) := by
  induction rs generalizing i with
  | nil => simp at at_
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at at_
      subst x
      simp [ordinal,Reader.active,List.filter_cons,Reloc.ofCrel,pc]
    | succ j =>
      have more := ih (i := j) at_
      unfold ordinal Reader.active at more ⊢
      by_cases h : x.code = 0
      · simpa [List.filter_cons,Reloc.ofCrel,h] using more
      · simpa [List.filter_cons,Reloc.ofCrel,h] using more

/-- The four bytes fit because the independent reference scan checked the
machine rule on this retained atom. No output image is needed. -/
theorem width {p : Meaning.Selection} {q : SystemLink.Plan} {a : Atom} {r : Reloc}
    (machine : p.options.machine = .x86)
    (scan : Plan.scan p.options p.link p.atoms = .ok q)
    (kept : a ∈ p.atoms) (mem : r ∈ a.data.relocs) (pc : r.code = 2) :
    r.offset + 4 ≤ a.data.size := by
  obtain ⟨scanned,opts,_,atoms⟩ := Plan.scan_ok scan
  have arch : q.machine = .x86 := by rw [Plan.machine,opts,machine]
  obtain ⟨rule,eq,ok⟩ := scanned.serves a (atoms.symm ▸ kept) r mem (by rw [arch,pc]; rfl)
  rw [arch,pc] at eq
  change some (SystemLink.Rule.whole .relative 4 .signed) = some rule at eq
  have eq := Option.some.inj eq
  subst rule
  exact ok.inside

#print axioms records
#print axioms activeAt
#print axioms width
end LinkReference.Equivalence.DriverScanDirect
