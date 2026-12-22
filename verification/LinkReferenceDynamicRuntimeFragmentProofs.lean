import LinkReferenceDynamicRuntimeEntryProofs

/-! Under any valid loader schedule, both direct startup routines
still have the checked stack adjustments, call instructions, padding
and return. Call fields are in increasing execution order. -/
namespace LinkReference.Dynamic.RuntimeCompare.Crt
open Relr.Store (read)
open Relr.Dynamic.Runtime (Call)
open LinkObjects.StartupAudit (nops complete_words)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : View} {tag f g p i : Nat}

theorem fromTag (ok : Checked v tag) (mem : f ∈ (trace v tag).fields) :
    ∃ p, v.obj.dir.ts.lookup tag = some p ∧ Body v tag p (trace v tag) := by
  unfold Checked at ok
  split at ok
  · simp [ok.2] at mem
  · exact ⟨_,by assumption,ok⟩

theorem ordered (ok : Checked v tag) (one : (trace v tag).fields[i]? = some f)
    (two : (trace v tag).fields[i+1]? = some g) : f+4 < g := by
  obtain ⟨p,_,_,_,_,_,_,_,_,aligned,_⟩ := fromTag ok (List.mem_iff_getElem?.mpr ⟨_,one⟩)
  have lt := (List.getElem?_eq_some_iff.mp two).1
  have mem : (f+4,g-1) ∈ gaps (first v tag p) (trace v tag) := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨i+1,?_⟩
    apply List.getElem?_zip_eq_some.mpr
    constructor
    · simp [one]
    rw [List.getElem?_append_left (by simpa using lt)]
    simp [two]
  have le : f+4 ≤ g-1 := (aligned _ mem).1
  omega

private theorem before (v : View) (tag p : Nat) : p ≤ first v tag p := by
  unfold first skip
  split <;> omega

theorem frame (ok : Body (view s) tag p (trace (view s) tag))
    (t : Schedule s) (calls : List Call) :
    let a := trace (view s) tag
    let q := skip (view s) p
    read (t.mem calls) p (a.stop+5-p) = read (initial s.obj) p (a.stop+5-p) ∧
    read (t.mem calls) q 4 = [0x48,0x83,0xec,8] ∧ read (t.mem calls) a.stop 5 = Batch.epilogue ∧
    ∀ g ∈ gaps (first (view s) tag p) a, ∃ words : List (List Nat),
      (∀ w ∈ words, w ∈ nops) ∧ words.flatten = read (t.mem calls) g.1 (g.2-g.1) := by
  intro a q
  obtain ⟨_,bound,_,_,code,entry,ret,all,each⟩ := ok
  have stable := code.2.2.2.2
  have lo : p ≤ q := by unfold q skip; split <;> omega
  have hi : q+4 ≤ first (view s) tag p := by unfold first q; split <;> omega
  have ends : first (view s) tag p ≤ a.stop := bound
  refine ⟨preserved t calls stable (Nat.le_refl _) (Nat.le_refl _),?_,?_,?_⟩
  · rw [preserved t calls stable lo (by change q+4 ≤ p+(a.stop+5-p); omega)]
    exact eq_of_beq entry
  · rw [preserved t calls stable (by omega) (by change a.stop+5 ≤ p+(a.stop+5-p); omega)]
    exact eq_of_beq ret
  intro g mem
  obtain ⟨le,_,valid⟩ := all g mem
  have left : p ≤ g.1 := by
    have this := List.of_mem_zip mem |>.1
    rcases List.mem_cons.mp this with h|h
    · exact h.symm ▸ before _ _ _
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
    have := (each f hf).1
    omega
  have right : g.2 ≤ a.stop := by
    have this := List.of_mem_zip mem |>.2
    rcases List.mem_append.mp this with h|h
    · obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
      have hstop : f+4 ≤ a.stop := (each f hf).2.1
      omega
    · exact Nat.le_of_eq (List.mem_singleton.mp h)
  rw [preserved t calls stable left (by change g.1 + (g.2-g.1) ≤ p+(a.stop+5-p); omega)]
  exact complete_words valid

end LinkReference.Dynamic.RuntimeCompare.Crt
