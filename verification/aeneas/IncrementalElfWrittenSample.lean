import IncrementalElfWrittenPlan

/-! Instantiate the input and file projections independently of any
prior Run proof. Keep the two-call section and change the payload of
the section being laid out to a plain executable ending in RET. -/
open Aeneas Aeneas.Std Result IncrementalElf
open IncrementalElfJoined IncrementalElfJoined.Sample
open IncrementalElfNames.Cases (key fresh)
open IncrementalElfLeads.Cases (caller scan calls object current)
open IncrementalElfLeads (Fixed Applied selected)
namespace IncrementalElfWritten.Example

def model (buf : IncrementalElfLeads.Data) (code : alloc.vec.Vec Std.U8) : Data :=
  let d := data buf code.val
  { d with out := { d.out with rewritten := fun u => { d.out.rewritten u with bytes := plain } } }

variable {buf : IncrementalElfLeads.Data} {code : alloc.vec.Vec Std.U8} {mode : Bool} {q : Moving.Queue}

private theorem loaded (b : Bool) : ordered scan (link b) = scan.files := by
  classical
  exact List.filter_eq_self.mpr fun _ _ => decide_eq_true trivial

theorem inputs : Inputs (model buf code) command (link false) (link true) prior jobs where
  elections := elections
  rule _ _ := rfl
  reads := by
    have h := reads (buf := buf) (code := code.val)
    exact ⟨h.index,h.localRef,h.relocation,h.localSlot,h.ask,h.placed⟩
  oldOrder := by change _ = ordered scan _; rw [loaded]; rfl
  newOrder := by change _ = ordered scan _; rw [loaded]; rfl
  index r mem := by
    change r ∈ tables.current at mem
    simp [tables] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  saved _ := Iff.rfl
  batch r mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_cons_self
  prior r mem j src := by
    change r ∈ tables.current at mem
    simp [tables] at mem
    rcases mem with rfl | rfl | rfl
    · simp [oldRow,jobs]
    · simp [client,jobs]
    · cases src
  noGC u := by
    have h : ((link true).said key 4#u32).isSome = true := by
      simp [link,IncrementalElfLeads.Cases.image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said]
    simp only [command,h,ite_true,model,data]
  addresses k obj get i := by
    cases k with
    | zero =>
      simp [model,data,tables] at get
      subst obj
      simp [Data.live,model,data,added]
    | succ => simp [model,data,tables] at get
  base r mem k src i eligible := by
    change r ∈ tables.current at mem
    simp [tables] at mem
    rcases mem with rfl | rfl | rfl
    · cases src
    · cases src
    · cases src
      obtain rfl := List.mem_singleton.mp eligible
      rfl

theorem ledger : Ledger (job mode buf code) (model buf code).out.entry := by
  intro _ _ _ _
  exact ⟨rfl,rfl⟩

theorem saved (ten : buf.val.length = 10) :
    SavedCall (job mode buf code) (calls buf) key (callerPiece buf) := by
  refine ⟨List.mem_cons_self,rfl,List.mem_cons_self,by simp [callerPiece,piece,calls,ten],?_,
    by simp [job,layout],by simp [job]⟩
  intro i hi
  change bytes (Moving.file (image buf)) (0 + i) = (buf.val.map Moving.decode)[i]?
  simp only [calls,List.length_map] at hi
  simp only [bytes,Moving.file,image,List.toList_toArray,Nat.zero_add,List.getElem?_map]
  rw [List.append_assoc,List.getElem?_append_left hi]

theorem view (ten : buf.val.length = 10) (made : Made code)
    (fixed : Fixed Applied (calls buf) (fun _ => 8192#u64))
    (out : Output (job mode buf code) q) :
    View (job mode buf code) q (model buf code) (link false) (link true) jobs where
  ledger := ledger
  jump := by
    rw [slot (prepared mode ten made) out]
    simp [model,data,current,job]
  plain u _ repaired := by
    have ne : u ≠ caller := by rintro rfl; simp [caller,jobs] at repaired
    exact ⟨⟨rfl,rfl,rfl⟩,by simp [model,data,sec,ne],rfl,rfl⟩
  picked n r chose := by
    change selected scan (link false) n = some r at chose
    by_cases h : n = key
    · subst n
      have picked : selected scan (link false) key = some fresh := by
        simp [selected,scan,IncrementalElfNames.strong,fresh,IncrementalElfNames.Cases.weak]
      rw [picked] at chose
      cases chose
      refine ⟨rfl,rfl,rfl,?_,?_⟩
      · change (8#u64).val < (plain.val.map Moving.decode).length
        simp [plain]
      · simp [model,data,current,job]
    · simp [selected,scan,h,Ne.symm h,link,IncrementalElfLeads.Cases.image,object,
        IncrementalElfNames.Cases.input,ChangedNames.Link.said,IncrementalElfNames.rows,
        IncrementalElfNames.strong] at chose
  original u _ _ := by
    by_cases h : u = caller
    · subst u
      simp only [model,data,ite_true]
      exact ⟨⟨rfl,rfl,by simp [calls,sec]⟩,fixed⟩
    · simp only [model,data,ite_eq_right h]
      refine ⟨⟨rfl,rfl,rfl⟩,IncrementalElfLeads.Cases.input,?_⟩
      simp only [sec,ite_eq_right h]
      exact .nil
  oldUse u n _ _ use := by
    change u = caller ∧ n = key at use
    obtain ⟨rfl,rfl⟩ := use
    simp only [model,data,ite_true]
    exact ⟨touched,rfl,_,saved ten⟩

#print axioms inputs
#print axioms ledger
#print axioms saved
#print axioms view
end IncrementalElfWritten.Example
