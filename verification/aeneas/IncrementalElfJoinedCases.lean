import IncrementalElfJoinedSample

/-! Exercise the conjunction and its Right and Sound consequences.
The old calls are emitted by the translated fixups. The new image
shares both fields, but leaves a real jump to the promoted body. -/
open Aeneas Aeneas.Std Result IncrementalElfNames
open IncrementalElfNames.Cases (key weak fresh)
open IncrementalElfLeads (Fixed Applied Body before after selected)
open IncrementalElfLeads.Cases (caller scan text calls input call object image previous current written installed)
open bald_elf_replace_arch
namespace IncrementalElfJoined.Sample

variable {buf : IncrementalElfLeads.Data} {code : List Std.U8}

private theorem picked : selected scan (link false) key = some fresh := by
  simp [selected,scan,strong,fresh,weak]

private theorem body : Body (current code) fresh := by
  constructor <;> simp [current]

private theorem writes : IncrementalElfLeads.Rewritten (data buf code).out ((data buf code).patch jobs)
    scan (link false) (data buf code).strings sec where
  input _ _ _ := ⟨rfl,rfl,rfl⟩
  ran u _ repaired := by
    have ne : u ≠ caller := by
      rintro rfl
      change caller.1 ∈ jobs at repaired
      simp [caller,jobs] at repaired
    refine ⟨input,?_⟩
    simp only [data,sec,ite_eq_right ne]
    exact .nil
  installed n r chose := by
    by_cases h : n = key
    · subst n; rw [picked] at chose; cases chose; exact body
    · simp [selected,scan,h,Ne.symm h,link,image,object,IncrementalElfNames.Cases.input,
        ChangedNames.Link.said,rows,strong] at chose

private theorem allLoaded (b : Bool) : ordered scan (link b) = scan.files := by
  classical
  exact List.filter_eq_self.mpr fun _ _ => decide_eq_true trivial

theorem run {jump} (fixed : Fixed Applied (calls buf) (fun _ => 8192#u64))
    (made : Machine.thunk .X86_64 true 8192#u64 12288#u64 = ok (.Ok jump)) :
    Run (data buf jump.val) command (link false) (link true) prior jobs where
  elections := elections
  rule _ _ := rfl
  reads := reads
  oldOrder := by change _ = ordered scan _; rw [allLoaded]; rfl
  newOrder := by change _ = ordered scan _; rw [allLoaded]; rfl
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
      simp [link,image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said]
    simp only [command,h,ite_true,data]
  addresses k obj get i := by
    cases k with
    | zero =>
      simp [data,tables] at get
      subst obj
      simp [Data.live,data,added]
    | succ => simp [data,tables] at get
  base r mem k src i eligible := by
    change r ∈ tables.current at mem
    simp [tables] at mem
    rcases mem with rfl | rfl | rfl
    · cases src
    · cases src
    · cases src
      obtain rfl := List.mem_singleton.mp eligible
      rfl
  writes := writes
  keeps := by
    constructor
    · intro u _ _
      by_cases h : u = caller
      · subst u
        simpa only [data,ite_true] using fixed
      · refine ⟨input,?_⟩
        simp only [data,sec,ite_eq_right h]
        exact .nil
    · intro u _ _
      by_cases h : u = caller
      · subst u
        simp only [data,ite_true]
        exact ⟨rfl,rfl,by simp [calls,sec]⟩
      · simp only [data,ite_eq_right h]
        exact ⟨rfl,rfl,rfl⟩
    · intro u n r _ _ use _ chose
      change _ ∧ n = key at use
      rw [use.2] at chose
      change selected scan (link false) key = some r at chose
      rw [picked] at chose
      cases chose
      exact ⟨body,.moved made rfl⟩
    · intro u n _ _ use quiet
      change _ ∧ n = key at use
      rw [use.2] at quiet
      exact absurd touched quiet

private theorem oldMeaning : (link false).means key = some weak.place := by
  simp [link,image,scan,object,IncrementalElfNames.Cases.input,rows,strong,resolve,weak]

private theorem start (fixed : Fixed Applied (calls buf) (fun _ => 8192#u64)) :
    ChangedNames.Sound (link false) (before (data buf code).out prior) where
  clear n := by
    by_cases h : n = key <;> simp [link,image,scan,object,IncrementalElfNames.Cases.input,h,rows,strong,resolve,weak]
  found u n _ use := by
    change _ ∧ n = key at use
    rw [use.2,oldMeaning]
    simp [Row.place]
  leads u n _ use := by
    change u = caller ∧ n = key at use
    obtain ⟨rfl,rfl⟩ := use
    rw [oldMeaning]
    have ref : Refers (calls buf).strings (calls buf).site (calls buf).section_ key := by
      refine ⟨rfl,call 1#u64,List.mem_cons_self,_,rfl,by decide,?_⟩
      simp [calls,call,caller,IncrementalElfLeads.Cases.strings]
    have oldBody : Body previous weak := by constructor <;> simp [previous]
    simp only [before,data,ite_true]
    exact IncrementalElfLeads.read_back IncrementalElfLeads.exact_fixup fixed ref oldBody (.direct rfl)

/-- The old caller is absent from
the jobs. A different body and two calls survive the joint check. -/
theorem live :
    ∃ (buf : IncrementalElfLeads.Data) (code : List Std.U8),
      let d := data buf code
      let p := after d.out (d.patch jobs)
      let b := before d.out prior
      ChangedNames.Checked command (fun _ => False) (link false) (link true) b p ∧
      ChangedNames.Right (fun _ => False) b.has (link true) p ∧ ChangedNames.Sound (link true) p ∧
      p.has caller ∧ ¬p.repaired caller.1 ∧ p.has (4#u32,3) ∧
      b.leads caller key ≠ p.leads caller key ∧
      IncrementalElfLeads.observe d.out.current (d.out.original caller) key = [some fresh.place,some fresh.place] := by
  obtain ⟨buf,fixed⟩ := written 8192#u64 (.inl rfl)
  obtain ⟨jump,made⟩ := installed
  let d := data buf jump.val
  have old := start (code := jump.val) fixed
  have h := checked (fun _ => False) (full false) (full true) old.clear (run fixed made) detected
  obtain ⟨right,sound⟩ := ChangedNames.right (full false) (full true) old h
  have root : ∀ u, IncrementalElfRetained.Active tables u → (d.patch jobs).has u :=
    fun u mem => h.roots u (((run fixed made).noGC u).mpr mem)
  have has := root caller ⟨client,by simp [tables],rfl,List.mem_cons_self⟩
  have newMeaning : (link true).means key = some fresh.place := by
    simp [link,image,scan,object,IncrementalElfNames.Cases.input,rows,strong,resolve,weak,fresh]
  refine ⟨buf,jump.val,h,right,sound,has,by change caller.1 ∉ jobs; simp [jobs,caller],
    root _ ⟨added,by simp [tables],rfl,List.mem_cons_self⟩,?_,?_⟩
  · have there : prior.has caller := ⟨client.toObject,by simp [tables],rfl,List.mem_cons_self⟩
    rw [old.leads caller key there ⟨rfl,rfl⟩,sound.leads caller key has ⟨rfl,rfl⟩,oldMeaning,newMeaning]
    simp [Row.place,weak,fresh]
  · have twice : ((calls buf).named key).length = 2 := by
      simp [IncrementalElfLeads.Calls.named,IncrementalElfLeads.Calls.key,calls,
        IncrementalElfLeads.Cases.strings,caller,text,call]
    have entry : IncrementalElfLeads.Entry (current jump.val) 8192#u64 fresh := .moved made rfl
    simp only [data,ite_true]
    exact (IncrementalElfLeads.agreement (n := key) IncrementalElfLeads.exact_fixup fixed body entry).trans
      (by rw [twice]; rfl)

#print axioms run
#print axioms live
end IncrementalElfJoined.Sample
