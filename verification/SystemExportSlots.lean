import SystemExportPlaces
import JoinWitness

/-! The slots of the third link: a word of the GOT for the offset of `t`, and the entry of `.init_array` that the loader fills. A linker can keep `d`, which
nothing uses, and they are enough then, too. -/
namespace SystemExport
open LinkReference LinkEvaluate LinkReference.Equivalence SystemLink SystemLink.Meaning SystemLink.Stages SystemLink.Stages.Slots
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
-- The sections of the program, and those of the object that are loaded.
evaluated held : List Meaning.Section := atoms.toArray.toList.map fun a => (a.file,a.data.index)
evaluated filed : List ObjectFile := fate.link.source.files.toList
evaluated rows : List SystemLink.Contribution := (filed[0]!).sections.toList
evaluated loads : List Nat := (List.range 11).filter fun n => (rows[n]?).any (·.alloc)
theorem spare_one {p : Selection} {known extra : Std.HashSet Meaning.Section} {names : Std.HashSet String} {s : Meaning.Section}
    (h : p.spare known extra names s = true) : ∃ file d, p.link.source.files[s.1]? = some file ∧ file.sections[s.2]? = some d ∧
      Live.candidate p.link.source s.1 s.2 = true ∧ known.contains s = false := by
  unfold Selection.spare at h
  simp only [Option.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨file,hf,d,hd,h⟩ := h
  exact ⟨file,d,hf,hd,h.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.2⟩
theorem lone {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {a : α} {l : List α} (all : ∀ x ∈ l, x = a)
    (size : (Std.HashSet.ofList l).size = l.length) : l = [] ∨ l = [a] := by
  have small : (Std.HashSet.ofList l).toList.length ≤ 1 := by
    have d := Std.HashSet.distinct_toList (m := Std.HashSet.ofList l)
    have one : ∀ x ∈ (Std.HashSet.ofList l).toList, x = a := fun x mem => by
      have := Std.HashSet.mem_toList.mp mem
      rw [Std.HashSet.mem_ofList] at this; exact all x (by simpa using this)
    match h : (Std.HashSet.ofList l).toList with
    | [] | [_] => simp
    | x :: y :: r =>
      rw [h] at d one
      have := (List.pairwise_cons.mp d).1 y List.mem_cons_self
      rw [one x List.mem_cons_self,one y (List.mem_cons_of_mem _ List.mem_cons_self)] at this
      simp at this
  rw [Std.HashSet.length_toList,size] at small
  match l,small with
  | [],_ => exact .inl rfl
  | [x],_ => exact .inr (by rw [all x List.mem_cons_self])
/-- Only `d` can be there besides the program. -/
theorem spare_d {extra : Std.HashSet Meaning.Section} {names : Std.HashSet String} {s : Meaning.Section}
    (h : program.spare program.sections extra names s = true) : s = (0,4) := by
  obtain ⟨file,d,hf,hd,can,no⟩ := spare_one h
  obtain ⟨f,n⟩ := s
  have hf : (fate.link.source.files.toList)[f]? = some file := by rw [Array.getElem?_toList]; exact hf
  have one : filed.length = 1 := by kernel_rfl
  have f0 : f = 0 := by
    rw [filed_is] at hf
    have := (List.getElem?_eq_some_iff.mp hf).1; omega
  subst f0
  have same : filed[0]! = file := by rw [filed_is] at hf; simp [List.getElem!_eq_getElem?_getD,hf]
  have at_ : rows[n]? = some d := by rw [← rows_is,same,Array.getElem?_toList]; exact hd
  have count : rows.length = 11 := by kernel_rfl
  have small : n < 11 := count ▸ (List.getElem?_eq_some_iff.mp at_).1
  have alloc : d.alloc = true := by
    unfold Live.candidate at can
    simp only [Bool.and_eq_true] at can
    have : program.link.source.files[0]!.sections[n]! = d := by
      have e : program.link.source.files[0]! = file := by
        rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,← Array.getElem?_toList]
        exact congrArg (Option.getD · default) hf
      rw [e,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hd]; rfl
    rw [this] at can; exact can.1.1
  have mem : n ∈ loads := by
    rw [← loads_is]; exact List.mem_filter.mpr ⟨List.mem_range.mpr small,by rw [at_]; exact alloc⟩
  have free : (0,n) ∉ held := by
    intro mem
    have : (0,n) ∈ program.sections := by
      unfold Selection.sections
      rw [Std.HashSet.ofArray_eq_ofList,Std.HashSet.mem_ofList]
      rw [← held_is] at mem
      rw [show program.atoms = atoms.toArray from rfl]; simpa using mem
    rw [Std.HashSet.mem_iff_contains,no] at this; cases this
  have all : ∀ n ∈ loads, (0,n) ∉ held → n = 4 := by decide +kernel
  rw [all n mem free]
theorem allowed_two {extra : List Meaning.Section} (h : program.allows extra = true) : extra = [] ∨ extra = [(0,4)] := by
  unfold Selection.allows at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq,List.all_eq_true] at h
  rcases h with h | ⟨⟨_,size⟩,all⟩
  · exact .inl h
  · exact lone (fun x mem => spare_d (all x mem)) size
def word : Std.HashSet (SystemLink.Slot × Nat) := Std.HashSet.emptyWithCapacity.insert (.threadOffset,4)
def fill : Std.HashSet ((Nat × Nat) × Nat) := Std.HashSet.emptyWithCapacity.insert ((0,5),0)
def slots : Slots := ⟨word,.emptyWithCapacity,.emptyWithCapacity,fill,.emptyWithCapacity⟩
noncomputable def all : Selection := ⟨fate.options,fate.link,grownAtoms,direct_,[]⟩
theorem grown_is : program.grown [] = all := by
  have a : (program.grown []).atoms = grownAtoms := grownAtoms_is
  unfold all; rw [← a]; rfl
-- With `d`.
evaluated moreAtoms : Array SystemLink.Atom := (Selection.grown ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ [(0,4)]).atoms
noncomputable def more : Selection := ⟨fate.options,fate.link,moreAtoms,direct_,[]⟩
theorem more_is : program.grown [(0,4)] = more := by
  have a : (program.grown [(0,4)]).atoms = moreAtoms := moreAtoms_is
  unfold more; rw [← a]; rfl
theorem served : lacking all slots (fun _ _ => false) (fun _ => true) = [] := by cbv
-- Keeping d adds no relocations, so the same list of missing slots suffices.
theorem more_served : lacking more slots (fun _ _ => false) (fun _ => true) = [] := by rw [← served]; kernel_rfl
/-- Neither can be left out, if no instruction is changed. -/
theorem all_needed : ((lacking all {slots with words := .emptyWithCapacity} (fun _ _ => false) fun _ => true).isEmpty ||
    (lacking all {slots with filled := .emptyWithCapacity} (fun _ _ => false) fun _ => true).isEmpty) = false := by cbv
theorem slotted : JoinWitness.Slotted files args := by
  intro p extra asked allowed
  cases JoinWitness.asks_one asked asks
  rcases allowed_two allowed with rfl | rfl
  · rw [grown_is]; exact ⟨slots,fun _ _ => false,enough_of_lacking served⟩
  · rw [more_is]; exact ⟨slots,fun _ _ => false,enough_of_lacking more_served⟩
end SystemExport
