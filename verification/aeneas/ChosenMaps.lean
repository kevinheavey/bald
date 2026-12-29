import ChosenRequest
import MapLooks
import ParseRun

/-! Maps from names to requests: what is found, stored and replaced under a name. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open std.collections.hash.map (HashMap)
namespace ChosenMaps
set_option linter.unusedSimpArgs false

abbrev Name := bstr.bstring.BString

instance : DecidableEq Name := fun _ _ => decidable_of_iff _ ChosenRequest.same_name.symm

variable {V : Type}

/-- What a map has for a name. -/
def held (m : HashMap Name V) (k : List Std.U8) : Option V := (m.entries.find? fun e => decide (e.1.bytes.val = k)).map (·.2)

/-- Every name is there once. -/
def Once (m : HashMap Name V) : Prop := m.entries.Pairwise fun a b => a.1.bytes.val ≠ b.1.bytes.val

theorem held_iff {m : HashMap Name V} (h : Once m) {k : List Std.U8} {v : V} : held m k = some v ↔ ∃ e ∈ m.entries, e.1.bytes.val = k ∧ e.2 = v := by
  obtain ⟨l⟩ := m
  simp only [held,Once] at *
  induction h with
  | nil => simp
  | cons first _ ih =>
    rename_i a l _
    by_cases eq : a.1.bytes.val = k
    · rw [List.find?_cons_of_pos (by simpa using eq)]
      constructor
      · intro is
        exact ⟨a,by simp,eq,by simpa using is⟩
      · rintro ⟨e,mem,is,rfl⟩
        rcases List.mem_cons.mp mem with rfl | later
        · rfl
        · exact absurd (eq.trans is.symm) (first e later)
    · rw [List.find?_cons_of_neg (by simpa using eq),ih]
      constructor
      · rintro ⟨e,mem,is⟩
        exact ⟨e,List.mem_cons_of_mem _ mem,is⟩
      · rintro ⟨e,mem,is⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact absurd is.1 eq
        · exact ⟨e,later,is⟩

private theorem find_other (l : List (Name × V)) (k : Name) (q : List Std.U8) (ne : ¬q = k.bytes.val) :
    (l.filter fun e => decide (k ≠ e.1)).find? (fun e => decide (e.1.bytes.val = q)) = l.find? fun e => decide (e.1.bytes.val = q) := by
  rw [List.find?_filter]
  congr 1
  funext e
  by_cases is : e.1.bytes.val = q
  · have : k ≠ e.1 := fun h => ne (by rw [h,is])
    simp [is,this]
  · simp [is]

/-- Storing a value for a name replaces the one that was there. -/
theorem insert_ok {S H : Type} {hash : core.hash.Hash Name} {build : core.hash.BuildHasher S H} (m : HashMap Name V) (k : Name) (v : V) :
    ∃ old m', bald_pe_export_merge.std.collections.hash.map.HashMap.insert bstr.bstring.BString.Insts.CoreCmpEq hash build m k v = ok (old,m') ∧
      (∀ q, held m' q = if q = k.bytes.val then some v else held m q) ∧ (Once m → Once m') := by
  have exact_ : ∀ x, bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq k x = ok (decide (k = x)) := by
    intro x
    change bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq k x = _
    rw [ChosenRequest.name_eq,ok.injEq]
    exact Bool.eq_iff_iff.mpr (by simp [ChosenRequest.same_name])
  refine ⟨MapLooks.look m k,⟨(k,v) :: m.entries.filter fun e => decide (k ≠ e.1)⟩,?_,fun q => ?_,fun h => ?_⟩
  · unfold bald_pe_export_merge.std.collections.hash.map.HashMap.insert
    rw [MapLooks.found _ _ _ exact_,bind_ok]
    simp [MapLooks.filtered _ k exact_]
  · by_cases eq : q = k.bytes.val
    · simp [held,eq]
    · have : k.bytes.val ≠ q := fun h => eq h.symm
      simp only [held,eq,ite_false]
      rw [List.find?_cons_of_neg (by simpa using this),find_other m.entries k q eq]
  · refine List.pairwise_cons.mpr ⟨fun e mem => ?_,h.filter _⟩
    have := (List.mem_filter.mp mem).2
    simp only [ne_eq,decide_not,Bool.not_eq_true',decide_eq_false_iff_not] at this
    exact fun h => this (ChosenRequest.same_name.mpr h)

/-- Looking up a value to change it. -/
theorem get_mut_ok {S H Q : Type} {eq : core.cmp.Eq Name} {hash : core.hash.Hash Name} {build : core.hash.BuildHasher S H}
    {borrow : core.borrow.Borrow Name Q} {hash' : core.hash.Hash Q} {eq' : core.cmp.Eq Q} (m : HashMap Name V) (q : Q) (k : List Std.U8)
    (exact_ : ∀ e : Name, (borrow.borrow e >>= fun j => eq'.partialEqInst.eq q j) = ok (decide (e.bytes.val = k))) :
    ∃ back, bald_pe_export_merge.std.collections.hash.map.HashMap.get_mut eq hash build borrow hash' eq' m q = ok (held m k,back) ∧ back (held m k) = m ∧ (held m k = none → back none = m) ∧
      (∀ v, held m k ≠ none → ∀ j, held (back (some v)) j = if j = k then some v else held m j) ∧ (Once m → ∀ o, Once (back o)) := by
  have walk : ∀ l : List (Name × V), ∃ back, bald_pe_export_merge.std.collections.hash.map.HashMap.get_mut.go borrow eq' q l = ok (held ⟨l⟩ k,back) ∧ back (held ⟨l⟩ k) = l ∧
      (held ⟨l⟩ k = none → back none = l) ∧ (∀ v, held ⟨l⟩ k ≠ none → ∀ j, held ⟨back (some v)⟩ j = if j = k then some v else held ⟨l⟩ j) ∧
      ∀ o, (back o).map (·.1) = l.map (·.1) := by
    intro l
    induction l with
    | nil => exact ⟨fun _ => [],rfl,rfl,fun _ => rfl,fun _ no => absurd rfl no,fun _ => rfl⟩
    | cons e l ih =>
      obtain ⟨n,v⟩ := e
      obtain ⟨back,run,same,none_,put,keys⟩ := ih
      obtain ⟨j,one,two⟩ := ParseRun.bind_ok.mp (exact_ n)
      by_cases is : n.bytes.val = k
      · have here : held ⟨(n,v) :: l⟩ k = some v := by simp [held,is]
        rw [here]
        refine ⟨fun x => (n,x.getD v) :: l,?_,rfl,fun no => by simp at no,fun w _ j => ?_,fun _ => rfl⟩
        · simp [bald_pe_export_merge.std.collections.hash.map.HashMap.get_mut.go,one,two,is]
        · by_cases eq : j = k
          · simp [held,is,eq]
          · have : n.bytes.val ≠ j := fun h => eq (h.symm.trans is)
            simp [held,this,eq]
      · have here : held ⟨(n,v) :: l⟩ k = held ⟨l⟩ k := by simp [held,is]
        rw [here]
        refine ⟨fun x => (n,v) :: back x,?_,by simp only [same],fun no => by simp only [none_ no],fun w no j => ?_,fun o => by simp [keys]⟩
        · simp [bald_pe_export_merge.std.collections.hash.map.HashMap.get_mut.go,one,two,is,run]
        · have := put w no j
          by_cases at_ : n.bytes.val = j
          · have ne : ¬j = k := fun h => is (at_.trans h)
            simp [held,at_,ne]
          · simpa [held,at_] using this
  obtain ⟨l⟩ := m
  obtain ⟨back,run,same,none_,put,keys⟩ := walk l
  refine ⟨fun x => ⟨back x⟩,?_,by simp only [same],fun no => by simp only [none_ no],put,fun h o => ?_⟩
  · simp only [bald_pe_export_merge.std.collections.hash.map.HashMap.get_mut,run,bind_ok]
    rfl
  · have pairs : ∀ l : List (Name × V), Once ⟨l⟩ ↔ (l.map (·.1)).Pairwise fun a b => a.bytes.val ≠ b.bytes.val :=
      fun _ => (List.pairwise_map (f := fun e : Name × V => e.1) (R := fun a b => a.bytes.val ≠ b.bytes.val)).symm
    rw [pairs,keys]
    exact (pairs l).mp h

/-- The two ways in which Bald compares a name with the keys. -/
theorem by_text (s : bstr.bstr.BStr) (e : Name) : (bstr.bstring.BString.Insts.CoreBorrowBorrowBStr.borrow e >>=
    fun j => bstr.bstr.BStr.Insts.CoreCmpEq.partialEqInst.eq s j) = ok (decide (e.bytes.val = s.val)) := by
  change (bstr.bstring.BString.Insts.CoreBorrowBorrowBStr.borrow e >>= fun j => bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr.eq s j) = _
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  simp only [bstr.bstring.BString.Insts.CoreBorrowBorrowBStr.borrow,bstr.bstring.BString.as_bstr,bstr.bstr.BStr.new,core.convert.AsRefVec,
    alloc.vec.Vec.as_ref,bstr.bstr.BStr.Insts.CoreCmpPartialEqBStr.eq,bstr.bstr.BStr.as_bytes,bind_ok,bind_tc_ok]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,ok.injEq]
  rw [PeBytes.viewed]
  exact Bool.eq_iff_iff.mpr (by simpa [inj.eq_iff] using eq_comm)

theorem by_name (k e : Name) : ((core.borrow.Borrow.Blanket Name).borrow e >>=
    fun j => bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq k j) = ok (decide (e.bytes.val = k.bytes.val)) := by
  simp only [core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow,bind_tc_ok]
  rw [ChosenRequest.name_eq,ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [eq_comm])

#print axioms insert_ok
#print axioms get_mut_ok
#print axioms by_text
#print axioms by_name
end ChosenMaps
