import EvaluateSorts
import ChosenKillAt

/-! **Examples for the theorems about the choice of exports.** With LLD's rules they are the requests that an object of the DLL in PeLinkShownDll has, and with GNU ld's a DLL for i386
that exports every definition, with functions of the convention that puts `@` and a size behind a name. The kernel runs Bald's functions. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest ExportNumbering)
open std.collections.hash.map (HashMap)
open ChosenMerge (told)
open ChosenFate ChosenAutomatic ChosenKillAt PeLink.Link PeLink.Meaning
namespace ChosenExample
set_option maxRecDepth 100000

abbrev word (s : String) (h : (Evaluate.ascii s).length ≤ 255 := by decide) : bstr.bstring.BString := ⟨Evaluate.text s h⟩
def number (n : Std.U16) (h : n.val ≠ 0 := by decide) : core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner := ⟨⟨n,h⟩⟩

def plain : ExportRequest := { «name» := word "", target := word "", destination := .Local, numbering := .Auto, data := false, «private» := false, constant := false, renames := none }

/-! ## LLD -/

def requests : List ExportRequest := [{plain with «name» := word "greet", target := word "greet", numbering := .Named (number 7#u16)},
  {plain with «name» := word "quit", target := word "kernel32.ExitProcess", destination := .Forwarder}]
def asked : alloc.vec.Vec ExportRequest := .from requests (by simp [requests]; scalar_tac)

/-- The rest of Bald's choice after the requests are merged: numbers, and the rows of the table. -/
def rowsOf {A : Type} (merged : Result (core.result.Result (HashMap bstr.bstring.BString ExportRequest) anyhow.Error × A)) (gnu : Bool) : Result (Option (alloc.vec.Vec bald_pe_export.Entry)) := do
  let (r,_) ← merged
  match r with
  | .Err _ => ok none
  | .Ok m =>
    let r ← assign_ordinals m gnu
    match r with
    | .Err _ => ok none
    | .Ok numbered =>
      let entries ← table_entries numbered.deref
      ok (some entries)

theorem rowsOf_ok {A : Type} {merged : Result (core.result.Result (HashMap bstr.bstring.BString ExportRequest) anyhow.Error × A)} {gnu : Bool} {entries} (ran : rowsOf merged gnu = ok (some entries)) :
    ∃ m rest numbered, merged = ok (.Ok m,rest) ∧ assign_ordinals m gnu = ok (.Ok numbered) ∧ table_entries numbered.deref = ok entries := by
  unfold rowsOf at ran
  obtain ⟨⟨r,rest⟩,one,ran⟩ := PartialLoop.bound ran
  cases r with
  | Err => cases ParseRun.same ran
  | Ok m =>
    obtain ⟨r,two,ran⟩ := PartialLoop.bound ran
    cases r with
    | Err => cases ParseRun.same ran
    | Ok numbered =>
      obtain ⟨e,three,ran⟩ := PartialLoop.bound ran
      cases ParseRun.same ran
      exact ⟨m,rest,numbered,one,two,three⟩

run_def windows : rowsOf (merge_requests asked 2#usize (.new _) (.new _)) false

/-- **The table has a row for both requests, and no other.** -/
theorem windows_rows : (∀ x ∈ ChosenExports.wishes flags requests 2, ∃ r ∈ windows.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
    ∀ r ∈ windows.val.map ChosenExports.row, ∃ x ∈ ChosenExports.wishes flags requests 2, r.Grants {x with directive := false} := by
  have all : asked.val = requests := alloc.vec.Vec.from_val ..
  obtain ⟨m,⟨w,d⟩,numbered,merged,counted,table⟩ := rowsOf_ok windows_run
  have h := ChosenExports.windows_ok (plain_faithful (by rw [all]; decide +kernel)) merged counted table
  rw [all] at h
  exact h
example : windows.val.length = 2 := by decide +kernel

/-! ## Every definition

Each step gives its map to the next one, or its error. -/

abbrev Merged (A : Type) := Result (core.result.Result (HashMap bstr.bstring.BString ExportRequest) anyhow.Error × A)

def withAll {A : Type} (merged : Merged A) (names : Result (std.collections.hash.set.HashSet bstr.bstring.BString)) (ds : List (bstr.bstring.BString × bstr.bstring.BString × Bool)) :
    Merged Unit := do
  let (r,_) ← merged
  match r with
  | .Err e => ok (.Err e,())
  | .Ok m =>
    let s ← names
    let (m,_) ← adds ds m s
    ok (.Ok m,())

theorem withAll_ok {A : Type} {merged : Merged A} {names ds m x} (ran : withAll merged names ds = ok (.Ok m,x)) :
    ∃ m0 rest s s', merged = ok (.Ok m0,rest) ∧ names = ok s ∧ adds ds m0 s = ok (m,s') := by
  unfold withAll at ran
  obtain ⟨⟨r,rest⟩,one,ran⟩ := PartialLoop.bound ran
  cases r with
  | Err => cases ParseRun.same ran
  | Ok m0 =>
    obtain ⟨s,two,ran⟩ := PartialLoop.bound ran
    obtain ⟨⟨m1,s'⟩,three,ran⟩ := PartialLoop.bound ran
    cases ParseRun.same ran
    exact ⟨m0,rest,s,s',one,two,three⟩

def cutAll {A : Type} (merged : Merged A) (last : Bool) : Merged Unit := do
  let (r,_) ← merged
  match r with
  | .Err e => ok (.Err e,())
  | .Ok m =>
    let m ← kill_at.cut_merged m last
    ok (.Ok m,())

theorem cutAll_ok {A : Type} {merged : Merged A} {last m x} (ran : cutAll merged last = ok (.Ok m,x)) :
    ∃ m0 rest, merged = ok (.Ok m0,rest) ∧ kill_at.cut_merged m0 last = ok m := by
  unfold cutAll at ran
  obtain ⟨⟨r,rest⟩,one,ran⟩ := PartialLoop.bound ran
  cases r with
  | Err => cases ParseRun.same ran
  | Ok m0 =>
    obtain ⟨m1,two,ran⟩ := PartialLoop.bound ran
    cases ParseRun.same ran
    exact ⟨m0,rest,one,two⟩

/-- An object asks for `greet` with a number, and the DLL defines `put` as well. -/
def one : alloc.vec.Vec ExportRequest := .from [{plain with «name» := word "greet", target := word "greet", numbering := .Named (number 7#u16)}] (by simp; scalar_tac)
def defined : List (bstr.bstring.BString × bstr.bstring.BString × Bool) := [(word "greet",word "greet",false),(word "put",word "put",false)]

private theorem one_is : one.val = [{plain with «name» := word "greet", target := word "greet", numbering := .Named (number 7#u16)}] := alloc.vec.Vec.from_val ..
private theorem others : ∀ r ∈ one.val, ChosenGnu.other r = none := by rw [one_is]; simp [ChosenGnu.other,plain]

run_def windowsAll : rowsOf (withAll (merge_requests one 1#usize (.new _) (.new _)) (automatic.only_objects one.deref 1#usize) defined) false
run_def gnuAll : rowsOf (withAll (merge_gnu_requests one 1#usize none) (ok ⟨[]⟩) defined) true

theorem windows_all_rows : (∀ x ∈ joined true (ChosenExports.wishes flags one.val (1#usize).val) (defined.map own), ∃ r ∈ windowsAll.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
    ∀ r ∈ windowsAll.val.map ChosenExports.row, ∃ x ∈ joined true (ChosenExports.wishes flags one.val (1#usize).val) (defined.map own), r.Grants {x with directive := false} := by
  obtain ⟨m,_,numbered,ran,counted,table⟩ := rowsOf_ok windowsAll_run
  obtain ⟨m0,⟨w,d⟩,s,s',merged,gives,ran⟩ := withAll_ok ran
  exact windows_all (plain_faithful (by rw [one_is]; decide +kernel)) others merged gives ran (by decide +kernel) counted table

theorem gnu_all_rows : (∀ x ∈ joined false (ChosenGnu.wishes one.val (1#usize).val) (defined.map own), ∃ r ∈ gnuAll.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
    ∀ r ∈ gnuAll.val.map ChosenExports.row, ∃ x ∈ joined false (ChosenGnu.wishes one.val (1#usize).val) (defined.map own), r.Grants {x with directive := false} := by
  obtain ⟨m,_,numbered,ran,counted,table⟩ := rowsOf_ok gnuAll_run
  obtain ⟨m0,w,s,s',merged,gives,ran⟩ := withAll_ok ran
  cases ParseRun.same gives
  exact gnu_all others merged rfl ran (by decide +kernel) counted table

/-- Without definitions these are the rows for the requests alone. -/
run_def gnu : rowsOf (merge_gnu_requests one 1#usize none) true

theorem gnu_rows : (∀ x ∈ ChosenGnu.wishes one.val (1#usize).val, ∃ r ∈ gnu.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
    ∀ r ∈ gnu.val.map ChosenExports.row, ∃ x ∈ ChosenGnu.wishes one.val (1#usize).val, r.Grants {x with directive := false} := by
  obtain ⟨m,w,numbered,merged,counted,table⟩ := rowsOf_ok gnu_run
  exact ChosenExports.gnu_ok others merged counted table

/-! ## `--kill-at`

Two functions of an i386 DLL are `greet` without their sizes. The one with the smaller name counts. -/

def sized : List (bstr.bstring.BString × bstr.bstring.BString × Bool) := [(word "greet@8",word "greet@8",false),(word "greet@4",word "greet@4",false)]
def bare : alloc.vec.Vec ExportRequest := .from [{plain with «name» := word "put@4", target := word "put@4"}] (by simp; scalar_tac)

private theorem bare_is : bare.val = [{plain with «name» := word "put@4", target := word "put@4"}] := alloc.vec.Vec.from_val ..
private theorem others' : ∀ r ∈ bare.val, ChosenGnu.other r = none := by rw [bare_is]; simp [ChosenGnu.other,plain]

run_def windowsBare : kill_at.cut_requests bare
theorem windows_bare : ChosenExports.wishes flags windowsBare.val 1 =
    (mergeWindows id ({· with directive := false}) (((told bare.val 1).map (wish flags)).map (Wish.cut false))).chosen := (windows_cut windowsBare_run others' 1).2

run_def gnuBare : rowsOf (cutAll (withAll (merge_gnu_requests bare 1#usize none) (ok ⟨[]⟩) sized) true) true

theorem gnu_bare : (∀ x ∈ cutNamed id (Wish.cut true) (joined false (ChosenGnu.wishes bare.val (1#usize).val) (sized.map own)), ∃ r ∈ gnuBare.val.map ChosenExports.row, r.Grants {x with directive := false}) ∧
    ∀ r ∈ gnuBare.val.map ChosenExports.row, ∃ x ∈ cutNamed id (Wish.cut true) (joined false (ChosenGnu.wishes bare.val (1#usize).val) (sized.map own)), r.Grants {x with directive := false} := by
  obtain ⟨c,_,numbered,ran,counted,table⟩ := rowsOf_ok gnuBare_run
  obtain ⟨m,_,ran,cuts⟩ := cutAll_ok ran
  obtain ⟨m0,w,s,s',merged,gives,ran⟩ := withAll_ok ran
  cases ParseRun.same gives
  exact gnu_cut others' merged rfl ran (by decide +kernel) cuts counted table

/-- One name has one symbol, whatever else GNU ld does. -/
theorem gnu_one : ((joined false (ChosenGnu.wishes bare.val 1) (sized.map own)).map unmarked) ≠ [] ∧
    ∀ a ∈ (joined false (ChosenGnu.wishes bare.val 1) (sized.map own)).map unmarked,
    ∀ b ∈ (joined false (ChosenGnu.wishes bare.val 1) (sized.map own)).map unmarked, a.name = b.name → a = b := by
  refine ⟨fun none_ => ?_,gnu_single (by decide +kernel)⟩
  simp only [joined,List.map_eq_nil_iff,List.append_eq_nil_iff,Bool.false_and,Bool.not_false,List.filter_true] at none_
  rw [none_.1] at none_
  simp [sized] at none_

/-- LLD cuts the names of definitions that nobody named. Which place the only name that is left has in Bald's map is open, but not how many there are. -/
run_def all : adds sized ⟨[]⟩ ⟨[]⟩
run_def left : (do let n ← kill_at.cut_merged all.1 false; ok n.entries.length)
theorem windows_defined : ∃ n, kill_at.cut_merged all.1 false = ok n ∧ n.entries.length = 1 ∧
    ∀ w, w ∈ ((n.entries.map taken).map own).map unmarked ↔ w ∈ (cutNamed id (Wish.cut false) (sized.map own)).map unmarked := by
  obtain ⟨n,cuts,count⟩ := PartialLoop.bound left_run
  exact ⟨n,cuts,ParseRun.same count,(definitions_cut (by decide +kernel) all_run cuts (.refl _)).2⟩

#print axioms windows_rows
#print axioms windows_all_rows
#print axioms gnu_all_rows
#print axioms gnu_rows
#print axioms windows_bare
#print axioms gnu_bare
#print axioms gnu_one
#print axioms windows_defined
end ChosenExample
