import MachoLists

/-! The lists that Bald's driver makes for `main.o`, which calls `_f` and `_h`, and an archive with `a.o`, which has `_f` and calls `_g`, and `b.o`, which has `_g` and `_h`. A library before the archive has `_h`. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open MachoLink (Candidate ObjectFile Symbol)
open MachoNameDriver
namespace MachoListsExample
open MachoLists

def symbol (name_ : String) (location : MachoLink.Location) : Symbol := { «name» := name_, location, value := 0, external := true, hidden := false, desc := 0 }

def candidate (path : String) (defines wants : List String) (always : Bool) : Candidate :=
  .new path (.ok { (default : ObjectFile) with path, symbols := (defines.map (symbol · .absolute) ++ wants.map (symbol · .undefined)).toArray }) always 0

def main : Candidate := candidate "main.o" ["_main"] ["_f","_h"] true
def a : Candidate := candidate "libx.a(a.o)" ["_f"] ["_g"] false
def b : Candidate := candidate "libx.a(b.o)" ["_g","_h"] [] false

theorem names_of : (defs id main,asks id main) = (["_main"],["_f","_h"]) ∧ (defs id a,asks id a) = (["_f"],["_g"]) ∧ (defs id b,asks id b) = (["_g","_h"],[]) := by decide

def slice {T : Type} (l : List T) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice T := Slice.from l h
theorem slice_val {T : Type} (l : List T) (h) : (slice l h).val = l := Slice.from_val _ _
def vec {T : Type} (l : List T) (h : l.length ≤ Std.Usize.max := by scalar_tac) : alloc.vec.Vec T := .from l h
theorem vec_val {T : Type} (l : List T) (h) : (vec l h).val = l := alloc.vec.Vec.from_val _ _

/-- The table of the names that members define, with the first member of each. -/
def table : bald_macho_archive_numbers.table.Numbered String := { slots := .new _, names := vec ["_f","_g","_h"], definers := vec [0#usize,1#usize,1#usize], ids := .new _ }

def number (n : String) : Option Std.Usize := if n = "_f" then some 0#usize else if n = "_g" then some 1#usize else if n = "_h" then some 2#usize else none

def look : core.ops.function.Fn Unit String (Option Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (number n) }, call_mut := fun _ n => ok (number n,()) }
  call _ n := ok (number n)

theorem tells (n : String) : ∃ o, look.call () n = ok o ∧ o.map (·.val) = table.names.val.idxOf? n := by
  refine ⟨_,rfl,?_⟩
  simp only [table,vec_val,number,List.idxOf?,List.findIdx?_cons,List.findIdx?_nil]
  by_cases h1 : n = "_f"
  · simp [h1]
  · by_cases h2 : n = "_g"
    · simp [h2]
    · by_cases h3 : n = "_h"
      · simp [h3]
      · simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]

def hides (_ : Nat) (n : String) : Bool := n == "_h"

abbrev names := core.iter.traits.iterator.IteratorSliceIter String

/-- The driver can make each list. -/
theorem made (ns : List String) (few : ns.length ≤ 5) : ∃ v, Made names look () ns v := by
  have small : ns.length ≤ Std.Usize.max := by scalar_tac
  have read := IteratorStream.slice (slice ns small)
  rw [slice_val] at read
  obtain ⟨v,run,_⟩ := MachoNumberLists.numbers_from (fn := look) (number := ()) (g := number) (fun _ => rfl) read (.new _) (by simpa using small)
  exact ⟨v,_,read,small,run⟩

abbrev each := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize

/-- The numbers of what each member defines, as the numbering has them. -/
def defines (m : Std.Usize) : Slice Std.Usize := if m.val = 0 then slice [0#usize] else slice [1#usize,2#usize]

def lookup : core.ops.function.Fn Unit Std.Usize (Slice Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ m => ok (defines m) }, call_mut := fun _ m => ok (defines m,()) }
  call _ m := ok (defines m)

theorem hidden : List.Forall₂ (fun d (p : Std.Usize × String) => lists.shown p.1 (hides p.1.val p.2) = ok d) [0#usize,1#usize,core.num.Usize.MAX] (table.definers.val.zip table.names.val) := by
  simp only [table,vec_val,List.zip_cons_cons,List.zip_nil_left,List.forall₂_cons,List.Forall₂.nil,and_true]
  exact ⟨rfl,rfl,rfl⟩

/-- **`main.o libx.a`:** `extract` gets what `Passes` says. -/
theorem passed : ∃ input eager wanted, Passes each lookup id table [main] [a,b] hides ["_main"] input () eager wanted ∧ input.definers.val.map (·.val) = [0,1,Std.Usize.max] := by
  obtain ⟨wa,ha⟩ := made (asks id a) (by decide)
  obtain ⟨wb,hb⟩ := made (asks id b) (by decide)
  obtain ⟨d,hd⟩ := made (defs id main) (by decide)
  obtain ⟨w,hw⟩ := made (asks id main) (by decide)
  obtain ⟨v,hv⟩ := made (["_main"].map id) (by decide)
  have two : w.val.length ≤ 2 := by
    have := congrArg List.length (hw.is tells)
    rw [List.length_map] at this; rw [this]; exact (List.length_filterMap_le _ _).trans (by decide)
  have one : v.val.length ≤ 1 := by
    have := congrArg List.length (hv.is tells)
    rw [List.length_map] at this; rw [this]; exact (List.length_filterMap_le _ _).trans (by decide)
  have read := IteratorStream.slice (slice [alloc.vec.Vec.deref w])
  rw [slice_val] at read
  have room : v.val.length + ([(d,w)].flatMap (·.2.val)).length ≤ Std.Usize.max := by simp; scalar_tac
  obtain ⟨wanted,join,_⟩ := MachoNumberLists.join_is read v (by simpa [alloc.vec.Vec.deref] using room)
  refine ⟨{ definers := slice [0#usize,1#usize,core.num.Usize.MAX], undefined := slice [wa,wb], forced := slice [] },_,_,passes_hold (names := names) (look := look) (number := ()) (objects := [(d,w)]) (wanted := wanted) tells {
    members := by rw [slice_val]; exact .cons ha (.cons hb .nil)
    each := .cons ⟨hd,hw⟩ .nil
    definers := by rw [slice_val]; exact hidden
    forced := by rw [slice_val]
    roots := ⟨v,_,_,_,hv,read,room,join⟩ } (fun m lt => ⟨_,⟨defines m,0⟩,_,rfl,rfl,IteratorStream.slice (defines m),?_⟩),by simp [slice_val]⟩
  have lt : m.val < 2 := lt
  have cases_ : m.val = 0 ∨ m.val = 1 := by omega
  rcases cases_ with h | h <;> simp only [defines,h,ite_true,one_ne_zero,ite_false,slice_val] <;> simp only [table,vec_val] <;> decide

/-- **`libx.a(a.o)` ahead of `main.o`, and `b.o` in an archive after it:** `ordered::extract` gets what `PassesLine` says. -/
theorem lined : ∃ line wanted, PassesLine id table [a,main,b] hides ["_main"] line wanted ∧ line.order.val.map (·.val) = [0,2,1] := by
  obtain ⟨wa,ha⟩ := made (asks id a) (by decide)
  obtain ⟨wb,hb⟩ := made (asks id b) (by decide)
  obtain ⟨d,hd⟩ := made (defs id main) (by decide)
  obtain ⟨w,hw⟩ := made (asks id main) (by decide)
  obtain ⟨v,hv⟩ := made (["_main"].map id) (by decide)
  obtain ⟨o,run,is⟩ := MachoNumberLists.members_first_is 1#usize 2#usize (slice [1#usize,0#usize,2#usize]) (fun i _ lt => by scalar_tac)
  have holds := line_holds (names := names) (look := look) (number := ()) (own := [vec [0#usize],vec [1#usize,2#usize]]) (wants := [wa,wb]) (objects := [(d,w)]) (reading := slice [1#usize,0#usize,2#usize])
    (line := { definers := slice [0#usize,1#usize,core.num.Usize.MAX], defined := slice [vec [0#usize],vec [1#usize,2#usize],d], undefined := slice [wa,wb,w], order := alloc.vec.Vec.deref o, eager := slice [false,false,true] })
    (wanted := alloc.vec.Vec.deref v) (all := [a,main,b]) (hides := hides) (roots := ["_main"]) (f := id) tells {
      mine := by simp only [table,vec_val,List.map_cons,List.map_nil]; decide
      asked := .cons ha (.cons hb .nil)
      each := .cons ⟨hd,hw⟩ .nil
      definers := by rw [slice_val]; exact hidden
      defined := by rw [slice_val]; rfl
      undefined := by rw [slice_val]; rfl
      eager := by rw [slice_val]; rfl
      read := by rw [slice_val]; rfl
      order := ⟨1#usize,2#usize,o,rfl,rfl,by scalar_tac,run,by simp [alloc.vec.Vec.deref]⟩
      roots := ⟨v,hv,by simp [alloc.vec.Vec.deref]⟩ }
  exact ⟨_,_,holds,holds.order.trans rfl⟩

#print axioms passed
#print axioms lined
end MachoListsExample
