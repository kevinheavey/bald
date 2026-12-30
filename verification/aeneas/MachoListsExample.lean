import MachoLists
import MachoSmallLink
import MachoLoadExample

/-! The lists that Bald's driver makes for `MachoSmallLink`, from the numbering of the names to the members that it loads. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open MachoLink (Candidate)
open MachoNameDriver MachoSmallLink MachoNameNumbers
namespace MachoListsExample
open MachoLists

theorem names_of (n m k p q : Nat) : (defs id (main n),asks id (main n)) = (["_main"],["_f","_h"]) ∧ (defs id (a p m),asks id (a p m)) = (["_f"],["_g"]) ∧ (defs id (b q k),asks id (b q k)) = (["_g","_h"],[]) := ⟨rfl,rfl,rfl⟩

/-- Names of Bald. All of them have the same hash here. -/
def named : bald_macho_archive_numbers.table.Name String where
  coremarkerCopyInst := ⟨⟨fun x => ok x,fun x _ => ok x⟩⟩
  hash _ := ok 7#u64
  is a b := ok (decide (a = b))

def members : Slice (Slice String) := slice [slice ["_f"],slice ["_g","_h"]]

/-- **The numbers of the names that members define,** with the first member of each. `insert` finds other names in the slot at first. -/
theorem numbered : ∃ x, bald_macho_archive_numbers.table.number_all named members 4#usize 3#usize = ok x ∧ Fits 4 (by decide) (fun _ => 7) (definitions members.val) x ∧
    x.names.val = ["_f","_g","_h"] ∧ x.definers.val = [0#usize,1#usize,1#usize] := by
  have all : definitions members.val = [(0,"_f"),(1,"_g"),(1,"_h")] := by simp [members,slice_val,definitions]
  obtain ⟨x,run,fits⟩ := number_all_is (inst := named) (H := fun _ => 7) ⟨fun _ => ⟨_,rfl,rfl⟩,fun _ _ => rfl⟩ (slots := 4#usize) (count := 3#usize) ⟨2,rfl⟩ members (by rw [all]; decide) (by rw [all]; decide)
  have names_ : x.names.val = ["_f","_g","_h"] := by rw [fits.names,all]; decide
  refine ⟨x,run,fits,names_,?_⟩
  have := fits.definers
  rw [names_,all] at this
  refine List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) (this.trans ?_)
  decide

def number (n : String) : Option Std.Usize := if n = "_f" then some 0#usize else if n = "_g" then some 1#usize else if n = "_h" then some 2#usize else none

def look : core.ops.function.Fn Unit String (Option Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (number n) }, call_mut := fun _ n => ok (number n,()) }
  call _ n := ok (number n)

theorem tells {names : List String} (are : names = ["_f","_g","_h"]) (n : String) : ∃ o, look.call () n = ok o ∧ o.map (·.val) = names.idxOf? n := by
  refine ⟨_,rfl,?_⟩
  simp only [are,number,List.idxOf?,List.findIdx?_cons,List.findIdx?_nil]
  by_cases h1 : n = "_f"
  · simp [h1]
  · by_cases h2 : n = "_g"
    · simp [h2]
    · by_cases h3 : n = "_h"
      · simp [h3]
      · simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]

/-- Whether the library comes before the archive of a member and has the name. -/
def hides (z : List Candidate) (d : Nat) (n : String) : Bool := MachoLoadRun.provided start n ((z[d]?).elim 0 (·.position))

abbrev names := core.iter.traits.iterator.IteratorSliceIter String

/-- The driver can make each list. -/
theorem made (ns : List String) (few : ns.length ≤ 5) : ∃ v, Made names look () ns v := by
  have small : ns.length ≤ Std.Usize.max := by scalar_tac
  have read := reads ns small
  obtain ⟨v,run,_⟩ := MachoNumberLists.numbers_from (fn := look) (number := ()) (g := number) (fun _ => rfl) read (.new _) (by simpa using small)
  exact ⟨v,_,read,small,run⟩

abbrev each := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize

/-- The numbers of what each member defines, as the numbering has them. -/
def defines (m : Std.Usize) : Slice Std.Usize := if m.val = 0 then slice [0#usize] else slice [1#usize,2#usize]

def lookup : core.ops.function.Fn Unit Std.Usize (Slice Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := fun _ m => ok (defines m) }, call_mut := fun _ m => ok (defines m,()) }
  call _ m := ok (defines m)

theorem hidden {x : bald_macho_archive_numbers.table.Numbered String} (hn : x.names.val = ["_f","_g","_h"]) (hd : x.definers.val = [0#usize,1#usize,1#usize]) (p n m : Nat) :
    List.Forall₂ (fun d (y : Std.Usize × String) => lists.shown y.1 (hides [a p n,b 2 m] y.1.val y.2) = ok d) [0#usize,1#usize,core.num.Usize.MAX] (x.definers.val.zip x.names.val) := by
  simp only [hn,hd,List.zip_cons_cons,List.zip_nil_left,List.forall₂_cons,List.Forall₂.nil,and_true]
  refine ⟨?_,?_,?_⟩ <;> simp [lists.shown,hides,MachoLoadRun.provided,start,b,MachoLink.Candidate.new]

/-- **`main.o library libx.a`:** what the driver passes to `extract`, and the members that this gives, are right. -/
theorem passed : ∃ x input eager wanted r v, Passes each lookup id x [main 0] [a 2 1,b 2 2] (hides [a 2 1,b 2 2]) ["_main"] input () eager.val wanted.val ∧
    input.definers.val.map (·.val) = [0,1,Std.Usize.max] ∧ MachoLink.Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok r ∧
    extract each each each lookup MachoLoadExample.silent input eager wanted () () = ok v ∧
    r.files.toList.map some = ([main 0] ++ v.val.map fun y => MachoLoadRun.file [main 0] [a 2 1,b 2 2] y.member.val).map fun c => c.file.toOption := by
  obtain ⟨x,_,fits,hn,hx⟩ := numbered
  obtain ⟨r,ran⟩ := linked
  obtain ⟨wa,ha⟩ := made (asks id (a 2 1)) (by decide)
  obtain ⟨wb,hb⟩ := made (asks id (b 2 2)) (by decide)
  obtain ⟨d,hd⟩ := made (defs id (main 0)) (by decide)
  obtain ⟨w,hw⟩ := made (asks id (main 0)) (by decide)
  obtain ⟨v,hv⟩ := made (["_main"].map id) (by decide)
  have two : w.val.length ≤ 2 := by
    have := congrArg List.length (hw.is (tells hn))
    rw [List.length_map] at this; rw [this]; exact (List.length_filterMap_le _ _).trans (by decide)
  have one : v.val.length ≤ 1 := by
    have := congrArg List.length (hv.is (tells hn))
    rw [List.length_map] at this; rw [this]; exact (List.length_filterMap_le _ _).trans (by decide)
  have read := reads [alloc.vec.Vec.deref w] (by simp; scalar_tac)
  have room : v.val.length + ([(d,w)].flatMap (·.2.val)).length ≤ Std.Usize.max := by simp; scalar_tac
  obtain ⟨wanted,join,_⟩ := MachoNumberLists.join_is (iter := core.iter.traits.iterator.IteratorSliceIter (Slice Std.Usize)) read v (by simpa [alloc.vec.Vec.deref] using room)
  have holds := passes_hold (names := names) (look := look) (number := ()) (many := each) (call := lookup) (g := ()) (f := id) (x := x) (e := [main 0]) (z := [a 2 1,b 2 2]) (hides := hides [a 2 1,b 2 2])
    (roots := ["_main"]) (input := { definers := slice [0#usize,1#usize,core.num.Usize.MAX], undefined := slice [wa,wb], forced := slice [] }) (objects := [(d,w)]) (wanted := wanted) (tells hn) {
      members := by rw [slice_val]; exact .cons ha (.cons hb .nil)
      each := .cons ⟨hd,hw⟩ .nil
      definers := by rw [slice_val]; exact hidden hn hx 2 1 2
      forced := by rw [slice_val]
      roots := ⟨v,_,_,_,hv,read,room,join⟩ } (fun m lt => ⟨_,⟨defines m,0⟩,_,rfl,rfl,IteratorStream.slice (defines m),by
        have cases_ : m.val = 0 ∨ m.val = 1 := by have : m.val < 2 := lt; omega
        rcases cases_ with h | h <;> simp only [defines,h,ite_true,one_ne_zero,ite_false,slice_val] <;> simp only [hn] <;> decide⟩)
  rw [show [(d,w)].flatMap (·.1.val) = (alloc.vec.Vec.deref d).val by simp [deref_val],← deref_val wanted] at holds
  obtain ⟨v,run,are⟩ := driver_is (l := ()) (start := start) (pools := [[main 0],[a 2 1,b 2 2]]) (rules := {}) Function.injective_id (members := members.val) (e := [main 0]) (z := [a 2 1,b 2 2]) (by simp only [members,slice_val]; rfl)
    fits (by simp; scalar_tac) (.inl rfl) rfl rfl (by simp [main,MachoLink.Candidate.new]) (by simp [a,b,MachoLink.Candidate.new]) (by rw [show MachoLoadRun.offers [a 2 1,b 2 2] = [("_f",0,2),("_g",1,2),("_h",1,2)] from rfl]; simp) rfl rfl ran
    (hides := hides [a 2 1,b 2 2]) (fun _ _ => rfl) (tell := MachoLoadExample.silent) (fun _ _ => ⟨_,rfl⟩) (first := each) (asked := each) (it1 := ⟨alloc.vec.Vec.deref d,0⟩) rfl (IteratorStream.slice _)
    (it2 := ⟨alloc.vec.Vec.deref wanted,0⟩) rfl (IteratorStream.slice _) holds
  exact ⟨x,_,_,_,r,v,holds,by simp [slice_val],ran,run,are⟩

/-- **`libx.a main.o library liby.a`** with `ordered::extract`. -/
theorem lined : ∃ x line wanted r v, ∃ l : List Nat, PassesLine id x [a 0 0,main 1,b 2 2] (hides [a 0 0,b 2 2]) ["_main"] line wanted ∧ line.order.val.map (·.val) = [0,2,1] ∧
    MachoLink.Resolved.run start [[a 0 0],[main 1],[b 2 2]] ["_main"] { byPlace := true } = .ok r ∧ ordered.extract MachoLoadExample.silent line wanted () = ok v ∧ l.Perm (v.val.map (·.val)) ∧
    (l.Pairwise fun p q => (MachoLoadRun.file [main 1] [a 0 0,b 2 2] p).place ≤ (MachoLoadRun.file [main 1] [a 0 0,b 2 2] q).place) ∧
    r.files.toList.map some = l.map fun m => (MachoLoadRun.file [main 1] [a 0 0,b 2 2] m).file.toOption := by
  obtain ⟨x,_,fits,hn,hx⟩ := numbered
  obtain ⟨r,ran⟩ := linked_line
  obtain ⟨wa,ha⟩ := made (asks id (a 0 0)) (by decide)
  obtain ⟨wb,hb⟩ := made (asks id (b 2 2)) (by decide)
  obtain ⟨d,hd⟩ := made (defs id (main 1)) (by decide)
  obtain ⟨w,hw⟩ := made (asks id (main 1)) (by decide)
  obtain ⟨v,hv⟩ := made (["_main"].map id) (by decide)
  obtain ⟨o,run,is⟩ := MachoNumberLists.members_first_is 1#usize 2#usize (slice [1#usize,0#usize,2#usize]) (fun i _ lt => by scalar_tac)
  have holds := line_holds (names := names) (look := look) (number := ()) (x := x) (own := [vec [0#usize],vec [1#usize,2#usize]]) (wants := [wa,wb]) (objects := [(d,w)]) (reading := slice [1#usize,0#usize,2#usize])
    (line := { definers := slice [0#usize,1#usize,core.num.Usize.MAX], defined := slice [vec [0#usize],vec [1#usize,2#usize],d], undefined := slice [wa,wb,w], order := alloc.vec.Vec.deref o, eager := slice [false,false,true] })
    (wanted := alloc.vec.Vec.deref v) (all := [a 0 0,main 1,b 2 2]) (hides := hides [a 0 0,b 2 2]) (roots := ["_main"]) (f := id) (tells hn) {
      mine := by simp only [hn,vec_val,List.map_cons,List.map_nil]; decide
      asked := .cons ha (.cons hb .nil)
      each := .cons ⟨hd,hw⟩ .nil
      definers := by rw [slice_val]; exact hidden hn hx 0 0 2
      defined := by rw [slice_val]; rfl
      undefined := by rw [slice_val]; rfl
      eager := by rw [slice_val]; rfl
      read := by rw [slice_val]; rfl
      order := ⟨1#usize,2#usize,o,rfl,rfl,by scalar_tac,run,by simp [alloc.vec.Vec.deref]⟩
      roots := ⟨v,hv,by simp [alloc.vec.Vec.deref]⟩ }
  obtain ⟨v,l,run,perm,places,files⟩ := driver_line (l := ()) (start := start) (rules := { byPlace := true }) (all := [a 0 0,main 1,b 2 2]) Function.injective_id (members := members.val)
    (by simp only [members,slice_val]; rfl) fits (by change 2 < _; scalar_tac) (.inl rfl) rfl rfl
    (by rw [show MachoLoadRun.offers (MachoLoadMixed.members [a 0 0,main 1,b 2 2]) = [("_f",0,0),("_g",1,2),("_h",1,2)] from rfl]; simp) rfl rfl ran
    (hides := hides [a 0 0,b 2 2]) (fun _ _ => rfl) (tell := MachoLoadExample.silent) (fun _ _ => ⟨_,rfl⟩) holds
  exact ⟨x,_,_,r,v,l,holds,holds.order.trans rfl,ran,run,perm,places,files⟩

#print axioms numbered
#print axioms passed
#print axioms lined
end MachoListsExample
