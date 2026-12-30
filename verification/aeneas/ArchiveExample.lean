import ArchiveContents
import ArchiveTables

/-! A library with a table of long names and an object, whose headers and contents both linkers read. -/
open Aeneas Aeneas.Std Result bald_coff
open LinkBytes (bytes)
namespace ArchiveExample

def little (n v : Nat) : List Std.U8 := (List.range n).map fun k => ⟨BitVec.ofNat 8 (v/256^k)⟩
def letters (s : String) (n : Nat) (fill : Std.U8) : List Std.U8 :=
  let l : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩
  l ++ List.replicate (n-l.length) fill

/-- An x64 object with a function `f` of one byte. -/
def object : List Std.U8 :=
  little 2 0x8664 ++ little 2 1 ++ little 4 0 ++ little 4 61 ++ little 4 1 ++ little 4 0 ++
  letters ".text" 8 0#u8 ++ little 8 0 ++ little 4 1 ++ little 4 60 ++ little 12 0 ++ little 4 0x60500020 ++ [0xc3#u8] ++
  letters "f" 8 0#u8 ++ little 4 0 ++ little 2 1 ++ little 2 32 ++ little 1 2 ++ little 1 0 ++ little 4 4

def header (name_ size : String) : List Std.U8 := letters name_ 48 32#u8 ++ letters size 10 32#u8 ++ [96#u8,10#u8]

def library : List Std.U8 := letters "!<arch>\n" 8 0#u8 ++ header "//" "4" ++ [97#u8,98#u8,47#u8,10#u8] ++ header "a.o/" "83" ++ object ++ [10#u8]

theorem sized : object.length = 83 ∧ library.length = 216 := by decide +kernel

def member : Slice Std.U8 := .from object (by rw [sized.1]; scalar_tac)
def file : Slice Std.U8 := .from library (by rw [sized.2]; scalar_tac)

private theorem ok_with {α : Type} {x : CoreLink.Result α} (f : α → Bool) (h : (match x with | .ok a => f a | .error _ => false) = true) : ∃ a, x = .ok a ∧ f a = true := by
  cases x with
  | ok a => exact ⟨a,rfl,h⟩
  | error _ => cases h

private theorem ok_of {α : Type} {x : CoreLink.Result α} (h : (match x with | .ok _ => true | .error _ => false) = true) : ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a,rfl⟩
  | error _ => cases h

/-! The kernel does not compute `trimAsciiEnd` and `toNat?`, so these steps have proofs. -/

private theorem trim_to (s t : String) (whole : s.toList = t.toList ++ List.replicate (s.toList.length-t.toList.length) ' ') (bare : t.toList.getLast?.all (!·.isWhitespace) = true) :
    s.trimAsciiEnd.toString = t := by
  obtain ⟨ws,cut,spaces⟩ := Short.trimmed s
  have last := Short.trimmed_last s
  generalize s.trimAsciiEnd.toString = u at cut last
  refine String.toList_injective ?_
  -- Both are the text without the spaces at its end.
  have drop (l r : List Char) (blank : ∀ c ∈ r, c.isWhitespace = true) (full : l.getLast?.all (!·.isWhitespace) = true) :
      (l ++ r).reverse.dropWhile Char.isWhitespace = l.reverse := by
    rw [List.reverse_append,List.dropWhile_append_of_pos (by simpa using blank)]
    cases h : l.reverse with
    | nil => rfl
    | cons c cs =>
      rw [List.getLast?_eq_head?_reverse,h] at full
      simp only [List.head?_cons,Option.all_some,Bool.not_eq_true'] at full
      rw [List.dropWhile_cons_of_neg (by simp [full])]
  have a := drop u.toList ws spaces (by
    cases h : u.toList.getLast? with
    | none => rfl
    | some c => simp [last c h])
  have b := drop t.toList (List.replicate (s.toList.length-t.toList.length) ' ') (by intro c m; rw [List.eq_of_mem_replicate m]; rfl) bare
  rw [← cut] at a
  rw [← whole] at b
  exact List.reverse_injective (a.symm.trans b)

/-- The header of the object, and what is after it. -/
theorem stepped : ∃ s, CoreLink.Archive.step false (bytes file.val) none 72 = .ok s ∧ (s.entry.bind (·.data)).isSome = true := by
  have is : file.val = library := Slice.from_val _ _
  rw [is]
  obtain ⟨raw,r1,n1⟩ := ok_with (x := CoreLink.slice (bytes library) 72 16) (fun d => CoreLink.spell d == "a.o/            ") (by decide +kernel)
  obtain ⟨mark,r2,n2⟩ := ok_with (x := CoreLink.field (bytes library) (72+58) 2) (· == 0x0a60) (by decide +kernel)
  obtain ⟨size,r3,n3⟩ := ok_with (x := CoreLink.slice (bytes library) (72+48) 10) (fun d => CoreLink.spell d == "83        ") (by decide +kernel)
  obtain ⟨data,r4⟩ := ok_of (x := CoreLink.slice (bytes library) (72+60) 83) (by decide +kernel)
  obtain ⟨name_,r5⟩ := ok_of (x := CoreLink.Archive.shortName none "a.o/") (by decide +kernel)
  have t1 := trim_to "a.o/            " "a.o/" (by decide +kernel) (by decide +kernel)
  have t2 := trim_to "83        " "83" (by decide +kernel) (by decide +kernel)
  have number : CoreLink.Archive.decimal "83        " = .ok 83 := by
    unfold CoreLink.Archive.decimal
    have : "83".toNat? = some 83 := by
      have := Nat.toNat?_repr 83
      rwa [show Nat.repr 83 = "83" by decide +kernel] at this
    simp only [t2,this]
    rfl
  have plain : CoreLink.Archive.special "a.o/" = false := by decide +kernel
  have short : "a.o/".dropPrefix? "#1/" = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
  refine ⟨⟨some ⟨name_,72,some data,none⟩,none,72+60+83+83%2⟩,?_,rfl⟩
  unfold CoreLink.Archive.step
  simp only [r1,r2,r3,beq_iff_eq.mp n1,beq_iff_eq.mp n3,n2,t1,number,plain,short,r4,r5,CoreLink.require,Bind.bind,Except.bind,Pure.pure,Except.pure,Bool.false_eq_true,ite_false,ite_true]
  rfl

/-- **Both take the member for an object.** -/
theorem taken : ∃ o, PeLink.readObject "a.o" (bytes member.val) = .ok o ∧ bald_coff_archive.contents member = ok (.Ok (.Coff member)) := by
  have is : member.val = object := Slice.from_val _ _
  obtain ⟨i,lean⟩ := ok_of (x := PeLink.readMember "a.o" (bytes member.val)) (by rw [is]; decide +kernel)
  have known : PeLink.foreign (bytes member.val) = none := by rw [is]; exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  have no : (PeLink.anonymous (bytes member.val) && !PeLink.isBig (bytes member.val)) = false := by rw [is]; decide +kernel
  have run : bald_coff_archive.contents member = ok (.Ok (.Coff member)) := by
    unfold bald_coff_archive.contents
    rw [CoffHeader.big_exact,bind_ok]
    erw [ArchiveContents.asks]
    rw [no,bind_ok]; rfl
  rcases ArchiveContents.contents_exact known lean run with ⟨o,_,read,_⟩ | ⟨_,_,_,wrong,_⟩
  · exact ⟨o,read,run⟩
  · cases wrong

/-- **Both find the same bytes in the header of the object**, which is the second. -/
theorem found : ∃ (s : CoreLink.Archive.Step) (t : bald_coff_archive.Stored), CoreLink.Archive.step false (bytes file.val) none 72 = .ok s ∧
    bald_coff_archive.stored file 72#usize false = ok (.Ok t) ∧ t.next.val = s.next ∧ s.entry.bind (·.data) = some (bytes t.body.val) := by
  have is : file.val = library := Slice.from_val _ _
  have at_ : (72#usize).val = 72 := rfl
  obtain ⟨s,step,some_⟩ := stepped
  obtain ⟨t,table,run,which,_,next,_,_,data⟩ := ArchiveTables.member_exact (data := file) (off := 72#usize) (names := none) (s := s)
    step (fun e => absurd e (by decide)) (by rw [is,at_]; decide +kernel) (by rw [is,at_]; decide +kernel) (by rw [is,at_]; decide +kernel) (by decide)
    (by rw [is,sized.2]; scalar_tac)
  cases table with
  | true => rw [data] at some_; cases some_
  | false => exact ⟨s,t,step,run,next,data⟩
#print axioms taken
#print axioms found
end ArchiveExample
