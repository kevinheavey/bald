import ArchiveMembers
import Evaluate

/-! What `members_ok` says about an archive with a table of names and one member. -/
open Aeneas Aeneas.Std Result bald_archive_walk
open LinkBytes (bytes)
open ArchiveFields ArchiveEntry ArchiveMembers
open Stub (field)
open CoreLink.Archive (ascii value Digits Short8)
namespace ArchiveWalkExample
set_option maxRecDepth 100000

def spaced (l : List Nat) (n : Nat) : List Nat := l++List.replicate (n-l.length) 32
def file (called size data : List Nat) : List Nat := spaced called 48++spaced size 10++[96,10]++data
/-- The table has the line `b.o/`, and `/0` leads to it. -/
def octets : List Std.U8 := ([33,60,97,114,99,104,62,10]++file [47,47] [54] [98,46,111,47,10,10]++file [47,48] [50] [1,2]).map fun n => ⟨BitVec.ofNat _ n⟩
def data : Slice Std.U8 := .from octets (by rw [show octets.length = 136 by decide +kernel]; scalar_tac)

/-- Even numbers of any size of `usize`. -/
theorem aligns (p : Std.Usize) (small : p.val+p.val%2 < 2^32) : bald_ar.align2 p = ok (some (UScalar.ofNatCore (p.val+p.val%2) (Evaluate.wide small))) := by
  have sum := Usize.checked_add_bv_spec p 1#usize
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have wide := Nat.pow_le_pow_right (n := 2) (by decide) Evaluate.bits32
  have top : Std.Usize.max = 2^UScalarTy.Usize.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
  unfold bald_ar.align2
  cases e : Usize.checked_add p 1#usize with
  | none =>
    rw [e] at sum
    have : Std.Usize.max < p.val+1 := sum
    omega
  | some t =>
    rw [e] at sum
    have t_ : t.val = p.val+1 := sum.2.1
    simp only [lift,Std.bind_ok,bind_tc_ok,core.option.Option.map,bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once]
    refine congrArg (fun x => ok (some x)) (UScalar.eq_of_val_eq ?_)
    rw [even_ok,UScalar.ofNatCore_val_eq,t_]
    omega

/-- Where the next header is. -/
theorem nexts (p n : Std.Usize) (small : p.val+n.val+(p.val+n.val)%2 < 2^32) :
    bald_ar.next_member p n = ok (some (UScalar.ofNatCore (p.val+n.val+(p.val+n.val)%2) (Evaluate.wide small))) := by
  have sum := Usize.checked_add_bv_spec p n
  have wide := Evaluate.wide small
  have top : Std.Usize.max = 2^UScalarTy.Usize.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
  unfold bald_ar.next_member
  cases e : Usize.checked_add p n with
  | none => rw [e] at sum; have : Std.Usize.max < p.val+n.val := sum; omega
  | some s =>
    rw [e] at sum
    have s_ : s.val = p.val+n.val := sum.2.1
    simp only [lift,Std.bind_ok,core.option.Try.branch]
    rw [aligns s (by rw [s_]; exact small)]
    refine congrArg (fun x => ok (some x)) (UScalar.eq_of_val_eq ?_)
    rw [UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,s_]

run_def found : walk data false true using nexts
run_def member_ : member data (74#usize,2#usize) found.long_names

theorem data_ : data.val = octets := Slice.from_val _ _

/-- The headers are at 8 and 74. -/
theorem headers : ∀ p, Header octets p → p = 8 ∨ p = 74 ∨ p = 136 := by
  intro p h
  induction h with
  | first => exact .inl rfl
  | @next p size _ digits ih =>
    obtain ⟨ds,ws,shape,some_,_,_,is⟩ := digits
    rcases ih with rfl | rfl | rfl
    · rw [show value (nums (field octets (8+48) 10)) = 6 by decide +kernel] at is; subst is; exact .inr (.inl rfl)
    · rw [show value (nums (field octets (74+48) 10)) = 2 by decide +kernel] at is; subst is; exact .inr (.inr rfl)
    · rw [show nums (field octets (136+48) 10) = [] by decide +kernel] at shape
      exact absurd (List.append_eq_nil_iff.mp shape.symm).1 some_

theorem one_table : OneTable octets := by
  have alone : ∀ p, Header octets p → ascii "// " <+: name16 octets p → p = 8 := by
    intro p h pre
    rcases headers p h with rfl | rfl | rfl
    · rfl
    · exact absurd pre (by decide +kernel)
    · exact absurd pre (by decide +kernel)
  intro p q hp hq a b
  rw [alone p hp a,alone q hq b]

/-- The same bytes for the Lean linker. -/
def file2 : ByteArray := ⟨#[33,60,97,114,99,104,62,10]++(([47,47]++List.replicate 46 32++[54]++List.replicate 9 32++[96,10]++[98,46,111,47,10,10]++[47,48]++List.replicate 46 32++[50]++List.replicate 9 32++[96,10]++[1,2] : List UInt8)).toArray⟩
theorem lean_ : CoreLink.Archive.read (bytes data.val) = .ok [⟨"b.o",74,some ⟨#[1,2]⟩,none⟩] := by
  rw [data_,show bytes octets = file2 by decide +kernel]
  cbv

/-- **Both find one member, `b.o`, with the same contents.** -/
theorem both : ∃ e, CoreLink.Archive.read (bytes data.val) = .ok [e] ∧ e.name.toList.map Char.toNat = ascii "b.o" ∧ nums member_.name.val = ascii "b.o" ∧ e.data = some (bytes [1#u8,2#u8]) := by
  refine ⟨_,lean_,?_⟩
  have members : found.members.val = [(74#usize,2#usize)] := by decide +kernel
  have all : ∀ m ∈ found.members.val, ∃ r, member data m found.long_names = ok (.Ok r) := by
    intro m h
    rw [members,List.mem_singleton] at h
    subst h
    exact ⟨_,member__run⟩
  have same := members_ok found_run lean_ (by rw [data_]; decide +kernel) (fun odd => absurd (by rw [data_] at odd; exact odd) (by decide +kernel : ¬ascii "__.SYMDEF" <+: name16 octets 8)) all
  rw [members] at same
  cases same with
  | @cons _ e _ _ same none_ =>
  cases none_
  obtain ⟨r,run,_,_,contents,_,_,named⟩ := same
  obtain rfl : r = member_ := by simpa using run.symm.trans member__run
  have := named (by rw [data_]; exact one_table) (by rw [data_]; decide +kernel) (ascii "b.o") [10] (by decide +kernel) (by decide)
  exact ⟨this.1,this.2,by rw [contents,data_]; decide +kernel⟩
#print axioms both
end ArchiveWalkExample
