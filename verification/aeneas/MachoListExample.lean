import MachoList
import MachoSettleExample
import RunForward

/-! `zeros_last` with a gigabyte of zeros before a function: the zeros go last. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge RunForward
open MachoSettleExample (atom object)
namespace MachoListExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

def zeros : bald_macho_input.MachoSection := { MachoSettleExample.code with size := 0x40000000#u64, flags := 1#u32 }
def objects : Slice bald_macho_input.MachoObject := slice [{ object with sections := .from [zeros,MachoSettleExample.code] (by small) }]

abbrev huge := zeros_last.closure.Insts.CoreOpsFunctionFnMutTupleShared5AtomIdBool.call_mut

theorem kinds : 1#u32 &&& bald_macho_types.SECTION_TYPE = 1#u32 := by decide +kernel

theorem first : huge objects (atom 0#u32) = ok (true,objects) := by
  forward [huge,objects,slice,atom,object,zeros,MachoSettleExample.code,kinds]
theorem second : huge objects (atom 1#u32) = ok (false,objects) := by
  forward [huge,objects,slice,atom,object,zeros,MachoSettleExample.code,kinds]

def atoms : Slice bald_macho_ids.AtomId := slice [atom 0#u32,atom 1#u32]

/-- Only the first is huge, so it goes behind the other. -/
theorem sorted : ∃ out, alloc.slice.Slice.sort_by_key zeros_last.closure.Insts.CoreOpsFunctionFnMutTupleShared5AtomIdBool Bool.Insts.CoreCmpOrd atoms objects = ok out ∧
    out.val = [atom 1#u32,atom 0#u32] := by
  have val : atoms.val = [atom 0#u32,atom 1#u32] := Slice.from_val _ _
  have order : bald_par.sort.Order (fun x y => do
      let (a,_) ← huge objects x
      let (c,_) ← huge objects y
      Bool.Insts.CoreCmpOrd.cmp a c) atoms.val (fun x y => x.section == 1#u32 && y.section == 0#u32) := by
    rw [val]
    unfold bald_par.sort.Order
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,first,second]
    refine ⟨⟨⟨⟨.eq,?_,by decide⟩,⟨.gt,?_,by decide⟩⟩,⟨.lt,?_,by decide⟩,⟨.eq,?_,by decide⟩⟩,by decide,by decide⟩ <;>
      exact (bind_ok _ _).trans ((bind_ok _ _).trans rfl)
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok order
  refine ⟨out,run,is.trans ?_⟩
  rw [val]
  simp [atom]

theorem last : ∃ out, zeros_last objects atoms = ok out ∧ out.val = [atom 1#u32,atom 0#u32] ∧ out.val.Perm atoms.val := by
  obtain ⟨out,run,is⟩ := sorted
  have whole : zeros_last objects atoms = ok out := by
    unfold zeros_last
    refine (Straight.pass (x := (⟨atoms,0⟩ : core.slice.iter.Iter _)) rfl _).trans ?_
    refine (Straight.pass (x := (true,(⟨atoms,1⟩ : core.slice.iter.Iter _))) (by forward [atoms,slice,first]) _).trans ?_
    exact run
  refine ⟨out,whole,is,MachoList.zeros_is (fun a m => ?_) whole⟩
  rw [show atoms.val = [atom 0#u32,atom 1#u32] from Slice.from_val _ _] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact ⟨zeros,by forward [objects,slice,atom,object,zeros,MachoSettleExample.code]⟩
  · exact ⟨MachoSettleExample.code,by forward [objects,slice,atom,object,zeros,MachoSettleExample.code]⟩

#print axioms last
end MachoListExample
