import UnwindCompressed
import UnwindFinish
import UnwindEncoding

/-! A table of two functions, for which the assumptions about compact unwind entries hold. The second has a personality function and an exception table. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write bald_macho_unwind_table
open UnwindMerge (Item Ordered Boundary)
open UnwindTable (entry)
open UnwindBytes (raw)
open MachoLink (Unwind)
open MachoLink.Tables (file readUnwind)
open MachoLink.Tables.Unwinding (load hasLsda)
namespace UnwindTableExample

def first : Item := ⟨16#u32,0x02001000#u32,none⟩
def second : Item := ⟨32#u32,0x54000000#u32,some 100#u32⟩
def ending : Item := ⟨64#u32,0#u32,none⟩
/-- The functions are at 16 and 32, and their code ends at 64. -/
def es : Slice Item := .from [first,second,ending] (by simp; scalar_tac)
def persons : Slice Std.U32 := .from [80#u32] (by simp; scalar_tac)
def rows : List Unwind := [⟨1016,0x02001000,none,none⟩,⟨1032,0x04000000,some 1080,some 1100⟩,⟨1064,0,none,none⟩]

theorem listed : es.val = [first,second,ending] := rfl
theorem flags : ∀ e ∈ es.val, e.lsda_off.isSome = hasLsda e.encoding.val := by rw [listed]; decide
theorem loaded : (es.val.map entry).mapM (load 1000 (persons.val.map (1000 + ·.val))) = .ok rows := rfl

/-- **A table of regular pages has both functions.** -/
theorem regular_ : ∃ out, regular es persons 96#u32 = ok (.Ok out) ∧ readUnwind 1000 (file (raw out.val)) = .ok ⟨rows,1096⟩ ∧
    ∃ z, regular_size 3#usize 1#usize 1#usize = ok (.Ok z) ∧ z.val = out.val.length := by
  obtain ⟨r,run,is⟩ := UnwindRegular.regular_written es persons 96#u32
  have good : UnwindRegular.Increasing 96 es.val ∧ UnwindRegular.size es.val.length (es.val.countP (·.lsda_off.isSome)) persons.val.length < 2^32 := by
    unfold UnwindRegular.Increasing; rw [listed]; decide
  rcases is with ⟨_,_,out,rfl,_⟩ | ⟨bad,_⟩
  · exact ⟨out,run,UnwindRegular.regular_reads run (by rw [listed]; simp) flags loaded,UnwindRegular.regular_sized run rfl rfl rfl⟩
  · exact absurd good bad

/-- Sorted, with the end last. -/
theorem sorted : Ordered es.val := by unfold Ordered; rw [listed]; decide

/-- **All stay, and each address keeps its entry.** -/
theorem compacted_ : ∃ n s, compact es 96#u32 = ok (n,s) ∧ (s.val.take n.val).Pairwise (fun a b => a.func_off.val < b.func_off.val) ∧
    UnwindFinish.governs (s.val.take n.val) 40 = some second := by
  obtain ⟨n,s,run,-,order,-,each_⟩ := UnwindFinish.compacted es 96#u32 sorted (by rw [listed]; decide)
  refine ⟨n,s,run,order,?_⟩
  have found : UnwindFinish.leads es.val 40 = some second := rfl
  rcases each_ 40 (by decide) with same | ⟨_,blank⟩
  · rw [same]; exact found
  · rw [found] at blank; exact absurd blank (by simp [UnwindFinish.Blank,second,Boundary])

/-- **A function counts at 32**, and not the end of the one before. -/
theorem winner_ : ((UnwindMerge.whole [⟨16#u32,0x02001000#u32,none⟩,⟨32#u32,0#u32,none⟩] [second,ending]).find? fun e => e.func_off.val = 32).filter (UnwindMerge.Kept 96#u32) = some second := by
  rw [UnwindMerge.winner _ _ (by unfold Ordered; decide) (by unfold Ordered; decide)]
  rfl

/-- **The linked encoding names its personality function and says that there is a table.** -/
theorem linked_ : ∃ r, linked 0x04000000#u32 1#u32 true = ok r ∧ load 1000 [1080] ⟨32,r.val,some 100⟩ = .ok ⟨1032,0x04000000,some 1080,some 1100⟩ := by
  obtain ⟨r,run,-,is⟩ := UnwindEncoding.linked_loads 0x04000000#u32 1#u32 (some 100) (by decide) 1000 32 [1080] (by decide)
  exact ⟨r,run,is.trans rfl⟩

theorem Folded_few {x86 : Bool} {l fs : List Item} (h : UnwindCompressed.Folded x86 l fs) : fs.length ≤ l.length ∧ fs.countP (·.lsda_off.isSome) ≤ fs.length :=
  ⟨by induction h <;> simp <;> omega,List.countP_le_length⟩

/-- **A table of compressed pages has both functions too**, and address 40 keeps its rules. -/
theorem compressed_ : ∃ out, compressed es persons 96#u32 false = ok (.Ok out) ∧ ∃ rows, readUnwind 1000 (file (raw out.val)) = .ok ⟨rows,1096⟩ := by
  obtain ⟨r,run,is⟩ := UnwindCompressed.compressed_written es persons 96#u32 false
  have good : UnwindRegular.Increasing 96 es.val := by unfold UnwindRegular.Increasing; rw [listed]; decide
  rcases is with ⟨out,rfl,_⟩ | ⟨_,bad | ⟨fs,common,ps,folded,divides,shared,big⟩⟩
  · obtain ⟨_,rows',-,read,-⟩ := UnwindCompressed.compressed_reads run (by rw [listed]; simp) flags loaded
    exact ⟨out,run,rows',read⟩
  · exact absurd good bad
  · exfalso
    obtain ⟨few,count_⟩ := Folded_few folded
    have few : fs.length ≤ 3 := few
    have bound := UnwindTable.bodies_bound divides
    have long := UnwindTable.table_length (common.map (·.val)) (persons.val.map (·.val)) (96#u32 : Std.U32).val (UnwindTable.cut fs ps)
    rw [UnwindTable.rows_cut divides,UnwindTable.lsdas_length,UnwindTable.cut_length,List.length_map,List.length_map] at long
    change (UnwindTable.made fs common ps persons.val 96#u32).length = 28+4*common.length+4*1+12*(ps.length+1)+8*fs.countP (·.lsda_off.isSome)+(UnwindTable.bodies fs ps).length at long
    have lsdas : fs.countP (·.lsda_off.isSome) ≤ fs.length := List.countP_le_length
    generalize fs.countP (·.lsda_off.isSome) = tables at long lsdas
    omega

#print axioms compressed_
#print axioms compacted_
#print axioms winner_
#print axioms linked_
#print axioms regular_
end UnwindTableExample
