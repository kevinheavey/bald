import SortedRows
import LinkedRows
import PlacedWitness

/-! Inputs that a sort puts in another order: the two `.text` of `ArrangeWitness`, and two records with SHF_LINK_ORDER. -/
open Aeneas Aeneas.Std Result
open BaldStage LinkReference LinkObjects
open ArrangeWitness (all meant part)
open StoredOffsets (Id)
open StoredRows (Table offset)
namespace SortedExample

/-- The functions of other crates don't matter here. -/
inductive World : Type
instance : bald_layout_bin_order.Foreign World := by constructor <;> first | exact Unit | (intros; exact default)

/-- Two rows of 8 bytes, or of one. -/
theorem assigned (z a : Std.U64) (power : AlignUp.Power a) (fits : RunPacking.Fits 0 [⟨a.val,z.val⟩,⟨a.val,z.val⟩]) (s : Slice OffsetAssign.Row) (is : s.val = [(z,a),(z,a)]) :
    ∃ size new x y, bald_layout_bin_serial.bald_arithmetic.offsets.assign s = ok (.Ok size,new) ∧ new.val = [x,y] ∧
      ([x.1.val,y.1.val],size.val) = RunPacking.pack 0 [⟨a.val,z.val⟩,⟨a.val,z.val⟩] := by
  obtain ⟨r,new,run,done_⟩ := OffsetAssign.assign_exact s
  rw [is] at done_
  obtain ⟨size,rfl,packed,-⟩ := done_.fits (by simpa using power) fits
  have long : new.val.length = 2 := by have := congrArg (·.1.length) packed; simpa [RunPacking.pack_length] using this
  obtain ⟨x,y,e⟩ := List.length_eq_two.mp long
  exact ⟨size,new,x,y,run,e,by rw [e] at packed; exact packed⟩

/-! ## Two inputs change places -/

def old : bald_layout_bin_order.bald_layout_merge_types.OutputSection (σ := World) :=
  ⟨ArrangeWitness.text,6#u64,1#u32,none,1#u64,2#u64,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

abbrev row (n : Std.U64) := ArrangeWitness.row 4294967295#u32 n
def slot (n : Std.U64) : bald_layout_bin_order.bald_layout_placement.Placement := ⟨4294967295#u32,n⟩
def rows (first second : Std.U64) : Table := .from [.from [slot 0#u64,slot first] (by simp; scalar_tac),.from [slot 0#u64,slot second] (by simp; scalar_tac)] (by simp; scalar_tac)

/-- The first section of either file. -/
def owner (a : StoreInput.Place) : Id := if a.2.2 = 0 then ⟨0#u32,1#u32⟩ else ⟨1#u32,1#u32⟩

/-- The `.text` of the second file, then that of the first. -/
def swapped : List StoreInput.Place := [all[3],all[0]]

/-- The layout with these rows. -/
def sections : Sections := {ArrangeWitness.sections with placements := fun file sec => if sec = 1 then (if file = 0 then some (row 1#u64) else some (row 0#u64)) else none}

theorem placed : LaidOut.Placed (σ := World) (fun _ => ok (1#u64,1#u64)) (rows 0#u64 1#u64) (rows 1#u64 0#u64) old old (swapped.map owner) := by
  let s : Slice OffsetAssign.Row := .from [(1#u64,1#u64),(1#u64,1#u64)] (by simp; scalar_tac)
  obtain ⟨size,new,x,y,run,is,packed⟩ := assigned 1#u64 1#u64 ⟨0,by decide,rfl⟩ (by simp [RunPacking.Fits,RunPacking.up]) s rfl
  have packed : ([x.1.val,y.1.val],size.val) = ([0,1],2) := packed.trans (by decide)
  simp only [Prod.mk.injEq,List.cons.injEq,and_true] at packed
  obtain ⟨⟨hx,hy⟩,hs⟩ := packed
  refine ⟨s,new,size,by simp [swapped,s,bald_par.each],run,by rw [show size = 2#u64 from UScalar.eq_of_val_eq hs]; rfl,fun _ n i z a b => ?_,fun i no => ?_⟩
  · rw [is] at b
    rcases n with _ | _ | n
    · cases a; cases b; exact congrArg some (UScalar.eq_of_val_eq hx.symm)
    · cases a; cases b; exact congrArg some (UScalar.eq_of_val_eq hy.symm)
    · simp at b
  · -- No other row changes.
    obtain ⟨file,sec⟩ := i
    change Std.U32 at file sec
    have a : ¬(file = 1#u32 ∧ sec = 1#u32) := fun ⟨f,g⟩ => no (by rw [f,g]; exact List.mem_cons_self)
    have b : ¬(file = 0#u32 ∧ sec = 1#u32) := fun ⟨f,g⟩ => no (by rw [f,g]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    rw [UScalar.eq_equiv,UScalar.eq_equiv] at a b
    replace a : ¬(file.val = 1 ∧ sec.val = 1) := a
    replace b : ¬(file.val = 0 ∧ sec.val = 1) := b
    show ((((rows 1#u64 0#u64).val[file.val]?).bind (·.val[sec.val]?)).map (·.offset)) = ((((rows 0#u64 1#u64).val[file.val]?).bind (·.val[sec.val]?)).map (·.offset))
    rcases hf : file.val with _ | _ | f <;> rcases hs : sec.val with _ | _ | g
    all_goals first | rfl | omega

/-- **After the sort each input has the row that packing gives it.** -/
theorem example_sorted : ∃ slots, TableRows.slots meant swapped = slots ∧ ∀ e ∈ swapped.zip slots, TableRows.Row sections ArrangeWitness.match_ (meant e.1) 0 e.2 := by
  refine ⟨_,rfl,SortedRows.rows_sorted (σ := World) placed (fun a ma => ?_) fun a ma x there => ?_⟩
  · refine ⟨(1#u64,1#u64),rfl,?_⟩
    rcases List.mem_cons.mp ma with rfl | ma
    · exact (congrArg Prod.snd (ArrangeWitness.cargo_ ArrangeWitness.p3)).symm
    · cases List.mem_singleton.mp ma
      exact (congrArg Prod.snd (ArrangeWitness.cargo_ ArrangeWitness.p0)).symm
  · obtain ⟨i0,-,-,i3,-⟩ := ArrangeWitness.ids
    rcases List.mem_cons.mp ma with rfl | ma
    · obtain rfl : 0#u64 = x := Option.some.inj ((show some 0#u64 = _ from rfl).trans there)
      exact ⟨1,1,row 0#u64,by decide,i3,rfl,by decide,rfl⟩
    · cases List.mem_singleton.mp ma
      obtain rfl : 1#u64 = x := Option.some.inj ((show some 1#u64 = _ from rfl).trans there)
      exact ⟨0,1,row 1#u64,by decide,i0,rfl,by decide,rfl⟩

/-! ## Two records -/

/-- A record of 8 bytes that describes a section. -/
noncomputable def record (id described : Nat) : Part := {part 0 with size := 8, block := {(part 0).block with id, linkOrder := some described}}
def plan : Plan := ⟨[],[],[],[],fun id => (0,if id = 101 then 8 else 0)⟩
def key (described : Nat) : Nat × Nat := (5,if described = 1 then 4 else 0)

def inputs (p : Part) : Id := ⟨0#u32,if p.block.id = 101 then 1#u32 else 2#u32⟩
def one : bald_layout_bin_order.Linked := ⟨true,5#u64,4#u64,⟨0#u32,1#u32⟩,0#u32⟩
def two : bald_layout_bin_order.Linked := ⟨true,5#u64,0#u64,⟨0#u32,2#u32⟩,0#u32⟩

/-- **The record that describes the earlier section comes first**, and they are packed. -/
theorem example_records : ∃ (t : Target) (lines : List LinkedOrder.Row), t.job.parts = [record 101 1,record 102 2] ∧ LinkedOrder.Packed plan t key 0 lines := by
  obtain ⟨t,-⟩ := ArrangeWitness.known
  let t : Target := {t with job := {t.job with parts := [record 101 1,record 102 2]}}
  have cut : (plan.cut t).parts = [record 101 1,record 102 2] := rfl
  have given : LinkedRows.Rows plan t key 0 false inputs (fun _ => 8) [one,two] := by
    refine ⟨?_,?_⟩
    · rw [cut]
      intro p mp _ _ o eo
      rcases List.mem_cons.mp mp with rfl | mp
      · cases eo; exact ⟨one,by simp,rfl,by decide,rfl⟩
      · cases List.mem_singleton.mp mp
        cases eo; exact ⟨two,by simp,rfl,by decide,rfl⟩
    · rw [cut]
      intro p mp _ _ _
      rcases List.mem_cons.mp mp with rfl | mp
      · exact Nat.le_refl _
      · cases List.mem_singleton.mp mp; exact Nat.le_refl _
  let rows : Slice bald_layout_bin_order.Linked := .from [one,two] (by simp; scalar_tac)
  obtain ⟨out,sort,same,order⟩ := LinkedSort.sort_exact .alone rows
  have first : out.val = [two,one] := by
    have : out.val.Perm [two,one] := same.trans (List.Perm.swap _ _ _)
    refine this.eq_of_pairwise (le := fun x y => LinkedSort.key x ≤ LinkedSort.key y) (fun a b ma mb le ge => ?_) order (by simp; decide)
    have ma := this.subset ma
    simp at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> first | rfl | (exfalso; revert le ge; decide)
  let geometry : Slice OffsetAssign.Row := .from [(8#u64,8#u64),(8#u64,8#u64)] (by simp; scalar_tac)
  obtain ⟨size,new,x,y,run,is,packed⟩ := assigned 8#u64 8#u64 ⟨3,by decide,rfl⟩ (by simp [RunPacking.Fits,RunPacking.up]) geometry rfl
  have packed : ([x.1.val,y.1.val],size.val) = ([0,8],16) := packed.trans (by decide)
  simp only [Prod.mk.injEq,List.cons.injEq,and_true] at packed
  obtain ⟨⟨hx,hy⟩,-⟩ := packed
  refine ⟨t,_,rfl,LinkedRows.rows_packed (offset := fun i => some (if (show Std.U32 from i.section) = 1#u32 then 8#u64 else 0#u64)) given sort (geometry := geometry) (by rw [first]; rfl) (fun i r z a b => ?_) run (fun i r z a b => ?_) fun p mp _ => ?_⟩
  · rcases i with _ | _ | i
    · cases b; rfl
    · cases b; rfl
    · simp [geometry] at b
  · rw [first] at a
    rw [is] at b
    rcases i with _ | _ | i
    · cases a; cases b; exact congrArg some (UScalar.eq_of_val_eq hx.symm)
    · cases a; cases b; exact congrArg some (UScalar.eq_of_val_eq hy.symm)
    · simp at b
  · rw [cut] at mp
    rcases List.mem_cons.mp mp with rfl | mp
    · rfl
    · cases List.mem_singleton.mp mp; rfl

#print axioms example_sorted
#print axioms example_records
end SortedExample
