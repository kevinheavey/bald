import BinnerEnds
import BinFills
import BinOrderKeys
import DeliverSteps
import LayoutKinds
import NamesApart
import PlacedClasses
import SerialRows
import ArrangeWitness

/-! The theorems about single inputs, sections and rows apply to the link of `ArrangeWitness`: two objects with `.text`, `.data` and `.bss`. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_placement (Placement)
open ArrangeWitness (text data zeros all last laid means all_loaded meant item)
open StoreInput StoreLink
namespace StoreExample
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ## The table of sections -/

def start : OutSecs := ⟨false,.from [] (by simp),[],⟨[]⟩⟩
theorem starts : Start start := ⟨rfl,rfl,rfl⟩
theorem table : OutputLookup.Table start := (start_stands (r := StoreGnu.gnu) starts).table

/-- The first input of a link gets a section. -/
theorem example_next : ∃ i mid j s q s', StoreGnu.gnu.get start (item text 6#u64 1#u32 1#u64) = ok (i,mid) ∧ OutputSectionId.index i = ok j ∧
    mid.secs.val[j.val]? = some s ∧ store s (item text 6#u64 1#u32 1#u64).stored 62#u16 false false = ok (q,s') :=
  next_exact StoreGnu.gnu_rule (start_stands starts) (by decide) _ ⟨by decide,by decide,.inl (by decide)⟩

/-- `.text`, then `.data`. -/
def two : List OutputLookup.Input := [⟨text,6#u64,1#u32,by decide⟩,⟨data,3#u64,1#u32,by decide⟩]

theorem binned : ∃ is last, OutputLookup.Binned true start two is last := by
  have keep {out : OutSecs} (t : OutputLookup.Table out) : OutputLookup.Keeps true out out := ⟨rfl,rfl,rfl,rfl,t.plain⟩
  obtain ⟨i,mid,run,t,-,-,size⟩ := OutputLookup.step true start ⟨text,6#u64,1#u32,by decide⟩ table (by decide)
  obtain ⟨j,end_,run',t'⟩ := OutputLookup.binned_total true mid ⟨data,3#u64,1#u32,by decide⟩ t (by have : start.secs.val.length = 0 := rfl; omega)
  exact ⟨_,_,.cons run (keep t) (.cons run' (keep t') (.nil _))⟩

/-- They get two sections, in this order. -/
theorem example_order : ∃ is last, OutputLookup.Binned true start two is last ∧ (OutputLookup.keys true last).map Prod.fst = [text,data] ∧
    ∀ (i j : Nat) (a c : OutputSectionId), is[i]? = some a → is[j]? = some c → a.val = c.val → i = j := by
  obtain ⟨is,last,b⟩ := binned
  refine ⟨is,last,b,?_,fun i j a c => OutputLookup.names_apart true b table (by decide) (by decide) i j a c⟩
  rw [(OutputLookup.order_exact true b rfl rfl (by decide)).1]
  decide +kernel

/-! ## One output section -/

/-- An input of 3 bytes goes behind the 5 bytes of a section, aligned to 4. -/
theorem example_filled : ∃ o t, SectionAppend.Filled {last.secs.val[0]'(by decide) with size := 5#u64} [⟨1#u32,4#u64,3#u64⟩] [o] t ∧ o.val % 4 = 0 ∧ o.val + 3 ≤ t.size.val := by
  have power : AlignUp.Power 4#u64 := ⟨2,by decide,rfl⟩
  obtain ⟨r,t,run,value⟩ := SectionAppend.append_exact {last.secs.val[0]'(by decide) with size := 5#u64} 1#u32 4#u64 3#u64 power
  rw [ite_eq_left (by decide)] at value
  obtain ⟨o,rfl,-⟩ := value
  have f := SectionAppend.Filled.next (x := ⟨1#u32,4#u64,3#u64⟩) run .none
  have both := (SectionAppend.filled_apart f (by simpa using power)).1 _ List.mem_cons_self
  exact ⟨o,t,f,both⟩

theorem at_text : last.secs.val[0]? = some (last.secs.val[0]'(by decide)) := rfl

/-- `.text` is as large as its parts need. -/
theorem example_fills : PackedSums.Fills 2 1 ((all.filter (·.2.1 == 0)).map meant) 0 := by
  have h := laid.holds 0 _ at_text
  exact BinFills.fills h (by decide +kernel) (fun a ma => means a (List.mem_filter.mp ma).1 (all_loaded a (List.mem_filter.mp ma).1)) (.refl _) (by decide +kernel)

/-- No input is in two sections. -/
theorem example_once : ([0,1,2].flatMap fun k => all.filter (·.2.1 == k)).Subperm all := BinFills.once all (by decide)

/-- The keys of the sections, which the order of sections goes by, are distinct. -/
theorem example_bins : OrderInputs.Bins (last.secs.val.map BinRows.orderKey) (last.secs.val.map (·.align.val)) := BinRows.orderBins laid

/-! ## Rows -/

/-- A file with one input and a table of one row. -/
theorem example_serial : ∃ i o last rows, SerialRows.Files StoreGnu.gnu start [[(0#usize,some (item text 6#u64 1#u32 1#u64,i,o))]] last [rows] ∧
    Laid StoreGnu.gnu last [(item text 6#u64 1#u32 1#u64,i.val,o.val)] ∧ ∃ p, rows.val[0]? = some p ∧ SerialRows.Says p i o := by
  have fit : StoreGnu.gnu.Fit (item text 6#u64 1#u32 1#u64) := ⟨by decide,by decide,.inl (by decide)⟩
  obtain ⟨ps,last,f⟩ := BinnerEnds.serial_ends StoreGnu.gnu_rule starts (xs := [item text 6#u64 1#u32 1#u64]) (by decide) (by simpa using fit) (by decide) (by simp) (by decide)
  cases f with
  | @cons _ mid _ _ _ i j o s s' ps run isJ at_ put rest =>
    cases rest
    let rows : Slice Placement := .from [⟨0#u32,0#u64⟩] (by simp; scalar_tac)
    obtain ⟨_,-,wrote,-⟩ := SerialRows.write_exact rows 0#usize i o (by simp [rows])
    have files := SerialRows.Files.cons (.place run isJ at_ put wrote (.nil _ _)) (.nil _)
    obtain ⟨laid,rows_⟩ := SerialRows.serial_exact StoreGnu.gnu_rule files starts (by simp) (by simp [SerialRows.stored]) (by simpa [SerialRows.stored] using fit)
    obtain ⟨rows',p',is,at',told⟩ := rows_ 0 _ rfl 0#usize _ i o List.mem_cons_self
    cases is
    exact ⟨i,o,_,_,files,laid,p',at',told⟩

/-- The row of the first `.text` stays as the binner wrote it. -/
theorem example_kept : TableRows.Row ArrangeWitness.sections ArrangeWitness.match_ (ArrangeWitness.part 0) 0 0 :=
  SerialRows.row_kept (file := 0) (sec := 1) (p := ⟨4294967295#u32,0#u64⟩) (i := 0#u32) (o := 0#u64) ⟨by decide,rfl⟩ (by decide) ArrangeWitness.ids.1 rfl rfl rfl

/-! ## What later steps add -/

/-- A COMMON symbol of 8 bytes goes behind the byte of `.bss`, which keeps its place. -/
theorem example_common : 16 = (RunPacking.pack 0 ((BinDelivers.pieces meant (ArrangeWitness.mine 2) ([] ++ [.part (ArrangeWitness.part 5)])).map Prod.snd)).2 ∧
    ∀ e ∈ BaldStage.slotted (BinDelivers.pieces meant (ArrangeWitness.mine 2) []), e ∈ BaldStage.slotted (BinDelivers.pieces meant (ArrangeWitness.mine 2) [] ++ [BaldStage.cargo (ArrangeWitness.part 5)]) := by
  refine ⟨DeliverSteps.room_appended meant _ [] _ (size := 1) (by rw [ArrangeWitness.before_]; decide) ?_,DeliverSteps.places_appended _ _⟩
  simp only [List.map_cons,List.map_nil,BinDelivers.Tail.cargo,ArrangeWitness.cargo_ ArrangeWitness.p5]
  decide

/-! ## Constructors -/

/-- `.init_array.5` and `.init_array` of one file. -/
def array (index : Nat) (name_ : String) : SystemLink.Stages.Piece :=
  {file := 0,index,named := true,«name» := name_,size := 8,align := 8,code := false,writes := true,zero := false,thread := false,note := false,room := 0,offset := 8 * (index-1)}
def entry (p : SystemLink.Stages.Piece) : ConstructorOrder.Entry := ⟨if p.index = 1 then some 5 else none,LinkReserved.ascii p.name,(p.file,p.index)⟩

private theorem number_of {called digits : String} {n : Nat} (cut : (called.dropPrefix? ".init_array.").map (·.toString) = some digits) (is : digits.toNat? = some n) :
    SystemLink.priority called = min n 65536 := by
  cases h : called.dropPrefix? ".init_array." with
  | none => rw [h] at cut; contradiction
  | some t =>
    rw [h,Option.map_some,Option.some.injEq] at cut
    simp only [SystemLink.priority,h,Option.bind_some,cut,is]
    rfl

theorem numbered : SystemLink.priority ".init_array.5" = 5 := by
  refine number_of (digits := "5") (n := 5) (by decide +kernel) ?_
  have number : "5".isNat = true := by
    simp only [String.isNat_iff]
    exact ⟨by simp,by simp,fun h => absurd h.length_le (by simp),by simp,by simp⟩
  rw [String.toNat?_eq_some_ofDigitChars number]
  decide +kernel

theorem example_arrays : [array 1 ".init_array.5",array 2 ".init_array"].Pairwise fun p q => p.size ≠ 0 → q.size ≠ 0 → SystemLink.Stages.LayoutRooms.sooner q p = false := by
  refine LayoutContents.in_order (e := entry) ⟨?_,?_,?_,?_⟩ ?_
  · have one : SystemLink.priority ".init_array.5" = 5 := numbered
    have two : SystemLink.priority ".init_array" = 65536 := by decide +kernel
    simp [entry,array,ConstructorOrder.rank,one,two]
  · simp [ConstructorOrder.Small,entry,array]
  · simp [entry,array]
  · simp [entry,array,SystemLink.Stages.LayoutRooms.ordered,ConstructorOrder.earlier]
  · simp [entry,array,ConstructorOrder.Below,ConstructorOrder.rank]

/-! ## Classes -/

/-- No section of this file is merged. -/
def merges : core.ops.function.Fn Unit bald_layout_bin_chunks.FileMergeId bald_layout_merge_types.MergeMapId := ⟨⟨⟨fun _ _ => ok 0#u32⟩,fun _ _ => ok (0#u32,())⟩,fun _ _ => ok 0#u32⟩

def starts_ : Slice (OutputSectionId × Std.U64) := .from [(1#u32,8#u64)] (by simp; scalar_tac)

/-- The second section of a run is one byte behind the first. The run is at offset 8 of `.data`. -/
theorem example_class : ∃ new, runs.place_class merges ⟨5#u32,1#u32,0#u32⟩ starts_ () = ok new ∧ (PlacedClasses.read new).offset.val = 9 := by
  have is : bald_layout_bin_chunks.PackedClass.get ⟨5#u32,1#u32,0#u32⟩ = ok (.Normal 0#u32 1#u64) := by
    obtain ⟨old,sub,sub',ov⟩ := Straight.minus32 5#u32 5#u32 (by decide)
    obtain rfl : old = 0#u32 := UScalar.eq_of_val_eq (ov.trans (by decide))
    unfold bald_layout_bin_chunks.PackedClass.get
    split <;> try (rename_i e; exact absurd e (by decide))
    simp only [bald_layout_bin_chunks.PackedClass.NORMAL,bald_layout_bin_chunks.ChunkId.from_u32,sub,sub',bind_ok,lift]
    simp only [Straight.shl (core.convert.num.FromU64U32.from 0#u32) 32#i32 (by decide),Straight.shlU64 (core.convert.num.FromU64U32.from 0#u32) 32#i32 (by decide),bind_ok]
    refine congrArg (fun x => ok (bald_layout_bin_chunks.SecClass.Normal 0#u32 x)) (UScalar.eq_of_val_eq ?_)
    decide +kernel
  obtain ⟨new,run,i,start,at_,-,offset⟩ := PlacedClasses.class_placed (merges := merges) (starts := starts_) (merge := ()) is ⟨1#u32,8#u64,rfl,by decide⟩
  cases at_
  exact ⟨new,run,offset⟩

#print axioms example_next
#print axioms example_order
#print axioms example_filled
#print axioms example_fills
#print axioms example_once
#print axioms example_bins
#print axioms example_serial
#print axioms example_kept
#print axioms example_common
#print axioms example_arrays
#print axioms example_class
end StoreExample
