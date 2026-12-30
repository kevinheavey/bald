import Evaluate
import FrameCies
import FrameCursor
import FrameFill
import FrameLive
import FrameRelocated
import FrameRuns
import FrameShared
import FrameSpans

/-! A section with a header, a description of 24 bytes and one of 28, for the theorems about runs of records, their relocations and the addresses that they cover. -/
open Aeneas Aeneas.Std Result bald_eh_frame_runs
namespace FrameRunsExample

/-- Records whose places are in a list. -/
def inst : Records (Slice (Std.U64 × Std.U64)) := ⟨fun s => ok (Slice.len s),Slice.index_usize⟩
def places : List (Std.U64 × Std.U64) := [(0#u64,24#u64),(24#u64,24#u64),(48#u64,28#u64)]
def records : Slice (Std.U64 × Std.U64) := .from places (by simp [places]; scalar_tac)

theorem lists : FrameRuns.Lists inst records places :=
  ⟨⟨_,rfl,by simp [records]⟩,fun i p h => by simp [inst,Slice.index_usize,records,h]⟩

/-- A thread that takes two records gets the first 48 bytes. -/
theorem run_example : ∃ r, run inst records 0#usize 2#usize = ok r ∧ r.last.val = 2 ∧ r.start = 0#u64 ∧ r.end.val = 48 := by
  obtain ⟨r,go,last,⟨p,one,start⟩,⟨q,two,stop⟩,_⟩ := FrameRuns.run_exact lists 80 (by decide) 0#usize 2#usize (by decide) (by decide)
  have last : r.last.val = 2 := last
  rw [last] at two
  cases Option.some.inj one
  cases Option.some.inj two
  exact ⟨r,go,last,start,stop⟩

/-- It fills each record with its number. -/
def bytes (i : Nat) : List Std.U8 := List.replicate (if i = 2 then 28 else 24) (if i = 0 then 1#u8 else if i = 1 then 2#u8 else 3#u8)
def render : Render Nat Empty where
  render w i out := ok (.Ok (),w+1,if fits : (bytes i.val).length = out.val.length then .from (bytes i.val) (by rw [fits]; exact out.property) else out)
  clear out := ok (.from (List.replicate out.val.length 0#u8) (by simp))

theorem writes : FrameFill.Writes render (fun i w => w = i) places bytes 2 (fun _ => False) where
  render i w p s lt is inv len := by
    have fits : (bytes i.val).length = s.val.length := by
      rw [len]
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h <;> rw [h] at is ⊢ <;> cases Option.some.inj is <;> rfl
    refine ⟨.Ok (),w+1,.from (bytes i.val) (by rw [fits]; exact s.property),by simp only [render,dite_eq_left fits],by simpa using fits,fun e => e.elim,fun _ => ⟨by simp,by rw [inv]⟩⟩
  clear s := ⟨_,rfl,by simp⟩

theorem fill_example : ∃ r w' out', fill true inst render records 0 0#usize 2#usize 0#usize (.from (List.replicate 48 9#u8) (by simp; scalar_tac)) = ok (r,w',out') ∧ r = .Ok () ∧ w' = 2 ∧
    (out'.val.drop 24).take 24 = bytes 1 := by
  obtain ⟨r,w',out',go,size,fine,_,good⟩ := FrameFill.fill_exact lists 80 (by decide) true 0#usize 2#usize 0#usize 0 (.from (List.replicate 48 9#u8) (by simp; scalar_tac)) writes (by decide) (by decide)
    (fun _ _ _ => Nat.zero_le _) (by simp; scalar_tac) (fun i p lt is => by
      have : i = 0 ∨ i = 1 := by change i < 2 at lt; omega
      rcases this with rfl | rfl <;> cases Option.some.inj is <;> simp) rfl
  have yes : r = .Ok () := fine.resolve_right fun ⟨_,_,no⟩ => no
  obtain ⟨inv,left⟩ := good yes
  refine ⟨r,w',out',go,yes,inv,List.ext_getElem? fun j => ?_⟩
  by_cases lt : j < 24
  · rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
    have := left.record 1 _ j (by decide) (by decide) rfl lt
    simpa using this
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),List.getElem?_eq_none (by change 24 ≤ j; omega)]

#print axioms run_example
#print axioms fill_example

/-- Rows of relocations whose offsets are in a list: one in the first description, and two in the second. -/
def rows_ : relocs.Offsets (Slice Std.U64) := ⟨fun s => ok (Slice.len s),Slice.index_usize⟩
def offsets : List Std.U64 := [32#u64,56#u64,68#u64]
def rows : Slice Std.U64 := .from offsets (by simp [offsets]; scalar_tac)
theorem rows_lists : FrameRelocs.Lists rows_ rows offsets := ⟨⟨_,rfl,by simp [rows]⟩,fun i p h => by simp [rows_,Slice.index_usize,rows,h]⟩
theorem sorted : offsets.Pairwise (·.val ≤ ·.val) := by decide

theorem of_header : relocs.inside rows_ rows 0#usize 0#usize 24#usize = ok 0#usize := by
  obtain ⟨n,go,low,high,all,stop⟩ := FrameRelocs.inside_exact rows_lists 0#usize 0#usize 24#usize (by decide) (by decide)
  have : ¬0 < n.val := fun h => absurd (all 0 _ (by decide) h rfl).2 (by decide)
  obtain rfl : n = 0#usize := UScalar.eq_of_val_eq (by change n.val = 0; omega)
  exact go
theorem of_first : relocs.inside rows_ rows 0#usize 24#usize 48#usize = ok 1#usize := by
  obtain ⟨n,go,low,high,all,stop⟩ := FrameRelocs.inside_exact rows_lists 0#usize 24#usize 48#usize (by decide) (by decide)
  have : ¬1 < n.val := fun h => absurd (all 1 _ (by decide) h rfl).2 (by decide)
  have : n.val ≠ 0 := fun h => stop 32#u64 (by rw [h]; rfl) (by decide)
  obtain rfl : n = 1#usize := UScalar.eq_of_val_eq (by change n.val = 1; omega)
  exact go
theorem of_second : relocs.inside rows_ rows 1#usize 48#usize 76#usize = ok 3#usize := by
  obtain ⟨n,go,low,high,all,stop⟩ := FrameRelocs.inside_exact rows_lists 1#usize 48#usize 76#usize (by decide) (by decide)
  have : n.val ≠ 1 := fun h => stop 56#u64 (by rw [h]; rfl) (by decide)
  have : n.val ≠ 2 := fun h => stop 68#u64 (by rw [h]; rfl) (by decide)
  change 1 ≤ n.val at low
  change n.val ≤ 3 at high
  obtain rfl : n = 3#usize := UScalar.eq_of_val_eq (by change n.val = 3; omega)
  exact go

/-- The walk over all three records. -/
def shares : List FrameRelocs.Share := [⟨0,24,0,0⟩,⟨24,48,0,1⟩,⟨48,76,1,3⟩]
theorem walk : FrameRelocs.Walk rows_ rows 0#usize 0#usize shares 76#usize 3#usize :=
  .step (stop := 24#usize) (next := 0#usize) (by decide) of_header (.step (stop := 48#usize) (next := 1#usize) (by decide) of_first
    (.step (stop := 76#usize) (next := 3#usize) (by decide) of_second (.stop _ _)))

/-- No row is left, so each of the three has exactly the rows inside it. -/
theorem shares_example : relocs.ordered_after rows_ rows 3#usize 76#usize = ok true ∧ ∀ s ∈ shares, ∀ k x, offsets[k]? = some x → (s.first ≤ k ∧ k < s.next ↔ s.start ≤ x.val ∧ x.val < s.stop) := by
  have passes := FrameRelocs.in_order_passes rows_lists sorted walk (by decide) (fun _ _ _ _ => Nat.zero_le _)
  exact ⟨passes,FrameRelocs.shares_exact rows_lists walk passes⟩

/-- The rows of the last description are found, after any other record. -/
theorem take_example : ∃ first next c', relocs.Cursor.take rows_ ⟨0#usize,none⟩ rows 48#u64 76#u64 = ok ((first,next),c') ∧ first.val = 1 ∧ next.val = 3 := by
  obtain ⟨first,next,c',go,_,order,high,all⟩ := FrameCursor.take_exact rows_lists sorted ⟨0#usize,none⟩ (fun _ h => by cases h) 48#u64 76#u64 (by decide)
  have a := all 0 _ rfl
  have b := all 1 _ rfl
  have c := all 2 _ rfl
  change next.val ≤ 3 at high
  have a : ¬(first.val ≤ 0 ∧ 0 < next.val) := fun h => absurd (a.mp h) (by decide)
  have b := b.mpr (by decide)
  have c := c.mpr (by decide)
  exact ⟨first,next,c',go,by omega,by omega⟩

#print axioms shares_example
#print axioms take_example

/-- The headers of two files. The second is the last that was met. -/
theorem near_example : ∃ next, cies.Near.add core.marker.CopyU8 ⟨some (0#u32,5#u8),some (0#u32,5#u8)⟩ 80#u32 7#u8 = ok next ∧ next.first = some (0#u32,5#u8) ∧ next.last = some (80#u32,7#u8) := by
  obtain ⟨next,go,first,last⟩ := FrameCies.add_knows core.marker.CopyU8 (near := ⟨some (0#u32,5#u8),some (0#u32,5#u8)⟩) (met := [(0#u32,5#u8)]) ⟨rfl,rfl⟩ 80#u32 7#u8
  exact ⟨next,go,first,last⟩

def owners_ : cies.Owned (Slice (Option Std.U32)) := ⟨fun s => ok (Slice.len s),Slice.index_usize⟩
/-- Two headers and a description of the second. -/
def owners : List (Option Std.U32) := [none,none,some 1#u32]
theorem owners_lists : FrameCies.Lists owners_ (.from owners (by simp [owners]; scalar_tac)) owners := ⟨⟨_,rfl,by simp⟩,fun i p h => by simp [owners_,Slice.index_usize,h]⟩

/-- Only the second header stays, as the first of the output. -/
theorem owner_example : ∃ out, cies.renumber owners_ (.from owners (by simp [owners]; scalar_tac)) (.from [0xffffffff#u32,0xffffffff#u32] (by simp; scalar_tac)) = ok out ∧
    ∃ x k, out.val[1]? = some x ∧ (["first","second"] : List String)[1]? = some k ∧ (FrameCies.survivors (FrameCies.named owners) 0 ["first","second"])[x.val]? = some k := by
  obtain ⟨out,go,_,all⟩ := FrameCies.keeps_owner owners_lists (.from [0xffffffff#u32,0xffffffff#u32] (by simp; scalar_tac)) (by simp) (by simp) (by simp [owners]) ["first","second"] (by simp)
  exact ⟨out,go,all 1#u32 (by simp [owners])⟩

#print axioms near_example
#print axioms owner_example

/-- Symbol 1 is the section of a kept function and symbol 2 that of a dropped one. Symbol 3 is global and its function is kept. -/
def here (s : Std.U32) : Option Bool := if s = 1#u32 then some false else if s = 2#u32 then some true else none
def there (s : Std.U32) : Option Bool := if s = 3#u32 then some false else none
def targets : live.Targets Unit := ⟨fun _ s => ok (here s),fun _ s => ok (there s),fun _ _ => ok false⟩

theorem live_example : FrameLive.answers targets () 3#usize false none [1#u32,2#u32,3#u32] = ok [true,false,true] :=
  FrameLive.answers_exact (here := here) (there := there) (fixed := fun _ => false) (fun _ => ⟨rfl,rfl,rfl⟩) 3#usize false [1#u32,2#u32,3#u32] none trivial

#print axioms live_example

/-- The records as the collector places them. -/
def placed : bald_eh_frame_collect.Placed := ⟨.from [⟨⟨0#u32,2#u32⟩,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨⟨0#u32,2#u32⟩,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] (by simp; scalar_tac),48#u64,1#usize,.new _⟩

/-- Threads can share the section that they make. -/
theorem accepted_example : ∃ records : Slice (Std.U64 × Std.U64), records.val = [(0#u64,24#u64),(24#u64,24#u64)] ∧ in_order inst records 48#u64 = ok true := by
  let length : bald_eh_frame_collect.bald_layout_script_types.Frag → Std.U64 := fun f => core.convert.num.FromU64U32.from f.len
  have all : FrameShared.spans length placed.frags.val = [(0#u64,24#u64),(24#u64,24#u64)] := by
    simp only [FrameShared.spans,placed,alloc.vec.Vec.from_val,List.map_cons,List.map_nil]; rfl
  have kept : FrameCollect.Kept placed := by
    refine ⟨by simp only [placed,alloc.vec.Vec.from_val]; exact ⟨rfl,rfl,rfl⟩,fun i f cie enc h kind => ?_,by simp [placed]⟩
    simp only [placed,alloc.vec.Vec.from_val] at h ⊢
    match i with
    | 0 => cases Option.some.inj h; cases kind
    | 1 => cases Option.some.inj h; cases kind; exact ⟨by decide,_,rfl,_,rfl⟩
    | n+2 => simp at h
  let records : Slice (Std.U64 × Std.U64) := .from [(0#u64,24#u64),(24#u64,24#u64)] (by simp; scalar_tac)
  exact ⟨records,Slice.from_val ..,(FrameShared.accepted (inst := inst) (records := records) kept length (fun _ => by simp [length]) (by
    rw [all]; exact ⟨⟨_,rfl,by simp [records]⟩,fun i p h => by simp [inst,Slice.index_usize,records,h]⟩)).1⟩

/-- A run that starts with the first function: 16 bytes at offset 0 of a symbol. -/
def zero : spans.Starts := ⟨0#i64,0#i64,0#i64,true,0#usize⟩
run_def a1 : spans.Starts.follow zero 0#i64
run_def a2 : spans.Starts.extent a1.2 (some 16#u64)
/-- The second has 32 bytes and follows it. -/
run_def b1 : spans.Starts.follow a2.2 16#i64
run_def b2 : spans.Starts.extent b1.2 (some 32#u64)

theorem counted : FrameSpans.Counted [(0,16),(16,32)] b2.2 ∧ b2.2.first = 0#i64 := by
  obtain ⟨s,new,known,_⟩ := FrameSpans.starts 0#i64 true
  obtain rfl : zero = s := Result.ok_injective new
  obtain ⟨_,is,one,first,_⟩ := FrameSpans.counts known 0#i64 (some 16#u64) (by simp; scalar_tac) (fun _ => rfl) (s1 := a1.2) a1_run (s2 := a2.2) a2_run
  cases is
  obtain ⟨_,is,two,first',_⟩ := FrameSpans.counts one 16#i64 (some 32#u64) (by simp; scalar_tac) (fun h => by cases h) (s1 := b1.2) b1_run (s2 := b2.2) b2_run
  cases is
  exact ⟨two,first'.trans first⟩

/-- In a section at 0x1000 of 64 bytes they cover the addresses up to 0x102f. -/
run_def last_ : spans.Starts.high b2.2
run_def low_ : spans.place 0x1000#u64 0#u64 64#u64 b2.2.first
run_def high_ : spans.place 0x1000#u64 0#u64 64#u64 last_

theorem covers_example : ∃ pc : Nat, (pc : Int) = 0x1010 ∧ pc+32 ≤ 0x102f+1 := by
  obtain ⟨_,_,_,all⟩ := FrameSpans.covers counted.1 (by simp) 0x1000#u64 0#u64 64#u64 0x1000#u64 0x102f#u64 low__run last_ last__run high__run
  obtain ⟨pc,is,_,_,room⟩ := all (16,32) (by simp)
  exact ⟨pc,by simpa using is,room (by decide +kernel)⟩

/-- A run of section 5 with functions at 0 and 16, one that follows in the same section, and one of section 6. -/
def first : spans.Span := ⟨5#usize,0#u64,16#u64⟩
def next_ : spans.Span := ⟨5#usize,48#u64,48#u64⟩
def other : spans.Span := ⟨6#usize,0#u64,0#u64⟩
run_def longer : spans.extend (.from [first] (by simp; scalar_tac)) 0#usize next_

theorem held : FrameSpans.Holds [(0,0),(0,16),(0,48),(1,0)] (longer.2.val ++ [other]) := by
  have one := FrameSpans.pushed (rows := []) (all := []) ⟨by simp,.nil,by simp⟩ first (offsets := [0,16]) ⟨by decide,by decide,by decide⟩
  have two := (FrameSpans.grows (all := .from [first] (by simp; scalar_tac)) (by rw [Slice.from_val]; exact one) 0#usize next_ (offsets := [48]) ⟨by decide,by decide,by decide⟩ (all2 := longer.2) longer_run).1
  exact FrameSpans.pushed two other (offsets := [0]) ⟨by decide,by decide,by decide⟩

/-- The sections are at 0x1000 and 0x2000, so no two of the four functions start at the same address. -/
def ranges : Slice (Std.U64 × Std.U64) := .from [(0x1000#u64,0x1030#u64),(0x2000#u64,0x2000#u64)] (by simp; scalar_tac)
run_def apart_ : spans.apart ranges

deriving instance DecidableEq for spans.Span

theorem distinct_example : [0x1000,0x1010,0x1030,0x2000].Nodup := by
  have two : longer.2.val ++ [other] = [⟨5#usize,0#u64,48#u64⟩,other] := by decide +kernel
  exact FrameSpans.distinct held (fun s => if s = 5#usize then 0x1000 else 0x2000) ranges [] [(0x1000#u64,0x1030#u64),(0x2000#u64,0x2000#u64)]
    (by rw [two]; exact .cons (by decide) (.cons (by decide) .nil)) (by simp [ranges]) (by simp) apart__run _
    (by rw [two]; exact .cons ⟨_,rfl,rfl⟩ (.cons ⟨_,rfl,rfl⟩ (.cons ⟨_,rfl,rfl⟩ (.cons ⟨_,rfl,rfl⟩ .nil))))

#print axioms accepted_example
#print axioms counted
#print axioms covers_example
#print axioms distinct_example

open FrameStores FrameRelocated in
/-- The relocation of a description: a distance of 32 bits at 8. -/
def store (i : Nat) (_ : List Std.U8) : stores.Store := if i = 0 then .Word 8#usize 0xffffefe0#u32 else .Nothing
def relocates : stores.Relocate Nat Empty := ⟨fun w i out => ok (.Ok (store i.val out.val),w+1)⟩
/-- A description of 16 bytes of code. -/
def input : Slice Std.U8 := .from [20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

/-- The writer copies it, and fills in the distance and the pointer to the header. Every other byte stays. -/
theorem store_example : ∃ r w' out', stores.relocate false relocates 0 0#usize 1#usize input none (.from (List.replicate 24 9#u8) (by simp; scalar_tac)) = ok (r,w',out') ∧
    ∃ done_ : Slice Std.U8, stores.link false out' 32#u32 = ok done_ ∧ done_.val = [20#u8,0#u8,0#u8,0#u8,32#u8,0#u8,0#u8,0#u8,0xe0#u8,0xef#u8,0xff#u8,0xff#u8] ++ input.val.drop 12 := by
  obtain ⟨r,w',out',go,_,bad,good⟩ := FrameStores.fde_exact (inst := relocates) (Inv := fun i w => w = i) (store := store) (Bad := fun _ => False) 0#usize 1#usize input
    (.from (List.replicate 24 9#u8) (by simp; scalar_tac)) (by simp [input]) (by simp [input]) (by decide) 0 (by decide) (by decide) 0xffffefe0#u32 32#u32
    (fun j o _ lt => by obtain rfl : j = 0 := Nat.lt_one_iff.mp lt; rfl)
    (fun i w out lt inv len => ⟨_,_,rfl,(fun _ h => by cases h),fun s h => by
      cases h
      exact ⟨rfl,by rw [Nat.lt_one_iff.mp lt]; simp [store,FrameStores.Inside,input],by rw [inv]⟩⟩) 0 rfl
  cases r with
  | Err e => exact (bad e rfl).elim
  | Ok u =>
    obtain ⟨_,done_,linked,is⟩ := good rfl
    exact ⟨_,w',out',go,done_,linked,is.trans (by decide +kernel)⟩

open FrameStores FrameRelocated in
/-- Two relocations, of the code address and of the language's data, each have their field. -/
theorem fields_example : (applied false (fun j _ => if j = 0 then .Word 8#usize 0xffffefe0#u32 else .Word 17#usize 64#u32) 0 2 input.val)[17]? = some 64#u8 := by
  have here (v : Std.U32) (at_ : Std.Usize) (q : Nat) : Covers false (.Word at_ v) q → at_.val ≤ q ∧ q < at_.val+4 := fun ⟨f,is,lo,hi⟩ => by
    cases is
    have size := word_length false v
    simp only at lo hi
    exact ⟨lo,by omega⟩
  have := fields (be := false) (store := fun j _ => if j = 0 then .Word 8#usize 0xffffefe0#u32 else .Word 17#usize 64#u32) (s := fun j => if j = 0 then .Word 8#usize 0xffffefe0#u32 else .Word 17#usize 64#u32)
    2 0 input.val (fun j o _ lt => ⟨rfl,by split <;> trivial,by split <;> simp [Inside,input]⟩)
    (fun j l q _ jl l2 a b => by
      obtain rfl : j = 0 := by omega
      obtain rfl : l = 1 := by omega
      have := here _ _ q a; have := here _ _ q b
      simp at *; omega) 1 (by decide) (by decide) _ rfl 0 (by change 0 < (word false 64#u32).val.length; rw [word_length]; decide)
  exact this.trans (by decide +kernel)

#print axioms store_example
#print axioms fields_example
end FrameRunsExample
