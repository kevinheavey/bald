import FrameParse
import Evaluate

/-! A section with a header and the descriptions of two functions. The link keeps the first and drops the second. The crate that reads the records stands here for this one section. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open FrameParse
namespace FrameParseExample

inductive Reader
/-- A record is its start, its end and its second word. -/
instance : Foreign Reader := ⟨Std.U32,Unit,Unit,List (Std.Usize × Std.Usize × Std.U64),Std.Usize × Std.Usize × Std.U64,Unit,Unit⟩
instance : ForeignCalls Reader where
  function0 _ := ok ()
  function1 _ := ok ()
  function2 _ _ := ok ()
  function3 r := ok r.1
  function4 r := ok r.2.1
  function5 r := ok r.2.2
  function6 _ := ok .Dwarf32
  function7
    | [] => ok (none,[])
    | r :: rs => ok (some (.Ok (.Record r)),rs)
  function8 _ _ := ok [(0#usize,24#usize,0#u64),(24#usize,48#usize,28#u64),(48#usize,72#usize,52#u64)]
  function9 _ _ _ := ok (.Ok 0x1b#u8)
  function10 _ _ _ _ _ := ok (some 16#u64)
  function11 _ _ _ _ := ok false
  function12 _ := ok ()

def data : Slice Std.U8 := .from (List.replicate 72 0#u8) (by simp; scalar_tac)
def rows : Slice bald_elf_abi.Rela := .from [⟨32#u64,0x100000002#u64,0#i64⟩,⟨56#u64,0x200000002#u64,0#i64⟩] (by simp; scalar_tac)
def here (s : Std.U32) : Option Bool := if s = 1#u32 then some false else if s = 2#u32 then some true else none
def input : walk.Input Unit Nat where
  bald_eh_frame_runsliveTargetsInst := ⟨fun _ s => ok (here s),fun _ _ => ok none,fun _ _ => ok false⟩
  bald_eh_frame_runsrelocsOffsetsInst := ⟨fun _ => ok 2#usize,fun _ i => do let r ← Slice.index_usize rows i; ok r.r_offset⟩
  data _ := ok data
  rela _ i := Slice.index_usize rows i
  undefined _ _ := ok false
  empty _ _ := ok false
  prefetch _ _ := ok ()
  key _ _ _ _ _ := ok (.Ok 7)
def counts : walk.Observer Nat Unit := ⟨fun n _ _ => ok (n+1)⟩
def policy : bald_eh_frame_policy.Policy := ⟨false,false,true,false⟩
def format : walk.Format := ⟨false,false,3#usize⟩
def header : CachedCie := ⟨0#u32,0x1b#u8,false⟩
def first : bald_elf_abi.Rela := ⟨32#u64,0x100000002#u64,0#i64⟩
def second : bald_elf_abi.Rela := ⟨56#u64,0x200000002#u64,0#i64⟩

/-! What the walk asks on its way. -/
run_def step0 : walk.step (σ := Reader) [(0#usize,24#usize,0#u64),(24#usize,48#usize,28#u64),(48#usize,72#usize,52#u64)]
run_def step1 : walk.step (σ := Reader) [(24#usize,48#usize,28#u64),(48#usize,72#usize,52#u64)]
run_def step2 : walk.step (σ := Reader) [(48#usize,72#usize,52#u64)]
run_def done : walk.step (σ := Reader) []
run_def loop0 : bald_eh_frame_runs.relocs.inside_loop input.bald_eh_frame_runsrelocsOffsetsInst () 2#usize 0#u64 24#u64 0#usize
run_def loop1 : bald_eh_frame_runs.relocs.inside_loop input.bald_eh_frame_runsrelocsOffsetsInst () 2#usize 24#u64 24#u64 0#usize
run_def loop2 : bald_eh_frame_runs.relocs.inside_loop input.bald_eh_frame_runsrelocsOffsetsInst () 2#usize 48#u64 24#u64 1#usize
/-- The evaluator can't subtract sizes. -/
theorem inside_ {row start stop next : Std.Usize} {start64 : Std.U64} (small : start.val < 2^32) (is : start.val = start64.val) (size : stop.val = start.val+24)
    (run : bald_eh_frame_runs.relocs.inside_loop input.bald_eh_frame_runsrelocsOffsetsInst () 2#usize start64 24#u64 row = ok next) :
    bald_eh_frame_runs.relocs.inside input.bald_eh_frame_runsrelocsOffsetsInst () row start stop = ok next := by
  obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize stop start (by omega)
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro sub wsub) @pure_
  have a : (UScalar.cast .U64 start : Std.U64) = start64 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,← is]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by decide)))
  have b : (UScalar.cast .U64 i : Std.U64) = 24#u64 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,iv,size,Nat.add_sub_cancel_left]; rfl)
  have count : input.bald_eh_frame_runsrelocsOffsetsInst.count () = ok 2#usize := rfl
  unfold bald_eh_frame_runs.relocs.inside
  simp only [count,both,bind_ok,a,b,run]
run_def extent1 : walk.extent (σ := Reader) data 24#usize 0x1b#u8 format policy
run_def extent2 : walk.extent (σ := Reader) data 48#usize 0x1b#u8 format policy
run_def empty1 : walk.empty (σ := Reader) input () (some 16#u64) 24#usize 0x1b#u8 false 0#usize 1#usize
run_def empty2 : walk.empty (σ := Reader) input () (some 16#u64) 48#usize 0x1b#u8 false 1#usize 2#usize
run_def at1 : walk.at_offset input () 0#usize 1#usize 32#usize
run_def at2 : walk.at_offset input () 1#usize 2#usize 56#usize
run_def stays1 : walk.stays input () none first format policy
run_def stays2 : walk.stays input () stays1.2 second format policy
run_def code1 : walk.without_code (σ := Reader) input () data 24#usize 0x1b#u8 first format
run_def code2 : walk.without_code (σ := Reader) input () data 48#usize 0x1b#u8 second format
run_def order : bald_eh_frame_runs.relocs.ordered_after input.bald_eh_frame_runsrelocsOffsetsInst () 2#usize 72#usize

theorem starts : Starts (σ := Reader) input () data format policy header 7 24#usize 0#usize [(24#usize,48#usize,28#u64),(48#usize,72#usize,52#u64)] where
  bytes := rfl
  read := ⟨_,rfl,step0_run⟩
  size := ⟨by decide,by simp [data]⟩
  inside := inside_ (by decide) rfl rfl loop0_run
  fetch := rfl
  number := rfl
  encoding _ _ found := by
    unfold walk.pointers
    simp only [format,policy,Bool.false_eq_true,ite_false,ite_true,bind_ok,bald_eh_frame_read.augmentation.fde_encoding,ForeignCalls.function9,lift,
      show (0x1b#u8 &&& 15#u8 : Std.U8) = 11#u8 from UScalar.eq_of_val_eq (by decide)]
    refine ⟨{ found with relative := found.relative || false },?_,rfl,Bool.or_false _,rfl⟩
    split
    · rename_i h; exact absurd h (by decide)
    · rename_i h; exact absurd h (by decide)
    simp only [bind_ok,Bool.false_eq_true,ite_false]
    split
    · rename_i h; exact absurd h (by decide)
    · rename_i h; exact absurd h (by decide)
    exact bind_tc_ok _ _
  key := rfl

def shown (x : walk.Fde) : Prop := x.pc_start.val = 32 ∨ x.pc_start.val = 56

theorem fdes : Fdes (σ := Reader) input () data format policy header shown [(24#usize,48#usize,28#u64),(48#usize,72#usize,52#u64)] 24#usize 0#usize none
    [⟨24#usize,48#usize,true⟩,⟨48#usize,72#usize,false⟩] 72#usize 2#usize :=
  .more step1_run rfl (by decide) (by decide) (inside_ (by decide) rfl rfl loop1_run) rfl
    (.target extent1_run empty1_run rfl at1_run stays1_run ⟨_,code1_run⟩ (.inl rfl))
    (.more step2_run rfl (by decide) (by decide) (inside_ (by decide) rfl rfl loop2_run) rfl
      (.target extent2_run empty2_run rfl at2_run stays2_run ⟨_,code2_run⟩ (.inr rfl)) (.done done_run))

/-- The collector gets the header and the description of the kept function, and the observer sees one description. -/
theorem parsed_example (found : Found) : ∃ w found', walk.records (σ := Reader) input counts () () 0 format policy found = ok (.Ok (some w),1,found') ∧ w.rows = 2#usize ∧
    w.records.val = [cie header 24#usize,record 24#usize 48#usize 0#u32 0x1b#u8 .Fde] ∧ w.keys.val = [7] := by
  obtain ⟨w,o,found',run,rows,_,held,shape⟩ := parsed (watch := counts) (ctx := ()) (Held := fun n o => o = n) (fun _ o _ _ held _ => ⟨o+1,rfl,by rw [held]⟩) starts fdes order_run (by decide) 0 rfl found
  obtain rfl : o = 1 := held
  exact ⟨w,found',run,rows,shape⟩

#print axioms parsed_example
end FrameParseExample
