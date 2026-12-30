import CacheAnswers
import ObjectSample
import CacheLookupCases

/-! The 744-byte object from ObjectSample has one local and two globals
(f and g, at 1 and 3 in the five-byte string table). Use its bytes and
a parser record with distinguishable test rows. The foreign checksum
comparison is modeled by a flag and the probe by a test value. -/
open Aeneas Aeneas.Std Result bald_input_cache_store CacheLookupCases
namespace CacheAnswersCases
open bald_input_cache_format (Key EntryView Loaded)

local instance foreign : Foreign Bool :=
  ⟨fun _ => Unit,fun _ _ => Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => Unit,Unit,Unit,Option,Unit,Std.U32,Unit,Unit,fun _ => Unit,Unit⟩

theorem lengths : bald_input_parse.CacheAnswers.Lengths Bool := rfl

def key : Key := ⟨false,toStr "a.o",2#u64,3#u32⟩

local instance calls : Calls Bool :=
  ⟨fun _ _ => ok false,fun _ _ _ => ok (),fun _ => ok none,fun e _ => ok (decide (e.table_check = 0#u32)),
    fun view index k => do
      let p ← view.as_ref k
      ok (if p.val = (Slice.val key.path) then index else none)⟩

open bald_input_parse.Sample (sample)
set_option maxRecDepth 16384

theorem size : sample.length = 744 := by decide +kernel

def record : bald_input_parse.bald_input_cache_store.ParsedFileRecord :=
  ⟨⟨false,key.path,key.mtime_ns,key.stamp⟩,.from sample (by rw [size]; scalar_tac),3#u32,1#u32,5#u64,7#u64,
    .from [⟨1#u32,0#u32,17#u64,19#u64⟩,⟨1#u32,0#u32,23#u64,29#u64⟩] (by simp; scalar_tac),none_,none_,false⟩

def view := bald_input_parse.CacheAnswers.view lengths

def item : EntryView (σ := Bool) :=
  ⟨0#u32,0#u32,744#u64,2#u64,3#u32,3#u32,1#u32,5#u64,7#u64,view.tables record,0#u32,(),none_,none_,none_,(),0#usize,0#usize,3#usize,()⟩

def loaded (row : EntryView (σ := Bool)) : Loaded (σ := Bool) :=
  let zeros := Std.Array.repeat 16#usize 0#u8
  ⟨none_,zeros,zeros,none,some row,0#u32,0#u64,0#u64,(),0#u64,0#u64,0#u64,0#u64,0#u64,none,
    ⟨none_,0#usize⟩,0#usize,⟨0#u64,0#u64,0#u64,0#u64⟩,0#u64,0#u32,0#u8,false,false,false⟩

def reader (row : EntryView (σ := Bool)) : bald_input_cache_state.CacheRead (σ := Bool) :=
  some { rollback := none, recording := (), configuration := ⟨(),(),some (loaded row),none,(),(),(),(),false,(),none⟩, status := ⟨(),(),(),(),(),(),(),(),(),(),(),()⟩ }

theorem indexed : CacheAnswersLookup.FromRecords view [record] (reader item) := by
  intro l p e read found
  unfold bald_input_cache_state.CacheRead.loaded at read
  obtain ⟨o,enabled,read⟩ := ParseRun.bind_ok.mp read
  obtain ⟨b,flag,enabled⟩ := ParseRun.bind_ok.mp enabled
  obtain ⟨v,zero,flag⟩ := ParseRun.bind_ok.mp flag
  cases ParseRun.same zero
  cases ParseRun.same flag
  cases ParseRun.same enabled
  obtain ⟨r,recovery,read⟩ := ParseRun.bind_ok.mp read
  cases ParseRun.same recovery
  cases Option.some.inj (ParseRun.same read)
  obtain ⟨bytes,eq,found⟩ := ParseRun.bind_ok.mp found
  cases ParseRun.same eq
  change ok (if p.val = Slice.val key.path then some item else none) = ok (some e) at found
  split at found
  · rename_i path
    cases Option.some.inj (ParseRun.same found)
    refine ⟨record,by simp,(Slice.eq_iff ..).mpr path.symm,?_,rfl,rfl,fun _ => rfl⟩
    show (Slice.from sample _).val.length = 744
    rw [Slice.from_val,size]
  · cases ParseRun.same found

def symbols (off : Std.U32) : Slice bald_input_parse.bald_elf_abi.Sym :=
  .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
         ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,
         ⟨off,16#u8,0#u8,0#u16,0#u64,0#u64⟩] (by simp; scalar_tac)

def result (k : Key) (size : Std.U64) (off : Std.U32) (probe : Std.U64) (row : EntryView (σ := Bool) := item) :=
  (got (lookup bald_input_parse.lookup_cache.closure.Insts.CoreOpsFunctionFnTupleShared0SymU32
    (reader row) k size (symbols off) 1#usize (5#u64,()) probe)).map
    (fun answer => answer.map fun c => c.globals.val.map fun m => (m.len.val,m.h.val,m.c.val))

#guard result key 744#u64 3#u32 7#u64 == some (some [(1,17,19),(1,23,29)])
#guard result {key with path := toStr "b.o"} 744#u64 3#u32 7#u64 == some none
#guard result {key with racy := true} 744#u64 3#u32 7#u64 == some none
#guard result {key with stamp := 4#u32} 744#u64 3#u32 7#u64 == some none
#guard result {key with mtime_ns := 3#u64} 744#u64 3#u32 7#u64 == some none
#guard result key 745#u64 3#u32 7#u64 == some none
#guard result key 744#u64 4#u32 7#u64 == some none
#guard result key 744#u64 3#u32 8#u64 == some none
#guard result key 744#u64 3#u32 7#u64 {item with first_global := 0#u32} == some none
#guard result key 744#u64 3#u32 7#u64 {item with nsyms := 2#u32} == some none
#guard result key 744#u64 3#u32 7#u64 {item with strtab_len := 4#u64} == some none
#guard result key 744#u64 3#u32 7#u64 {item with table_check := 1#u32} == some none

#print axioms indexed
end CacheAnswersCases
