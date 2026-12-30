import GotFilled
import GotStoresExample

/-! A shared library with all that the theorems of `GotFilled` ask for. It has 536 bytes. The variable `t` is 8 bytes behind the start of its thread-local block. The GOT starts at 0x11e8 with
the distance of `t` from the thread pointer, which the loader writes, and goes on with a pair for `t`: the loader writes the module, and the linker the place in the block. The last word
has the address of the number `x` at 0x1208. The packed table lists it, so the loader adds the place of the library. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning SystemLink.Stages GotFilled
namespace GotFilledExample
open private parse from SystemLinkAudit

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,3,0,62,0,1,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,0,0,0,0,0,0,1,0,0,0,6,0,0,0,0,0,0,0,0,0,
  0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,24,2,0,0,0,0,0,0,24,2,0,0,0,0,0,0,0,16,0,0,0,0,0,0,2,0,0,0,6,0,0,0,56,1,0,0,0,0,0,0,56,17,0,0,0,0,0,0,56,17,0,0,0,0,0,0,160,0,
  0,0,0,0,0,0,160,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,7,0,0,0,4,0,0,0,216,1,0,0,0,0,0,0,216,17,0,0,0,0,0,0,216,17,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,8,0,0,0,0,0,
  0,0,232,17,0,0,0,0,0,0,18,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,240,17,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,5,0,0,0,0,0,0,0,48,17,0,0,0,0,0,0,6,0,0,0,0,0,0,0,24,17,0,0,0,0,0,0,10,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,232,16,0,0,0,0,0,0,8,0,0,0,0,0,0,0,48,0,
  0,0,0,0,0,0,9,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,16,18,0,0,0,0,0,0,35,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,8,18,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-! ## What Bald knows -/

/-- `t` has no flag. The address of `x` moves with the file. -/
def flags : Slice Std.U8 := .from [0#u8,4#u8] (by scalar_tac)

/-- What stores the numbers. `t` is at 0x11e0, and `x` at 0x1208. -/
def slots : GotStores.Slots Unit := {GotStoresExample.slots with
  resolution := {GotStoresExample.names with values := .from [0x11e0#u64,0x1208#u64] (by scalar_tac)}
  flags := flags
  module := ⟨true,true,0x11d8#u64,0#u64,0#u64⟩}

instance : bald_output_dyn_records.Foreign Unit := by constructor <;> exact Unit
instance : bald_output_dyn_records.Calls Unit := ⟨fun _ _ => fail .panic,fun _ _ _ _ => ok none,fun _ _ _ _ => ok none,fun _ _ => fail .panic,fun _ _ _ => ok false,fail .panic,
  fun _ _ _ => ok 0x11e0#u64,fun _ _ _ _ => ok (.Ok none)⟩

/-- What writes the relocations. -/
def records : TlsRecords.Slots Unit where
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  flags := flags
  dynsyms := .Sparse ⟨[]⟩
  resolution := ()
  symbols := .from [] (by simp)
  module := ⟨true,true,0x11d8#u64,0#u64,0#u64⟩
  kinds := ⟨18#u32,16#u32,17#u32,36#u32⟩
  plt := false
  apart := false

theorem t_is : GotStores.Is slots (.Own 0x11e0#u64) (.Global 0#u32) := by
  have at_ : GotStores.Address slots 0x11e0#u64 (.Global 0#u32) := ⟨GotStoresExample.called,by simp [slots,GotStoresExample.names],by simp [GotStoresExample.called],
    by simp [slots,bald_output_content_tables.bald_resolve_types.GlobalValues.get,bald_output_content_tables.bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,
      alloc.vec.Vec.deref]⟩
  exact ⟨0#u8,by simp [slots,flags],by rw [ite_eq_right (by decide)]; exact ⟨GotStoresExample.called,by simp [slots,GotStoresExample.names],_,rfl,at_⟩⟩

theorem x_at : GotStores.Address slots 0x1208#u64 (.Global 1#u32) := ⟨GotStoresExample.called,by simp [slots,GotStoresExample.names],by simp [GotStoresExample.called],
  by simp [slots,bald_output_content_tables.bald_resolve_types.GlobalValues.get,bald_output_content_tables.bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,
    alloc.vec.Vec.deref]⟩

/-- What writes the relocations for addresses, or leaves them to the packed table. -/
def moving : bald_output_dyn_records.got.Slots (σ := Unit) where
  arch := .X86_64
  got := records.got
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  globals := .from [0x11e0#u64,0x1208#u64] (by scalar_tac)
  flags := flags
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  imports := .Sparse ⟨[]⟩
  packed := true
  tags := ()
  resolution := ()

theorem x_moves : GotRecords.Finds moving 0x1208#u64 true (.Global 1#u32) :=
  ⟨false,4#u8,by rfl,by simp [moving,flags],by simp [moving,bald_output_dyn_records.bald_resolve_types.GlobalValues.get,bald_output_dyn_records.bald_input_types.GlobalId.index,core.slice.Slice.get,
    core.slice.index.Usize.get,alloc.vec.Vec.deref],by decide⟩

theorem t_at : TlsRecords.At records (.Global 0#u32) (.here 0x11e0#u64) := by
  have one : bald_output_dyn_records.bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by unfold bald_output_dyn_records.bald_reloc_scan.GF_INTERPOSABLE; rfl
  refine ⟨?_,rfl⟩
  simp [bald_output_dyn_records.bald_reloc.got_target_dynsym,records,bald_output_dyn_records.bald_input_types.GlobalId.index,one,core.bool.Bool.then,lift,show flags.index_usize (UScalar.cast .Usize 0#u32) = ok 0#u8 from GotStores.index (by simp [flags])]

/-! ## The library and its file -/

def data : Contribution := {GotStoresExample.data 1 ".tdata" 0x403 0 with size := 16}
def object : ObjectFile := {GotStoresExample.object with sections := #[default,data,GotStoresExample.data 2 ".data" 3 5], symbols := #[default,⟨"t",1,6,2,.inside 1,8,8,0⟩,⟨"x",1,1,2,.inside 2,0,8,0⟩]}
def resolved : Resolved := {files := #[object], names := #[#[none,some 0,some 1]],
                            globals := #[{«name» := "t", owner := .regular 0 1, visibility := 2},{«name» := "x", owner := .regular 0 2, visibility := 2}], libraries := #[]}
def program : Selection := {options := {(default : Options) with kind := .shared}, atoms := #[⟨0,data⟩,⟨0,GotStoresExample.data 2 ".data" 3 5⟩], link := ⟨resolved,#[2]⟩}
def places : Places := {count := 1, base := (({} : Std.HashMap Section Nat).insert (0,1) 0x11d8).insert (0,2) 0x1208}
def case (f : File) : Case := ⟨program,places,f⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  v.machine == .x86 && v.entries == [⟨0x1200,8,0,0x1208⟩,⟨0x11e8,18,0,8⟩,⟨0x11f0,16,0,0⟩] && v.writes bytes == [(0x1200,8),(0x11e8,8),(0x11f0,8)] && v.template == some (0x11d8,16,16,8) && v.offset bytes 0x11f8 8 == some 504 &&
    v.offset bytes 0x1200 8 == some 512 && v.kind == 3 && (match Relr.Elf.table bytes v.segments v.tags 36 35 37 8 with
      | .ok t => Relr.readIncremental (Relr.Elf.payload bytes t) == some [0x1200]
      | .error _ => false)

theorem opens : ∃ f, File.open bytes none = .ok f ∧ f.bytes = bytes ∧ facts f.view = true :=
  GotStoresExample.opened (ws := [(0x1200,8),(0x11e8,8),(0x11f0,8)]) (by decide +kernel) fun w is => by
    have : w.spans bytes = #[(0x11e8,8),(0x11f0,8),(0x1200,8)] := by unfold View.spans; rw [is]; simp [List.mergeSort]
    rw [this]; decide

/-- **The words of the library hold what they are for**: two that the loader writes by the relocations of Bald, a number that Bald stores, and an
address that Bald stores and the packed table names. -/
theorem example_filled : ∃ c : Case, File.open c.bytes none = .ok c.file ∧ c.shared = true ∧ Same slots records c ∧ Meant slots records c 0 (.Global 0#u32) (.Global 0#u32) ∧
    Spots.holds c .threadOffset 0 0x11e8 = true ∧ Spots.holds c .general 0 0x11f0 = true ∧ Packed slots c (.Global 1#u32) 0x1200 ∧ Spots.holds c .address 1 0x1200 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨machine,entries⟩,writes⟩,block⟩,place_⟩,word⟩,_⟩,table⟩ := all
  have by_ {a code addend : Nat} (mem : (⟨a,code,0,addend⟩ : Entry) ∈ [(⟨0x1200,8,0,0x1208⟩ : Entry),⟨0x11e8,18,0,8⟩,⟨0x11f0,16,0,0⟩]) : GotWords.By (case f) a code 0 addend := by
    refine GotWords.row_listed (c := case f) (e := ⟨a,code,0,addend⟩) machine (by rw [show (case f).view.entries = _ from entries]; exact mem) fun x other _ => ?_
    rw [show (case f).view.entries = _ from entries] at other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl | rfl <;> decide
  have number_ : GotWords.Stays (case f) 0x11f8 8 := by
    refine ⟨GotWords.unlisted (c := case f) ?_,?_,?_⟩
    · rw [show (case f).view.entries = _ from entries]; decide
    · unfold Case.number Case.near
      rw [show (case f).bytes = bytes from own,show (case f).view.offset bytes 0x11f8 8 = _ from place_]
      decide +kernel
    · unfold File.still
      rw [show (case f).file.bytes = bytes from own,show (case f).file.view.writes bytes = _ from writes]
      decide
  have block_ : (case f).block.1 = 0x11d8 := by unfold Case.block; rw [show (case f).view.template = _ from block]; rfl
  have same : Same slots records (case f) := ⟨machine,⟨rfl,rfl⟩,rfl,nofun,⟨block_,rfl⟩,nofun,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  have stands {k n o a : Nat} (is : (k,n,o,a) ∈ [(0,1,8,0x11e0),(1,2,0,0x1208)]) : (case f).stands k a 0 true = true := by
    have fixed : ∀ x ∈ [(0,1,8,0x11e0),(1,2,0,0x1208)], program.link.place x.1 = .inside 0 x.2.1 x.2.2.1 ∧ program.plan.dynamic x.1 = false ∧ program.plan.kind x.1 ≠ 10 ∧
        Case.mergeable resolved.files[0]!.sections[x.2.1]! = false := by decide +kernel
    obtain ⟨place,still,plain,whole⟩ := fixed _ is
    have home : (case f).home (0,n) o = some a := by
      simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at is
      rcases is with ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ <;> simp [Case.home,case,places,Std.HashMap.getElem_insert]
    unfold Case.stands Case.dynamic Case.indirect
    rw [show (case f).place k = _ from place,show (case f).plan.dynamic k = false from still]
    simp only [show (case f).link.source.files[0]! = resolved.files[0]! from rfl,whole,home,show ((case f).plan.kind k == 10) = false from beq_eq_false_iff_ne.mpr plain]
    simp
  have owns : (case f).owns 0 0x11e0 0 = true := by
    unfold Case.owns
    rw [show (case f).place 0 = .inside 0 1 8 from rfl,show (case f).view.template = _ from block]
    exact stands (k := 0) (n := 1) (o := 8) (a := 0x11e0) (by decide)
  have meant : Meant slots records (case f) 0 (.Global 0#u32) (.Global 0#u32) := .inr (.inl ⟨0x11e0#u64,by rw [show (0x11e0#u64 : Std.U64).val = 0x11e0 from rfl]; exact owns,t_is,t_at⟩)
  have put1 : GotStores.Put slots (case f) (.TpOff (.Global 0#u32)) 0x11e8 := by
    exact GotStores.put_of (GotStores.left (s := slots) (entry := .TpOff (.Global 0#u32)) rfl) nofun nofun
  have list1 : Listed records (case f) (.TpOff (.Global 0#u32)) 0x11e8 := by
    refine listed_of (TlsRecords.offset (s := records) (entry := .TpOff (.Global 0#u32)) (a := 0#i64) rfl (.inl ⟨_,rfl⟩) (by rfl) t_at) (has_of (by_ (a := 0x11e8) (code := 18) (addend := 8) (by decide)) (by rfl) (by decide +kernel)) nofun
  have put2 : GotStores.Put slots (case f) (.TlsIndex (.Global 0#u32)) 0x11f0 := by
    exact GotStores.put_of (GotStores.pair t_is (x := .Loaded .Module 0#u64) (y := .Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub 0x11e0#u64 0x11d8#u64) 0#u64))
      (by simp [bald_output_content_tables.bald_got_types.words.Module.index,bald_output_content_tables.bald_got_types.words.Module.number,slots,lift])) nofun (by rintro _ ⟨⟩; exact number_)
  have list2 : Listed records (case f) (.TlsIndex (.Global 0#u32)) 0x11f0 := by
    refine listed_of (TlsRecords.pair (s := records) (t := .Global 0#u32) rfl t_at) (has_of (by_ (a := 0x11f0) (code := 16) (addend := 0) (by decide)) (by rfl) (by decide +kernel)) nofun
  have packed : Packed slots (case f) (.Global 1#u32) 0x1200 := by
    refine ⟨fun n rest gives => ?_,?_,fun x other _ => ?_⟩
    · have gives' := GotStores.address (s := slots) (entry := .Addr (.Global 1#u32)) (b := false) (merged := none) trivial (by rfl) rfl x_at rfl (fun h => (h rfl).elim) (fun _ => rfl)
      simp only [Bool.false_eq_true,ite_false,Option.getD_none,GotStores.plus_zero] at gives'
      obtain rfl : (0x1208#u64 : Std.U64) = n := Option.some.inj (GotStores.gives_same gives' gives).1
      unfold Case.number Case.near
      rw [show (case f).bytes = bytes from own,show (case f).view.offset bytes 0x1200 8 = _ from word]
      decide +kernel
    · obtain ⟨_,packed,main,jumps,tables⟩ := FileRows.tables opened
      split at table
      · rename_i t read
        exact ⟨none,packed,main,jumps,t,[0x1200],by rw [show (case f).bytes = bytes from own]; exact tables,by rw [show (case f).bytes = bytes from own]; exact read,by rw [show (case f).bytes = bytes from own]; exact eq_of_beq table,List.mem_cons_self⟩
      · cases table
    · rw [show (case f).view.entries = _ from entries] at other
      simp only [List.mem_cons,List.not_mem_nil,or_false] at other
      rcases other with rfl | rfl | rfl <;> decide
  have x_filled : Spots.holds (case f) .address 1 0x1200 = true :=
    address_filled (s := slots) (o := moving) (t := .Global 1#u32) machine rfl x_moves rfl rfl (fun m run => by
      have run' := GotRecords.recorded (s := moving) (entry := .Addr (.Global 1#u32)) (addend := 0#i64) (merged := none) (size := none) rfl (by rfl) x_moves rfl rfl
      have none_ := run.symm.trans run'
      simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at none_
      cases none_) (fun _ => ⟨rfl,x_at,rfl,packed⟩) (by unfold Case.immobile; rw [show (case f).place 1 = .inside 0 2 0 from rfl]; simp)
      (stands (k := 1) (n := 2) (o := 0) (a := 0x1208) (by decide)) (.inl ⟨0,2,0,rfl⟩)
  exact ⟨case f,by rw [show (case f).bytes = bytes from own]; exact opened,rfl,same,meant,offset_filled same meant put1 list1,pair_filled same meant put2 list2,packed,x_filled⟩

#print axioms example_filled
end GotFilledExample
