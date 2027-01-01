import SilentFrames
import PreparedFileExample
import DrainedGroupsExample

/-! Two files. The second has the unwind record of a global function in its section 1, and the end mark of crtend.o as a section of its own. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_pre bald_par RunForward
open ScanRows ScanSection SymbolEdge
namespace SilentExample

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def earlier (a b : bald_elf_abi.Rela) : Bool := a.r_offset.val ≤ b.r_offset.val

/-- A CIE, then the record of a function of one byte. -/
abbrev plain : List Std.U8 := [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,
  20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def frames : Slice Std.U8 := .from plain (by simp; scalar_tac)
def mark : Slice Std.U8 := .from [0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

/-- Each section but the last refers to symbol 1, the record at the place of its code address. -/
instance : Calls Unit where
  function0 := by intros; exact fail .undef -- size_of
  function1 _ := ok 1#usize -- align_of
  function2 _ := ok true -- needs_drop
  function3 := by intros; exact fail .undef -- fmt
  function4 := by intros; exact fail .undef -- fmt
  function5 b := ok (b,id) -- new
  function6 _ := ok false -- into_inner
  function7 _ _ _ := ok () -- store
  function8 := by intros; exact fail .undef -- ext_context
  function9 := by intros; exact fail .undef -- ext_context
  function10 := by intros; exact fail .undef -- decode_for
  function11 := by intros; exact fail .undef -- get
  function12 _ _ _ _ := fail .undef
  function13 _ _ _ _ := ok ()
  function14 _ _ := ok none
  function15 _ _ _ := ok ()
  function16 := by intros; exact ok (.new _) -- cast_slice
  function17 := ok false -- has_popcnt
  function18 _ := ok false -- LinkStorage.lld_input_validation
  function19 := by intros; exact fail .undef -- section_name
  function20 := ok
  function21 _ _ _ _ := ok (.Ok ())
  function22 _ t _ := ok (t,(0#u32,0#u64))
  function23 _ := ok true
  function24 := ok 1#usize -- current_num_threads
  function25 _ i := ok (.Ok (.Full (if i = 2#usize then .from [] (by simp) else .from [⟨32#u64,4294967298#u64,0#i64⟩] (by simp; scalar_tac))))
  function26 t v := match t with
    | .Full rows => ok (.Full (.from (rows.val.mergeSort earlier) (by simp)),v)
    | _ => fail .undef
  function27 _ _ _ _ := ok none -- frame_run
  function28 _ i := ok (.Ok (if i = 2#usize then mark else frames)) -- section_bytes
  function29 s _ := ok s
  function30 _ _ _ _ := ok () -- record_gcpre
  function31 _ _ := ok none -- gcpre
  function32 _ := ok () -- read

def symbol (section_ : Std.U16) : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,section_,0#u64,0#u64⟩
def header : bald_elf_abi.Shdr := ⟨0#u32,1#u32,2#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩

def object (second : Std.U8) : bald_input_types.ObjectFile :=
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from [header,header,header] (by simp; scalar_tac),.new _,
    .from [symbol 0#u16,symbol 1#u16,symbol 65535#u16,symbol 1#u16] (by simp; scalar_tac),.new _,
    .from [0#u32,0#u32,70000#u32,0#u32] (by simp; scalar_tac),1#usize,none,(),.new _,(),4#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.new _,.from [(49#u8 : Std.U8),second,second] (by simp; scalar_tac),0#u64,(),0#u64,false,(),false,false,false,false,
    .new _,.new _,.new _,none⟩

def files : Slice bald_input_types.ObjectFile := .from [object 17#u8,object 81#u8] (by simp; scalar_tac)

theorem cold (o) : PreparedFile.Uncached (σ := Unit) () o := fun _ found _ asked => by
  have : ok none = ok found := asked
  exact (by simpa using this.symm)

theorem symbols_are (k) : (object k).symbols.val = [symbol 0#u16,symbol 1#u16,symbol 65535#u16,symbol 1#u16] := by simp [object]
theorem rows_are (k) : (object k).shndx_ext.val = [0#u32,0#u32,70000#u32,0#u32] := by simp [object]

theorem sound (k) : Sound (object k) where
  few := by rw [symbols_are]; decide
  row i s at_ _ := by
    have := (List.getElem?_eq_some_iff.mp at_).choose
    rw [symbols_are] at this
    rw [rows_are]
    exact this
  sections i n h := by
    unfold homeOf at h
    rw [symbols_are,rows_are] at h
    rcases i with _ | _ | _ | _ | i <;> simp [symbol,home] at h <;> omega

theorem highest : core.num.U32.MAX = num .U32 4294967295 (by decide) := UScalar.eq_of_val_eq (by simp [UScalar.ofNatCore_val_eq,Std.U32.rMax])

abbrev at_ (n : Std.Usize) : bald_gc_mark.bald_eh_frame_read.Records := ⟨frames,n,false,false⟩

theorem cie : ∃ r, bald_gc_mark.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (at_ 0#usize) = ok (some (.Ok (.Record r)),at_ 24#usize) ∧
    r.offset = 0#usize ∧ r.bytes.val.length ≤ 100 ∧ r.id_offset = 4#usize := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [frames,plain,highest]
    rfl
  · exact ⟨rfl,by simp,rfl⟩
theorem fde : ∃ r, bald_gc_mark.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (at_ 24#usize) = ok (some (.Ok (.Record r)),at_ 48#usize) ∧
    r.offset = 24#usize ∧ r.bytes.val.length ≤ 100 ∧ r.id_offset = 28#usize := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [frames,plain,highest]
    rfl
  · exact ⟨rfl,by simp,rfl⟩
theorem over : bald_gc_mark.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (at_ 48#usize) = ok (none,at_ 48#usize) := by
  set_option maxRecDepth 100000 in
  forward [frames,plain,highest]

theorem reads_frames (k) : Reader (object k) frames := by
  obtain ⟨r,one,r1,r2,r3⟩ := cie
  obtain ⟨s,two,s1,s2,s3⟩ := fde
  have top : (2:Nat)^32 - 1 ≤ Std.Usize.max := by scalar_tac
  refine ⟨[r,s],none,.record one (.record two (.done over)),⟨by simp [r1,s1],?_⟩,by simp⟩
  intro x mem
  rcases List.mem_pair.mp mem with rfl | rfl
  · rw [r1,r3]; exact ⟨by simp,by simp; omega⟩
  · rw [s1,s3]; exact ⟨by simp; omega,by simp; omega⟩

theorem marked : ∃ s, bald_gc_mark.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next ⟨mark,0#usize,false,false⟩ = ok (some (.Ok (.Terminator 0#usize)),s) := by
  refine ⟨?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [mark,highest]
    rfl
theorem reads_mark (k) : Reader (object k) mark := by
  obtain ⟨s,run⟩ := marked
  refine ⟨[],some 0#usize,.stop run,⟨by simp,by simp⟩,fun o mem => ?_⟩
  obtain rfl := Option.some.inj mem
  simp; scalar_tac

theorem under (k) (si : Std.Usize) : Under (object k) si where
  few t rs load reads := by
    have load := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from load))
    subst load
    rw [← List.Forall₂.length_eq reads]
    by_cases last : si = 2#usize <;> simp [last]
  sorts t t' v v' rs sort reads := by
    cases t with
    | Compact _ => simp [bald_reloc_records.Relocations.in_offset_order,Calls.function26] at sort
    | Full rows =>
      obtain ⟨rfl,_⟩ := Prod.mk.inj (ok_injective (show ok _ = ok _ from sort))
      have same : rs = rows.val := by
        have : List.Forall₂ (fun x r => (ok x : Result bald_elf_abi.Rela) = ok r) rows.val rs := reads
        have : List.Forall₂ Eq rows.val rs := this.imp fun _ _ h => ok_injective h
        exact (List.forall₂_eq_eq_eq ▸ this : rows.val = rs).symm
      subst same
      refine ⟨rows.val.mergeSort earlier,?_,List.mergeSort_perm _ _,?_⟩
      · show List.Forall₂ _ _ _
        simp only [Slice.from_val]
        exact List.forall₂_same.mpr fun _ _ => rfl
      · have := List.pairwise_mergeSort (le := earlier) (by simp [earlier]; omega) (by simp [earlier]; omega) rows.val
        exact this.imp fun h => by simpa [earlier] using h
  cached data table run found := by
    simp [bald_input_types.ObjectFile.frame_run,Calls.function27] at found
  reader data _ load := by
    have load := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from load))
    subst load
    split
    · exact reads_mark k
    · exact reads_frames k

def targets : Slice (Slice bald_gc_closure.GcTarget) :=
  .from [.from [2#u64] (by simp; scalar_tac),.from [4294967298#u64] (by simp; scalar_tac)] (by simp; scalar_tac)

private theorem oneBit : core.num.U64.count_ones 2#u64 = 1#u32 := by
  exact UScalar.eq_of_val_eq (by simp [core.num.U64.count_ones]; rfl)

open PreparedFileExample (zeros32 zeros64 zerosEdge divide remainder shifted doubled ones) in
theorem ran : ∃ pre, precompute (σ := Unit) .alone () () files = ok (.Ok pre) ∧ pre.fdes.val.map (·.val) = [[],[1#u32,0#u32]] ∧ pre.fde_groups.val.length = 1 ∧
    ∃ out, arm (σ := Unit) .alone pre targets files = ok out := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [record_groups.FDE_GROUP,FdeGroup.new,bald_gc_pre.FdeId.from_usize_unchecked,PreparedFileExample.top,PreparedFileExample.words,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,oneBit,files,object,symbol,header,frames,plain,mark,highest,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  · refine ⟨by simp [vec_val],by simp [vec_val],?_,?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [divide,remainder,shifted,doubled,ones,oneBit,DrainedGroupsExample.counts,DrainedGroupsExample.roomy,U32.rMax,targets,PreparedFileExample.top,PreparedFileExample.words,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,bald_elf_types.EM_ARM,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,files,object,symbol,header,highest]
      rfl

theorem of_both {P : bald_input_types.ObjectFile → Prop} (h : ∀ k, P (object k)) : ∀ o ∈ files.val, P o := by
  rw [show files.val = [object 17#u8,object 81#u8] by simp [files]]
  intro o mem
  rcases List.mem_pair.mp mem with rfl | rfl <;> exact h _
theorem fine (k) : AssembledTables.Fine (σ := Unit) () (object k) := ⟨cold _,sound k,fun si _ => under k si⟩

theorem casts : ArmedRecords.Casts (σ := Unit) := fun ws ids run => by
  have run : ok ws = ok ids := run
  rw [← ok_injective run]

/-- The section, then its relocation: type R_X86_64_PC32 against symbol 1. -/
abbrev file : List Std.U8 := plain ++ [32#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
abbrev unwind : Relr.Elf.Objects.Section := ⟨1,1,2,0,48,0,0,0⟩
abbrev info : Relr.Elf.Objects.FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0,1,0,0,0⟩],0,#[⟨[],0,0,0,0,0⟩,⟨[],1,3,0,0,0⟩]⟩
/-- An x86-64 file with the end mark at 20. -/
abbrev last : List Std.U8 := List.replicate 18 0#u8 ++ [62#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
abbrev ends : Relr.Elf.Objects.Section := ⟨2,1,2,20,4,0,0,0⟩

theorem accepted (k) : SilentFrames.AllAccepted (object k) := by
  intro si a table data rs _ load reads bytes
  have load := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from load))
  have bytes := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from bytes))
  subst load bytes
  by_cases which : si = 2#usize
  · subst which
    exact ⟨last,ends,rfl,⟨by decide,by simp only [ite_true,mark,Slice.from_val]; rfl⟩,.inr ⟨[],by decide +kernel⟩⟩
  · have rs_ : rs = [⟨32#u64,4294967298#u64,0#i64⟩] := by
      rw [ite_eq_right which] at reads
      have : List.Forall₂ (fun x r => (ok x : Result bald_elf_abi.Rela) = ok r) _ rs := reads
      have := List.forall₂_eq_eq_eq ▸ (this.imp fun _ _ h => ok_injective h : List.Forall₂ Eq _ rs)
      rw [← this]; simp
    rw [ite_eq_right which,rs_]
    exact ⟨file,unwind,rfl,⟨by decide,by simp [frames]⟩,.inl ⟨info,[48],by decide,by decide +kernel,by decide +kernel⟩⟩

/-- **The one group, of the record in the second file, keeps nothing.** -/
theorem nothing_kept : ∃ pre out G, precompute (σ := Unit) .alone () () files = ok (.Ok pre) ∧ arm .alone pre targets files = ok out ∧ G ∈ out.groups.val ∧
    ∀ a t, ¬UnwindPass.Keeps G a t := by
  obtain ⟨pre,run,_,one,out,armed⟩ := ran
  have files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]
  have few : files.val.length < 2^32 := by rw [files_]; decide
  obtain ⟨frames,orders,all,count,none_,_⟩ := SilentFrames.silent casts few (AssembledTables.precomputed few (of_both fine) run) (of_both accepted) (by simp [files,targets]) armed
  obtain ⟨G,rfl⟩ := List.length_eq_one_iff.mp (count.trans one)
  exact ⟨pre,out,G,run,armed,by simp [all],none_ G (List.mem_singleton.mpr rfl)⟩

#print axioms nothing_kept
end SilentExample
