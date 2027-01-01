import AssembledTables
import PreparedFileExample

/-! Two files with two loaded sections each. The first section of both is pinned. In the second file, section 1 is an `.eh_frame` with a CIE and the record of a
function in section 1 that names a global. The cache has nothing about either. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_pre bald_par RunForward
open ScanRows ScanSection SymbolEdge
namespace AssembledTablesExample

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def earlier (a b : bald_elf_abi.Rela) : Bool := a.r_offset.val ≤ b.r_offset.val

/-- A CIE of 12 bytes at 0, then an FDE of 20 bytes. -/
def frames : Slice Std.U8 := .from [8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
  16#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

/-- The first section of each file refers to symbols 1 and 3, and so does the record in the second. -/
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
  function25 _ i := ok (.Ok (.Full (if i = 0#usize then .from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac)
    else .from [⟨20#u64,4294967297#u64,0#i64⟩,⟨28#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac))))
  function26 t v := match t with
    | .Full rows => ok (.Full (.from (rows.val.mergeSort earlier) (by simp)),v)
    | _ => fail .undef
  function27 _ _ _ _ := ok none -- frame_run
  function28 _ _ := ok (.Ok frames) -- section_bytes
  function29 s _ := ok s
  function30 _ _ _ _ := ok () -- record_gcpre
  function31 _ _ := ok none -- gcpre
  function32 _ := ok () -- read

def symbol (section_ : Std.U16) : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,section_,0#u64,0#u64⟩
def header : bald_elf_abi.Shdr := ⟨0#u32,1#u32,2#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩

def object (second : Std.U8) : bald_input_types.ObjectFile :=
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from [header,header] (by simp; scalar_tac),.new _,
    .from [symbol 0#u16,symbol 1#u16,symbol 65535#u16,symbol 1#u16] (by simp; scalar_tac),.new _,
    .from [0#u32,0#u32,70000#u32,0#u32] (by simp; scalar_tac),3#usize,none,(),.new _,(),4#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.new _,.from [(49#u8 : Std.U8),second] (by simp; scalar_tac),0#u64,(),0#u64,false,(),false,false,false,false,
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

abbrev at_ (n : Std.Usize) : bald_eh_frame_read.Records := ⟨frames,n,false,false⟩

theorem cie : ∃ r, bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (at_ 0#usize) = ok (some (.Ok (.Record r)),at_ 12#usize) ∧
    r.offset = 0#usize ∧ r.bytes.val.length ≤ 100 ∧ r.id_offset = 4#usize := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [frames,highest]
    rfl
  · exact ⟨rfl,by simp,rfl⟩
theorem fde : ∃ r, bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (at_ 12#usize) = ok (some (.Ok (.Record r)),at_ 32#usize) ∧
    r.offset = 12#usize ∧ r.bytes.val.length ≤ 100 ∧ r.id_offset = 16#usize := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [frames,highest]
    rfl
  · exact ⟨rfl,by simp,rfl⟩
theorem over : bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (at_ 32#usize) = ok (none,at_ 32#usize) := by
  set_option maxRecDepth 100000 in
  forward [frames,highest]

theorem reads_frames (k) : Reader (object k) frames := by
  obtain ⟨r,one,r1,r2,r3⟩ := cie
  obtain ⟨s,two,s1,s2,s3⟩ := fde
  have top : (2:Nat)^32 - 1 ≤ Std.Usize.max := by scalar_tac
  refine ⟨[r,s],none,.record one (.record two (.done over)),⟨by simp [r1,s1],?_⟩,by simp⟩
  intro x mem
  rcases List.mem_pair.mp mem with rfl | rfl
  · rw [r1,r3]; exact ⟨by simp,by simp; omega⟩
  · rw [s1,s3]; exact ⟨by simp; omega,by simp; omega⟩

theorem under (k) (si : Std.Usize) : Under (object k) si where
  few t rs load reads := by
    have load := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from load))
    subst load
    rw [← List.Forall₂.length_eq reads]
    by_cases zero : si = 0#usize <;> simp [zero]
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
    exact reads_frames k

theorem before : earlier ⟨20#u64,4294967297#u64,0#i64⟩ ⟨28#u64,12884901889#u64,0#i64⟩ = true := by simp [earlier]

open PreparedFileExample (zeros32 zeros64 zerosEdge divide remainder shifted doubled ones) in
theorem ran : ∃ pre, precompute (σ := Unit) .alone () () files = ok (.Ok pre) ∧ pre.pinned.val.length = 2 ∧ pre.fde_groups.val.length = 1 ∧
    pre.fdes.val.map (·.val) = [[],[1#u32,1#u32,3#u32]] ∧ pre.referenced.val.map (·.val) = [[8#u64],[8#u64]] ∧
    pre.per_file.val.map (fun g : bald_gc_edges.GcFileEdges => (g.edges.val,g.offsets.val)) =
      [([1#u32,2147483648#u32,1#u32,2147483648#u32],[0#u32,2#u32,4#u32]),([1#u32,2147483648#u32],[0#u32,2#u32,2#u32])] := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [before,record_groups.FDE_GROUP,FdeGroup.new,bald_gc_pre.FdeId.from_usize_unchecked,PreparedFileExample.top,PreparedFileExample.words,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,files,object,symbol,header,frames,highest,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  · exact ⟨by simp [vec_val],by simp [vec_val],by simp [vec_val],by simp [vec_val],by simp [vec_val]⟩

theorem of_both {P : bald_input_types.ObjectFile → Prop} (h : ∀ k, P (object k)) : ∀ o ∈ files.val, P o := by
  rw [show files.val = [object 17#u8,object 81#u8] by simp [files]]
  intro o mem
  rcases List.mem_pair.mp mem with rfl | rfl <;> exact h _
theorem fine (k) : AssembledTables.Fine (σ := Unit) () (object k) := ⟨cold _,sound k,fun si _ => under k si⟩

/-- **Both files are scanned once**, and two pins and the group of the second file's record are there. -/
theorem all_known : ∃ pre w0 w1 words0 words1 records0 records1, precompute (σ := Unit) .alone () () files = ok (.Ok pre) ∧
    AssembledTables.Known pre 0 (object 17#u8) w0 words0 records0 ∧ AssembledTables.Known pre 1 (object 81#u8) w1 words1 records1 ∧
    pre.pinned.val.length = 2 ∧ pre.fde_groups.val.length = 1 := by
  obtain ⟨pre,run,pins,groups,-⟩ := ran
  have files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]
  obtain ⟨ws,len,known,-,-⟩ := AssembledTables.precomputed (by rw [files_]; decide) (of_both fine) run
  rw [files_] at len
  obtain ⟨w0,w1,rfl⟩ := List.length_eq_two.mp len
  obtain ⟨a,b,one⟩ := known 0 (object 17#u8) w0 (by rw [files_]; rfl) rfl
  obtain ⟨c,d,two⟩ := known 1 (object 81#u8) w1 (by rw [files_]; rfl) rfl
  exact ⟨pre,w0,w1,a,c,b,d,run,one,two,pins,groups⟩

#print axioms all_known
end AssembledTablesExample
