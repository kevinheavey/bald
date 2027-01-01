import ReplayScan

/-! The assumptions of `parallel_exact` can hold together. Here is an object with two loaded sections, for which they are proved, in a world
whose foreign functions do what `Under` says. The two scans run, one chunk for each section, and so does `replay`. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanRows ScanSection FileScan ChunkTables WriterTables ReplayTables SymbolEdge
namespace ReplayWitness

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

def earlier (a b : bald_elf_abi.Rela) : Bool := a.r_offset.val ≤ b.r_offset.val

/-- Section 0 refers to symbols 1 and 3, and section 1 to 3. No section is an `.eh_frame`, so none has to give its bytes. The sort is one for tables in
the long format, and this object has no other. -/
instance : Calls Unit where
  function0 := by intros; exact fail .undef -- size_of
  function1 := by intros; exact fail .undef -- align_of
  function2 := by intros; exact fail .undef -- needs_drop
  function3 := by intros; exact fail .undef -- fmt
  function4 := by intros; exact fail .undef -- fmt
  function5 := by intros; exact fail .undef -- new
  function6 := by intros; exact fail .undef -- into_inner
  function7 := by intros; exact fail .undef -- store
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
  function24 := fail .undef -- current_num_threads
  function25 _ i := ok (.Ok (.Full (if i = 0#usize then .from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac)
    else .from [⟨20#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac))))
  function26 t v := match t with
    | .Full rows => ok (.Full (.from (rows.val.mergeSort earlier) (by simp)),v)
    | _ => fail .undef
  function27 _ _ _ _ := ok none -- frame_run
  function28 _ _ := fail .undef
  function29 s _ := ok s
  function30 _ _ _ _ := ok () -- record_gcpre
  function31 _ _ := ok none -- gcpre
  function32 _ := ok () -- read

def symbol (section_ : Std.U16) : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,section_,0#u64,0#u64⟩
def header : bald_elf_abi.Shdr := ⟨0#u32,1#u32,2#u64,0#u64,0#u64,32#u64,0#u32,0#u32,1#u64,0#u64⟩

def file : bald_input_types.ObjectFile :=
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from [header,header] (by simp; scalar_tac),.new _,
    .from [symbol 0#u16,symbol 1#u16,symbol 65535#u16,symbol 1#u16] (by simp; scalar_tac),.new _,
    .from [0#u32,0#u32,70000#u32,0#u32] (by simp; scalar_tac),3#usize,none,(),.new _,(),3#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.new _,.from [(49#u8 : Std.U8),49#u8] (by simp; scalar_tac),0#u64,(),0#u64,false,(),false,false,false,false,
    .new _,.new _,.new _,none⟩

private theorem symbols_are : file.symbols.val = [symbol 0#u16,symbol 1#u16,symbol 65535#u16,symbol 1#u16] := by simp [file]
private theorem rows_are : file.shndx_ext.val = [0#u32,0#u32,70000#u32,0#u32] := by simp [file]

theorem sound : Sound file where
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

theorem under (si : Std.Usize) : Under file si where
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
  reader data _ load := by simp [bald_input_types.ObjectFile.section_bytes,Calls.function28] at load

/-- Tables with room for more than the two sections have. -/
def empty : bald_gc_pre.Writers :=
  ⟨⟨.from [9#u32,9#u32,9#u32] (by simp; scalar_tac),0#usize⟩,
    ⟨.from [(9#u32 : Std.U32),9#u32,9#u32,9#u32] (by simp; scalar_tac),0#usize⟩,
    ⟨.from [0#u64] (by simp; scalar_tac),4#usize⟩,⟨.from [0#u64] (by simp; scalar_tac),2#usize⟩,.new _,.new _,.new _⟩

private theorem fresh : Fresh empty := by constructor <;> simp [empty]

/-- **Whatever chunks this object is scanned in, `parallel_exact` speaks of them.** Its other assumptions are proved here. -/
theorem replay_holds {w : bald_gc_pre.Writers} (chunks : Replayed file 0#usize empty 2#usize w) :
    ∃ rows f, Scanned file 2 0 ([],none_) (rows,f) ∧ Fills w (rows,f) ∧ AllCovered file rows f :=
  parallel_exact sound rfl (by simp) (fun si _ => under si) fresh chunks

private def chunk (start stop : Std.Usize) (w : bald_gc_pre.Writers) : Result bald_gc_pre.Writers := do
  let made ← scan_chunk file ⟨start,stop⟩
  match made with
  | .Ok c => do let (w,_) ← bald_gc_pre.replay c w; ok w
  | .Err _ => fail .panic

-- A chunk for each section returns: where their edges start, the edges, and the bits of the global and of both sections.
#guard (match (do let w ← chunk 0#usize 1#usize empty; chunk 1#usize 2#usize w).match with
  | .ok w => some (w.offsets.offsets.val.map (·.val),w.edges.edges.val.map (UScalar.val (ty := .U32)),
      w.referenced.words.val.map (·.val),w.collectable.words.val.map (·.val))
  | _ => none) = some ([0,2,9],[1,2147483651,2147483651,9],[8],[3])

#print axioms replay_holds
end ReplayWitness
