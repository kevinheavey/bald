import ScanLoop

/-! The scan of a whole file in a static link at fixed addresses. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop bald_reloc_records bald_layout_placement
variable {σ : Type} [Foreign σ] [Calls σ]

theorem range_stop (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem range_next (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

/-- The relocations before section `n`. -/
def total (rows : Nat → Relocations) (n : Nat) : Nat := ((List.range n).map fun i => count (rows i)).sum

theorem total_succ (rows : Nat → Relocations) (n : Nat) : total rows (n + 1) = total rows n + count (rows n) := by
  simp [total,List.range_succ]

theorem total_mono (rows : Nat → Relocations) {m n : Nat} (h : m ≤ n) : total rows m ≤ total rows n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_succ]; omega

/-- A scan that asks for no slot, and notes at most `n` sites. -/
def Within (n : Nat) (a b : demands.Demands) : Prop :=
  b.got = a.got ∧ b.absolute.val.length ≤ a.absolute.val.length + n ∧ noted b ≤ noted a + n

/-- What the scan reads about a section: its place, header, relocations and bytes.
The parser of `.eh_frame` (place 1) asks for no slot. -/
structure Placed (x : X86) (cx : FileCx) (places : ScanTargets) (rows : Relocations) (text : X86Section) (i : Std.Usize)
    (place : PlacementTarget) (head : bald_elf_abi.Shdr) : Prop where
  get : ScanTargets.get places i = ok (some place)
  header : cx.obj.sections.val[i.val]? = some head
  frames : place = 1#u32 → ∀ a, ∃ b, bald_reloc_scan_eh_x86_64.scan cx i a x.placements = ok (.Ok (),b) ∧ Within (count rows) a b
  output : place ≠ 0#u32 → place ≠ 1#u32 → place ≠ 2#u32 → ∃ index flags,
    PlacementTarget.output_index place = ok index ∧ cx.common.section_flags.val[index.val]? = some flags
  relocations : bald_input_types.ObjectFile.relas_for cx.obj i = ok (.Ok rows)
  bytes : X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i rows = ok (.Ok text)

theorem section_scan (x : X86) (first_ : x.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok x.classes)
    (cx : FileCx) (closed : Closed cx) (pic : cx.common.pic = false) (plain : cx.has_ifuncs = false)
    (once : cx.common.all_errors = false) (places : ScanTargets)
    (rows : Relocations) (text : X86Section) (i : Std.Usize) (place : PlacementTarget) (head : bald_elf_abi.Shdr)
    (at_ : Placed x cx places rows text i place head) (small : i.val < 2^32 ∧ count rows < 2^32)
    (room : text.bytes.val.length + 32 ≤ Std.Usize.max) (filled : head.sh_size ≠ 0#u64 ∨ count rows = 0)
    (accepted : head.sh_flags &&& 2#u64 ≠ 0#u64 → ∀ (k : Std.Usize) r, Relocations.get rows k = ok (some r) → Row cx text rows k r)
    (a : demands.Demands) (space : a.absolute.val.length + count rows ≤ Std.Usize.max) (space' : noted a + count rows ≤ Std.Usize.max) :
    ∃ b, scan_section (target (σ := σ)) x cx places i a = ok (.Ok (),x,b) ∧ Within (count rows) a b := by
  have stay : Within (count rows) a a := ⟨rfl,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  have same (n : Std.U32) : PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq place n = ok (decide (place = n)) := by
    simp only [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq]
  have flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold scan_section
  simp only [at_.get,core.option.Option.unwrap,Result.ofOption,bind_ok,bind_tc_ok,DROPPED,MERGE_SEC,EH_FRAME_SEC,PlacementTarget.DROPPED,
    PlacementTarget.MERGE,PlacementTarget.EH_FRAME,same]
  by_cases dropped : place = 0#u32
  · exact ⟨a,by simp only [dropped,decide_true,ite_true],stay⟩
  by_cases merged : place = 2#u32
  · exact ⟨a,by simp only [dropped,merged]; rfl,stay⟩
  by_cases frames : place = 1#u32
  · obtain ⟨b,run,within⟩ := at_.frames frames a
    refine ⟨b,?_,within⟩
    simp only [dropped,merged,frames]
    change X86.Insts.Bald_reloc_scan_loopRelocScanU8.eh_frame x cx i a = _
    simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.eh_frame,run,uncurry,bind_ok,bind_tc_ok]
  obtain ⟨index,flags,ri,is⟩ := at_.output dropped frames merged
  have out : Slice.index_usize cx.common.section_flags index = ok flags := by
    have lt := (List.getElem?_eq_some_iff.mp is).1
    obtain ⟨y,ry,vy⟩ := Straight.result (Slice.index_usize_spec cx.common.section_flags index lt)
    rw [ry,vy,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans is)]
  have own : Slice.index_usize cx.obj.sections i = ok head := by
    have lt := (List.getElem?_eq_some_iff.mp at_.header).1
    obtain ⟨y,ry,vy⟩ := Straight.result (Slice.index_usize_spec cx.obj.sections i lt)
    rw [ry,vy,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_.header)]
  by_cases loaded : flags &&& head.sh_flags &&& 2#u64 = 0#u64
  · refine ⟨a,?_,stay⟩
    simp only [dropped,merged,frames,decide_false,Bool.false_eq_true,ite_false,ri,out,own,flag,lift,bind_ok,bind_tc_ok,quiet_debug,loaded,
      bne_self_eq_false]
  have some_ : (flags &&& head.sh_flags &&& 2#u64 != 0#u64) = true := bne_iff_ne.mpr loaded
  have alloc_ : head.sh_flags &&& 2#u64 ≠ 0#u64 := by
    intro zero
    apply loaded
    have : flags &&& head.sh_flags &&& 2#u64 = flags &&& (head.sh_flags &&& 2#u64) := UScalar.eq_of_val_eq (by simp only [UScalar.val_and,Nat.and_assoc])
    rw [this,zero]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_zero _)
  obtain ⟨b,run,within,kept⟩ : ∃ b, scan_relocations false (target (σ := σ)) x cx i rows true text a = ok (.Ok (),x,text,b) ∧
      Within (count rows) a b ∧ (count rows = 0 → b = a) := by
    by_cases none_ : count rows = 0
    · obtain ⟨y,s,b,run,sy,ss,sb⟩ := scan_keeps false (target (σ := σ)) cx i rows true head at_.header alloc_ once (fun _ y s b => y = x ∧ s = text ∧ b = a)
        (fun _ _ _ k h => by omega) x text a ⟨rfl,rfl,rfl⟩
      subst sy sb
      exact ⟨b,by rw [run,ss],stay,fun _ => rfl⟩
    · obtain ⟨b,run,within⟩ := section_slots x first_ symbols absolute table text cx closed pic i rows head at_.header alloc_
        ⟨small.1,small.2⟩ room (accepted alloc_) a space space' once
      exact ⟨b,run,within,fun h => absurd h none_⟩
  have copied : ((head.sh_size != 0#u64) || decide (alloc.vec.Vec.len b.absolute = alloc.vec.Vec.len a.absolute)) = true := by
    rcases filled with some_ | none_
    · simp [some_]
    · simp [kept none_]
  refine ⟨b,?_,within⟩
  simp only [dropped,merged,frames,decide_false,Bool.false_eq_true,ite_false,ite_true,ri,out,own,flag,lift,bind_ok,bind_tc_ok,quiet_debug,some_,
    at_.relocations,at_.bytes,core.result.Result.Insts.CoreOpsTry.branch,plain,run,uncurry,anyhow.__private.not,
    Bool.Insts.Anyhow__privateNotBool.not,copied,Bool.not_true]

/-- In a static link at fixed addresses, Bald scans a file whose loaded
relocations the reference accepts without an error, and asks for no GOT slot. -/
theorem file_slots (x : X86) (first_ : x.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok x.classes)
    (cx : FileCx) (closed : Closed cx) (pic : cx.common.pic = false) (plain : cx.has_ifuncs = false)
    (once : cx.common.all_errors = false) (places : ScanTargets)
    (rows : Nat → Relocations) (text : Nat → X86Section) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices places = ok all) (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (placed : ∀ i : Std.Usize, first.val ≤ i.val → i.val < last.val → ∃ place head,
      Placed x cx places (rows i.val) (text i.val) i place head ∧ (head.sh_size ≠ 0#u64 ∨ count (rows i.val) = 0) ∧
      (head.sh_flags &&& 2#u64 ≠ 0#u64 → ∀ (k : Std.Usize) r, Relocations.get (rows i.val) k = ok (some r) → Row cx (text i.val) (rows i.val) k r))
    (small : last.val ≤ 2^32 ∧ ∀ i < last.val, count (rows i) < 2^32) (room : ∀ i < last.val, (text i).bytes.val.length + 32 ≤ Std.Usize.max)
    (out : demands.Demands) (space : out.absolute.val.length + total rows last.val ≤ Std.Usize.max)
    (space' : noted out + total rows last.val ≤ Std.Usize.max) :
    ∃ b, scan_sections (target (σ := σ)) x cx places ⟨first,last⟩ out = ok (.Ok (),x,b) ∧ b.got = out.got := by
  have a : massert (first ≤ last) = ok () := Straight.holds _ range.1
  have b : massert (last ≤ all.end) = ok () := Straight.holds _ range.2
  suffices go : ∀ k, ∀ (i : Std.Usize) a, first.val ≤ i.val → i.val + k = last.val → Within (total rows i.val) out a →
      ∃ b, scan_sections_loop1 (target (σ := σ)) cx ⟨i,last⟩ x cx.file cx.shared cx.has_ifuncs places a = ok (x,b,none) ∧ b.got = out.got by
    obtain ⟨c,run,got⟩ := go (last.val - first.val) first out (Nat.le_refl _) (by omega) ⟨rfl,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    refine ⟨c,?_,got⟩
    unfold scan_sections
    simp only [a,indices,b,once,run,uncurry,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  intro k
  induction k with
  | zero =>
    intro i a _ at_ now
    refine ⟨a,?_,now.1⟩
    unfold scan_sections_loop1
    refine LoopRounds.last ?_
    simp only [scan_sections_loop1.body,range_stop i last (by omega),uncurry,bind_ok,bind_tc_ok]
  | succ k ih =>
    intro i a low at_ now
    obtain ⟨got,words,names⟩ := now
    have lt : i.val < last.val := by omega
    have next := total_succ rows i.val
    have most := total_mono rows (show i.val + 1 ≤ last.val by omega)
    obtain ⟨place,head,sec,filled,accepted⟩ := placed i low lt
    obtain ⟨b,run,g,w,n⟩ := section_scan x first_ symbols absolute table cx closed pic plain once places (rows i.val) (text i.val) i place head sec
      ⟨by omega,small.2 i.val lt⟩ (room i.val lt) filled accepted a (by omega) (by omega)
    obtain ⟨j,vj,step⟩ := range_next i last lt
    obtain ⟨c,rest,done_⟩ := ih j b (by omega) (by omega) ⟨g.trans got,by rw [vj]; omega,by rw [vj]; omega⟩
    refine ⟨c,?_,done_⟩
    unfold scan_sections_loop1 at rest ⊢
    refine (LoopRounds.more ?_).trans rest
    simp only [scan_sections_loop1.body,step,run,uncurry,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms file_slots
end Scan.Static
