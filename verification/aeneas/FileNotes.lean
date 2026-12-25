import ProgramNotes
import ScanFile
/-! What the scan of a whole file notes: what its loaded sections ask for, in their order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Scan.Loop
open Scan.Forms Scan.Static Imports bald_reloc_scan_loop bald_reloc_records bald_layout_placement
open bald_got_key (GotEntry)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem Grows.none {a : Demands} {k n : Nat} (h : Honest a) (room : Room a (n + k)) : Grows [] [] [] [] [] k a a := by
  obtain ⟨g,u,w,n,r,c,f,s⟩ := room
  exact ⟨h,by simp,by simp,by simp,by simp,by simp,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Grows.trans {u v : List (Id × ImportKind)} {p q : List GotEntry} {e f : List bald_input_types.SectionRelocationId} {i j s t : List bald_got_key.GotTarget} {k l : Nat} {a b c : Demands} (x : Grows u p e i s k a b) (y : Grows v q f j t l b c) :
    Grows (u ++ v) (p ++ q) (e ++ f) (i ++ j) (s ++ t) l a c where
  honest := y.honest
  uses z := by rw [y.uses,x.uses,List.mem_append,or_assoc]
  got := by rw [y.got,x.got,List.append_assoc]
  words := by rw [y.words,x.words,List.append_assoc]
  ifuncs := by rw [y.ifuncs,x.ifuncs,List.append_assoc]
  stub := by rw [y.stub,x.stub,List.append_assoc]
  room := y.room

/-- What the scan reads about a section: its place, header, relocations and bytes, and what the section asks for. A section that the output drops,
merges or does not load asks for nothing. -/
structure Part (x : X86) (cx : FileCx) (places : ScanTargets) (rows : Relocations) (text : X86Section) (i : Std.Usize)
    (place : PlacementTarget) (head : bald_elf_abi.Shdr) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (left : Nat → Bool) (named stub : Nat → List bald_got_key.GotTarget) : Prop where
  get : ScanTargets.get places i = ok (some place)
  header : cx.obj.sections.val[i.val]? = some head
  /-- The parser of `.eh_frame` (place 1). -/
  frames : place = 1#u32 → ∀ a k, Honest a → Room a (count rows + k) →
    ∃ b, bald_reloc_scan_eh_x86_64.scan cx i a x.placements = ok (.Ok (),b) ∧ Grows (whole rows uses) (whole rows new) (whole rows (fields i.val left)) (whole rows named) (whole rows stub) k a b
  output : place ≠ 0#u32 → place ≠ 1#u32 → place ≠ 2#u32 → ∃ index flags,
    PlacementTarget.output_index place = ok index ∧ cx.common.section_flags.val[index.val]? = some flags ∧
      (flags &&& head.sh_flags &&& 2#u64 = 0#u64 → whole rows uses = [] ∧ whole rows new = [] ∧ whole rows (fields i.val left) = [] ∧ whole rows named = [] ∧ whole rows stub = [])
  dropped : place = 0#u32 ∨ place = 2#u32 → whole rows uses = [] ∧ whole rows new = [] ∧ whole rows (fields i.val left) = [] ∧ whole rows named = [] ∧ whole rows stub = []
  relocations : bald_input_types.ObjectFile.relas_for cx.obj i = ok (.Ok rows)
  bytes : X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i rows = ok (.Ok text)
  filled : head.sh_size ≠ 0#u64 ∨ count rows = 0
  loop : head.sh_flags &&& 2#u64 ≠ 0#u64 → ∀ a k, Honest a → Room a (count rows + k) →
    ∃ b, scan_relocations cx.has_ifuncs (target (σ := σ)) x cx i rows true text a = ok (.Ok (),x,text,b) ∧ Grows (whole rows uses) (whole rows new) (whole rows (fields i.val left)) (whole rows named) (whole rows stub) k a b

theorem part_notes (x : X86) (cx : FileCx) (once : cx.common.all_errors = false) (places : ScanTargets)
    (rows : Relocations) (text : X86Section) (i : Std.Usize) (place : PlacementTarget) (head : bald_elf_abi.Shdr)
    (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (left : Nat → Bool) (named stub : Nat → List bald_got_key.GotTarget)
    (at_ : Part x cx places rows text i place head uses new left named stub) (a : Demands) (k : Nat) (honest : Honest a) (room : Room a (count rows + k)) :
    ∃ b, scan_section (target (σ := σ)) x cx places i a = ok (.Ok (),x,b) ∧ Grows (whole rows uses) (whole rows new) (whole rows (fields i.val left)) (whole rows named) (whole rows stub) k a b := by
  have stay (h : whole rows uses = [] ∧ whole rows new = [] ∧ whole rows (fields i.val left) = [] ∧ whole rows named = [] ∧ whole rows stub = []) : Grows (whole rows uses) (whole rows new) (whole rows (fields i.val left)) (whole rows named) (whole rows stub) k a a := by rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]; exact Grows.none honest room
  have same (n : Std.U32) : PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq place n = ok (decide (place = n)) := by
    simp only [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq]
  have flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold scan_section
  simp only [at_.get,core.option.Option.unwrap,Result.ofOption,bind_ok,bind_tc_ok,DROPPED,MERGE_SEC,EH_FRAME_SEC,PlacementTarget.DROPPED,
    PlacementTarget.MERGE,PlacementTarget.EH_FRAME,same]
  by_cases dropped : place = 0#u32
  · exact ⟨a,by simp only [dropped,decide_true,ite_true],stay (at_.dropped (.inl dropped))⟩
  by_cases merged : place = 2#u32
  · exact ⟨a,by simp only [dropped,merged]; rfl,stay (at_.dropped (.inr merged))⟩
  by_cases frames : place = 1#u32
  · obtain ⟨b,run,grows⟩ := at_.frames frames a k honest room
    refine ⟨b,?_,grows⟩
    simp only [dropped,merged,frames]
    change X86.Insts.Bald_reloc_scan_loopRelocScanU8.eh_frame x cx i a = _
    simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.eh_frame,run,uncurry,bind_ok,bind_tc_ok]
  obtain ⟨index,flags,ri,is,quiet⟩ := at_.output dropped frames merged
  have out : Slice.index_usize cx.common.section_flags index = ok flags := by
    have lt := (List.getElem?_eq_some_iff.mp is).1
    obtain ⟨y,ry,vy⟩ := Straight.result (Slice.index_usize_spec cx.common.section_flags index lt)
    rw [ry,vy,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans is)]
  have own : Slice.index_usize cx.obj.sections i = ok head := by
    have lt := (List.getElem?_eq_some_iff.mp at_.header).1
    obtain ⟨y,ry,vy⟩ := Straight.result (Slice.index_usize_spec cx.obj.sections i lt)
    rw [ry,vy,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_.header)]
  by_cases loaded : flags &&& head.sh_flags &&& 2#u64 = 0#u64
  · refine ⟨a,?_,stay (quiet loaded)⟩
    simp only [dropped,merged,frames,decide_false,Bool.false_eq_true,ite_false,ri,out,own,flag,lift,bind_ok,bind_tc_ok,quiet_debug,loaded,
      bne_self_eq_false]
  have some_ : (flags &&& head.sh_flags &&& 2#u64 != 0#u64) = true := bne_iff_ne.mpr loaded
  have alloc_ : head.sh_flags &&& 2#u64 ≠ 0#u64 := by
    intro zero
    apply loaded
    have : flags &&& head.sh_flags &&& 2#u64 = flags &&& (head.sh_flags &&& 2#u64) := UScalar.eq_of_val_eq (by simp only [UScalar.val_and,Nat.and_assoc])
    rw [this,zero]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_zero _)
  obtain ⟨b,run,grows,kept⟩ : ∃ b, scan_relocations cx.has_ifuncs (target (σ := σ)) x cx i rows true text a = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields i.val left)) (whole rows named) (whole rows stub) k a b ∧ (count rows = 0 → b = a) := by
    by_cases none_ : count rows = 0
    · obtain ⟨y,s,b,run,sy,ss,sb⟩ := scan_keeps cx.has_ifuncs (target (σ := σ)) cx i rows true head at_.header alloc_ once (fun _ y s b => y = x ∧ s = text ∧ b = a)
        (fun _ _ _ k h => by omega) x text a ⟨rfl,rfl,rfl⟩
      subst sy sb
      exact ⟨b,by rw [run,ss],stay (by simp [whole,none_]),fun _ => rfl⟩
    · obtain ⟨b,run,grows⟩ := at_.loop alloc_ a k honest room
      exact ⟨b,run,grows,fun h => absurd h none_⟩
  have copied : ((head.sh_size != 0#u64) || decide (alloc.vec.Vec.len b.absolute = alloc.vec.Vec.len a.absolute)) = true := by
    rcases at_.filled with some_ | none_
    · simp [some_]
    · simp [kept none_]
  refine ⟨b,?_,grows⟩
  cases ifs : cx.has_ifuncs
  all_goals
    rw [ifs] at run
    simp only [dropped,merged,frames,decide_false,Bool.false_eq_true,ite_false,ite_true,ri,out,own,flag,lift,bind_ok,bind_tc_ok,quiet_debug,some_,
      at_.relocations,at_.bytes,core.result.Result.Insts.CoreOpsTry.branch,ifs,scan_relocations_with_ifuncs,run,uncurry,anyhow.__private.not,
      Bool.Insts.Anyhow__privateNotBool.not,copied,Bool.not_true]

/-- **A whole file.** The scan of the sections from `first` to `last` adds exactly the uses and slots of these sections, in their order. -/
theorem file_notes (x : X86) (cx : FileCx) (once : cx.common.all_errors = false) (places : ScanTargets)
    (rows : Nat → Relocations) (text : Nat → X86Section) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices places = ok all) (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (uses : Nat → Nat → List (Id × ImportKind)) (new : Nat → Nat → List GotEntry) (left : Nat → Nat → Bool) (named stub : Nat → Nat → List bald_got_key.GotTarget)
    (parts : ∀ i : Std.Usize, first.val ≤ i.val → i.val < last.val → ∃ place head, Part x cx places (rows i.val) (text i.val) i place head (uses i.val) (new i.val) (left i.val) (named i.val) (stub i.val))
    (out : Demands) (honest : Honest out) (room : Room out (total rows last.val)) :
    ∃ b, scan_sections (target (σ := σ)) x cx places ⟨first,last⟩ out = ok (.Ok (),x,b) ∧
      Grows ((List.range' first.val (last.val - first.val)).flatMap fun i => whole (rows i) (uses i))
        ((List.range' first.val (last.val - first.val)).flatMap fun i => whole (rows i) (new i))
        ((List.range' first.val (last.val - first.val)).flatMap fun i => whole (rows i) (fields i (left i)))
        ((List.range' first.val (last.val - first.val)).flatMap fun i => whole (rows i) (named i))
        ((List.range' first.val (last.val - first.val)).flatMap fun i => whole (rows i) (stub i)) 0 out b := by
  have a : massert (first ≤ last) = ok () := Straight.holds _ range.1
  have b : massert (last ≤ all.end) = ok () := Straight.holds _ range.2
  suffices go : ∀ k, ∀ (i : Std.Usize) a, first.val ≤ i.val → i.val + k = last.val → Honest a → Room a (total rows last.val - total rows i.val) →
      ∃ b, scan_sections_loop1 (target (σ := σ)) cx ⟨i,last⟩ x cx.file cx.shared cx.has_ifuncs places a = ok (x,b,none) ∧
        Grows ((List.range' i.val k).flatMap fun i => whole (rows i) (uses i)) ((List.range' i.val k).flatMap fun i => whole (rows i) (new i))
          ((List.range' i.val k).flatMap fun i => whole (rows i) (fields i (left i)))
          ((List.range' i.val k).flatMap fun i => whole (rows i) (named i)) ((List.range' i.val k).flatMap fun i => whole (rows i) (stub i)) 0 a b by
    obtain ⟨g0,u0,w0,n0,r0,c0,f0,s0⟩ := room
    obtain ⟨c,run,grows⟩ := go (last.val - first.val) first out (Nat.le_refl _) (by omega) honest ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    refine ⟨c,?_,grows⟩
    unfold scan_sections
    simp only [a,indices,b,once,run,uncurry,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  intro k
  induction k with
  | zero =>
    intro i a _ at_ h room
    refine ⟨a,?_,Grows.none (n := total rows last.val - total rows i.val) h room⟩
    unfold scan_sections_loop1
    refine LoopRounds.last ?_
    simp only [scan_sections_loop1.body,range_stop i last (by omega),uncurry,bind_ok,bind_tc_ok]
  | succ k ih =>
    intro i a low at_ h room
    have lt : i.val < last.val := by omega
    have next := total_succ rows i.val
    have most := total_mono rows (show i.val + 1 ≤ last.val by omega)
    obtain ⟨place,head,part⟩ := parts i low lt
    obtain ⟨b,run,grows⟩ := part_notes x cx once places (rows i.val) (text i.val) i place head _ _ _ _ _ part a (total rows last.val - total rows (i.val + 1)) h
      (by rw [show count (rows i.val) + (total rows last.val - total rows (i.val + 1)) = total rows last.val - total rows i.val by omega]; exact room)
    obtain ⟨j,vj,step⟩ := range_next i last lt
    obtain ⟨c,rest,more⟩ := ih j b (by omega) (by omega) grows.honest (by rw [vj]; exact grows.room)
    refine ⟨c,?_,by rw [List.range'_succ,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]; rw [vj] at more; exact grows.trans more⟩
    unfold scan_sections_loop1 at rest ⊢
    refine (LoopRounds.more ?_).trans rest
    simp only [scan_sections_loop1.body,step,run,uncurry,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch]

/-- What one relocation asks for is among the notes. -/
structure Recorded (uses : List (Id × ImportKind)) (new : List GotEntry) (left : List bald_input_types.SectionRelocationId) (named stub : List bald_got_key.GotTarget)
    (b : Demands) : Prop where
  uses : ∀ y ∈ uses, y ∈ b.imports.val
  new : ∀ y ∈ new, y ∈ b.got.val
  /-- The loader may have to write the field. -/
  left : ∀ y ∈ left, y ∈ b.absolute.val
  named : ∀ y ∈ named, y ∈ b.ifunc_targets.val
  stub : ∀ y ∈ stub, y ∈ (b.canonical_ifuncs.map (·.val)).getD []

/-- **The notes of a file hold what each of its relocations asks for.** -/
theorem file_noted (x : X86) (cx : FileCx) (once : cx.common.all_errors = false) (places : ScanTargets)
    (rows : Nat → Relocations) (text : Nat → X86Section) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices places = ok all) (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (uses : Nat → Nat → List (Id × ImportKind)) (new : Nat → Nat → List GotEntry) (left : Nat → Nat → Bool) (named stub : Nat → Nat → List bald_got_key.GotTarget)
    (parts : ∀ i : Std.Usize, first.val ≤ i.val → i.val < last.val → ∃ place head, Part x cx places (rows i.val) (text i.val) i place head (uses i.val) (new i.val) (left i.val) (named i.val) (stub i.val))
    (out : Demands) (honest : Honest out) (room : Room out (total rows last.val)) :
    ∃ b, scan_sections (target (σ := σ)) x cx places ⟨first,last⟩ out = ok (.Ok (),x,b) ∧
      ∀ i, first.val ≤ i → i < last.val → ∀ k < count (rows i), Recorded (uses i k) (new i k) (fields i (left i) k) (named i k) (stub i k) b := by
  obtain ⟨b,run,grows⟩ := file_notes x cx once places rows text first last all indices range uses new left named stub parts out honest room
  refine ⟨b,run,fun i low high k lt => ?_⟩
  have within {α : Type} (f : Nat → Nat → List α) {y : α} (mem : y ∈ f i k) : y ∈ (List.range' first.val (last.val - first.val)).flatMap fun i => whole (rows i) (f i) :=
    List.mem_flatMap.mpr ⟨i,List.mem_range'_1.mpr ⟨low,by omega⟩,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr lt,mem⟩⟩
  refine ⟨fun y m => (grows.uses y).mpr (.inr (within uses m)),fun y m => ?_,fun y m => ?_,fun y m => ?_,fun y m => ?_⟩
  · rw [grows.got]; exact List.mem_append_right _ (within new m)
  · rw [grows.words]; exact List.mem_append_right _ (within (fun i => fields i (left i)) m)
  · rw [grows.ifuncs]; exact List.mem_append_right _ (within named m)
  · rw [grows.stub]; exact List.mem_append_right _ (within stub m)

#print axioms file_notes
#print axioms file_noted
end Scan.Loop
