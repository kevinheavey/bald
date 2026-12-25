import EhSites
import LibraryNotes
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan of `.eh_frame` notes: for each relocation the uses of symbols, the GOT slots and the fields for the loader that it asks for. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
open bald_reloc_scan_eh (EhSection)
open bald_reloc_scan_eh_x86_64 (Dead)
open bald_eh_frame_policy (ConvertedFields)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The fields with an address, and those with a distance. -/
def absolutes : List Nat := [1,10,11,12]
def distances : List Nat := [2,4,13,24]

/-- The byte with this offset lies in one of the ranges. -/
def Covered (ranges : List (core.ops.range.Range Std.U64)) (o : Nat) : Prop := ∃ x ∈ ranges, x.start.val ≤ o ∧ o < x.end.val

/-- The writer drops the record of a relocation: in LLD mode a record that describes code which the output leaves out, and in GNU mode, where only loads
from the GOT are looked at, any record of a section without a live one. -/
def Gone (cx : FileCx) (ranges : List (core.ops.range.Range Std.U64)) (all : Bool) (r : bald_elf_abi.Rela) : Prop :=
  if cx.common.lld = true then Covered ranges r.r_offset.val else all = true ∧ (row r).code = 9

/-- What the scan of one section finds out about it: which records the writer drops, and which of its 64-bit addresses GNU mode turns into distances
(`changed`). `Good` says that the answers kept from one relocation to the next are right. -/
structure Facts (cx : FileCx) (shndx : Std.Usize) (rows : Relocations) (places : bald_layout_placement.ScanTargets) (ranges : alloc.vec.Vec (core.ops.range.Range Std.U64))
    (all : Bool) (changed : bald_elf_abi.Rela → Bool) (Good : ConvertedFields → Prop) : Prop where
  live : cx.common.lld = true → bald_reloc_scan_eh_x86_64.dropped.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeU64.call_once (cx,shndx,rows) () = ok ranges
  sorted : ranges.val.Pairwise (fun a b => a.end.val ≤ b.start.val)
  forward : ∀ x ∈ ranges.val, x.start.val ≤ x.end.val
  records : cx.common.lld = false → bald_reloc_scan_eh_x86_64.all_dropped cx shndx rows places = ok all
  start : ∃ s, ConvertedFields.new shndx = ok s ∧ Good s
  own : ∃ l, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice bald_input_types.GlobalId)) cx.common.resolution.file_globals (UScalar.cast .Usize cx.file) = ok l ∧
    ∀ s, Good s → ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (row r).code = 1 →
      ∃ s', ConvertedFields.contains s cx.obj r cx.common.resolution l = ok (.Ok (changed r),s') ∧ Good s'

/-- The symbol, if it is a global one, moves with the image. -/
def Moves (cx : FileCx) (n : Nat) : Prop := ∀ (si : Std.Usize) g, si.val = n → FileCx.global cx si = ok (some g) →
  ∀ f, cx.global_flags.val[g.val]? = some f → f &&& 14#u8 ≠ 2#u8

/-- What one relocation of `.eh_frame` asks for: uses of symbols, slots, and whether the loader writes its field. -/
inductive Framed (cx : FileCx) (gone : bald_elf_abi.Rela → Prop) (changed : bald_elf_abi.Rela → Bool) (r : bald_elf_abi.Rela) :
    List (Id × ImportKind) → List GotEntry → Bool → Prop
  | dropped : gone r → Framed cx gone changed r [] [] false
  /-- A type without a field. -/
  | other : (row r).code ∉ 9 :: absolutes ++ distances → Framed cx gone changed r [] [] false
  /-- The address of a symbol of the image, or its distance. In a position-independent image, an address has to become a distance. -/
  | own : Inside cx (row r).symbol → (row r).symbol < cx.obj.symbols.val.length → (row r).code ∈ absolutes ++ distances → ((row r).code ∈ distances → cx.common.pic = true → Moves cx (row r).symbol) →
      ((row r).code ∈ absolutes → cx.common.pic = true → cx.common.lld = false ∧ (row r).code = 1 ∧ changed r = true) → Framed cx gone changed r [] [] false
  /-- An address that the loader changes, which only GNU mode allows. -/
  | word : Inside cx (row r).symbol → (row r).code = 1 → cx.common.pic = true → cx.common.lld = false → changed r = false →
      (∀ z : Site, z.cx = cx → z.rela = r → Site.moves z = ok true) → Framed cx gone changed r [] [] true
  /-- The address of a symbol that the loader binds, which only GNU mode allows. -/
  | symbolic {g f} : Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 1#u8 ≠ 0#u8 → (row r).code = 1 → cx.common.pic = true → cx.common.lld = false →
      changed r = false → Framed cx gone changed r [(g,.AbsRef)] [] true
  /-- A library's symbol in an executable, which gets a fixed address. -/
  | fixed {g f} : ¬gone r → Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 8#u8 ≠ 0#u8 → f &&& 32#u8 = 0#u8 → cx.shared = false →
      (row r).code ∈ distances ∨ (row r).code ∈ absolutes ∧ cx.common.pic = false → Framed cx gone changed r [(g,.Direct),(g,.AbsRef)] [] false
  /-- A weak name without a definition, at fixed addresses. -/
  | missing {g f} : Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 8#u8 = 0#u8 → cx.shared = false → cx.common.pic = false →
      (row r).code ∈ absolutes ++ distances → Framed cx gone changed r [] [] false
  /-- A pointer to a slot with the address of a symbol of the image. -/
  | held {t} : ¬gone r → Inside cx (row r).symbol → Target cx r t → (row r).code = 9 → (row r).symbol < cx.obj.symbols.val.length → Framed cx gone changed r [] [.Addr t] false
  /-- A pointer to a slot that the loader fills. -/
  | slot {g} : ¬gone r → Names cx r g → Shared cx g → (row r).code = 9 → (row r).symbol < cx.obj.symbols.val.length →
      Framed cx gone changed r [(g,.Got)] [.Addr (.Global g)] false

theorem field_exact (t : Std.U32) : bald_reloc_scan_eh_x86_64.field t =
    ok (if t.val ∈ absolutes then .Absolute else if t.val ∈ distances then .PcRelative else .Other) := by
  have of (n : Std.U32) (h : t.val = n.val) : t = n := UScalar.eq_of_val_eq h
  by_cases a : t.val ∈ absolutes
  · rw [ite_eq_left a]
    simp only [absolutes,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with h | h | h | h
    · rw [of 1#u32 h]; rfl
    · rw [of 10#u32 h]; rfl
    · rw [of 11#u32 h]; rfl
    · rw [of 12#u32 h]; rfl
  rw [ite_eq_right a]
  by_cases d : t.val ∈ distances
  · rw [ite_eq_left d]
    simp only [distances,List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with h | h | h | h
    · rw [of 2#u32 h]; rfl
    · rw [of 4#u32 h]; rfl
    · rw [of 13#u32 h]; rfl
    · rw [of 24#u32 h]; rfl
  rw [ite_eq_right d]
  unfold bald_reloc_scan_eh_x86_64.field
  split
  all_goals first
    | rfl
    | exact absurd (by decide) a
    | exact absurd (by decide) d

/-- What the scan keeps from one relocation to the next. -/
def Kept (shndx : Std.Usize) (Good : ConvertedFields → Prop) (e : EhSection) : Prop := e.shndx = shndx ∧ Good e.relative_fields

def Known (ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)) (all : Bool) (d : Dead) : Prop := (d.all = none ∨ d.all = some all) ∧ (d.ranges = none ∨ d.ranges = some ranges)

theorem at_exact {rows : Relocations} {i : Std.Usize} {r : bald_elf_abi.Rela} (here : Relocations.get rows i = ok (some r)) : Relocations.at rows i = ok r := by
  simp only [Relocations.at,here,core.option.Option.expect,Result.ofOption,bind_ok,bind_tc_ok]

theorem Names.seen {cx : FileCx} {r : bald_elf_abi.Rela} {g : Id} {f : Std.U8} (names : Names cx r g) (at_ : cx.global_flags.val[g.val]? = some f) (shndx : Std.Usize) (rows : Relocations)
    (i : Std.Usize) : Seen ⟨cx,shndx,rows,i,r,true⟩ (some g) f := seen_name ⟨cx,shndx,rows,i,r,true⟩ names at_

/-- A relocation that is no load from the GOT. -/
theorem field_notes {cx : FileCx} {shndx : Std.Usize} {rows : Relocations} {places : bald_layout_placement.ScanTargets} {ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)}
    {all : Bool} {changed : bald_elf_abi.Rela → Bool} {Good : ConvertedFields → Prop} (facts : Facts cx shndx rows places ranges all changed Good) (listed_ : Listed cx)
    (machine : cx.obj.e_machine.val = 62) (i : Std.Usize) (r : bald_elf_abi.Rela) (here : Relocations.get rows i = ok (some r)) (small : shndx.val < 2^32 ∧ i.val < 2^32)
    {uses : List (Id × ImportKind)} {new : List GotEntry} {left : Bool} (gone : bald_elf_abi.Rela → Prop) (framed : Framed cx gone changed r uses new left) (alive : ¬gone r)
    (load : (row r).code ≠ 9) (global : (row r).symbol < cx.obj.symbols.val.length → Site.gidx ⟨cx,shndx,rows,i,r,true⟩ ≠ ok none ∨ (row r).code ∉ distances) (t : Std.U32) (rt : bald_elf_abi.Rela.rtype r = ok t) (vt : t.val = (row r).code)
    (e : EhSection) (kept : Kept shndx Good e) (a : Demands) (h : Honest a) (space : a.absolute.val.length < Std.Usize.max) (room : a.imports.val.length + 1 < Std.Usize.max)
    (relaxed : a.relaxed_imports.val.length < Std.Usize.max) (names : Std.U32 → Result String) :
    ∃ e' b, EhSection.relocation e cx rows i (if t.val ∈ absolutes then .Absolute else if t.val ∈ distances then .PcRelative else .Other) names a = ok (.Ok (),e',b) ∧
      Kept shndx Good e' ∧ Notes uses new (if left then [ident shndx.val i.val] else []) a b := by
  obtain ⟨place,good⟩ := kept
  subst place
  have is := at_exact here
  have apart : t.val ∈ absolutes → t.val ∉ distances := by
    have : ∀ n ∈ absolutes, n ∉ distances := by decide
    exact this _
  obtain ⟨g,f,s⟩ := seen ⟨cx,e.shndx,rows,i,r,true⟩ listed_.known
  have nothing : ∃ e' b, (ok (.Ok (),e,a) : Result (core.result.Result Unit anyhow.Error × EhSection × Demands)) = ok (.Ok (),e',b) ∧ Kept e.shndx Good e' ∧ Notes [] [] [] a b :=
    ⟨e,a,rfl,⟨rfl,good⟩,Notes.none h⟩
  have index : bald_input_types.FileId.index cx.file = ok (UScalar.cast .Usize cx.file) := by simp only [bald_input_types.FileId.index]
  obtain ⟨l,rl,contains⟩ := facts.own
  unfold EhSection.relocation
  simp only [is,bind_ok,bind_tc_ok]
  have abs62 (t : Std.U32) : bald_eh_frame_policy.absolute_cfi cx.obj.e_machine t = ok (decide (t = bald_elf_types.R_X86_64_64)) := by
    rw [show cx.obj.e_machine = 62#u16 from UScalar.eq_of_val_eq machine]; rfl
  have full (one : (row r).code = 1) : t = 1#u32 := UScalar.eq_of_val_eq (vt.trans one)
  have rtype : Site.rtype ⟨cx,e.shndx,rows,i,r,true⟩ = ok t := rt
  cases framed with
  | dropped gone_ => exact absurd gone_ alive
  | held _ _ _ code => exact absurd code load
  | slot _ _ _ code => exact absurd code load
  | other type_ =>
    have := vt ▸ type_
    have no : t.val ∉ absolutes := fun x => this (by simp [x])
    have no' : t.val ∉ distances := fun x => this (by simp [x])
    simp only [no,no',ite_false]
    exact nothing
  | own inside known type_ moves becomes =>
    have own := s.inside inside
    have run := own_absolute s own names a
    by_cases abs : t.val ∈ absolutes
    · simp only [abs,ite_true]
      by_cases p : cx.common.pic = true
      · obtain ⟨gnu,one,yes⟩ := becomes (vt ▸ abs) p
        obtain ⟨s',rs,good'⟩ := contains _ good i r here one
        refine ⟨{ e with relative_fields := s' },a,?_,⟨rfl,good'⟩,Notes.none h⟩
        simp only [p,gnu,index,rl,rs,yes,run,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,ite_true,Bool.false_eq_true,ite_false,not_true_eq_false,decide_false,Bool.not_true]
      · refine ⟨e,a,?_,⟨rfl,good⟩,Notes.none h⟩
        simp only [p,run,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · have dist : t.val ∈ distances := by
        rcases List.mem_append.mp type_ with x | x
        · exact absurd (vt ▸ x) abs
        · exact vt ▸ x
      have named : g ≠ none := by
        rintro rfl
        rcases global known with x | x
        · exact x s.global
        · exact x (vt ▸ dist)
      have moving : cx.common.pic = true → f &&& 14#u8 ≠ 2#u8 := by
        intro p
        obtain ⟨x,rfl⟩ := Option.ne_none_iff_exists'.mp named
        obtain ⟨u,ru,vu⟩ := symbol r
        have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
          rw [UScalar.cast_val_eq,← vu]
          exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
        have at_ := s.global
        simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok] at at_
        refine moves (vt ▸ dist) p _ x cast at_ f ?_
        have read := s.flags x rfl
        rw [← same_index x]
        unfold Slice.index_usize at read
        split at read
        · simp at read
        · rename_i y e; rw [show y = f by simpa using read] at e; simpa using e
      have run := own_distance s own named moving names a
      simp only [abs,dist,ite_false,ite_true,run,uncurry,bind_ok,bind_tc_ok]
      exact nothing
  | @word inside one pic gnu no slides =>
    have own := s.inside inside
    obtain ⟨id,rid⟩ : ∃ id, bald_input_types.SectionRelocationId.from_usize_unchecked e.shndx i = ok id := site_id e.shndx i small.1 small.2
    obtain rfl : id = ident e.shndx.val i.val := by have := rid.symm.trans (named_ e.shndx i small.1 small.2); simpa using this
    obtain ⟨v,b,push,run,notes⟩ := word_noted s (ident e.shndx.val i.val) a h space (by omega)
    obtain ⟨s',rs,good'⟩ := contains _ good i r here one
    have abs : t.val ∈ absolutes := by rw [vt,one]; decide
    refine ⟨{ e with relative_fields := s' },b,?_,⟨rfl,good'⟩,by simpa [own.1] using notes⟩
    simp only [abs,ite_true]
    simp only [pic,gnu,index,rl,rs,no,rtype,abs62,full one,bald_elf_types.R_X86_64_64,slides ⟨cx,e.shndx,rows,i,r,true⟩ rfl rfl,rid,push,run,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,
      Bool.false_eq_true,ite_false,not_false_eq_true,decide_true,ite_true]
  | @symbolic x f' named_by at_ bound one pic gnu no =>
    have s := named_by.seen at_ e.shndx rows i
    have rid := named_ e.shndx i small.1 small.2
    obtain ⟨v,b,push,run,notes⟩ := word_noted s (ident e.shndx.val i.val) a h space (by omega)
    obtain ⟨s',rs,good'⟩ := contains _ good i r here one
    have abs : t.val ∈ absolutes := by rw [vt,one]; decide
    have inter := s.interposable
    simp only [bound,ite_false] at inter
    obtain ⟨m,rm⟩ : ∃ m, Site.moves ⟨cx,e.shndx,rows,i,r,true⟩ = ok m := by
      obtain ⟨u,ru,_⟩ := symbol r
      simp only [Site.moves,s.global,Site.target,ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bald_reloc_scan.target_moves,bald_input_types.GlobalId.index,
        s.flags x rfl,GF.2.2.1,GF.2.2.2.1,lift,bind_ok,bind_tc_ok]
      exact ⟨_,rfl⟩
    refine ⟨{ e with relative_fields := s' },b,?_,⟨rfl,good'⟩,by simpa [bound] using notes⟩
    simp only [abs,ite_true]
    cases m
    all_goals simp only [pic,gnu,index,rl,rs,no,rtype,abs62,full one,bald_elf_types.R_X86_64_64,rm,inter,core.option.Option.is_some,Option.isSome,rid,push,run,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,not_false_eq_true,decide_true,ite_true]
  | @fixed x f' _ named_by at_ dynamic strong program type_ =>
    have s := named_by.seen at_ e.shndx rows i
    by_cases abs : t.val ∈ absolutes
    · have p : cx.common.pic = false := by
        rcases type_ with x | x
        · exact absurd (vt ▸ x) (apart abs)
        · exact x.2
      obtain ⟨b,run,adds⟩ := library_absolute s dynamic names a h room
      refine ⟨e,b,?_,⟨rfl,good⟩,adds_notes adds (by simp)⟩
      simp only [abs,ite_true,p,run,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · have dist : t.val ∈ distances := by
        rcases type_ with x | x
        · exact vt ▸ x
        · exact absurd (vt ▸ x.1) abs
      obtain ⟨b,run,notes⟩ := far_distance s program (.inl ⟨dynamic,strong⟩) names a h room
      refine ⟨e,b,?_,⟨rfl,good⟩,by simpa [dynamic] using notes⟩
      simp only [abs,dist,ite_false,ite_true,run,uncurry,bind_ok,bind_tc_ok]
  | @missing x f' named_by at_ static program p type_ =>
    have s := named_by.seen at_ e.shndx rows i
    by_cases abs : t.val ∈ absolutes
    · obtain ⟨b,run,notes⟩ := missing_absolute s static names a h relaxed
      refine ⟨e,b,?_,⟨rfl,good⟩,notes⟩
      simp only [abs,ite_true,p,run,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · have dist : t.val ∈ distances := by
        rcases List.mem_append.mp type_ with x | x
        · exact absurd (vt ▸ x) abs
        · exact vt ▸ x
      obtain ⟨b,run,notes⟩ := far_distance s program (.inr p) names a h room
      refine ⟨e,b,?_,⟨rfl,good⟩,by simpa [static] using notes⟩
      simp only [abs,dist,ite_false,ite_true,run,uncurry,bind_ok,bind_tc_ok]

/-- The search in the ranges of the dropped records. -/
theorem search_exact {ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)} (sorted : ranges.val.Pairwise (fun a b => a.end.val ≤ b.start.val))
    (forward : ∀ x ∈ ranges.val, x.start.val ≤ x.end.val) (o : Std.U64) : ∃ (at_ : Std.Usize) (b : Bool),
    core.slice.Slice.partition_point bald_reloc_scan_eh_x86_64.dropped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool (alloc.vec.Vec.deref ranges) o = ok at_ ∧
      core.option.Option.is_some_and bald_reloc_scan_eh_x86_64.dropped.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6RangeU64Bool ranges.val[at_.val]? o = ok b ∧
        (b = true ↔ Covered ranges.val o.val) := by
  let p := fun x : core.ops.range.Range Std.U64 => decide (o.val < x.end.val)
  let cut := ranges.val.findIdx p
  have most : cut ≤ ranges.val.length := List.findIdx_le_length
  have before (i : Nat) (hi : i < ranges.val.length) (lt : i < cut) : ranges.val[i].end.val ≤ o.val := by
    have := List.not_of_lt_findIdx lt
    simpa [p] using this
  have after (i : Nat) (hi : i < ranges.val.length) (ge : cut ≤ i) : o.val < ranges.val[i].end.val := by
    have at_ : p ranges.val[cut] = true := List.findIdx_getElem (w := by change cut < _; omega)
    have at_ : o.val < ranges.val[cut].end.val := by simpa [p] using at_
    rcases Nat.lt_or_eq_of_le ge with lt | rfl
    · have := List.pairwise_iff_getElem.mp sorted cut i (by omega) hi lt
      have := forward _ (List.getElem_mem hi)
      omega
    · exact at_
  have same : (alloc.vec.Vec.deref ranges).val = ranges.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨at_,find,is⟩ := Straight.result (core.slice.Slice.partition_point.spec bald_reloc_scan_eh_x86_64.dropped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool
    (alloc.vec.Vec.deref ranges) o cut (by rw [same]; exact most) (by
      intro i hi
      have hi : i < ranges.val.length := by rw [← same]; exact hi
      rw [show (alloc.vec.Vec.deref ranges).val[i] = ranges.val[i] by simp [alloc.vec.Vec.deref]]
      change ok (decide (ranges.val[i].end ≤ o),o) = _
      congr 2
      refine decide_eq_decide.mpr ⟨fun le => ?_,fun lt => ?_⟩
      · by_contra ge
        have := after i hi (by omega)
        have le : ranges.val[i].end.val ≤ o.val := le
        omega
      · exact before i hi lt))
  by_cases inside : cut < ranges.val.length
  · have there : ranges.val[at_.val]? = some ranges.val[cut] := by rw [is]; exact List.getElem?_eq_getElem inside
    refine ⟨at_,decide (ranges.val[cut].start.val ≤ o.val ∧ o.val < ranges.val[cut].end.val),find,?_,?_⟩
    · rw [there]
      simp only [core.option.Option.is_some_and,bald_reloc_scan_eh_x86_64.dropped.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6RangeU64Bool.call_once,core.ops.range.Range.contains]
      change (do
        let fromStart ← ok (decide (ranges.val[cut].start.val ≤ o.val))
        if (!fromStart) = true then ok false else ok (decide (o.val < ranges.val[cut].end.val))) = _
      by_cases x : ranges.val[cut].start.val ≤ o.val <;> simp [x]
    · rw [decide_eq_true_iff]
      refine ⟨fun h => ⟨_,List.getElem_mem inside,h⟩,?_⟩
      rintro ⟨x,mem,lo,hi⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
      have ge : cut ≤ j := by
        by_contra lt
        have := before j hj (by omega)
        omega
      have own := after cut inside (Nat.le_refl _)
      rcases Nat.lt_or_eq_of_le ge with lt | rfl
      · have := List.pairwise_iff_getElem.mp sorted cut j inside hj lt
        omega
      · exact ⟨lo,hi⟩
  · have there : ranges.val[at_.val]? = none := by rw [is]; exact List.getElem?_eq_none (by omega)
    refine ⟨at_,false,find,by rw [there]; rfl,?_⟩
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨x,mem,lo,hi⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have := before j hj (by omega)
    omega

/-- Whether LLD mode skips a relocation: its record is dropped, or it is a distance that asks for nothing. -/
theorem dropped_exact {cx : FileCx} {shndx : Std.Usize} {rows : Relocations} {places : bald_layout_placement.ScanTargets} {ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)}
    {all : Bool} {changed : bald_elf_abi.Rela → Bool} {Good : ConvertedFields → Prop} (facts : Facts cx shndx rows places ranges all changed Good) (lld : cx.common.lld = true)
    (i : Std.Usize) (r : bald_elf_abi.Rela) {g : Option Id} {f : Std.U8} (s : Seen ⟨cx,shndx,rows,i,r,true⟩ g f) (d : Dead) (known : Known ranges all d) :
    ∃ b d', bald_reloc_scan_eh_x86_64.dropped cx shndx rows i r d = ok (b,d') ∧ Known ranges all d' ∧
      (b = true → Covered ranges.val r.r_offset.val ∨ (row r).code ∈ distances ∧ f &&& 45#u8 = 4#u8) ∧ (b = false → ¬Covered ranges.val r.r_offset.val) := by
  obtain ⟨t,rt,vt⟩ := code r
  obtain ⟨at_,b,find,test,is⟩ := search_exact facts.sorted facts.forward r.r_offset
  have get : core.option.Option.get_or_insert_with bald_reloc_scan_eh_x86_64.dropped.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeU64 d.ranges (cx,shndx,rows) = ok (ranges,some) := by
    rcases known.2 with h | h
    · simp only [h,core.option.Option.get_or_insert_with,facts.live lld,bind_ok,bind_tc_ok]
    · simp only [h,core.option.Option.get_or_insert_with]
  have pick : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (core.ops.range.Range Std.U64)) (alloc.vec.Vec.deref ranges) at_ = ok ranges.val[at_.val]? := by
    have same : (alloc.vec.Vec.deref ranges).val = ranges.val := by simp [alloc.vec.Vec.deref]
    rw [← same]; rfl
  have known' : Known ranges all { d with ranges := some ranges } := ⟨known.1,.inr rfl⟩
  have rest : ∃ b' d', (do
      let (ranges,get_or_insert_with_back) ← core.option.Option.get_or_insert_with bald_reloc_scan_eh_x86_64.dropped.closure.Insts.CoreOpsFunctionFnOnceTupleVecRangeU64 d.ranges (cx,shndx,rows)
      let at_ ← core.slice.Slice.partition_point bald_reloc_scan_eh_x86_64.dropped.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7RangeU64Bool (alloc.vec.Vec.deref ranges) r.r_offset
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (core.ops.range.Range Std.U64)) (alloc.vec.Vec.deref ranges) at_
      let b1 ← core.option.Option.is_some_and bald_reloc_scan_eh_x86_64.dropped.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6RangeU64Bool o r.r_offset
      ok (b1,{ d with ranges := get_or_insert_with_back ranges }) : Result (Bool × Dead)) = ok (b',d') ∧ Known ranges all d' ∧
        (b' = true → Covered ranges.val r.r_offset.val ∨ (row r).code ∈ distances ∧ f &&& 45#u8 = 4#u8) ∧ (b' = false → ¬Covered ranges.val r.r_offset.val) := by
    refine ⟨b,_,by simp only [get,find,pick,test,uncurry,bind_ok,bind_tc_ok],known',fun h => .inl (is.mp h),fun h c => ?_⟩
    rw [is.mpr c] at h; cases h
  have apart : t.val ∈ absolutes → t.val ∉ distances := by
    have : ∀ n ∈ absolutes, n ∉ distances := by decide
    exact this _
  unfold bald_reloc_scan_eh_x86_64.dropped
  simp only [rt,field_exact,bind_ok,bind_tc_ok]
  by_cases dist : t.val ∈ distances
  · have no : t.val ∉ absolutes := fun x => apart x dist
    simp only [dist,no,ite_true,ite_false,s.flags_,GF.1,GF.2.2.1,GF.2.2.2.1,GF.2.2.2.2.2,lift,bind_ok,bind_tc_ok,show (4#u8 ||| 8#u8 : Std.U8) = 12#u8 from by decide,
      show (12#u8 ||| 1#u8 : Std.U8) = 13#u8 from by decide,show (13#u8 ||| 32#u8 : Std.U8) = 45#u8 from by decide]
    by_cases harmless : f &&& 45#u8 = 4#u8
    · simp only [harmless,ite_true]
      exact ⟨true,d,rfl,known,fun _ => .inr ⟨vt ▸ dist,trivial⟩,by simp⟩
    · simp only [harmless,ite_false]
      simpa only [harmless] using rest
  · by_cases abs : t.val ∈ absolutes
    · simp only [abs,ite_true,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      exact rest
    · simp only [abs,dist,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      exact rest

theorem Seen.same {z : Site} {g g' : Option Id} {f f' : Std.U8} (a : Seen z g f) (b : Seen z g' f') : g = g' ∧ f = f' := by
  obtain rfl : g = g' := by have := a.global.symm.trans b.global; simpa using this
  refine ⟨rfl,?_⟩
  cases g with
  | none => rw [a.none_ rfl,b.none_ rfl]
  | some x => have := (a.flags x rfl).symm.trans (b.flags x rfl); simpa using this

/-- A name is a global symbol. -/
theorem Names.high {cx : FileCx} {r : bald_elf_abi.Rela} {g : Id} (names : Names cx r g) : cx.obj.first_global.val ≤ (row r).symbol := by
  obtain ⟨u,_,vu⟩ := symbol r
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have at_ := names _ cast
  by_contra low
  have : Usize.checked_sub (UScalar.cast .Usize u) cx.obj.first_global = none := by
    have spec := Usize.checked_sub_bv_spec (UScalar.cast .Usize u) cx.obj.first_global
    cases e : Usize.checked_sub (UScalar.cast .Usize u) cx.obj.first_global with
    | none => rfl
    | some v => rw [e] at spec; simp only [cast] at spec; omega
  unfold FileCx.global at at_
  simp only [this,lift,bind_ok,bind_tc_ok,core.option.Try.branch,core.option.FromResidual.from_residual] at at_
  simp at at_

variable {cx : FileCx} {gone : bald_elf_abi.Rela → Prop} {changed : bald_elf_abi.Rela → Bool} {r : bald_elf_abi.Rela}
variable {uses : List (Id × ImportKind)} {new : List GotEntry} {left : Bool}

/-- What the scan skips asks for nothing. -/
theorem Framed.quiet (framed : Framed cx gone changed r uses new left) (skipped : Skipped cx r) : uses = [] ∧ new = [] ∧ left = false := by
  obtain ⟨low,load,word⟩ := skipped
  cases framed with
  | dropped => exact ⟨rfl,rfl,rfl⟩
  | other => exact ⟨rfl,rfl,rfl⟩
  | own => exact ⟨rfl,rfl,rfl⟩
  | missing => exact ⟨rfl,rfl,rfl⟩
  | word _ one pic gnu => exact absurd ⟨pic,gnu,one⟩ word
  | symbolic _ _ _ one pic gnu => exact absurd ⟨pic,gnu,one⟩ word
  | fixed _ x => exact absurd x.high (by omega)
  | held _ _ _ x => exact absurd x load
  | slot _ _ _ x => exact absurd x load

/-- So does a relocation whose record is dropped, or that only names something nearby. -/
theorem Framed.settled (framed : Framed cx gone changed r uses new left) (lld : cx.common.lld = true) {z : Site} (file : z.cx = cx) (at_ : z.rela = r) {g : Option Id} {f : Std.U8} (s : Seen z g f)
    (reason : gone r ∨ (row r).code ∈ distances ∧ f &&& 45#u8 = 4#u8) : uses = [] ∧ new = [] ∧ left = false := by
  subst file at_
  have nine : (row z.rela).code ∈ distances → (row z.rela).code ≠ 9 := by
    have : ∀ n ∈ distances, n ≠ 9 := by decide
    exact this _
  cases framed with
  | dropped => exact ⟨rfl,rfl,rfl⟩
  | other => exact ⟨rfl,rfl,rfl⟩
  | own => exact ⟨rfl,rfl,rfl⟩
  | missing => exact ⟨rfl,rfl,rfl⟩
  | word _ _ _ gnu => rw [lld] at gnu; cases gnu
  | symbolic _ _ _ _ _ gnu => rw [lld] at gnu; cases gnu
  | held alive _ _ x => exact (reason.elim (absurd · alive) fun h => absurd x (nine h.1))
  | slot alive _ _ x => exact (reason.elim (absurd · alive) fun h => absurd x (nine h.1))
  | fixed alive names here dynamic =>
    refine reason.elim (absurd · alive) fun h => ?_
    obtain ⟨_,rfl⟩ := s.same (seen_name z names here)
    have all : ∀ b : BitVec 8, b &&& 45#8 = 4#8 → b &&& 8#8 = 0#8 := by decide +kernel
    exact absurd ((UScalar.eq_equiv_bv_eq _ _).mpr (all f.bv ((UScalar.eq_equiv_bv_eq _ _).mp h.2))) dynamic

/-- A pointer to a slot. -/
theorem Framed.load (framed : Framed cx gone changed r uses new left) (alive : ¬gone r) (nine : (row r).code = 9) (listed_ : Listed cx) {z : Site} (file : z.cx = cx) (at_ : z.rela = r)
    (a : Demands) (h : Honest a) (space : a.got.val.length < Std.Usize.max) (room : a.imports.val.length < Std.Usize.max) :
    (row r).symbol < cx.obj.symbols.val.length ∧ ∃ b, Demands.got_address a z = ok b ∧ Notes uses new (if left then [ident z.shndx.val z.index.val] else []) a b := by
  subst file at_
  have load (t : GotTarget) {g : Option Id} {f : Std.U8} (s : Seen z g f) (bound : f &&& 1#u8 = 0#u8 ∨ f &&& 2#u8 = 0#u8) (target : Site.got_target z = ok t) :=
    address_noted s bound target a h space room
  obtain ⟨u,ru,vu⟩ := symbol z.rela
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row z.rela).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have global (g : Option Id) (e : Site.gidx z = ok g) : Site.got_target z = bald_reloc_scan.target_of g ⟨z.cx.file,u⟩ := by
    simp only [Site.got_target,e,Site.target,ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bind_ok,bind_tc_ok]
  cases framed with
  | dropped x => exact absurd x alive
  | other x => rw [nine] at x; exact absurd (by decide) x
  | own _ _ x => rw [nine] at x; exact absurd x (by decide)
  | missing _ _ _ _ _ x => rw [nine] at x; exact absurd x (by decide)
  | word _ x => omega
  | symbolic _ _ _ x => omega
  | fixed _ _ _ _ _ _ x =>
    rw [nine] at x
    rcases x with x | x
    · exact absurd x (by decide)
    · exact absurd x.1 (by decide)
  | @held t _ inside target _ size =>
    refine ⟨size,?_⟩
    obtain ⟨g,f,s⟩ := seen z listed_.known
    have own := s.inside inside
    have found : Site.got_target z = ok t := by
      rw [global g s.global]
      have here : Site.gidx z = FileCx.global z.cx (UScalar.cast .Usize u) := by
        simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok]
      rcases target with ⟨k,names,rfl⟩ | ⟨none_,v,vv,rfl⟩
      · obtain rfl : g = some k := by have := s.global.symm.trans (here.trans (names _ cast)); simpa using this
        simp only [target_of,GotTarget.global,bind_ok,bind_tc_ok]
      · obtain rfl : g = none := by have := s.global.symm.trans (here.trans (none_ _ cast)); simpa using this
        have same : u = v := UScalar.eq_of_val_eq (vu.trans vv.symm)
        simp only [target_of,same,GotTarget.local,bind_ok,bind_tc_ok]
    obtain ⟨b,run,notes⟩ := load t s (.inl own.1) found
    exact ⟨b,run,by simpa [own.1] using notes⟩
  | @slot g _ names bound _ size =>
    refine ⟨size,?_⟩
    obtain ⟨f,at_,on,fixed,_⟩ := bound
    have s := seen_name z names at_
    obtain ⟨b,run,notes⟩ := load (.Global g) s (.inr fixed) (by rw [global _ s.global]; simp only [target_of,GotTarget.global,bind_ok,bind_tc_ok])
    exact ⟨b,run,by simpa [on] using notes⟩

/-- **One relocation.** -/
theorem frame_row {cx : FileCx} {shndx : Std.Usize} {rows : Relocations} {places : bald_layout_placement.ScanTargets} {ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)}
    {all : Bool} {changed : bald_elf_abi.Rela → Bool} {Good : ConvertedFields → Prop} (facts : Facts cx shndx rows places ranges all changed Good) (listed_ : Listed cx)
    (machine : cx.obj.e_machine.val = 62) (few : cx.obj.first_global.val < 2^32) (complete : ∀ si : Std.Usize, cx.obj.first_global.val ≤ si.val → si.val < cx.obj.symbols.val.length → FileCx.global cx si ≠ ok none)
    (i : Std.Usize) (r : bald_elf_abi.Rela) (here : Relocations.get rows i = ok (some r)) (small : shndx.val < 2^32 ∧ i.val < 2^32)
    {uses : List (Id × ImportKind)} {new : List GotEntry} {left : Bool} (framed : Framed cx (Gone cx ranges.val all) changed r uses new left)
    (e : EhSection) (kept : Kept shndx Good e) (d : Dead) (known : Known ranges all d) (a : Demands) (h : Honest a) (gots : a.got.val.length < Std.Usize.max)
    (space : a.absolute.val.length < Std.Usize.max) (room : a.imports.val.length + 1 < Std.Usize.max) (relaxed : a.relaxed_imports.val.length < Std.Usize.max) :
    ∃ e' d' b, bald_reloc_scan_eh_x86_64.relocation cx shndx rows i places e d a = ok (.Ok (),e',d',b) ∧
      Kept shndx Good e' ∧ Known ranges all d' ∧ Notes uses new (if left then [ident shndx.val i.val] else []) a b := by
  obtain ⟨t,rt,vt⟩ := code r
  obtain ⟨u,ru,vu⟩ := symbol r
  obtain ⟨g,f,s⟩ := seen ⟨cx,shndx,rows,i,r,true⟩ listed_.known
  have is := at_exact here
  have limit : (UScalar.cast .U32 cx.obj.first_global : Std.U32).val = cx.obj.first_global.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt few
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have high : (u ≥ (UScalar.cast .U32 cx.obj.first_global : Std.U32)) ↔ cx.obj.first_global.val ≤ (row r).symbol := by
    rw [ge_iff_le,UScalar.le_equiv,limit,vu]
  have gidx : Site.gidx ⟨cx,shndx,rows,i,r,true⟩ = FileCx.global cx (UScalar.cast .Usize u) := by
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok]
  have nine : t = bald_elf_types.R_X86_64_GOTPCREL ↔ (row r).code = 9 := by
    simp only [bald_elf_types.R_X86_64_GOTPCREL,← vt]; exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
  have one : t = bald_elf_types.R_X86_64_64 ↔ (row r).code = 1 := by
    simp only [bald_elf_types.R_X86_64_64,← vt]; exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
  have length : (Slice.len cx.obj.symbols).val = cx.obj.symbols.val.length := by simp
  have still (q : uses = [] ∧ new = [] ∧ left = false) {d' : Dead} (known' : Known ranges all d') : ∃ e' d'' b,
      (ok (.Ok (),e,d',a) : Result (core.result.Result Unit anyhow.Error × EhSection × Dead × Demands)) = ok (.Ok (),e',d'',b) ∧
        Kept shndx Good e' ∧ Known ranges all d'' ∧ Notes uses new (if left then [ident shndx.val i.val] else []) a b := by
    obtain ⟨rfl,rfl,rfl⟩ := q
    exact ⟨e,d',a,rfl,kept,known',Notes.none h⟩
  have field (alive : ¬Gone cx ranges.val all r) (load : (row r).code ≠ 9) (global : cx.obj.first_global.val ≤ (row r).symbol ∨ (row r).code = 1) :=
    field_notes facts listed_ machine i r here small _ framed alive load (fun size => by
      rcases global with x | x
      · left; rw [gidx]; exact complete _ (by rw [cast]; exact x) (by rw [cast]; exact size)
      · right; rw [x]; decide) t rt vt e kept a h space room relaxed bald_elf_x86_64.rtype_name
  unfold bald_reloc_scan_eh_x86_64.relocation
  simp only [is,rt,ru,lift,bind_ok,bind_tc_ok]
  by_cases lld : cx.common.lld = true
  · by_cases asks : cx.obj.first_global.val ≤ (row r).symbol ∨ (row r).code = 9
    · obtain ⟨b,d',run,known',yes,no⟩ := dropped_exact facts lld i r s d known
      have gone_ : Gone cx ranges.val all r ↔ Covered ranges.val r.r_offset.val := by simp only [Gone,lld,ite_true]
      cases b
      · have alive := mt gone_.mp (no rfl)
        by_cases load : (row r).code = 9
        · obtain ⟨size,b,go,notes⟩ := framed.load alive load listed_ (z := ⟨cx,shndx,rows,i,r,true⟩) rfl rfl a h gots (by omega)
          have within : ¬(UScalar.cast .Usize u : Std.Usize) ≥ Slice.len cx.obj.symbols := by rw [ge_iff_le,UScalar.le_equiv,cast,length]; omega
          refine ⟨e,d',b,?_,kept,known',notes⟩
          by_cases x : u ≥ (UScalar.cast .U32 cx.obj.first_global : Std.U32) <;>
            simp only [lld,x,run,nine.mpr load,within,go,uncurry,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
        · have x := high.mpr (asks.resolve_right load)
          obtain ⟨e',b,go,kept',notes⟩ := field alive load (.inl (asks.resolve_right load))
          refine ⟨e',d',b,?_,kept',known',notes⟩
          simp only [lld,x,run,mt nine.mp load,field_exact,go,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
      · have q := framed.settled lld (z := ⟨cx,shndx,rows,i,r,true⟩) rfl rfl s ((yes rfl).imp_left gone_.mpr)
        by_cases x : u ≥ (UScalar.cast .U32 cx.obj.first_global : Std.U32)
        · simp only [lld,x,run,uncurry,bind_ok,bind_tc_ok,ite_true]
          exact still q known'
        · have load := asks.resolve_left (mt high.mpr x)
          simp only [lld,x,run,nine.mpr load,uncurry,bind_ok,bind_tc_ok,ite_true,ite_false]
          exact still q known'
    · rw [not_or] at asks
      have q := framed.quiet ⟨by omega,asks.2,by simp [lld]⟩
      have x : ¬u ≥ (UScalar.cast .U32 cx.obj.first_global : Std.U32) := mt high.mp asks.1
      simp only [lld,x,mt nine.mp asks.2,bind_ok,bind_tc_ok,ite_true,ite_false,ite_self]
      exact still q known
  · have gnu : cx.common.lld = false := by simpa using lld
    have gone_ : Gone cx ranges.val all r ↔ all = true ∧ (row r).code = 9 := by simp only [Gone,gnu,Bool.false_eq_true,ite_false]
    by_cases load : (row r).code = 9
    · have ask : (match d.all with
          | none => bald_reloc_scan_eh_x86_64.all_dropped cx shndx rows places
          | some all1 => ok all1) = ok all := by
        rcases known.1 with x | x
        · rw [x]; exact facts.records gnu
        · rw [x]
      have known' : Known ranges all { d with all := some all } := ⟨.inr rfl,known.2⟩
      simp only [gnu,nine.mpr load,Bool.false_eq_true,ite_false,ite_true]
      cases all
      · obtain ⟨size,b,go,notes⟩ := framed.load (mt gone_.mp (by simp)) load listed_ (z := ⟨cx,shndx,rows,i,r,true⟩) rfl rfl a h gots (by omega)
        have within : ¬(UScalar.cast .Usize u : Std.Usize) ≥ Slice.len cx.obj.symbols := by rw [ge_iff_le,UScalar.le_equiv,cast,length]; omega
        refine ⟨e,_,b,(Straight.pass ask _).trans ?_,kept,known',notes⟩
        simp only [within,go,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      · have q : uses = [] ∧ new = [] ∧ left = false := by
          cases framed with
          | dropped => exact ⟨rfl,rfl,rfl⟩
          | other => exact ⟨rfl,rfl,rfl⟩
          | own => exact ⟨rfl,rfl,rfl⟩
          | missing => exact ⟨rfl,rfl,rfl⟩
          | word _ x => omega
          | symbolic _ _ _ x => omega
          | fixed x => exact absurd (gone_.mpr ⟨rfl,load⟩) x
          | held x => exact absurd (gone_.mpr ⟨rfl,load⟩) x
          | slot x => exact absurd (gone_.mpr ⟨rfl,load⟩) x
        obtain ⟨e',d',b,eq,rest⟩ := still q known'
        exact ⟨e',d',b,(Straight.pass ask _).trans (by simp only [ite_true]; exact eq),rest⟩
    · have alive := mt gone_.mp (by simp [load])
      by_cases asks : cx.obj.first_global.val ≤ (row r).symbol ∨ cx.common.pic = true ∧ (row r).code = 1
      · obtain ⟨e',b,go,kept',notes⟩ := field alive load (asks.imp_right (·.2))
        refine ⟨e',d,b,?_,kept',known,notes⟩
        by_cases x : u ≥ (UScalar.cast .U32 cx.obj.first_global : Std.U32)
        · simp only [gnu,x,mt nine.mp load,field_exact,go,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
        · obtain ⟨p,c⟩ := asks.resolve_left (mt high.mpr x)
          have c' : (t = bald_elf_types.R_X86_64_64) = True := eq_true (one.mpr c)
          simp only [gnu,x,p,mt nine.mp load,c',field_exact,go,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,ite_true,ite_false,Bool.false_eq_true]
      · rw [not_or] at asks
        have q := framed.quiet ⟨by omega,load,fun x => asks.2 ⟨x.1,x.2.2⟩⟩
        have x : ¬u ≥ (UScalar.cast .U32 cx.obj.first_global : Std.U32) := mt high.mp asks.1
        obtain ⟨e',d',b,eq,rest⟩ := still q known
        refine ⟨e',d',b,?_,rest⟩
        rw [← eq]
        by_cases p : cx.common.pic = true
        · have c : ¬t = bald_elf_types.R_X86_64_64 := fun h => asks.2 ⟨p,one.mp h⟩
          simp only [gnu,x,p,mt nine.mp load,c,ite_true,ite_false,Bool.false_eq_true]
        · simp only [gnu,x,p,mt nine.mp load,ite_false,Bool.false_eq_true]

theorem Framed.few (framed : Framed cx gone changed r uses new left) : new.length ≤ 1 := by cases framed <;> simp

theorem Notes.grows {uses : List (Id × ImportKind)} {new : List GotEntry} {left : List bald_input_types.SectionRelocationId} {a b : Demands} (notes : Notes uses new left a b)
    (few : new.length ≤ 1) (one : left.length ≤ 1) {k : Nat} (room : Room a (k + 1)) : Grows uses new left [] [] k a b := by
  obtain ⟨g0,u0,w0,n0,r0,c0,f0,s0⟩ := room
  have g := congrArg List.length notes.got
  have w := congrArg List.length notes.words
  rw [List.length_append] at g w
  have u := notes.grown
  have n : noted b = noted a := by simp only [noted,notes.consumed]
  have s : stubs b = stubs a := by simp only [stubs,notes.ifuncs.2]
  have x := notes.named
  have c := notes.calls
  exact ⟨notes.honest,notes.uses,notes.got,notes.words,by rw [notes.ifuncs.1]; simp,by rw [notes.ifuncs.2]; simp,
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by rw [notes.ifuncs.1]; omega,by omega⟩⟩

/-- What the relocations from `i` on ask for, `n` of them. -/
def part {α : Type} (f : Nat → List α) (i n : Nat) : List α := (List.range' i n).flatMap f

theorem part_succ {α : Type} (f : Nat → List α) (i n : Nat) : part f i (n + 1) = f i ++ part f (i + 1) n := by simp [part,List.range'_succ]

theorem part_append {α : Type} (f : Nat → List α) (i m n : Nat) : part f i (m + n) = part f i m ++ part f (i + m) n := by
  have : List.range' i (m + n) = List.range' i m ++ List.range' (i + m) n := by simp
  simp only [part,this,List.flatMap_append]

theorem part_nil {α : Type} (f : Nat → List α) (i n : Nat) (h : ∀ j, i ≤ j → j < i + n → f j = []) : part f i n = [] := by
  simp only [part,List.flatMap_eq_nil_iff,List.mem_range'_1]
  exact fun j x => h j x.1 x.2

section
variable {cx : FileCx} {shndx : Std.Usize} {rows : Relocations} {places : bald_layout_placement.ScanTargets} {ranges : alloc.vec.Vec (core.ops.range.Range Std.U64)}
    {all : Bool} {changed : bald_elf_abi.Rela → Bool} {Good : ConvertedFields → Prop}

/-- The relocations of a batch, one after the other. -/
theorem batch_notes (facts : Facts cx shndx rows places ranges all changed Good) (listed_ : Listed cx)
    (machine : cx.obj.e_machine.val = 62) (few : cx.obj.first_global.val < 2^32)
    (complete : ∀ si : Std.Usize, cx.obj.first_global.val ≤ si.val → si.val < cx.obj.symbols.val.length → FileCx.global cx si ≠ ok none)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (left : Nat → Bool)
    (framed : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → Framed cx (Gone cx ranges.val all) changed r (uses i.val) (new i.val) (left i.val)) (stop : Std.Usize) (fits : stop.val ≤ count rows) :
    ∀ (n k : Nat) (i : Std.Usize) (e : EhSection) (d : Dead) (a : Demands), i.val + n = stop.val → Kept shndx Good e → Known ranges all d → Honest a → Room a (n + k) →
      ∃ e' d' b, bald_reloc_scan_eh_x86_64.batch_loop cx cx.file cx.shared cx.has_ifuncs shndx rows places e d a i stop = ok (.Ok (),e',d',b) ∧ Kept shndx Good e' ∧ Known ranges all d' ∧
        Grows (part uses i.val n) (part new i.val n) (part (fields shndx.val left) i.val n) [] [] k a b := by
  intro n
  induction n with
  | zero =>
    intro k i e d a at_ kept known h room
    refine ⟨e,d,a,?_,kept,known,Grows.none (n := 0) h (by simpa using room)⟩
    unfold bald_reloc_scan_eh_x86_64.batch_loop
    refine LoopRounds.last ?_
    have : ¬i < stop := by rw [UScalar.lt_equiv]; omega
    simp only [bald_reloc_scan_eh_x86_64.batch_loop.body,this,ite_false]
  | succ n ih =>
    intro k i e d a at_ kept known h room
    have lt : i.val < count rows := by omega
    obtain ⟨r,here,_⟩ := read rows i lt
    have room' : Room a ((n + k) + 1) := by rw [show n + k + 1 = n + 1 + k by omega]; exact room
    obtain ⟨g0,u0,w0,n0,r0,c0,f0,s0⟩ := room
    have one := framed i r here
    obtain ⟨e1,d1,b,run,kept1,known1,notes⟩ := frame_row facts listed_ machine few complete i r here ⟨small.1,by omega⟩ one e kept d known a h (by omega) (by omega) (by omega) (by omega)
    have grows := notes.grows one.few (by split <;> simp) room'
    obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; have := stop.hBounds; scalar_tac)
    replace vj : j.val = i.val + 1 := vj
    obtain ⟨e2,d2,c,rest,kept2,known2,more⟩ := ih k j e1 d1 b (by omega) kept1 known1 grows.honest grows.room
    refine ⟨e2,d2,c,?_,kept2,known2,?_⟩
    · unfold bald_reloc_scan_eh_x86_64.batch_loop at rest ⊢
      refine (LoopRounds.more ?_).trans rest
      have : i < stop := by rw [UScalar.lt_equiv]; omega
      simp only [bald_reloc_scan_eh_x86_64.batch_loop.body,this,ite_true,run,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,add,add',lift]
    · rw [part_succ,part_succ,part_succ]
      rw [vj] at more
      exact grows.trans more

/-- **The whole section.** The scan of `.eh_frame` adds exactly what its relocations ask for, in their order. -/
theorem frame_notes (facts : Facts cx shndx rows places ranges all changed Good) (listed_ : Listed cx)
    (machine : cx.obj.e_machine.val = 62) (few : cx.obj.first_global.val < 2^32)
    (complete : ∀ si : Std.Usize, cx.obj.first_global.val ≤ si.val → si.val < cx.obj.symbols.val.length → FileCx.global cx si ≠ ok none)
    (small : shndx.val < 2^32 ∧ count rows + 15 < 2^32) (table : bald_input_types.ObjectFile.relas_for cx.obj shndx = ok (.Ok rows))
    (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (left : Nat → Bool)
    (framed : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → Framed cx (Gone cx ranges.val all) changed r (uses i.val) (new i.val) (left i.val))
    (a : Demands) (k : Nat) (honest : Honest a) (room : Room a (count rows + k)) :
    ∃ b, bald_reloc_scan_eh_x86_64.scan cx shndx a places = ok (.Ok (),b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields shndx.val left)) (whole rows fun _ => []) (whole rows fun _ => []) k a b := by
  obtain ⟨len,rl,vl⟩ := len_exact rows
  obtain ⟨s0,start,good⟩ := facts.start
  obtain ⟨batches,rb,vb⟩ : ∃ m, core.num.Usize.div_ceil len 16#usize = ok m ∧ m.val = (count rows + 15) / 16 := by
    obtain ⟨m,run,lo,hi⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds len 16#usize (by decide))
    refine ⟨m,run,?_⟩
    have : (16#usize : Std.Usize).val = 16 := rfl
    rw [this] at lo hi
    omega
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  suffices go : ∀ (m : Nat) (q : Std.Usize) (e : EhSection) (d : Dead) (a : Demands), q.val + m = batches.val → Kept shndx Good e → Known ranges all d → Honest a →
      Room a (count rows - min (16 * q.val) (count rows) + k) → ∃ e' d' b, bald_reloc_scan_eh_x86_64.batches_loop cx ⟨q,batches⟩ cx.file cx.shared cx.has_ifuncs shndx rows places e d a len = ok (.Ok (),e',d',b) ∧
        Grows (part uses (min (16 * q.val) (count rows)) (count rows - min (16 * q.val) (count rows))) (part new (min (16 * q.val) (count rows)) (count rows - min (16 * q.val) (count rows)))
          (part (fields shndx.val left) (min (16 * q.val) (count rows)) (count rows - min (16 * q.val) (count rows))) [] [] k a b by
    obtain ⟨e',d',b,run,grows⟩ := go batches.val 0#usize ⟨shndx,s0⟩ ⟨none,none⟩ a (by change 0 + _ = _; omega) ⟨rfl,good⟩ ⟨.inl rfl,.inl rfl⟩ honest (by simpa using room)
    have none_ {α : Type} : whole rows (fun _ => ([] : List α)) = [] := by simp [whole]
    rw [none_]
    refine ⟨b,?_,by simpa [part,whole,List.range_eq_range'] using grows⟩
    unfold bald_reloc_scan_eh_x86_64.scan bald_reloc_scan_eh_x86_64.batches
    simp only [EhSection.new,start,table,core.result.Result.Insts.CoreOpsTry.branch,rl,rb,run,uncurry,bind_ok,bind_tc_ok]
  intro m
  induction m with
  | zero =>
    intro q e d a at_ kept known h room
    have done_ : count rows - min (16 * q.val) (count rows) = 0 := by omega
    rw [done_] at room ⊢
    refine ⟨e,d,a,?_,Grows.none (n := 0) h room⟩
    unfold bald_reloc_scan_eh_x86_64.batches_loop
    refine LoopRounds.last ?_
    simp only [bald_reloc_scan_eh_x86_64.batches_loop.body,range_stop q batches (by omega),uncurry,bind_ok,bind_tc_ok]
  | succ m ih =>
    intro q e d a at_ kept known h room
    have lt : q.val < batches.val := by omega
    have inside : 16 * q.val < count rows := by omega
    rw [show min (16 * q.val) (count rows) = 16 * q.val by omega] at room ⊢
    obtain ⟨j,vj,step⟩ := range_next q batches lt
    obtain ⟨first,mul,mul',vf⟩ : ∃ y : Std.Usize, q * 16#usize = ok y ∧ Std.Usize.wrapping_mul q 16#usize = y ∧ y.val = 16 * q.val := by
      obtain ⟨y,mul,wrap,vy⟩ := Straight.timesSize q 16#usize (by change q.val * 16 ≤ _; omega)
      exact ⟨y,mul,wrap,by rw [vy]; exact Nat.mul_comm _ _⟩
    obtain ⟨last,add,add',vs⟩ := Straight.plusSize first 16#usize (by change first.val + 16 ≤ _; omega)
    replace vs : last.val = first.val + 16 := vs
    obtain ⟨stop,cut,ve⟩ : ∃ y : Std.Usize, core.cmp.impls.OrdUsize.min last len = y ∧ y.val = min last.val len.val := by
      refine ⟨_,rfl,?_⟩
      simp only [core.cmp.impls.OrdUsize.min]
      split <;> rename_i h <;> simp only [UScalar.lt_equiv] at h <;> omega
    obtain ⟨asks,look,skip⟩ := batch_skipped cx few rows first stop (by omega) (by omega)
    have next : min (16 * j.val) (count rows) = stop.val := by omega
    have size : count rows - 16 * q.val = (stop.val - first.val) + (count rows - stop.val) := by omega
    have go {b : Demands} {e1 : EhSection} {d1 : Dead} (kept1 : Kept shndx Good e1) (known1 : Known ranges all d1)
        (body : bald_reloc_scan_eh_x86_64.batches_loop.body cx cx.file cx.shared cx.has_ifuncs shndx rows places len ⟨q,batches⟩ e d a = ok (.cont (⟨j,batches⟩,e1,d1,b)))
        (grows : Grows (part uses first.val (stop.val - first.val)) (part new first.val (stop.val - first.val)) (part (fields shndx.val left) first.val (stop.val - first.val)) [] []
          (count rows - stop.val + k) a b) : ∃ e' d' b, bald_reloc_scan_eh_x86_64.batches_loop cx ⟨q,batches⟩ cx.file cx.shared cx.has_ifuncs shndx rows places e d a len = ok (.Ok (),e',d',b) ∧
        Grows (part uses (16 * q.val) (count rows - 16 * q.val)) (part new (16 * q.val) (count rows - 16 * q.val))
          (part (fields shndx.val left) (16 * q.val) (count rows - 16 * q.val)) [] [] k a b := by
      obtain ⟨e',d',c,run,more⟩ := ih j e1 d1 b (by omega) kept1 known1 grows.honest (by rw [next]; exact grows.room)
      refine ⟨e',d',c,?_,?_⟩
      · unfold bald_reloc_scan_eh_x86_64.batches_loop at run ⊢
        exact (LoopRounds.more body).trans run
      · rw [next] at more
        rw [size,part_append,part_append,part_append,← vf,show first.val + (stop.val - first.val) = stop.val by omega]
        exact grows.trans more
    cases asks
    · refine go kept known (b := a) ?_ ?_
      · simp only [bald_reloc_scan_eh_x86_64.batches_loop.body,step,mul,mul',add,add',cut,look,lift,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      · have quiet (i : Nat) (lo : first.val ≤ i) (hi : i < first.val + (stop.val - first.val)) : uses i = [] ∧ new i = [] ∧ left i = false := by
          have fit : i ≤ Std.Usize.max := by omega
          let x : Std.Usize := UScalar.ofNatCore i (by scalar_tac)
          have vx : x.val = i := UScalar.ofNatCore_val_eq _
          obtain ⟨r,here,_⟩ := read rows x (by omega)
          have := (framed x r here).quiet (skip rfl x r (by omega) (by omega) here)
          rwa [vx] at this
        rw [part_nil uses _ _ fun i lo hi => (quiet i lo hi).1,part_nil new _ _ fun i lo hi => (quiet i lo hi).2.1,
          part_nil (fields shndx.val left) _ _ fun i lo hi => by simp [fields,(quiet i lo hi).2.2]]
        exact Grows.none (n := stop.val - first.val) h (by rw [show stop.val - first.val + (count rows - stop.val + k) = count rows - 16 * q.val + k by omega]; exact room)
    · obtain ⟨e1,d1,b,run,kept1,known1,grows⟩ := batch_notes facts listed_ machine few complete ⟨small.1,by omega⟩ uses new left framed stop (by omega) (stop.val - first.val) (count rows - stop.val + k)
        first e d a (by omega) kept known h (by rw [show stop.val - first.val + (count rows - stop.val + k) = count rows - 16 * q.val + k by omega]; exact room)
      refine go kept1 known1 ?_ grows
      simp only [bald_reloc_scan_eh_x86_64.batches_loop.body,step,mul,mul',add,add',cut,look,lift,uncurry,bind_ok,bind_tc_ok,ite_true,bald_reloc_scan_eh_x86_64.batch,run,
        core.result.Result.Insts.CoreOpsTry.branch]

#print axioms field_notes
#print axioms frame_notes
end
end Scan.Loop
