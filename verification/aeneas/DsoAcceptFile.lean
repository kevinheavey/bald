import DsoAcceptNeeds
import DsoAcceptScan
import DsoParse
import DsoSame

set_option linter.unusedSimpArgs false

/-! Bald accepts the headers of a tidy library, and the sections with warnings. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open Relr.Elf (number)
open LinkBytes (bytes)
open bald_dso_tables
open bald_dso_definitions (Joins Source)
open bald_elf_abi (Shdr Ehdr)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The headers of this file are those of a library for x86-64, with a table of sections at a multiple of 8. -/
structure Headed (d : List Std.U8) : Prop where
  fits : 64 ≤ d.length
  ident : d.take 7 = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8]
  shared : unsigned (field d 16 2) = 3
  machine : unsigned (field d 18 2) = 62
  stride : unsigned (field d 58 2) = 64
  even : unsigned (field d 40 8) % 8 = 0
  some_ : unsigned (field d 40 8) ≠ 0
  table : unsigned (field d 40 8) + 64 * (if unsigned (field d 60 2) = 0 then unsigned (field d (unsigned (field d 40 8)+32) 8) else unsigned (field d 60 2)) ≤ d.length
  first : unsigned (field d 40 8) + 64 ≤ d.length

theorem headers_accepts (host : Host σ) (file : Casts σ Ehdr.Insts.BytemuckPodPod 64 EhdrOf) (section_ : Casts σ Shdr.Insts.BytemuckPodPod 64 ShdrOf)
    {nm : Str} {d : Slice Std.U8} (at1 : CastsAt σ Ehdr.Insts.BytemuckPodPod 64 8 d.val) (at2 : CastsAt σ Shdr.Insts.BytemuckPodPod 64 8 d.val)
    (headed : Headed d.val) : Accepts (headers (σ := σ) nm d) fun _ => True := by
  have fits := headed.fits
  obtain ⟨t,first,e,read,e_⟩ := records host file at1 (off := 0#u64) (what := toStr "ELF header") (by simp) (by simpa using fits) (by decide)
  rw [show (0#u64 : Std.U64).val = 0 from rfl] at e_
  have cell (k n : Nat) (h : k+n ≤ 64) : field (field d.val 0 64) k n = field d.val k n := by
    rw [field_field _ _ _ _ _ h,Nat.zero_add]
  have ident : e.e_ident.val.take 7 = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8] := by
    rw [e_.ident,← headed.ident]; simp [field,List.take_take]
  have at_ (i : Nat) (h : i < 7) : e.e_ident.val[i]? = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8][i]? := by
    rw [← ident,List.getElem?_take_of_lt h]
  have kind : e.e_type = bald_elf_types.ET_DYN := UScalar.eq_of_val_eq (by rw [e_.kind,cell _ _ (by decide),headed.shared,bald_elf_types.ET_DYN]; rfl)
  have machine : e.e_machine = 62#u16 := UScalar.eq_of_val_eq (by rw [e_.machine,cell _ _ (by decide),headed.machine]; rfl)
  have index1 : Array.index_usize e.e_ident 4#usize = ok bald_elf_types.ELFCLASS64 := by
    obtain ⟨c,run,c_⟩ := Straight.result (Array.index_usize_spec e.e_ident 4#usize (by simp))
    have get : e.e_ident.val[4]? = some 2#u8 := at_ 4 (by decide)
    have : c = 2#u8 := by
      rw [c_]; exact Option.some.inj ((List.getElem?_eq_getElem (by simp)).symm.trans get)
    rw [run,this,bald_elf_types.ELFCLASS64]
  have index2 : Array.index_usize e.e_ident 5#usize = ok bald_elf_types.ELFDATA2LSB := by
    obtain ⟨c,run,c_⟩ := Straight.result (Array.index_usize_spec e.e_ident 5#usize (by simp))
    have get : e.e_ident.val[5]? = some 1#u8 := at_ 5 (by decide)
    have : c = 1#u8 := by
      rw [c_]; exact Option.some.inj ((List.getElem?_eq_getElem (by simp)).symm.trans get)
    rw [run,this,bald_elf_types.ELFDATA2LSB]
  obtain ⟨s,cut⟩ := to_ (d := e.e_ident.to_slice) (z := 4#usize) (by simp [Array.to_slice])
  have s_ : s.val = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8] := by
    rw [(to_ok cut).2,show e.e_ident.to_slice.val = e.e_ident.val by simp [Array.to_slice]]
    show e.e_ident.val.take 4 = _
    have := congrArg (List.take 4) ident
    rwa [List.take_take] at this
  have magic : core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s bald_elf_types.ELF_MAGIC = ok false := by
    simp [core.array.equality.SliceArray.ne,core.array.equality.SliceArray.eq,s_,bald_elf_types.ELF_MAGIC,Array.make,List.allM]
  obtain ⟨size,size_run⟩ := at2.size
  have size_ := section_.size _ size_run
  have stride : bald_elf_abi.valid_section_header_entsize (σ := σ) e.e_shoff e.e_shentsize = ok true := by
    have : (UScalar.cast .Usize e.e_shentsize : Std.Usize) = size := UScalar.eq_of_val_eq (by
      rw [size_,show (UScalar.cast .Usize e.e_shentsize : Std.Usize).val = e.e_shentsize.val by simp,e_.shentsize,cell _ _ (by decide)]; exact headed.stride)
    unfold bald_elf_abi.valid_section_header_entsize
    simp only [lift,Std.bind_ok,size_run,this,decide_true,Bool.or_true]
  have shoff : e.e_shoff.val = unsigned (field d.val 40 8) := by rw [e_.shoff,cell _ _ (by decide)]
  have shnum : e.e_shnum.val = unsigned (field d.val 60 2) := by rw [e_.shnum,cell _ _ (by decide)]
  have even : e.e_shoff.val % 8 = 0 := by rw [shoff]; exact headed.even
  have table := headed.table
  have first_ := headed.first
  rw [← shoff] at table first_
  rw [← shnum] at table
  have far : (e.e_shoff != 0#u64) = true := by
    rw [bne_iff_ne]; intro h; apply headed.some_; rw [← shoff,h]; rfl
  suffices gives : Gives (headers (σ := σ) nm d) fun r => ∃ v, r = .Ok v by
    obtain ⟨_,run,v,rfl⟩ := gives
    exact ⟨v,run,trivial⟩
  unfold headers
  refine .next ⟨_,first,rfl⟩ fun r _ (r_ : _ = _) => ?_
  subst r_
  refine .plain ?_
  refine .next ⟨_,read,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .next ⟨_,cut,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .next ⟨_,magic,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .either (fun h => nomatch h) fun _ => ?_
  refine .next ⟨_,index1,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .either (fun h => absurd h (by simp)) fun _ => ?_
  refine .next ⟨_,index2,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .either (fun h => absurd h (by simp)) fun _ => ?_
  refine .either (fun h => absurd h (by simp [kind])) fun _ => ?_
  refine .next (P := fun o => o = some bald_elf_types.Arch.X86_64) ⟨_,by rw [machine]; rfl,rfl⟩ fun x _ x_ => ?_
  subst x_
  refine .either (fun h => nomatch h) fun _ => ?_
  refine .next ⟨_,stride,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .either (fun _ => ?_) fun h => absurd rfl h
  -- The table, once its length is known.
  have rows (n : Std.Usize) (room : e.e_shoff.val + n.val * 64 ≤ d.val.length) : Accepts (cast_slice (σ := σ) Shdr.Insts.BytemuckPodPod d e.e_shoff n
      (toStr "section headers")) fun _ => True := casts host section_ at2 even room
  have simple (some_ : e.e_shnum.val ≠ 0) := rows (UScalar.cast .Usize e.e_shnum) (by
    rw [ite_eq_right some_] at table
    rw [show (UScalar.cast .Usize e.e_shnum : Std.Usize).val = e.e_shnum.val by simp]; omega)
  refine .either (fun none_ => ?_) fun some_ => ?_
  · refine .either (fun _ => ?_) fun h => absurd far h
    have none_ : e.e_shnum.val = 0 := by rw [none_]; rfl
    rw [ite_eq_left none_] at table
    obtain ⟨t0,row0,s0,read0,s0_⟩ := records host section_ at2 (off := e.e_shoff) (what := toStr "section header 0") even first_ (by decide)
    have size0 : (UScalar.cast .Usize s0.sh_size : Std.Usize).val = unsigned (field d.val (e.e_shoff.val+32) 8) := by
      rw [host.kept,s0_.size,field_field _ _ _ _ _ (by decide)]
    obtain ⟨hs,all,_⟩ := rows (UScalar.cast .Usize s0.sh_size) (by rw [size0]; omega)
    refine .next ⟨_,row0,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain (.plain ?_)
    refine .next ⟨_,read0,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain ?_
    refine .next ⟨_,all,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact .plain (.plain ⟨_,rfl,_,rfl⟩)
  · obtain ⟨hs,all,_⟩ := simple fun h => some_ (UScalar.eq_of_val_eq h)
    refine .plain ?_
    refine .next ⟨_,all,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact .plain (.plain ⟨_,rfl,_,rfl⟩)

/-- What the last steps of the parser want of the calls outside of the translation. -/
structure FileCalls (σ : Type) [Foreign σ] [Calls σ] : Prop extends ScanCalls σ where
  search : ∀ a b, ∃ o, memchr_1.memmem.find (σ := σ) a b = ok o
  /-- The arena of the link runs a function on itself. -/
  arena : ∀ {F R : Type} (f : core.ops.function.FnOnce F (bald_input_storage.LinkArena (σ := σ)) (R × bald_input_storage.LinkArena (σ := σ))) st c,
    (∀ a, ∃ r, f.call_once c a = ok r) → ∃ r, bald_input_storage.LinkStorage.with_arena (σ := σ) f st c = ok r
  copies : ∀ a s, ∃ r, bald_input_storage.LinkArena.copy_slice (σ := σ) (BuiltinCopy (Slice Std.U8 × Slice Std.U8)) a s = ok r
  /-- The parser keeps one value in a slice. -/
  fills : ∀ a x, ∃ r, bald_input_storage.LinkArena.slice (σ := σ) warnings.Sections.Insts.CoreMarkerCopy a 1#usize x = ok r
  retained : ∀ o v, ∃ s, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ)
    (core.option.Option.Insts.CoreMarkerCopy (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))) o v = ok s
  maps : ∀ {S : Type} (d : core.default.Default S), ∃ m, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) (Slice Std.U8)
    bald_dso_definitions.DsoSym d = ok m
  full : ∀ m, ∃ c, bald_dso_definitions.cell.MapCell.full (σ := σ) m = ok c
  sets : ∀ {T S : Type} (d : core.default.Default S), ∃ s, std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default (σ := σ) T d = ok s
  features : ∀ d hs e, ∃ n, property_features (σ := σ) d hs e = ok n

theorem kept_gives (calls : FileCalls σ) (arena : Arena σ) (st c) : ∃ r, bald_input_storage.LinkStorage.with_arena (σ := σ)
    warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections st c = ok r := by
  refine calls.arena _ _ _ fun a => ?_
  obtain ⟨v,s,s1,e,b⟩ := c
  suffices gives : Gives (warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections.call_once (v,s,s1,e,b) a) fun _ => True from
    gives.imp fun _ h => h.1
  unfold warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections.call_once
  refine .next (P := fun _ => True) ((calls.copies a _).imp fun _ h => ⟨h,trivial⟩) fun r _ _ => ?_
  obtain ⟨i,ident,_⟩ := Straight.result (Array.index_usize_spec e.e_ident 7#usize (by simp))
  refine .next ⟨_,ident,trivial⟩ fun i _ (_ : True) => ?_
  obtain ⟨⟨q,a'⟩,fill⟩ := calls.fills r.2 ⟨i,b,s,r.1,s1⟩
  refine .next ⟨_,fill,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  have filled := arena.filled fill
  obtain ⟨y,get,_⟩ := Straight.result (Slice.index_usize_spec q 0#usize (by show 0 < q.val.length; rw [filled]; simp))
  exact .next ⟨_,get,trivial⟩ fun _ _ (_ : True) => ⟨_,rfl,trivial⟩

/-- Each section with a name for a warning can be read, if all of them are in the file. -/
theorem texts_accepts (host : Host σ) (calls : FileCalls σ) (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True) {d : Slice Std.U8}
    (byte : CastsAt σ U8.Insts.BytemuckPodPod 1 1 d.val) {hs : Slice Shdr}
    (inside : ∀ h ∈ hs.val, h.sh_type.val ≠ 8 → h.sh_offset.val + h.sh_size.val ≤ d.val.length) (strings) :
    Accepts (warnings.texts (σ := σ) d hs strings) fun _ => True := by
  have most := hs.property
  suffices gives : Gives (warnings.texts (σ := σ) d hs strings) fun r => ∃ v, r = .Ok v by
    obtain ⟨_,run,v,rfl⟩ := gives
    exact ⟨v,run,trivial⟩
  unfold warnings.texts warnings.texts_loop
  refine .next (P := fun it => it = ⟨hs,0⟩) ⟨_,rfl,rfl⟩ fun it _ it_ => ?_
  subst it_
  refine loop_gives (fun x : core.slice.iter.Iter Shdr × alloc.vec.Vec (Slice Std.U8 × Slice Std.U8) => x.1.slice = hs ∧ x.2.val.length ≤ x.1.i ∧ x.1.i ≤ hs.val.length)
    (fun x => hs.val.length - x.1.i) _ ?_ _ ⟨rfl,by simp,Nat.zero_le _⟩
  rintro ⟨⟨s,i⟩,w⟩ ⟨same_,le,top⟩
  dsimp only at same_ le top ⊢
  subst same_
  unfold warnings.texts_loop.body
  cases rest : s.val.drop i with
  | nil =>
    refine .next ⟨_,LoopRounds.noItem s i rest,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact ⟨_,rfl,_,rfl⟩
  | cons h xs =>
    obtain ⟨go,after,mem⟩ := LoopRounds.item s i h xs rest
    have here : i < s.val.length := by
      by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
    refine .next ⟨_,go,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain ?_
    obtain ⟨o,named⟩ := looks host calls.scans strings (UScalar.cast .U64 h.sh_name)
    refine .next ⟨_,named,trivial⟩ fun o _ (_ : True) => ?_
    refine .next (P := fun _ => True) (by
      cases o with
      | none => exact ⟨_,rfl,trivial⟩
      | some t =>
        show Gives (warnings.texts.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionShared2SliceU8.call_once () t) _
        unfold warnings.texts.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionShared2SliceU8.call_once core.slice.Slice.strip_prefix
        refine (?_ : Gives (Bind.bind (ok _) _) _)
        rw [bind_tc_ok]
        split
        · simp only [core.slice.cmp.PartialEqSlice.eq_u8,bind_tc_ok]
          exact ⟨_,rfl,trivial⟩
        · exact ⟨_,rfl,trivial⟩) fun o2 _ _ => ?_
    cases o2 with
    | none => exact ⟨_,rfl,⟨rfl,by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega⟩
    | some symbol =>
      refine .either (fun some_ => ?_) fun _ => ⟨_,rfl,⟨rfl,by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega⟩
      have kind : h.sh_type.val ≠ 8 := by
        intro e
        rw [bne_iff_ne] at some_
        exact some_ (UScalar.eq_of_val_eq (by rw [e,bald_elf_types.SHT_NOBITS]; rfl))
      have room := inside h mem kind
      obtain ⟨n,wide,n_⟩ := host.whole h.sh_size
      obtain ⟨t,cast,_⟩ := casts host raw byte (off := h.sh_offset) (count := n) (what := toStr "GNU warning section") (Nat.mod_one _) (by omega)
      obtain ⟨w',push,w'_⟩ := push_gives w (symbol,t) (by omega)
      refine .next ⟨_,wide,rfl⟩ fun x _ (x_ : _ = _) => ?_
      subst x_
      refine .plain ?_
      refine .next ⟨_,cast,rfl⟩ fun x _ (x_ : _ = _) => ?_
      subst x_
      refine .plain ?_
      refine .next ⟨_,push,rfl⟩ fun x _ (x_ : _ = _) => ?_
      subst x_
      exact ⟨_,rfl,⟨rfl,by dsimp only; omega,by dsimp only; omega⟩,by dsimp only; omega⟩

theorem sections_accepts (host : Host σ) (calls : FileCalls σ) (arena : Arena σ) (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True) {d : Slice Std.U8}
    (byte : CastsAt σ U8.Insts.BytemuckPodPod 1 1 d.val) {hs : Slice Shdr}
    (inside : ∀ h ∈ hs.val, h.sh_type.val ≠ 8 → h.sh_offset.val + h.sh_size.val ≤ d.val.length) (st) {e : Ehdr} (other : e.e_machine ≠ bald_elf_types.EM_PPC) (lld common) :
    Gives (warnings.sections (σ := σ) st d hs e lld common) fun r => ∃ v, r = .Ok v := by
  have leaf (g : Slice Std.U8) (w : alloc.vec.Vec (Slice Std.U8 × Slice Std.U8)) : Gives (do
      let s ← bald_input_storage.LinkStorage.with_arena (σ := σ)
        warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections st (w,hs,g,e,common)
      ok (core.result.Result.Ok s) : Result (core.result.Result warnings.Sections anyhow.Error)) fun r => ∃ v, r = .Ok v := by
    obtain ⟨s,run⟩ := kept_gives calls arena st (w,hs,g,e,common)
    rw [run,Std.bind_ok]; exact ⟨_,rfl,_,rfl⟩
  unfold warnings.sections
  simp only [other,Bool.false_eq_true,ite_false]
  refine .next (P := fun _ => True) (.either (fun _ => .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun o _ _ => by
    cases o <;> exact ⟨_,rfl,trivial⟩) fun _ => ⟨_,rfl,trivial⟩) fun names _ _ => ?_
  refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun o _ _ => ?_
  refine .next (P := fun _ => True) (by
    cases o with
    | none => exact ⟨_,rfl,trivial⟩
    | some h =>
      show Gives (warnings.sections.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1ShdrOptionShared2SliceU8.call_once d h) _
      unfold warnings.sections.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1ShdrOptionShared2SliceU8.call_once
      obtain ⟨a,wide1,_⟩ := host.whole h.sh_offset
      obtain ⟨b,wide2,_⟩ := host.whole h.sh_size
      refine .next ⟨_,wide1,rfl⟩ fun x _ (x_ : _ = _) => ?_
      subst x_
      refine .plain (.plain ?_)
      refine .next ⟨_,wide2,rfl⟩ fun x _ (x_ : _ = _) => ?_
      subst x_
      refine .plain (.plain (.plain (.maybe .nothing fun z _ => ?_)))
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
      split <;> exact ⟨_,rfl,trivial⟩) fun strings _ _ => ?_
  refine .either (fun _ => .plain (.either (fun _ => leaf _ _) fun _ => leaf _ _)) fun _ => ?_
  cases strings with
  | none => exact .plain (.either (fun _ => leaf _ _) fun _ => leaf _ _)
  | some t =>
    refine .plain ?_
    obtain ⟨o,found⟩ := calls.search t _
    refine .next ⟨_,found,trivial⟩ fun o _ (_ : True) => ?_
    refine .either (fun _ => ?_) fun _ => .plain (.either (fun _ => leaf _ _) fun _ => leaf _ _)
    obtain ⟨w,read,_⟩ := texts_accepts host calls raw byte inside t
    refine .next ⟨_,read,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact .plain (.plain (.either (fun _ => leaf _ _) fun _ => leaf _ _))

/-- What the tables of a tidy library look like to Bald. -/
structure Good (l : Library (σ := σ)) : Prop where
  symbols : ∀ x ∈ l.sections.val, x.sh_type.val = 11 → Symbols_ l.data.val l.sections.val (l.versym.map Slice.len) x ∧
    ∀ t : Tables, Found (σ := σ) l.data.val l.ehdr l.sections.val x (l.versym.map Slice.len) t →
      ∀ i (h : i < t.syms.val.length), 1 ≤ i → Readable (σ := σ) ⟨l,t.syms,t.strtab,UScalar.cast .Usize x.sh_info⟩ i t.syms.val[i]
  starts : ∀ x ∈ l.sections.val, x.sh_type.val = 11 → l.lld = true → x.sh_info.val ≠ 0
  dynamic : ∀ x ∈ l.sections.val, x.sh_type.val = 6 → Dynamic_ l.data.val l.sections.val x
  inside : ∀ h ∈ l.sections.val, h.sh_type.val ≠ 8 → h.sh_offset.val + h.sh_size.val ≤ l.data.val.length
  needs : ∃ names, parse_verneed (σ := σ) l.data l.sections = ok names
  one : (l.sections.val.filter fun h => h.sh_type.val = 11).length ≤ 1
  alone : (l.sections.val.filter fun h => h.sh_type.val = 6).length ≤ 1

/-- The casts of records that the tables need, beside those of the versions. -/
structure TablesAt (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) : Prop where
  sym : CastsAt σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 8 d
  dyn : CastsAt σ bald_elf_abi.Dyn.Insts.BytemuckPodPod 16 8 d
  byte : CastsAt σ U8.Insts.BytemuckPodPod 1 1 d

open bald_dso_gnu_hash (TableCalls) in
theorem tables_accept (host : Host σ) (joins : Joins σ) (calls : FileCalls σ)
    {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map} (cells : bald_dso_definitions.Cells σ content) (allocates : Allocates σ content) (tables : TableCalls σ) (layouts : Layouts σ)
    (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True) {r : FileTables (σ := σ)} (small : r.library.data.val.length < 2^32)
    (wide : 2^63 ≤ Std.Usize.max) (at_ : TablesAt σ r.library.data.val) (good : Good r.library) {symbols dynamic}
    (few : symbols.strong_undefs.val.length = 0) (within : dynamic.Within 0) :
    ∃ symbols' dynamic', read_tables (σ := σ) FileTables.Insts.Bald_dynamicReadTables r.library.sections r symbols dynamic = ok (.Ok (),symbols',dynamic') := by
  suffices gives : Gives (read_tables (σ := σ) FileTables.Insts.Bald_dynamicReadTables r.library.sections r symbols dynamic) fun u => u.1 = .Ok () by
    obtain ⟨⟨_,s,d⟩,run,rfl⟩ := gives
    exact ⟨s,d,run⟩
  let left (k : Nat) (i : Nat) := ((r.library.sections.val.drop i).filter fun h => h.sh_type.val = k).length
  unfold read_tables read_tables_loop
  refine .next (P := fun it => it = ⟨r.library.sections,0⟩) ⟨_,rfl,rfl⟩ fun it _ it_ => ?_
  subst it_
  have one := good.one
  have alone := good.alone
  refine loop_gives (fun x : core.slice.iter.Iter Shdr × Symbols (σ := σ) × DynamicEntries => x.1.slice = r.library.sections ∧
      (left 11 x.1.i = 0 ∨ Few x.2.1) ∧ left 11 x.1.i ≤ 1 ∧ left 6 x.1.i ≤ 1 ∧ x.2.2.Within (2^61 - left 11 x.1.i * 2^60 - left 6 x.1.i * 2^60))
    (fun x => r.library.sections.val.length - x.1.i) _ ?_ _
    ⟨rfl,.inr (by show symbols.strong_undefs.val.length ≤ _; omega),by simpa [left] using one,by simpa [left] using alone,within.more (Nat.zero_le _)⟩
  rintro ⟨⟨s,i⟩,sy,dy⟩ ⟨same_,few,a,b,within⟩
  dsimp only at same_ few a b within ⊢
  subst same_
  unfold read_tables_loop.body
  cases rest : r.library.sections.val.drop i with
  | nil =>
    refine .next ⟨_,LoopRounds.noItem _ i rest,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact ⟨_,rfl,rfl⟩
  | cons h xs =>
    obtain ⟨go,after,mem⟩ := LoopRounds.item r.library.sections i h xs rest
    have here : i < r.library.sections.val.length := by
      by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at rest; cases rest
    have next (k : Nat) : left k i = left k (i+1) + if h.sh_type.val = k then 1 else 0 := by
      simp only [left,rest,after,List.filter_cons]
      by_cases e : h.sh_type.val = k <;> simp [e]
    refine .next ⟨_,go,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    have n11 := next 11
    have n6 := next 6
    have read : ∃ sy' dy', read_table (σ := σ) FileTables.Insts.Bald_dynamicReadTables h r sy dy = ok (.Ok (),sy',dy') ∧
        (left 11 (i+1) = 0 ∨ Few sy') ∧ dy'.Within (2^61 - left 11 (i+1) * 2^60 - left 6 (i+1) * 2^60) := by
      unfold read_table
      split
      · rename_i kind
        have kind : h.sh_type.val = 11 := by rw [kind]; rfl
        rw [ite_eq_left kind] at n11
        rw [ite_eq_right (by omega)] at n6
        obtain ⟨table,readable⟩ := good.symbols h mem kind
        have refs := within.refs
        obtain ⟨sy',refs',run,refs'_⟩ := read_symbols_accepts host joins calls.toScanCalls cells allocates tables layouts.sym raw small wide at_.sym at_.byte table (good.starts h mem kind)
          (fun g mem kind => good.inside g mem (by omega)) good.needs readable r.par (few.resolve_left (by omega)) (refs := dy.refs) (by omega)
        have run : FileTables.Insts.Bald_dynamicReadTables.symbols (σ := σ) r h sy dy.refs = ok (.Ok (),sy',refs') := run
        simp only [run,Std.bind_ok,uncurry]
        have w := within.more (m := 2^61 - left 11 (i+1) * 2^60 - left 6 (i+1) * 2^60) (by omega)
        exact ⟨_,_,rfl,.inl (by omega),⟨w.audit,w.needed,by dsimp only; omega,w.runpath,w.rpath⟩⟩
      · rename_i kind
        have kind : h.sh_type.val = 6 := by rw [kind]; rfl
        rw [ite_eq_right (by omega)] at n11
        rw [ite_eq_left kind] at n6
        obtain ⟨dy',run,w⟩ := read_dynamic_accepts host calls.scans layouts.dyn at_.dyn small wide (good.dynamic h mem kind) within (by omega)
        have run : FileTables.Insts.Bald_dynamicReadTables.dynamic (σ := σ) r h dy = ok (.Ok (),dy') := run
        simp only [run,Std.bind_ok,uncurry]
        exact ⟨_,_,rfl,few.imp (by omega) id,w.more (by omega)⟩
      · rename_i no11 no6
        have k11 : h.sh_type.val ≠ 11 := fun e => no11 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have k6 : h.sh_type.val ≠ 6 := fun e => no6 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        rw [ite_eq_right k11] at n11
        rw [ite_eq_right k6] at n6
        exact ⟨_,_,rfl,few.imp (by omega) id,within.more (by omega)⟩
    obtain ⟨sy',dy',run,few',within'⟩ := read
    refine .next ⟨_,run,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact .plain ⟨_,rfl,⟨rfl,few',by dsimp only; omega,by dsimp only; omega,within'⟩,by dsimp only; omega⟩

#print axioms sections_accepts
#print axioms tables_accept
#print axioms headers_accepts
#print axioms kept_gives
#print axioms texts_accepts
end bald_dynamic
