import DsoAcceptFile
import DsoAcceptVersions

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bald accepts a tidy library. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open Relr.Elf (number)
open LinkBytes (bytes)
open bald_dso_tables
open bald_dso_definitions (Joins Source)
open bald_dso_gnu_hash (TableCalls)
open bald_elf_abi (Shdr Ehdr)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The program headers are whole, if there are any. -/
def Loaded (d : List Std.U8) (e : Ehdr) : Prop :=
  e.e_phnum.val = 0 ∨ e.e_phentsize.val = 56 ∧ e.e_phoff.val % 8 = 0 ∧ e.e_phoff.val + e.e_phnum.val * 56 ≤ d.length

/-- The casts that succeed, as each table is at a multiple of the alignment of its records. -/
structure FileAt (σ : Type) [Foreign σ] [Calls σ] (d : List Std.U8) : Prop extends TablesAt σ d where
  file : CastsAt σ Ehdr.Insts.BytemuckPodPod 64 8 d
  section_ : CastsAt σ Shdr.Insts.BytemuckPodPod 64 8 d
  program : CastsAt σ bald_elf_abi.Phdr.Insts.BytemuckPodPod 56 8 d
  half : CastsAt σ U16.Insts.BytemuckPodPod 2 2 d

/-- What the parser asks of the version tables, for these headers. -/
structure Versioned (d : List Std.U8) (hs : List Shdr) : Prop where
  index : ∀ x ∈ hs, x.sh_type.val = 0x6fffffff → x.sh_entsize.val = 2 ∧ x.sh_size.val % 2 = 0 ∧ x.sh_offset.val % 2 = 0 ∧ x.sh_offset.val + x.sh_size.val ≤ d.length
  defined : ∀ x ∈ hs, x.sh_type.val = 0x6ffffffd → x.sh_offset.val % 4 = 0 ∧ x.sh_offset.val + x.sh_size.val ≤ d.length ∧
    ∃ t, hs[x.sh_link.val]? = some t ∧ Strings d t ∧ ∃ count,
      SystemLink.Stages.chained (bytes d) (x.sh_offset.val + x.sh_size.val) t.sh_size.val count x.sh_offset.val = true

theorem defaults (calls : FileCalls σ) : ∃ s : Symbols (σ := σ), Symbols.Insts.CoreDefaultDefault.default = ok s ∧ s.strong_undefs.val.length = 0 := by
  obtain ⟨m,map⟩ := calls.maps rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
  obtain ⟨c,full⟩ := calls.full m
  suffices gives : Gives (Symbols.Insts.CoreDefaultDefault.default (σ := σ)) fun s => s.strong_undefs.val.length = 0 from gives
  unfold Symbols.Insts.CoreDefaultDefault.default
  refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun b _ _ => ?_
  refine .next (P := fun _ => True) (by
    unfold bald_dso_definitions.Definitions.Insts.CoreDefaultDefault.default bald_dso_definitions.Definitions.eager
    refine .next ⟨_,map,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .next ⟨_,full,trivial⟩ fun x _ (_ : True) => ?_
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun ro _ _ => ?_
    exact ⟨_,rfl,trivial⟩) fun d _ _ => ?_
  refine .next (P := fun v => v.val.length = 0) ⟨_,rfl,rfl⟩ fun v _ v_ => ?_
  exact ⟨_,rfl,v_⟩

theorem starts : ∃ d, DynamicEntries.Insts.CoreDefaultDefault.default = ok d ∧ d.Within 0 := by
  suffices gives : Gives DynamicEntries.Insts.CoreDefaultDefault.default fun d => d.Within 0 from gives
  unfold DynamicEntries.Insts.CoreDefaultDefault.default
  refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun b _ _ => ?_
  refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun o _ _ => ?_
  refine .next (P := fun v => v.val.length = 0) ⟨_,rfl,rfl⟩ fun v _ v_ => ?_
  refine .next (P := fun v => v.val.length = 0) ⟨_,rfl,rfl⟩ fun w _ w_ => ?_
  exact ⟨_,rfl,⟨Nat.le_of_eq v_,Nat.le_of_eq v_,Nat.le_of_eq w_,Nat.le_of_eq v_,Nat.le_of_eq v_⟩⟩

theorem parse_accepts (host : Host σ) (joins : Joins σ) (calls : FileCalls σ)
    {content : bald_dso_definitions.cell.MapCell (σ := σ) → Option bald_dso_definitions.Map} (cells : bald_dso_definitions.Cells σ content) (allocates : Allocates σ content) (arena : Arena σ) (tables : TableCalls σ) (layouts : Layouts σ)
    (defined_ : DefinedLayouts σ) (half : Casts σ U16.Insts.BytemuckPodPod 2 fun l x => x.val = unsigned l) (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun _ _ => True)
    {d : Slice Std.U8} (at_ : FileAt σ d.val) (definedAt : DefinedAt σ d.val) (small : d.val.length < 2^32) (headed : Headed d.val) {lld : Bool}
    (good : ∀ e (hs : Slice Shdr), Headers d.val e hs.val → Loaded d.val e ∧ Versioned d.val hs.val ∧
      (lld = true → ∀ nm, bald_input_policy.versions.check (σ := σ) nm d hs = ok (.Ok ())) ∧ ∀ (l : Library (σ := σ)) names, l.data = d → l.sections = hs →
      l.lld = lld → parse_verdef (σ := σ) l.name d hs = ok (.Ok names) → l.versions.val = names.val → parse_versym (σ := σ) l.name d hs = ok (.Ok l.versym) → Good l)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (par storage) {nm : String} (named : nm.toByteArray.size ≤ Std.Usize.max) (fallback needed) :
    ∃ u, SharedObject.parse_with_policy (σ := σ) par storage nm fallback d needed lld = ok (.Ok u) := by
  have wide : 2^63 ≤ Std.Usize.max := by
    simp only [Usize.max,Usize.numBits_def,UScalarTy.numBits,host.wide]; decide
  suffices gives : Gives (SharedObject.parse_with_policy (σ := σ) par storage nm fallback d needed lld) fun r => ∃ u, r = .Ok u by
    obtain ⟨_,run,u,rfl⟩ := gives
    exact ⟨u,run⟩
  unfold SharedObject.parse_with_policy
  refine .next (P := fun _ => True) (by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
    dsimp only
    rw [dite_eq_left (by simpa using named)]
    exact ⟨_,rfl,trivial⟩) fun s _ _ => ?_
  obtain ⟨⟨e,hs⟩,top,_⟩ := headers_accepts host layouts.file layouts.section_ (nm := s) at_.file at_.section_ headed
  have headers_ := headers_ok host layouts.file layouts.section_ top
  obtain ⟨loaded,versioned,checked,good⟩ := good e hs headers_
  refine .next ⟨_,top,rfl⟩ fun x _ (x_ : _ = _) => ?_
  subst x_
  refine .plain ?_
  dsimp only
  have machine : e.e_machine.val = 62 := by
    rw [headers_.file.machine,field_field _ _ _ _ _ (by decide),Nat.zero_add]; exact headed.machine
  have x86 : e.e_machine = 62#u16 := UScalar.eq_of_val_eq (by rw [machine]; rfl)
  have valid (phdrs) : security.validate (σ := σ) d phdrs e lld = ok (.Ok ()) := by
    unfold security.validate
    rw [ite_eq_left (by rw [x86,bald_elf_types.EM_AARCH64]; decide)]
  refine .either (fun none_ => ?one) fun some_ => ?two
  case' one => refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun phdrs _ _ => ?_
  case' two =>
    obtain ⟨stride,even,room⟩ := loaded.resolve_left fun h => some_ (UScalar.eq_of_val_eq h)
    obtain ⟨size,size_run⟩ := at_.program.size
    have size_ := layouts.program.size _ size_run
    refine .plain ?_
    refine .next ⟨_,size_run,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    have equal : (UScalar.cast .Usize e.e_phentsize : Std.Usize) = size := UScalar.eq_of_val_eq (by
      rw [size_,show (UScalar.cast .Usize e.e_phentsize : Std.Usize).val = e.e_phentsize.val by simp,stride])
    refine .next (P := fun b => b = false) ⟨_,rfl,by simp [equal]⟩ fun x _ x_ => ?_
    subst x_
    refine .either (fun h => nomatch h) fun _ => ?_
    refine .plain ?_
    obtain ⟨phdrs,cast,_⟩ := casts host layouts.program at_.program (off := e.e_phoff) (count := UScalar.cast .Usize e.e_phnum) (what := toStr "program headers") even
      (by rw [show (UScalar.cast .Usize e.e_phnum : Std.Usize).val = e.e_phnum.val by simp]; exact room)
    refine .next ⟨_,cast,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain ?_
    dsimp only
  all_goals
    refine .next ⟨_,valid _,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain (.plain ?_)
    dsimp only
    obtain ⟨so,owner⟩ := calls.owner storage
    refine .next ⟨_,owner,trivial⟩ fun so _ (_ : True) => ?_
    obtain ⟨names,defs,_⟩ := verdef_accepts host defined_ definedAt (nm := s) versioned.defined
    refine .next ⟨_,defs,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain ?_
    dsimp only
    obtain ⟨versions,keep⟩ := calls.retained so names
    refine .next ⟨_,keep,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    obtain ⟨index,marks,_⟩ := versym_accepts host half at_.half (nm := s) versioned.index
    refine .next ⟨_,marks,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain ?_
    dsimp only
    refine .either (fun yes => .next ⟨_,checked yes s,rfl⟩ fun x _ (x_ : _ = _) => ?_) fun _ => ?_
    on_goal 1 =>
      subst x_
      refine .plain ?_
      dsimp only
  all_goals
    obtain ⟨symbols,start1,few⟩ := defaults calls
    refine .next ⟨_,start1,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    obtain ⟨dynamic,start2,within⟩ := starts
    refine .next ⟨_,start2,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    obtain ⟨symbols1,dynamic1,read⟩ := tables_accept host joins calls cells allocates tables layouts raw (r := ⟨par,⟨s,d,e,phdrs,hs,storage,index,versions,lld⟩⟩) small wide
      at_.toTablesAt (good ⟨s,d,e,phdrs,hs,storage,index,versions,lld⟩ names rfl rfl rfl defs (held keep) marks) few within
    refine .next ⟨_,read,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    refine .plain ?_
    dsimp only
    refine .next (P := fun _ => True) (by
      cases dynamic1.soname with
      | some x => exact ⟨_,rfl,trivial⟩
      | none =>
        obtain ⟨w,copy,_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 fallback (fun _ _ => rfl))
        exact ⟨w,copy,trivial⟩) fun soname _ _ => ?_
    refine .next (P := fun _ => True) (by
      unfold searched
      refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun b _ _ => ?_
      split <;> exact ⟨_,rfl,trivial⟩) fun runpath _ _ => ?_
    refine .next (P := fun b => b = false) ⟨_,by rw [x86]; rfl,rfl⟩ fun x _ x_ => ?_
    subst x_
    refine .next (P := fun _ => True) (.either (fun h => nomatch h) fun _ => ⟨_,rfl,trivial⟩) fun variant _ _ => ?_
    refine .next (P := fun _ => True) (.either (fun _ => ⟨_,rfl,trivial⟩) fun _ => ?_) fun threads _ _ => ?_
    · refine .next (P := fun it => it = ⟨hs,0⟩) ⟨_,rfl,rfl⟩ fun it _ it_ => ?_
      subst it_
      obtain ⟨b,j,run⟩ := any_gives (core.iter.traits.iterator.IteratorSliceIter Shdr)
        SharedObject.parse_with_policy.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2ShdrBool () (core.iter.traits.iterator.Iterator.Yields.ofSlice hs 0) fun h _ => by
          obtain ⟨f,flag,_⟩ : ∃ f, bald_elf_types.SHF_TLS = ok f ∧ True := by
            unfold bald_elf_types.SHF_TLS
            first
              | exact ⟨_,Straight.shl _ _ (by decide),trivial⟩
              | exact ⟨_,rfl,trivial⟩
          refine ⟨h.sh_flags &&& f != 0#u64,?_⟩
          show SharedObject.parse_with_policy.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2ShdrBool.call_mut () h = _
          unfold SharedObject.parse_with_policy.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2ShdrBool.call_mut
          simp only [flag,lift,Std.bind_ok]
      have run : core.slice.iter.IteratorSliceIter.any SharedObject.parse_with_policy.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2ShdrBool ⟨hs,0⟩ () = ok (b,j) := run
      exact .next ⟨_,run,trivial⟩ fun _ _ (_ : True) => ⟨_,rfl,trivial⟩
    refine .next (P := fun _ => True) ⟨_,rfl,trivial⟩ fun b _ _ => ?_
    obtain ⟨i1,ident1,_⟩ := Straight.result (Array.index_usize_spec e.e_ident bald_elf_types.EI_WIDENED_ELF32 (by simp [bald_elf_types.EI_WIDENED_ELF32]))
    refine .next ⟨_,ident1,trivial⟩ fun i1 _ (_ : True) => ?_
    obtain ⟨i2,ident2,_⟩ := Straight.result (Array.index_usize_spec e.e_ident bald_elf_types.EI_TRANSCODED_MSB (by simp [bald_elf_types.EI_TRANSCODED_MSB]))
    refine .next ⟨_,ident2,trivial⟩ fun i2 _ (_ : True) => ?_
    obtain ⟨i3,features⟩ := calls.features d hs e
    refine .next ⟨_,features,trivial⟩ fun i3 _ (_ : True) => ?_
    refine .next (sections_accepts host calls arena raw at_.byte (hs := hs) (good ⟨s,d,e,phdrs,hs,storage,index,versions,lld⟩ names rfl rfl rfl defs (held keep) marks).inside
      storage (by rw [x86,bald_elf_types.EM_PPC]; decide) _ _) fun x _ x_ => ?_
    obtain ⟨secs,rfl⟩ := x_
    refine .plain ?_
    dsimp only
    obtain ⟨set,made⟩ := calls.sets (T := Slice Std.U8) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    refine .next ⟨_,made,trivial⟩ fun set _ (_ : True) => ?_
    exact ⟨_,rfl,_,rfl⟩

#print axioms parse_accepts
end bald_dynamic
