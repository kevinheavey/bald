import ReaderRows
import ParseReads

/-! The rows that `relas_for` returns for a loaded section of a parsed object. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
open Relr.Elf (number)
open Relr.Elf.Objects (Section FileInfo readInfoAs)
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

theorem machine_ok {lld} {d : Slice Std.U8} {m} (h : MachineBy lld d m) (fits : 20 ≤ d.val.length) (x86 : number (bytes d.val) 18 2 = 62) :
    m = 62#u16 := by
  obtain ⟨o,cut,word⟩ := h
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at cut
  split at cut
  case isFalse no => exact (no ⟨by simp,by simpa using fits⟩).elim
  cases same cut
  dsimp only [core.option.Option.map_or] at word
  unfold parse_impl.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8U16.call_once at word
  peel word with x first
  peel word with y second
  cases same word
  have a := at_ok first
  have b := at_ok second
  have pair := pair_number d.val 18 (by omega)
  rw [x86,LinkFields.number_unsigned _ _ _ (by omega),LinkFields.number_unsigned _ _ _ (by omega),Stub.single _ _ (by omega),
    Stub.single _ _ (by omega)] at pair
  have pair : 62 = d.val[18].val + 256 * d.val[19].val := pair
  have a : d.val[18]? = some x := by simpa [List.slice,List.getElem?_take] using a
  have b : d.val[19]? = some y := by simpa [List.slice,List.getElem?_take] using b
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp b
  apply UScalar.eq_of_val_eq
  rw [Stub.word16]
  simp [Stub.unsigned,Array.make]
  omega

/-- A binary search returns the index of an element that its function calls equal. -/
theorem search_ok {F T : Type} {cmp : core.ops.function.FnMut F T Ordering} {s : Slice T} : ∀ (size : Nat) {f base bound i},
    core.slice.Slice.binary_search_by.search cmp s f base size bound = ok (.Ok i) →
    ∃ f1 f2 x, s.val[i.val]? = some x ∧ cmp.call_mut f1 x = ok (.eq,f2) := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro f base bound i h
    rw [core.slice.Slice.binary_search_by.search] at h
    split at h
    · peel h with p step
      obtain ⟨o,f'⟩ := p
      exact ih _ (by omega) h
    · split at h
      · rename_i last
        peel h with p step
        obtain ⟨o,f'⟩ := p
        dsimp only [Std.uncurry] at h
        cases o with
        | lt => cases same h
        | gt => cases same h
        | eq =>
          cases same h
          exact ⟨_,_,_,by simp,step⟩
      · cases same h

theorem relas_for_ok {u : bald_input_types.ObjectFile (σ := σ)} {i : Std.Usize} {r} {x : Shdr}
    (later : ∀ z ∈ u.lazy_relas.val, ∃ h, u.sections.val[z.target.val]? = some h ∧ ¬Loaded h)
    (here : u.sections.val[i.val]? = some x) (loaded : Loaded x)
    (h : bald_input_types.ObjectFile.relas_for (σ := σ) u i = ok r) :
    ∃ rows, r = .Ok rows ∧ RelaTables.get u.relas i = ok rows := by
  unfold bald_input_types.ObjectFile.relas_for at h
  peel h with o kept
  have none_ : o = none := by
    unfold bald_input_types.ObjectFile.lazy_relas_for at kept
    peel kept with b _b
    obtain ⟨_,kept⟩ | ⟨_,kept⟩ := tested kept
    · exact (same kept).symm
    peel kept with r1 _r
    peel kept with b1 _b
    obtain ⟨_,kept⟩ | ⟨_,kept⟩ := tested kept
    · peel kept with r2 search
      peel kept with o1 found_
      peel kept with cf go
      cases r2 with
      | Err e =>
        cases same found_
        obtain ⟨v,no,_⟩ | ⟨_,rfl⟩ := tried.mp go
        · cases no
        · exact (same kept).symm
      | Ok j =>
        exfalso
        obtain ⟨f1,f2,z,at_,equal⟩ := search_ok _ search
        obtain ⟨h1,target,no⟩ := later z (List.mem_of_getElem? at_)
        have equal : (do
            let (k,f) ← bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize.call_mut (σ := σ) f1 z
            let c ← core.cmp.OrdUsize.cmp k i
            ok (c,f)) = ok (.eq,f2) := equal
        peel equal with p keyed
        obtain ⟨k,f3⟩ := p
        dsimp only [Std.uncurry] at equal
        peel equal with c compared
        cases same equal
        have key : k.val = z.target.val := by
          unfold bald_input_types.ObjectFile.lazy_relas_for.closure.Insts.CoreOpsFunctionFnMutTupleShared1LazyRelocationsUsize.call_mut at keyed
          peel keyed with t1 aim
          peel keyed with t2 cast_
          cases same keyed
          cases same cast_
          cases same aim
          simp
        have whole : k.val = i.val := by
          have e : core.cmp.impls.OrdUsize.cmp k i = .eq := same compared
          simp only [core.cmp.impls.OrdUsize.cmp] at e
          exact Nat.compare_eq_eq.mp e
        rw [← key,whole,here] at target
        cases target
        exact no loaded
    · exact (same kept).symm
  subst none_
  peel h with rows found_
  exact ⟨rows,(same h).symm,found_⟩

/-- The record as a type of the crate that the stages use. -/
def rela (x : Rela) : bald_output_apply_types.bald_elf_abi.Rela := ⟨x.r_offset,x.r_info,x.r_addend⟩

/-- The rows beside the object are those that `relas_for` returns for its loaded sections. -/
def Beside (a : bald_input_types.ObjectFile (σ := σ)) (rows : Nat → List bald_output_apply_types.bald_elf_abi.Rela) : Prop :=
  ∀ (i : Std.Usize) x, a.sections.val[i.val]? = some x → Loaded x →
    ∃ r, bald_input_types.ObjectFile.relas_for (σ := σ) a i = ok (.Ok r) ∧ ∀ l, Listed r l → rows i.val = l.map rela

/-- No REL table relocates a section that the loader maps. GNU ld refuses such an object, and so does Bald in its mode. LLD reads it. Compilers write RELA or CREL for x86-64. -/
def Explicit (f : FileInfo) : Prop := ∀ t ∈ f.sections.toList, t.kind = 9 → ∀ s ∈ f.sections.toList, s.index = t.info → s.flags &&& 2 = 0

/-- **Bald reads the relocations of an x86-64 object as the reference does**, in either mode and so by default. LLD's rules are for objects without versions
in their names, as in `object_file_reads_any`, and without REL tables of loaded sections. -/
theorem object_file_relocations_any (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (mode : options.lld = true → a.versioned_globals = false)
    (gnu : options.lld = false → bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false) (explicit : options.lld = true → Explicit f)
    (unmarked : Relr.Elf.bytes (bytes d.val) 14 ≠ 2 ∧ Relr.Elf.bytes (bytes d.val) 15 ≠ 1)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file) (beside : Beside a u.rows)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) : BaldStage.Reads u (bytes d.val) f := by
  obtain ⟨hs,scan,t,o,⟨p,relocs,isRelas,isLazy⟩,_⟩ := object_stores_any layouts mode run ok_
  have tables := LinkObjects.tables ok_
  have head := (header_of ok_).1
  refine ⟨object_file_reads_any layouts mode run same_ ok_,fun s mem loaded plain rs is_ => ?_⟩
  have len : a.sections.val.length = f.sections.size := by
    rw [← o.repaired.length_eq]; exact (rows_agree o.headers tables).1
  have few : a.sections.val.length < 2^32 := by rw [len]; exact tables.2.1
  obtain ⟨q,data,sections_,machine,all,later,_⟩ := reader_by gnu few (fun none_ j x here is => by
    have := o.seen.rows none_ j x (List.getElem?_eq_some_iff.mp here).1 here
    unfold IsTable at is
    omega) relocs
  have own : f.sections[s.index]? = some s := by
    obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at here
    rw [(tables.2.2.1 _ _ here).2.1]; exact here
  have heads : ∀ (i : Nat) x, a.sections.val[i]? = some x → ∃ s, f.sections[i]? = some s ∧ s.index = i ∧ Head x s := by
    intro i y here
    obtain ⟨x,s,repaired,get,index,row⟩ := section_read o tables here
    obtain ⟨_,b,c,d,e,_,g,_⟩ := same_kind repaired
    exact ⟨s,get,index,b ▸ row.kind,c ▸ row.flags,d ▸ row.start,e ▸ row.size,g ▸ row.info⟩
  have lt : s.index < a.sections.val.length := by rw [len]; exact (Array.getElem?_eq_some_iff.mp own).1
  obtain ⟨s',at_,index,here⟩ := heads _ _ (List.getElem?_eq_getElem lt)
  cases own.symm.trans at_
  let i : Std.Usize := Std.Usize.ofNatCore s.index (by have := a.sections.property; scalar_tac)
  have is : i.val = s.index := by simp [i]
  obtain ⟨r,returned,listed⟩ := beside i _ (by rw [is]; exact List.getElem?_eq_getElem lt) (loaded_of here loaded)
  obtain ⟨rows,e,found_⟩ := relas_for_ok (by rw [isLazy]; exact later) (by rw [is]; exact List.getElem?_eq_getElem lt) (loaded_of here loaded) returned
  cases e
  rw [isRelas] at found_
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := q
  dsimp only at data sections_ machine
  subst data sections_
  obtain ⟨l,known,eq⟩ := relocations_match relas_ (fun x at_ two => unmarked.1 (by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
      rw [byte_at lt,e,two]
      rfl)) (fun x at_ one => unmarked.2 (by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
      rw [byte_at lt,e,one]
      rfl)) (machine_ok machine (by have := head.size; rw [bytes_size] at this; omega) head.machine) all heads len ok_ mem loaded plain is (fun yes t there nine e => loaded (explicit yes t there nine s mem e.symm)) found_ is_
  rw [← is,listed l known,← eq,List.map_map]
  rfl

/-- The same in GNU mode, for every object. -/
theorem object_file_relocations (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (gnu : options.lld = false)
    (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (unmarked : Relr.Elf.bytes (bytes d.val) 14 ≠ 2 ∧ Relr.Elf.bytes (bytes d.val) 15 ≠ 1)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file) (beside : Beside a u.rows)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) : BaldStage.Reads u (bytes d.val) f :=
  object_file_relocations_any layouts relas_ (fun yes => by rw [gnu] at yes; cases yes) (fun _ => gnu_) (fun yes => by rw [gnu] at yes; cases yes) unmarked run same_ beside ok_

#print axioms object_file_relocations
#print axioms object_file_relocations_any

end bald_input_parse
