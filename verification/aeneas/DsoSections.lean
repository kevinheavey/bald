import DsoKeys
import DsoStrings

/-! What the parser keeps of the section and program headers. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_definitions (collected)
open bald_elf_abi (Shdr Phdr Ehdr)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A program header has these fields. -/
structure PhdrOf (l : List Std.U8) (h : Phdr) : Prop where
  kind : h.p_type.val = unsigned (field l 0 4)
  flags : h.p_flags.val = unsigned (field l 4 4)
  addr : h.p_vaddr.val = unsigned (field l 16 8)
  size : h.p_memsz.val = unsigned (field l 40 8)

/-- The addresses that the loader protects after it relocated the library, each with its size. -/
def guarded (hs : List Phdr) : List (Std.U64 × Std.U64) :=
  (hs.filter fun h => h.p_type.val = 0x6474e552).map fun h => (h.p_vaddr,h.p_memsz)

theorem relro_ok {hs : Slice Phdr} {v} (run : relro hs = ok v) : v.val = guarded hs.val := by
  unfold relro at run
  peel run with i iter
  peel run with f filter_
  peel run with m map_
  have yields := (((core.iter.traits.iterator.Iterator.Yields.ofSlice hs 0).filter relro.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PhdrBool ()
    (fun h => decide (h.p_type.val = 0x6474e552)) fun h _ => by
      show relro.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PhdrBool.call_mut () h = _
      unfold relro.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PhdrBool.call_mut
      congr 2
      refine decide_eq_decide.mpr ⟨fun h => by rw [h,bald_elf_types.PT_GNU_RELRO]; rfl,fun h => UScalar.eq_of_val_eq (by rw [h,bald_elf_types.PT_GNU_RELRO]; rfl)⟩)).map
    relro.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PhdrPairU64U64 () (fun h => (h.p_vaddr,h.p_memsz)) fun h _ => rfl
  cases same iter
  cases same filter_
  cases same map_
  exact collected yields run

/-- The arena of a link runs a function on itself, and a table in it has the value that it is filled with. -/
structure Arena (σ : Type) [Foreign σ] [Calls σ] : Prop where
  within : ∀ {F R : Type} {f : core.ops.function.FnOnce F (bald_input_storage.LinkArena (σ := σ)) (R × bald_input_storage.LinkArena (σ := σ))} {st c r},
    bald_input_storage.LinkStorage.with_arena (σ := σ) f st c = ok r → ∃ a a', f.call_once c a = ok (r,a')
  filled : ∀ {T : Type} {copy : core.marker.Copy T} {a n x s a'}, bald_input_storage.LinkArena.slice (σ := σ) copy a n x = ok (s,a') → s.val = List.replicate n.val x

theorem kept_ok (arena : Arena σ) {st c s}
    (run : bald_input_storage.LinkStorage.with_arena (σ := σ)
      warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections st c = ok s) : s.headers = c.2.1 := by
  obtain ⟨a,a',run⟩ := arena.within run
  change warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections.call_once c a = _ at run
  unfold warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections.call_once at run
  peel run with r copy
  peel run with i ident
  peel run with q fill
  peel run with s4 first
  cases same run
  have filled := arena.filled fill
  have at_ : (0#usize : Std.Usize).val < q.1.val.length := by rw [filled]; simp
  obtain ⟨y,get,is⟩ := Straight.result (Slice.index_usize_spec q.1 0#usize at_)
  rw [← same (get.symm.trans first),is]
  simp [filled]

theorem sections_ok (arena : Arena σ) {st d hs} {e : Ehdr} {lld common s} (other : e.e_machine ≠ bald_elf_types.EM_PPC)
    (run : warnings.sections (σ := σ) st d hs e lld common = ok (.Ok s)) : s.headers = hs := by
  have leaf {g : Slice Std.U8} {w : alloc.vec.Vec (Slice Std.U8 × Slice Std.U8)} (run : (do
      let s ← bald_input_storage.LinkStorage.with_arena (σ := σ)
        warnings.sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleMut11LinkArenaShared2Sections st (w,hs,g,e,common)
      ok (core.result.Result.Ok s) : Result (core.result.Result warnings.Sections anyhow.Error)) = ok (.Ok s)) : s.headers = hs := by
    have ⟨_,stored,ends⟩ := bind_ok.mp run
    cases same ends; exact kept_ok arena stored
  unfold warnings.sections at run
  cases lld with
  | true =>
    peel run with names a1
    peel run with o a2
    peel run with strings a3
    peel run with g a4
    exact leaf run
  | false =>
  simp only [other,Bool.false_eq_true,ite_false] at run
  peel run with names a1
  peel run with o a2
  peel run with strings a3
  cases strings with
  | none =>
    peel run with g a4
    exact leaf run
  | some t =>
    dsimp only at run
    peel run with what a4
    peel run with o1 a5
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with r a6
      peel run with cf go
      obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
      · peel run with g a7
        exact leaf run
      · exact (residual run).elim
    · peel run with g a6
      exact leaf run

#print axioms relro_ok
#print axioms sections_ok

end bald_dynamic
