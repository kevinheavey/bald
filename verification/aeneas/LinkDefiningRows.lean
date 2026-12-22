import LinkDefiningHeader
import LinkTargetExtended

/-! Project the translated symbol reader into the types used by
the SIZE calculation. The files follow extraction order, skipping
the synthetic command object. No writer-local owner is substituted. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
open Relr.Elf Relr.Elf.Objects Direct.bald_input_types
namespace LinkReference.Defining
set_option maxHeartbeats 3800000
set_option maxRecDepth 16384

def toSymbol (s : Locals.bald_elf_abi.Sym) : Direct.bald_elf_abi.Sym :=
  ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩

def projectFile (seed : ObjectFile) (b : ByteArray) (f : FileInfo) : ObjectFile :=
  let syms := (LocalValue.source b f).symbols
  { seed with elf32 := false, big_endian := false, sections := headers b f,
              first_global := Keys.hostIndex (firstNonlocal f)
              shndx_ext := Binding.extra b f
              symbols := .from (syms.val.map toSymbol) (by simp) }

def inputFile (seed : ObjectFile) (r : Request) (file : Nat) : Result ObjectFile :=
  match r.members with
  | .error _ => fail .panic
  | .ok ms =>
    match (r.regular ++ ms)[file]? with
    | none => fail .arrayOutOfBounds
    | some b =>
      match readInfoAs 8 1 b with
      | .error _ => fail .panic
      | .ok f => ok (projectFile seed b f)

def fileTable (seed : ObjectFile) (r : Request) (j : Job) : Result (Slice ObjectFile) := do
  let order ← loadFiles j
  let fs ← order.mapM (inputFile seed r)
  if h : fs.length ≤ Std.Usize.max then ok (.from fs h) else fail .integerOverflow

structure Loaded (seed : ObjectFile) (r : Request) (j : Job) (fs : Slice ObjectFile) : Prop where
  run : fileTable seed r j = ok fs
  length : fs.val.length = (files j).length
  entry : ∀ (i file : Nat) b f ms, (files j)[i]? = some file → r.members = .ok ms →
    (r.regular ++ ms)[file]? = some b → readInfoAs 8 1 b = .ok f →
    fs.val[i]? = some (projectFile seed b f)

theorem map_slots {α β : Type} {xs : List α} {g : α → Result β}
    (valid : ∀ x ∈ xs, ∃ y, g x = ok y) :
    ∃ ys : List β, xs.mapM g = ok ys ∧ ys.length = xs.length ∧
      ∀ (i : Nat) x y, xs[i]? = some x → g x = ok y → ys[i]? = some y := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨y,head⟩,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨ys,tail,len,entry⟩ := ih rest
    refine ⟨y::ys,?_,by simp [len],?_⟩
    · rw [List.mapM_cons,head,bind_tc_ok,tail,bind_tc_ok]; rfl
    rintro (_ | i) a b hit read
    · simp at hit
      subst a
      exact congrArg some (Result.ok_injective (head.symm.trans read))
    exact entry i a b hit read

theorem loaded {r : Request} {j : Job} (ready : prepare r = .ok j) (fits : FitsFiles j)
    (seed : ObjectFile) : ∃ fs, Loaded seed r j fs := by
  have valid (file) (mem : file ∈ files j) : ∃ y, inputFile seed r file = ok y := by
    obtain ⟨ms,b,f,archive,slot,read,_⟩ := selected_file ready mem
    exact ⟨projectFile seed b f,by simp [inputFile,archive,slot,read]⟩
  obtain ⟨ys,run,len,entry⟩ := map_slots valid
  have room := len.le.trans fits.2
  refine ⟨.from ys room,?_,by rw [Slice.from_val,len],?_⟩
  · rw [fileTable,load_files,bind_ok,run,bind_ok,dite_eq_left room]
  intro i file b f ms hit archive slot read
  rw [Slice.from_val]
  exact entry i file _ hit (by simp [inputFile,archive,slot,read])

end LinkReference.Defining
