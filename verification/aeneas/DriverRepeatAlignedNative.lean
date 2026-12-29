import BaldStages
import DriverRepeatAligned

/-! Use the symbol slice of the returned Parsed object itself. In particular
the section comes from the translated sym_shndx call at the same ordinal.
ReadsTables is the parser result supplied by object_file_reads. -/
namespace LinkReference.Equivalence.DriverRepeatAligned
open Aeneas Aeneas.Std bald_output_apply_types
open DriverProductionRoot DriverProductionObserve
open LinkShared (second)
open Relr.Elf.Objects (FileInfo readInfoAs)
open LinkRoutes (Types)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {σ O : Type} [Foreign σ]

private def sectionOf (u : BaldStage.Parsed σ) (j : Nat) (x : bald_elf_abi.Sym) : Nat :=
  if h : j < 2^UScalarTy.Usize.numBits then
    match (u.file.sym_shndx (Std.Usize.ofNatCore j h)).match with
    | .ok k => BaldStage.index x k.val
    | _ => 0
  else 0

def native (view : O → BaldStage.Parsed σ) : Table O bald_elf_abi.Sym where
  symbols u := (view u).file.symbols.val
  read u j x := ⟨BaldStage.text (view u).file.strtab x.st_name.val,
    sectionOf (view u) j x,x.st_info.val,x.st_other.val,x.st_value.val,x.st_size.val⟩

/-- Both fallback branches in sectionOf are unreachable. The provider
has no large COMMON for the parser to rewrite. -/
theorem nativeReads {view : O → BaldStage.Parsed σ} {u : O} {f : FileInfo}
    (h : BaldStage.ReadsTables (view u) second f) : (native view).Reads u f := by
  refine ⟨h.symbols.1,?_⟩
  intro j x z here there
  have same := h.symbols.2 j x z here there
  have ordinary : z.sect ≠ LinkIndex.inputLargeCommon := by
    have mem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? there)
    rw [provider h.read] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide
  obtain ⟨n,k,val,ran,index⟩ := same.sect
  rw [ite_eq_right ordinary] at index
  have section_eq : sectionOf (view u) j x = z.sect := by
    have lt : j < 2^UScalarTy.Usize.numBits := val ▸ n.hBounds
    have pos : Std.Usize.ofNatCore j lt = n := UScalar.eq_of_val_eq val.symm
    rw [sectionOf,dite_eq_left lt,pos,ran]
    exact index
  simp only [native,same.spelling,section_eq,same.info,same.other,same.value,same.size]

variable {T : Types} {front : Front T} {fs : CoreLink.Files} {x : T.Settings}
  {raw : Inputs T.Object} {view : T.Object → BaldStage.Parsed σ}

/-- Local parser results, with no hypothesis about resolution or the
contents of any object that was not returned by this indexed worker. -/
def Tables (front : Front T) (x : T.Settings) (view : T.Object → BaldStage.Parsed σ) : Prop :=
  ∀ i (lt : i < paths.length) u, front.eager x i paths[i] second = some u →
    ∀ f, readInfoAs 8 1 second = .ok f → BaldStage.ReadsTables (view u) second f

/-- In particular DriverReadJoin.Batch.reading supplies these results
with the identity view. Match the worker by index even for equal bytes. -/
theorem ofReading (disk : DriverScopeDisk.Reads fs .repeated)
    (opened : expand front fs x paths = some raw)
    (reading : BaldStage.SameReading (raw.map fun u => view u.object) (raw.map Raw.bytes)) :
    Tables front x view := by
  rw [BaldStage.SameReading,List.forall₂_map_left_iff,List.forall₂_map_right_iff,
    List.forall₂_same] at reading
  intro i lt u eager f parsed
  obtain ⟨b,v,src,got,pos⟩ := (expand_iff.mp opened).2 i lt
  cases Option.some.inj ((source disk i lt).symm.trans src)
  cases Option.some.inj (got.symm.trans eager)
  exact (reading _ (List.mem_of_getElem? pos) f parsed).toReadsTables

theorem nativeAligned (disk : DriverScopeDisk.Reads fs .repeated)
    (opened : expand front fs x paths = some raw) (tables : Tables front x view) :
    ∀ (i : Nat) (u : Raw T.Object) (obj : SystemLink.ObjectFile), raw[i]? = some u →
      SystemLink.ObjectFile.read u.path u.bytes = .ok obj →
      (native view).project u.object = obj.symbols.toList :=
  aligned disk opened fun i lt u eager f read => nativeReads (tables i lt u eager f read)

/-- The very same parse also identifies the buffer used for offers. -/
theorem buffers (disk : DriverScopeDisk.Reads fs .repeated)
    (opened : expand front fs x paths = some raw) (tables : Tables front x view)
    (cmd : front.command fs DriverFreshExits.argv = some (x,paths)) :
    Reads front fs x (fun u => BaldStage.bytesOf (view u).file.data) := by
  refine ⟨cmd,?_⟩
  intro i lt b src
  obtain ⟨c,u,get,eager,_⟩ := (expand_iff.mp opened).2 i lt
  cases Option.some.inj (get.symm.trans src)
  cases Option.some.inj ((source disk i lt).symm.trans get)
  exact ⟨u,eager,(tables i lt u eager _ LinkShared.read₂.1).bytes⟩

#print axioms nativeReads
#print axioms ofReading
#print axioms nativeAligned
#print axioms buffers
end LinkReference.Equivalence.DriverRepeatAligned
