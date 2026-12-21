import LinkBatchLengths

/-! Check every selected file, including those with no live output.
Command assignments and objects without symbols cannot trigger a
length rejection. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3100000

def inputHeader (r : Request) (idx : Nat) : Option (Nat × Nat) := do
  let ms ← r.members.toOption
  let b ← (r.regular ++ ms)[idx]?
  let f ← (readInfoAs 8 1 b).toOption
  some (stringSize f, number b (number b 40 8 + f.table*64 + 44) 4)

def tableBytes (r : Request) (o : Object) :=
  ((o.fileSlot.bind (inputHeader r)).map Prod.fst).getD 0

def LengthsChecked (d : NameData) (flags : InputRow → Std.U32) (r : Request) (j : Job) :=
  ∀ o ∈ select j.source.input,
    checkLengths d flags (tableBytes r o) (rowsOf r o) = ok true

def Encodable (r : Request) (j : Job) :=
  ∀ x ∈ activeRows r j, x.spelling.bytes.length < 2^31-1

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {o : Object}

theorem header_read {ms : List ByteArray} {b : ByteArray} {f : FileInfo} {idx : Nat}
    (archive : r.members = .ok ms) (hit : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) :
    inputHeader r idx = some (stringSize f,firstNonlocal f) := by
  simp [inputHeader,Except.toOption,archive,hit,read,firstNonlocal_input read]

private theorem input_lengths (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (mem : o ∈ select j.source.input) :
    tableBytes r o ≤ Std.Usize.max ∧
      ∀ x ∈ rowsOf r o, x.spelling.bytes.length < tableBytes r o := by
  obtain ⟨ms,archive,source⟩ := input_declarations ready
  rcases source.member ((select_exact _ _).mp rfl) mem with cmd | ⟨idx,b,f,atFile,read,_,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    simp [rowsOf,tableBytes,LinkOptions.command]
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,atFile⟩)
  obtain ⟨extent,term⟩ := terminated_names read
  simp only [rowsOf,tableBytes,inputNames,decl.fileSlot,archive,atFile,read,
    Option.bind_some,header_read archive atFile read,Option.map_some,Option.getD_some]
  refine ⟨extent.trans size,?_⟩
  intro x inFile
  obtain ⟨⟨y,i⟩,row,rfl⟩ := List.mem_map.mp inFile
  exact term y (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp row))

theorem checked_iff (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (data : d.Faithful n r j) (flags : InputRow → Std.U32) :
    LengthsChecked d flags r j ↔ Encodable r j := by
  have one (o : Object) (mem : o ∈ select j.source.input) :
      checkLengths d flags (tableBytes r o) (rowsOf r o) = ok true ↔
      ∀ x ∈ rowsOf r o, x.spelling.bytes.length < 2^31-1 := by
    obtain ⟨size,term⟩ := input_lengths ready host mem
    exact lengths_iff d flags size (suffix_fits ready mem) term
      (fun x h => (data.fresh x (List.mem_flatMap.mpr ⟨o,mem,h⟩)).1)
  constructor
  · intro checks x h
    obtain ⟨o,m,hit⟩ := List.mem_flatMap.mp h
    exact (one o m).mp (checks o m) x hit
  · intro all o m
    exact (one o m).mpr fun x h => all x (List.mem_flatMap.mpr ⟨o,m,h⟩)

end LinkReference.Batch
