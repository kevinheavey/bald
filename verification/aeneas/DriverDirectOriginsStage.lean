import DriverDirectOriginsBatch
import ParseReads

/-! Projection of the direct-file parser result to the stage types.
The caller proof for eager_unit_at remains open. The parser and stage have distinct ObjectFile types. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverDirectOrigins
open Relr.Elf.Objects (readInfoAs)

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]

/-- Carry the parser's spelling and origin words into a stage object with
the supplied scan rank. The other fields come from the existing table
bridge. This projection does not set a load order. -/
def project (a : bald_input_types.ObjectFile (σ := σ)) (rank : Std.U32)
    (p : BaldStage.Parsed τ) : BaldStage.Parsed τ :=
  { p with file := { p.file with
      «name» := a.name
      origin := ⟨a.origin.archive_name_len,rank,a.origin.extraction_order⟩ } }

variable [Calls σ]

/-- For one occurrence, recover the native-name lookup and the bytes
together with the stage's table facts. The occurrence theorem below
supplies the scan rank. -/
theorem projected (layouts : Layouts σ) {par storage options} (path : String)
    (fits : path.toByteArray.size ≤ Std.U32.max) {d : Slice Std.U8} {a f}
    (rank : Std.U32) {p : BaldStage.Parsed τ} (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage (toStr path fits) d options = ok (.Ok (some a)))
    (tables : Carried a p.file)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    let u := project a rank p
    u.file.name = toStr path fits ∧ BaldStage.bytesOf u.file.data = bytes d.val ∧
    BaldStage.ReadsTables u (bytes d.val) f ∧
    ∃ native, bald_input_storage.native_names.LinkStorage.has_native_name storage (toStr path fits) = ok native ∧
      u.file.origin = ⟨if native then 2147483648#u32 else 0#u32,rank,0#u32⟩ ∧
      u.file.origin.load_order = ok 0#u32 ∧
      bald_output_apply_types.bald_input_origin.Origin.impl.extraction_order u.file.origin = ok 0#u32 := by
  obtain ⟨spelling,_,native,query,origin⟩ := object_origin run
  obtain ⟨_,_,_,ob,_⟩ := object_run layouts gnu run read
  have carried : Carried a (project a rank p).file :=
    ⟨tables.data,tables.sections,tables.shstrtab,tables.symbols,tables.strtab,tables.shndx_ext,tables.first_global⟩
  refine ⟨spelling,?_,object_file_reads layouts gnu run carried read,native,query,?_⟩
  · rw [carried.data,ob.data,bytes_of]
  · dsimp only [project]
    rw [origin]
    dsimp only [initial]
    refine ⟨rfl,?_,?_⟩
    · simp only [bald_output_apply_types.bald_input_origin.Origin.load_order]
      rfl
    simp only [bald_output_apply_types.bald_input_origin.Origin.impl.extraction_order,lift,bind_ok]
    rfl

open bald_input_rank.bald_args_common (Input)

/-- Supply the projection with the rank from the same occurrence. No
path uniqueness assumption, including when the same file appears twice. -/
theorem occurrence {ρ : Type} [bald_input_rank.Foreign ρ]
    (layouts : Layouts σ) {par storage options} (gnu : options.lld = false)
    (xs : Slice (Input (σ := ρ))) (base : Std.U32)
    (room : base.val + 1024 * xs.length ≤ Std.U32.max)
    (groups : ∀ x ∈ xs.val, x.group = 0#u32)
    (path : Input (σ := ρ) → Str) (disk : Str → Slice Std.U8)
    (files : ∀ x ∈ xs.val, x.kind = .File (.Borrowed (path x)))
    {objects : List (bald_input_types.ObjectFile (σ := σ))}
    (runs : xs.val.mapM (fun x => object_file par storage (path x) (disk (path x)) options) =
      ok (objects.map fun u => .Ok (some u)))
    (i : Nat) (hi : i < xs.val.length) (s : String) (fits : s.toByteArray.size ≤ Std.U32.max)
    (here : path xs.val[i] = toStr s fits)
    {f} (read : readInfoAs 8 1 (bytes (disk (toStr s fits)).val) = .ok f) :
    ∃ rs a rank, bald_input_rank.scan_ranks xs base = ok rs ∧
      objects[i]? = some a ∧ rs.val[i]? = some rank ∧
      ∀ p : BaldStage.Parsed τ, Carried a p.file →
        let u := project a rank p
        u.file.name = toStr s fits ∧
        BaldStage.bytesOf u.file.data = bytes (disk (toStr s fits)).val ∧
        BaldStage.ReadsTables u (bytes (disk (toStr s fits)).val) f ∧
        u.file.origin.rank.val = base.val + 1024 * (i + 1) ∧
        ∃ native, bald_input_storage.native_names.LinkStorage.has_native_name storage (toStr s fits) = ok native ∧
          u.file.origin = ⟨if native then 2147483648#u32 else 0#u32,rank,0#u32⟩ := by
  obtain ⟨rs,scan,_,_,each⟩ := direct disk xs base room groups path files runs
  obtain ⟨a,rank,_,obj,pos,nm,_,run,_,_,value,_⟩ := each i hi
  rw [nm,here] at run
  refine ⟨rs,a,rank,scan,obj,pos,fun p carried => ?_⟩
  obtain ⟨spelling,data,tables,native,query,origin,_⟩ := projected layouts s fits rank gnu run carried read
  exact ⟨spelling,data,tables,value,native,query,origin⟩

#print axioms projected
#print axioms occurrence

end bald_input_parse.DriverDirectOrigins
