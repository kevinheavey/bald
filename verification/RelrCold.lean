import RelrColdRun
import RelrObservations

/-!
An accepted ELF64 checkpoint suffices to establish the header premises.
Every policy yields a finite new file independent of the worker schedule.
The final boot, loader observations, counter and next transaction all use
the very same file, even after multiple compactions and refusals.
-/
namespace Relr.Elf.Cold

open Store History FileHistory MappedHistory Refinement Dual Dual.Rebuild RustEdit

variable {b : ByteArray} {d : Layouts} {e : Parsed} {p : Plan} {idx : Option Nat}

theorem headers (parse : Elf.parse b = .ok e) (wide : e.width = 8)
    (size : b.size + 16 < 2^64) (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = Metadata.region e) :
    Headers b e d := by
  obtain ⟨_,s⟩ := Metadata.parse_sound parse
  have head := s.eh.1
  have room := s.ph.2.2.2
  rw [wide] at head room
  exact ⟨Restart.source s wide length seg reg,size,head,room⟩

structure Post (b : ByteArray) (d : Layouts) (idx : Option Nat)
    (reference actual : Plan) (final : ByteArray) : Prop where
  boot : Restart.boot final d.relr.fields = some (d,Restart.snapshot d actual)
  result : Dual.Result d actual (bytes final)
  count : Counter d (bytes final) idx actual.rela
  related : Strategy.Related actual reference
  directory : Restart.DirectoryFrame .rebuild d.region (bytes b) (bytes final)
  restore : RustImage.restore final.size (bytes final) =
    some (RustTables.raw d.region d.relr (bytes final))
  next : ∀ a cap gone rs mapped prior,
    (RustImage.restore final.size (bytes final)).bind
      (fun img => fileTransaction img d.left a cap gone rs mapped prior) =
    transaction d.left a cap (Decisions.render 8 false reference.relr).image.table gone rs mapped prior
  reader : RustImage.ReaderAfter final d reference.relr
  observe : ∀ bias ops, ops.Perm actual.actions →
    Loaded d (bytes final) reference bias ops ∧
    ∀ anchor site, site ∈ d.relr.fields →
      Pipeline.sample d (bytes final) anchor bias ops site = Pipeline.expected reference anchor site

def Outcome (b : ByteArray) (d : Layouts) (p : Plan) (idx : Option Nat)
    (xs : List Dual.Edit) (policy : Policy) :=
  let v := forecast d p xs
  ∃ q final ws, Trace b d idx xs policy 0 final v.2 ws ∧ Post b d idx v.1 q final

theorem publication (parse : Elf.parse b = .ok e) (wide : e.width = 8)
    (size : b.size + 16 < 2^64) (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = Metadata.region e)
    (static : Static d) (ready : Ready d p (bytes b))
    (cnt : Counter d (bytes b) idx p.rela)
    (xs : List Dual.Edit) (allowed : ∀ x ∈ xs, Allowed d x ∧ Feasible d x)
    (protectedRanges : Protected b d xs) (policy : Policy) : Outcome b d p idx xs policy := by
  obtain ⟨q,final,ws,trace,h,r,num,related⟩ :=
    simulation (headers parse wide size length seg reg) static ready cnt xs allowed protectedRanges policy 0
  refine ⟨q,final,ws,trace,Restart.boot_exact h.toSource static r,result static r,num,related,?_,h.read,?_,?_,?_⟩
  · rw [trace.written]
    exact Restart.directory_of_confined ready (style := .rebuild) cnt trace.confined
  · intro a cap gone rs mapped prior
    rw [h.read,← related.packed]
    exact file_exact r h.small a cap gone rs mapped prior
  · rw [← related.packed]
    exact RustImage.reader_after h.toSource r h.limit h.head h.array
  · intro bias ops perm
    have actual := related.loaded (Dual.loaded static r bias perm)
    exact ⟨actual,Pipeline.sample_exact static r related actual⟩

end Relr.Elf.Cold
