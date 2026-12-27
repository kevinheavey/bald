import DriverProductionPublish
import DriverFieldTransfer

/-!
Recover the mapped slice from stores made by a translated writer.
The caller supplies the file offset, a successful scheduler execution
and the reader's address mapping. The field payload is projected from
the returned slice. It is never a premise about the file contents.
-/
namespace DriverProductionPublish
open Aeneas Aeneas.Std Result LinkRoutes DriverJobJoin DriverSharedDispatch
open SystemLink SystemLink.Meaning FieldsWritten

/-- Expand Apply's ordered slice updates into byte stores before adding
the share's file offset. -/
def edits (ps : Apply.Pieces) : Stores :=
  DriverWriters.stores (ps.map fun q => (q.1,LinkBytes.bytes q.2))

def contribution (p : Nat) (s : Slice Std.U8) (ps : Apply.Pieces) : Stores :=
  DriverWriters.emit p (LinkBytes.bytes s.val).data.toList ++ shift p (edits ps)

variable {s u : Slice Std.U8} {ps : Apply.Pieces} {p : Nat}
  {initial out : ByteArray} {ticks : List (Option Nat)} {es : List Event}
  {before later frames tables headers : Stores} {one : Content}

/-- The whole share survives, including unmodified bytes and successive
overwrites of the same byte. -/
theorem survives (writes : Apply.Stores s ps u)
    (trace : one.inputs = before ++ contribution p s ps ++ later)
    (fits : p+s.val.length ≤ initial.size)
    (away : ∀ x ∈ later, x.1 < p ∨ p+s.val.length ≤ x.1)
    (apart : Apart (stages one frames tables headers))
    (bounds : DriverFreshZeros.Bounded initial.size (stages one frames tables headers))
    (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers) initial ticks =
      some (es,out)) :
    published (queue one frames tables headers) initial = .ok out.data.toList ∧
    published (stages one frames tables headers) initial = .ok out.data.toList ∧
    ∀ i (hi : i < u.val.length), Relr.Elf.bytes out (p+i) = u.val[i].val := by
  obtain ⟨_,five,six,owner,_⟩ := publish apart bounds exec
  have same := slice (s := LinkBytes.bytes s.val) (edits := edits ps) (p := p) (before := before) (later := later) owner
    (by simpa only [contribution,edits,List.append_assoc] using trace)
    (by rw [LinkBytes.bytes_size]; exact fits)
    (by rw [LinkBytes.bytes_size]; exact away) (DriverWriters.puts writes.puts).1
  refine ⟨five,six,?_⟩
  intro i hi
  have atByte := same i (by rw [LinkBytes.bytes_size,← writes.size]; exact hi)
  have read : out.data[p+i]? = some (LinkBytes.raw u.val[i]) := by
    rw [atByte]
    simp [LinkBytes.bytes,hi]
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp read
  rw [Relr.Elf.bytes,dite_eq_left (show p+i < out.size from lt)]
  change out.data[p+i].toNat = _
  rw [eq]
  rfl

/-- Copy and patch fit in the same interval, including every repeated
write. This reduces the byte bounds to a single end-of-share check. -/
theorem interval (writes : Apply.Stores s ps u) :
    ∀ x ∈ contribution p s ps, p ≤ x.1 ∧ x.1 < p+s.val.length := by
  intro x mx
  rcases List.mem_append.mp mx with hit | hit
  · have h := DriverWriters.emit_range hit
    rw [Array.length_toList] at h
    change p ≤ x.1 ∧ x.1 < p+(LinkBytes.bytes s.val).size at h
    rwa [LinkBytes.bytes_size] at h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hit
    have h := (DriverWriters.puts writes.puts).2 y hy
    rw [LinkBytes.bytes_size] at h
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left h _⟩

/-- The schedule premises are realizable for every translated share
that fits, including when all the other jobs have no stores. -/
theorem possible (writes : Apply.Stores s ps u) (fits : p+s.val.length ≤ initial.size) :
    let content : Content := ⟨contribution p s ps,[]⟩
    ∃ ts log file, DriverAppliedJobs.applyJobs (queue content [] [] []) initial ts =
      some (log,file) ∧ history 1 log = [none] ∧
      published (stages content [] [] []) initial = .ok file.data.toList ∧
      ∀ i (hi : i < u.val.length), Relr.Elf.bytes file (p+i) = u.val[i].val := by
  intro content
  have apart : Apart (stages content [] [] []) := by simp [Apart,stages,content]
  have bounds : DriverFreshZeros.Bounded initial.size (stages content [] [] []) := by
    intro t mt x mx
    simp only [stages,content,List.mem_cons,List.not_mem_nil,or_false,or_self] at mt
    rcases mt with rfl | rfl
    · exact Nat.lt_of_lt_of_le (interval writes x mx).2 fits
    · contradiction
  obtain ⟨ts,log,file,exec⟩ := DriverAppliedJobs.available (queue content [] [] []) initial
  have done := survives (before := []) (later := []) writes
    (by simp [content]) fits (by simp) apart bounds exec
  exact ⟨ts,log,file,exec,(publish apart bounds exec).1,done.2⟩

/-- A single field is recovered from the translated output at its local
offset, so the job builder need not recompute relocation arithmetic. -/
def fieldPiece (k : Nat) (u : Slice Std.U8) : Apply.Pieces :=
  [(k,(u.val.drop k).take 4)]

theorem fieldStores {k : Nat} {bs : List Std.U8}
    (room : k+4 ≤ s.val.length) (width : bs.length = 4)
    (patched : u.val = s.val.setSlice! k bs) : Apply.Stores s (fieldPiece k u) u := by
  have eq : (u.val.drop k).take 4 = bs := by
    rw [patched]
    apply List.ext_getElem
    · rw [List.length_take,List.length_drop,List.length_setSlice!,width]
      omega
    · intro j _ hj
      rw [List.getElem_take,List.getElem_drop,List.getElem_setSlice!_middle _ _ _ _ (by omega)]
      simp
  rw [fieldPiece,eq]
  exact Apply.Stores.one (by omega) patched

open bald_output_apply_x86_64_section DriverFieldTransfer

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type} {look : Lookups L}
  {l : L} {S : bald_output_apply_x86_64_section.Section (σ := σ)}
  {r : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64}

/-- Static PC32 on a possibly nonzero share. The mapped file is exactly
the output of these jobs, before any subsequent driver modifications.
Symbol resolution and loader stability are separate obligations. -/
theorem pc32 (M D I d : Bool) (src : Slice Std.U8)
    (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S n w)
    (kind : bald_elf_abi.Rela.rtype r = ok 2#u32) (symbol : bald_elf_abi.Rela.sym r = ok n)
    (lo : S.base.val ≤ r.r_offset.val) (hi : S.base.val + src.val.length < UScalar.size .Usize)
    (inside : r.r_offset.val + 4 ≤ S.base.val + src.val.length)
    (alloc : src.val.length ≤ Std.Usize.max / 2)
    (reach : let x := delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val);
             -2^31 ≤ x ∧ x < 2^31) :
    let k := localOff r S.base
    let base := S.job.addr.val + S.base.val
    let x := delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val)
    ∃ result : Slice Std.U8,
      row.Section.row M D I look S l d src r = ok (.Ok false,l,d,result) ∧
      result.val = src.val.setSlice! k.val (Apply.little 4 (CoreLink.Patch.word 4 x)) ∧
      Apply.Stores src (fieldPiece k.val result) result ∧
      ∀ (c : Case) (offset : Nat) (old : ByteArray) (content : Content)
        (prior rest unwind tail front : Stores) (ts : List (Option Nat)) (log : List Event),
        content.inputs = prior ++ contribution offset src (fieldPiece k.val result) ++ rest →
        offset + src.val.length ≤ old.size →
        (∀ z ∈ rest, z.1 < offset ∨ offset + src.val.length ≤ z.1) →
        Apart (stages content unwind tail front) →
        DriverFreshZeros.Bounded old.size (stages content unwind tail front) →
        DriverAppliedJobs.applyJobs (queue content unwind tail front) old ts = some (log,c.bytes) →
        c.near base src.val.length = some offset →
        Stored c base result.val ∧
        c.number (S.job.addr.val + r.r_offset.val) 4 = some (CoreLink.Patch.word 4 x) ∧
        ∀ (file : Nat) (part : Contribution),
          let rel : Reloc := {offset := k.val, code := 2, symbol := n.val, addend := r.r_addend.val}
          FieldMeans.Reaches c file part rel w.val → c.file.still (base+k.val) 4 = true →
          c.field base file part rel pc = some (k.val,4) := by
  intro k base x
  obtain ⟨result,_,run,_,_,_,patch,read⟩ :=
    transfer M D I d src settled ordinary kind symbol lo hi inside alloc reach
  have room := (checked r S.base src lo hi inside alloc).2.1
  have writes := fieldStores room (Apply.little_length ..) patch
  refine ⟨result,run,patch,writes,?_⟩
  intro c offset old content prior rest unwind tail front ts log trace fits away apart bounds exec near
  have copy : Stored c base result.val :=
    ⟨offset,by rw [writes.size]; exact near,(survives writes trace fits away apart bounds exec).2.2⟩
  exact ⟨copy,read c copy⟩

#print axioms survives
#print axioms interval
#print axioms possible
#print axioms fieldStores
#print axioms pc32
end DriverProductionPublish
