import LinkHistoryArchEdits

/-! Connect every surviving byte of the pre-comparison input to the
two loaded images. The proof does not restrict the number of deletions
or require the file offsets or entry points to agree. -/
namespace LinkHistoryArch
open LinkPlan LinkLayout LinkObjects LinkReference LinkPatch Relr.Elf Relr.Mapping Relr.Store

variable {p : Arch.InputPlan} {j : Job} {l : Layout} {s : Site}
  {file fresh old data obj raw : ByteArray} {r : Record}

private theorem holds (ok : ValidAt j.source l file)
    (live : s ∈ sites j.source (oracle j.source.input)) :
    Holds (bytes file) (field j l s) :=
  ok.valid.2 _ (List.mem_map_of_mem live)

private theorem loadedAt (ok : ValidAt j.source l file)
    (loaded : Arch.Loaded p.arch j l file)
    (live : s ∈ sites j.source (oracle j.source.input))
    {i : Nat} (fit : i < s.kind.form.width) :
    loadedByte (segments file) (bytes file) ((field j l s).place+i) =
      some (bytes file ((field j l s).file+i)) := by
  have hw := holds ok live
  have eq := (loaded.fields s live).2.trans (congrArg (List.map some) hw.symm)
  have side := congrArg (fun xs => xs[i]?) eq
  simpa [memory,read_at,field,place,Field.width,fit] using side

def Same (file fresh : ByteArray) (a b : Base) (i v : Nat) :=
  a.address+i+number fresh 24 8 = b.address+i+number file 24 8 ∧
    bytes file (a.file+i) = v ∧ bytes fresh (b.file+i) = v ∧
    loadedByte (segments file) (bytes file) (a.address+i) = some v ∧
    loadedByte (segments fresh) (bytes fresh) (b.address+i) = some v

private theorem at_site (ok : Equivalent p file fresh j l)
    (live : s ∈ sites j.source (oracle j.source.input))
    {i : Nat} (lo : s.offset ≤ i) (hi : i < s.offset+s.kind.form.width) :
    Same file fresh (atId l s.owner) (atId (layout j) s.owner) i
      (bytes file ((atId l s.owner).file+i)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have fit : k < s.kind.form.width := Nat.lt_of_add_lt_add_left hi
  have a := loadedAt ok.symbols.first ok.observed live fit
  have b := loadedAt ok.symbols.second ok.reference live fit
  have same := (holds ok.symbols.first live).trans
    ((ok.relative s live).2.trans (holds ok.symbols.second live).symm)
  have disk := congrArg (fun xs => xs[k]?) same
  simp [read_at,field,place,Field.width,fit,Nat.add_assoc] at disk
  have address := (ok.read live).1
  simp only [field,place,Nat.add_assoc] at address a b
  exact ⟨by omega,rfl,disk.symm,a,by rw [b,disk]⟩

/-- The loader sees the previous instruction byte or the new input
byte at its shifted position, in both the repair and the fresh file. -/
theorem byte (eq : Equivalent p file fresh j l) (source : Matched p obj old raw r)
    (made : Relax.Verified old data r.body file) (base : r.body.src.base = (atId l r.index).file)
    {i : Nat} (bound : i < r.body.src.input.length) (kept : protectedAt r.body.cuts i = false) :
    let pos := i - Relax.removed r.body.cuts i
    Same file fresh (atId l r.index) (atId (layout j) r.index) pos
      (if protectedAt r.body.src.windows i then bytes old (r.body.src.base+pos)
       else r.body.src.input[i]) := by
  intro pos
  obtain ⟨q,planned,cover⟩ := source.covered
  cases Except.ok.inj (planned.symm.trans eq.planned)
  have sorted := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp made.sorted).1).2
  have extent : pos < r.body.extent := by
    rw [made.length,Relax.Body.source,Relax.reduce,Relax.length]
    unfold pos
    rw [← Relax.offset sorted kept]
    exact Relax.strict kept bound
  obtain ⟨t,mem,inRange⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp cover pos (List.mem_range.mpr extent))
  obtain ⟨owner,lo,hi⟩ := of_decide_eq_true inRange
  have agree := at_site eq mem lo hi
  rw [owner,← base,made.byte bound kept] at agree
  exact agree

end LinkHistoryArch
