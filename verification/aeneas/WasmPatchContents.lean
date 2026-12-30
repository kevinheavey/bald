import WasmPatchLoop
import WasmLinkFilled

/-! What Bald makes of a function body and of a data segment has the contents that stages `Code` and `Data` of the WebAssembly claim
want, if the tables of the patcher mean what `Records.Fits` says. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat} {l : Link} {out : WasmLink.Module} {im : Image}
  {used : Nat → WasmLink.Fixup → Prop}

/-- What has to be known of the chunk that is filled in: file `f` of the link is object `oi` of Bald, whose relocations of this chunk are
`fixups`. `used` has the fields of everything that is kept. -/
structure Read (p : Patcher) (object : Nat → Nat) (l : Link) (im : Image) (used : Nat → WasmLink.Fixup → Prop) (f : Nat)
    (oi : Std.Usize) (c : bald_wasm_object.object.Chunk) (here : Option Nat) (fixups : List WasmLink.Fixup) : Prop where
  file : object f = oi.val
  list : ∃ o relocs, p.inputs.objects.val[oi.val]? = some o ∧ fields o c = some relocs ∧ relocs.map fixup = fixups
  whole : Whole (WasmField.bytes c.bytes.val) 0 fixups
  plain : ∀ fx ∈ fixups, Plain fx
  mine : ∀ fx ∈ fixups, used f fx
  /-- Whatever the patcher fills in has a claim (`Link.claimed`), about a thing with a number (`Keeps.found`). -/
  claims : ∀ fx ∈ fixups, (records p object).Fills f here fx → ∃ c, l.claim im f here fx = .ok c ∧ ∀ t, c.thing? = some t → (im.at t).isSome = true

private theorem whole_known {b : Bytes} {n : Nat} {fs : List WasmLink.Fixup} (h : Whole b n fs) : ∀ fx ∈ fs, (field? fx.kind).isSome = true := by
  induction fs generalizing n with
  | nil => nofun
  | cons fx rest ih =>
    obtain ⟨_, f, role, _, _, k, _, _, _, more⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [k]; rfl
    · exact ih more x hx

/-- The numbers that the patcher gets from layout. -/
structure Laid (p : Patcher) (object : Nat → Nat) (l : Link) (out : WasmLink.Module) (im : Image)
    (used : Nat → WasmLink.Fixup → Prop) : Prop where
  fits : (records p object).Fits l out im used
  limit : ∃ wide, WasmField.Limit wide p.address_limit
  /-- Block types and heap types read an index as a signed number. -/
  types : ∀ o n t, (records p object).type o n = some t → t < 2^31

private theorem filled_ok (laid : Laid p object l out im used) {code : Bool} {f here : Nat} {oi : Std.Usize} {c} {d : Option Std.Usize} {places}
    {s t : Slice Std.U8} {offs offs'} {fixups} (read : Read p object l im used f oi c (if code then none else some here) fixups)
    (start : s.val = c.bytes.val)
    (where_ : (d.map (·.val)).isSome = (if code then none else some here).isSome) (place : ∀ fx ∈ fixups, FieldIn l im f fx (d.map (·.val)) (if code then none else some here))
    (run : Patcher.image_fields p oi c d places s offs = ok (.Ok (), t, offs')) :
    offs' = offs ∧ l.Contents out im code f here (WasmField.bytes c.bytes.val) fixups (WasmField.bytes t.val) ∧ t.val.length = c.bytes.val.length := by
  obtain ⟨o, relocs, at_, list, rfl⟩ := read.list
  obtain ⟨_, limit⟩ := laid.limit
  obtain ⟨same, filled, names, values, bytes⟩ := fields_ok (object := object) at_ list limit laid.types (fun r hr =>
    whole_known read.whole (fixup r) (List.mem_map_of_mem hr)) run
  refine ⟨same, ?_⟩
  have inside : ∀ x ∈ filled, x.1 ∈ relocs.map fixup := fun x hx => names ▸ List.mem_map_of_mem hx
  have := laid.fits.contents (code := code) (f := f) (here := here) (data := d.map (·.val)) (filled := filled)
    (input := WasmField.bytes c.bytes.val) (by rw [names]; exact read.whole) (fun x hx => place _ (inside x hx))
    (fun x hx => read.claims _ (inside x hx) ⟨_, x.2, where_, by
      rw [show (records p object).object f = oi.val from read.file]; exact values x hx⟩) (fun x hx => read.plain _ (inside x hx)) (fun x hx => read.mine _ (inside x hx))
    (fun x hx => by rw [show (records p object).object f = oi.val from read.file]; exact values x hx)
  rw [names] at this
  refine ⟨by rw [bytes, start]; exact this, ?_⟩
  have length := (put_same code (b := WasmField.bytes c.bytes.val) (l := filled) (by rw [names]; exact read.whole) (Nat.zero_le _)).1
  rw [← start, ← bytes] at length
  rw [← start]
  simpa [WasmField.bytes] using length

/-- **Code.** A copy of a function body has the contents that the claim asks for once `in_place` returns without an error. -/
theorem body_ok (laid : Laid p object l out im used) {source : PatchSource} (mine : source.patcher = p) {f : Nat} {fixups}
    (read : Read p object l im used f source.owner source.chunk none fixups) {places} {s t : Slice Std.U8} (copy : s.val = source.chunk.bytes.val)
    (run : PatchSource.in_place source places s = ok (.Ok (), t)) :
    l.Contents out im true f 0 (WasmField.bytes source.chunk.bytes.val) fixups (WasmField.bytes t.val) := by
  subst mine
  unfold PatchSource.in_place at run
  obtain ⟨⟨r, t', o⟩, h, h1⟩ := bind_ok_ex run
  have := ok_inj h1
  cases this
  exact (filled_ok laid (code := true) read copy rfl (fun _ _ => .inl ⟨rfl, rfl⟩) h).2.1

/-- The same for `write`, which copies the body first. -/
theorem write_ok (laid : Laid p object l out im used) {source : PatchSource} (mine : source.patcher = p) {f : Nat} {fixups}
    (read : Read p object l im used f source.owner source.chunk none fixups) {places} {s t : Slice Std.U8}
    (run : PatchSource.write source places s = ok (.Ok (), t)) :
    l.Contents out im true f 0 (WasmField.bytes source.chunk.bytes.val) fixups (WasmField.bytes t.val) := by
  unfold PatchSource.write at run
  obtain ⟨s', hs, run⟩ := bind_ok_ex run
  have copy : s' = source.chunk.bytes := by
    unfold core.slice.Slice.copy_from_slice at hs
    split at hs
    · exact (ok_inj hs).symm
    · simp at hs
  exact body_ok laid mine read (by rw [copy]) run

/-- **Data.** So does what `patch_data` returns for segment `di`, which is at address `n`. -/
theorem data_ok (laid : Laid p object l out im used) {f n : Nat} {oi di : Std.Usize} {o c} {info bytes} {fixups}
    (at_ : p.inputs.objects.val[oi.val]? = some o) (chunk : o.data.val[di.val]? = some c)
    (read : Read p object l im used f oi c (some n) fixups)
    (placed : im.at (.data f di.val 0) = some n) (segment : l.segment? f di.val = some (info, bytes, fixups))
    {places offs offs'} {v : alloc.vec.Vec Std.U8} (run : Patcher.patch_data p oi di places offs = ok (.Ok v, offs')) :
    offs' = offs ∧ l.Contents out im false f n (WasmField.bytes c.bytes.val) fixups (WasmField.bytes v.val) ∧ v.val.length = c.bytes.val.length := by
  unfold Patcher.patch_data at run
  obtain ⟨os, hos, h1⟩ := bind_ok_ex run
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using hos
  subst this
  obtain ⟨o', ho, h2⟩ := bind_ok_ex h1
  cases at_.symm.trans (at_ok ho)
  obtain ⟨c', hc, h3⟩ := bind_ok_ex h2
  cases chunk.symm.trans (at_ok hc)
  obtain ⟨b, hb, h4⟩ := bind_ok_ex h3
  have copy : b.val = c.bytes.val := by
    obtain ⟨b', run', same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 c.bytes (fun _ _ => rfl))
    rw [run'] at hb
    rw [← ok_inj hb, same]; rfl
  obtain ⟨⟨s, back⟩, hs, h5⟩ := bind_ok_ex h4
  obtain ⟨⟨r, t, offs2⟩, h, h6⟩ := bind_ok_ex h5
  cases lift_inj hs
  cases r with
  | Err e =>
    simp [passes] at h6
  | Ok u =>
  simp at h6
  obtain ⟨made, moved⟩ := h6
  obtain ⟨same, contents, length⟩ := filled_ok laid (code := false) (here := n) read copy rfl
    (fun fx mem => .inr ⟨di.val, n, info, bytes, fixups, rfl, rfl, placed, segment, mem⟩) h
  subst same
  refine ⟨moved.symm, ?_⟩
  have : v.val = t.val := by rw [← made]; rfl
  rw [this]
  exact ⟨contents, length⟩

#print axioms body_ok
#print axioms write_ok
#print axioms data_ok

end WasmPatch
