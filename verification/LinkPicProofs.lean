import LinkPic

/-! Relate live GOT uses to the bytes installed by the field writer.
The direction from key membership to an actual use rules out slots
left behind by GC or by the last relaxation of a symbol. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan LinkObjects Relr.Elf

theorem key_iff (j : Job) (relax : Bool) (k : Key) :
    k ∈ gotKeys j relax ↔ ∃ p ∈ j.parts, ∃ u ∈ uses j relax p, u.edits = [] ∧ u.site.key = k := by
  simp only [gotKeys,keysOf,List.mem_eraseDups,List.mem_map,List.mem_filter,
    List.mem_flatMap,List.isEmpty_iff]
  constructor
  · rintro ⟨u,⟨⟨p,hp,hu⟩,empty⟩,hk⟩
    exact ⟨p,hp,u,hu,empty,hk⟩
  · rintro ⟨p,hp,u,hu,empty,hk⟩
    exact ⟨u,⟨⟨p,hp,hu⟩,empty⟩,hk⟩

theorem slot_iff {keys : List Key} {k k' : Key} (a : k ∈ keys) (b : k' ∈ keys) :
    8 * keys.idxOf k = 8 * keys.idxOf k' ↔ k = k' := by
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  have ix : keys.idxOf k = keys.idxOf k' := by omega
  have left := List.getElem_idxOf (List.idxOf_lt_length_of_mem a)
  have right := List.getElem_idxOf (List.idxOf_lt_length_of_mem b)
  have same := getElem_congr (rfl : keys = keys) ix (List.idxOf_lt_length_of_mem a)
  exact left.symm.trans (same.trans right)

variable {j : Job} {l : Layout} {got : Base} {relax : Bool} {b : ByteArray} {p : Part}
  {a : Site} {image : Image}

private theorem follow {i : Image} {x y : Field}
    (valid : Valid i) (pc : x ∈ i.fields) (ptr : y ∈ i.fields)
    (kind : x.kind = .pc32) (addend : x.addend = -4) (slot : x.target = y.place)
    (wide : y.kind = .abs64) (zero : y.addend = 0) :
    destination i x = y.place ∧ Relr.value (Relr.Store.read i.bytes y.file 8) = y.target := by
  rw [← slot]
  exact ⟨call_ok valid pc (.inl kind) addend,pointer_ok valid ptr wide zero⟩

private theorem indirect_mem (live : p ∈ j.parts) (site : a ∈ p.block.sites)
    (kept : Use.mk a [] ∈ uses j relax p) :
    indirect l got (gotKeys j relax) a ∈ fields j l got relax := by
  unfold fields
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨p,live,List.mem_map.mpr ⟨a,site,?_⟩⟩
  have yes : (uses j relax p).any (fun u => u.site.offset == a.offset && u.edits.isEmpty) :=
    List.any_eq_true.mpr ⟨⟨a,[]⟩,kept,by simp⟩
  simp only [lowerSite,yes,ite_true]

/-- Follow the next-RIP displacement, then read eight bytes at that
slot. The image may also contain startup code and dynamic metadata.
In particular two -4 uses with equal keys reach the same address. -/
theorem shared_slot (valid : Valid image) (included : fields j l got relax ⊆ image.fields)
    (live : p ∈ j.parts) (site : a ∈ p.block.sites)
    (kept : Use.mk a [] ∈ uses j relax p) (pc32 : a.kind = .pc32) (addend : a.addend = -4) :
    let keys := gotKeys j relax
    let x := pointer j l got keys a.key
    8 * keys.idxOf a.key + 8 ≤ 8 * keys.length ∧
      destination image (indirect l got keys a) = x.place ∧
      Relr.value (Relr.Store.read image.bytes x.file 8) = symbolValue j l a.key := by
  have member := (key_iff j relax a.key).mpr ⟨p,live,⟨a,[]⟩,kept,rfl,rfl⟩
  have pc := indirect_mem (l := l) (got := got) live site kept
  have ptr : pointer j l got (gotKeys j relax) a.key ∈ fields j l got relax :=
    List.mem_append_right _ (List.mem_map_of_mem (f := pointer j l got (gotKeys j relax))
      (List.mem_append_left _ member))
  have bound := List.idxOf_lt_length_of_mem member
  dsimp only
  refine ⟨?_,?_⟩
  · exact Nat.mul_le_mul_left 8 bound
  · exact follow (x := indirect l got (gotKeys j relax) a)
      (y := pointer j l got (gotKeys j relax) a.key) valid (included pc) (included ptr) pc32 addend
      (by simp only [indirect,pointer,pc32]) rfl rfl

/-- At a relaxed use, the unchanged next RIP plus the installed signed
field reaches the same value that the indirect form reads from a slot. -/
theorem direct (valid : Valid image) (included : fields j l got relax ⊆ image.fields)
    (live : p ∈ j.parts) (site : a ∈ p.block.sites) (pc : a.kind = .pc32)
    (addend : a.addend = -4)
    (base : needsBase ((p.got.lookup a.offset).getD 0) = false)
    (direct : (uses j relax p).any (fun u => u.site.offset == a.offset && u.edits.isEmpty) = false)
    (unchanged : ((uses j relax p).flatMap Use.edits).find? (fun e => e.offset == a.offset) = none) :
    destination image (place l (LinkResolve.lookup j.source.input) a) = symbolValue j l a.key := by
  have mem : place l (LinkResolve.lookup j.source.input) a ∈ image.fields := by
    apply included
    unfold fields
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨p,live,List.mem_map.mpr ⟨a,site,?_⟩⟩
    simp only [needsBase,Bool.or_eq_false_iff] at base
    simp only [lowerSite,direct,unchanged,viaBase,base.1,base.2,Bool.false_eq_true,ite_false]
  have h := call_ok valid mem (.inl pc) addend
  rw [h]
  simp only [place,symbolValue,targetFor,pc,Kind.isSize,Bool.false_eq_true,ite_false]

/-- A GOT32, GOT64 or statically bound GOTPLT64 field holds an
offset. Adding the loaded value to the rebased GOT locates exactly
the slot used by a GOTPCREL reference with the same symbol key. -/
theorem slot_offset (valid : Valid image) (included : fields j l got relax ⊆ image.fields)
    (live : p ∈ j.parts) (site : a ∈ p.block.sites) (kept : Use.mk a [] ∈ uses j relax p)
    (offset : a.kind = .signed32 ∨ a.kind = .abs64) (bias : Nat) :
    let keys := gotKeys j relax
    ((bias : Int) + got.address + loaded image (indirect l got keys a)) % modulus =
      ((bias : Int) + (pointer j l got keys a.key).place + a.addend) % modulus := by
  dsimp only
  rw [loaded_ok valid (included (indirect_mem live site kept))]
  rcases offset with h | h <;> simp only [indirect,pointer,h,modulus] <;> omega

/-- GOTOFF64 and statically bound PLTOFF64 reconstruct the symbol
when added to the runtime GOT, including negative offsets and wrap. -/
theorem from_base {f : Field} {code : Nat} (off : fromGot code)
    (valid : Valid image) (mem : viaBase got code f ∈ image.fields)
    (bias : Nat) :
    ((bias : Int) + got.address + loaded image (viaBase got code f)) % modulus =
      ((bias : Int) + f.target + f.addend) % modulus := by
  have notpc : gotBaseRef code = false := by
    simp [fromGot] at off
    rcases off with rfl | rfl <;> rfl
  rw [loaded_ok valid mem]
  simp only [viaBase,notpc,off,Bool.false_eq_true,ite_false,ite_true,difference]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  unfold modulus
  omega

/-- Rebasing a next-RIP calculation changes its result by the same
bias, whether its destination is a GOT slot or the relaxed definition. -/
theorem biased_destination {i : Image} {f : Field} (valid : Valid i) (mem : f ∈ i.fields)
    (pc : f.kind = .pc32) (addend : f.addend = -4) (bias : Nat) :
    ((bias : Int) + f.place + 4 + Form.signed.extend
      (Relr.value (Relr.Store.read i.bytes f.file 4))) % modulus =
      ((bias : Int) + f.target) % modulus := by
  have h := call_ok valid mem (.inl pc) addend
  unfold destination at h
  rw [Int.add_assoc (bias : Int) (f.place : Int) 4, Int.add_assoc, ← Int.add_emod_emod, h]

/-- The independent ELF reader sees exactly the planned loaded values
for every bias, even if the runtime applies the actions in a different
order. Fixed words (including absent weak symbols) receive no visits. -/
theorem relative_correct {fs : Manifest} (verified : verifyRelative fs b)
    {e : Parsed} (parsed : Relr.Elf.parse b = .ok e)
    (bias : Nat) (schedule : List Relr.Mixed.Action) (perm : schedule.Perm e.ops) :
    Relr.Mixed.Exact 8 bias (field b e) fs schedule := by
  simp only [verifyRelative,parsed,Bool.and_eq_true,beq_iff_eq] at verified
  obtain ⟨width,cert⟩ := verified
  have h := (Bool.and_eq_true _ _ |>.mp cert).2
  rw [width] at h
  simp [normalize] at h
  exact Relr.Mixed.exact 8 (by decide) _ fs _ h bias schedule perm

/-- A successful link with a relative manifest always has a readable
ELF directory. The loader theorem therefore applies without assuming
the producer supplied a separately validated output. -/
theorem link_loaded {r : Request} {opts : Options} {plan : Plan} {fs : Manifest}
    (input : prepare opts r = .ok ⟨plan,some fs⟩) (ok : link opts r = .ok b) :
    plan.ValidFile b ∧ ∃ e, Relr.Elf.parse b = .ok e ∧
      ∀ bias schedule, schedule.Perm e.ops → Relr.Mixed.Exact 8 bias (field b e) fs schedule := by
  have checked := link_correct ok
  simp only [check,input,Bool.and_eq_true,Output.verified,Option.all_some] at checked
  refine ⟨(check_iff ..).mp checked.1,?_⟩
  cases parsed : Relr.Elf.parse b with
  | error => simp [verifyRelative,parsed] at checked
  | ok e => exact ⟨e,rfl,relative_correct checked.2 parsed⟩

end LinkReference.Pic
