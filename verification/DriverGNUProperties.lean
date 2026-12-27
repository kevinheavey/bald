import SystemLinkMeaning
import SystemLinkFeatures

/-! Processor features on the file opened by the static contents stage. -/
namespace DriverGNUProperties
open SystemLink SystemLink.Meaning Relr Relr.Elf

/-- A sequence of padded properties up to the first x86 FEATURE_1_AND word,
or the end of the descriptor if the word is absent. -/
inductive Rows (b : ByteArray) (stop : Nat) : Nat → Nat → Prop where
  | done : Rows b stop stop 0
  | feature {p bits}
      (room : p + 16 ≤ stop)
      (kind : number b p 4 = 0xc0000002)
      (size : number b (p+4) 4 = 4)
      (value : number b (p+8) 4 = bits)
      (pad : ∀ i < 4, bytes b (p+12+i) = 0) : Rows b stop p bits
  | skip {p n next bits}
      (kind : number b p 4 ≠ 0xc0000002)
      (size : number b (p+4) 4 = n)
      (step : next = p+8+(n+7)/8*8)
      (room : next ≤ stop)
      (pad : ∀ i < next-(p+8+n), bytes b (p+8+n+i) = 0)
      (tail : Rows b stop next bits) : Rows b stop p bits

theorem Rows.read {c : Case} {stop p bits fuel : Nat} (rows : Rows c.bytes stop p bits)
    (enough : stop < p + fuel) : c.properties stop fuel p = some bits := by
  induction rows generalizing fuel with
  | done =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [Case.properties]
  | @feature p bits room kind size value pad =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have before : p ≠ stop := by omega
      have headroom : p+8 ≤ stop := by omega
      have padding : (List.range 4).all (fun i => bytes c.bytes (p+12+i) == 0) = true := by
        simpa using pad
      rw [Case.properties]
      simp [before,size,kind,value,headroom,room,show p+8+8 = p+16 by omega,
        show p+8+4 = p+12 by omega,show p+16-(p+12) = 4 by omega,padding,guard]
  | @skip p n next bits kind size step room pad tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have before : p ≠ stop := by omega
      have headroom : p+8 ≤ stop := by omega
      have padding : (List.range (next-(p+8+n))).all (fun i => bytes c.bytes (p+8+n+i) == 0) = true := by
        simpa using pad
      rw [Case.properties]
      simp [before,size,kind,← step,headroom,room,padding,guard,ih (fuel := fuel) (by omega)]

/-- Evidence from the program headers and the bytes at the mapped address.
PT_NOTE may cover other notes as well. -/
inductive Evidence (b : ByteArray) (v : View) : Nat → Prop where
  | absent (none : v.access.filter (·.1.kind == 0x6474e553) = []) : Evidence b v 0
  | note {s : Mapping.Segment} {flags p bits}
      (unique : v.access.filter (·.1.kind == 0x6474e553) = [(s,flags,8)])
      (mapped : v.offset b s.vaddr s.filesz = some p)
      (cover : ∃ n : Mapping.Segment, ∃ f, (n,f,8) ∈ v.access ∧ n.kind = 4 ∧
        n.vaddr ≤ s.vaddr ∧ s.vaddr+s.filesz ≤ n.vaddr+n.filesz)
      (room : 16 ≤ s.filesz)
      (nameSize : number b p 4 = 4)
      (descSize : number b (p+4) 4 = s.filesz-16)
      (gnu : number b (p+8) 8 = 0x00554e4700000005)
      (rows : Rows b (p+s.filesz) (p+16) bits) : Evidence b v bits

theorem Evidence.promised {c : Case} {bits} (h : Evidence c.bytes c.view bits) :
    c.promised = some bits := by
  cases h with
  | absent none => simp [Case.promised,none]
  | @note s flags p bits unique mapped cover room nameSize descSize gnu rows =>
    obtain ⟨n,f,mem,kind,start,stop⟩ := cover
    have found : (c.view.access.any fun (a,_,align) =>
        a.kind == 4 && align == 8 && a.vaddr ≤ s.vaddr && s.vaddr+s.filesz ≤ a.vaddr+a.filesz) = true :=
      List.any_eq_true.mpr ⟨_,mem,by simp [kind,start,stop]⟩
    simp [Case.promised,unique,Case.near,mapped,found,room,nameSize,descSize,gnu,guard,
      Rows.read (c := c) rows (fuel := s.filesz+1) (by omega)]

/-- Growing the selection changes atoms, but the intersection still ranges
over the original selected objects, starting at 3, before forced bits. -/
theorem featured_iff {b : ByteArray} {f : File} {x : Places} {bits}
    (opened : File.open b x.startup = .ok f) (h : Evidence b f.view bits)
    (p : Selection) (extra : List Section) :
    (Case.mk (p.grown extra) x f).featured = true ↔
      bits = (p.link.source.files.foldl (fun n obj => n &&& obj.features) 3 ||| p.options.forced) := by
  have own : f.bytes = b := by
    unfold File.open at opened
    split at opened <;> cases opened
    rfl
  subst b
  rw [Case.featured,Evidence.promised (c := ⟨p.grown extra,x,f⟩) h,beq_iff_eq,Option.some.injEq]
  rfl

private theorem high (p : Plan) {i : Nat} (hi : 2 ≤ i) :
    (features p).testBit i = p.options.forced.testBit i := by
  have bound (fs : List ObjectFile) (n : Nat) :
      fs.foldl (fun a f => a &&& f.features) n ≤ n := by
    induction fs generalizing n with
    | nil => exact Nat.le_refl _
    | cons f fs ih => exact Nat.le_trans (ih (n &&& f.features)) Nat.and_le_left
  have small : 3 < 2^i := Nat.lt_of_lt_of_le (by decide : 3 < 2^2)
    (Nat.pow_le_pow_right (by decide) hi)
  unfold features
  rw [← Array.foldl_toList,Nat.testBit_or,Nat.testBit_lt_two_pow
    (Nat.lt_of_le_of_lt (bound p.link.source.files.toList 3) small),
    Bool.false_or]

/-- The two ABI bits are shared or forced. Above them only the command
can contribute, even when every object carries additional bits. -/
theorem featured {b : ByteArray} {f : File} {x : Places} {bits}
    (opened : File.open b x.startup = .ok f) (h : Evidence b f.view bits)
    (p : Selection) (extra : List Section)
    (agree : ∀ i < 2, bits.testBit i = true ↔
      (∀ obj ∈ p.link.source.files, obj.features.testBit i = true) ∨ p.options.forced.testBit i = true)
    (upper : ∀ i ≥ 2, bits.testBit i = p.options.forced.testBit i) :
    (Case.mk (p.grown extra) x f).featured = true := by
  apply (featured_iff opened h p extra).mpr
  change bits = features p.plan
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lo : i < 2
  · exact Bool.eq_iff_iff.mpr ((agree i lo).trans (feature_shared p.plan i lo).symm)
  · exact (upper i (by omega)).trans (high p.plan (by omega)).symm

/-- In particular, one object without feature bits clears the intersection.
An empty input array would instead retain the initial mask. -/
theorem absent {b : ByteArray} {f : File} {x : Places}
    (opened : File.open b x.startup = .ok f)
    (none : f.view.access.filter (·.1.kind == 0x6474e553) = [])
    (p : Selection) (extra : List Section)
    (plain : ∃ obj ∈ p.link.source.files, obj.features = 0)
    (unforced : p.options.forced = 0) :
    (Case.mk (p.grown extra) x f).featured = true := by
  obtain ⟨obj,mem,zero⟩ := plain
  apply featured opened (.absent none) p extra
  · intro i _
    simp [unforced]
    exact ⟨obj,mem,by simp [zero]⟩
  · simp [unforced]

end DriverGNUProperties
