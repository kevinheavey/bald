import PeLinkReach
import PeLinkProofs

/-! A branch that was sent to a stub still arrives where the input sent it.
`stretch_exact` says what `stretch` does to an object, and `stub_exact` what
the processor finds in the loaded program. -/
namespace PeLink.Link
open CoreLink CoreLink.Patch Relr

private theorem bytes_left {a b : ByteArray} {i : Nat} (h : i < a.size) : Elf.bytes (a++b) i = Elf.bytes a i := by
  simp only [bytes_get,ByteArray.data_append]
  rw [Array.getElem?_append_left h]

private theorem bytes_right (a b : ByteArray) (i : Nat) : Elf.bytes (a++b) (a.size+i) = Elf.bytes b i := by
  simp only [bytes_get,ByteArray.data_append]
  rw [Array.getElem?_append_right (by exact Nat.le_add_right ..)]
  congr 3
  exact Nat.add_sub_cancel_left ..

private theorem join_cons (a : ByteArray) (l : List ByteArray) : join (a::l) = a ++ join l := by
  have acc : ∀ (l : List ByteArray) (x : ByteArray), l.foldl (· ++ ·) x = x ++ l.foldl (· ++ ·) .empty := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons b l ih => intro x; rw [List.foldl_cons,List.foldl_cons,ih,ih (.empty ++ b)]; simp [ByteArray.append_assoc]
  simp only [join,List.foldl_cons]
  rw [acc]; simp

private theorem stub_size : stub.size = 12 := by decide +kernel

private theorem stubs_bytes : ∀ (l : List α) (j i : Nat), j < l.length → i < 12 →
    Elf.bytes (join (l.map fun _ => stub)) (12*j+i) = Elf.bytes stub i
  | [], _, _, h, _ => by cases h
  | _::l, 0, i, _, hi => by
    rw [List.map_cons,join_cons,Nat.mul_zero,Nat.zero_add]
    exact bytes_left (by rw [stub_size]; exact hi)
  | _::l, j+1, i, h, hi => by
    rw [List.map_cons,join_cons,show 12*(j+1)+i = stub.size+(12*j+i) by rw [stub_size]; omega,bytes_right]
    exact stubs_bytes l j i (by simpa using h) hi

/-- A section has a stub for a place at position `k`. -/
structure HasStub (s : Section) (k : Nat) (place : Nat × Int) : Prop where
  bytes : ∀ i < 12, Elf.bytes s.data (k+i) = Elf.bytes stub i
  fixups : ∀ q ∈ stubFixups k place, q ∈ s.fixups.toList
  /-- No other relocation reaches into the last instruction. -/
  clear : ∀ q ∈ s.fixups.toList, q.offset ≤ k ∨ q.offset = k+4 ∧ q.kind = 6 ∨ k+12 ≤ q.offset

/-- `q` became `r`, which goes to a stub for the place that `q` asks for. -/
structure Detour (old : Section) (o : ObjectFile) (n : Nat) (s : Section) (q r : Fixup) : Prop where
  offset : r.offset = q.offset
  kind : r.kind = q.kind
  /-- The new addend cancels that of the instruction. -/
  addend : r.addend = -held old q
  target : ∃ y, o.symbols[r.target]? = some y ∧ y.location = .inside n ∧ y.isGlobal = false ∧
    HasStub s y.value (Fixup.place old q)

/-- The object stays as it was, except that section `n` has stubs at its end and
some of its relocations go there. `Object.Valid` has the bound on offsets. -/
theorem stretch_exact {o : ObjectFile} {n : Nat} {branches : List Nat} {s : Section} (hs : o.sections[n]? = some s)
    (bounded : ∀ q ∈ s.fixups.toList, q.offset ≤ s.data.size) :
    let out := o.stretch n branches
    (∀ m, m ≠ n → out.sections[m]? = o.sections[m]?) ∧
    (∀ k < o.symbols.size, out.symbols[k]? = o.symbols[k]?) ∧
    ∃ s' : Section, out.sections[n]? = some s' ∧ (∀ i < s.data.size, Elf.bytes s'.data i = Elf.bytes s.data i) ∧
      ∀ (i : Nat) (q : Fixup), s.fixups[i]? = some q → ∃ r : Fixup, s'.fixups[i]? = some r ∧ (r = q ∨ Detour s out n s' q r) := by
  intro out
  have inside : n < o.sections.size := (Array.getElem?_eq_some_iff.mp hs).1
  simp only [out,ObjectFile.stretch,hs]
  generalize hp : (branches.filterMap fun i => s.fixups[i]?.map (Fixup.place s)).eraseDups = places
  refine ⟨fun m ne => by simp [Ne.symm ne],
    fun k lt => by rw [Array.getElem?_append_left lt],_,by simp [inside]; rfl,?_,?_⟩
  · intro i lt
    simp only [Section.addStubs]
    rw [ByteArray.append_assoc,bytes_left lt]
  · intro i q hq
    have lt : i < s.fixups.size := (Array.getElem?_eq_some_iff.mp hq).1
    refine ⟨_,by
      simp only [Section.addStubs,List.getElem?_toArray]
      rw [List.getElem?_append_left (by simpa using lt),List.getElem?_mapIdx,Array.getElem?_toList,hq]
      rfl,?_⟩
    split
    · rename_i chosen
      right
      have mem : Fixup.place s q ∈ places := by
        rw [← hp,List.mem_eraseDups,List.mem_filterMap]
        exact ⟨i,by simpa using chosen,by simp [hq]⟩
      have j := List.idxOf_lt_length_iff.mpr mem
      have at_ : places[places.idxOf (Fixup.place s q)]? = some (Fixup.place s q) := by
        rw [List.getElem?_eq_getElem j,List.getElem_idxOf j]
      refine ⟨rfl,rfl,rfl,_,by
        simp only
        rw [Array.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_toArray,List.getElem?_mapIdx,at_]
        rfl,rfl,rfl,?_,?_,?_⟩
      · intro k hk
        simp only [Section.addStubs]
        generalize places.idxOf (Fixup.place s q) = m at j ⊢
        have low : s.data.size ≤ up 4 (max s.size s.data.size) := by unfold up; omega
        generalize up 4 (max s.size s.data.size) = start at low ⊢
        have size : (s.data ++ (⟨Array.replicate (start-s.data.size) 0⟩ : ByteArray)).size = start := by
          rw [ByteArray.size_append]
          show s.data.size+(Array.replicate (start-s.data.size) (0 : UInt8)).size = start
          simp; omega
        rw [show start+12*m+k = (s.data ++ (⟨Array.replicate (start-s.data.size) 0⟩ : ByteArray)).size+(12*m+k) by rw [size]; omega,
          bytes_right]
        exact stubs_bytes places m k j hk
      · intro r hr
        simp only [Section.addStubs,List.mem_append]
        refine .inr (List.mem_flatten.mpr ⟨_,?_,hr⟩)
        rw [List.mem_mapIdx]
        exact ⟨_,j,by rw [List.getElem_idxOf j]⟩
      · intro r hr
        simp only [Section.addStubs,List.mem_append] at hr
        change r.offset ≤ up 4 (max s.size s.data.size)+12*places.idxOf (Fixup.place s q) ∨
          r.offset = up 4 (max s.size s.data.size)+12*places.idxOf (Fixup.place s q)+4 ∧ r.kind = 6 ∨
          up 4 (max s.size s.data.size)+12*places.idxOf (Fixup.place s q)+12 ≤ r.offset
        have low : s.data.size ≤ up 4 (max s.size s.data.size) := by unfold up; omega
        rcases hr with hr | hr
        · obtain ⟨m,lt,rfl⟩ := List.mem_mapIdx.mp hr
          left
          have := bounded _ (List.getElem_mem lt)
          split <;> (try dsimp only) <;> omega
        · obtain ⟨l,hl,hr⟩ := List.mem_flatten.mp hr
          obtain ⟨m,_,rfl⟩ := List.mem_mapIdx.mp hl
          simp only [stubFixups,List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl | rfl <;> dsimp only <;> omega
    · exact .inl rfl

variable {x : Plan} {b : ByteArray} {v : View} {r : Runtime}

/-- A symbol that other files cannot see is its own definition. -/
private theorem own_definition {f k : Nat} {o : ObjectFile} {y : Symbol} (ho : x.resolved.files[f]? = some (.object o))
    (hy : o.symbols[k]? = some y) (hidden : y.isGlobal = false) : x.resolved.definition f k = some (f,k) := by
  simp [Resolved.definition,Resolved.follow,ho,hy,hidden]

/-- The three instructions at `a` jump to `to`. -/
structure Jumps (mem : Nat → Nat) (at_ a : Nat) (to : Int) : Prop where
  /-- `adrp x16` and `add x16, x16` -/
  page : Reloc.Field.rest .adr (value (Store.read mem a 4)) = Reloc.Field.rest .adr 0x90000010
  add : Reloc.Field.rest .add (value (Store.read mem (a+4) 4)) = Reloc.Field.rest .add 0x91000210
  sum : ((at_+a : Nat) : Int)/4096*4096+Reloc.Field.read .adr (value (Store.read mem a 4))*4096+
    Reloc.Field.read .add (value (Store.read mem (a+4) 4)) = to
  /-- `br x16` -/
  jump : value (Store.read mem (a+8) 4) = 0xd61f0200

private theorem word {f : Nat → Nat} {a w : Nat} (l : List Nat) (same : ∀ i < 4, f (a+i) = l[i]?.getD 0)
    (eq : l[0]?.getD 0+256*(l[1]?.getD 0+256*(l[2]?.getD 0+256*l[3]?.getD 0)) = w) : value (Store.read f a 4) = w := by
  rw [← eq,← same 0 (by decide),← same 1 (by decide),← same 2 (by decide),← same 3 (by decide)]
  simp [Store.read,List.range,List.range.loop,value]

private theorem narrow {n : Nat} {k : Reloc.Rule} (h : Reloc.arm64 n = .rule k) : k.field.width ≤ 8 := by
  unfold Reloc.arm64 at h
  split at h <;> cases h <;> simp [Reloc.Field.width]

/-- In the loaded program a stub jumps to S + A. -/
theorem stub_exact (h : Facts x b v r) {mem : Nat → Nat} {at_ : Nat} {found : String → ImportName → Nat}
    (runs : Runs x mem at_ found) (whole : at_%4096 = 0) (arm : x.job.target = .arm64)
    {p : Part} (hp : p ∈ x.parts.toList) (own : x.isTable p = false) (still : p.isSlots = false)
    {fs : List Plan.Field} (e : x.fields p = .ok fs) {k : Nat} {place : Nat × Int} (has : HasStub p.section_ k place)
    (room : k+12 ≤ p.section_.size)
    {t : Reloc.Target} (ht : ∀ q ∈ stubFixups k place, x.target p q = .ok (some t)) (moves : t.absolute = false) :
    Jumps mem at_ (p.address+k) (at_+t.rva+place.2) := by
  let q : Fixup := { offset := k, kind := 4, target := place.1, addend := place.2 }
  let u : Fixup := { offset := k+4, kind := 6, target := place.1, addend := place.2 }
  have hq : q ∈ stubFixups k place := by simp [stubFixups,q]
  have hu : u ∈ stubFixups k place := by simp [stubFixups,u]
  have kq : Reloc.entry x.dialect x.job.target q.kind = .rule ⟨.page,.adr⟩ := by rw [arm]; rfl
  have ku : Reloc.entry x.dialect x.job.target u.kind = .rule ⟨.pageOffset,.add⟩ := by rw [arm]; rfl
  have first : Elf.number p.section_.data k 4 = 0x90000010 :=
    word [0x10,0,0,0x90] (fun i hi => (has.bytes i (by omega)).trans (by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide +kernel)) rfl
  have second : Elf.number p.section_.data (k+4) 4 = 0x91000210 :=
    word [0x10,2,0,0x91] (fun i hi => by
      rw [Nat.add_assoc]
      refine (has.bytes (4+i) (by omega)).trans ?_
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide +kernel) rfl
  have zeroA : Reloc.Field.read .adr 0x90000010 = 0 := by decide +kernel
  have zeroB : Reloc.Field.read .add 0x91000210 = 0 := by decide +kernel
  have high := steady_exact runs hp own still e (has.fixups q hq) kq (by simp) (by simp) (ht q hq)
  have part := steady_exact runs hp own still e (has.fixups u hu) ku (by simp) (by simp) (ht u hu)
  obtain ⟨_,_,_,restA⟩ := Reloc.Rule.apply_value high (.inr moves)
  obtain ⟨_,_,_,restB⟩ := Reloc.Rule.apply_value part (.inl (by simp))
  have pair := page_exact h runs whole hp hp own still own still e e (has.fixups q hq) (has.fixups u hu) (.inl rfl)
    kq ku (ht q hq) (ht u hu) moves (by simp only [q,u,first,second,zeroA,zeroB])
  simp only [q,u,Reloc.Field.width,first,second,zeroB,Int.zero_add,← Nat.add_assoc] at restA restB pair
  refine ⟨restA,restB,by rw [Nat.add_assoc] at pair; exact pair.trans (by omega),?_⟩
  refine word [0,2,0x1f,0xd6] (fun i hi => ?_) rfl
  rw [show p.address+k+8+i = p.address+(k+(8+i)) by omega,runs.bytes p hp own still fs e _ (by omega) fun f hf => ?_]
  · refine (has.bytes (8+i) (by omega)).trans ?_
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨w,hw,eq⟩ := (fields_exact e).1 f hf
    obtain ⟨rule,_,_,hk,_,offset,width,_⟩ := resolve_exact eq
    rw [arm] at hk
    have small := narrow hk
    rcases has.clear w hw with c | ⟨c,six⟩ | c
    · omega
    · rw [six] at hk
      cases hk
      change f.width = 4 at width
      omega
    · omega

end PeLink.Link
