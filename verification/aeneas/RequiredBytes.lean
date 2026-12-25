import RequiredVersions

/-! The bytes of `.gnu.version_r`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_dynsym
open PartialLoop (Gives)
open RequiredVersions (Library Version Table)
namespace RequiredBytes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def half (x : Std.U16) : List Std.U8 := (core.num.U16.to_le_bytes x).val
def word (x : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes x).val

/-- `Elf64_Vernaux`: hash, flags, number, name, and how far the next one is. -/
def row (last : Bool) (v : Version) : List Std.U8 :=
  word v.hash ++ half v.flags ++ half v.index ++ word v.name ++ word (if last then 0#u32 else 16#u32)

def rows (vs : List Version) : List Std.U8 := (vs.mapIdx fun k v => row (decide (k + 1 = vs.length)) v).flatten

/-- `Elf64_Verneed` and its rows: version 1, how many rows, the library's name, where its first row is and where the next library. -/
def library (last : Bool) (l : Library) : List Std.U8 :=
  half 1#u16 ++ half (UScalar.cast .U16 (alloc.vec.Vec.len l.versions)) ++ word l.name ++ word 16#u32 ++
    word (if last then 0#u32 else ⟨BitVec.ofNat 32 (16 + 16 * l.versions.val.length)⟩) ++ rows l.versions.val

def table (ls : List Library) : List Std.U8 := (ls.mapIdx fun n l => library (decide (n + 1 = ls.length)) l).flatten

private theorem extended {v : alloc.vec.Vec Std.U8} {s : Slice Std.U8} :
    Gives (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s) fun w => w.val = v.val ++ s.val := by
  intro w h
  by_cases room : v.val.length + s.val.length ≤ Std.Usize.max
  · obtain ⟨w',run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)
    rw [YieldLoop.same_value (h.symm.trans run)]; exact is
  · unfold alloc.vec.Vec.extend_from_slice at h
    rw [dite_eq_right room] at h; simp at h

/-- Appending the bytes of a number. -/
private theorem adds {n : Std.Usize} {β : Type} {a : Std.Array Std.U8 n} {v : alloc.vec.Vec Std.U8} {f : alloc.vec.Vec Std.U8 → Result β}
    {post : β → Prop} (rest : ∀ w : alloc.vec.Vec Std.U8, w.val = v.val ++ a.val → Gives (f w) post) :
    Gives (do let a ← lift a; let s ← lift (Array.to_slice a); let w ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s; f w) post := by
  refine Gives.step fun b eq => Gives.step fun s e => Gives.step fun w add => rest w ?_
  obtain rfl := YieldLoop.same_value (show ok a = ok b from eq)
  have e : Array.to_slice a = s := by simpa [lift] using e
  rw [extended _ add,← e]
  simp [Array.to_slice]

/-- A loop over numbered elements that appends some bytes for each. -/
private theorem appends {T : Type} (s : Slice T) (g : Nat → T → List Std.U8)
    {body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) → alloc.vec.Vec Std.U8 →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T) × alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8))}
    (more : ∀ i j (p : Std.Usize × T) bytes, (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter T)).next i =
        ok (some p,j) → p.1.val < s.val.length → s.val[p.1.val]? = some p.2 → Gives (body i bytes) fun r => ∃ w : alloc.vec.Vec Std.U8, r = cont (j,w) ∧ w.val = bytes.val ++ g p.1.val p.2)
    (stop : ∀ i j bytes, (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter T)).next i = ok (none,j) →
      Gives (body i bytes) fun r => r = done bytes) (bytes : alloc.vec.Vec Std.U8) :
    Gives (loop (fun (i,b) => body i b) (⟨⟨s,0⟩,0#usize⟩,bytes)) fun out => out.val = bytes.val ++ (s.val.mapIdx g).flatten := by
  obtain ⟨xs,yields,are,numbers⟩ := YieldLoop.numbered_at s
  have count : xs.length = s.val.length := by rw [← are,List.length_map]
  have whole : s.val.mapIdx g = xs.map fun p => g p.1.val p.2 := by
    apply List.ext_getElem (by simp [count])
    intro i h k
    have lt : i < xs.length := by simpa using k
    have num := numbers (xs.take i) xs[i] (xs.drop (i + 1)) (by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop])
    have at_ : s.val[i]'(by omega) = xs[i].2 := by simp only [← are,List.getElem_map]
    rw [List.getElem_mapIdx,List.getElem_map,at_,num,List.length_take,Nat.min_eq_left (by omega)]
  refine (YieldLoop.ordered yields (fun i (b : alloc.vec.Vec Std.U8) => (i,b))
    (fun before b => b.val = bytes.val ++ (before.map fun p => g p.1.val p.2).flatten) (post := fun out => out.val = bytes.val ++ (xs.map fun p => g p.1.val p.2).flatten) ?_ ?_ (by simp)).imp fun out is => whole ▸ is
  · intro i j p b before rest next split_ here
    have num := numbers before p rest split_
    have at_ : s.val[p.1.val]? = some p.2 := by rw [← are,List.getElem?_map,← split_,num]; simp
    refine (more i j p b next (List.getElem?_eq_some_iff.mp at_).1 at_).imp fun r ⟨w,is,val⟩ => ?_
    subst is
    exact ⟨w,rfl,by rw [val,here]; simp⟩
  · intro i j b next here
    refine (stop i j b next).imp fun r is => ?_
    subst is; exact here

/-- `k + 1`, with or without a check. -/
private theorem next_ {k n : Std.Usize} (lt : k.val < n.val) {m : Std.Usize}
    (h : k + 1#usize = ok m ∨ lift (Std.Usize.wrapping_add k 1#usize) = ok m) : m.val = k.val + 1 := by
  obtain ⟨z,add,wrap,is⟩ := Straight.plusSize k 1#usize (by have := UScalar.hmax n; show k.val + 1 ≤ _; scalar_tac)
  have : m = z := by
    rcases h with h | h
    · exact YieldLoop.same_value (h.symm.trans add)
    · rw [← wrap]; exact YieldLoop.same_value h.symm
  rw [this]; exact is

private theorem rows_exact (vs : alloc.vec.Vec Version) (bytes : alloc.vec.Vec Std.U8) :
    Gives (imports.Requirements.encode_loop0_loop0 ⟨⟨alloc.vec.Vec.deref vs,0⟩,0#usize⟩ bytes vs) fun out => out.val = bytes.val ++ rows vs.val := by
  have view : (alloc.vec.Vec.deref vs).val = vs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  unfold imports.Requirements.encode_loop0_loop0 rows
  rw [← view]
  refine appends _ _ ?_ ?_ bytes
  · intro i j p bytes next lt _
    unfold imports.Requirements.encode_loop0_loop0.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    obtain ⟨k,v⟩ := p
    dsimp only at lt ⊢
    refine adds fun b1 h1 => adds fun b2 h2 => adds fun b3 h3 => adds fun b4 h4 => ?_
    refine Gives.step fun m sum => ?_
    have len : (alloc.vec.Vec.len vs).val = vs.val.length := by simp
    have m_ : m.val = k.val + 1 := next_ (n := alloc.vec.Vec.len vs) (by rw [len,← view]; exact lt) (by first | exact .inl sum | exact .inr sum)
    refine Gives.step fun far e => ?_
    have far_ : far = if decide (k.val + 1 = (alloc.vec.Vec.deref vs).val.length) then 0#u32 else 16#u32 := by
      rw [view]
      have : m = alloc.vec.Vec.len vs ↔ k.val + 1 = vs.val.length := by
        rw [← m_,← len]; exact ⟨fun h => h ▸ rfl,UScalar.eq_of_val_eq⟩
      by_cases h : m = alloc.vec.Vec.len vs
      · rw [ite_eq_left h] at e
        simp only [this.mp h,decide_true,ite_true]; exact (YieldLoop.same_value e).symm
      · rw [ite_eq_right h] at e
        have no := fun g => h (this.mpr g)
        rw [ite_eq_right (by simpa using no)]; exact (YieldLoop.same_value e).symm
    refine adds fun b5 h5 => Gives.ret ⟨b5,rfl,?_⟩
    rw [h5,h4,h3,h2,h1,far_]
    simp only [row,word,half,List.append_assoc]
  · intro i j bytes next
    unfold imports.Requirements.encode_loop0_loop0.body
    refine Gives.step fun r got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    exact Gives.ret rfl

/-- How far the next library is, with or without checks. -/
private theorem far_exact (l : Library) (small : l.versions.val.length < 2^16) (far : Std.U32)
    (h : (do let i ← lift (UScalar.cast .U32 (alloc.vec.Vec.len l.versions)); let j ← 16#u32 * i; 16#u32 + j) = ok far ∨
      (do let i ← lift (UScalar.cast .U32 (alloc.vec.Vec.len l.versions)); let j ← lift (Std.U32.wrapping_mul 16#u32 i)
          lift (Std.U32.wrapping_add 16#u32 j)) = ok far) :
    far = ⟨BitVec.ofNat 32 (16 + 16 * l.versions.val.length)⟩ := by
  have len : (alloc.vec.Vec.len l.versions).val = l.versions.val.length := by simp
  have cast : (UScalar.cast .U32 (alloc.vec.Vec.len l.versions)).val = l.versions.val.length := by
    rw [UScalar.cast_val_eq,len]
    exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
  have top : Std.U32.max = 2^32 - 1 := by simp [Std.U32.max,Std.U32.numBits]
  have c : (16#u32 : Std.U32).val = 16 := rfl
  obtain ⟨j,mul,mulw,jv⟩ := Straight.times32 16#u32 (UScalar.cast .U32 (alloc.vec.Vec.len l.versions)) (by rw [c,cast]; omega)
  rw [c,cast] at jv
  obtain ⟨z,add,addw,zv⟩ := Straight.plus32 16#u32 j (by rw [c,jv]; omega)
  rw [c,jv] at zv
  have : far = z := by
    rcases h with h | h
    · exact YieldLoop.same_value (h.symm.trans (by simp only [lift,bind_ok,bind_tc_ok,mul,add]))
    · exact YieldLoop.same_value (h.symm.trans (by simp only [lift,bind_ok,bind_tc_ok,mulw,addw]))
  subst this
  apply UScalar.eq_of_val_eq
  rw [zv]
  show _ = (BitVec.ofNat 32 _).toNat
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **The bytes.** The section is the table of the libraries, in the layout that the loader reads, and the count is theirs. -/
theorem encode_exact (t : Table) (few : ∀ l ∈ t.libraries.val, l.versions.val.length < 2^16) : Gives t.encode fun r =>
    r.1.val = table t.libraries.val ∧ r.2 = UScalar.cast .U32 (alloc.vec.Vec.len t.libraries) := by
  have view : (alloc.vec.Vec.deref t.libraries).val = t.libraries.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  unfold imports.Requirements.encode
  refine Gives.step fun i e => ?_
  obtain rfl : (⟨alloc.vec.Vec.deref t.libraries,0⟩ : core.slice.iter.Iter Library) = i := by simpa [core.slice.Slice.iter] using e
  refine Gives.step fun i e => ?_
  obtain rfl : (⟨⟨alloc.vec.Vec.deref t.libraries,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Library)) = i := by
    simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using e
  refine Gives.step fun bytes ran => ?_
  have all_ : bytes.val = table t.libraries.val := by
    revert ran
    refine (show Gives _ (fun b : alloc.vec.Vec Std.U8 => b.val = _) from ?_) bytes
    unfold imports.Requirements.encode_loop0 table
    rw [← view]
    refine (appends _ (fun n l => library (decide (n + 1 = (alloc.vec.Vec.deref t.libraries).val.length)) l) ?_ ?_ (alloc.vec.Vec.new Std.U8)).imp
      fun out is => by simpa using is
    · intro i j p bytes next lt at_
      unfold imports.Requirements.encode_loop0.body
      refine Gives.step fun r got => ?_
      obtain rfl := YieldLoop.same_value (next.symm.trans got)
      obtain ⟨k,l⟩ := p
      dsimp only at lt at_ ⊢
      have small := few l (view ▸ List.mem_of_getElem? at_)
      refine Gives.step fun m sum => ?_
      have len : (alloc.vec.Vec.len t.libraries).val = t.libraries.val.length := by simp
      have m_ : m.val = k.val + 1 := next_ (n := alloc.vec.Vec.len t.libraries) (by rw [len,← view]; exact lt) (by first | exact .inl sum | exact .inr sum)
      refine Gives.step fun far e => ?_
      have far_ : far = if decide (k.val + 1 = (alloc.vec.Vec.deref t.libraries).val.length) then 0#u32
          else ⟨BitVec.ofNat 32 (16 + 16 * l.versions.val.length)⟩ := by
        rw [view]
        have : m = alloc.vec.Vec.len t.libraries ↔ k.val + 1 = t.libraries.val.length := by
          rw [← m_,← len]; exact ⟨fun h => h ▸ rfl,UScalar.eq_of_val_eq⟩
        by_cases h : m = alloc.vec.Vec.len t.libraries
        · rw [ite_eq_left h] at e
          simp only [this.mp h,decide_true,ite_true]; exact (YieldLoop.same_value e).symm
        · rw [ite_eq_right h] at e
          have no := fun g => h (this.mpr g)
          rw [ite_eq_right (by simpa using no)]
          exact far_exact l small far (by first | exact .inl e | exact .inr e)
      refine adds fun b1 h1 => ?_
      refine Gives.step fun c cast => ?_
      have cast : UScalar.cast .U16 (alloc.vec.Vec.len l.versions) = c := by simpa [lift] using cast
      subst cast
      refine adds fun b2 h2 => adds fun b3 h3 => adds fun b4 h4 => adds fun b5 h5 => ?_
      refine Gives.step fun i e => ?_
      obtain rfl : (⟨alloc.vec.Vec.deref l.versions,0⟩ : core.slice.iter.Iter Version) = i := by simpa [core.slice.Slice.iter] using e
      refine Gives.step fun i e => ?_
      obtain rfl : (⟨⟨alloc.vec.Vec.deref l.versions,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Version)) = i := by
        simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using e
      refine Gives.step fun b6 inner => Gives.ret ⟨b6,rfl,?_⟩
      rw [rows_exact _ _ _ inner,h5,h4,h3,h2,h1,far_]
      simp only [library,word,half,List.append_assoc]
    · intro i j bytes next
      unfold imports.Requirements.encode_loop0.body
      refine Gives.step fun r got => ?_
      obtain rfl := YieldLoop.same_value (next.symm.trans got)
      exact Gives.ret rfl
  refine Gives.step fun n e => Gives.ret ⟨all_,?_⟩
  simpa [lift] using e.symm

#print axioms encode_exact
end RequiredBytes
