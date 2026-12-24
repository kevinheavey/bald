import Dynamic
import ParseRun
import LinkFields

/-! Records, string tables and names in the file of a shared library. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic.bald_dso_tables
open Stub (field unsigned)
open bald_elf_abi (Shdr)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the proofs about these tables assume of the computer and of `nul_len`, which picks its code by the CPU's features
and so stays outside the translation. -/
structure Host (σ : Type) [Foreign σ] [Calls σ] : Prop where
  wide : System.Platform.numBits = 64
  nul_len : ∀ {s : Slice Std.U8} {n}, bald_input_name.nul_len (σ := σ) s = ok n → n.val = s.val.findIdx (· == 0#u8)

theorem Host.kept (host : Host σ) (x : Std.U64) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  have := x.hBounds
  simpa [UScalarTy.numBits,host.wide] using this

/-! # Records -/

/-- Each element of the slice is the value of `n` bytes in a row. -/
def Rows {T : Type} (n : Nat) (R : List Std.U8 → T → Prop) (s : List Std.U8) (t : List T) : Prop :=
  t.length * n = s.length ∧ ∀ (i : Nat) (x : T), t[i]? = some x → R (field s (i*n) n) x

/-- A cast of bytes to this type succeeds only if they hold whole values. -/
structure Casts (σ : Type) [Foreign σ] [Calls σ] {T : Type} (pod : bytemuck.pod.Pod T) (n : Nat)
    (R : List Std.U8 → T → Prop) : Prop where
  size : ∀ m, core.mem.size_of (σ := σ) T = ok m → m.val = n
  tried : ∀ s t, bytemuck.try_cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok (.Ok t) → Rows n R s.val t.val

/-- The table starts at this place of the file. -/
structure Table {T : Type} (n : Nat) (R : List Std.U8 → T → Prop) (d : List Std.U8) (p : Nat) (t : List T) : Prop where
  fits : p + t.length * n ≤ d.length
  row : ∀ (i : Nat) (x : T), t[i]? = some x → R (field d (p + i*n) n) x

theorem field_field (l : List Std.U8) (p N k n : Nat) (fits : k+n ≤ N) : field (field l p N) k n = field l (p+k) n := by
  simp only [field,List.drop_take,List.take_take,List.drop_drop]
  congr 1
  omega

theorem cut_ok {d s : Slice Std.U8} {a z : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok s) :
    a.val ≤ z.val ∧ z.val ≤ d.val.length ∧ s.val = field d.val a.val (z.val - a.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i le
    obtain rfl := same h
    exact ⟨le.1,le.2,by simp [field,List.slice]⟩
  · exact (failed h).elim

theorem given {α ε F : Type} {inst : core.ops.function.FnOnce F Unit ε} {o : Option α} {f v}
    (h : core.option.Option.ok_or_else inst o f = ok (.Ok v)) : o = some v := by
  cases o with
  | some a => simpa [core.option.Option.ok_or_else] using h
  | none =>
    simp only [core.option.Option.ok_or_else] at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    simp at h

theorem cast_ok {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (host : Host σ) (c : Casts σ pod n R)
    {d : Slice Std.U8} {off : Std.U64} {count : Std.Usize} {what t} (h : cast_slice pod d off count what = ok (.Ok t)) (some_ : 0 < n) :
    t.val.length = count.val ∧ Table n R d.val off.val t.val := by
  unfold cast_slice at h
  peel h with start cast
  have start_ : start.val = off.val := by rw [← same cast]; exact host.kept off
  peel h with m size
  have size := c.size m size
  peel h with o times
  peel h with r1 kept
  pass h with len e
  subst e
  obtain rfl := given kept
  have product := Usize.checked_mul_bv_spec count m
  rw [same times] at product
  have product := product.2.1
  peel h with o1 plus_
  peel h with r2 kept
  pass h with stop e
  subst e
  obtain rfl := given kept
  have sum := added plus_
  skip h with fits
  peel h with s cut
  peel h with r3 tried
  obtain rfl := mapped h
  obtain ⟨_,le,eq⟩ := cut_ok cut
  have rows := c.tried _ _ tried
  have len_ : s.val.length = count.val * n := by
    rw [eq,← size]; simp [field]; omega
  have count_ : t.val.length = count.val := Nat.eq_of_mul_eq_mul_right some_ (rows.1.trans len_)
  refine ⟨count_,by rw [count_,← start_,← size]; omega,?_⟩
  intro i x here
  have lt : i < t.val.length := (List.getElem?_eq_some_iff.mp here).choose
  have room : i*n + n ≤ count.val * n := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have := rows.2 i x here
  rwa [eq,field_field _ _ _ _ _ (by rw [← size] at room ⊢; omega),start_] at this

/-- One record. -/
theorem record_ok {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (host : Host σ) (c : Casts σ pod n R) {d : Slice Std.U8}
    {off : Std.U64} {what t x} (h : cast_slice pod d off 1#usize what = ok (.Ok t)) (some_ : 0 < n)
    (first : Slice.index_usize t 0#usize = ok x) : off.val + n ≤ d.val.length ∧ R (field d.val off.val n) x := by
  obtain ⟨len,table⟩ := cast_ok host c h some_
  have len : t.val.length = 1 := len
  have here : t.val[0]? = some x := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at first
    rw [List.getElem?_eq_getElem (by simp [len])] at first
    rw [List.getElem?_eq_getElem (by omega),← same first]; rfl
  have fits := table.fits
  have row := table.row 0 x here
  rw [len] at fits
  simp only [Nat.zero_mul,Nat.add_zero] at row
  exact ⟨by omega,row⟩

/-! # Strings -/

/-- The fields of a section header that a library's tables need. -/
structure ShdrOf (l : List Std.U8) (h : Shdr) : Prop where
  label : h.sh_name.val = unsigned (field l 0 4)
  kind : h.sh_type.val = unsigned (field l 4 4)
  flags : h.sh_flags.val = unsigned (field l 8 8)
  start : h.sh_offset.val = unsigned (field l 24 8)
  size : h.sh_size.val = unsigned (field l 32 8)
  link : h.sh_link.val = unsigned (field l 40 4)
  info : h.sh_info.val = unsigned (field l 44 4)
  align : h.sh_addralign.val = unsigned (field l 48 8)
  stride : h.sh_entsize.val = unsigned (field l 56 8)

theorem piece_ok {d s : Slice Std.U8} {a z : Std.Usize}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok (some s)) :
    a.val ≤ z.val ∧ z.val ≤ d.val.length ∧ s.val = field d.val a.val (z.val - a.val) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at h
  split at h
  · rename_i le
    obtain rfl := Option.some.inj (same h)
    exact ⟨le.1,le.2,by simp [field,List.slice]⟩
  · cases same h

/-- The bytes of the string table that a section names by its link. -/
theorem linked_ok (host : Host σ) {d s : Slice Std.U8} {hs : Slice Shdr} {x : Shdr} {names}
    (h : linked_strtab (σ := σ) d hs x names = ok (.Ok s)) :
    ∃ t, hs.val[x.sh_link.val]? = some t ∧ t.sh_type.val = 3 ∧ t.sh_offset.val + t.sh_size.val ≤ d.val.length ∧
      s.val = field d.val t.sh_offset.val t.sh_size.val := by
  unfold linked_strtab at h
  obtain ⟨a,b,c⟩ := names
  dsimp only at h
  peel h with i cast
  peel h with o found
  peel h with r kept
  pass h with t e
  subst e
  obtain rfl := given kept
  skip h with kind
  peel h with start cast1
  peel h with size cast2
  peel h with o1 plus_
  peel h with o2 cut
  obtain rfl := given h
  have start_ : start.val = t.sh_offset.val := by rw [← same cast1]; exact host.kept _
  have size_ : size.val = t.sh_size.val := by rw [← same cast2]; exact host.kept _
  cases o1 with
  | none => simp [core.option.Option.and_then] at cut
  | some z =>
    have sum := added plus_
    obtain ⟨_,le,eq⟩ := piece_ok (by simpa [core.option.Option.and_then,
      linked_strtab.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared5SliceU8.call_once] using cut)
    refine ⟨t,?_,?_,by omega,?_⟩
    · have : i.val = x.sh_link.val := by rw [← same cast]; exact widened _
      rw [← this]
      simpa [core.slice.Slice.get,core.slice.index.Usize.get] using found
    · have : t.sh_type = bald_elf_types.SHT_STRTAB := by simpa only [bne_iff_ne,ne_eq,not_not] using kind
      rw [this]; simp [bald_elf_types.SHT_STRTAB]
    · rw [eq,start_]; congr 1; omega

theorem tail_ok {T : Type} {d s : Slice T} {a : Std.Usize}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice T) d ⟨a⟩ = ok (some s)) :
    a.val ≤ d.val.length ∧ s.val = d.val.drop a.val := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at h
  split at h
  · rename_i le
    obtain rfl := Option.some.inj (same h)
    exact ⟨le,by simp⟩
  · cases same h

theorem from_ok {T : Type} {d s : Slice T} {a : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) d ⟨a⟩ = ok s) :
    a.val ≤ d.val.length ∧ s.val = d.val.drop a.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rename_i le
    obtain rfl := same h
    exact ⟨le,by simp⟩
  · exact (failed h).elim

theorem to_ok {T : Type} {d s : Slice T} {z : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) d ⟨z⟩ = ok s) :
    z.val ≤ d.val.length ∧ s.val = d.val.take z.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rename_i le
    obtain rfl := same h
    exact ⟨le,by simp [List.slice]⟩
  · exact (failed h).elim

private theorem taken (l : List Std.U8) : l.take (l.findIdx (· == 0#u8)) = l.takeWhile (· != 0#u8) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = 0#u8
    · simp [h,List.findIdx_cons]
    · simp [h,List.findIdx_cons,ih]

/-- The name at an offset of a string table, up to its zero byte. -/
def spelled (t : List Std.U8) (off : Nat) : List Std.U8 := (t.drop off).takeWhile (· != 0#u8)

theorem name_ok (host : Host σ) {t s : Slice Std.U8} {off : Std.U64} (h : bald_elf_string_table.c_str (σ := σ) t off = ok (some s)) :
    off.val < t.val.length ∧ s.val = spelled t.val off.val := by
  unfold bald_elf_string_table.c_str at h
  peel h with r fits
  peel h with o kept
  pick h with k e
  subst e
  cases r with
  | Err _ => simp [core.result.Result.ok] at kept
  | Ok k1 =>
    obtain rfl : k1 = k := by simpa [core.result.Result.ok] using kept
    have k_ := usize_ok fits
    peel h with o1 cut
    pick h with rest e
    subst e
    peel h with b empty
    have rest_ : k1.val ≤ t.val.length ∧ rest.val = t.val.drop k1.val := tail_ok cut
    unfold core.slice.Slice.is_empty at empty
    have empty := same empty
    rcases tested h with ⟨_,h⟩ | ⟨some_,h⟩
    · cases same h
    have some_ : rest.val ≠ [] := fun none_ => some_ (by rw [← empty]; simp [none_])
    peel h with s1 named
    obtain rfl := Option.some.inj (same h)
    have room : off.val < t.val.length := by
      by_contra no
      exact some_ (by rw [rest_.2,k_]; exact List.drop_eq_nil_iff.mpr (by omega))
    refine ⟨room,?_⟩
    unfold bald_input_name.c_str at named
    peel named with z cast
    have z_ : z.val = 0 := by rw [← same cast]; rw [widened]; rfl
    rcases tested named with ⟨past,_⟩ | ⟨_,named⟩
    · have : 0 < rest.val.length := List.length_pos_iff.mpr some_
      have : rest.val.length ≤ z.val := by simpa using past
      omega
    peel named with whole start
    peel named with n scan
    have whole_ : whole.val = rest.val := by
      have := (from_ok start).2
      rwa [z_,List.drop_zero] at this
    have cut := to_ok named
    rw [cut.2,host.nul_len scan,whole_,rest_.2,k_,spelled]
    exact taken _

#print axioms linked_ok
#print axioms name_ok
#print axioms cast_ok
#print axioms record_ok
end bald_dynamic.bald_dso_tables
