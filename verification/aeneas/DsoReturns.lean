import DsoStrings

/-! The functions that read records, string tables and names return something if the file has them. The other proofs only say what they
return if they do. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic

/-- The call returns a value like this. -/
def Gives {α : Type} (m : Result α) (P : α → Prop) : Prop := ∃ v, m = ok v ∧ P v

/-- The call accepts, with a value like this. -/
def Accepts {α ε : Type} (m : Result (core.result.Result α ε)) (P : α → Prop) : Prop := ∃ v, m = ok (.Ok v) ∧ P v

theorem Gives.next {α β : Type} {m : Result α} {k : α → Result β} {P : α → Prop} {Q : β → Prop} (h : Gives m P)
    (rest : ∀ v, m = ok v → P v → Gives (k v) Q) : Gives (Std.bind m k) Q := by
  obtain ⟨v,is,p⟩ := h
  rw [is,Std.bind_ok]; exact rest v is p

theorem Gives.also {α β ε : Type} {m : Result α} {k : α → Result (core.result.Result β ε)} {P : α → Prop} {Q : β → Prop} (h : Gives m P)
    (rest : ∀ v, m = ok v → P v → Accepts (k v) Q) : Accepts (Std.bind m k) Q := by
  obtain ⟨v,is,p⟩ := h
  rw [is,Std.bind_ok]; exact rest v is p

/-- The call of a function that accepts, before anything looks at its result. -/
theorem Accepts.next {α ε β : Type} {m : Result (core.result.Result α ε)} {k : core.result.Result α ε → Result β} {P : α → Prop} {Q : β → Prop}
    (h : Accepts m P) (rest : ∀ v, m = ok (.Ok v) → P v → Gives (k (.Ok v)) Q) : Gives (Std.bind m k) Q := by
  obtain ⟨v,is,p⟩ := h
  rw [is,Std.bind_ok]; exact rest v is p

theorem Accepts.also {α ε ε' β : Type} {m : Result (core.result.Result α ε)} {k : core.result.Result α ε → Result (core.result.Result β ε')} {P : α → Prop}
    {Q : β → Prop} (h : Accepts m P) (rest : ∀ v, m = ok (.Ok v) → P v → Accepts (k (.Ok v)) Q) : Accepts (Std.bind m k) Q := by
  obtain ⟨v,is,p⟩ := h
  rw [is,Std.bind_ok]; exact rest v is p

theorem Gives.weaken {α : Type} {m : Result α} {P Q : α → Prop} (h : Gives m P) (w : ∀ v, m = ok v → P v → Q v) : Gives m Q :=
  h.imp fun v p => ⟨p.1,w v p.1 p.2⟩

theorem Accepts.weaken {α ε : Type} {m : Result (core.result.Result α ε)} {P Q : α → Prop} (h : Accepts m P) (w : ∀ v, m = ok (.Ok v) → P v → Q v) :
    Accepts m Q := h.imp fun v p => ⟨p.1,w v p.1 p.2⟩

theorem Gives.value {α : Type} {v : α} {P : α → Prop} (p : P v) : Gives (ok v) P := ⟨v,rfl,p⟩
theorem Accepts.value {α ε : Type} {v : α} {P : α → Prop} (p : P v) : Accepts (ε := ε) (ok (.Ok v)) P := ⟨v,rfl,p⟩

/-- A question mark behind an option: the call returns on both ways. -/
theorem Gives.maybe {α β : Type} {o : Option α} {k : core.ops.control_flow.ControlFlow (Option Never) α → Result β} {Q : β → Prop}
    (none_ : Gives (k (.Break none)) Q) (some_ : ∀ v, o = some v → Gives (k (.Continue v)) Q) : Gives (Std.bind (core.option.Try.branch o) k) Q := by
  cases o with
  | none => simpa [core.option.Try.branch] using none_
  | some v => simpa [core.option.Try.branch] using some_ v rfl

theorem Gives.nothing {α : Type} : Gives (core.option.FromResidual.from_residual α none) fun _ => True :=
  ⟨none,by simp [core.option.FromResidual.from_residual],trivial⟩

theorem Gives.plain {α β : Type} {x : α} {k : α → Result β} {Q : β → Prop} (h : Gives (k x) Q) : Gives (Std.bind (ok x) k) Q := by
  rw [Std.bind_ok]; exact h

theorem Gives.either {α : Type} {c : Prop} [Decidable c] {a b : Result α} {Q : α → Prop} (yes : c → Gives a Q) (no : ¬ c → Gives b Q) :
    Gives (if c then a else b) Q := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

/-- A loop returns if each round does and leads to one with less left. -/
theorem loop_gives {α β : Type} {body : α → Result (ControlFlow α β)} (Inv : α → Prop) (left : α → Nat) (Post : β → Prop)
    (round : ∀ x, Inv x → Gives (body x) fun r => match r with | .cont y => Inv y ∧ left y < left x | .done z => Post z) :
    ∀ x, Inv x → Gives (loop body x) Post := by
  intro x
  induction h : left x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro inv
    obtain ⟨r,step,goes⟩ := round x inv
    rw [loop,step,Std.bind_ok]
    cases r with
    | cont y => exact ih _ (h ▸ goes.2) y rfl goes.1
    | done z => exact .value goes

namespace bald_dso_tables
open Stub (field unsigned)
open bald_elf_abi (Shdr)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A cast of bytes to this type succeeds if they are whole values and start at a multiple of `a` in the file `d`. The file itself is
at the start of a page, so they are aligned in memory, too. -/
structure CastsAt (σ : Type) [Foreign σ] [Calls σ] {T : Type} (pod : bytemuck.pod.Pod T) (n a : Nat) (d : List Std.U8) : Prop where
  size : ∃ m, core.mem.size_of (σ := σ) T = ok m
  tried : ∀ (s : Slice Std.U8) p, p % a = 0 → s.val = field d p s.val.length → n ∣ s.val.length → ∃ t, bytemuck.try_cast_slice (σ := σ)
    (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod) (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok (.Ok t)

theorem adds {x y : Std.Usize} (fits : x.val + y.val ≤ Std.Usize.max) : ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have total := Usize.checked_add_bv_spec x y
  cases is : Usize.checked_add x y with
  | none => rw [is] at total; simp at total; omega
  | some z => rw [is] at total; exact ⟨z,rfl,total.2.1⟩

theorem scales {x y : Std.Usize} (fits : x.val * y.val ≤ Std.Usize.max) : ∃ z, Usize.checked_mul x y = some z ∧ z.val = x.val * y.val := by
  have total := Usize.checked_mul_bv_spec x y
  cases is : Usize.checked_mul x y with
  | none => rw [is] at total; simp at total; omega
  | some z => rw [is] at total; exact ⟨z,rfl,total.2.1⟩

theorem cuts {d : Slice Std.U8} {a z : Std.Usize} (le : a.val ≤ z.val) (fits : z.val ≤ d.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok s := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left ⟨le,fits⟩]; exact ⟨_,rfl⟩

theorem gets {d : Slice Std.U8} {a z : Std.Usize} (le : a.val ≤ z.val) (fits : z.val ≤ d.val.length) :
    ∃ s, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok (some s) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [ite_eq_left ⟨le,fits⟩]; exact ⟨_,rfl⟩

theorem rest {T : Type} {d : Slice T} {a : Std.Usize} (le : a.val ≤ d.val.length) :
    ∃ s, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice T) d ⟨a⟩ = ok (some s) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [ite_eq_left le]; exact ⟨_,rfl⟩

theorem from_ {T : Type} {d : Slice T} {a : Std.Usize} (le : a.val ≤ d.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) d ⟨a⟩ = ok s := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [ite_eq_left le]; exact ⟨_,rfl⟩

theorem to_ {T : Type} {d : Slice T} {z : Std.Usize} (le : z.val ≤ d.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) d ⟨z⟩ = ok s := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left le]; exact ⟨_,rfl⟩

/-- On this computer every `u64` is a `usize`. -/
theorem Host.whole (host : Host σ) (x : Std.U64) : ∃ y, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x = ok (.Ok y) ∧ y.val = x.val := by
  have fits : x.val ≤ Usize.max := by
    have := x.hBounds
    simp only [Usize.max,Usize.numBits_def,UScalarTy.numBits,host.wide] at this ⊢
    omega
  obtain ⟨r,is,spec⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec x)
  obtain ⟨y,eq,same⟩ := spec.1 fits
  exact ⟨y,by rw [is,eq],same⟩

/-- A table that is in the file can be read. -/
theorem casts {T : Type} {pod : bytemuck.pod.Pod T} {n a : Nat} {R} (host : Host σ) (c : Casts σ pod n R) {d : Slice Std.U8} (at_ : CastsAt σ pod n a d.val)
    {off : Std.U64} {count : Std.Usize} {what} (aligned : off.val % a = 0) (fits : off.val + count.val * n ≤ d.val.length) :
    Accepts (cast_slice (σ := σ) pod d off count what) fun _ => True := by
  have most := d.property
  obtain ⟨m,size⟩ := at_.size
  have size_ := c.size m size
  obtain ⟨z,times,z_⟩ := scales (x := count) (y := m) (by rw [size_]; omega)
  have start_ := host.kept off
  obtain ⟨e,plus_,e_⟩ := adds (x := UScalar.cast .Usize off) (y := z) (by rw [start_,z_,size_]; omega)
  obtain ⟨s,cut⟩ := cuts (d := d) (a := UScalar.cast .Usize off) (z := e) (by omega) (by rw [e_,start_,z_,size_]; omega)
  obtain ⟨_,le,eq⟩ := cut_ok cut
  have len : s.val.length = count.val * n := by rw [eq]; simp only [field,List.length_take,List.length_drop]; rw [size_] at z_; omega
  obtain ⟨t,tried⟩ := at_.tried s off.val aligned (by rw [len,eq,start_]; congr 1; rw [size_] at z_; omega) (len ▸ Nat.dvd_mul_left n _)
  have room : ¬ e > Slice.len d := by
    have : (Slice.len d).val = d.val.length := by simp
    intro h; have : (Slice.len d).val < e.val := h
    rw [size_] at z_; omega
  refine ⟨t,?_,trivial⟩
  unfold cast_slice
  simp only [lift,Std.bind_ok,size,times,core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,plus_,room,ite_false,cut,tried,
    core.result.Result.map_err]

/-- One record, which can also be read from the table. -/
theorem records {T : Type} {pod : bytemuck.pod.Pod T} {n a : Nat} {R} (host : Host σ) (c : Casts σ pod n R) {d : Slice Std.U8} (at_ : CastsAt σ pod n a d.val)
    {off : Std.U64} {what} (aligned : off.val % a = 0) (fits : off.val + n ≤ d.val.length) (some_ : 0 < n) :
    Accepts (cast_slice (σ := σ) pod d off 1#usize what) fun t => ∃ x, Slice.index_usize t 0#usize = ok x ∧ R (field d.val off.val n) x := by
  refine (casts host c at_ aligned (what := what) (count := 1#usize) (by simpa using fits)).weaken fun t run _ => ?_
  have len : t.val.length = 1 := (cast_ok host c run some_).1
  have is : Slice.index_usize t 0#usize = ok t.val[0] := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq]
    rw [List.getElem?_eq_getElem (by simp [len])]; rfl
  exact ⟨_,is,(record_ok host c run some_ is).2⟩

/-- The string table that a section names by its link, if it is one and in the file. -/
theorem links (host : Host σ) {d : Slice Std.U8} {hs : Slice Shdr} {x t : Shdr} {names} (at_ : hs.val[x.sh_link.val]? = some t) (kind : t.sh_type.val = 3)
    (fits : t.sh_offset.val + t.sh_size.val ≤ d.val.length) : Accepts (linked_strtab (σ := σ) d hs x names) fun _ => True := by
  have most := d.property
  have start_ := host.kept t.sh_offset
  have size_ := host.kept t.sh_size
  obtain ⟨e,plus_,e_⟩ := adds (x := UScalar.cast .Usize t.sh_offset) (y := UScalar.cast .Usize t.sh_size) (by omega)
  have is : hs.val[(UScalar.cast .Usize x.sh_link : Std.Usize).val]? = some t := by rw [widened]; exact at_
  have strings : t.sh_type = bald_elf_types.SHT_STRTAB := UScalar.eq_of_val_eq (by rw [kind,bald_elf_types.SHT_STRTAB]; rfl)
  obtain ⟨a,b,c⟩ := names
  obtain ⟨s,cut⟩ := gets (d := d) (a := UScalar.cast .Usize t.sh_offset) (z := e) (by omega) (by omega)
  have call : linked_strtab.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared5SliceU8.call_once (d,UScalar.cast .Usize t.sh_offset) e =
    ok (some s) := cut
  refine ⟨s,?_,trivial⟩
  unfold linked_strtab
  simp only [lift,Std.bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,is,core.option.Option.ok_or_else,
    core.result.Result.Insts.CoreOpsTry.branch,strings,bne_self_eq_false,Bool.false_eq_true,ite_false,plus_,core.option.Option.and_then,
    call]
  rfl


/-- A string table that is empty or begins and ends with a zero byte. -/
theorem bounds {nm what : Str} {t : Slice Std.U8} (ends : t.val = [] ∨ t.val.head? = some 0#u8 ∧ t.val.getLast? = some 0#u8) :
    Accepts (bald_elf_string_table.validate_elf_string_table nm t what) fun _ => True := by
  unfold bald_elf_string_table.validate_elf_string_table bald_binary_read.nul_strings.nul_bounded
  rcases ends with none_ | ⟨first,last⟩
  · refine ⟨bald_binary_read.nul_strings.EMPTY_NAMES,?_,trivial⟩
    simp only [core.slice.Slice.first,core.slice.Slice.last,none_,core.option.Option.is_some_and,Std.bind_ok,core.slice.Slice.is_empty]
    simp [none_]
  · refine ⟨t,?_,trivial⟩
    simp [core.slice.Slice.first,core.slice.Slice.last,first,last,core.option.Option.is_some_and,
      bald_binary_read.nul_strings.nul_bounded.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,
      bald_binary_read.nul_strings.nul_bounded.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once]

/-- The name at an offset inside of a string table. `scans` is about the function that looks for the zero byte. -/
theorem spells (host : Host σ) (scans : ∀ s, ∃ n, bald_input_name.nul_len (σ := σ) s = ok n) {t : Slice Std.U8} {off : Std.U64} (inside : off.val < t.val.length) :
    ∃ s, bald_elf_string_table.c_str (σ := σ) t off = ok (some s) := by
  obtain ⟨k,fits,k_⟩ := host.whole off
  obtain ⟨u,cut⟩ := rest (d := t) (a := k) (by omega)
  have u_ := (tail_ok cut).2
  have some_ : 0 < u.val.length := by rw [u_,List.length_drop]; omega
  have none_ : ¬ u.length = 0 := by show ¬ u.val.length = 0; omega
  have zero : (UScalar.cast .Usize 0#u32 : Std.Usize).val = 0 := widened _
  obtain ⟨w,whole⟩ := from_ (d := u) (a := UScalar.cast .Usize 0#u32) (by omega)
  have w_ := (from_ok whole).2
  obtain ⟨n,scan⟩ := scans w
  obtain ⟨s,done⟩ := to_ (d := w) (z := n) (by rw [host.nul_len scan]; exact List.findIdx_le_length)
  have here : ¬ (UScalar.cast .Usize 0#u32 : Std.Usize) ≥ Slice.len u := by
    intro h
    have le : (Slice.len u).val ≤ (UScalar.cast .Usize 0#u32 : Std.Usize).val := h
    rw [zero] at le
    have : (Slice.len u).val = u.val.length := by simp
    omega
  refine ⟨s,?_⟩
  unfold bald_elf_string_table.c_str bald_input_name.c_str
  simp only [fits,Std.bind_ok,core.result.Result.ok,core.option.Try.branch,cut,core.slice.Slice.is_empty,none_,decide_false,Bool.false_eq_true,ite_false,lift,here,
    whole,scan,done]

#print axioms casts
#print axioms records
#print axioms links
#print axioms bounds
#print axioms spells
end bald_dso_tables
end bald_dynamic
