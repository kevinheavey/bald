import LayoutBinHinted
import Straight

/-! The cache of hinted output names changes nothing: a link that asks it for a section gets the section, and leaves the table
of sections, that the ordinary lookup by name gives. The table of names is an ordinary map here. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_hinted
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_section_hints (HintedName)
namespace HintedNames
variable {σ : Type} [Foreign σ]
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The section that a name is bound to. -/
def bound (out : OutSecs) (n : Slice Std.U8) : Option OutputSectionId := (out.by_name.find? (·.1 = n)).map (·.2)

/-- Every name has one of the table's sections. -/
def Good (out : OutSecs) : Prop := ∀ n i, bound out n = some i → i.val < out.secs.val.length

/-- What a lookup keeps, and the name that it binds. -/
structure Follows (out out' : OutSecs) (n : Slice Std.U8) (i : OutputSectionId) : Prop where
  mode : out'.append_descriptions = out.append_descriptions
  size : out.secs.val.length ≤ out'.secs.val.length ∧ out'.secs.val.length ≤ out.secs.val.length + 1
  good : Good out'
  here : bound out' n = some i
  kept : ∀ m j, bound out m = some j → bound out' m = some j

private theorem same_ok {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-! # The type of a section -/

theorem script_total (s : OutputSection) : ∃ o, OutputSection.script_index s = ok o := by
  have host : ∃ h, bald_layout_merge_types.SectionOrigin.HOST = ok h := by
    unfold bald_layout_merge_types.SectionOrigin.HOST
    exact ⟨_,Straight.shl _ _ (by decide)⟩
  obtain ⟨h,isH⟩ := host
  unfold OutputSection.script_index OutputSection.script_id
  cases s.script_command with
  | none => exact ⟨none,by simp [core.option.Option.filter,core.option.Option.map]⟩
  | some c =>
    have pos : c.inner.val.val ≠ 0 := c.inner.property
    obtain ⟨d,sub1,sub2,_⟩ := Straight.minus32 c.inner.val 1#u32 (by simp; omega)
    simp only [core.option.Option.filter,
      bald_layout_merge_types.OutputSection.script_id.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SectionOriginBool.call_once,
      core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,isH,lift,bind_ok]
    by_cases b : c.inner.val &&& h = 0#u32
    · simp [b,core.option.Option.map,
        bald_layout_merge_types.OutputSection.script_id.closure_1.Insts.CoreOpsFunctionFnOnceTupleSectionOriginScriptCommandId.call_once,
        bald_layout_merge_types.OutputSection.script_index.closure.Insts.CoreOpsFunctionFnOnceTupleScriptCommandIdUsize.call_once,
        core.num.nonzero.NonZero.get,sub1,sub2,lift]
    · simp [b,core.option.Option.map]

/-- An input of the section's own type changes nothing. -/
theorem first_same (s : OutputSection) : bald_layout_section_init.lld.first s s.sh_type = ok (true,s) := by
  obtain ⟨o,call⟩ := script_total s
  unfold bald_layout_section_init.lld.first
  simp only [call,bind_ok]
  split <;> simp

theorem later_same (s : OutputSection) : bald_layout_section_init.lld.later s s.sh_type = ok s := by
  obtain ⟨o,call⟩ := script_total s
  unfold bald_layout_section_init.lld.later
  simp only [call,bind_ok]
  split <;> simp

theorem first_total (s : OutputSection) (t : Std.U32) : ∃ b s', bald_layout_section_init.lld.first s t = ok (b,s') := by
  obtain ⟨o,call⟩ := script_total s
  unfold bald_layout_section_init.lld.first
  simp only [call,bind_ok]
  split_ifs <;> exact ⟨_,_,rfl⟩

theorem later_total (s : OutputSection) (t : Std.U32) : ∃ s', bald_layout_section_init.lld.later s t = ok s' := by
  obtain ⟨o,call⟩ := script_total s
  unfold bald_layout_section_init.lld.later
  simp only [call,bind_ok]
  split_ifs <;> exact ⟨_,rfl⟩

/-! # The ordinary lookup -/

private theorem at_index (v : alloc.vec.Vec OutputSection) (i : OutputSectionId) (h : i.val < v.val.length) :
    ∃ j : Std.Usize, OutputSectionId.index i = ok j ∧ j.val = i.val ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice OutputSection) v j = ok v.val[i.val] ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) v j = ok (v.val[i.val],v.set j) := by
  have val : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  refine ⟨UScalar.cast .Usize i,rfl,val,?_,?_⟩
  · have h' : (UScalar.cast .Usize i : Std.Usize).val < v.val.length := by rw [val]; exact h
    obtain ⟨o,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize i) h')
    rw [alloc.vec.Vec.index_slice_index,run,is]
    simp [val]
  · have h' : (UScalar.cast .Usize i : Std.Usize).val < v.val.length := by rw [val]; exact h
    obtain ⟨⟨o,back⟩,run,is,put⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v (UScalar.cast .Usize i) h')
    rw [show alloc.vec.Vec.index_mut _ v _ = alloc.vec.Vec.index_mut_usize v (UScalar.cast .Usize i) by simp,run,is,put]
    simp [val]

private theorem set_same (v : alloc.vec.Vec OutputSection) (j : Std.Usize) (h : j.val < v.val.length) : v.set j v.val[j.val] = v := by
  apply (alloc.vec.Vec.eq_iff _ _).mpr; simp

private theorem next_id (v : alloc.vec.Vec OutputSection) (h : v.val.length < 2^32) :
    ∃ i, OutputSectionId.from_usize_unchecked (alloc.vec.Vec.len v) = ok i ∧ i.val = v.val.length := by
  have len : (alloc.vec.Vec.len v).val = v.val.length := by simp
  have val : (UScalar.cast .U32 (alloc.vec.Vec.len v) : Std.U32).val = v.val.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt h
  refine ⟨_,?_,val⟩
  unfold OutputSectionId.from_usize_unchecked
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by rcases System.Platform.numBits_eq with h | h <;> simp [h])]; decide
  simp only [lift,bind_ok]
  try exact Straight.pass (Straight.holds _ (by rw [UScalar.le_equiv,top,len]; omega)) _

/-- Binding a name that may be new. -/
theorem added_exact (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (good : Good out)
    (room : out.secs.val.length + 1 < 2^32) : ∃ i b out', out.bound_or_added n flags ty = ok ((i,b),out') ∧ Follows out out' n i ∧
      (∀ j, bound out n = some j → b = false ∧ i = j ∧ out' = out) ∧
      (b = false → out'.secs.val.length = out.secs.val.length) := by
  obtain ⟨a,isA,av⟩ := next_id out.secs (by omega)
  unfold OutSecs.bound_or_added
  simp only [isA,bind_ok,bald_layout_script_types.bound_or,OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq]
  cases f : out.by_name.find? (·.1 = n) with
  | some e =>
    have here : bound out n = some e.2 := by simp [bound,f]
    have low := good n _ here
    have other : ¬ e.2 = a := fun h => by rw [h,av] at low; exact Nat.lt_irrefl _ low
    refine ⟨e.2,false,out,by simp [other],⟨rfl,⟨Nat.le_refl _,by omega⟩,good,here,fun _ _ h => h⟩,fun j h => ?_,fun _ => rfl⟩
    rw [here] at h; exact ⟨rfl,Option.some.inj h,rfl⟩
  | none =>
    have free : bound out n = none := by simp [bound,f]
    have flags_ : ∃ f, bald_layout_script_types.NAMED_FLAGS = ok f := by
      unfold bald_layout_script_types.NAMED_FLAGS bald_elf_types.SHF_ALLOC bald_elf_types.SHF_WRITE bald_elf_types.SHF_EXECINSTR bald_elf_types.SHF_TLS
      have shift : ∀ k : Std.I32, 0 ≤ k.val ∧ k.toNat < 64 → ∃ v : Std.U64, 1#u64 <<< k = ok v := fun k h => ⟨_,Straight.shl _ _ h⟩
      obtain ⟨_,a⟩ := shift 0#i32 (by decide)
      obtain ⟨_,b⟩ := shift 1#i32 (by decide)
      obtain ⟨_,c⟩ := shift 2#i32 (by decide)
      obtain ⟨_,d⟩ := shift 10#i32 (by decide)
      simp only [a,b,c,d,lift,bind_ok]
      exact ⟨_,rfl⟩
    obtain ⟨g,isG⟩ := flags_
    have empty : ∃ s, bald_layout_section_init.empty_section n (flags &&& g) ty = ok s := by
      unfold bald_layout_section_init.empty_section bald_layout_section_init.empty_section_owned
      simp only [core.convert.IntoFrom.into,BoxSlice.Insts.CoreConvertFromShared0Slice.from,bald_address_domains.Lma.new,
        bald_address_domains.FileOffset.new,bind_ok]
      exact ⟨_,rfl⟩
    obtain ⟨s,isS⟩ := empty
    obtain ⟨v,isV,vv⟩ := Straight.result (alloc.vec.Vec.push_spec out.secs s (by scalar_tac))
    let next : OutSecs := { out with secs := v, by_name := (n,a) :: out.by_name }
    have bound_next : ∀ m, bound next m = if n = m then some a else bound out m := by
      intro m; by_cases h : n = m <;> simp [bound,next,h]
    refine ⟨a,true,next,by simp [isG,isS,isV,lift,next],⟨rfl,by simp [next,vv],?_,by simp [bound_next],?_⟩,fun j h => ?_,fun h => by cases h⟩
    · intro m i h
      rw [bound_next] at h
      show i.val < v.val.length
      rw [vv,List.length_append]
      split at h
      · cases h; simp [av]
      · have := good m i h; omega
    · intro m j h
      rw [bound_next,ite_eq_right]
      · exact h
      · rintro rfl; rw [free] at h; cases h
    · rw [free] at h; cases h

/-- A section can change without its name. -/
private theorem retyped {out out' : OutSecs} {n : Slice Std.U8} {i : OutputSectionId} (h : Follows out out' n i) (j : Std.Usize) (s : OutputSection) :
    Follows out { out' with secs := out'.secs.set j s } n i := by
  refine ⟨h.mode,by simpa using h.size,fun m k b => ?_,h.here,h.kept⟩
  have := h.good m k b
  simpa using this

theorem add_exact (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (good : Good out)
    (room : out.secs.val.length + 1 < 2^32) : ∃ i out', out.add_lld_sec n flags ty = ok (i,out') ∧ Follows out out' n i ∧
      ∀ j (h : j.val < out.secs.val.length), bound out n = some j → out.secs.val[j.val].sh_type = ty → i = j ∧ out' = out := by
  obtain ⟨i,b,out',call,follows,old,_⟩ := added_exact out n flags ty good room
  unfold OutSecs.add_lld_sec
  simp only [call,bind_ok]
  cases b with
  | true =>
    refine ⟨i,out',rfl,follows,fun j _ h => ?_⟩
    cases (old j h).1
  | false =>
    have inside := follows.good n i follows.here
    obtain ⟨j,isJ,jv,_,seek⟩ := at_index out'.secs i inside
    obtain ⟨s,isS⟩ := later_total out'.secs.val[i.val] ty
    refine ⟨i,_,by simp only [isJ,seek,isS,bind_ok,uncurry,Bool.false_eq_true,↓reduceIte],retyped follows j s,fun k hk h same => ?_⟩
    obtain ⟨_,rfl,rfl⟩ := old k h
    refine ⟨rfl,?_⟩
    rw [← same,later_same] at isS
    cases same_ok isS
    have := set_same out'.secs j (by rw [jv]; exact inside)
    simp only [jv] at this
    simp only [this]

/-- lld's lookup finds or adds a section of the name. It changes nothing for a bound name whose section has the input's type. -/
theorem lookup_exact (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (mode : out.append_descriptions = false) (good : Good out)
    (room : out.secs.val.length + 1 < 2^32) : ∃ i out', out.get_sec_for n flags ty true = ok (i,out') ∧ Follows out out' n i ∧
      ∀ j (h : j.val < out.secs.val.length), bound out n = some j → out.secs.val[j.val].sh_type = ty → i = j ∧ out' = out := by
  have slow := add_exact out n flags ty good room
  unfold OutSecs.get_sec_for
  simp only [mode,Bool.false_eq_true,↓reduceIte]
  unfold OutSecs.get_lld_sec
  simp only [hashbrown_1.map.HashMap.len,OutSecs.primary_section,bind_ok]
  split
  · cases f : (out.by_name.find? (·.1 = n)).map (·.2) with
    | none => exact slow
    | some i =>
      have here : bound out n = some i := f
      have inside := good n i here
      have self : Follows out out n i := ⟨rfl,⟨Nat.le_refl _,by omega⟩,good,here,fun _ _ h => h⟩
      obtain ⟨j,isJ,jv,_,seek⟩ := at_index out.secs i inside
      obtain ⟨b,s,isS⟩ := first_total out.secs.val[i.val] ty
      simp only [isJ,seek,isS,bind_ok,uncurry]
      cases b with
      | true =>
        refine ⟨i,_,rfl,retyped self j s,fun k hk h same => ?_⟩
        rw [here] at h; cases h
        refine ⟨rfl,?_⟩
        rw [← same,first_same] at isS
        cases same_ok isS
        have := set_same out.secs j (by rw [jv]; exact inside)
        simp only [jv] at this
        simp only [this]
      | false =>
        have other : ¬ out.secs.val[i.val].sh_type = ty := by
          rintro rfl; rw [first_same] at isS; cases same_ok isS
        have again := retyped self j s
        obtain ⟨k,out',call,follows,_⟩ := add_exact { out with secs := out.secs.set j s } n flags ty again.good (by simpa using room)
        have size := follows.size
        simp only [alloc.vec.Vec.set_val_eq,List.length_set] at size
        refine ⟨k,out',call,⟨follows.mode,size,follows.good,follows.here,follows.kept⟩,fun q hq h same => ?_⟩
        rw [here] at h; cases h; exact absurd same other
  · exact slow

/-! # The cache -/

/-- Every cached section is the one that its name is bound to. -/
def Caches (cache : HintedSections) (out : OutSecs) : Prop :=
  ∀ (k : HintedName) (n : Slice Std.U8) (i : OutputSectionId), HintedName.bytes k = ok n → cache.val[k.val]? = some (some i) → bound out n = some i

theorem new_exact (out : OutSecs) : ∃ cache, HintedSections.new = ok cache ∧ Caches cache out := by
  refine ⟨_,rfl,fun k n i _ h => ?_⟩
  have mem := List.mem_of_getElem? h
  simp [Array.repeat] at mem

/-- A hinted lookup is the ordinary one. -/
theorem section_exact (cache : HintedSections) (out : OutSecs) (k : HintedName) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32)
    (known : k.val < 33) (isN : HintedName.bytes k = ok n) (mode : out.append_descriptions = false) (good : Good out)
    (room : out.secs.val.length + 1 < 2^32) (caches : Caches cache out) :
    ∃ i cache' out', cache.section out k flags ty = ok (i,cache',out') ∧ out.get_sec_for n flags ty true = ok (i,out') ∧
      Follows out out' n i ∧ Caches cache' out' := by
  obtain ⟨i,out',call,follows,hit⟩ := lookup_exact out n flags ty mode good room
  have inside : k.val < cache.length := by simpa using known
  obtain ⟨o,isO,ov⟩ := Straight.result (Array.index_usize_spec cache k inside)
  have at_ : cache.val[k.val]? = some o := by rw [ov]; exact List.getElem?_eq_getElem _
  obtain ⟨cache',isC,cv⟩ := Straight.result (Array.update_spec cache k (some i) inside)
  -- After a miss.
  have stored : Caches cache' out' := by
    intro q m j isM h
    rw [cv,Array.set_val_eq,List.getElem?_set] at h
    split at h
    · rename_i same
      cases (UScalar.eq_of_val_eq same : k = q)
      rw [isN] at isM; cases same_ok isM
      rw [← Option.some.inj (Option.some.inj h)]; exact follows.here
    · exact follows.kept m j (caches q m j isM h)
  have miss : cache.hit out k ty = ok none → ∃ i cache' out', cache.section out k flags ty = ok (i,cache',out') ∧
      out.get_sec_for n flags ty true = ok (i,out') ∧ Follows out out' n i ∧ Caches cache' out' := fun none_ => by
    refine ⟨i,cache',out',?_,call,follows,stored⟩
    unfold HintedSections.section
    simp only [none_,isN,call,HintedName.index,isC,bind_ok,uncurry]
  cases o with
  | none =>
    apply miss
    unfold HintedSections.hit
    simp only [HintedName.index,isO,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some j =>
    have here := caches k n j isN at_
    have low := good n j here
    obtain ⟨q,isQ,_,seek,_⟩ := at_index out.secs j low
    have found : cache.hit out k ty = ok (if out.secs.val[j.val].sh_type = ty then some j else none) := by
      unfold HintedSections.hit
      simp only [HintedName.index,isO,bind_ok,core.option.Try.branch,isQ,seek,core.bool.Bool.then_some,decide_eq_true_eq]
    by_cases same : out.secs.val[j.val].sh_type = ty
    · obtain ⟨rfl,rfl⟩ := hit j low here same
      rw [ite_eq_left same] at found
      refine ⟨i,cache,out',?_,call,follows,caches⟩
      unfold HintedSections.section
      simp only [found,bind_ok]
    · rw [ite_eq_right same] at found
      exact miss found

/-- What the inputs of a link do to its sections: a hinted name, another name, or a new header for a section. -/
inductive Request where
  | hinted (k : HintedName) (flags : Std.U64) (ty : Std.U32)
  | named (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32)
  | header (j : Std.Usize) (s : OutputSection)

/-- The sections that the requests get with the cache. -/
def cached : List Request → HintedSections → OutSecs → Result (List OutputSectionId × OutSecs)
  | [], _, out => ok ([],out)
  | .hinted k flags ty :: rs, cache, out => do
    let (i,cache,out) ← cache.section out k flags ty
    let (is,out) ← cached rs cache out
    ok (i :: is,out)
  | .named n flags ty :: rs, cache, out => do
    let (i,out) ← out.get_sec_for n flags ty true
    let (is,out) ← cached rs cache out
    ok (i :: is,out)
  | .header j s :: rs, cache, out => cached rs cache { out with secs := out.secs.set j s }

/-- The sections that they get by name only. -/
def ordinary : List Request → OutSecs → Result (List OutputSectionId × OutSecs)
  | [], out => ok ([],out)
  | .hinted k flags ty :: rs, out => do
    let n ← HintedName.bytes k
    let (i,out) ← out.get_sec_for n flags ty true
    let (is,out) ← ordinary rs out
    ok (i :: is,out)
  | .named n flags ty :: rs, out => do
    let (i,out) ← out.get_sec_for n flags ty true
    let (is,out) ← ordinary rs out
    ok (i :: is,out)
  | .header j s :: rs, out => ordinary rs { out with secs := out.secs.set j s }

theorem requests_exact (names : ∀ k : HintedName, k.val < 33 → ∃ n, HintedName.bytes k = ok n) (rs : List Request) (cache : HintedSections) (out : OutSecs)
    (known : ∀ k flags ty, .hinted k flags ty ∈ rs → k.val < 33) (mode : out.append_descriptions = false) (good : Good out)
    (room : out.secs.val.length + rs.length < 2^32) (caches : Caches cache out) :
    ∃ r, cached rs cache out = ok r ∧ ordinary rs out = ok r := by
  induction rs generalizing cache out with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons q rs ih =>
    simp only [List.length_cons] at room
    have rest : ∀ k flags ty, .hinted k flags ty ∈ rs → k.val < 33 := fun k f t h => known k f t (List.mem_cons_of_mem _ h)
    cases q with
    | hinted k flags ty =>
      have low := known k flags ty List.mem_cons_self
      obtain ⟨n,isN⟩ := names k low
      obtain ⟨i,cache',out',a,b,follows,next⟩ := section_exact cache out k n flags ty low isN mode good (by omega) caches
      obtain ⟨r,c,d⟩ := ih cache' out' rest (follows.mode.trans mode) follows.good (by have := follows.size; omega) next
      exact ⟨(i :: r.1,r.2),by simp only [cached,a,c,bind_ok,uncurry],by simp only [ordinary,isN,b,d,bind_ok,uncurry]⟩
    | named n flags ty =>
      obtain ⟨i,out',b,follows,_⟩ := lookup_exact out n flags ty mode good (by omega)
      obtain ⟨r,c,d⟩ := ih cache out' rest (follows.mode.trans mode) follows.good (by have := follows.size; omega)
        (fun k m j isM h => follows.kept m j (caches k m j isM h))
      exact ⟨(i :: r.1,r.2),by simp only [cached,b,c,bind_ok,uncurry],by simp only [ordinary,b,d,bind_ok,uncurry]⟩
    | header j s =>
      exact ih cache { out with secs := out.secs.set j s } rest mode (fun m i h => by simpa using good m i h) (by simp; omega) caches

/-- A link that starts with an empty cache gets the ordinary sections, whatever its inputs are. -/
theorem same_as_ordinary (names : ∀ k : HintedName, k.val < 33 → ∃ n, HintedName.bytes k = ok n) (rs : List Request) (out : OutSecs)
    (known : ∀ k flags ty, .hinted k flags ty ∈ rs → k.val < 33) (mode : out.append_descriptions = false) (good : Good out)
    (room : out.secs.val.length + rs.length < 2^32) :
    ∃ r, (do let cache ← HintedSections.new; cached rs cache out) = ok r ∧ ordinary rs out = ok r := by
  obtain ⟨cache,new,caches⟩ := new_exact out
  obtain ⟨r,a,b⟩ := requests_exact names rs cache out known mode good room caches
  exact ⟨r,(Straight.pass new _).trans a,b⟩

#print axioms lookup_exact
#print axioms new_exact
#print axioms section_exact
#print axioms requests_exact
#print axioms same_as_ordinary
end HintedNames
