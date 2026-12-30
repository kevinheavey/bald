import StoreLink

/-! LLD mode keeps to `StoreLink.Rule`: the name of an input decides its section. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open OutputLookup
open StoreInput StoreLink
namespace StoreLld
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- LLD mode's lookup. -/
def lld : Lookup where
  Key := Slice Std.U8
  same := inferInstance
  lld := true
  get := fun out x => out.get_sec_for x.called x.look x.seen true
  key := fun x => x.called
  keyOf := fun s => s.name
  kind := fun x => x.seen
  Fit := fun x => (x.seen = 8#u32 → x.kind = 8#u32) ∧ x.look.bv &&& spread.bv ||| x.flags.bv &&& spread.bv = x.flags.bv &&& spread.bv

/-- The type of a section after an input of type `t`. -/
def merged (s : OutputSection) (t : Std.U32) : OutputSection := {s with sh_type := if s.sh_type = t then s.sh_type else 1#u32}

private theorem first_exact (s : OutputSection) (t : Std.U32) (p : Plain s) :
    bald_layout_section_init.lld.first s t = ok (true,merged s t) ∨ bald_layout_section_init.lld.first s t = ok (false,s) := by
  unfold bald_layout_section_init.lld.first
  simp only [plain_index p,bind_ok,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  by_cases h : s.sh_type = t
  · subst h; left; simp [merged]
  · by_cases k : ((s.sh_type = bald_elf_types.SHT_NOTE) != (t = bald_elf_types.SHT_NOTE)) = true
    · right; simp only [k,↓reduceIte]
    · left
      have k' : ((s.sh_type = bald_elf_types.SHT_NOTE) != (t = bald_elf_types.SHT_NOTE)) = false := by simpa using k
      have other : (s.sh_type != t) = true := by simpa using h
      rw [k',other]
      simp only [Bool.false_eq_true,↓reduceIte,merged,h]
      simp only [global_simps]

private theorem later_exact (s : OutputSection) (t : Std.U32) (p : Plain s) :
    bald_layout_section_init.lld.later s t = ok (merged s t) := by
  unfold bald_layout_section_init.lld.later
  simp only [plain_index p,bind_ok,core.option.Option.is_none,Option.isNone_none,↓reduceIte]
  by_cases h : s.sh_type = t
  · subst h; simp [merged]
  · simp [merged,h,global_simps]

private theorem at_mut (v : alloc.vec.Vec OutputSection) (i : OutputSectionId) (h : i.val < v.val.length) :
    ∃ j : Std.Usize, OutputSectionId.index i = ok j ∧ j.val = i.val ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) v j = ok (v.val[i.val],v.set j) := by
  have val : (UScalar.cast .Usize i : Std.Usize).val = i.val := by simp
  refine ⟨UScalar.cast .Usize i,rfl,val,?_⟩
  have h' : (UScalar.cast .Usize i : Std.Usize).val < v.val.length := by rw [val]; exact h
  obtain ⟨⟨o,back⟩,run,is,put⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v (UScalar.cast .Usize i) h')
  rw [show alloc.vec.Vec.index_mut _ v _ = alloc.vec.Vec.index_mut_usize v (UScalar.cast .Usize i) by simp,run,is,put]
  simp [val]

private theorem set_same (v : alloc.vec.Vec OutputSection) (j : Std.Usize) (h : j.val < v.val.length) : v.set j v.val[j.val] = v := by
  apply (alloc.vec.Vec.eq_iff _ _).mpr; simp

/-- The section with the name takes the input, and its type gives way. Otherwise there is a new section. -/
theorem get_lld (out : OutSecs) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) (t : Table out) (mode : out.append_descriptions = false)
    (room : out.secs.val.length + 1 < 2^32) :
    (∃ i s v, bound out n = some i ∧ out.secs.val[i.val]? = some s ∧ out.get_sec_for n flags ty true = ok (i,{out with secs := v}) ∧
      v.val = out.secs.val.set i.val (merged s ty)) ∨
    (bound out n = none ∧ ∃ i out', out.get_sec_for n flags ty true = ok (i,out') ∧ Added out out' n flags ty i) := by
  have slow : ∀ i, bound out n = some i → ∃ s v, out.secs.val[i.val]? = some s ∧ out.add_lld_sec n flags ty = ok (i,{out with secs := v}) ∧
      v.val = out.secs.val.set i.val (merged s ty) := fun i h => by
    obtain ⟨low,_⟩ := bound_low t h
    obtain ⟨j,isJ,jv,seek⟩ := at_mut out.secs i low
    refine ⟨_,out.secs.set j (merged out.secs.val[i.val] ty),List.getElem?_eq_getElem low,?_,by simp [jv]⟩
    unfold OutSecs.add_lld_sec
    simp only [bound_old out n flags ty t room i h,bind_ok,uncurry,Bool.false_eq_true,↓reduceIte,isJ,seek,
      later_exact _ ty (t.plain _ (List.getElem_mem low))]
  have look : (out.by_name.find? (·.1 = n)).map (·.2) = bound out n := rfl
  unfold OutSecs.get_sec_for
  simp only [mode,Bool.false_eq_true,↓reduceIte]
  unfold OutSecs.get_lld_sec
  simp only [hashbrown_1.map.HashMap.len,OutSecs.primary_section,bind_ok,look]
  cases b : bound out n with
  | none =>
    right
    obtain ⟨i,out',call,added⟩ := bound_new out n flags ty t room b
    refine ⟨rfl,i,out',?_,added⟩
    have : out.add_lld_sec n flags ty = ok (i,out') := by unfold OutSecs.add_lld_sec; simp [call]
    simp only [this,ite_self]
  | some i =>
    left
    obtain ⟨s,v,at_,run,is⟩ := slow i b
    obtain ⟨low,same⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨j,isJ,jv,seek⟩ := at_mut out.secs i low
    by_cases wide : (Usize.ofNatCore (min out.by_name.length Std.Usize.max) (by scalar_tac) : Std.Usize) < 256#usize
    · rw [ite_eq_left wide]
      rcases first_exact out.secs.val[i.val] ty (t.plain _ (List.getElem_mem low)) with f | f
      · refine ⟨i,s,out.secs.set j (merged s ty),rfl,at_,?_,by simp [jv]⟩
        rw [same] at f seek
        simp only [isJ,seek,f,bind_ok,uncurry,↓reduceIte,mode]
      · refine ⟨i,s,v,rfl,at_,?_,is⟩
        have back := set_same out.secs j (by rw [jv]; exact low)
        simp only [jv] at back
        simp only [isJ,seek,f,bind_ok,uncurry,Bool.false_eq_true,↓reduceIte,back]
        rw [← mode]
        exact run
    · rw [ite_eq_right wide]
      exact ⟨i,s,v,rfl,at_,by simpa only [mode] using run,is⟩

private theorem set_names (l : List OutputSection) (i : Nat) (s t : OutputSection) (h : l[i]? = some s) (e : t.name = s.name) :
    (l.set i t).map (·.name) = l.map (·.name) := by
  rw [List.map_set,e]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_set]
  split
  · rename_i e; subst e
    rw [ite_eq_left (by simpa using (List.getElem?_eq_some_iff.mp h).1),List.getElem?_map,h]; rfl
  · rfl

theorem lld_rule : Rule lld := by
  refine ⟨fun out past x st room fit => ?_,fun _ _ _ _ _ t _ => t.called,fun _ fit h => fit.1 h⟩
  rcases get_lld out x.called x.look x.seen st.table st.mode room with ⟨i,s,v,b,at_,run,is⟩ | ⟨b,i,mid,run,⟨here,mode,⟨s,secs,fresh⟩,table⟩⟩
  · obtain ⟨low,here,_⟩ := bound_low st.table b
    obtain ⟨low',same⟩ := List.getElem?_eq_some_iff.mp at_
    have called : s.name = x.called := by rw [same] at here; simpa [named] using here
    obtain ⟨h,m,mem,home⟩ := st.holds i.val s at_
    have names : v.val.map (·.name) = out.secs.val.map (·.name) := by rw [is]; exact set_names _ _ s _ at_ rfl
    have in_ : x.called ∈ lld.keys out := List.mem_map.mpr ⟨s,List.mem_of_getElem? at_,called⟩
    refine ⟨i,_,merged s x.seen,run,⟨fun n => ?_,fun u mem => ?_⟩,rfl,by rw [show ({out with secs := v} : OutSecs).secs.val = v.val from rfl,is]; simp,?_,
      by rw [show ({out with secs := v} : OutSecs).secs.val = v.val from rfl,is]; simp [low],⟨h.packed,h.align,fun e => ?_,fun all last => ?_,by rw [← h.flags]; rfl⟩,
      called,fun k u ne e => ?_,grows_set (i := i.val) (s := s) (t := merged s x.seen) is at_ rfl,
      fun t h => by rw [at_] at h; cases h; exact ⟨rfl,rfl⟩,fun h => by rw [at_] at h; cases h⟩
    · have named_ : ∀ l : List OutputSection, l.findIdx? (named n) = (l.map (·.name)).findIdx? (fun m => decide (m = n)) :=
        fun l => by rw [List.findIdx?_map]; rfl
      show (bound out n).map _ = v.val.findIdx? _
      rw [named_,names,← named_]; exact st.table.first n
    · rw [show ({out with secs := v} : OutSecs).secs.val = v.val from rfl,is] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | e
      · exact st.table.plain u mem
      · rw [e]; exact st.table.plain s (List.mem_of_getElem? at_)
    · show v.val.map (·.name) = _
      rw [names]; exact (ite_eq_left in_).symm
    · unfold merged at e
      simp only at e
      split at e
      · exact h.empty e
      · exact absurd e (by decide)
    · have old := h.stored (List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem,by simpa⟩)) all
      show (if s.sh_type = x.seen then s.sh_type else 1#u32) = 8#u32
      rw [old,show x.seen = 8#u32 from last]; rfl
    · rw [show ({out with secs := v} : OutSecs).secs.val = v.val from rfl,is,List.getElem?_set,ite_eq_right (Ne.symm ne)] at e
      exact e
  · have out_ : x.called ∉ lld.keys out := by
      intro mem
      obtain ⟨u,mem,e⟩ := List.mem_map.mp mem
      have f := st.table.first x.called
      rw [b,Option.map_none,eq_comm,List.findIdx?_eq_none_iff] at f
      have := f u mem
      rw [named,show u.name = x.called from e] at this; simp at this
    refine ⟨i,mid,s,run,table,mode,by simp [secs],?_,by rw [secs,here]; simp,new_awaits st here ?_ fresh.size fresh.align (fun h => by rw [fresh.kind]; exact h),
      fresh.called,only_new secs here,grows_new secs,fun t h => (by rw [here,List.getElem?_eq_none (Nat.le_refl _)] at h; cases h),fun _ => ?_⟩
    · show mid.secs.val.map (·.name) = _
      rw [secs,List.map_append]
      exact (congrArg (fun k : Slice Std.U8 => out.secs.val.map (·.name) ++ [k]) fresh.called).trans (ite_eq_right out_).symm
    · refine Eq.trans (congrArg (· ||| (x.flags.bv &&& spread.bv)) ?_) fit.2
      rcases fresh.flags with f | f
      · have : s.flags.bv = x.look.bv &&& 0x90000407#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl
      · have : s.flags.bv = x.look.bv &&& 0x90000607#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl
    · rcases fresh.flags with f | f
      · have : s.flags.bv = x.look.bv &&& 0x90000407#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl
      · have : s.flags.bv = x.look.bv &&& 0x90000607#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl

/-- The sections of every x86-64 link in LLD mode without a linker script. -/
theorem lld_laid {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled lld (Serial true) out xs ps last)
    (start : Start out) (room : xs.length < 2^32) (fit : ∀ x ∈ xs, x.look = x.flags ∧ (x.seen = 8#u32 → x.kind = 8#u32)) : Laid lld last (places xs ps) :=
  filled_laid lld_rule f start room (fun x m => ⟨(fit x m).2,by rw [(fit x m).1]; simp⟩) fun _ _ _ _ _ => serial_puts _ _ _ _

#print axioms lld_rule
#print axioms lld_laid
end StoreLld
