import LayoutDyn
import AllPaths
import ParseLoops
import Straight
/-! The output section for a table that Bald makes itself: `get_payload_sec` finds or adds one of the right name and changes no size or
alignment. This is for links without an INSERT script. -/
open Aeneas Aeneas.Std Result bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies AllPaths
set_option linter.unusedSimpArgs false
-- The number of a section is checked or not, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace PayloadSections
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [Foreign σ]

/-- The section that a name is bound to. -/
def bound (out : OutSecs) (n : Slice Std.U8) : Option OutputSectionId := (out.by_name.find? (·.1 = n)).map (·.2)

/-- Every bound name has a section of this name. -/
def Names (out : OutSecs) : Prop := ∀ n i, bound out n = some i → ∃ s, out.secs.val[i.val]? = some s ∧ s.name = n

/-- What stays of a section. -/
def Alike (s t : OutputSection) : Prop := t.size = s.size ∧ t.align = s.align ∧ t.name = s.name ∧ t.flags = s.flags

/-- The type is that of the caller for all names but those of three tables of functions. -/
def Flat (n : Slice Std.U8) (ty : Std.U32) : Prop := bald_gnu_section_policy.array_type n ty = ok ty

theorem flat {n : Slice Std.U8} (ty : Std.U32) (a : n.val.length ≠ 11) (b : n.val.length ≠ 14) : Flat n ty := by
  have a : ¬n.len = 11#usize := fun h => a (by have := congrArg UScalar.val h; simpa using this)
  have b : ¬n.len = 14#usize := fun h => b (by have := congrArg UScalar.val h; simpa using this)
  unfold Flat bald_gnu_section_policy.array_type
  simp only [a,b,ite_false]

/-- Section `i` has the name, and all sections from before stay. A new one is empty, and has the type and the flags (write, load, execute and thread-local)
that the caller asks for. -/
structure Found (out out' : OutSecs) (n : Slice Std.U8) (f : Std.U64) (ty : Std.U32) (i : OutputSectionId) : Prop where
  mode : out'.append_descriptions = out.append_descriptions
  names : Names out'
  here : ∃ t, out'.secs.val[i.val]? = some t ∧ t.name = n ∧ (out.secs.val.length ≤ i.val → t.size = 0#u64 ∧ t.align = 1#u64 ∧ t.flags &&& 1031#u64 = f &&& 1031#u64 ∧ t.sh_type = ty)
  kept : ∀ (k : Nat) s, out.secs.val[k]? = some s → ∃ t, out'.secs.val[k]? = some t ∧ Alike s t
  types : ∀ (k : Nat) s t, out.secs.val[k]? = some s → out'.secs.val[k]? = some t → t.sh_type = s.sh_type ∨ k = i.val ∧ t.sh_type = bald_elf_types.SHT_PROGBITS
  grows : out'.secs.val.length ≤ out.secs.val.length + 1
  sole : ∀ j, out.secs.val.length ≤ j → j < out'.secs.val.length → j = i.val
  /-- What a script asks of the inputs stays, and a new section has nothing of it. -/
  asks : ∀ (k : Nat) t, out'.secs.val[k]? = some t → t.script_input_policy = 0#u8 ∨ ∃ s, out.secs.val[k]? = some s ∧ t.script_input_policy = s.script_input_policy

/-- Writing one section. -/
theorem written (v : alloc.vec.Vec OutputSection) (k : Std.Usize) {r} (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) v k = ok r) :
    v.val[k.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set k.val y := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut] at run
  by_cases inside : k.val < v.val.length
  · obtain ⟨⟨y,back⟩,write,now,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v.slice k inside)
    rw [write] at run
    replace run := (bind_tc_ok _ _).symm.trans run
    obtain rfl := ParseRun.same run
    refine ⟨?_,fun z => ?_⟩
    · rw [List.getElem?_eq_getElem inside]
      exact congrArg some now.symm
    · show (v.slice.set k z).val = _
      rw [Slice.set_val_eq]
      rfl
  · have out : Slice.index_mut_usize v.slice k = fail .arrayOutOfBounds := by
      unfold Slice.index_mut_usize Slice.index_usize
      rw [Slice.getElem?_Usize_eq,List.getElem?_eq_none (by simp at inside ⊢; exact inside)]
      simp
    rw [out] at run
    obtain ⟨_,no,_⟩ := ParseRun.bind_ok.1 run
    exact (ParseRun.failed no).elim

theorem Found.stay {out : OutSecs} (names : Names out) {n f ty i s} (at_ : out.secs.val[i.val]? = some s) (named : s.name = n) : Found out out n f ty i :=
  ⟨rfl,names,⟨s,at_,named,fun out_ => absurd (List.getElem?_eq_some_iff.1 at_).1 (by omega)⟩,fun _ s x => ⟨s,x,rfl,rfl,rfl,rfl⟩,fun _ s t x y => .inl (by rw [Option.some.inj (x.symm.trans y)]),by omega,fun j a b => by omega,fun _ s x => .inr ⟨s,x,rfl⟩⟩

/-- One section can get another type if the section with the name is an old one. -/
theorem Found.retype {out out' : OutSecs} {n f ty i} (h : Found out out' n f ty i) (old : i.val < out.secs.val.length) {v : alloc.vec.Vec OutputSection} {j : Nat} (own : j = i.val) {s t : OutputSection} (at_ : out'.secs.val[j]? = some s)
    (now : v.val = out'.secs.val.set j t) (alike : Alike s t) (kind : t.sh_type = bald_elf_types.SHT_PROGBITS)
    (asks : t.script_input_policy = s.script_input_policy) : Found out {out' with secs := v} n f ty i := by
  have inside := (List.getElem?_eq_some_iff.1 at_).1
  have look (k : Nat) (x : OutputSection) (y : out'.secs.val[k]? = some x) : ∃ z, v.val[k]? = some z ∧ Alike x z := by
    rw [now]
    by_cases e : j = k
    · subst e
      rw [at_] at y
      obtain rfl := Option.some.inj y
      exact ⟨t,List.getElem?_set_self inside,alike⟩
    · exact ⟨x,by rw [List.getElem?_set_ne e]; exact y,rfl,rfl,rfl,rfl⟩
  refine ⟨h.mode,fun m k b => ?_,?_,fun k x y => ?_,fun k x y a b => by
    have b : v.val[k]? = _ := b
    by_cases e : j = k
    · subst e
      rw [now,List.getElem?_set_self inside] at b
      exact .inr ⟨own,by rw [← Option.some.inj b]; exact kind⟩
    · rw [now,List.getElem?_set_ne e] at b
      exact h.types k x y a b,by show v.val.length ≤ _; rw [now,List.length_set]; exact h.grows,
    fun m a b => h.sole m a (by have b : m < v.val.length := b; rwa [now,List.length_set] at b),fun k x a => by
    have a : v.val[k]? = _ := a
    by_cases e : j = k
    · subst e
      rw [now,List.getElem?_set_self inside] at a
      rw [← Option.some.inj a,asks]
      exact h.asks _ s at_
    · rw [now,List.getElem?_set_ne e] at a
      exact h.asks k x a⟩
  · obtain ⟨x,y,z⟩ := h.names m k b
    obtain ⟨w,l,_,_,r,_⟩ := look _ _ y
    exact ⟨w,l,r.trans z⟩
  · obtain ⟨x,y,z,_⟩ := h.here
    obtain ⟨w,l,_,_,r,_⟩ := look _ _ y
    exact ⟨w,l,r.trans z,fun new => absurd new (by omega)⟩
  · obtain ⟨x',y',a,b,c,d⟩ := h.kept k x y
    obtain ⟨w,l,a',b',c',d'⟩ := look _ _ y'
    exact ⟨w,l,a'.trans a,b'.trans b,c'.trans c,d'.trans d⟩

/-- The number of a section. -/
theorem number {i : Std.Usize} {j} (small : i.val < 2^32) (run : OutputSectionId.from_usize_unchecked i = ok j) : j.val = i.val := by
  unfold OutputSectionId.from_usize_unchecked at run
  have : j = UScalar.cast .U32 i := by
    first
      | (obtain ⟨_,_,run⟩ := ParseRun.bind_ok.1 run
         obtain ⟨_,_,run⟩ := ParseRun.bind_ok.1 run
         obtain ⟨_,x,run⟩ := ParseRun.bind_ok.1 run
         simp only [lift,ok.injEq] at x run
         rw [← run,← x])
      | (obtain ⟨_,x,run⟩ := ParseRun.bind_ok.1 run
         simp only [lift,ok.injEq] at x run
         rw [← run,← x])
  rw [this,UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

theorem next (v : alloc.vec.Vec OutputSection) (room : v.val.length < 2^32) {i} (run : OutputSectionId.from_usize_unchecked (alloc.vec.Vec.len v) = ok i) : i.val = v.val.length := by
  have len : (alloc.vec.Vec.len v).val = v.val.length := by simp
  rw [number (by rw [len]; exact room) run,len]

/-- A new section at the end. -/
theorem pushed {out : OutSecs} (names : Names out) {n : Slice Std.U8} {i : OutputSectionId} (i_ : i.val = out.secs.val.length) {s : OutputSection}
    (named : s.name = n) (size : s.size = 0#u64) (align : s.align = 1#u64) {f ty} (rights : s.flags &&& 1031#u64 = f &&& 1031#u64) (kind : s.sh_type = ty) (asks : s.script_input_policy = 0#u8) {v : alloc.vec.Vec OutputSection} (push : alloc.vec.Vec.push out.secs s = ok v)
    {by_name} (bind : by_name = out.by_name ∨ by_name = (n,i) :: out.by_name) : Found out {out with secs := v, by_name := by_name} n f ty i := by
  have now : v.val = out.secs.val ++ [s] := by
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · rw [← ParseRun.same push]; simp
    · exact (ParseRun.failed push).elim
  have old (k : Nat) (x) (y : out.secs.val[k]? = some x) : v.val[k]? = some x := by
    rw [now,List.getElem?_append_left (List.getElem?_eq_some_iff.1 y).1]; exact y
  have new : v.val[i.val]? = some s := by rw [now,i_]; simp
  refine ⟨rfl,fun m k b => ?_,⟨s,new,named,fun _ => ⟨size,align,rights,kind⟩⟩,fun k x y => ⟨x,old k x y,rfl,rfl,rfl,rfl⟩,fun k x y a b => .inl (by rw [Option.some.inj ((old k x a).symm.trans b)]),by show v.val.length ≤ _; rw [now]; simp,
    fun m a b => by have b : m < v.val.length := b; rw [now] at b; simp at b; omega,fun k x a => by
    have a : v.val[k]? = _ := a
    rw [now,List.getElem?_append] at a
    split at a
    · exact .inr ⟨x,a,rfl⟩
    · have m := List.mem_of_getElem? a
      rw [List.mem_singleton] at m
      exact .inl (m ▸ asks)⟩
  rcases bind with rfl | rfl
  · obtain ⟨x,y,z⟩ := names m k b
    exact ⟨x,old _ _ y,z⟩
  · by_cases e : n = m
    · subst e
      obtain rfl : i = k := by simpa [bound] using b
      exact ⟨s,new,named⟩
    · obtain ⟨x,y,z⟩ := names m k (by simpa [bound,e] using b)
      exact ⟨x,old _ _ y,z⟩

/-- An empty section with a name. -/
theorem empty (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) : Every (bald_layout_section_init.empty_section n f t) fun s => s.name = n ∧ s.size = 0#u64 ∧ s.align = 1#u64 ∧ s.flags = f ∧ s.sh_type = t ∧ s.script_input_policy = 0#u8 := by
  unfold bald_layout_section_init.empty_section bald_layout_section_init.empty_section_owned
  refine Every.known rfl (Every.step fun _ _ => Every.step fun _ _ => Every.value ⟨rfl,rfl,rfl,rfl,rfl,by unfold bald_output_section_bits.ScriptInputPolicy.NONE; rfl⟩)

/-- A new section keeps these flags. -/
private theorem masked {m : Std.U64} (h : m &&& 1031#u64 = 1031#u64) (f : Std.U64) : (f &&& m) &&& 1031#u64 = f &&& 1031#u64 := by
  apply UScalar.eq_of_val_eq
  show ((f.bv &&& m.bv) &&& 1031#64).toNat = (f.bv &&& 1031#64).toNat
  rw [BitVec.and_assoc]
  congr 2
  exact congrArg UScalar.bv h

theorem named : bald_layout_script_types.NAMED_FLAGS = ok 2415920135#u64 := by
  have a : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
  have b : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
  have c : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl
  have d : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rfl
  unfold bald_layout_script_types.NAMED_FLAGS bald_elf_types.SHF_EXCLUDE
  simp only [a,b,c,d,lift,bind_ok]
  rfl

private theorem known_flags : ∃ a b : Std.U64, bald_layout_script_types.NAMED_FLAGS = ok a ∧ bald_elf_types.SHF_GROUP = ok b ∧ (a &&& 1031#u64 : Std.U64) = 1031#u64 ∧ ((a ||| b) &&& 1031#u64 : Std.U64) = 1031#u64 :=
  ⟨2415920135#u64,512#u64,named,by unfold bald_elf_types.SHF_GROUP; rfl,rfl,rfl⟩

theorem unique {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) :
    Every (out.add_unique n f t) fun r => Found out r.2 n f t r.1 := by
  unfold OutSecs.add_unique
  refine Every.step fun i hi => Every.step fun m hm => Every.step fun g hg => Every.step fun _ h1 => Every.step fun _ h2 => Every.step fun s hs => Every.step fun h _ => Every.step fun v push => Every.value ?_
  obtain ⟨a,b,c,d,e,g⟩ := empty _ _ _ s hs
  obtain ⟨m',g',hm',hg',_,all⟩ := known_flags
  cases ParseRun.same (hm'.symm.trans hm)
  cases ParseRun.same (hg'.symm.trans hg)
  cases ParseRun.same h1
  cases ParseRun.same h2
  exact pushed names (next _ room hi) (s := {s with inputs := h}) a b c (by show s.flags &&& _ = _; rw [d]; exact masked all f) e g push (.inl rfl)

/-- The section that a name is bound to, or a new one. -/
theorem bound_or {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) :
    Every (out.bound_or_added n f t) fun r => Found out r.2 n f t r.1.1 ∧ (r.1.2 = false → r.2 = out) := by
  unfold OutSecs.bound_or_added
  simp only [bald_layout_script_types.bound_or]
  refine Every.step fun a ha => ?_
  have a_ := next _ room ha
  cases f_ : out.by_name.find? (·.1 = n) with
  | some e =>
    have here : bound out n = some e.2 := by simp [bound,f_]
    obtain ⟨s,at_,named⟩ := names n e.2 here
    have other : e.2 ≠ a := by
      rintro rfl
      have := (List.getElem?_eq_some_iff.1 at_).1
      omega
    refine Every.known rfl (Every.step fun b hb => ?_)
    obtain rfl : b = false := by simpa [OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq,other] using hb.symm
    exact Every.known rfl (Every.value ⟨.stay names at_ named,fun _ => rfl⟩)
  | none =>
    refine Every.known rfl (Every.step fun b hb => ?_)
    obtain rfl : b = true := by simpa [OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq] using hb.symm
    refine Every.step fun v hv => Every.value ⟨?_,by simp⟩
    obtain ⟨m,hm,hv⟩ := ParseRun.bind_ok.1 hv
    obtain ⟨_,h1,hv⟩ := ParseRun.bind_ok.1 hv
    obtain ⟨s,hs,push⟩ := ParseRun.bind_ok.1 hv
    obtain ⟨x,y,z,d,e,g⟩ := empty _ _ _ s hs
    obtain ⟨m',_,hm',_,all,_⟩ := known_flags
    cases ParseRun.same (hm'.symm.trans hm)
    cases ParseRun.same h1
    exact pushed names a_ x y z (by rw [d]; exact masked all f) e g push (.inr rfl)

/-- What a search finds has the property, if the test asks for it. -/
theorem position {T P : Type} (pred : core.ops.function.FnMut P T Bool) (p : P) (Q : T → Prop) (test : ∀ x, Every (pred.call_mut p x) fun r => r.2 = p ∧ (r.1 = true → Q x))
    (s : Slice T) : Every (core.slice.iter.IteratorSliceIter.position pred ⟨s,0⟩ p) fun r => ∀ i, r.1 = some i → ∃ x, s.val[i.val]? = some x ∧ Q x := by
  intro r run
  refine ParseRun.loop_ok (fun x : core.slice.iter.Iter T × P × Std.Usize => x.1.slice = s ∧ x.2.1 = p ∧ x.2.2.val = x.1.i) (fun x => x.1.slice.val.length - x.1.i)
    (fun r => ∀ i, r.1 = some i → ∃ x, s.val[i.val]? = some x ∧ Q x) ?_ ?_ (⟨s,0⟩,p,0#usize) r ⟨rfl,rfl,rfl⟩ run
  · rintro ⟨it,q,n⟩ y ⟨sl,same,count⟩ step
    dsimp only at sl same count
    unfold core.iter.traits.iterator.Iterator.positionStep at step
    obtain ⟨⟨o,after⟩,take,one⟩ := ParseRun.bind_ok.1 step
    rcases ParseRun.take_ok take with ⟨rfl,_⟩ | ⟨x,rfl,at_,rfl⟩
    · cases ParseRun.same one
    · obtain ⟨⟨hit,q'⟩,call,two⟩ := ParseRun.bind_ok.1 one
      have kept := (test x _ (same ▸ call)).1
      dsimp only [uncurry] at two kept
      split at two
      · cases ParseRun.same two
      · obtain ⟨m,plus,three⟩ := ParseRun.bind_ok.1 two
        cases ParseRun.same three
        have inside := (List.getElem?_eq_some_iff.1 at_).1
        refine ⟨⟨sl,kept,?_⟩,by dsimp only; omega⟩
        have := ParseRun.plus plus
        dsimp only
        rw [this,count]; rfl
  · rintro ⟨it,q,n⟩ z ⟨sl,same,count⟩ step
    dsimp only at sl same count
    unfold core.iter.traits.iterator.Iterator.positionStep at step
    obtain ⟨⟨o,after⟩,take,one⟩ := ParseRun.bind_ok.1 step
    rcases ParseRun.take_ok take with ⟨rfl,_⟩ | ⟨x,rfl,at_,rfl⟩
    · cases ParseRun.same one; simp
    · obtain ⟨⟨hit,q'⟩,call,two⟩ := ParseRun.bind_ok.1 one
      have good := (test x _ (same ▸ call)).2
      dsimp only [uncurry] at two good
      split at two
      · cases ParseRun.same two
        rintro _ ⟨⟩
        exact ⟨x,by rw [count,← sl]; exact at_,good (by assumption)⟩
      · obtain ⟨m,plus,three⟩ := ParseRun.bind_ok.1 two
        cases ParseRun.same three

private theorem slice_eq (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact ⟨fun h => (Slice.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h),fun h => by rw [h]⟩

/-- A section that a search found by its name. -/
private theorem hit {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) {n f ty s} {i : Std.Usize} {j} (at_ : (alloc.vec.Vec.deref out.secs).val[i.val]? = some s) (named : s.name = n)
    (id : OutputSectionId.from_usize_unchecked i = ok j) : Found out out n f ty j := by
  have same : (alloc.vec.Vec.deref out.secs).val = out.secs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  rw [same] at at_
  have inside := (List.getElem?_eq_some_iff.1 at_).1
  exact .stay names (by rw [number (by omega) id]; exact at_) named

/-- A section of another class than the first one of its name. -/
theorem orphan {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) :
    Every (out.orphan_class n f t) fun r => Found out r.2 n f t r.1 := by
  unfold OutSecs.orphan_class
  refine Every.known rfl (Every.step fun ⟨o,_⟩ found => ?_)
  have found := position _ _ (fun s => s.name = n) (by
    rintro s
    unfold bald_layout_script_types.OutSecs.orphan_class.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionBool
      bald_layout_script_types.OutSecs.orphan_class.closure.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionBool.call_mut
    refine Every.known rfl (Every.known (slice_eq _ _) (Every.either (fun x => Every.step fun _ _ => Every.either (fun _ => Every.step fun _ _ => Every.value ⟨rfl,fun _ => ?_⟩) fun _ => Every.value ⟨rfl,by simp⟩)
      fun _ => Every.value ⟨rfl,by simp⟩))
    exact of_decide_eq_true x) _ _ found
  cases o with
  | none => exact unique names room _ _ _
  | some i =>
    refine Every.step fun j hj => Every.value ?_
    obtain ⟨s,at_,named⟩ := found i rfl
    exact hit names room at_ named hj

private theorem orphan_after {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) {n f t r} (added : out.bound_or_added n f t = ok r) (old : ¬r.1.2 = true) (g : Std.U64) (u : Std.U32) :
    Every (r.2.orphan_class n g u) fun q => Found out q.2 n g u q.1 := by
  rw [(bound_or names room _ _ _ _ added).2 (by simpa using old)]
  exact orphan names room n g u

/-- The section that the table of names gives. -/
private theorem primary {out : OutSecs} (names : Names out) {n f ty i} (run : out.primary_section n = ok (some i)) : Found out out n f ty i := by
  obtain ⟨s,at_,named⟩ := names n i (ParseRun.same run)
  exact .stay names at_ named

private theorem indexed {i : OutputSectionId} {j : Std.Usize} (h : i.index = ok j) : j.val = i.val := by
  unfold OutputSectionId.index at h
  simp only [lift,ok.injEq] at h
  rw [← h]; simp

private theorem retagged {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) {n f t r} (added : out.bound_or_added n f t = ok r) (old : ¬r.1.2 = true) {j : Std.Usize} (id : r.1.1.index = ok j) {w}
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) r.2.secs j = ok w) :
    Found out {r.2 with secs := w.2 {w.1 with sh_type := bald_elf_types.SHT_PROGBITS}} n f t r.1.1 := by
  obtain ⟨h,same⟩ := bound_or names room _ _ _ _ added
  obtain ⟨at_,put⟩ := written r.2.secs j write
  obtain ⟨_,here,_⟩ := h.here
  refine h.retype ?_ (indexed id) at_ (put _) ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
  rw [← congrArg (·.secs.val.length) (same (by simpa using old))]
  exact (List.getElem?_eq_some_iff.1 here).1

/-- An ordinary lookup, which can turn the type of a section into PROGBITS. -/
theorem ordinary {out : OutSecs} (names : Names out) (room : out.secs.val.length < 2^32) (default : Bool) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) (kind : Flat n t) :
    Every (out.get_or_add default n f t) fun r => Found out r.2 n f t r.1 := by
  unfold OutSecs.get_or_add
  refine Every.known kind (Every.step fun len _ => ?_)
  every_path
  all_goals first
    | exact (bound_or names room _ _ _ _ (by assumption)).1
    | exact retagged names room (by assumption) (by assumption) (by assumption) (by assumption)
    | exact orphan_after names room (by assumption) (by assumption) _ _
    | exact primary names (by assumption)

/-- `get_payload_sec` finds or adds a section with this name, and changes no other. -/
theorem payload {out : OutSecs} (mode : out.append_descriptions = false) (names : Names out) (room : out.secs.val.length < 2^32) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) (kind : Flat n t) :
    Every (out.get_payload_sec n f t) fun r => Found out r.2 n f t r.1 := by
  unfold OutSecs.get_payload_sec OutSecs.get_sec OutSecs.get_sec_for
  simp only [mode,Bool.false_eq_true,ite_false]
  refine Every.step fun o _ => Every.step fun b _ => Every.either (fun _ => ?_) fun _ => ordinary names room false n f t kind
  refine Every.known rfl (Every.step fun ⟨o,_⟩ found => ?_)
  have found := position _ _ (fun s => s.name = n) (by
    intro s
    unfold bald_layout_script_types.OutSecs.get_payload_sec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionBool
      bald_layout_script_types.OutSecs.get_payload_sec.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2OutputSectionBool.call_mut
    refine Every.known rfl (Every.known (slice_eq _ _) (Every.either (fun x => Every.step fun _ _ => Every.value ⟨rfl,fun _ => ?_⟩) fun _ => Every.value ⟨rfl,by simp⟩))
    exact of_decide_eq_true x) _ _ found
  cases o with
  | none => exact unique names room _ _ _
  | some i =>
    refine Every.step fun j hj => Every.value ?_
    obtain ⟨s,at_,named⟩ := found i rfl
    exact hit names room at_ named hj

/-- The same for an ordinary section. -/
theorem plain {out : OutSecs} (mode : out.append_descriptions = false) (names : Names out) (room : out.secs.val.length < 2^32) (n : Slice Std.U8) (f : Std.U64) (t : Std.U32) (kind : Flat n t) :
    Every (out.get_sec n f t) fun r => Found out r.2 n f t r.1 := by
  unfold OutSecs.get_sec OutSecs.get_sec_for
  simp only [mode,Bool.false_eq_true,ite_false]
  exact ordinary names room false n f t kind

/-- A table has its section: `after` differs from `before` only in section `k`, which has the name, the size and the alignment `align`, or a larger one
that it had before. A new section has the type and the flags that Bald asks for, and an old one loses no flag. -/
structure Table (before after : OutSecs) (n : Slice Std.U8) (f : Std.U64) (ty : Std.U32) (k : OutputSectionId) (size align : Std.U64) : Prop where
  mode : after.append_descriptions = before.append_descriptions
  names : Names after
  here : ∃ t, after.secs.val[k.val]? = some t ∧ t.name = n ∧ t.size = size ∧
    (before.secs.val.length ≤ k.val → t.align.val = max 1 align.val ∧ t.flags &&& 1031#u64 = f &&& 1031#u64 ∧ t.sh_type = ty) ∧
    (∀ s, before.secs.val[k.val]? = some s → t.align.val = max s.align.val align.val ∧ s.flags &&& t.flags = s.flags ∧ s.name = n)
  others : ∀ (j : Nat) s, j ≠ k.val → before.secs.val[j]? = some s → ∃ u, after.secs.val[j]? = some u ∧ Alike s u ∧ u.sh_type = s.sh_type
  grows : after.secs.val.length ≤ before.secs.val.length + 1
  /-- An old section gets no flag but those that Bald asks for. -/
  stays : ∀ s t, before.secs.val[k.val]? = some s → after.secs.val[k.val]? = some t →
    (t.flags = s.flags ∨ t.flags = s.flags ||| f) ∧ (t.sh_type = s.sh_type ∨ t.sh_type = bald_elf_types.SHT_PROGBITS)
  /-- No other section is new. -/
  sole : ∀ j, before.secs.val.length ≤ j → j < after.secs.val.length → j = k.val

/-- Writing the size into the section that was found. -/
theorem Found.table {before mid : OutSecs} {n f ty k} (h : Found before mid n f ty k) {old new : OutputSection} (at_ : mid.secs.val[k.val]? = some old) (named : new.name = old.name)
    {align : Std.U64} (aligned : new.align = core.cmp.impls.OrdU64.max old.align align) (rights : new.flags = old.flags ∨ new.flags = old.flags ||| f) (kind : new.sh_type = old.sh_type ∨ new.sh_type = bald_elf_types.SHT_PROGBITS ∧ ty = bald_elf_types.SHT_PROGBITS) {v : alloc.vec.Vec OutputSection} (now : v.val = mid.secs.val.set k.val new) :
    Table before {mid with secs := v} n f ty k new.size align := by
  have inside := (List.getElem?_eq_some_iff.1 at_).1
  obtain ⟨t,x,name_,fresh⟩ := h.here
  obtain rfl : t = old := Option.some.inj (x.symm.trans at_)
  have max_ : new.align.val = max t.align.val align.val := by
    rw [aligned]; simp
  refine ⟨h.mode,fun m j b => ?_,⟨new,by show v.val[k.val]? = _; rw [now]; exact List.getElem?_set_self inside,named.trans name_,rfl,fun out => ?_,fun s y => ?_⟩,fun j s ne y => ?_,?_,fun s u y z => ?_,fun j a b => h.sole j a (by have b : j < v.val.length := b; rwa [now,List.length_set] at b)⟩
  · obtain ⟨s,y,z⟩ := h.names m j b
    show ∃ s, v.val[j.val]? = _ ∧ _
    rw [now]
    by_cases e : k.val = j.val
    · rw [← e,at_] at y
      obtain rfl := Option.some.inj y
      exact ⟨new,by rw [← e]; exact List.getElem?_set_self inside,named.trans z⟩
    · exact ⟨s,by rw [List.getElem?_set_ne e]; exact y,z⟩
  · obtain ⟨_,one,right,type_⟩ := fresh out
    refine ⟨by rw [max_,one]; rfl,?_,kind.elim (·.trans type_) fun e => e.1.trans e.2.symm⟩
    rcases rights with e | e
    · rw [e,right]
    · rw [e]
      apply UScalar.eq_of_val_eq
      have right : t.flags.bv &&& 1031#64 = f.bv &&& 1031#64 := congrArg UScalar.bv right
      show ((t.flags.bv ||| f.bv) &&& 1031#64).toNat = (f.bv &&& 1031#64).toNat
      congr 1; ext i h
      have := congrArg (·[i]) right
      simp only [BitVec.getElem_and,BitVec.getElem_or] at this ⊢
      revert this; cases t.flags.bv[i] <;> cases f.bv[i] <;> cases (1031#64)[i] <;> simp
  · obtain ⟨u,z,_,a,named_,same⟩ := h.kept _ s y
    obtain rfl : u = t := Option.some.inj (z.symm.trans at_)
    refine ⟨by rw [max_,a],?_,named_.symm.trans name_⟩
    rw [← same]
    apply UScalar.eq_of_val_eq
    rcases rights with e | e <;> rw [e]
    · show (u.flags.bv &&& u.flags.bv).toNat = u.flags.bv.toNat
      rw [BitVec.and_self]
    · show (u.flags.bv &&& (u.flags.bv ||| f.bv)).toNat = u.flags.bv.toNat
      congr 1; ext i; simp +contextual
  · obtain ⟨u,z,w⟩ := h.kept j s y
    exact ⟨u,by show v.val[j]? = _; rw [now,List.getElem?_set_ne (Ne.symm ne)]; exact z,w,(h.types j s u y z).resolve_right fun e => ne e.1⟩
  · show v.val.length ≤ _
    rw [now,List.length_set]; exact h.grows
  · have z : v.val[k.val]? = _ := z
    rw [now,List.getElem?_set_self inside] at z
    obtain rfl := Option.some.inj z
    obtain ⟨w,at',_,_,_,same⟩ := h.kept _ s y
    obtain rfl : w = t := Option.some.inj (at'.symm.trans at_)
    rw [← same]
    refine ⟨rights,?_⟩
    rcases kind with e | e
    · rw [e]; exact (h.types _ s w y at_).imp_right And.right
    · exact .inr e.1

#print axioms payload
end PayloadSections
