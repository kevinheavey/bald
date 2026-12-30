import WasmGcRoots
import ParseRun
import PartialLoop
import WasmLinkMeaning

/-! The names of data that Bald defines itself (`bald_wasm_gc_roots::made`). Each is one that the claim lets the linker define. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_roots ParseRun
namespace WasmMade
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem next_zip {α β : Type} {l : Slice α} {b : Slice β} {k : Nat} {o z'}
    (run : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter α)
      (core.iter.traits.iterator.IteratorSliceIter β) ⟨⟨l,k⟩,⟨b,k⟩⟩ = ok (o,z')) :
    (∃ x y, l.val[k]? = some x ∧ b.val[k]? = some y ∧ o = some (x,y) ∧ z' = ⟨⟨l,k+1⟩,⟨b,k+1⟩⟩) ∨ (l.val.length ≤ k ∨ b.val.length ≤ k) ∧ o = none := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at run
  obtain ⟨⟨oa,a'⟩,first,run⟩ := bind_ok.mp run
  obtain ⟨sl,none_,some_⟩ := PartialLoop.next_element _ first
  cases oa with
  | none => cases same run; exact .inr ⟨.inl (none_ rfl).1,rfl⟩
  | some x =>
    obtain ⟨at_,step_⟩ := some_ x rfl
    obtain ⟨⟨ob,b'⟩,second,run⟩ := bind_ok.mp run
    obtain ⟨sl2,none2,some2⟩ := PartialLoop.next_element _ second
    cases ob with
    | none => cases same run; exact .inr ⟨.inr (none2 rfl).1,rfl⟩
    | some y =>
      obtain ⟨at2,step2⟩ := some2 y rfl
      cases same run
      refine .inl ⟨x,y,at_,at2,rfl,?_⟩
      obtain ⟨s1,i1⟩ := a'
      obtain ⟨s2,i2⟩ := b'
      simp only at sl sl2 step_ step2
      rw [sl,sl2,step_,step2]

abbrev digit (b : Nat) : Prop := 48 ≤ b ∧ b ≤ 57
/-- A letter, a digit or an underscore. -/
abbrev word (b : Nat) : Prop := digit b ∨ 65 ≤ b ∧ b ≤ 90 ∨ 97 ≤ b ∧ b ≤ 122 ∨ b = 95

/-- C code can write this name. -/
def Named (z : Str) : Prop := (∃ b, z.val.head? = some b ∧ ¬digit b.val) ∧ ∀ b ∈ z.val, word b.val

theorem identifier_exact {z : Str} {b} (run : made.identifier z = ok b) : b = true ↔ Named z := by
  unfold made.identifier at run
  obtain ⟨text,same_,open_⟩ := bind_ok.mp run
  rw [← same same_] at open_
  obtain ⟨e,empty_,run⟩ := bind_ok.mp open_
  have empty_ : e = true ↔ z.val = [] := by rw [← same empty_]; simp
  rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
  · cases same run
    refine ⟨nofun,fun ⟨⟨b,h,_⟩,_⟩ => ?_⟩
    rw [empty_.mp y] at h; cases h
  · obtain ⟨x,first,run⟩ := bind_ok.mp run
    obtain ⟨d,dig,run⟩ := bind_ok.mp run
    have head_ : z.val.head? = some x := by
      have := first
      simp only [Slice.index_usize] at this
      split at this
      · simp at this
      · rename_i seen; cases same this; rw [List.head?_eq_getElem?]; exact seen
    have dig : d = true ↔ digit x.val := by
      rw [← same dig]; exact decide_eq_true_iff
    rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
    · cases same run
      refine ⟨nofun,fun ⟨⟨b,h,no⟩,_⟩ => ?_⟩
      rw [head_] at h; cases h
      exact absurd (dig.mp y) no
    · obtain ⟨it,into_,run⟩ := bind_ok.mp run
      have : it = ⟨z,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
      subst this
      have rest : b = true ↔ ∀ b ∈ z.val, word b.val := by
        unfold made.identifier_loop at run
        refine PartialLoop.returns (inv := fun x => x.slice = z ∧ ∀ b ∈ z.val.take x.i, word b.val)
          (post := fun r => r = true ↔ ∀ b ∈ z.val, word b.val) ?_ ⟨rfl,by simp⟩ run
        rintro it r ⟨rfl,all⟩ one
        unfold made.identifier_loop.body at one
        obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
        obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
        simp only at slice_ none_ some_
        cases o with
        | none =>
          cases same one
          rw [List.take_of_length_le (none_ rfl).1] at all
          exact ⟨fun _ => all,fun _ => rfl⟩
        | some c =>
          obtain ⟨at_,step_⟩ := some_ c rfl
          have more : word c.val → ∀ b ∈ it.slice.val.take it'.i, word b.val := by
            intro w b m
            rw [step_,List.take_add_one,at_] at m
            rcases List.mem_append.mp m with m | m
            · exact all b m
            · simp at m; rw [m]; exact w
          obtain ⟨a,alnum,one⟩ := bind_ok.mp one
          have alnum := same alnum
          rcases tested one with ⟨y,one⟩ | ⟨n,one⟩
          · cases same one
            refine ⟨slice_,more ?_⟩
            rw [y] at alnum
            have := of_decide_eq_true alnum
            unfold word digit; omega
          · have not_ : ¬(48 ≤ c.val ∧ c.val ≤ 57 ∨ 65 ≤ c.val ∧ c.val ≤ 90 ∨ 97 ≤ c.val ∧ c.val ≤ 122) := by
              intro h; exact n (by rw [← alnum]; exact decide_eq_true h)
            rcases tested one with ⟨other,one⟩ | ⟨line,one⟩
            · cases same one
              refine ⟨nofun,fun h => ?_⟩
              have w := h c (List.mem_of_getElem? at_)
              have : c.val ≠ 95 := fun e => (by simpa using other : c ≠ 95#u8) (UScalar.eq_of_val_eq e)
              unfold word digit at w; omega
            · cases same one
              have : c = 95#u8 := UScalar.eq_of_val_eq (by simpa using line)
              refine ⟨slice_,more ?_⟩
              rw [this]; unfold word; simp
      rw [rest]
      exact ⟨fun h => ⟨⟨x,head_,fun d' => n (dig.mpr d')⟩,h⟩,fun h => h.2⟩

/-- The object bounds a section of this name. -/
def Bounds (o : bald_wasm_object.object.Object) (z : Str) : Prop :=
  ∃ (i : Nat) (c : bald_wasm_object.object.Chunk), o.data_names.val[i]? = some z ∧ o.data.val[i]? = some c ∧ c.tls = false ∧ Named z

theorem push_mem {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases same h; simp
  · exact absurd h (by simp)

theorem object_exact {o : bald_wasm_object.object.Object} {out out' : alloc.vec.Vec Str}
    (run : made.bounded_loop0_loop0 ⟨⟨alloc.vec.Vec.deref o.data_names,0⟩,⟨alloc.vec.Vec.deref o.data,0⟩⟩ out = ok out') (z : Str) :
    z ∈ out'.val ↔ z ∈ out.val ∨ Bounds o z := by
  unfold made.bounded_loop0_loop0 at run
  have names_ : (alloc.vec.Vec.deref o.data_names).val = o.data_names.val := by simp [alloc.vec.Vec.deref]
  have data_ : (alloc.vec.Vec.deref o.data).val = o.data.val := by simp [alloc.vec.Vec.deref]
  refine PartialLoop.returns (inv := fun x => ∃ k, x.1 = ⟨⟨alloc.vec.Vec.deref o.data_names,k⟩,⟨alloc.vec.Vec.deref o.data,k⟩⟩ ∧
      (z ∈ x.2.val ↔ z ∈ out.val ∨ ∃ i < k, ∃ c, o.data_names.val[i]? = some z ∧ o.data.val[i]? = some c ∧ c.tls = false ∧ Named z))
    (post := fun v => z ∈ v.val ↔ z ∈ out.val ∨ Bounds o z) ?_ ⟨0,rfl,by simp⟩ run
  rintro ⟨it,v⟩ r ⟨k,rfl,all⟩ one
  simp only at all one
  unfold made.bounded_loop0_loop0.body at one
  obtain ⟨⟨q,it'⟩,next,one⟩ := bind_ok.mp one
  have more : (∃ i < k+1, ∃ c, o.data_names.val[i]? = some z ∧ o.data.val[i]? = some c ∧ c.tls = false ∧ Named z) ↔
      (∃ i < k, ∃ c, o.data_names.val[i]? = some z ∧ o.data.val[i]? = some c ∧ c.tls = false ∧ Named z) ∨
        ∃ c, o.data_names.val[k]? = some z ∧ o.data.val[k]? = some c ∧ c.tls = false ∧ Named z := by
    constructor
    · rintro ⟨i,lt,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
      · exact .inl ⟨i,l,h⟩
      · exact .inr h
    · rintro (⟨i,lt,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨k,by omega,h⟩
  rcases next_zip next with ⟨x,c,hx,hc,rfl,rfl⟩ | ⟨full,rfl⟩
  · rw [names_] at hx
    rw [data_] at hc
    rcases tested one with ⟨tls,one⟩ | ⟨tls,one⟩
    · cases same one
      refine ⟨k+1,rfl,?_⟩
      rw [all,more]
      refine or_congr Iff.rfl ⟨.inl,fun h => h.resolve_right ?_⟩
      rintro ⟨d,_,hd,t,_⟩; rw [hc] at hd; cases hd; rw [tls] at t; cases t
    · obtain ⟨b,test,one⟩ := bind_ok.mp one
      rcases tested one with ⟨yes,one⟩ | ⟨no,one⟩
      · obtain ⟨v',push,one⟩ := bind_ok.mp one
        cases same one
        refine ⟨k+1,rfl,?_⟩
        simp only [push_mem push,List.mem_append,List.mem_singleton]
        rw [all,more,or_assoc]
        refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩)
        · rintro rfl; exact ⟨c,hx,hc,by simpa using tls,(identifier_exact test).mp yes⟩
        · rintro ⟨_,h,_⟩; rw [hx] at h; exact (Option.some.inj h).symm
      · cases same one
        refine ⟨k+1,rfl,?_⟩
        rw [all,more]
        refine or_congr Iff.rfl ⟨.inl,fun h => h.resolve_right ?_⟩
        rintro ⟨_,h,_,_,named⟩
        rw [hx] at h; cases h
        exact no ((identifier_exact test).mpr named)
  · cases same one
    refine all.trans ?_
    refine or_congr Iff.rfl ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,c,a,b,h⟩ => ⟨i,?_,c,a,b,h⟩⟩
    have la := (List.getElem?_eq_some_iff.mp a).1
    have lb := (List.getElem?_eq_some_iff.mp b).1
    rw [names_,data_] at full
    omega

/-- **The sections whose bounds get names** are those of active objects with the name of an identifier, except thread-local ones. -/
theorem bounded_exact {os : Slice bald_wasm_object.object.Object} {active : Slice Bool} {out} (run : made.bounded os active = ok out) (z : Str) :
    z ∈ out.val ↔ ∃ (p : Nat) (o : bald_wasm_object.object.Object), os.val[p]? = some o ∧ active.val[p]? = some true ∧ Bounds o z := by
  unfold made.bounded at run
  obtain ⟨i,e,run⟩ := bind_ok.mp run
  cases same e
  obtain ⟨it,zip_,run⟩ := bind_ok.mp run
  have : it = ⟨⟨os,0⟩,⟨active,0⟩⟩ := by
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at zip_
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using zip_
  subst this
  unfold made.bounded_loop0 at run
  refine PartialLoop.returns (inv := fun x => ∃ k, x.1 = ⟨⟨os,k⟩,⟨active,k⟩⟩ ∧ (z ∈ x.2.val ↔ ∃ p < k, ∃ o, os.val[p]? = some o ∧ active.val[p]? = some true ∧ Bounds o z))
    (post := fun v => z ∈ v.val ↔ ∃ (p : Nat) (o : bald_wasm_object.object.Object), os.val[p]? = some o ∧ active.val[p]? = some true ∧ Bounds o z) ?_ ⟨0,rfl,by simp⟩ run
  rintro ⟨it,v⟩ r ⟨k,rfl,all⟩ one
  simp only at all one
  unfold made.bounded_loop0.body at one
  obtain ⟨⟨q,it'⟩,next,one⟩ := bind_ok.mp one
  have more : (∃ p < k+1, ∃ o, os.val[p]? = some o ∧ active.val[p]? = some true ∧ Bounds o z) ↔
      (∃ p < k, ∃ o, os.val[p]? = some o ∧ active.val[p]? = some true ∧ Bounds o z) ∨ ∃ o, os.val[k]? = some o ∧ active.val[k]? = some true ∧ Bounds o z := by
    constructor
    · rintro ⟨i,lt,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
      · exact .inl ⟨i,l,h⟩
      · exact .inr h
    · rintro (⟨i,lt,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨k,by omega,h⟩
  rcases next_zip next with ⟨o,b,ho,hb,rfl,rfl⟩ | ⟨full,rfl⟩
  · rcases tested one with ⟨on,one⟩ | ⟨off,one⟩
    · obtain ⟨i,e,one⟩ := bind_ok.mp one
      cases same e
      obtain ⟨it,zip_,one⟩ := bind_ok.mp one
      have : it = ⟨⟨alloc.vec.Vec.deref o.data_names,0⟩,⟨alloc.vec.Vec.deref o.data,0⟩⟩ := by
        unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at zip_
        simpa [core.iter.traits.collect.IntoIteratorSharedVec,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,eq_comm] using zip_
      subst this
      obtain ⟨v',inner,one⟩ := bind_ok.mp one
      cases same one
      refine ⟨k+1,rfl,?_⟩
      simp only
      rw [object_exact inner z,all,more]
      refine or_congr Iff.rfl ⟨fun h => ⟨o,ho,by rw [hb,on],h⟩,?_⟩
      rintro ⟨o',h,_,b⟩; rw [ho] at h; cases h; exact b
    · cases same one
      refine ⟨k+1,rfl,?_⟩
      rw [all,more]
      refine ⟨.inl,fun h => h.resolve_right ?_⟩
      rintro ⟨_,_,h,_⟩; rw [hb] at h; exact off (Option.some.inj h)
  · cases same one
    refine all.trans ?_
    refine ⟨fun ⟨p,_,h⟩ => ⟨p,h⟩,fun ⟨p,o,a,b,h⟩ => ⟨p,?_,o,a,b,h⟩⟩
    have la := (List.getElem?_eq_some_iff.mp a).1
    have lb := (List.getElem?_eq_some_iff.mp b).1
    omega

/-- The name of a symbol, as Lean's text. -/
def called (s : bald_wasm_options.LinkerSymbol) : String := match s with
  | .HeapBase => "__heap_base" | .HeapEnd => "__heap_end" | .DataEnd => "__data_end" | .GlobalBase => "__global_base"
  | .StackLow => "__stack_low" | .StackHigh => "__stack_high" | .DsoHandle => "__dso_handle" | .FirstPageEnd => "__wasm_first_page_end"
  | .RodataStart => "__rodata_start" | .RodataEnd => "__rodata_end"

theorem text_is (s : String) (h) : (toStr s h).val.map (·.val) = s.toByteArray.toList.map UInt8.toNat := by
  unfold toStr
  rw [Slice.from_val,List.map_map]
  exact List.map_congr_left fun x _ => rfl

theorem called_right (s : bald_wasm_options.LinkerSymbol) :
    ∃ z, bald_wasm_options.LinkerSymbol.name s = ok z ∧ z.val.map (·.val) = (called s).toByteArray.toList.map UInt8.toNat := by
  cases s <;> exact ⟨_,rfl,text_is ..⟩

open WasmLink.Meaning in
/-- **Bald defines just the fixed names that the claim has for this kind of output,** apart from the flag that threads use. -/
theorem defines_exact (o : Options) (s : bald_wasm_options.LinkerSymbol) {b}
    (run : made.defines s o.movable (o.output matches .library) = ok b) : b = o.madeData.contains (called s) := by
  obtain ⟨output,_⟩ := o
  cases output <;> cases s <;> refine (same run).symm.trans ?_ <;> simp only [Options.madeData,Options.movable] <;> rfl

/-! ## The claim's rule -/
section
open WasmLink WasmLink.Meaning

theorem starts_append (p x : String) : (p ++ x).startsWith p = true := by
  rw [String.startsWith_string_iff]; simp

theorem drop_append (p x : String) (n : Nat) (h : p.toList.length = n) : ((p ++ x).drop n).toString = x := by
  apply String.ext
  simp [← h]

theorem apart (p x : String) (none_ : ∀ n ∈ sharedNames, ¬p.toList <+: n.toList) : sharedNames.contains (p ++ x) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact none_ _ (List.contains_iff_mem.mp h) (by simp)

theorem stop_start (x : String) : ("__stop_" ++ x).startsWith "__start_" = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [String.startsWith_string_iff] at h
  obtain ⟨t,e⟩ := h
  simp at e

/-- **The linker may define the bounds of a section that the link has,** in every kind of output. -/
theorem bounds_made {l : Link} {x : String} (there : l.section_ x ≠ []) :
    l.makes .data ("__start_" ++ x) = true ∧ l.makes .data ("__stop_" ++ x) = true := by
  have a : boundOf ("__start_" ++ x) = x := by
    unfold boundOf; rw [ite_eq_left (starts_append ..)]; exact drop_append _ _ _ (by decide)
  have b : boundOf ("__stop_" ++ x) = x := by
    unfold boundOf; rw [ite_eq_right (by rw [stop_start]; simp)]; exact drop_append _ _ _ (by decide)
  constructor
  · simp [Link.makes,isMade,starts_append,a,there]
    exact .inr (by simpa using apart "__start_" x (by decide))
  · simp [Link.makes,isMade,starts_append,b,there]
    exact .inr (by simpa using apart "__stop_" x (by decide))

/-- So are the fixed names, which the claim lists for each kind of output. -/
theorem fixed_made {l : Link} {n : String} (listed : l.options.madeData.contains n = true) (own : sharedNames.contains n = false) :
    l.makes .data n = true := by
  simp only [Link.makes,isMade,listed,own]; simp

/-- **Every bound that Bald names is one that the linker may define** (`Selected.Fits.rest`). `reads` is for the reader of objects: a data segment has the
name that it has in its file, and a file of the link keeps a segment of that name. -/
theorem bounds_right {os : Aeneas.Std.Slice bald_wasm_object.object.Object} {active : Aeneas.Std.Slice Bool} {out} (run : made.bounded os active = Aeneas.Std.Result.ok out)
    {l : Link} (reads : ∀ (p i : Nat) (o : bald_wasm_object.object.Object) (c : bald_wasm_object.object.Chunk) z, os.val[p]? = some o → active.val[p]? = some true →
      o.data_names.val[i]? = some z → o.data.val[i]? = some c → c.tls = false → ∃ x : String, z.val.map (·.val) = x.toByteArray.toList.map UInt8.toNat ∧ l.section_ x ≠ [])
    {z : Str} (m : z ∈ out.val) : ∃ x : String, z.val.map (·.val) = x.toByteArray.toList.map UInt8.toNat ∧
      l.makes .data ("__start_" ++ x) = true ∧ l.makes .data ("__stop_" ++ x) = true := by
  obtain ⟨p,o,a,b,i,c,hn,hc,t,_⟩ := (bounded_exact run z).mp m
  obtain ⟨x,e,there⟩ := reads p i o c z a b hn hc t
  exact ⟨x,e,bounds_made there⟩

/-! An example of both: a program with a segment in the section `x`. -/

def segment_link : Link := {(default : Link) with files := #[{(default : WasmLink.ObjectFile) with segments := #[⟨"x",0,0⟩]}], listed := [0]}

/-- The program may name the start of its heap. -/
theorem heap_named : segment_link.makes .data "__heap_base" = true := fixed_made (by decide +kernel) (by decide +kernel)

/-- And the bounds of its section, whatever else its object has. -/
theorem section_named {o : bald_wasm_object.object.Object} {c : bald_wasm_object.object.Chunk} {out}
    (run : made.bounded (.from [{o with data_names := .from [toStr "x"] (by simp; scalar_tac), data := .from [c] (by simp; scalar_tac)}] (by simp; scalar_tac))
      (.from [true] (by simp; scalar_tac)) = Aeneas.Std.Result.ok out)
    {z : Str} (m : z ∈ out.val) : ∃ x : String, z.val.map (·.val) = x.toByteArray.toList.map UInt8.toNat ∧
      segment_link.makes .data ("__start_" ++ x) = true ∧ segment_link.makes .data ("__stop_" ++ x) = true := by
  refine bounds_right run (fun p i o' c' z hp _ hn _ _ => ⟨"x",?_,by simp [Link.section_,segment_link,Link.keeps,show (default : WasmLink.ObjectFile).comdats = [] from rfl]⟩) m
  match p with
  | 0 =>
    simp at hp
    subst hp
    match i with
    | 0 => simp at hn; subst hn; decide +kernel
    | _+1 => simp at hn
  | _+1 => simp at hp
end

#print axioms identifier_exact
#print axioms bounded_exact
#print axioms called_right
#print axioms defines_exact
#print axioms bounds_right
#print axioms section_named
#print axioms fixed_made
#print axioms heap_named
end WasmMade
