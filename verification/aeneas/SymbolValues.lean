import LayoutAssignSymbols
import LoopRun

/-! The value of a symbol that an input section defines: the address of its
section, or of the merged entry that holds it. -/
open Aeneas Aeneas.Std Result
set_option linter.concreteInstances false
set_option maxRecDepth 4096
namespace SymbolValues
open bald_layout_assign_symbols bald_layout_assign_symbols.bald_layout_merge_types
open bald_layout_assign_symbols.bald_input_types bald_layout_assign_symbols.bald_layout_placement
abbrev Sym := bald_layout_assign_symbols.bald_elf_abi.Sym

/-! ## The entry that holds a value -/

/-- The value lies past the start of this fragment, and before the start of every later one. -/
def Last (frags : List MergeFrag) (v : Nat) (k : Nat) (f : MergeFrag) : Prop :=
  frags[k]? = some f ∧ f.in_off.val ≤ v ∧ ∀ (j : Nat) h, k < j → frags[j]? = some h → v < h.in_off.val

theorem Last.unique {frags v k f j g} (x : Last frags v k f) (y : Last frags v j g) : k = j ∧ f = g := by
  have : k = j := by
    rcases Nat.lt_trichotomy k j with h|h|h
    · have := x.2.2 j g h y.1; have := y.2.1; omega
    · exact h
    · have := y.2.2 k f h x.1; have := x.2.1; omega
  subst this
  exact ⟨rfl,Option.some.inj (x.1.symm.trans y.1)⟩

theorem wide (x : Std.U32) : (UScalar.cast .U64 x : Std.U64).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; simp at this ⊢; omega)

theorem size (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

-- Without overflow checks, subtraction wraps in the translation.
set_option linter.unusedSimpArgs false in
theorem last_exact (frags : Slice MergeFrag) (v : Std.U64) : ∃ r, last_fragment frags v = ok r ∧
    ∀ k f, Last frags.val v.val k f → ∃ d : Std.U64, r = some (f,d) ∧ f.in_off.val + d.val = v.val := by
  unfold last_fragment last_fragment_loop
  refine LoopRun.run _ frags.val.length
    (fun n (left : Std.Usize) => n + left.val = frags.val.length ∧
      ∀ (j : Nat) h, left.val ≤ j → frags.val[j]? = some h → v.val < h.in_off.val) _ ?_ 0 _
    ⟨by simp,fun j h le at_ => by have := (List.getElem?_eq_some_iff.mp at_).1; simp at le; omega⟩
  rintro n left ⟨count,above⟩
  unfold last_fragment_loop.body
  by_cases more : left > 0#usize
  swap
  · refine .inr ⟨none,by simp only [more,ite_false],fun k f h => ?_⟩
    have := above k f (by scalar_tac) h.1
    have := h.2.1
    omega
  have pos : 1 ≤ left.val := by scalar_tac
  obtain ⟨left',s1,s2,s3⟩ := Straight.minusSize left 1#usize pos
  have s3 : left'.val + 1 = left.val := by have : (1#usize).val = 1 := rfl; omega
  obtain ⟨g,at_⟩ : ∃ g, frags.val[left'.val]? = some g := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  simp only [more,ite_true,s1,s2,LoopRun.peek at_,lift,bind_ok]
  by_cases low : (UScalar.cast .U64 g.in_off : Std.U64) ≤ v
  · have low' : g.in_off.val ≤ v.val := by have := wide g.in_off; scalar_tac
    obtain ⟨d,d1,d2,d3⟩ := Straight.minus64 v (UScalar.cast .U64 g.in_off) (by rw [wide]; exact low')
    refine .inr ⟨some (g,d),by simp only [low,ite_true,d1,d2,bind_ok],fun k f h => ?_⟩
    obtain ⟨-,rfl⟩ := h.unique ⟨at_,low',fun j h lt f => above j h (by omega) f⟩
    exact ⟨d,rfl,by rw [d3,wide]; omega⟩
  · refine .inl ⟨left',by simp only [low,ite_false],by omega,by omega,fun j h le f => ?_⟩
    by_cases e : j = left'.val
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      have := wide g.in_off
      scalar_tac
    · exact above j h (by omega) f

/-! ## Symbols -/

theorem number (n : Std.U16) : (n = bald_elf_abi.SHN_ABS) ↔ n.val = 0xfff1 := by
  rw [bald_elf_abi.SHN_ABS,UScalar.eq_equiv]; rfl

variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- An absolute symbol keeps its value. -/
theorem absolute (obj : ObjectFile) (id : InputSymbolId) (placed : Option (SectionId × Placement)) (outs : Slice OutputSection)
    (merge : Slice FragMap) (del : Deletions) {sym : Sym} (row : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val = 0xfff1) : section_sym_value obj id placed outs merge del = ok (.Ok sym.st_value) := by
  have row : obj.symbols.val[(UScalar.cast .Usize id.sym : Std.Usize).val]? = some sym := by rw [size]; exact row
  simp only [section_sym_value,SymbolId.index,bind_ok,LoopRun.peek row,bald_elf_abi.Sym.is_abs,(number _).mpr abs,decide_true,ite_true]

-- Without overflow checks the translation has no debug assertions.
set_option linter.unusedSimpArgs false in
/-- A symbol in a section that is copied as a whole lies as far into the
output section as its section does, and then as far as its value says. -/
theorem placed (obj : ObjectFile) (id : InputSymbolId) (sec : SectionId) (p : Placement) (outs : Slice OutputSection)
    (merge : Slice FragMap) (del : Deletions) {sym : Sym} (row : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 0xfff1) (elf64 : obj.elf32 = false) (still : del.moves_symbols = ok false)
    {o : OutputSectionId} (output : p.out_sec.output_section = ok (some o)) {s : OutputSection}
    (there : outs.val[o.val]? = some s) : ∃ v, section_sym_value obj id (some (sec,p)) outs merge del = ok (.Ok v) ∧
      v.val = (s.addr.val + p.offset.val + sym.st_value.val) % 2^64 := by
  have row : obj.symbols.val[(UScalar.cast .Usize id.sym : Std.Usize).val]? = some sym := by rw [size]; exact row
  have live : 2 < UScalar.val (ty := .U32) p.out_sec ∧ o = ~~~(p.out_sec : Std.U32) := by
    unfold PlacementTarget.output_section PlacementTarget.MERGE at output
    dsimp only at output
    split at output
    · rename_i more
      simp only [lift,bind_ok,OutputSectionId.from_u32,Result.ok.injEq,Option.some.injEq] at output
      exact ⟨by scalar_tac,output.symm⟩
    · simp at output
  obtain ⟨live,rfl⟩ := live
  have away (t : Std.U32) (h : t.val ≤ 2) : ¬((p.out_sec : Std.U32) = t) := fun e => by rw [e] at live; omega
  have there : outs.val[(UScalar.cast .Usize (~~~(p.out_sec : Std.U32)) : Std.Usize).val]? = some s := by rw [size]; exact there
  have fits : (UScalar.cast .Usize sec : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
    have := size sec
    have := size core.num.U32.MAX
    have := (sec : Std.U32).hBounds
    have : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
    scalar_tac
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add s.addr p.offset) sym.st_value,?_,?_⟩
  · simp only [section_sym_value,uncurry_apply_pair,SymbolId.index,bind_ok,LoopRun.peek row,bald_elf_abi.Sym.is_abs,(number _).not.mpr abs,
      decide_false,Bool.false_eq_true,ite_false,SectionId.index,PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
      MERGE_SEC,DROPPED,EH_FRAME_SEC,PlacementTarget.MERGE,PlacementTarget.DROPPED,PlacementTarget.EH_FRAME,
      away 2#u32 (by decide),away 1#u32 (by decide),away 0#u32 (by decide),PlacementTarget.output_index,output,
      core.option.Option.is_some,Option.isSome_some,massert,ite_true,lift,LoopRun.peek there,SectionId.from_usize_unchecked,fits,
      InputSectionId.new,core.convert.IntoFrom.into,InputOffset.Insts.CoreConvertFromU64.from,
      Deletions.remap_symbol,still,RelaxedOffset.get,elf64]
  · simp [core.num.U64.wrapping_add,U64.size,U64.numBits]

/-- What the fragment table of a merged section answers. The table can be
filled in later, and the last function reads an index of it. -/
structure Table (m : FragMap) (frags : Slice MergeFrag) : Prop where
  all : m.fragments = ok frags
  count : m.fragment_count = ok (Slice.len frags)
  first : m.first_fragment = ok frags.val[0]?
  find : ∀ (v : Std.U64) k f, Last frags.val v.val k f → v.val < f.in_off.val + f.len.val ∨
      (v.val = f.in_off.val + f.len.val ∧ k + 1 = frags.val.length) →
    ∃ r : Std.U64, m.map_offset v = ok (.Ok r) ∧ r.val = f.out_off.val + (v.val - f.in_off.val)

-- Without overflow checks, arithmetic wraps in the translation.
set_option linter.unusedSimpArgs false in
/-- A symbol in a merged section lies in the entry that holds it, wherever
that entry's bytes are. A label at the end of the section follows the last entry. -/
theorem merged (obj : ObjectFile) (id : InputSymbolId) (sec : SectionId) (p : Placement) (outs : Slice OutputSection)
    (merge : Slice FragMap) (del : Deletions) {sym : Sym} (row : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 0xfff1) {n : MergeMapId} (kind : p.out_sec.val = 2) (named : n.val = p.offset.val)
    {m : FragMap} (map : merge.val[n.val]? = some m) {s : OutputSection} (there : outs.val[m.outsec.val]? = some s)
    {frags : Slice MergeFrag} (table : Table m frags) (sorted : frags.val.Pairwise fun a b => a.in_off.val < b.in_off.val)
    {k : Nat} {f : MergeFrag} (last : Last frags.val sym.st_value.val k f)
    (within : sym.st_value.val < f.in_off.val + f.len.val ∨
      (sym.st_value.val = f.in_off.val + f.len.val ∧ k + 1 = frags.val.length))
    (real : sec.val < obj.sections.val.length) (room : s.addr.val + f.out_off.val + f.len.val < 2^64) :
    ∃ v, section_sym_value obj id (some (sec,p)) outs merge del = ok (.Ok v) ∧
      ∀ start, f.in_off.val ≤ start → start ≤ sym.st_value.val →
        v.val = s.addr.val + (f.out_off.val + (start - f.in_off.val)) + (sym.st_value.val - start) := by
  have row : obj.symbols.val[(UScalar.cast .Usize id.sym : Std.Usize).val]? = some sym := by rw [size]; exact row
  have there : outs.val[(UScalar.cast .Usize m.outsec : Std.Usize).val]? = some s := by rw [size]; exact there
  have map : merge.val[(UScalar.cast .Usize n : Std.Usize).val]? = some m := by rw [size]; exact map
  obtain ⟨header,sect⟩ : ∃ h, obj.sections.val[(UScalar.cast .Usize sec : Std.Usize).val]? = some h :=
    ⟨_,List.getElem?_eq_getElem (by rw [size]; exact real)⟩
  have away : (p.out_sec : Std.U32) = 2#u32 := UScalar.eq_of_val_eq kind
  have limit : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
  have merge_ : p.merge_map = ok n := by
    have small := (n : Std.U32).hBounds
    have big : (UScalar.cast .Usize p.offset : Std.Usize).val = p.offset.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have a : p.offset ≤ (UScalar.cast .U64 core.num.U32.MAX : Std.U64) := by
      have := wide core.num.U32.MAX; scalar_tac
    have b : (UScalar.cast .Usize p.offset : Std.Usize) ≤ UScalar.cast .Usize core.num.U32.MAX := by
      have := size core.num.U32.MAX; scalar_tac
    have c : (UScalar.cast .U32 (UScalar.cast .Usize p.offset : Std.Usize) : Std.U32) = n := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq,big,← named]
      exact Nat.mod_eq_of_lt (n : Std.U32).hBounds
    simp only [Placement.merge_map,PlacementTarget.MERGE,away,massert,ite_true,bind_ok,lift,a,b,
      MergeMapId.from_usize_unchecked,c]
  obtain ⟨policy,produced⟩ : ∃ x, bald_performance_policy.merge.PRODUCTION = ok x := by
    have wide (x : Std.Usize) : x <<< 20#i32 = ok ⟨x.bv <<< (20#i32).toNat⟩ :=
      Straight.shl x 20#i32 ⟨by decide,by rcases System.Platform.numBits_eq with h|h <;> simp [h]⟩
    simp (disch := decide) only [bald_performance_policy.merge.PRODUCTION,wide,Straight.shl,bind_ok]
    exact ⟨_,rfl⟩
  have low := last.2.1
  -- The address by the walk and by the index.
  obtain ⟨r,walk,found⟩ := last_exact frags sym.st_value
  obtain ⟨d,rfl,far⟩ := found k f last
  obtain ⟨q,find,where_⟩ := table.find _ k f last within
  have o := wide f.out_off
  have l := wide f.len
  obtain ⟨x,x1,x2,x3⟩ := Straight.plus64 s.addr (UScalar.cast .U64 f.out_off) (by rw [Std.U64.max_eq]; omega)
  obtain ⟨y,y1,y2,y3⟩ := Straight.plus64 x d (by rw [Std.U64.max_eq]; omega)
  obtain ⟨z,z1,z2,z3⟩ := Straight.plus64 s.addr q (by rw [Std.U64.max_eq]; omega)
  obtain rfl : z = y := UScalar.eq_of_val_eq (by omega)
  refine ⟨z,?_,fun start a b => by omega⟩
  -- Only the fragment of the value starts at zero if the value is zero.
  have same : ∀ g, frags.val[0]? = some g → sym.st_value = 0#u64 → g.in_off = 0#u32 → g = f := by
    intro g at_ zero start
    have start : g.in_off.val = 0 := by rw [start]; rfl
    have zero : sym.st_value.val = 0 := by rw [zero]; rfl
    refine (Last.unique ⟨at_,by omega,fun j h lt at' => ?_⟩ last).2
    have := List.pairwise_iff_getElem.mp sorted 0 j (List.getElem?_eq_some_iff.mp at_).1 (List.getElem?_eq_some_iff.mp at').1 lt
    rw [(List.getElem?_eq_some_iff.mp at_).2,(List.getElem?_eq_some_iff.mp at').2] at this
    omega
  simp only [section_sym_value,uncurry_apply_pair,SymbolId.index,bind_ok,LoopRun.peek row,bald_elf_abi.Sym.is_abs,(number _).not.mpr abs,
    decide_false,Bool.false_eq_true,ite_false,SectionId.index,PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
    MERGE_SEC,PlacementTarget.MERGE,away,decide_true,ite_true,merge_,MergeMapId.index,LoopRun.peek map,OutputSectionId.index,
    LoopRun.peek there,table.first,table.count,table.all,produced,walk,find,lift,
    bald_performance_policy.merge.MergePolicy.direct_fragment_search,core.result.Result.Insts.CoreOpsTry.branch,
    x1,x2,y1,y2,z1,z2,LoopRun.peek sect]
  obtain ⟨g,at_⟩ : ∃ g, frags.val[0]? = some g :=
    ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp last.1).1; omega)⟩
  simp only [at_]
  repeat' split
  all_goals first
    | rfl
    | rename_i zero start _
      have start' : g.in_off.val = 0 := by rw [start]; rfl
      have zero' : sym.st_value.val = 0 := by rw [zero]; rfl
      obtain rfl := same g at_ zero start
      obtain rfl : x = z := UScalar.eq_of_val_eq (by omega)
      simp only [x1,x2,bind_ok]

#print axioms last_exact
#print axioms absolute
#print axioms placed
#print axioms merged

end SymbolValues
