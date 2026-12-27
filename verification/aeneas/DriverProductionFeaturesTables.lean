import DriverProductionFeaturesWalk

/-! Changing section indices leaves symbol types alone. Reobserving one
COMMON row can only repeat a bit already observed in the walk. -/
open Aeneas Aeneas.Std Result ParseRun bald_input_parse
namespace LinkReference.Equivalence.DriverProductionFeatures
open bald_input_parse.bald_elf_abi (Sym)
open bald_input_parse.bald_input_parse_tables
open bald_input_parse.bald_input_facts.symbol_features
variable {σ : Type} [bald_input_parse.Foreign σ]

private theorem normalized {storage from_ to_} {l m : Slice Sym}
    (h : bald_input_parse_tables.normalize.normalize_index (σ := σ) storage l from_ to_ = ok m) :
    m.val.any resolver = l.val.any resolver := by
  unfold bald_input_parse_tables.normalize.normalize_index at h
  peel h with so _s
  peel h with i iter
  cases same iter
  peel h with mp made
  cases same made
  peel h with v all
  peel h with v1 kept
  cases same kept
  cases same h
  let changeIndex := fun x : Sym => if x.st_shndx = from_ then {x with st_shndx := to_} else x
  have run := mapped_all (fn := bald_input_parse_tables.normalize.normalize_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1SymSym)
    (f := (from_,to_)) (g := changeIndex) (by
      intro x
      simp only [bald_input_parse_tables.normalize.normalize_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1SymSym.call_mut,changeIndex]
      show (if x.st_shndx = from_ then ok (_,_) else ok (_,_)) = _
      split <;> rfl)
    (core.iter.traits.iterator.Iterator.Yields.ofSlice l 0)
  obtain ⟨w,eq,val⟩ := run.collect (by simp)
  rw [eq] at all
  cases same all
  have keep : resolver ∘ changeIndex = resolver := by
    funext x
    simp only [Function.comp_apply,changeIndex]
    split <;> rfl
  simp [alloc.vec.Vec.deref,val,List.any_map,keep]

private theorem again {l : Slice Sym} {f g : SymbolFeatures}
    (seen : hasIfunc f = l.val.any resolver) (h : observe_common f l = ok g) :
    hasIfunc g = l.val.any resolver := by
  unfold observe_common at h
  peel h with it start
  cases same start
  peel h with r search
  let test := fun x : Sym => decide (x.st_shndx = bald_elf_abi.SHN_COMMON)
  obtain ⟨j,eq,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice l 0).find
    observe_common.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared2SymBool () test (by
      intros
      simp [observe_common.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared2SymBool.call_mut,
        bald_elf_abi.Sym.is_common,test])
  simp only [List.drop_zero] at eq
  cases same (eq.symm.trans search)
  cases found : l.val.find? test with
  | none => rw [found] at h; cases same h; exact seen
  | some x =>
    rw [found] at h
    rw [observe h,seen]
    cases test : resolver x with
    | false => simp
    | true => rw [List.any_eq_true.mpr ⟨x,List.mem_of_find?_eq_some found,test⟩]; rfl

private theorem replaced_features {storage} {l m : Slice Sym} {f : SymbolFacts} {sf} (seen : hasIfunc f.features = l.val.any resolver)
    (h : (if f.large_common = true then do
        let symbols2 ← bald_input_parse_tables.normalize.normalize_large_commons (σ := σ) storage l
        let sf1 ← observe_common f.features symbols2
        ok (symbols2,sf1)
      else do
        let s ← if f.lds = true then
            bald_input_parse_tables.normalize.normalize_index storage l bald_elf_amdgpu.SHN_AMDGPU_LDS bald_elf_types.SHN_ABS
          else ok l
        ok (s,f.features)) = ok (m,sf)) : hasIfunc sf = m.val.any resolver := by
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with s all
    peel h with g repeat_
    cases same h
    exact again (seen.trans (normalized all).symm) repeat_
  · peel h with s kept
    cases same h
    rcases tested kept with ⟨_,kept⟩ | ⟨_,kept⟩
    · exact seen.trans (normalized kept).symm
    · cases same kept; exact seen

theorem initial {f} (h : SymbolFacts.Insts.CoreDefaultDefault.default = ok f) :
    hasIfunc f.features = false := by
  unfold SymbolFacts.Insts.CoreDefaultDefault.default at h
  peel h with a init
  cases same init
  peel h with b no
  cases same no
  cases same h
  rfl'

variable [bald_input_parse.Calls σ]

set_option maxHeartbeats 1200000 in
theorem tables {par storage} {nm : Str} {hs scan rows t}
    (h : symbol_tables (σ := σ) par storage nm hs scan false rows = ok (.Ok t)) :
    hasIfunc t.symbol_features = t.symbols.val.any resolver := by
  unfold symbol_tables at h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
  obtain ⟨_,h⟩ := h
  unfold parse_symbol_tables at h
  iterate 3
    peel h with empty_ init
    cases same init
  peel h with found start
  have first := initial start
  cases table : scan.symtab with
  | none =>
    rw [table] at h
    dsimp only at h
    peel h with r all
    obtain ⟨l,sf⟩ := r
    have exact_ := replaced_features (l := (Std.Array.empty Sym).to_slice) (m := l) first all
    peel h with v _v
    replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
    obtain ⟨_,h⟩ := h
    cases same h
    exact exact_
  | some i =>
    rw [table] at h
    dsimp only at h
    iterate 3 peel h with _v _e
    skip h with _stride
    iterate 2 peel h with _v _e
    need h with _whole
    iterate 5 peel h with _v _e
    pass h with raw _e
    peel h with fg _fg
    skip h with _few
    cases more : scan.shndx_ext
    case' none => rw [more] at h; dsimp only at h
    case' some p =>
      obtain ⟨j,link⟩ := p
      rw [more] at h
      dsimp only at h
      iterate 2 peel h with _v _e
      pass h with ext _e
    all_goals
      iterate 2 peel h with _v _e
      pass h with names _e
      peel h with bits _bits
      peel h with b1 _b1
      peel h with it iter
      cases same iter
      peel h with it begin
      cases same begin
      peel h with r run
      obtain ⟨g,o⟩ := r
      obtain ⟨no,marked⟩ := walk (l := raw) (f := {found with merge_symbol := b1}) ⟨rfl,rfl⟩ first run
      cases o with
      | some r => exact (no t (congrArg some (same h))).elim
      | none =>
        peel h with _b2 _e
        peel h with r all
        obtain ⟨m,sf⟩ := r
        have exact_ := replaced_features (f := g) (marked rfl) all
        peel h with v _v
        replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
        obtain ⟨_,h⟩ := h
        cases same h
        exact exact_

#print axioms tables
end LinkReference.Equivalence.DriverProductionFeatures
