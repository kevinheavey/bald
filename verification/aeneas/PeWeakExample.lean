import PeWeakStop

/-! Two files with four weak names for LINK: `n` stands for `a` as an anti-dependency and then for `b`, `f` for `c` though an import record defines it, and `m` for the
first file's own function. For these the hypotheses of the proofs hold. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_weak
open core.iter.traits.iterator
open PartialLoop (bound)
-- One of two steps fits the build with overflow checks and the other the one without.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace PeWeakExample
open PeWeakRust

/-- The types that the proofs leave open are bytes here, but for the table of names. -/
instance : Foreign Unit := by constructor <;> first | exact alloc.vec.Vec Std.U8 | exact fun V => List (Bytes × V)

def bytes (l : List Std.U8) (small : l.length ≤ 9 := by decide) : Slice Std.U8 := .from l (by scalar_tac)

/-- Symbol 1 is a function that other files see, and symbol 2 one of its own file. -/
def symbol (i : Std.Usize) : bald_coff_types.Symbol :=
  { name_raw := Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8], «at» := 0#u32, value := 0#u32
    section_number := 1#i32, sym_type := 0#u16, storage_class := if i.val = 2 then 3#u8 else 2#u8, aux_count := 0#u8 }

/-- What each name's entry has to say, given all. -/
noncomputable def joined (all : List (Bytes × distinct.First)) (x : Bytes × distinct.First) : Bytes × distinct.First :=
  open Classical in (x.1,{x.2 with same := decide (∀ y ∈ all, y.1 = x.1 → y.2.same = true ∧ y.2.search = x.2.search ∧ y.2.fallback = x.2.fallback)})

noncomputable instance : Calls Unit := by
  constructor <;> first
    | (intro (_ : alloc.vec.Vec Std.U8) (i : Std.Usize); exact ok (symbol i))
    | (intro (_ : Slice Std.U8); exact ok none)
    | (intro (v : alloc.vec.Vec Std.U8); exact ok v)
    | (intro V _ (m : List (Bytes × V)) (n : Slice Std.U8); exact ok ((m.find? fun e => decide (n = e.1)).map (·.2)))
    | (intro (_ : bald_par.Par) (s : Slice (alloc.vec.Vec (Bytes × distinct.First))); exact ok ((s.val.map (·.val)).flatten.map (joined (s.val.map (·.val)).flatten)))
    | (intro K V S I H J _ _ _ _ inst (i : I); exact do let i ← inst.into_iter i; let l ← alloc.vec.FromIteratorVec.iterToList inst.iteratorInst i []; ok ⟨l⟩)
    | exact ok 0#u16
    | (intros; exact fail .panic)

theorem joins (par : bald_par.Par) : Joins (σ := Unit) par := by
  intro named t made n f get same_
  have made : t = (named.val.map (·.val)).flatten.map (joined (named.val.map (·.val)).flatten) := (ok_injective made).symm
  generalize (named.val.map (·.val)).flatten = all at *
  have get : (t.find? fun e => decide (n = e.1)).map (·.2) = some f := ok_injective get
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp get
  have en : n = e.1 := by simpa using List.find?_some found
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (made ▸ List.mem_of_find?_eq_some found)
  exact ⟨x,mx,en.symm,rfl,fun y my yn => by simpa [joined] using (of_decide_eq_true same_) y my (yn.trans en)⟩

def object : bald_coff.CoffObject (σ := Unit) :=
  { «name» := "", origin := alloc.vec.Vec.new _, data := bytes [], header := ⟨0#u16,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16⟩, sections := alloc.vec.Vec.new _
    selected_comdats := alloc.vec.Vec.new _, hotpatch_padding := 0#u32, lto_generated := false, lto_summary := none, symbols := alloc.vec.Vec.new _, ahead := alloc.vec.Vec.new _
    symbol_records := bytes [], symbol_format := .Regular, defined_external_count := 0#usize, string_table_off := 0#usize, long_section_names := alloc.vec.Vec.new _
    notes := alloc.vec.Vec.new _, directive_kinds := alloc.vec.Vec.new _, name_ids := ⟨none⟩, markers := ⟨none⟩, non_gnu := ⟨none⟩ }
def objects : Objects (σ := Unit) := .from [object,object] (by scalar_tac)

def imported : bald_coff_archive.ShortImport :=
  ⟨0#u16,alloc.vec.Vec.new _,.from [102#u8] (by scalar_tac),alloc.vec.Vec.new _,0#u16,0#u8,false,0#u16,"",(0#usize,0#u64)⟩

def n1 : Alias := ⟨bytes [110#u8],bytes [97#u8],0#usize,1#u32,4#u32⟩
def n2 : Alias := ⟨bytes [110#u8],bytes [98#u8],1#usize,1#u32,3#u32⟩
def f1 : Alias := ⟨bytes [102#u8],bytes [99#u8],0#usize,1#u32,1#u32⟩
def m1 : Alias := ⟨bytes [109#u8],bytes [100#u8],0#usize,2#u32,1#u32⟩

def groups : alloc.vec.Vec (alloc.vec.Vec Alias) := .from [.from [n1,f1,m1] (by scalar_tac),.from [n2] (by scalar_tac)] (by scalar_tac)
def start : Selection :=
  { names := ⟨[]⟩, «local» := alloc.vec.Vec.new _, ordered := alloc.vec.Vec.new _, zero := ⟨[]⟩, anti := ⟨[]⟩, nonzero := none, last := false, msvc := true, gnu_ld := false
    auto_imports_loaded := false, imports := none, strong := none }

def code : Code := ⟨[(.from [102#u8] (by scalar_tac),false)]⟩

@[simp] theorem code_type : bald_coff_archive.IMPORT_TYPE_CODE (σ := Unit) = ok 0#u16 := rfl
@[simp] theorem symbol_at (s : alloc.vec.Vec Std.U8) (i : Std.Usize) : bald_coff_index.symbols.Symbols.at (σ := Unit) s i = ok (symbol i) := rfl
@[simp] theorem spelt_plain (n : Slice Std.U8) : bald_pe_arm64ec_names.demangled (σ := Unit) n = ok none := rfl
@[simp] theorem inner_name (n : alloc.vec.Vec Std.U8) : bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref (σ := Unit) n = ok n := rfl

theorem code_is : code_imports (σ := Unit) (.from [imported] (by scalar_tac)) = ok code := by
  have cloned : ∀ v : alloc.vec.Vec Std.U8, alloc.slice.Slice.to_vec core.clone.CloneU8 v.deref = ok v := fun v => by
    obtain ⟨w,run,same_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 v.deref (fun x _ => rfl))
    rw [run]
    have : w.slice.val = v.slice.val := by rw [← same_]; simp [alloc.vec.Vec.deref]; rfl
    obtain ⟨w⟩ := w
    obtain ⟨v⟩ := v
    exact congrArg (fun s => ok (⟨s⟩ : alloc.vec.Vec Std.U8)) ((Slice.eq_iff _ _).mpr this)
  have run := ((Iterator.Yields.ofSlice (.from [imported] (by scalar_tac) : Slice bald_coff_archive.ShortImport) 0).filter
    (code_imports.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1ShortImportBool (σ := Unit)) () (fun i => decide (i.import_type = 0#u16)) (fun _ _ => by
      simp [code_imports.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1ShortImportBool.call_mut])).map
    (code_imports.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1ShortImportPairVecU8Bool (σ := Unit)) () (fun i => (i.name,i.direct_dll)) (fun i _ => by
      simp [code_imports.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1ShortImportPairVecU8Bool.call_mut,cloned])
  unfold code_imports
  simp [core.slice.Slice.iter,Iterator.filter.default,Iterator.map.default,Iterator.collect.default]
  change (do let i ← (core.iter.traits.collect.IntoIterator.Blanket _).into_iter _; let l ← alloc.vec.FromIteratorVec.iterToList _ i []; ok (⟨l⟩ : Code)) = _
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  erw [bind_tc_ok,run.contents,bind_tc_ok]
  rfl

/-- A list whose aliases aren't sure choices goes through `insert_imported`, one after another. -/
theorem loops {order : Bool} {objects : Objects (σ := Unit)} {prefer : Bool} {imports} : ∀ {zs : List (Alias × Bool)} {s s' : Selection} {i : alloc.vec.into_iter.IntoIter (Alias × Bool)}
    {j : alloc.vec.into_iter.IntoIter Bool}, (IteratorVecIntoIter (Alias × Bool)).Yields i zs → (IteratorVecIntoIter Bool).Yields j (zs.map fun _ => false) →
    zs.foldlM (fun s z => Selection.insert_imported order s objects z.1 prefer (some imports)) s = ok s' →
    Selection.insert_groups_loop order ⟨i,j⟩ s.names s.local s.ordered s.zero s.anti s.nonzero s.last s.msvc s.gnu_ld s.auto_imports_loaded s.imports s.strong objects prefer imports =
      ok (s'.names,s'.local,s'.ordered,s'.zero,s'.anti,s'.nonzero,s'.last,s'.msvc,s'.gnu_ld,s'.auto_imports_loaded,s'.imports,s'.strong) := by
  intro zs
  induction zs with
  | nil =>
    intro s s' i j one two h
    cases ok_injective h
    cases one with
    | nil stop =>
      change alloc.vec.into_iter.IteratorIntoIter.next i = _ at stop
      unfold Selection.insert_groups_loop
      rw [loop.eq_def]
      simp [Selection.insert_groups_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop]
  | cons z zs ih =>
    intro s s' i j one two h
    rw [List.foldlM_cons] at h
    obtain ⟨t,first,h⟩ := bound h
    cases one with
    | @cons _ ni _ _ s1 r1 =>
      cases two with
      | @cons _ nj _ _ s2 r2 =>
        have := ih r1 r2 h
        change alloc.vec.into_iter.IteratorIntoIter.next i = _ at s1
        change alloc.vec.into_iter.IteratorIntoIter.next j = _ at s2
        unfold Selection.insert_groups_loop at this ⊢
        obtain ⟨a,_⟩ := z
        have step : Selection.insert_groups_loop.body order objects prefer imports ⟨i,j⟩ s.names s.local s.ordered s.zero s.anti s.nonzero s.last s.msvc s.gnu_ld s.auto_imports_loaded s.imports
            s.strong = ok (.cont (⟨ni,nj⟩,t.names,t.local,t.ordered,t.zero,t.anti,t.nonzero,t.last,t.msvc,t.gnu_ld,t.auto_imports_loaded,t.imports,t.strong)) := by
          simp [Selection.insert_groups_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,s1,s2,first]
        rw [loop.eq_def]
        simp only [step,bind_ok]
        exact this

def n : Bytes := bytes [110#u8]
def s1 : Selection := { start with names := ⟨[(n1.name,n1.fallback)]⟩, anti := ⟨[(n1.name,n1,0#usize,core.num.Usize.MAX)]⟩ }
def s2 : Selection := { s1 with names := ⟨[(m1.name,m1.fallback),(n1.name,n1.fallback)]⟩, «local» := .from [m1] (by scalar_tac) }
def s3 : Selection := { s2 with names := ⟨[(n1.name,n2.fallback),(m1.name,m1.fallback)]⟩, anti := ⟨[]⟩ }

def records : Slice bald_coff_archive.ShortImport := .from [imported] (by scalar_tac)

theorem indexed {i : Std.Usize} (h : i.val < 2) : Slice.index_usize objects i = ok object := by
  have : objects.val = [object,object] := by simp [objects]
  unfold Slice.index_usize
  have two : objects.val[i.val]? = some object := by
    rw [this]
    obtain h | h : i.val = 0 ∨ i.val = 1 := by omega
    · rw [h]; rfl
    · rw [h]; rfl
  simp [two]

theorem no_prefix {a : Bytes} (h : a.val.length < 6) : based a = ok none := by
  unfold based core.slice.Slice.strip_prefix core.slice.SlicePattern.as_slice Array.Insts.CoreSliceSlicePattern Array.Insts.CoreSliceSlicePattern.as_slice
  simp
  intro w
  omega

theorem not_slot {a : Alias} (h : a.name.val.length < 6) : is_own_slot objects a = ok false := by
  have := no_prefix h
  unfold based at this
  unfold is_own_slot
  rw [this]
  split
  · simp [core.option.PartialEqOption.eq]
  · rfl

theorem few : (1 : Nat) ≤ Std.Usize.max ∧ (2 : Nat) ≤ Std.Usize.max := by constructor <;> scalar_tac

theorem asked {s : Selection} {a : Alias} (h : a.name.val.length < 6) (gnu : s.gnu_ld = false) (none_ : s.imports = none) :
    Selection.is_imported s objects a records = ok (decide (a.name = f1.name)) := by
  have no := no_prefix h
  unfold based at no
  unfold Selection.is_imported core.cell.once.OnceCell.get_or_init
  have made : (Selection.is_imported.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapVecU8BoolFxBuildHasherGlobal (σ := Unit)).call_once records () = ok code := code_is
  rw [none_]
  change ((Selection.is_imported.closure.Insts.CoreOpsFunctionFnOnceTupleHashMapVecU8BoolFxBuildHasherGlobal (σ := Unit)).call_once records () >>= _) = _
  rw [made,bind_tc_ok,std.collections.hash.map.HashMap.get.spec _ _ code a.name (fun v => v.deref) (fun _ _ => rfl) (fun _ => compares _ _)]
  have found : (code.entries.find? fun e => decide (a.name = e.1.deref)) = if a.name = f1.name then some (.from [102#u8] (by scalar_tac),false) else none := by
    have same_ : (alloc.vec.Vec.from [102#u8] (by scalar_tac)).deref = f1.name := (Slice.eq_iff _ _).mpr (by simp [alloc.vec.Vec.deref,f1,bytes])
    by_cases e : a.name = f1.name <;> simp [code,same_,e]
  rw [found]
  by_cases e : a.name = f1.name
  · simp [e,gnu]
  · simp [e,no,core.option.Option.is_some_and]

/-- Evaluates what `insert` does with a known state. -/
macro "runs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [Selection.insert,first_default,std.collections.hash.map.HashMap.len,
  std.collections.hash.map.HashMap.entry,std.collections.hash.map.place,std.collections.hash.map.Entry.or_insert,std.collections.hash.map.Entry.entries,
  std.collections.hash.map.HashMap.insert,std.collections.hash.map.search,bald_coff_types.SymbolId.index,symbol,few,bald_coff_types.IMAGE_SYM_ABSOLUTE,
  bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL,bald_coff_types.IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY,$ts,*])

theorem returns {A : Type} (x : A) : (pure x : Result A) = ok x := rfl

theorem same_bytes (a b : Bytes) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := compares a b

theorem lent' (a : Bytes) : core.borrow.Borrow.Blanket.borrow a = ok a := rfl

theorem pushes : alloc.vec.Vec.push (alloc.vec.Vec.new Alias) m1 = ok (.from [m1] (by scalar_tac)) := by
  unfold alloc.vec.Vec.push
  simp [few]

theorem lent (a : Bytes) : Shared0T.Insts.CoreBorrowBorrow.borrow a = ok a := rfl

theorem step1 : Selection.insert false start objects n1 false = ok s1 := by
  have at_ : Slice.index_usize objects n1.object = ok object := indexed (by decide)
  have t : n1.target = 1#u32 := rfl
  have w : n1.search = 4#u32 := rfl
  runs [start,at_,t,w,returns,s1]

theorem step2 : Selection.insert false s1 objects m1 false = ok s2 := by
  have at_ : Slice.index_usize objects m1.object = ok object := indexed (by decide)
  have t : m1.target = 2#u32 := rfl
  have w : m1.search = 1#u32 := rfl
  have ne : ¬m1.name = n1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [m1,n1,bytes] at this
  have ne' : ¬n1.name = m1.name := fun e => ne e.symm
  runs [start,at_,t,w,returns,s1,s2,same_bytes,lent,ne,ne',bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS,lent',pushes]


theorem step3 : Selection.insert false s2 objects n2 false = ok s3 := by
  have at_ : Slice.index_usize objects n2.object = ok object := indexed (by decide)
  have t : n2.target = 1#u32 := rfl
  have w : n2.search = 3#u32 := rfl
  have ne : ¬m1.name = n1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [m1,n1,bytes] at this
  have ne' : ¬n1.name = m1.name := fun e => ne e.symm
  have e2 : n2.name = n1.name := rfl
  runs [start,at_,t,w,returns,s1,s2,s3,same_bytes,lent,lent',ne,ne',bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS,e2,Selection.replace,Selection.may_replace,std.collections.hash.map.HashMap.is_empty,std.collections.hash.map.HashMap.remove]

def flat : List Alias := [n1,f1,m1,n2]

theorem flat_is : (groups.val.map (·.val)).flatten = flat := by simp [groups,flat]

/-- `insert_imported` where no import record has the name. -/
theorem goes {s t : Selection} {a : Alias} (msvc : s.msvc = true) (gnu : s.gnu_ld = false) (none_ : s.imports = none) (short : a.name.val.length < 6)
    (h : a.name ≠ f1.name → Selection.insert false s objects a false = ok t) (skip : a.name = f1.name → t = s) :
    Selection.insert_imported false s objects a false (some records) = ok t := by
  unfold Selection.insert_imported
  have is := asked (a := a) short gnu none_
  rw [ite_eq_left msvc,not_slot short,ite_eq_right (by rw [gnu]; exact Bool.false_ne_true)]
  have is : core.option.Option.is_some_and (Selection.insert_imported.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceShortImportBool (σ := Unit) false) (some records)
      (s,objects,a) = ok (decide (a.name = f1.name)) := is
  by_cases e : a.name = f1.name
  · rw [decide_eq_true e] at is; simp [is,skip e]
  · rw [decide_eq_false e] at is; simp [is,h e]

theorem folds : (flat.map (·,true)).foldlM (fun s z => Selection.insert_imported false s objects z.1 false (some records)) start = ok s3 := by
  have nf : n1.name ≠ f1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [f1,n1,bytes] at this
  have mf : m1.name ≠ f1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [f1,m1,bytes] at this
  have one := goes (s := start) (a := n1) rfl rfl rfl (by simp [n1,bytes]) (fun _ => step1) fun e => (nf e).elim
  have two := goes (s := s1) (a := f1) (t := s1) rfl rfl rfl (by simp [f1,bytes]) (fun e => (e rfl).elim) fun _ => rfl
  have three := goes (s := s1) (a := m1) rfl rfl rfl (by simp [m1,bytes]) (fun _ => step2) fun e => (mf e).elim
  have four := goes (s := s2) (a := n2) rfl rfl rfl (by simp [n2,bytes]) (fun _ => step3) fun e => (nf e).elim
  simp [flat,one,two,three,four]

theorem next {A B : Type} {m : Result A} {a : A} {f : A → Result B} {b : B} (h : m = ok a) (rest : f a = ok b) : (m >>= f) = ok b := by rw [h,bind_tc_ok]; exact rest

theorem gathered (par : bald_par.Par) : ∃ v, distinct.distinct par objects groups = ok v ∧ v.val = flat.map (·,true) := by
  have lens : ((groups.deref.val.drop 0).map (alloc.vec.Vec.len ·)).map UScalar.val = [3,1] := by simp [groups,alloc.vec.Vec.deref]
  obtain ⟨count,c1,c2,few_⟩ := ((Iterator.Yields.ofSlice groups.deref 0).map (P.Insts.CoreOpsFunctionFnMutTupleShared0VecUsize Alias alloc.alloc.Global)
    (fun v => ok (alloc.vec.Vec.len v)) (alloc.vec.Vec.len ·) (fun _ _ => by simp [P.Insts.CoreOpsFunctionFnMutTupleShared0VecUsize.call_mut])).sumUsize (by rw [lens]; simp; scalar_tac)
  obtain ⟨v,made,is⟩ := ((flattened groups).map distinct.distinct.closure.Insts.CoreOpsFunctionFnMutTupleAliasPairAliasBool () (·,true) fun _ _ => rfl).collect
    (by rw [flat_is]; simp [flat]; scalar_tac)
  refine ⟨v,?_,by rw [is,flat_is]⟩
  have small : count < distinct.FEW := by rw [UScalar.lt_equiv,few_,lens]; simp [distinct.FEW]
  unfold distinct.distinct
  refine next rfl (next rfl ?_)
  first
    | refine next c1 ?_
    | refine next c2 ?_
  rw [ite_eq_left small]
  exact next rfl (next rfl (next rfl made))

theorem sorted (par : bald_par.Par) : ∃ s, Selection.insert_groups false start par objects groups false records = ok s ∧ s.names = s3.names := by
  obtain ⟨v,gather,is⟩ := gathered par
  -- No alias is surely the only one of its name in so small a list.
  have none_ : bald_par.each (fun p : Alias × Bool => (if true = true then ok (!p.2) else ok false) >>= fun single => is_choice objects p.1 single code) v.slice.val =
      ok (v.slice.val.map fun _ => false) := by
    refine ParLaws.each_pure _ _ _ fun p mem => ?_
    have mem : p ∈ flat.map (·,true) := is ▸ mem
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    have at_ : Slice.index_usize objects a.object = ok object := indexed (by
      simp only [flat,List.mem_cons,List.not_mem_nil,or_false] at ma
      rcases ma with rfl | rfl | rfl | rfl <;> decide)
    simp [is_choice,at_,bald_coff_types.SymbolId.index]
  obtain ⟨w,plain,isw⟩ := ParLaws.collect_ok (ParLaws.gives_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
    (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Alias × Bool)))
    (Selection.insert_groups.closure_1.Insts.CoreOpsFunctionFnTupleShared3PairAliasBoolBool (σ := Unit) false) (objects,true,code) (i := ⟨⟨par,v.slice⟩⟩)
    (ParLaws.gives_iter par v.slice) none_) (by rw [List.length_map]; exact v.slice.property)
  have loop_ := loops (order := false) (prefer := false) (imports := records) (i := v) (j := w) (.ofVec v) (by rw [show v.val.map (fun _ => false) = w.val from isw.symm]; exact .ofVec w)
    (by rw [is]; exact folds)
  refine ⟨s3,?_,rfl⟩
  unfold Selection.insert_groups
  rw [ite_eq_right (show ¬start.gnu_ld = true from Bool.false_ne_true)]
  refine next gather (next rfl (next code_is (next rfl (next rfl (next rfl (next plain (next rfl (next rfl (next rfl (next (a := ⟨v,w⟩) ?_ (next loop_ rfl)))))))))))
  unfold Iterator.zip.trait_default Iterator.zip.default
  exact next rfl rfl

open Classical in
/-- A fallback's name as the Lean linker has it. -/
noncomputable def seen (a : Alias) : Option String := if a.fallback = n1.fallback then some "a" else if a.fallback = n2.fallback then some "b" else none

theorem spelt : ∀ a b, seen a = seen b → (seen a).isSome = true → a.fallback = b.fallback := by
  intro a b e some_
  unfold seen at e some_
  split at e
  · rename_i x
    split at e
    · rename_i y; exact x.trans y.symm
    · split at e <;> simp at e
  · rename_i x
    split at e
    · rename_i y
      split at e
      · simp at e
      · split at e
        · rename_i z; exact y.trans z.symm
        · cases e
    · rename_i y; simp [x,y] at some_

/-- **Bald's table and the Lean linker agree on this link:** `n` stands for `b`, since a library's default for it (3) wins over an anti-dependency (4). -/
theorem agreed (par : bald_par.Par) : ∃ s, Selection.insert_groups false start par objects groups false records = ok s ∧ find s.names n1.name = some n2.fallback := by
  obtain ⟨s,run,_⟩ := sorted par
  have ready : Ready (σ := Unit) start records code := ⟨code_is,.inl rfl⟩
  have short : ∀ a ∈ flat, a.name.val.length < 6 := by
    intro a ma
    simp only [flat,List.mem_cons,List.not_mem_nil,or_false] at ma
    rcases ma with rfl | rfl | rfl | rfl <;> simp [n1,n2,f1,m1,bytes]
  have heard_ : ∀ a ∈ flat, a.name = n1.name → ¬Skips objects true code a := by
    rintro a ma e (⟨_,w⟩ | ⟨x,mx,w⟩ | ⟨_,_,base,w,_⟩)
    · rw [not_slot (short a ma)] at w; cases ok_injective w
    · obtain rfl : x = _ := List.mem_singleton.mp mx
      have := congrArg (fun s : Bytes => s.val) (w.trans e)
      simp [n1,bytes,alloc.vec.Vec.deref] at this
    · rw [no_prefix (short a ma)] at w; cases ok_injective w
  have all : named n1.name (heard objects start.msvc code (groups.val.map (·.val)).flatten) = [n1,n2] := by
    have nf : f1.name ≠ n1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [f1,n1,bytes] at this
    have nm : m1.name ≠ n1.name := fun e => by have := congrArg (fun s : Bytes => s.val) e; simp [m1,n1,bytes] at this
    rw [named_heard,flat_is]
    have : named n1.name flat = [n1,n2] := by simp [named,flat,nf,nm,show n2.name = n1.name from rfl]
    rw [this]
    exact List.filter_eq_self.mpr fun a ma => by
      have w : ¬Skips objects start.msvc code a := by
        rcases List.mem_cons.mp ma with rfl | ma
        · exact heard_ _ (by simp [flat]) rfl
        · obtain rfl := List.mem_singleton.mp ma; exact heard_ _ (by simp [flat]) rfl
      simp [w]
  refine ⟨s,run,names_chosen (rule := .alias) (seen := seen) (m := "n") (r := n2) rfl ready (empty_kept rfl rfl rfl rfl (by simp [start])) (joins par)
    (fun a _ o e => (ok_injective e).symm) run ⟨rfl,rfl,rfl⟩ spelt all (by simp) ?_⟩
  simp [chooses,PeLink.WeakRule.join,claimed,n1,n2]
  rfl
#print axioms agreed

/-- `n` stands for `m`, which is an anti-dependency only, and `f` for `a`. -/
def chained : Selection := { start with names := ⟨[(n1.name,m1.name)]⟩, anti := ⟨[(m1.name,m1,0#usize,core.num.Usize.MAX)]⟩ }

/-- No name has a definition, and nobody listens. -/
def no : core.ops.function.Fn Unit Bytes Bool := ⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩
def mute : core.ops.function.FnMut Unit (Bytes × Bytes) Unit := ⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩

theorem turns {i : alloc.vec.into_iter.IntoIter (Bytes × Bytes)} {l} (y : (IteratorVecIntoIter (Bytes × Bytes)).Yields i l) (one : l = [(n1.name,m1.name)]) :
    ∃ hm, Selection.stop_anti_chains_and_report_loop1 mute i chained.names () = ok hm := by
  subst one
  cases y with
  | @cons _ j _ _ s1 r1 =>
    cases r1 with
    | nil s2 =>
      change alloc.vec.into_iter.IteratorIntoIter.next i = _ at s1
      change alloc.vec.into_iter.IteratorIntoIter.next j = _ at s2
      unfold Selection.stop_anti_chains_and_report_loop1
      rw [loop.eq_def]
      simp [Selection.stop_anti_chains_and_report_loop1.body,s1,mute,chained,std.collections.hash.map.HashMap.insert,std.collections.hash.map.search,same_bytes,lent',returns]
      rw [loop.eq_def]
      simp [s2]

/-- **A name whose alias stops means itself**, and `/alternatename:` pairs that stop there are gone. -/
theorem stops : ∃ s pairs, Selection.stop_anti_chains_and_report no mute chained (.from [(n1.name,m1.name)] (by scalar_tac)) () () = ok (s,pairs) ∧
    find s.names n1.name = some n1.name ∧ pairs.val = [] := by
  have one : (core.slice.Slice.ties [(n1.name,m1.name)]).val = [(n1.name,m1.name)] := List.perm_singleton.mp (core.slice.Slice.ties _).property
  have ran : ∃ r, Selection.stop_anti_chains_and_report no mute chained (.from [(n1.name,m1.name)] (by scalar_tac)) () () = ok r := by
    have has : std.collections.hash.map.HashMap.contains_key (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) chained.anti m1.name = ok true := by
      simp [chained,std.collections.hash.map.HashMap.contains_key,std.collections.hash.map.search,same_bytes,lent]
    have pair : alloc.vec.Vec.push (alloc.vec.Vec.new (Bytes × Bytes)) (n1.name,m1.name) = ok (.from [(n1.name,m1.name)] (by scalar_tac)) := by
      unfold alloc.vec.Vec.push; simp [few]
    have noted : Selection.stop_anti_chains_and_report_loop0 no (core.slice.Slice.ties chained.names.entries).val chained.anti () (alloc.vec.Vec.new (Bytes × Bytes)) =
        ok (.from [(n1.name,m1.name)] (by scalar_tac)) := by
      rw [show (core.slice.Slice.ties chained.names.entries).val = [(n1.name,m1.name)] from one]
      unfold Selection.stop_anti_chains_and_report_loop0
      rw [loop.eq_def]
      simp only [Selection.stop_anti_chains_and_report_loop0.body]
      simp [std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,has,no,pair]
      rw [loop.eq_def]
      simp
    have turned := turns (.ofVec (alloc.vec.Vec.from [(n1.name,m1.name)] (by scalar_tac))) (by simp)
    have rest : ∀ hm, ∃ x back, Selection.stop_anti_chains_and_report_loop2 ⟨chained.ordered.slice,0⟩ (fun im => im) hm = ok (x,back) := by
      intro hm
      unfold Selection.stop_anti_chains_and_report_loop2
      rw [loop.eq_def]
      have none_ : ¬(0 : Nat) < chained.ordered.slice.len.val := by simp [chained,start,alloc.vec.Vec.new]; rfl
      simp only [Selection.stop_anti_chains_and_report_loop2.body,core.slice.iter.IteratorIterMut.next,dite_eq_right none_,bind_ok]
      simp
    obtain ⟨hm,turned⟩ := turned
    obtain ⟨x,back,rest⟩ := rest hm
    have kept_ : ∃ v, alloc.vec.Vec.retain (Selection.stop_anti_chains_and_report.closure.Insts.CoreOpsFunctionFnMutTupleShared10PairShared4SliceU8Shared5SliceU8Bool no mute)
        (.from [(n1.name,m1.name)] (by scalar_tac)) (chained.anti,()) = ok v := by
      simp [alloc.vec.Vec.retain,alloc.vec.retainList,
        Selection.stop_anti_chains_and_report.closure.Insts.CoreOpsFunctionFnMutTupleShared10PairShared4SliceU8Shared5SliceU8Bool.call_mut,has,no]
      exact ⟨_,next (a := []) rfl (dite_eq_left (Nat.zero_le _))⟩
    obtain ⟨v,kept_⟩ := kept_
    unfold Selection.stop_anti_chains_and_report
    exact ⟨_,next rfl (next kept_ (next rfl (next noted (next rfl (next turned (next rfl (next rest rfl)))))))⟩
  obtain ⟨⟨s,pairs⟩,ran⟩ := ran
  have is := stopped_ok (ask := fun _ => false) (fun _ b e => (ok_injective e)) (show Once chained.names by simp [Once,chained]) ran
  have stop : Stopped chained.anti (fun _ => false) m1.name = true := by simp [Stopped,find,chained]
  refine ⟨s,pairs,ran,?_,?_⟩
  · rw [is.1]; simp [show find chained.names n1.name = some m1.name by simp [find,chained],stop]
  · rw [is.2]; simp [stop]
#print axioms stops

end PeWeakExample
