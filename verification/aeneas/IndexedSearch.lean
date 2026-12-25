import IndexedNames
import FirstLibrary
import DsoListedKeys

/-! The search with the index finds what the search without it finds, so nothing that Bald's binding of names needs depends on whether there is one. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator
namespace bald_dso_first_definition
set_option maxHeartbeats 1000000
section
variable {σ : Type} [Foreign σ] [Calls σ]

/-! # Names with `@@` -/

private theorem doubled_iff (l : List Std.U8) : (_root_.bald_dynamic.doubled l).isSome ↔ ∃ i, l[i]? = some 64#u8 ∧ l[i+1]? = some 64#u8 := by
  unfold _root_.bald_dynamic.doubled
  rw [List.isSome_find?,List.any_eq_true]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,by simpa using h⟩
  · rintro ⟨i,a,b⟩; exact ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp a).1,by simp [a,b]⟩

private theorem pair_ok (x : Slice Std.U8) : FirstDefinitions.get.closure.Insts.CoreOpsFunctionFnMutTupleShared2SliceU8Bool.call_mut () x =
    ok (decide (x.val = [64#u8,64#u8]),()) := by
  have : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 x (Array.make 2#usize [64#u8,64#u8]) = ok (decide (x.val = [64#u8,64#u8])) := by
    unfold core.array.equality.SliceArray.eq
    have made : (Array.make 2#usize [64#u8,64#u8]).val = [64#u8,64#u8] := rfl
    rw [made]
    rcases x.val with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
    · rfl
    · simp
    · by_cases one : a = 64#u8 <;> by_cases two : b = 64#u8 <;> simp [List.allM,one,two] <;> first | rfl | exact (Straight.pass rfl _).trans rfl
    · simp
  exact (Straight.pass this _).trans rfl

private theorem ended (s : Slice Std.U8) (pos) (short : ¬ (2#usize).val ≤ s.val.length) :
    (IteratorWindows Std.U8).next ⟨s,2#usize,pos⟩ = ok (none,⟨s,2#usize,pos⟩) := dite_eq_right short

private theorem windows_yield : ∀ (l : List Std.U8) (s : Slice Std.U8) (pos), s.val = l → ∃ xs, (IteratorWindows Std.U8).Yields ⟨s,2#usize,pos⟩ xs ∧
    (xs.any (fun x => decide (x.val = [64#u8,64#u8])) = true ↔ ∃ i, l[i]? = some 64#u8 ∧ l[i+1]? = some 64#u8)
  | [], s, pos, is => ⟨[],.nil (ended s pos (by rw [is]; simp)),by simp⟩
  | [a], s, pos, is => ⟨[],.nil (ended s pos (by rw [is]; simp)),by simp⟩
  | a :: b :: l, s, pos, is => by
    have long : (2#usize).val ≤ s.val.length := by rw [is]; simp
    obtain ⟨xs,yields,any⟩ := windows_yield (b::l) (.from (s.val.drop 1) (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property)) pos
      (by rw [Slice.from_val,is]; rfl)
    have step : (IteratorWindows Std.U8).next ⟨s,2#usize,pos⟩ = ok (some (.from (s.val.take 2) (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans s.property)),
        ⟨.from (s.val.drop 1) (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property),2#usize,pos⟩) := dite_eq_left long
    refine ⟨_::xs,.cons step yields,?_⟩
    rw [List.any_cons,Bool.or_eq_true,any,Slice.from_val,is]
    constructor
    · rintro (h | ⟨i,h⟩)
      · refine ⟨0,?_⟩
        have : a = 64#u8 ∧ b = 64#u8 := by simpa using h
        simp [this]
      · exact ⟨i+1,h⟩
    · rintro ⟨_ | i,h⟩
      · exact .inl (by simpa using h)
      · exact .inr ⟨i,h⟩

/-! # The search -/

/-- **The index changes no answer.** `names` says which names Bald finds in a library when it builds the index, and these have to be the names that the library
defines. For a name with an `@@` Bald leaves the index out. -/
theorem same_get {names : Library σ → List (Slice Std.U8)} {f : FirstDefinitions (σ := σ)} (index : ∀ ms, f.index = some ms → Index names f.dsos.val ms.val)
    (few : f.dsos.val.length < 2^32) {text : Slice Std.U8}
    {found : Library σ → Option (bald_dso_definitions.DsoSym (σ := σ))}
    (search : ∀ {K T I : Type} (into : core.iter.traits.collect.IntoIterator T (K × Library σ) I) (dsos : T) {it : I}, into.into_iter dsos = ok it →
      ∀ {xs : List (K × Library σ)}, IteratorStream.Reads into.iteratorInst.next it xs → (∀ x ∈ xs, x.2 ∈ f.dsos.val) →
      bald_dynamic.first_definition into dsos text = ok (xs.findSome? fun x => (found x.2).map (x.1,·)))
    (defines : ∀ u ∈ f.dsos.val, bald_dynamic.SharedObject.definition u text = ok (found u))
    (listed : _root_.bald_dynamic.doubled text.val = none → ∀ u ∈ f.dsos.val, text ∈ names u ↔ (found u).isSome) :
    FirstDefinitions.get f text = FirstDefinitions.get ⟨f.dsos,none⟩ text := by
  classical
  obtain ⟨dsos,ix⟩ := f
  cases ix with
  | none => rfl
  | some ms =>
    replace index := index ms rfl
    change Index names dsos.val ms.val at index
    change dsos.val.length < 2^32 at few
    change ∀ u ∈ dsos.val, _ at defines
    obtain ⟨I,inst,it,ys,ask,numbered,reads⟩ := asks (⟨dsos,none⟩ : FirstDefinitions (σ := σ)) text rfl
    have mem : ∀ x ∈ ys, x.2 ∈ dsos.val := by
      intro x at_
      obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp at_
      exact List.mem_of_getElem? (numbered.2 i x at_).2
    have plain_ := ask.trans (search (core.iter.traits.collect.IntoIterator.Blanket inst) it rfl reads mem)
    obtain ⟨xs,yields,any⟩ := windows_yield text.val text (by simp) rfl
    obtain ⟨j,ran,_⟩ := yields.any FirstDefinitions.get.closure.Insts.CoreOpsFunctionFnMutTupleShared2SliceU8Bool () (fun x => decide (x.val = [64#u8,64#u8]))
      (fun x _ => pair_ok x)
    rw [← doubled_iff] at any
    unfold FirstDefinitions.get
    refine (Straight.pass (show core.slice.Slice.windows text 2#usize = ok ⟨text,2#usize,by simp⟩ from dite_eq_left (by simp)) _).trans
      ((Straight.pass ran _).trans ?_)
    dsimp only
    cases two : xs.any (fun x => decide (x.val = [64#u8,64#u8])) with
    | true => rfl
    | false =>
      have single : _root_.bald_dynamic.doubled text.val = none := by
        rw [two] at any
        exact Option.not_isSome_iff_eq_none.mp fun h => by cases any.mpr h
      replace listed := listed single
      refine Eq.trans ?_ plain_.symm
      change (if false = true then _ else _) = _
      rw [ite_eq_right (by simp)]
      refine (Straight.pass (show _ = _ from key_ok (alloc.vec.Vec.deref ms) text) _).trans ?_
      rw [show (alloc.vec.Vec.deref ms).val = ms.val by simp [alloc.vec.Vec.deref],index text]
      cases where_ : dsos.val.findIdx? fun u => decide (text ∈ names u) with
      | none =>
        have : ys.findSome? (fun x => (found x.2).map (x.1,·)) = none := by
          rw [List.findSome?_eq_none_iff]
          intro x at_
          have no := List.findIdx?_eq_none_iff.mp where_ _ (mem x at_)
          have : ¬ (found x.2).isSome := fun h => by simp [(listed _ (mem x at_)).mpr h] at no
          simp [Option.not_isSome_iff_eq_none.mp this]
        rw [this]
        exact (Straight.pass (show core.option.Try.branch (none : Option Std.Usize) = ok (.Break none) from rfl) _).trans rfl
      | some k =>
        obtain ⟨inside,yes,early⟩ := List.findIdx?_eq_some_iff_getElem.mp where_
        have here := (listed _ (List.getElem_mem inside)).mp (by simpa using yes)
        obtain ⟨d,is⟩ := Option.isSome_iff_exists.mp here
        have small : k < 2^32 := by omega
        have place : (UScalar.cast .Usize (stored k)).val = k := by
          have : (stored k).val = k := by
            show (BitVec.ofNat 32 k).toNat = k
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt small
          have fits : k < 2^System.Platform.numBits := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with h | h <;> omega))
          rw [UScalar.cast_val_eq,this]
          exact Nat.mod_eq_of_lt fits
        have within : k < ys.length := by rw [numbered.1]; exact inside
        have at_ := numbered.2 k ys[k] (List.getElem?_eq_getElem within)
        have one : ys[k].1 = UScalar.cast .Usize (stored k) := UScalar.eq_of_val_eq (by rw [place]; omega)
        have two_ : ys[k].2 = dsos.val[k] := by
          have := at_.2
          rw [List.getElem?_eq_getElem inside] at this
          exact (Option.some.inj this).symm
        have : ys.findSome? (fun x => (found x.2).map (x.1,·)) = some (UScalar.cast .Usize (stored k),d) := by
          rw [List.findSome?_eq_some_iff]
          refine ⟨ys.take k,ys[k],ys.drop (k+1),by rw [List.getElem_cons_drop]; exact (List.take_append_drop _ _).symm,by rw [two_,is,one]; rfl,fun x m => ?_⟩
          obtain ⟨j,at_j⟩ := List.mem_iff_getElem?.mp m
          rw [List.getElem?_take] at at_j
          split at at_j
          · rename_i less
            obtain ⟨a,b⟩ := numbered.2 j x at_j
            obtain ⟨c,e⟩ := List.getElem?_eq_some_iff.mp b
            have no := early j less
            have : ¬ (found x.2).isSome := fun h => by
              rw [← e] at h
              simp [(listed _ (List.getElem_mem c)).mpr h] at no
            simp [Option.not_isSome_iff_eq_none.mp this]
          · cases at_j
        rw [this]
        refine (Straight.pass (show core.option.Try.branch (some (UScalar.cast .Usize (stored k))) = ok (.Continue _) from rfl) _).trans ?_
        have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (bald_dynamic.SharedObject (σ := σ))) dsos (UScalar.cast .Usize (stored k)) = ok dsos.val[k] := by
          have at_k : dsos.slice.val[k]? = some dsos.val[k] := List.getElem?_eq_getElem inside
          simp [alloc.vec.Vec.index,Slice.index_usize,place,at_k]
        refine (Straight.pass get _).trans ((Straight.pass (defines _ (List.getElem_mem inside)) _).trans ?_)
        rw [is]
        exact (Straight.pass (show core.option.Try.branch (some d) = ok (.Continue d) from rfl) _).trans rfl

end

/-! # With the functions of `bald-dynamic` -/

variable {σ : Type} [_root_.bald_dynamic.Foreign σ] [_root_.bald_dynamic.Calls σ]
open _root_.bald_dynamic (answer named asked doubled) in
open _root_.bald_dynamic.bald_dso_definitions in
/-- The names in a library's list are those that it defines, apart from names with `@@`. -/
theorem listed_answers {l : _root_.bald_dynamic.bald_dso_gnu_hash.Lookup} {k : KeyList} (listed : Listed l k) {text : Slice Std.U8} (clean : 0#u8 ∉ text.val)
    (single : doubled text.val = none) : text ∈ k.keys.val ↔ (answer l text.val).isSome := by
  have rows : text ∈ k.keys.val ↔ owners k.rows text.val ≠ [] := by
    have : k.rows.map (·.1) = k.keys.val := List.map_fst_zip (Nat.le_of_eq listed.paired.symm)
    unfold owners
    rw [Ne,List.map_eq_nil_iff,List.filter_eq_nil_iff,← this,List.mem_map]
    constructor
    · rintro ⟨r,mem,is⟩ all
      exact all r mem (by simp [is])
    · intro some_
      by_contra none_
      exact some_ fun r mem is => none_ ⟨r,mem,Slice.ext _ _ (by simpa using is)⟩
  have parts : owners k.rows text.val = (List.range l.syms.val.length).filter (HashedNames.default l text.val) ++ (List.range l.syms.val.length).filter (asked l text.val) := by
    rw [← listed.plain _ clean,← listed.versions _ clean]
    unfold owners
    rw [← List.map_append,← List.filter_append,List.take_append_drop]
  rw [rows,parts]
  unfold answer named HashedNames.choice
  rw [single,← List.head?_filter (p := asked l text.val)]
  generalize (List.range l.syms.val.length).filter (HashedNames.default l text.val) = defaults
  generalize (List.range l.syms.val.length).filter (asked l text.val) = versioned
  cases defaults with
  | nil => cases versioned <;> simp
  | cons x xs => cases h : (x::xs).find? (HashedNames.strong l) <;> simp

/-- The names that a library lists. -/
def listedNames (u : _root_.bald_dynamic.SharedObject (σ := σ)) : List (Slice Std.U8) :=
  (u.defs.source : Option (_root_.bald_dynamic.bald_dso_definitions.Source (σ := σ))).elim [] fun s => s.list.keys.val

/-- What the index needs of a library: it is as the parser returned it, `distinct` returns, which tells whether a name has two definitions, and a walk over
a `HashMap` meets each entry once. -/
structure Indexable (content : _root_.bald_dynamic.bald_dso_definitions.cell.MapCell (σ := σ) → Option (_root_.bald_dynamic.bald_dso_definitions.Map)) (u : _root_.bald_dynamic.SharedObject (σ := σ)) : Prop where
  parsed : ∃ s, _root_.bald_dynamic.bald_dso_definitions.Parsed content u.defs s ∧ ∃ b, _root_.bald_dynamic.bald_dso_definitions.Source.impl.exact s = ok b
  unedited : u.defs.edited = false
  entries : _root_.bald_dynamic.bald_dso_definitions.EachEntry σ

/-- **A walk over the keys of a library meets the names of its list**, whether Bald walks the list or, if a name has two definitions, a `HashMap`. -/
theorem listed_walks {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) {u : _root_.bald_dynamic.SharedObject (σ := σ)} (index : Indexable content u) :
    Walks (σ := Real σ) listedNames u := by
  obtain ⟨⟨s,parsed,b,exact_⟩,unedited,entries⟩ := index
  have names (q : Slice Std.U8) : q ∈ s.list.keys.val ↔ q ∈ listedNames u := by unfold listedNames; rw [parsed.source]; rfl
  cases b with
  | true =>
    obtain ⟨it,run,yields⟩ := _root_.bald_dynamic.bald_dso_definitions.keys_ok cells parsed.source unedited exact_
    exact ⟨it,s.list.keys.val,run,yields,names⟩
  | false =>
    obtain ⟨it,ks,run,yields,same⟩ := _root_.bald_dynamic.bald_dso_definitions.map_keys cells entries parsed exact_
    exact ⟨it,ks,run,yields,fun q => (same q).trans (names q)⟩

/-- **Whether Bald builds an index or not, it finds the same library and definition for a name.** -/
theorem index_same {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) {par} {v : alloc.vec.Vec (_root_.bald_dynamic.SharedObject (σ := σ))}
    {n : Std.Usize} {f : FirstDefinitions (σ := Real σ)} (made : FirstDefinitions.new (σ := Real σ) par v n = ok f) (few : v.val.length < 2^32)
    (large : 2^21 ≤ n.val * v.val.length → ∀ u ∈ v.val, Indexable content u)
    {text : Slice Std.U8} (clean : 0#u8 ∉ text.val) (hashes : ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) text = ok h) :
    f.dsos = v ∧ FirstDefinitions.get f text = FirstDefinitions.get ⟨v,none⟩ text := by
  classical
  by_cases size : n.val * v.val.length < 2^21
  · cases ParseRun.same ((small_new (σ := Real σ) par v n size).symm.trans made)
    exact ⟨rfl,rfl⟩
  replace large := large (by omega)
  have parsed := fun u mem => (large u mem).parsed.imp fun _ h => h.1
  obtain ⟨same,index⟩ := new_ok (σ := Real σ) rfl (fun u mem => listed_walks cells (large u mem)) made
  refine ⟨same,?_⟩
  subst same
  obtain ⟨h,hash⟩ := hashes
  have each (u) (mem : u ∈ f.dsos.val) : ∃ s, _root_.bald_dynamic.bald_dso_definitions.Parsed content u.defs s ∧
      ∃ record, _root_.bald_dynamic.SharedObject.definition u text = ok ((_root_.bald_dynamic.answer s.lookup text.val).map record) := by
    obtain ⟨s,is⟩ := parsed u mem
    obtain ⟨record,_,gives⟩ := _root_.bald_dynamic.definition_ok cells u s is
    exact ⟨s,is,record,gives text clean⟩
  let found (u : _root_.bald_dynamic.SharedObject (σ := σ)) : Option _root_.bald_dynamic.bald_dso_definitions.DsoSym :=
    if h : ∃ o, u.definition text = ok o then h.choose else none
  have defines (u) (mem : u ∈ f.dsos.val) : _root_.bald_dynamic.SharedObject.definition u text = ok (found u) := by
    obtain ⟨_,_,_,run⟩ := each u mem
    have e : ∃ o, u.definition text = ok o := ⟨_,run⟩
    rw [show found u = e.choose from dite_eq_left e]
    exact e.choose_spec
  refine same_get (σ := Real σ) index few (found := found) (fun {K T I} into dsos {it} start {xs} reads inside => ?_) defines fun single u mem => ?_
  · exact _root_.bald_dynamic.first_exact into dsos text start reads hash fun x at_ => defines _ (inside x at_)
  · obtain ⟨s,is,record,run⟩ := each u mem
    rw [← ParseRun.same (run.symm.trans (defines u mem)),Option.isSome_map]
    unfold listedNames
    rw [is.source]
    exact listed_answers is.listed clean single

#print axioms same_get
#print axioms listed_answers
#print axioms listed_walks
#print axioms index_same
end bald_dso_first_definition
