import ListedNeeds
import ProvidedVersions

/-! The versions of a whole output: the number of each dynamic symbol leads to the version that its own library gives it. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId GlobalId)
open bald_layout_types (VerNeed)
open PartialLoop (Gives)
open LoaderNames (closed)
open NumberedVersions (Says passed failed read_at)
open GlibcFeatures (Glibc relrVersion pltVersion)
open LinkedVersions (Rightly firm asked ofProvided ofAlias)
open ProvidedVersions (Provided Right chosen ownNumber wide)
namespace SymbolVersions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A library that the link names itself, and not only another library. -/
def direct (dsos : List (bald_dynamic.SharedObject (σ := σ))) (d : DsoId) : Bool :=
  match dsos[d.val]? with
  | some library => !(library.indirect || library.copied_dependency)
  | none => false

abbrev Wanted := Option (DsoId × Slice Std.U8)

/-- The versions of the other names of copied variables. GNU ld needs none of a library that only another library needs. -/
def heeded (dsos : List (bald_dynamic.SharedObject (σ := σ))) (lld : Bool) (o : Wanted) : Wanted :=
  if lld then o else o.filter fun a => direct dsos a.1

omit [Calls σ] in
/-- The loop over the versions of the aliases. -/
theorem filtered (aliases : versions.Aliases) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) :
    Gives (versions.Aliases.filter_providers versions.build_requirements.closure.Insts.CoreOpsFunctionFnTupleShared7SharedObjectBool aliases dsos ())
      fun r => r.records = aliases.records ∧ r.versions.val = aliases.versions.val.map (heeded dsos.val false) := by
  unfold versions.Aliases.filter_providers
  refine Gives.step fun ⟨iter,put⟩ into => ?_
  obtain ⟨rfl,rfl⟩ : (⟨aliases.versions.slice,0⟩ : core.slice.iter.IterMut Wanted) = iter ∧
      (fun it : core.slice.iter.IterMut Wanted => (⟨it.slice⟩ : alloc.vec.Vec Wanted)) = put := by
    simpa [alloc.vec.IntoIteratorMutVec.into_iter] using into
  refine Gives.step fun back ran => Gives.ret ⟨rfl,?_⟩
  change back.slice.val = _
  unfold versions.Aliases.filter_providers_loop at ran
  refine Gives.loops (fun x : core.slice.iter.IterMut Wanted × (core.slice.iter.IterMut Wanted → core.slice.iter.IterMut Wanted) =>
    x.1.slice.val = aliases.versions.val ∧ x.1.i ≤ aliases.versions.val.length ∧ ∀ im, im.slice.val.length = aliases.versions.val.length →
      (x.2 im).slice.val = (aliases.versions.val.take x.1.i).map (heeded dsos.val false) ++ im.slice.val.drop x.1.i)
    (post := fun b => b.slice.val = aliases.versions.val.map (heeded dsos.val false)) ?_ ⟨rfl,by simp,by simp⟩ _ ran
  rintro ⟨it,back⟩ ⟨same,within,puts⟩
  dsimp only at same within puts ⊢
  unfold versions.Aliases.filter_providers_loop.body core.slice.iter.IteratorIterMut.next
  have size : it.slice.len.val = aliases.versions.val.length := by rw [← same]; simp
  by_cases more : it.i < it.slice.len.val
  · rw [dite_eq_left more]
    have at_ : aliases.versions.val[it.i]? = some it.slice[it.i] := by
      rw [← same]; exact List.getElem?_eq_getElem (by simpa using more)
    generalize it.slice[it.i] = o at at_ ⊢
    simp only [bind_ok]
    have next : ∀ o', heeded dsos.val false o = o' → ∀ im : core.slice.iter.IterMut Wanted, im.slice.val.length = aliases.versions.val.length →
        (back { im with slice := im.slice.setAtNat it.i o' }).slice.val =
          (aliases.versions.val.take (it.i+1)).map (heeded dsos.val false) ++ im.slice.val.drop (it.i+1) := by
      intro o' is im len
      have lt : it.i < im.slice.val.length := by rw [len,← size]; exact more
      rw [puts _ (by simpa using len),List.take_add_one,at_,List.map_append,List.append_assoc]
      congr 1
      rw [show (im.slice.setAtNat it.i o').val = im.slice.val.set it.i o' by simp [Slice.setAtNat],List.drop_eq_getElem_cons (by simpa using lt)]
      simp [is,List.drop_set_of_lt]
    cases o with
    | none => exact Gives.ret ⟨same,show it.i + 1 ≤ _ by omega,next none rfl⟩
    | some a =>
      obtain ⟨d,v⟩ := a
      refine Gives.step fun i index => Gives.step fun library read => Gives.step fun keep called => ?_
      obtain rfl : UScalar.cast .Usize d = i := by simpa [bald_input_types.DsoId.index] using index
      have at_d := read_at _ read
      rw [wide] at at_d
      have keep_ : direct dsos.val d = keep := by
        unfold direct
        rw [at_d]
        simp only [versions.build_requirements.closure.Insts.CoreOpsFunctionFnTupleShared7SharedObjectBool.call] at called
        cases one : library.indirect <;> cases two : library.copied_dependency <;> simpa [one,two] using called
      cases keep with
      | true => exact Gives.ret ⟨same,show it.i + 1 ≤ _ by omega,next _ (by simp [heeded,Option.filter,keep_])⟩
      | false => exact Gives.ret ⟨same,show it.i + 1 ≤ _ by omega,next _ (by simp [heeded,Option.filter,keep_])⟩
  · rw [dite_eq_right more]
    simp only [bind_ok]
    refine Gives.ret ?_
    have : it.i = aliases.versions.val.length := by omega
    dsimp only
    rw [puts it (by rw [same]),this,List.take_length,← same,List.drop_length,List.append_nil]

/-- The number `n` leads the loader to the version `v` of the library `d`. -/
def Finds (table : List Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (needed : List VerNeed) (n : Std.U16) (d : DsoId) (v : Slice Std.U8) : Prop :=
  ∃ need ∈ needed, ∃ r ∈ need.auxes.val, r.index = n ∧ Says table r v ∧
    ∃ library, dsos[d.val]? = some library ∧ closed library.soname.slice <+: table.drop need.soname_off.val

/-- The loader refuses a library without this version. -/
def Strict (needed : List VerNeed) (n : Std.U16) : Prop := ∀ need ∈ needed, ∀ r ∈ need.auxes.val, r.index = n → r.flags = 0#u16

def symbolsOf (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (resolution : bald_resolve_types.Resolution (σ := σ))
    (effective : std.collections.hash.map.HashMap GlobalId bald_layout_dyn_select.EffectiveDynamic) (inputs : versions.RequirementInputs) : symbols.Symbols (σ := σ) :=
  ⟨inputs.lld,dsos,resolution,effective,inputs.definitions,inputs.export_node⟩

/-- The symbols without a version, so without the tables for versions. -/
def Bare (inputs : versions.RequirementInputs) (out : versions.Requirements) : Prop := out.needed.val = [] ∧ inputs.verdefs.val = []

/-- A symbol or another name of a copied variable has this version. -/
def Asks (dsos : List (bald_dynamic.SharedObject (σ := σ))) (s : symbols.Symbols (σ := σ)) (inputs : versions.RequirementInputs) (a : DsoId × Slice Std.U8) : Prop :=
  (∃ g ∈ inputs.dynsyms.val, Provided s g a.1 a.2) ∨ ∃ o ∈ inputs.aliases.versions.val, heeded dsos inputs.lld o = some a

/-- The versions that mark what the file uses. -/
def marks (inputs : versions.RequirementInputs) : List (List Nat) :=
  (if inputs.relr_glibc then [relrVersion] else []) ++ if inputs.mark_plt then [pltVersion] else []

/-- What `build_requirements` gives. `s` says where the symbols come from. -/
structure Versioned (table : List Std.U8) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (s : symbols.Symbols (σ := σ)) (inputs : versions.RequirementInputs)
    (out : versions.Requirements) : Prop where
  /-- A symbol of a library has the version that this library gives it. The numbers of the file's own versions are smaller.
  Only LLD lets the loader go on without the version, if no file has a strong reference. -/
  provided : ∀ (i : Nat) g d v, inputs.dynsyms.val[i]? = some g → Provided s g d v →
    ∃ n, out.symbols.val[i+1]? = some n ∧ max 1 inputs.verdefs.val.length < n.val ∧ Finds table dsos.val out.needed.val n d v ∧
      (firm s.lld s.resolution.globals.val g = true → Strict out.needed.val n)
  /-- Every other symbol has a number of the file's own. -/
  own : ∀ (i : Nat) g, inputs.dynsyms.val[i]? = some g → (∀ d v, ¬Provided s g d v) → ¬Bare inputs out →
    out.symbols.val[i+1]? = some (if s.lld = true ∧ chosen s g = some 0#u32 then 0#u16 else ownNumber s g)
  /-- The other names of copied variables come after the symbols. -/
  copied : ∀ (i : Nat) o, inputs.aliases.versions.val[i]? = some o → ¬Bare inputs out ∨ (heeded dsos.val inputs.lld o).isSome → ∃ n, out.symbols.val[1 + inputs.dynsyms.val.length + i]? = some n ∧
    match heeded dsos.val inputs.lld o with
    | some (d,v) => max 1 inputs.verdefs.val.length < n.val ∧ Finds table dsos.val out.needed.val n d v ∧ Strict out.needed.val n
    | none => n = 1#u16
  /-- The file needs a version only if something asks for it, or if it marks a feature of a glibc that the file needs. -/
  only_ : ∀ need ∈ out.needed.val, need.auxes.val ≠ [] ∧ ∀ r ∈ need.auxes.val, ∃ d v, Says table r v ∧
    (∃ library, dsos.val[d.val]? = some library ∧ closed library.soname.slice <+: table.drop need.soname_off.val) ∧
    (Asks dsos.val s inputs (d,v) ∨ v.val.map (·.val) ∈ marks inputs ∧ ∃ w, Asks dsos.val s inputs (d,w) ∧ Glibc id dsos.val (d,w))
  /-- No two records have the same number, and it is neither 1 nor one of the file's own. -/
  single : ∀ need ∈ out.needed.val, ∀ r ∈ need.auxes.val, max 1 inputs.verdefs.val.length < r.index.val ∧ r.index.val < 2^15 ∧
    ∀ need' ∈ out.needed.val, ∀ r' ∈ need'.auxes.val, r'.index = r.index → r' = r ∧
      ∃ library ∈ dsos.val, closed library.soname.slice <+: table.drop need.soname_off.val ∧ closed library.soname.slice <+: table.drop need'.soname_off.val
  /-- Each number is that of one version, and each version has one number. -/
  owner : ∃ who : Std.U16 → Option (DsoId × Slice Std.U8), (∀ n n' a, who n = some a → who n' = some a → n = n') ∧
    ∀ need ∈ out.needed.val, ∀ r ∈ need.auxes.val, ∃ a, who r.index = some a ∧ Says table r a.2 ∧
      (∃ library, dsos.val[a.1.val]? = some library ∧ closed library.soname.slice <+: table.drop need.soname_off.val) ∧
      (Asks dsos.val s inputs a ∨ a.2.val.map (·.val) ∈ marks inputs)
  /-- LLD asks each such library for each mark, GNU ld one of them. -/
  marked : ∀ mark ∈ marks inputs, ∀ d w, Asks dsos.val s inputs (d,w) → Glibc id dsos.val (d,w) →
    ∃ d' v n, v.val.map (·.val) = mark ∧ (inputs.lld = true → d' = d) ∧ Finds table dsos.val out.needed.val n d' v ∧ Strict out.needed.val n ∧
      ∃ w', Asks dsos.val s inputs (d',w') ∧ Glibc id dsos.val (d',w')
  bare : Bare inputs out → out.symbols.val = []
  /-- The first row is empty, and the numbers have one for each row. -/
  rows : ¬Bare inputs out → out.symbols.val[0]? = some 0#u16 ∧ out.symbols.val.length = 1 + inputs.dynsyms.val.length + inputs.aliases.versions.val.length
  aliases_ : out.copy_aliases = inputs.aliases.records

theorem partner {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ {i : Nat} {x : α}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y := by
  induction h with
  | nil => intro i x h; simp at h
  | cons one _ ih =>
    intro i x h
    cases i with
    | zero => obtain rfl : _ = x := by simpa using h
              exact ⟨_,rfl,one⟩
    | succ i => exact ih (by simpa using h)

omit [Calls σ] in
theorem finds_of {base : Nat} {start table : List Std.U8} {dsos : List (bald_dynamic.SharedObject (σ := σ))} {uses : needs.Uses (σ := σ) (Slice Std.U8)}
    {rows : List Std.U16} {needed : List VerNeed} {l : List (needs.Need (Slice Std.U8))} (is : ListedNeeds.Assigned id base start dsos uses rows needed table l)
    {d : DsoId} {v : Slice Std.U8} {firm : Bool} {n : Std.U16} (has : NumberedVersions.Has base l (d,v) firm n) :
    base ≤ n.val ∧ Finds table dsos needed n d v ∧ (firm = true → Strict needed n) := by
  obtain ⟨k,e,at_,version_,num,flags_⟩ := has
  obtain ⟨index,reads,need,hn,inside,library⟩ := is.leads k e at_
  rw [version_] at reads library
  refine ⟨by omega,⟨need,hn,e.record,inside,UScalar.eq_of_val_eq (by omega),reads,library⟩,fun firm_ need' hn' r hr same => ?_⟩
  obtain ⟨k',e',at_',rfl,-⟩ := (is.only_ need' hn').2 r hr
  have num' := (is.leads k' e' at_').1
  rw [same] at num'
  obtain rfl : k = k' := by omega
  obtain rfl := Option.some.inj (at_.symm.trans at_')
  exact flags_ firm_

/-- A symbol has one version. -/
theorem one_version {s : symbols.Symbols (σ := σ)} {g : GlobalId} {d d' : DsoId} {v v' : Slice Std.U8} (here : Provided s g d v) (there : Provided s g d' v') :
    d = d' ∧ v = v' := by
  obtain ⟨⟨x,x_,num⟩,o,g1,text,symbol,a,b,c,e,f,-⟩ := here
  obtain ⟨⟨x',x_',num'⟩,o',g1',text',symbol',a',b',c',e',f',-⟩ := there
  obtain rfl := Option.some.inj (x_.symm.trans x_')
  obtain rfl : d = d' := UScalar.eq_of_val_eq (by omega)
  obtain rfl := Option.some.inj (a.symm.trans a')
  obtain rfl := Option.some.inj (b.symm.trans b')
  obtain rfl : text = text' := by simpa using c.symm.trans c'
  obtain rfl : symbol = symbol' := by simpa using e.symm.trans e'
  exact ⟨rfl,Option.some.inj (f.symm.trans f')⟩

theorem required (par : bald_par.Par) (table : alloc.vec.Vec Std.U8) (dsos : Slice (bald_dynamic.SharedObject (σ := σ)))
    (resolution : bald_resolve_types.Resolution (σ := σ)) (effective : std.collections.hash.map.HashMap GlobalId bald_layout_dyn_select.EffectiveDynamic)
    (inputs : versions.RequirementInputs) (few : inputs.verdefs.val.length < 2^15) :
    Gives (versions.build_requirements par table dsos resolution effective inputs) fun r => ∀ out, r.1 = .Ok out →
      table.val <+: r.2.val ∧ Versioned r.2.val dsos (symbolsOf dsos resolution effective inputs) inputs out := by
  unfold versions.build_requirements
  refine Gives.step fun ⟨records,wanted⟩ filter => ?_
  obtain ⟨rfl,wanted_⟩ : records = inputs.aliases.records ∧ wanted.val = inputs.aliases.versions.val.map (heeded dsos.val inputs.lld) := by
    cases lld : inputs.lld with
    | true =>
      rw [lld] at filter
      obtain ⟨rfl,rfl⟩ : inputs.aliases.records = records ∧ inputs.aliases.versions = wanted := by simpa using filter
      exact ⟨rfl,by rw [show heeded dsos.val true = id from funext fun _ => rfl,List.map_id]⟩
    | false =>
      rw [lld] at filter
      obtain ⟨out,ran,eq⟩ := PartialLoop.bound (show (do
        let aliases ← versions.Aliases.filter_providers versions.build_requirements.closure.Insts.CoreOpsFunctionFnTupleShared7SharedObjectBool inputs.aliases dsos ()
        ok (aliases.records,aliases.versions)) = ok (records,wanted) from filter)
      obtain ⟨rfl,rfl⟩ : out.records = records ∧ out.versions = wanted := by simpa using eq
      exact filtered _ _ _ ran
  refine Gives.step fun provided ran => ?_
  have right := ProvidedVersions.versions_right (symbolsOf dsos resolution effective inputs) par inputs.dynsyms _ ran
  refine Gives.step fun named sub => Gives.step fun named16 cast_ => Gives.step fun features marks_ => ?_
  have marks_ := GlibcFeatures.features_right _ _ _ marks_
  have named_ : named16.val = inputs.verdefs.val.length - 1 := by
    obtain rfl : core.num.Usize.saturating_sub (Slice.len inputs.verdefs) 1#usize = named := by simpa [lift] using sub
    obtain rfl : UScalar.cast .U16 (core.num.Usize.saturating_sub (Slice.len inputs.verdefs) 1#usize) = named16 := by simpa [lift] using cast_
    have big := inputs.verdefs.len.hBounds
    have size : inputs.verdefs.len.val = inputs.verdefs.val.length := by simp
    have less : (core.num.Usize.saturating_sub (Slice.len inputs.verdefs) 1#usize).val = inputs.verdefs.val.length - 1 := by
      rw [← size]
      change (BitVec.ofNat _ (max 0 (inputs.verdefs.len.val - 1))).toNat = _
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    rw [UScalar.cast_val_eq,less]
    exact Nat.mod_eq_of_lt (by change _ < 2^16; omega)
  refine Gives.step fun ⟨result,table'⟩ ran => passed (fun ⟨symbols,needed⟩ good => ?_) fun e _ => ?_
  · obtain ⟨l,is⟩ := ListedNeeds.assigned VersionText.names_plain table dsos _ named16 _ (by
      have := right.length_eq
      simpa [alloc.vec.Vec.deref] using this) (by omega) _ ran symbols needed good
    set s := symbolsOf dsos resolution effective inputs with s_
    have deref {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
    have numbers := is.numbers
    simp only [deref,wanted_] at numbers
    have base_ : max 1 inputs.verdefs.val.length < 2 + named16.val := by omega
    have dyn : ∀ (i : Nat) g, inputs.dynsyms.val[i]? = some g → ∃ r n, provided.val[i]? = some r ∧ Right s g r ∧ symbols.val[i+1]? = some n ∧
        Rightly (2 + named16.val) l (ofProvided (firm s.lld s.resolution.globals.val g) r) n := by
      intro i g at_
      obtain ⟨r,at_r,right_⟩ := partner right at_
      obtain ⟨n,at_n,rightly⟩ := partner numbers (i := i+1) (x := ofProvided (firm s.lld s.resolution.globals.val g) r) (by
        have lt := (List.getElem?_eq_some_iff.1 at_r).1
        have lt' := (List.getElem?_eq_some_iff.1 at_).1
        rw [List.getElem?_append_left (by simp [asked,deref]; omega)]
        simp [asked,deref,List.getElem?_zipWith,at_r,at_,s_,symbolsOf])
      exact ⟨r,n,at_r,right_,at_n,rightly⟩
    have long : provided.val.length = inputs.dynsyms.val.length := right.length_eq.symm
    have found : ∀ (i : Nat) g d v, inputs.dynsyms.val[i]? = some g → Provided s g d v →
        ∃ n, symbols.val[i+1]? = some n ∧ max 1 inputs.verdefs.val.length < n.val ∧ Finds table'.val dsos.val needed.val n d v ∧
          (firm s.lld s.resolution.globals.val g = true → Strict needed.val n) := by
      intro i g d v at_ here
      obtain ⟨r,n,-,right_,at_n,rightly⟩ := dyn i g at_
      cases r with
      | Err e => exact absurd here (right_.1 d v)
      | Ok a =>
        obtain ⟨rfl,rfl⟩ := one_version here right_
        obtain ⟨ge,finds⟩ := finds_of is rightly
        exact ⟨n,at_n,by omega,finds⟩
    have asks : ∀ a, ListedNeeds.Used (⟨inputs.lld,provided.deref,inputs.dynsyms,resolution.globals.deref,wanted.deref,features⟩ : needs.Uses (σ := σ) (Slice Std.U8)) a ↔ Asks dsos.val s inputs a := by
      intro a
      unfold ListedNeeds.Used Asks
      simp only [deref,wanted_]
      refine or_congr ⟨fun h => ?_,fun ⟨g,hg,here⟩ => ?_⟩ ⟨fun h => ?_,fun ⟨o,ho,is_⟩ => ?_⟩
      · obtain ⟨g,hg,right_⟩ := (ListedNeeds.partners right).2 _ h
        exact ⟨g,hg,right_⟩
      · obtain ⟨r,hr,right_⟩ := (ListedNeeds.partners right).1 g hg
        cases r with
        | Err e => exact absurd here (right_.1 a.1 a.2)
        | Ok b =>
          obtain ⟨one,two⟩ := one_version here right_
          rw [show a = b from Prod.ext one two]; exact hr
      · exact List.mem_map.1 h
      · exact List.mem_map.2 ⟨o,ho,is_⟩
    have whole : ∀ out : versions.Requirements, out.needed = needed → out.copy_aliases = inputs.aliases.records →
        (Bare inputs out → out.symbols.val = []) → (¬Bare inputs out → out.symbols = symbols) →
        table.val <+: table'.val ∧ Versioned table'.val dsos s inputs out := by
      rintro ⟨_,rows,needed'⟩ rfl rfl bare full
      dsimp only at bare full
      refine ⟨is.grown,?_,?_,?_,?_,?_,?_,?_,bare,?_,rfl⟩
      · intro i g d v at_ here
        obtain ⟨n,at_n,ge,finds⟩ := found i g d v at_ here
        have some_ : ¬Bare inputs ⟨inputs.aliases.records,rows,needed'⟩ := fun h => by
          obtain ⟨⟨need,hn,-⟩,-⟩ := finds
          rw [h.1] at hn; cases hn
        dsimp only
        rw [full some_]
        exact ⟨n,at_n,ge,finds⟩
      · intro i g at_ nowhere some_
        dsimp only
        rw [full some_]
        obtain ⟨r,n,-,right_,at_n,rightly⟩ := dyn i g at_
        cases r with
        | Ok a => exact absurd right_ (nowhere a.1 a.2)
        | Err e =>
          obtain rfl : n = e := rightly
          rw [at_n,right_.2]
      · intro i o at_ some_
        obtain ⟨n,at_n,rightly⟩ := partner numbers (i := 1 + inputs.dynsyms.val.length + i) (x := ofAlias (heeded dsos.val inputs.lld o)) (by
          rw [List.getElem?_append_right (by simp [asked,deref,long]; omega)]
          simp [asked,deref,long,at_,show 1 + inputs.dynsyms.val.length + i - (inputs.dynsyms.val.length + 1) = i by omega])
        dsimp only
        cases h : heeded dsos.val inputs.lld o with
        | none =>
          rw [h] at rightly some_
          rw [full (some_.elim id fun h => by cases h)]
          exact ⟨n,at_n,rightly⟩
        | some a =>
          rw [h] at rightly
          obtain ⟨ge,finds⟩ := finds_of is rightly
          rw [full fun bare => by
            obtain ⟨⟨need,hn,-⟩,-⟩ := finds
            rw [bare.1] at hn; cases hn]
          exact ⟨n,at_n,by omega,finds.1,finds.2 rfl⟩
      · intro need hn
        obtain ⟨some_,all_⟩ := is.only_ need hn
        refine ⟨some_,fun r hr => ?_⟩
        obtain ⟨k,e,at_e,rfl,library⟩ := all_ r hr
        refine ⟨e.version.1,e.version.2,(is.leads k e at_e).2.1,library,?_⟩
        rcases is.reason e (List.mem_of_getElem? at_e) with h | ⟨mem,b,h,same,glibc⟩
        · exact .inl ((asks _).1 h)
        · refine .inr ⟨?_,b.2,?_,?_⟩
          · rw [marks,← marks_]; exact List.mem_map_of_mem mem
          · rw [← same]; exact (asks _).1 h
          · rw [← same]; exact glibc
      · intro need hn r hr
        obtain ⟨k,e,at_e,rfl,library,at_l,name_⟩ := (is.only_ need hn).2 r hr
        have num := (is.leads k e at_e).1
        have lt := (List.getElem?_eq_some_iff.1 at_e).1
        have few := is.few
        refine ⟨by omega,by omega,fun need' hn' r' hr' same => ?_⟩
        obtain ⟨k',e',at_e',rfl,library',at_l',name_'⟩ := (is.only_ need' hn').2 r' hr'
        have num' := (is.leads k' e' at_e').1
        rw [same] at num'
        obtain rfl : k = k' := by omega
        obtain rfl := Option.some.inj (at_e.symm.trans at_e')
        obtain rfl := Option.some.inj (at_l.symm.trans at_l')
        exact ⟨rfl,library,List.mem_of_getElem? at_l,name_,name_'⟩
      · refine ⟨fun n => if 2 + named16.val ≤ n.val then (l[n.val - (2 + named16.val)]?).map (·.version) else none,fun n n' a h h' => ?_,fun need hn r hr => ?_⟩
        · dsimp only at h h'
          split at h
          · split at h'
            · obtain ⟨e,at_e,v⟩ := Option.map_eq_some_iff.1 h
              obtain ⟨e',at_e',v'⟩ := Option.map_eq_some_iff.1 h'
              have := is.once _ _ e e' at_e at_e' (v.trans v'.symm)
              exact UScalar.eq_of_val_eq (by omega)
            · cases h'
          · cases h
        · obtain ⟨k,e,at_e,rfl,library⟩ := (is.only_ need hn).2 r hr
          have lead := is.leads k e at_e
          have num := lead.1
          refine ⟨e.version,?_,lead.2.1,library,?_⟩
          · dsimp only
            rw [ite_eq_left (by omega),show e.record.index.val - (2 + named16.val) = k by omega,at_e]; rfl
          · refine (is.reason e (List.mem_of_getElem? at_e)).imp (asks _).1 fun ⟨mem,_⟩ => ?_
            rw [marks,← marks_]; exact List.mem_map_of_mem mem
      · intro mark mem d w h glibc
        rw [marks,← marks_] at mem
        obtain ⟨v,hv,rfl⟩ := List.mem_map.1 mem
        obtain ⟨d',n,same,⟨b,used,d_,glibc'⟩,has⟩ := is.features v hv (d,w) ((asks _).2 h) glibc
        subst d_
        have finds := (finds_of is has).2
        exact ⟨b.1,v,n,rfl,same,finds.1,finds.2 rfl,b.2,(asks _).1 used,glibc'⟩
      · intro some_
        dsimp only
        rw [full some_]
        refine ⟨?_,?_⟩
        · obtain ⟨n,at_n,is_n⟩ := partner numbers (i := 0) (x := .inr 0#u16) rfl
          rw [at_n]; exact congrArg some is_n
        · rw [← numbers.length_eq]; simp [asked,deref,long]; omega
    refine Gives.step fun b none_ => ?_
    have none_ : b = decide (needed.val = []) := by
      simp only [alloc.vec.Vec.is_empty,ok.injEq] at none_
      rw [← none_]; simp
    by_cases no : needed.val = []
    · rw [show b = true by rw [none_]; exact decide_eq_true no]
      refine Gives.step fun b own_ => ?_
      have own_ : b = decide (inputs.verdefs.val = []) := by
        simp only [core.slice.Slice.is_empty,ok.injEq] at own_
        rw [← own_]; simp
      by_cases nobody : inputs.verdefs.val = []
      · rw [show b = true by rw [own_]; exact decide_eq_true nobody]
        refine Gives.step fun rows clear => Gives.ret fun out eq => ?_
        obtain rfl := core.result.Result.Ok.inj eq
        refine whole _ rfl rfl (fun _ => ?_) fun h => absurd ⟨no,nobody⟩ h
        have : (alloc.vec.Vec.new Std.U16) = rows := by simpa [alloc.vec.Vec.clear] using clear
        rw [← this]; rfl
      · rw [show b = false by rw [own_]; exact decide_eq_false nobody]
        refine Gives.ret fun out eq => ?_
        obtain rfl := core.result.Result.Ok.inj eq
        exact whole _ rfl rfl (fun h => absurd h.2 nobody) fun _ => rfl
    · rw [show b = false by rw [none_]; exact decide_eq_false no]
      refine Gives.ret fun out eq => ?_
      obtain rfl := core.result.Result.Ok.inj eq
      exact whole _ rfl rfl (fun h => absurd h.1 no) fun _ => rfl
  · exact Gives.step fun r1 err => Gives.ret fun _ h => absurd h (failed _ _ err _)

#print axioms filtered
#print axioms required
end SymbolVersions
