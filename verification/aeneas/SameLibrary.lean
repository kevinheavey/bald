import LinkLibraries
import FirstLibrary
import IndexedSearch
import DsoProvider

/-! Bald gives an undefined name the definition of the library from which the reference takes it. This joins three translations: how Bald binds names, how
it searches the libraries for one, and how it looks a name up in one library. -/
open Aeneas Aeneas.Std Result
open SystemLink (SharedFile Outlook)
namespace bald_resolve_bind_undefined
open bald_resolve_types (Global Definition)
open _root_.bald_dynamic (Looks Marks Of letters doubled)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- A library, a definition and the search, as the entries `dynamic` and `dso-first-definition` translate them. -/
abbrev Lib (σ : Type) [_root_.bald_dynamic.Foreign σ] := _root_.bald_dynamic.SharedObject (σ := σ)
abbrev Found := _root_.bald_dynamic.bald_dso_definitions.DsoSym
abbrev Search (σ : Type) [_root_.bald_dynamic.Foreign σ] := _root_.bald_dso_first_definition.FirstDefinitions (σ := _root_.bald_dso_first_definition.Real σ)

/-- One structure of Rust has two translations. This takes a value of the one to the other. -/
def record (d : Found) : bald_dso_definitions.DsoSym :=
  ⟨d.other,d.weak,d.«protected»,d.readonly,d.sym_type,d.first_version,d.shndx,d.size,d.value,d.version⟩

variable {τ : Type} [Foreign τ] [Calls τ] {σ : Type} [_root_.bald_dynamic.Foreign σ] [_root_.bald_dynamic.Calls σ]

/-- The search that the binder calls is the one that has a translation of its own. `library` says which library of the one translation is which of the other. -/
structure SameSearch (library : bald_dynamic.SharedObject (σ := τ) → Lib σ) where
  search : bald_dso_first_definition.FirstDefinitions (σ := τ) → Search σ
  made : ∀ {par v} {n : Std.Usize} {first}, bald_dso_first_definition.FirstDefinitions.new par v n = ok first →
    ∃ w, w.val = v.val.map library ∧ _root_.bald_dso_first_definition.FirstDefinitions.new (σ := _root_.bald_dso_first_definition.Real σ) par w n = ok (search first)
  asked : ∀ first n, bald_dso_first_definition.FirstDefinitions.get first n = (do
    let o ← _root_.bald_dso_first_definition.FirstDefinitions.get (search first) n
    ok (o.map fun x => (x.1,record x.2)))

/-- What the search returns: no library if none supplies the name, and otherwise the first that does, with its place and its definition. The
definition is about the symbol that the reference takes, or it is the definition of a version, which the reference leaves out. -/
def Supplied (libs : List (Lib σ)) (files : List SharedFile) (o : Outlook) (n : String) : Option (Std.Usize × Found) → Prop
  | none => ∀ file ∈ files, file.supplier o n = none
  | some (k,d) => ∃ u file, libs[k.val]? = some u ∧ files[k.val]? = some file ∧ (∀ file' ∈ files.take k.val, file'.supplier o n = none) ∧
      (Marks file d n ∨ ∃ s, file.supplier o n = some s ∧ Of u file d s)

/-- The search returns if each library answers. -/
theorem search_returns (f : Search σ) (plain : f.index = none) (n : Slice Std.U8) (hashes : ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) n = ok h)
    (answers : ∀ u ∈ f.dsos.val, ∃ o, u.definition n = ok o) :
    ∃ out, _root_.bald_dso_first_definition.FirstDefinitions.get f n = ok out ∧ (f.dsos.val = [] → out = none) := by
  classical
  obtain ⟨h,hash⟩ := hashes
  obtain ⟨I,inst,it,ys,ask,numbered,reads⟩ := _root_.bald_dso_first_definition.asks f n plain
  let found (u : Lib σ) : Option Found := if h : ∃ o, u.definition n = ok o then h.choose else none
  have defines : ∀ x ∈ ys, x.2.definition n = ok (found x.2) := by
    intro x mem
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    have e := answers x.2 (List.mem_of_getElem? (numbered.2 i x at_).2)
    rw [show found x.2 = e.choose from dite_eq_left e]
    exact e.choose_spec
  refine ⟨_,ask.trans (_root_.bald_dynamic.first_exact (core.iter.traits.collect.IntoIterator.Blanket inst) it n rfl reads hash defines),fun none_ => ?_⟩
  have : ys = [] := List.length_eq_zero_iff.mp (by rw [numbered.1,none_]; rfl)
  rw [this]; rfl

/-- The first of these libraries that defines the name, with its place and its definition, or nothing if none does. -/
def FirstOf (libs : List (Lib σ)) (n : Slice Std.U8) : Option (Std.Usize × Found) → Prop
  | none => ∀ u ∈ libs, _root_.bald_dynamic.SharedObject.definition (σ := σ) u n = ok none
  | some (k,d) => ∃ u, libs[k.val]? = some u ∧ _root_.bald_dynamic.SharedObject.definition (σ := σ) u n = ok (some d) ∧ ∀ v ∈ libs.take k.val, _root_.bald_dynamic.SharedObject.definition (σ := σ) v n = ok none

/-- What the search returns, by what each library defines. -/
theorem search_first (f : Search σ) (plain : f.index = none) (n : Slice Std.U8) (hashes : ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) n = ok h)
    (answers : ∀ u ∈ f.dsos.val, ∃ o, _root_.bald_dynamic.SharedObject.definition (σ := σ) u n = ok o) {out} (ran : _root_.bald_dso_first_definition.FirstDefinitions.get f n = ok out) :
    FirstOf f.dsos.val n out := by
  classical
  obtain ⟨h,hash⟩ := hashes
  obtain ⟨I,inst,it,ys,ask,numbered,reads⟩ := _root_.bald_dso_first_definition.asks f n plain
  have total (u : Lib σ) (mem : u ∈ f.dsos.val) : ∃ x ∈ ys, x.2 = u := by
    obtain ⟨i,inside,is⟩ := List.mem_iff_getElem.mp mem
    have low : i < ys.length := by rw [numbered.1]; exact inside
    have := (numbered.2 i ys[i] (List.getElem?_eq_getElem low)).2
    rw [List.getElem?_eq_getElem inside,is] at this
    exact ⟨ys[i],List.getElem_mem low,(Option.some.inj this).symm⟩
  let found (u : Lib σ) : Option Found := if h : ∃ o, _root_.bald_dynamic.SharedObject.definition (σ := σ) u n = ok o then h.choose else none
  have defines (u : Lib σ) (mem : u ∈ f.dsos.val) : _root_.bald_dynamic.SharedObject.definition (σ := σ) u n = ok (found u) := by
    have e := answers u mem
    rw [show found u = e.choose from dite_eq_left e]
    exact e.choose_spec
  have within (x) (mem : x ∈ ys) : x.2 ∈ f.dsos.val := by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    exact List.mem_of_getElem? (numbered.2 i x at_).2
  have is := ParseRun.same (ran.symm.trans (ask.trans (_root_.bald_dynamic.first_exact (core.iter.traits.collect.IntoIterator.Blanket inst) it n rfl reads hash
    fun x mem => defines x.2 (within x mem))))
  cases out with
  | none =>
    intro u mem
    obtain ⟨x,at_,rfl⟩ := total u mem
    have := List.findSome?_eq_none_iff.mp is.symm x at_
    exact (defines _ mem).trans (congrArg ok (by simpa using this))
  | some r =>
    obtain ⟨before,x,after,split_,own,early⟩ := List.findSome?_eq_some_iff.mp is.symm
    obtain ⟨d,yes,rfl⟩ := Option.map_eq_some_iff.mp own
    have place := numbered.2 before.length x (by simp [split_])
    have number : x.1.val = before.length := by omega
    refine ⟨x.2,number ▸ place.2,(defines _ (within x (by simp [split_]))).trans (congrArg ok yes),fun v mem => ?_⟩
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_take] at at_
    split at at_
    · rename_i less
      have low : j < before.length := by omega
      have own := (numbered.2 j before[j] (by rw [split_,List.getElem?_append_left low,List.getElem?_eq_getElem low])).2
      obtain rfl := Option.some.inj (own.symm.trans at_)
      have := early _ (List.getElem_mem low)
      exact (defines _ (List.mem_of_getElem? at_)).trans (congrArg ok (by simpa using this))
    · cases at_

/-- The library that the search takes is the one that the reference takes. -/
theorem search_supplied (f : Search σ) (plain : f.index = none) {files : List SharedFile} (looks : List.Forall₂ (fun u file => Looks u file) f.dsos.val files)
    {n : Slice Std.U8} (clean : 0#u8 ∉ n.val) (single : doubled n.val = none) (hashes : ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) n = ok h)
    {o : Outlook} (free : letters n.val ∉ o.supplied) {out} (ran : _root_.bald_dso_first_definition.FirstDefinitions.get f n = ok out) :
    Supplied f.dsos.val files o (letters n.val) out := by
  obtain ⟨h,hash⟩ := hashes
  obtain ⟨I,inst,it,ys,ask,numbered,reads⟩ := _root_.bald_dso_first_definition.asks f n plain
  have each : List.Forall₂ (fun x file => Looks x.2 file) ys files := by
    refine List.forall₂_iff_get.mpr ⟨numbered.1.trans looks.length_eq,fun i h1 h2 => ?_⟩
    have here := (numbered.2 i ys[i] (List.getElem?_eq_getElem h1)).2
    obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp here
    have := (List.forall₂_iff_get.mp looks).2 i inside h2
    rwa [List.get_eq_getElem,is] at this
  rcases _root_.bald_dynamic.first_provider (core.iter.traits.collect.IntoIterator.Blanket inst) it rfl reads each clean single hash free with
    ⟨run,no⟩ | ⟨k,x,file,d,at_,there,run,before,is⟩
  · cases ParseRun.same (ran.symm.trans (ask.trans run)); exact no
  · cases ParseRun.same (ran.symm.trans (ask.trans run))
    have place := numbered.2 k x at_
    have number : x.1.val = k := by omega
    exact ⟨x.2,file,number ▸ place.2,number ▸ there,number ▸ before,is⟩

/-- **Bald binds an undefined name to the first library that defines it.** In a real link in either mode, let `g` be a visible global with an ordinary name that no
object defines. If no library defines the name, it stays open. From 2^21 questions on, one for each name and library, Bald builds an index of all names.
Only this needs `Indexable`. -/
theorem bound_library {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) {library : bald_dynamic.SharedObject (σ := τ) → Lib σ} (joined : SameSearch library) {rules : bind.Rules} (usual : Usual rules)
    {par inputs} {names markers : Slice (Slice Std.U8)} {a a' : around.Around (σ := τ)}
    (made : around.Around.new par inputs names markers = ok a)
    (few : inputs.dsos.val.length + 1 < 2^32) (proper : ∀ n ∈ names.val, 0#u8 ∉ n.val)
    (large : 2^21 ≤ names.val.length * inputs.dsos.val.length → ∀ u ∈ inputs.dsos.val, _root_.bald_dso_first_definition.Indexable content (library u))
    (hashes : ∀ n ∈ names.val, ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) n = ok h)
    (answers : ∀ u ∈ inputs.dsos.val, ∀ n ∈ names.val, ∃ o, (library u).definition n = ok o)
    {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup) {gs gs' : Slice (Global (σ := τ))} {out out'}
    (listed : ∀ (k i : Nat) g n, (undefined.val.map (·.val))[k]? = some i → gs.val[i]? = some g → bald_resolve_types.Global.impl.name g = ok n →
      names.val[k]? = some n)
    (ran : bind.bind_all real rules a gs undefined out = ok (gs',out',a'))
    {i : Nat} {g g'} (was : gs.val[i]? = some g) (now : gs'.val[i]? = some g') (open_ : i ∈ undefined.val.map (·.val)) (ordinary : Ordinary g)
    (visible : g.visibility = 0#u8) :
    ∃ n ∈ names.val, ∃ h, bald_resolve_types.Global.impl.name g = ok n ∧ Asked rules g h ∧
      (((∀ u ∈ inputs.dsos.val, (library u).definition n = ok none) ∧ Open_ rules g g'.def) ∨
      ∃ (k : Nat) (u : bald_dynamic.SharedObject (σ := τ)) (d : Found) (source : Std.U32) (weak : Bool), inputs.dsos.val[k]? = some u ∧ (library u).definition n = ok (some d) ∧
        (∀ v ∈ inputs.dsos.val.take k, (library v).definition n = ok none) ∧
        g'.def = .Dynamic source (importType (record d)) d.size weak ∧ source.val = k+1 ∧ Weakly inputs.symbols.ld_lld h.strong d.weak weak) := by
  classical
  -- The search, whatever `new` returns.
  let f : Search σ := ⟨.from (inputs.dsos.val.map library) (by rw [List.length_map]; exact inputs.dsos.property),none⟩
  have libs : f.dsos.val = inputs.dsos.val.map library := Slice.from_val _ _
  have total (n : Slice Std.U8) (mem : n ∈ names.val) := search_returns f rfl n (hashes n mem) (by
    rw [libs]
    intro u at_
    obtain ⟨v,there,rfl⟩ := List.mem_map.mp at_
    exact answers v there n mem)
  let found (n : Slice Std.U8) : Option (Std.Usize × Found) :=
    if h : ∃ out, _root_.bald_dso_first_definition.FirstDefinitions.get f n = ok out then h.choose else none
  have is_found (n : Slice Std.U8) (mem : n ∈ names.val) : _root_.bald_dso_first_definition.FirstDefinitions.get f n = ok (found n) := by
    have e := (total n mem).imp fun _ h => h.1
    rw [show found n = e.choose from dite_eq_left e]
    exact e.choose_spec
  have count : (Slice.len names).val = names.val.length := by simp
  have all := real_linked usual made (found := fun n => (found n).map fun x => (x.1,record x.2))
    (fun v first whole new_ n mem => by
      obtain ⟨w,same_,new_⟩ := joined.made new_
      have one : w = f.dsos := by
        have e := Slice.ext w.slice f.dsos.slice (by
          show w.val = f.dsos.val
          rw [libs,← whole]; exact same_)
        cases w
        exact congrArg _ e
      have long : w.val.length = inputs.dsos.val.length := by rw [same_,List.length_map,whole]
      have gets := (_root_.bald_dso_first_definition.index_same cells new_ (by omega) (fun size u at_ => by
        rw [count,long] at size
        rw [same_,whole] at at_
        obtain ⟨v,there,rfl⟩ := List.mem_map.mp at_
        exact large size v there) (proper n mem) (hashes n mem)).2
      rw [joined.asked,gets,one,show (⟨f.dsos,none⟩ : Search σ) = f from rfl,is_found n mem]
      exact Straight.pass rfl _)
    (fun empty n mem => by
      obtain ⟨out,run,none_⟩ := total n mem
      have := ParseRun.same ((is_found n mem).symm.trans run)
      show Option.map _ (found n) = none
      rw [this,none_ (by rw [libs,empty]; rfl)]; rfl)
    once listed ran
  obtain ⟨n,h,o,named,asked,offered,has,no⟩ := ((all.2 i g g' was now).2 open_ ordinary).visible visible
  obtain ⟨p,at_⟩ := List.mem_iff_getElem?.mp open_
  have mem : n ∈ names.val := List.mem_of_getElem? (listed p i g n at_ was named)
  refine ⟨n,mem,h,named,asked,?_⟩
  have first := search_first f rfl n (hashes n mem) (by
    rw [libs]
    intro u at_
    obtain ⟨v,there,rfl⟩ := List.mem_map.mp at_
    exact answers v there n mem) (is_found n mem)
  cases which : found n with
  | none =>
    rw [which] at first offered
    exact .inl ⟨fun u at_ => first _ (by rw [libs]; exact List.mem_map_of_mem at_),no offered⟩
  | some x =>
    obtain ⟨k,d⟩ := x
    rw [which] at first offered
    obtain ⟨weak,given,weakly⟩ := offered
    obtain ⟨u,lib,own,before⟩ := first
    rw [libs,List.getElem?_map] at lib
    obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp lib
    refine .inr ⟨k.val,v,d,_,weak,there,own,fun w at_ => before _ (by rw [libs,← List.map_take]; exact List.mem_map_of_mem at_),has _ given,?_,weakly⟩
    have inside := (List.getElem?_eq_some_iff.mp there).1
    show (BitVec.ofNat 32 (k.val+1)).toNat = k.val+1
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- **Both linkers take an undefined name from the same library.** In a real link in either mode, let `g` be a visible global with an ordinary name that no
object defines, and let `files` be the libraries as the reference reads them. If one of them supplies the name, Bald binds it to the first that does. Otherwise it stays open.
From 2^21 questions on, one for each name and library, Bald builds an index of all names. Only this needs `Indexable`. -/
theorem same_library_any {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) {library : bald_dynamic.SharedObject (σ := τ) → Lib σ} (joined : SameSearch library) {rules : bind.Rules} (usual : Usual rules)
    {par inputs} {names markers : Slice (Slice Std.U8)} {a a' : around.Around (σ := τ)}
    (made : around.Around.new par inputs names markers = ok a)
    (few : inputs.dsos.val.length + 1 < 2^32) (proper : ∀ n ∈ names.val, 0#u8 ∉ n.val)
    (large : 2^21 ≤ names.val.length * inputs.dsos.val.length → ∀ u ∈ inputs.dsos.val, _root_.bald_dso_first_definition.Indexable content (library u))
    {files : List SharedFile} (looks : List.Forall₂ (fun u file => Looks (library u) file) inputs.dsos.val files)
    (hashes : ∀ n ∈ names.val, ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) n = ok h)
    (answers : ∀ u ∈ inputs.dsos.val, ∀ n ∈ names.val, ∃ o, (library u).definition n = ok o)
    {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup) {gs gs' : Slice (Global (σ := τ))} {out out'}
    (listed : ∀ (k i : Nat) g n, (undefined.val.map (·.val))[k]? = some i → gs.val[i]? = some g → bald_resolve_types.Global.impl.name g = ok n →
      names.val[k]? = some n)
    (ran : bind.bind_all real rules a gs undefined out = ok (gs',out',a'))
    {i : Nat} {g g'} (was : gs.val[i]? = some g) (now : gs'.val[i]? = some g') (open_ : i ∈ undefined.val.map (·.val)) (ordinary : Ordinary g)
    (visible : g.visibility = 0#u8) (o : Outlook) :
    ∃ n h, bald_resolve_types.Global.impl.name g = ok n ∧ Asked rules g h ∧ (0#u8 ∉ n.val → doubled n.val = none → letters n.val ∉ o.supplied →
      ((∀ file ∈ files, file.supplier o (letters n.val) = none) ∧ Open_ rules g g'.def) ∨
      ∃ (k : Nat) (u : bald_dynamic.SharedObject (σ := τ)) (file : SharedFile) (d : Found) (source : Std.U32) (weak : Bool), inputs.dsos.val[k]? = some u ∧ files[k]? = some file ∧
        (∀ file' ∈ files.take k, file'.supplier o (letters n.val) = none) ∧
        g'.def = .Dynamic source (importType (record d)) d.size weak ∧ source.val = k+1 ∧ Weakly inputs.symbols.ld_lld h.strong d.weak weak ∧
        (Marks file d (letters n.val) ∨ ∃ s, file.supplier o (letters n.val) = some s ∧ Of (library u) file d s)) := by
  obtain ⟨n,_,h,named,asked,is⟩ := bound_library cells joined usual made few proper large hashes answers once listed ran was now open_ ordinary visible
  refine ⟨n,h,named,asked,fun clean single free => ?_⟩
  -- A library without a definition doesn't supply the name.
  have quiet (l : List (bald_dynamic.SharedObject (σ := τ))) (fs : List SharedFile) (each : List.Forall₂ (fun u file => Looks (library u) file) l fs)
      (none_ : ∀ u ∈ l, (library u).definition n = ok none) : ∀ file ∈ fs, file.supplier o (letters n.val) = none := by
    induction each with
    | nil => simp
    | cons look _ ih =>
      refine List.forall_mem_cons.mpr ⟨?_,ih fun u mem => none_ u (List.mem_cons_of_mem _ mem)⟩
      rcases _root_.bald_dynamic.looked_up look clean single free with ⟨_,no⟩ | ⟨d,run,_⟩
      · exact no
      · cases ParseRun.same ((none_ _ (by simp)).symm.trans run)
  rcases is with ⟨none_,left⟩ | ⟨k,u,d,source,weak,lib,own,before,is,number,weakly⟩
  · exact .inl ⟨quiet _ _ looks none_,left⟩
  · have low := (List.getElem?_eq_some_iff.mp lib).1
    have low' : k < files.length := by rw [← looks.length_eq]; exact low
    have look := (List.forall₂_iff_get.mp looks).2 k low low'
    rw [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp lib).2] at look
    refine .inr ⟨k,u,files[k],d,source,weak,lib,List.getElem?_eq_getElem low',quiet _ _ (List.forall₂_take k looks) before,is,number,weakly,?_⟩
    rcases _root_.bald_dynamic.looked_up look clean single free with ⟨run,_⟩ | ⟨d',run,what⟩
    · cases ParseRun.same (own.symm.trans run)
    · cases ParseRun.same (own.symm.trans run)
      exact what

/-- The same in GNU mode. -/
theorem same_library {content} (cells : _root_.bald_dynamic.bald_dso_definitions.Cells σ content) {library : bald_dynamic.SharedObject (σ := τ) → Lib σ} (joined : SameSearch library) {rules : bind.Rules} (usual : Usual rules)
    (gnu : rules.symbols.ld_lld = false) {par inputs} {names markers : Slice (Slice Std.U8)} {a a' : around.Around (σ := τ)}
    (made : around.Around.new par inputs names markers = ok a) (gnu' : inputs.symbols.ld_lld = false)
    (few : inputs.dsos.val.length + 1 < 2^32) (proper : ∀ n ∈ names.val, 0#u8 ∉ n.val)
    (large : 2^21 ≤ names.val.length * inputs.dsos.val.length → ∀ u ∈ inputs.dsos.val, _root_.bald_dso_first_definition.Indexable content (library u))
    {files : List SharedFile} (looks : List.Forall₂ (fun u file => Looks (library u) file) inputs.dsos.val files)
    (hashes : ∀ n ∈ names.val, ∃ h, _root_.bald_dynamic.bald_elf_hash.gnu_hash (σ := σ) n = ok h)
    (answers : ∀ u ∈ inputs.dsos.val, ∀ n ∈ names.val, ∃ o, (library u).definition n = ok o)
    {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup) {gs gs' : Slice (Global (σ := τ))} {out out'}
    (listed : ∀ (k i : Nat) g n, (undefined.val.map (·.val))[k]? = some i → gs.val[i]? = some g → bald_resolve_types.Global.impl.name g = ok n →
      names.val[k]? = some n)
    (ran : bind.bind_all real rules a gs undefined out = ok (gs',out',a'))
    {i : Nat} {g g'} (was : gs.val[i]? = some g) (now : gs'.val[i]? = some g') (open_ : i ∈ undefined.val.map (·.val)) (ordinary : Ordinary g)
    (visible : g.visibility = 0#u8) (o : Outlook) :
    ∃ n, bald_resolve_types.Global.impl.name g = ok n ∧ (0#u8 ∉ n.val → doubled n.val = none → letters n.val ∉ o.supplied →
      ((∀ file ∈ files, file.supplier o (letters n.val) = none) ∧ Open_ rules g g'.def) ∨
      ∃ (k : Nat) (u : bald_dynamic.SharedObject (σ := τ)) (file : SharedFile) (d : Found) (source : Std.U32), inputs.dsos.val[k]? = some u ∧ files[k]? = some file ∧
        (∀ file' ∈ files.take k, file'.supplier o (letters n.val) = none) ∧
        g'.def = .Dynamic source (importType (record d)) d.size (decide (g.strong = 0#u32)) ∧ source.val = k+1 ∧
        (Marks file d (letters n.val) ∨ ∃ s, file.supplier o (letters n.val) = some s ∧ Of (library u) file d s)) := by
  obtain ⟨n,h,named,asked,is⟩ := same_library_any cells joined usual made few proper large looks hashes answers once listed ran was now open_ ordinary visible o
  obtain rfl : h = g := asked.resolve_right fun x => by rw [gnu] at x; cases x.1
  refine ⟨n,named,fun clean single free => (is clean single free).imp id ?_⟩
  rintro ⟨k,u,file,d,source,weak,lib,own,before,is,number,weakly,what⟩
  rw [gnu'] at weakly
  exact ⟨k,u,file,d,source,lib,own,before,weakly.gnu ▸ is,number,what⟩

/-! # What the reference chooses -/

/-- The libraries that take part in the reference's link, in their order. -/
def libraries (es : List SystemLink.Entered) : List SharedFile := es.filterMap fun | .shared l _ => some l | _ => none

/-- The reference leaves a name open if no library has it. -/
theorem owner_open {q : SystemLink.Request} {inputs : List SystemLink.Input} {c : SystemLink.Choosing} {es : List SystemLink.Entered} (chosen : q.Chooses inputs c es)
    {n : String} (script : n ∉ q.assigned) (objects : ∀ a b lost, SystemLink.Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n)
    (no : ∀ file ∈ libraries es, file.supplier q.supplied n = none) : c.owner n = (.undefined,false) := by
  rcases chosen.provider script objects with ⟨_,is⟩ | ⟨before,l,s,after,i,k,all,_,has,_⟩
  · exact is
  · have : l ∈ libraries es := List.mem_filterMap.mpr ⟨_,by rw [all]; exact List.mem_append_right _ List.mem_cons_self,rfl⟩
    rw [no l this] at has; cases has

/-- The reference takes the first library that has the name, and its first symbol there. -/
theorem owner_first {q : SystemLink.Request} {inputs : List SystemLink.Input} {c : SystemLink.Choosing} {es : List SystemLink.Entered} (chosen : q.Chooses inputs c es)
    {n : String} (script : n ∉ q.assigned) (objects : ∀ a b lost, SystemLink.Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n)
    {k : Nat} {file : SharedFile} {s : Nat} (at_ : (libraries es)[k]? = some file) (before : ∀ file' ∈ (libraries es).take k, file'.supplier q.supplied n = none)
    (has : file.supplier q.supplied n = some s) : ∃ j, c.libraries[j]? = some file ∧ c.owner n = (.shared j s,false) := by
  rcases chosen.provider script objects with ⟨no,_⟩ | ⟨front,l,t,after,i,j,all,first,own,lib,is⟩
  · obtain ⟨x,mem,is⟩ := List.mem_filterMap.mp (List.mem_of_getElem? at_)
    cases x with
    | object => cases is
    | shared l t => cases is; rw [no _ _ mem] at has; cases has
  · have split_ : libraries es = libraries front ++ l :: libraries after := by simp [libraries,all]
    have none_ (f : SharedFile) (mem : f ∈ libraries front) : f.supplier q.supplied n = none := by
      obtain ⟨x,mem,is⟩ := List.mem_filterMap.mp mem
      cases x with
      | object => cases is
      | shared l t => cases is; exact first _ _ mem
    rcases Nat.lt_trichotomy k (libraries front).length with less | same_ | more
    · rw [split_,List.getElem?_append_left less] at at_
      rw [none_ _ (List.mem_of_getElem? at_)] at has; cases has
    · rw [split_,same_,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at at_
      cases at_
      rw [own] at has; cases has
      exact ⟨j,lib,is⟩
    · have : l ∈ (libraries es).take k := by
        rw [split_,List.take_append,List.take_of_length_le (Nat.le_of_lt more)]
        refine List.mem_append_right _ ?_
        obtain ⟨m,m_⟩ : ∃ m, k - (libraries front).length = m+1 := ⟨k - (libraries front).length - 1,by omega⟩
        rw [m_]; exact List.mem_cons_self
      rw [before l this] at own; cases own

#print axioms search_returns
#print axioms owner_open
#print axioms owner_first
#print axioms search_supplied
#print axioms same_library
#print axioms same_library_any
#print axioms search_first
#print axioms bound_library
end bald_resolve_bind_undefined
