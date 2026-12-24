import CommandNamed

/-! Options about warnings and exports, which Bald's `request` notes for the parser. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandRead CommandNamed
open bald_args_tables.request (Request)
namespace CommandRequests
variable {σ : Type} [Foreign σ]

/-- What the reference does for the options in `requests`. -/
def answered : Request → State → State
  | .Quiet, s => s.missing ({· with quiet := true})
  | .FatalWarnings on, s => s.missing ({· with fatal := on})
  | .ListData, s => (s.listed []).loading ({· with exportData := true})
  | .ListCppNew, s => s.listed ["_Znw*","_Zna*","_Zdl*","_Zda*"]
  | .ListCppTypeinfo, s => s.listed ["_ZTI*","_ZTS*"]

local macro "long " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ => read_switch (n := $n) _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)

theorem read_request {w : String} {o} (h : (w,o) ∈ requests) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = parse (answered o (noted s n)) rest := by
  simp only [requests,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · exact ⟨_,fun _ _ => read_short_switch (w := "-w") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "no-warnings"
  · long "fatal-warnings"
  · long "no-fatal-warnings"
  · long "dynamic-list-data"
  · long "dynamic-list-cpp-new"
  · long "dynamic-list-cpp-typeinfo"

/-- The value names one thing. Bald sends a list of archives, or an empty one, to other handlers. -/
def fine (w x : String) : Prop :=
  w = "--exclude-libs" → x ≠ "" ∧ 44 ∉ x.toByteArray.data.toList ∧ 58 ∉ x.toByteArray.data.toList

instance (w x : String) : Decidable (fine w x) := inferInstanceAs (Decidable (_ → _))

/-- What the reference does for the options in `askers`. -/
def asked (w : String) (s : State) (x : String) : LinkObjects.ResultOf State :=
  if w = "--version-script" then do
    if s.job.loading.versionScript.isSome then invalid "only one version script is supported"
    return s.loading ({· with versionScript := some x})
  else if w = "--dynamic-list" then pure (s.loading fun l => {l with lists := l.lists ++ [(x,true)]})
  else if w = "--export-dynamic-symbol-list" then pure (s.loading fun l => {l with lists := l.lists ++ [(x,false)]})
  else if w = "--exclude-libs" then pure (s.finishing fun o => {o with excludeLibs := o.excludeLibs ++ [x]})
  else pure (s.loading fun l => {l with exports := l.exports ++ [x]})

theorem absent {c : Char} {b : UInt8} {x : String} (one : (String.singleton c).toByteArray.data.toList = [b])
    (h : b ∉ x.toByteArray.data.toList) : c ∉ x.toList := by
  intro m
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  have e : x = String.ofList l ++ String.singleton c ++ String.ofList r := String.toList_inj.mp (by simp [e])
  apply h
  rw [e,String.toByteArray_append,String.toByteArray_append,ByteArray.data_append,ByteArray.data_append,Array.toList_append,
    Array.toList_append,one]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

theorem unsplit {p : Char → Bool} {xs : List Char} (h : ∀ c ∈ xs, p c = false) : xs.splitOnP p = [xs] := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.splitOnP_cons_eq_ite_modifyHead,h c List.mem_cons_self,ih fun c m => h c (List.mem_cons_of_mem _ m)]
    rfl

local macro "whole " n:term : tactic => `(tactic| (refine ⟨$n,fun s x rest _ => ?_⟩
                                                   refine (fun one => ⟨one,(read_long (n := $n) _ _ rfl (by decide +kernel)
                                                     (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
                                                     (by decide +kernel)).trans one⟩) ?_
                                                   exact (read_valued (n := $n) _ _ (by decide +kernel) (by decide +kernel)
                                                     (by decide +kernel) (by decide +kernel) rfl).trans rfl))

theorem read_asked {w : String} (h : w ∈ askers) : ∃ n, ∀ (s : State) (x : String) (rest : List String), fine w x →
    parse s (w::x::rest) = asked w (noted s n) x >>= (parse · rest) ∧
    parse s ((w ++ "=" ++ x)::rest) = asked w (noted s n) x >>= (parse · rest) := by
  simp only [askers,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain rfl | rfl | rfl | rfl | rfl := h
  · whole "version-script"
  · whole "dynamic-list"
  · whole "export-dynamic-symbol-list"
  · whole "export-dynamic-symbol"
  · refine ⟨"exclude-libs",fun s x rest one => ?_⟩
    obtain ⟨some_,comma,colon⟩ := one rfl
    have names : ((x.toList.splitOnP fun c => c == ',' || c == ':').filter (!·.isEmpty)).map String.ofList = [x] := by
      rw [unsplit]
      · have : x.toList.isEmpty = false := by simpa using some_
        simp [this]
      · intro c m
        have a := absent (c := ',') (by decide +kernel) comma
        have b := absent (c := ':') (by decide +kernel) colon
        simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne]
        exact ⟨fun e => a (e ▸ m),fun e => b (e ▸ m)⟩
    have one : parse s ("--exclude-libs"::x::rest) = asked "--exclude-libs" (noted s "exclude-libs") x >>= (parse · rest) := by
      refine (read_valued (n := "exclude-libs") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl).trans ?_
      simp only [apply]
      have none_ : ∀ w ∈ ["--version-script","--dynamic-list","--export-dynamic-symbol-list"], "--exclude-libs" ≠ w := by decide +kernel
      simp only [List.forall_mem_cons] at none_
      rw [asked,ite_eq_right none_.1,ite_eq_right none_.2.1,ite_eq_right none_.2.2.1,ite_eq_left rfl,← names]
      rfl
    exact ⟨one,(read_long (n := "exclude-libs") _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel)).trans one⟩

set_option maxHeartbeats 1000000 in
/-- Bald's `Request::set` keeps the two alike. -/
theorem set_request (o : Request) {s : State} {b : Bald σ} {k : Nat} (h : Carries s b) (r : Spare b (k+1)) :
    ∃ common link dynamic, Request.set o b.common b.link b.dynamic = ok (common,link,dynamic) ∧
      Carries (answered o s) {b with common, link, dynamic} ∧ Spare {b with common, link, dynamic} k := by
  have old := h.more
  have less := r.less (Nat.le_succ k)
  have fits : b.dynamic.exports.val.length < U32.max := by
    have := r.names b.dynamic.exports.val.length (by simp [lengths])
    omega
  cases o with
  | Quiet =>
    refine ⟨_,_,_,go (m := bald_args_unresolved.DiagnosticPolicy.retain_output _) rfl rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    · rfl
    · intro no; cases no
  | FatalWarnings on =>
    refine ⟨_,_,_,rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    exact fun _ => rfl
  | ListData =>
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.exports .Data fits
    refine ⟨_,_,_,go pushed rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,answered,State.listed,State.loading,State.link]
      · rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,answered,State.listed,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,answered,State.listed,State.loading,State.link]
      · rfl
    · grown r val
  | ListCppNew =>
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.exports .CppNew fits
    refine ⟨_,_,_,go pushed rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,answered,State.listed,State.loading,State.link]
      · rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,answered,State.listed,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,answered,State.listed,State.loading,State.link]
    · grown r val
  | ListCppTypeinfo =>
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.exports .CppTypeinfo fits
    refine ⟨_,_,_,go pushed rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,answered,State.listed,State.loading,State.link]
      · rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,answered,State.listed,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,answered,State.listed,State.loading,State.link]
    · grown r val

theorem one_part {v : Str} {x : String} (t : Text v x) (c : Char) (b : Std.U8) (byte : core.str.pattern.character c = [b])
    (h : b.val.toUInt8 ∉ x.toByteArray.data.toList) :
    core.str.Str.split_once core.str.pattern.PatternChar v c = ok none := by
  obtain ⟨r,made,parts⟩ := CliText.split v c b byte
  have : b ∉ v.val := fun m => h (t.bytes ▸ List.mem_map_of_mem m)
  have : CliText.partition b (CliText.bytes v) = none := by simp [CliText.partition,CliText.bytes,this]
  rw [this,Option.map_eq_none_iff] at parts
  rw [made,parts]

local macro "differ" : tactic => `(tactic| (rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel))

/-- Bald's `request::valued` keeps the two alike. -/
theorem set_asked {w x : String} (m : w ∈ askers) {v : Str} (t : Text v x) (f : fine w x) {s u : State} {b : Bald σ} {k : Nat}
    (h : Carries s b) (r : Spare b (k+1)) (e : asked w s x = .ok u) (dirs : Std.Usize) :
    ∃ dynamic, bald_args_tables.request.valued (str w) v dirs b.dynamic = ok (true,dynamic) ∧
      Carries u {b with dynamic} ∧ Spare {b with dynamic} k := by
  have old := h.more
  have finish := h.finish
  have less := r.less (Nat.le_succ k)
  have made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str v = ok x := t
  have fits : b.dynamic.exports.val.length < U32.max ∧ b.dynamic.args.exclude_libs.val.length < U32.max := by
    have one := r.names b.dynamic.exports.val.length (by simp [lengths])
    have two := r.names b.dynamic.args.exclude_libs.val.length (by simp [lengths])
    omega
  simp only [askers,List.mem_cons,List.not_mem_nil,or_false] at m
  obtain rfl | rfl | rfl | rfl | rfl := m
  · simp only [asked,↓reduceIte] at e
    split at e
    · exact (invalid_not e).elim
    rename_i first
    cases e
    have first : s.job.loading.versionScript = none := by simpa using first
    have none_ := old.versions
    rw [first] at none_
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.Versions ⟨x,dirs⟩) fits.1
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← none_]; simp [versioning,State.loading,State.link]
    · grown r val
  · cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.List ⟨x,dirs⟩) fits.1
    refine ⟨{b.dynamic with args := {b.dynamic.args with dynamic_list_symbolic := true}, exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--dynamic-list" ≠ str "--version-script"),
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.link]
      · simp [State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.link]
    · grown r val
  · cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.List ⟨x,dirs⟩) fits.1
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--export-dynamic-symbol-list" ≠ str "--version-script"),
        (by differ : str "--export-dynamic-symbol-list" ≠ str "--dynamic-list"),
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.link]
      · simp only [← old.listed]; simp [State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.link]
    · grown r val
  · cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.Pattern x) fits.1
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--export-dynamic-symbol" ≠ str "--version-script"),
        (by differ : str "--export-dynamic-symbol" ≠ str "--dynamic-list"),
        (by differ : str "--export-dynamic-symbol" ≠ str "--export-dynamic-symbol-list"),
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.link]
    · grown r val
  · obtain ⟨some_,comma,colon⟩ := f rfl
    cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.args.exclude_libs x fits.2
    have full : core.str.Str.is_empty v = ok false := by
      have : v.val ≠ [] := fun no => some_ (by
        have b := t.bytes
        rw [no] at b
        exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (by simpa using b))))
      simp [core.str.Str.is_empty,this]
    have single : bald_args_tables.request.single v = ok true := by
      simp only [bald_args_tables.request.single,full,bind_ok,Bool.false_eq_true,↓reduceIte,
        one_part t ',' 44#u8 (by decide +kernel) comma,one_part t ':' 58#u8 (by decide +kernel) colon,
        core.option.Option.is_none,Option.isNone_none]
    refine ⟨{b.dynamic with args := {b.dynamic.args with exclude_libs := v'}},?_,Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
        h.inputs.matched,h.inputs.depth,h.inputs.items⟩ ⟨h.elf.1,h.elf.2.1,h.elf.2.2⟩ h.kind h.output h.entry h.dirs h.forced
        h.gc h.header ?_ h.switches h.loader (kept% old),⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--exclude-libs" ≠ str "--version-script"),
        (by differ : str "--exclude-libs" ≠ str "--dynamic-list"),
        (by differ : str "--exclude-libs" ≠ str "--export-dynamic-symbol-list"),
        (by differ : str "--exclude-libs" ≠ str "--export-dynamic-symbol"),
        decide_false,Bool.false_eq_true,↓reduceIte,single,made,pushed]
    · simp only [State.finishing,State.link,finish,finishing,val]
    · grown r val

#print axioms read_request
#print axioms read_asked
#print axioms set_request
#print axioms set_asked
end CommandRequests
