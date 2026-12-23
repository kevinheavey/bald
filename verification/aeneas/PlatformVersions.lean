import ArgsMacho

/-! The deployment targets of a Mach-O link, after any run of `-platform_version` and `-<platform>_version_min` options. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho
set_option linter.unusedSimpArgs false

/-- A platform, its oldest supported version and the SDK. -/
abbrev Version := Std.U32 × Std.U32 × Std.U32

inductive Request where
  | modern (version : Version)
  | legacy (platform minimum : Std.U32)

def modern : Request → Option Version
  | .modern v => some v
  | .legacy _ _ => none

/-- The versions asked for. A legacy option counts only before the first modern one, and records its minimum as the SDK
unless `-sdk_version` gave one. -/
def asked (sdk : Option Std.U32) : List Request → List Version
  | [] => []
  | .legacy p m :: rs => (p,m,sdk.getD m) :: asked sdk rs
  | .modern v :: rs => v :: rs.filterMap modern

def latest (platform : Std.U32) (versions : List Version) : Option Version :=
  (versions.filter (·.1 = platform)).getLast?

/-- The version of the image and its Mac Catalyst variant. Only macOS (1) and Mac Catalyst (6) may share an image, and only
without `-sdk_version`. -/
def settled (sdk : Option Std.U32) (versions : List Version) : Option (Version × Option Version) :=
  match versions.getLast? with
  | none => some ((1#u32,720896#u32,720896#u32),none)
  | some last =>
    if versions.all (·.1 = last.1) then some (last,none)
    else if versions.all (fun v => v.1 = 1#u32 || v.1 = 6#u32) && sdk.isNone then
      match latest 1#u32 versions, latest 6#u32 versions with
      | some mac, some catalyst => some (mac,some catalyst)
      | _, _ => none
    else none

def source (requests : List Request) : PlatformSource :=
  if requests.any fun r => (modern r).isSome then .Explicit else if requests.isEmpty then .Default else .Legacy

def step (options : PlatformOptions) : Request → Result (core.result.Result Unit Str × PlatformOptions)
  | .modern v => PlatformOptions.set options v
  | .legacy p m => PlatformOptions.set_legacy options p m

/-- Apply the options in order, up to the first that is refused. -/
def run (options : PlatformOptions) : List Request → Result (Option PlatformOptions)
  | [] => ok (some options)
  | r :: rs => do
    let (outcome,options) ← step options r
    match outcome with
    | .Ok _ => run options rs
    | .Err _ => ok none

/-- What a state says of the versions behind it. -/
def Holds (sdk : Option Std.U32) (vs : List Version) (v : Version) : Option Version → Prop
  | none => vs = [] ∧ v = (1#u32,720896#u32,720896#u32) ∨ vs.getLast? = some v ∧ ∀ u ∈ vs, u.1 = v.1
  | some c => sdk = none ∧ (∀ u ∈ vs, u.1 = 1#u32 ∨ u.1 = 6#u32) ∧ latest 1#u32 vs = some v ∧ latest 6#u32 vs = some c

/-- Two platforms that cannot share an image. -/
def Broken (sdk : Option Std.U32) (vs : List Version) : Prop :=
  ∃ u ∈ vs, ∃ u' ∈ vs, u.1 ≠ u'.1 ∧ (sdk ≠ none ∨ u.1 ≠ 1#u32 ∧ u.1 ≠ 6#u32)

theorem latest_mem {p vs v} (h : latest p vs = some v) : v ∈ vs ∧ v.1 = p := by
  simpa using List.mem_filter.mp (List.mem_of_getLast? h)

theorem latest_snoc (p : Std.U32) (vs : List Version) (v : Version) :
    latest p (vs ++ [v]) = if v.1 = p then some v else latest p vs := by
  unfold latest
  rw [List.filter_append]
  by_cases h : v.1 = p <;> simp [h]

theorem settled_of_holds {sdk vs v w} (h : Holds sdk vs v w) : settled sdk vs = some (v,w) := by
  cases w with
  | none =>
    rcases h with ⟨rfl,rfl⟩ | ⟨last,same⟩
    · rfl
    · simp only [settled,last]
      rw [ite_eq_left (by simpa using fun a b c m => same (a,b,c) m)]
  | some c =>
    obtain ⟨rfl,pair,mac,cat⟩ := h
    have m := latest_mem mac
    have k := latest_mem cat
    unfold settled
    split
    · rename_i e; rw [List.getLast?_eq_none_iff.mp e] at m; simp at m
    · rename_i last e
      have differ : ¬ vs.all (·.1 = last.1) := by
        intro all
        have all := List.all_eq_true.mp all
        have a := all _ m.1; have b := all _ k.1
        simp only [decide_eq_true_eq] at a b
        rw [m.2] at a; rw [k.2,← a] at b
        exact absurd b (by decide)
      rw [ite_eq_right differ,ite_eq_left (by simpa using fun a b c m => pair (a,b,c) m),mac,cat]

theorem settled_of_broken {sdk vs} (h : Broken sdk vs) : settled sdk vs = none := by
  obtain ⟨u,mem,u',mem',ne,bad⟩ := h
  unfold settled
  split
  · rename_i e; rw [List.getLast?_eq_none_iff.mp e] at mem; simp at mem
  · rename_i last e
    have differ : ¬ vs.all (·.1 = last.1) := by
      intro all
      have all := List.all_eq_true.mp all
      have a := all _ mem; have b := all _ mem'
      simp only [decide_eq_true_eq] at a b
      exact ne (a.trans b.symm)
    rw [ite_eq_right differ,ite_eq_right]
    intro all
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at all
    have a := List.all_eq_true.mp all.1 _ mem
    simp only [Bool.or_eq_true,decide_eq_true_eq] at a
    rcases bad with bad | bad
    · exact bad all.2
    · rcases a with a | a
      · exact bad.1 a
      · exact bad.2 a

theorem broken_append {sdk vs} (h : Broken sdk vs) (more : List Version) : Broken sdk (vs ++ more) := by
  obtain ⟨u,mem,u',mem',rest⟩ := h
  exact ⟨u,List.mem_append_left _ mem,u',List.mem_append_left _ mem',rest⟩

theorem given_exact (s : PlatformOptions) : PlatformOptions.given s = ok (!(s.source matches .Default)) := by
  rcases s with ⟨_,_,_,source⟩
  cases source <;>
    simp [PlatformOptions.given,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq,
      Discriminant.read_discriminant,PlatformSource.read_discriminant]

theorem pair_known (q p : Std.U32) (ne : q ≠ p) :
    (q = 1#u32 ∧ p = 6#u32) ∨ (q = 6#u32 ∧ p = 1#u32) ∨ (q ≠ 1#u32 ∧ q ≠ 6#u32) ∨ (p ≠ 1#u32 ∧ p ≠ 6#u32) := by
  by_cases a : q = 1#u32 <;> by_cases b : q = 6#u32 <;> by_cases c : p = 1#u32 <;> by_cases d : p = 6#u32 <;> simp_all

/-- One modern request, from a state with a source exactly if a version came before. -/
theorem set_step {sdk vs v w} (h : Holds sdk vs v w) (from_ : PlatformSource) (given : from_ = .Default ↔ vs = [])
    (next : Version) :
    (∃ v' w', PlatformOptions.set ⟨v,w,sdk,from_⟩ next = ok (.Ok (),⟨v',w',sdk,.Explicit⟩) ∧ Holds sdk (vs ++ [next]) v' w') ∨
      (∃ e s, PlatformOptions.set ⟨v,w,sdk,from_⟩ next = ok (.Err e,s)) ∧ Broken sdk (vs ++ [next]) := by
  by_cases empty : vs = []
  · subst empty
    obtain rfl := given.mpr rfl
    cases w with
    | some c => simp [Holds,latest] at h
    | none =>
      refine .inl ⟨next,none,?_,.inr (by simp)⟩
      obtain ⟨_,_,_⟩ := v
      obtain ⟨_,_,_⟩ := next
      simp [PlatformOptions.set,given_exact,core.option.Option.is_some]
  have on : PlatformOptions.given ⟨v,w,sdk,from_⟩ = ok true := by
    rw [given_exact]; cases from_ <;> simp_all
  obtain ⟨p,m,s⟩ := next
  obtain ⟨q,m',s'⟩ := v
  cases w with
  | none =>
    obtain ⟨last,same⟩ : vs.getLast? = some (q,m',s') ∧ ∀ u ∈ vs, u.1 = q := by simpa [Holds,empty] using h
    have mem := List.mem_of_getLast? last
    by_cases eq : q = p
    · subst eq
      refine .inl ⟨(q,m,s),none,?_,.inr ⟨by simp,by simpa [or_imp,forall_and] using fun a b c m => same (a,b,c) m⟩⟩
      simp [PlatformOptions.set,on,core.option.Option.is_some]
    · have mine : (q,m',s') ∈ vs ++ [(p,m,s)] := List.mem_append_left _ mem
      have new : (p,m,s) ∈ vs ++ [(p,m,s)] := by simp
      have one : latest q vs = some (q,m',s') := by
        rw [latest,List.filter_eq_self.mpr (by simpa using fun a b c m => same (a,b,c) m),last]
      have none_ : latest p vs = none := by
        rw [latest,List.filter_eq_nil_iff.mpr]; · rfl
        intro u mem; simpa using fun e => eq ((same u mem).symm.trans e)
      rcases pair_known q p eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | other | other
      · cases sdk with
        | none =>
          refine .inl ⟨(1#u32,m',s'),some (6#u32,m,s),?_,rfl,?_,?_,?_⟩
          · simp [PlatformOptions.set,on,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
          · intro u mem
            rcases List.mem_append.mp mem with mem | mem
            · exact .inl (same u mem)
            · simp at mem; simp [mem]
          · rw [latest_snoc]; simpa using one
          · rw [latest_snoc]; simp
        | some k =>
          refine .inr ⟨?_,_,mine,_,new,eq,.inl (by simp)⟩
          · simp [PlatformOptions.set,on,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
      · cases sdk with
        | none =>
          refine .inl ⟨(1#u32,m,s),some (6#u32,m',s'),?_,rfl,?_,?_,?_⟩
          · simp [PlatformOptions.set,on,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
          · intro u mem
            rcases List.mem_append.mp mem with mem | mem
            · exact .inr (same u mem)
            · simp at mem; simp [mem]
          · rw [latest_snoc]; simp
          · rw [latest_snoc]; simpa using one
        | some k =>
          refine .inr ⟨?_,_,mine,_,new,eq,.inl (by simp)⟩
          · simp [PlatformOptions.set,on,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
      · refine .inr ⟨?_,_,mine,_,new,eq,.inr other⟩
        simp [PlatformOptions.set,on,eq,other.1,other.2,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
      · refine .inr ⟨?_,_,new,_,mine,Ne.symm eq,.inr other⟩
        simp [PlatformOptions.set,on,eq,other.1,other.2,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
  | some c =>
    obtain ⟨rfl,pair,mac,cat⟩ := h
    obtain ⟨c,cm,cs⟩ := c
    obtain ⟨memMac,rfl⟩ := latest_mem mac
    obtain ⟨memCat,rfl⟩ := latest_mem cat
    have all (known : p = 1#u32 ∨ p = 6#u32) : ∀ u ∈ vs ++ [(p,m,s)], u.1 = 1#u32 ∨ u.1 = 6#u32 := by
      intro u mem
      rcases List.mem_append.mp mem with mem | mem
      · exact pair u mem
      · simp at mem; simpa [mem] using known
    by_cases one : p = 1#u32
    · subst one
      refine .inl ⟨(1#u32,m,s),some (6#u32,cm,cs),?_,rfl,all (.inl rfl),?_,?_⟩
      · simp [PlatformOptions.set,on,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]
      · rw [latest_snoc]; simp
      · rw [latest_snoc]; simpa using cat
    by_cases six : p = 6#u32
    · subst six
      refine .inl ⟨(1#u32,m',s'),some (6#u32,m,s),?_,rfl,all (.inr rfl),?_,?_⟩
      · simp [PlatformOptions.set,on,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST,
          PlatformOptions.set.closure.Insts.CoreOpsFunctionFnOnceTupleTupleU32U32U32Bool.call_once]
      · rw [latest_snoc]; simpa using mac
      · rw [latest_snoc]; simp
    · refine .inr ⟨?_,_,List.mem_append_right _ (List.mem_singleton_self _),_,List.mem_append_left _ memMac,one,
        .inr ⟨one,six⟩⟩
      simp [PlatformOptions.set,on,Ne.symm one,Ne.symm six,
        PlatformOptions.set.closure.Insts.CoreOpsFunctionFnOnceTupleTupleU32U32U32Bool.call_once,core.option.Option.is_some,core.option.Option.is_none,
            PlatformOptions.set.MACOS,PlatformOptions.set.CATALYST]

theorem asked_snoc (sdk : Option Std.U32) (rs : List Request) (r : Request) :
    asked sdk (rs ++ [r]) = asked sdk rs ++ match r with
      | .modern v => [v]
      | .legacy p m => if rs.any fun r => (modern r).isSome then [] else [(p,m,sdk.getD m)] := by
  induction rs with
  | nil => cases r <;> simp [asked]
  | cons a rs ih =>
    cases a with
    | legacy p m => rw [List.cons_append,asked,ih,asked]; simp [modern]
    | modern v => cases r <;> simp [asked,modern,List.filterMap_append]

theorem asked_append (sdk : Option Std.U32) (rs more : List Request) :
    ∃ vs, asked sdk (rs ++ more) = asked sdk rs ++ vs := by
  induction more using List.reverseRecOn with
  | nil => exact ⟨[],by simp⟩
  | append_singleton more r ih =>
    obtain ⟨vs,ih⟩ := ih
    exact ⟨_,by rw [← List.append_assoc,asked_snoc,ih,List.append_assoc]⟩

theorem source_default (sdk : Option Std.U32) (rs : List Request) : source rs = .Default ↔ asked sdk rs = [] := by
  cases rs with
  | nil => simp [source,asked]
  | cons r rs => cases r <;> simp [source,asked,modern]; split <;> simp

theorem step_exact {sdk before v w} (h : Holds sdk (asked sdk before) v w) (r : Request) :
    (∃ v' w', step ⟨v,w,sdk,source before⟩ r = ok (.Ok (),⟨v',w',sdk,source (before ++ [r])⟩) ∧
        Holds sdk (asked sdk (before ++ [r])) v' w') ∨
      (∃ e s, step ⟨v,w,sdk,source before⟩ r = ok (.Err e,s)) ∧ Broken sdk (asked sdk (before ++ [r])) := by
  cases r with
  | modern next =>
    have is : source (before ++ [.modern next]) = .Explicit := by simp [source,modern]
    simpa only [asked_snoc,is,step] using set_step h (source before) (source_default sdk before) next
  | legacy p m =>
    by_cases seen : before.any fun r => (modern r).isSome
    · have is : source before = .Explicit := by simp [source,seen]
      have is' : source (before ++ [.legacy p m]) = .Explicit := by rw [source,List.any_append,seen]; simp
      refine .inl ⟨v,w,?_,?_⟩
      · rw [is',is]
        simp [step,PlatformOptions.set_legacy,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
          PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq]
      · rw [asked_snoc]; simpa only [seen,ite_true,List.append_nil] using h
    · have is : source (before ++ [.legacy p m]) = .Legacy := by
        rw [source,List.any_append]; simp [modern] at seen ⊢; simpa using seen
      have early : (source before) ≠ .Explicit := by rw [source,ite_eq_right seen]; split <;> simp
      have ne : core.cmp.PartialEq.ne.trait_default PlatformSource.Insts.CoreCmpPartialEqPlatformSource (source before)
          .Explicit = ok true := by
        cases e : source before <;> simp [e] at early <;>
          simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
            PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq,Discriminant.read_discriminant,
            PlatformSource.read_discriminant]
      have sdk_ : core.option.Option.unwrap_or sdk m = sdk.getD m := by cases sdk <;> rfl
      rw [asked_snoc,is]
      simp only [ite_eq_right seen]
      rcases set_step h (source before) (source_default sdk before) (p,m,sdk.getD m) with ⟨v',w',run,holds⟩ | ⟨⟨e,s,run⟩,broken⟩
      · refine .inl ⟨v',w',?_,holds⟩
        simp [step,PlatformOptions.set_legacy,ne,lift,sdk_,run,core.result.Result.Insts.CoreOpsTry.branch]
      · refine .inr ⟨⟨e,s,?_⟩,broken⟩
        simp [step,PlatformOptions.set_legacy,ne,lift,sdk_,run,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Every run of options, from the state before the first one, gives the versions that `settled` describes, or is refused. -/
theorem history (sdk : Option Std.U32) (requests : List Request) :
    run ⟨(1#u32,720896#u32,720896#u32),none,sdk,.Default⟩ requests =
      ok ((settled sdk (asked sdk requests)).map fun (v,w) => ⟨v,w,sdk,source requests⟩) := by
  suffices all : ∀ rest before v w, Holds sdk (asked sdk before) v w →
      run ⟨v,w,sdk,source before⟩ rest =
        ok ((settled sdk (asked sdk (before ++ rest))).map fun (v,w) => ⟨v,w,sdk,source (before ++ rest)⟩) from
    all requests [] _ none (.inl ⟨rfl,rfl⟩)
  intro rest
  induction rest with
  | nil => intro before v w h; simp [run,settled_of_holds h]
  | cons r rest ih =>
    intro before v w h
    rcases step_exact h r with ⟨v',w',one,holds⟩ | ⟨⟨e,s,one⟩,broken⟩
    · rw [run,one]
      simpa using ih _ _ _ holds
    · obtain ⟨vs,more⟩ := asked_append sdk (before ++ [r]) rest
      rw [List.append_assoc,List.singleton_append] at more
      rw [run,one,more,settled_of_broken (broken_append broken vs)]
      simp

#print axioms history
end bald_args_macho
