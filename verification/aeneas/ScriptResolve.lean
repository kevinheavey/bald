import ScriptLists

/-! The reference opens the files that the commands of a library script name. -/
open LinkReference.ScriptSource LinkReference ScriptSplit ScriptLists
open CoreLink (Files Snapshot Disk)
open Relr.Dynamic
open LinkObjects (ResultOf)
namespace ScriptResolve

theorem bound_run {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β}
    (h : (x >>= f).run files = .ok y) : ∃ v, x.run files = .ok v ∧ (f v).run files = .ok y := CoreLink.bind_ok.mp h

/-- A loop over a list whose elements do not matter. -/
theorem loop_run {α σ : Type} {files : Files} {f : α → σ → Snapshot (ForInStep σ)} (I : Nat → σ → Prop) (final : σ → Prop)
    (step : ∀ n a st r, I (n+1) st → (f a st).run files = .ok r → match r with | .done x => final x | .yield x => I n x)
    (zero : ∀ st, I 0 st → final st) (xs : List α) {st out : σ} (start : I xs.length st)
    (run : (forIn xs st f : Snapshot σ).run files = .ok out) : final out := by
  induction xs generalizing st with
  | nil => cases run; exact zero _ start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,one,more⟩ := bound_run run
    have next := step _ _ _ _ start one
    cases r with
    | done => cases more; exact next
    | yield => exact ih next more

/-! ## The words of one list -/

theorem closing_done (xs : List (Nat × String)) (d i : Nat) : xs.foldl Script.closing (d,some i) = (d,some i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,show Script.closing (d,some i) x = (d,some i) by simp [Script.closing],ih]

theorem names_head {n : Spelling} (h : Names n) : ∃ c rest, n = c::rest ∧ (c = '-' ∨ c = '/' ∨ c = '.' ∨ c = '_' ∨ c.isLower = true) := by
  rcases h with ⟨c,rest,rfl⟩ | ⟨c,rest,rfl,h⟩
  · exact ⟨_,_,rfl,.inl rfl⟩
  · exact ⟨_,_,rfl,.inr h⟩

/-- A name is none of the other words of a script. -/
theorem names_ne {n : Spelling} (h : Names n) {w : String} (other : ∃ c rest, w.toList = c::rest ∧
    ¬ (c = '-' ∨ c = '/' ∨ c = '.' ∨ c = '_' ∨ c.isLower = true)) : String.ofList n ≠ w := by
  rintro rfl
  obtain ⟨c,rest,rfl,a⟩ := (names_head h)
  obtain ⟨d,_,e,b⟩ := other
  rw [String.toList_ofList] at e
  cases e
  exact b a

theorem names_unquote {n : Spelling} (h : Names n) : Script.unquote (String.ofList n) = String.ofList n := by
  have : Script.quoted (String.ofList n) = false := by
    have q : (String.ofList n).startsWith "\"" = false := by
      rw [Bool.eq_false_iff]
      intro yes
      obtain ⟨t,e⟩ := String.startsWith_string_iff.mp yes
      obtain ⟨c,rest,rfl,a⟩ := (names_head h)
      rw [String.toList_ofList] at e
      have q : c = '"' := by simpa [eq_comm] using congrArg List.head? e
      subst q
      revert a
      decide +kernel
    simp [Script.quoted,q]
  simp [Script.unquote,this]

theorem closing_body {b : Bool} {body : List Spelling} {ns : List (Spelling × Bool)} (h : Body b body ns) (i : Nat) :
    ((body.map String.ofList).indexedFrom i).foldl Script.closing ((if b then 1 else 0),none) = (0,none) := by
  induction h generalizing i with
  | nil => rfl
  | @file b n ws ns named _ ih =>
    have e1 : (String.ofList n == ")") = false := beq_eq_false_iff_ne.mpr (names_ne named ⟨')',[],rfl,by decide⟩)
    have e2 : (String.ofList n == "(") = false := beq_eq_false_iff_ne.mpr (names_ne named ⟨'(',[],rfl,by decide⟩)
    simpa [List.indexedFrom,Script.closing,e1,e2] using ih (i+1)
  | «open» _ ih =>
    simpa [List.indexedFrom,Script.closing] using ih (i+2)
  | close _ ih =>
    simpa [List.indexedFrom,Script.closing] using ih (i+1)

theorem argument_body {body : List Spelling} {ns : List (Spelling × Bool)} (h : Body false body ns) (rest : List String) :
    Script.argument (body.map String.ofList ++ ")" :: rest) = some ⟨body.map String.ofList,")",rest⟩ := by
  have found : ((body.map String.ofList ++ ")" :: rest).indexed.foldl Script.closing (0,none)).2 = some body.length := by
    have parts : (body.map String.ofList ++ ")" :: rest).indexed =
        (body.map String.ofList).indexedFrom 0 ++ (body.length,")") :: rest.indexedFrom (body.length+1) := by
      simp [List.indexed,List.indexedFrom,List.zipIdx_append]
    have at_ := closing_body h 0
    simp only [Bool.false_eq_true,ite_false] at at_
    rw [parts,List.foldl_append,at_,List.foldl_cons]
    rw [show Script.closing (0,none) (body.length,")") = (0,some body.length) by simp [Script.closing],closing_done]
  unfold Script.argument
  rw [found]
  have len : (body.map String.ofList).length = body.length := List.length_map _
  simp only [Option.bind_eq_bind,Option.bind_some,Script.cut]
  rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.take_left,← List.drop_drop,List.drop_left]
  rfl

theorem body_head {body : List Spelling} {b : Bool} {ns : List (Spelling × Bool)} (h : Body b body ns) : "," ∉ body.map String.ofList := by
  induction h with
  | nil => simp
  | file named _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or]
    exact ⟨fun e => names_ne named ⟨',',[],rfl,by decide⟩ e.symm,ih⟩
  | «open» _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or]
    exact ⟨by decide +kernel,by decide +kernel,ih⟩
  | close _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or]
    exact ⟨by decide +kernel,ih⟩

def plain (n : Spelling × Bool) : String × Bool := (String.ofList n.1,n.2)

theorem arguments_body {t : String} (t_is : ["INPUT","GROUP"].contains t = true) {body : List Spelling} {ns : List (Spelling × Bool)}
    (h : Body false body ns) (some_ : ns ≠ []) {files : Files} {out : List (String × Bool)}
    (run : (arguments t (body.map String.ofList) : Snapshot _).run files = .ok out) : out = ns.map plain := by
  have comma := body_head h
  have ends : ((body.map String.ofList).head? == some "," || (body.map String.ofList).getLast? == some "," ||
      ((body.map String.ofList).zip (body.map String.ofList).tail).any (fun (a,b) => a == "," && b == ",")) = false := by
    rw [Bool.eq_false_iff]
    intro yes
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at yes
    rcases yes with (e | e) | ⟨⟨a,b⟩,m,e,_⟩
    · exact comma (List.mem_of_mem_head? e)
    · exact comma (List.mem_of_getLast? e)
    · exact comma (e ▸ (List.of_mem_zip m).1)
  have keep : (body.map String.ofList).filter (fun x => x != ",") = body.map String.ofList := by
    rw [List.filter_eq_self]
    intro x m
    rw [bne_iff_ne]
    rintro rfl
    exact comma m
  unfold arguments at run
  simp only [ends,Bool.false_eq_true,ite_false,keep] at run
  obtain ⟨⟨got,ts,inner⟩,loop,rest⟩ := bound_run run
  have final : got.toList = ns.map plain := by
    refine loop_run (fun n st => ∃ ws more, st.2.1 = ws.map String.ofList ∧ Body st.2.2 ws more ∧ ws.length ≤ n ∧
        st.1.toList ++ more.map plain = ns.map plain) (fun st => st.1.toList = ns.map plain) ?_ ?_ _ ⟨body,ns,rfl,h,by simp,by simp⟩ loop
    · rintro n a ⟨o,ts,b⟩ r ⟨ws,more,e,b_is,len,sum⟩ one
      dsimp only at e b_is sum
      subst e
      cases b_is with
      | nil =>
        cases one
        simpa using sum
      | @file _ n' ws' ns' named b_is =>
        have e1 := names_ne named (w := "AS_NEEDED") ⟨'A',"S_NEEDED".toList,by decide +kernel,by decide⟩
        have e2 := names_ne named (w := ")") ⟨')',[],rfl,by decide⟩
        simp only [List.map_cons] at one
        split at one
        · rename_i e; exact (e1 (List.cons.inj e).1).elim
        · rename_i e; exact (e2 (List.cons.inj e).1).elim
        · rename_i e
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          cases one
          refine ⟨ws',ns',rfl,b_is,by simpa using len,?_⟩
          rw [names_unquote named]
          simpa [plain] using sum
        · rename_i e; cases e
      | @«open» ws' _ b_is =>
        simp only [List.map_cons,String.ofList_toList,Bool.false_or,t_is] at one
        cases one
        exact ⟨ws',more,rfl,b_is,by simp at len; omega,sum⟩
      | @close ws' _ b_is =>
        cases one
        exact ⟨ws',more,rfl,b_is,by simpa using len,sum⟩
    · rintro ⟨o,ts,b⟩ ⟨ws,more,e,b_is,len,sum⟩
      have : ws = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
      subst this
      cases b_is
      simpa using sum
  have filled : got.isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro yes
    have none_ : got = #[] := Array.isEmpty_iff.mp yes
    rw [none_] at final
    exact some_ (by simpa using final.symm)
  simp only [filled,Bool.false_eq_true,ite_false] at rest
  cases rest
  exact final

/-! ## The commands -/

/-- The reference opens the files of one list, one after the other. -/
def Items (files : Files) (k : Nat) (flags : Flags) (script : String) : ScriptSource.State → List (Spelling × Bool) → ScriptSource.State → List Argument → Prop
  | s,[],t,xs => t = s ∧ xs = []
  | s,n::ns,t,xs => ∃ p m ys zs, (scriptPath s script (String.ofList n.1) flags.static : Snapshot _).run files = .ok p ∧
      (ScriptSource.resolve k s {flags with searched := true, asNeeded := flags.asNeeded || n.2} p : Snapshot _).run files = .ok (m,ys) ∧
      Items files k flags script m ns t zs ∧ xs = ys ++ zs

/-- The commands, one after the other. GROUP makes a bracket. -/
def Opened (files : Files) (k : Nat) (flags : Flags) (script : String) : ScriptSource.State → List (Bool × List (Spelling × Bool)) →
    ScriptSource.State → List Argument → Prop
  | s,[],t,xs => t = s ∧ xs = []
  | s,(g,ns)::cs,t,xs => ∃ m ys zs, Items files k flags script s ns m ys ∧ Opened files k flags script m cs t zs ∧
      xs = (if g && !flags.whole then [.group ys] else ys) ++ zs

theorem items_run {files : Files} {k : Nat} {flags : Flags} {path : String} (ns : List (Spelling × Bool)) {s t : ScriptSource.State}
    {acc out : Array Argument}
    (h : (forIn (ns.map plain) (s,acc) (fun (x : String × Bool) (st : ScriptSource.State × Array Argument) => do
        let p ← scriptPath st.1 path x.1 flags.static
        let r ← ScriptSource.resolve k st.1 {flags with searched := true, asNeeded := flags.asNeeded || x.2} p
        pure (ForInStep.yield (r.1,st.2 ++ r.2.toArray))) : Snapshot _).run files = .ok (t,out)) :
    ∃ ys, Items files k flags path s ns t ys ∧ out = acc ++ ys.toArray := by
  induction ns generalizing s acc with
  | nil =>
    cases h
    exact ⟨[],⟨rfl,rfl⟩,by simp⟩
  | cons n ns ih =>
    rw [List.map_cons,List.forIn_cons] at h
    obtain ⟨r,one,more⟩ := bound_run h
    obtain ⟨p,found,one⟩ := bound_run one
    obtain ⟨⟨m,ys⟩,opened,one⟩ := bound_run one
    cases one
    obtain ⟨zs,rest,e⟩ := ih more
    exact ⟨ys ++ zs,⟨p,m,ys,zs,found,opened,rest,rfl⟩,by rw [e]; simp⟩

theorem opened_append {files : Files} {k : Nat} {flags : Flags} {path : String} {c : Bool × List (Spelling × Bool)}
    {cs ds : List (Bool × List (Spelling × Bool))} {s m t : ScriptSource.State} {xs ys : List Argument} :
    Opened files k flags path s ds m xs → Opened files k flags path m (c::cs) t ys →
      Opened files k flags path s (ds ++ c::cs) t (xs ++ ys) := by
  induction ds generalizing s xs with
  | nil => rintro ⟨rfl,rfl⟩ h; exact h
  | cons d ds ih =>
    rintro ⟨m',us,vs,items,rest,rfl⟩ h
    exact ⟨m',us,vs ++ ys,items,ih rest h,by simp⟩

/-- Nothing that decides on later inputs. -/
def Same (s t : ScriptSource.State) : Prop := t.dirs = s.dirs ∧ t.sysroot = s.sysroot ∧ t.inputs = s.inputs ∧ t.startup = s.startup

theorem format_step {files : Files} {out : List (String × Bool)}
    (h : (arguments "OUTPUT_FORMAT" ["elf64-x86-64"] : Snapshot _).run files = .ok out) : out = [("elf64-x86-64",false)] := by
  have : (arguments "OUTPUT_FORMAT" ["elf64-x86-64"] : Snapshot _).run files = .ok [("elf64-x86-64",false)] := by
    have same := names_unquote (n := "elf64-x86-64".toList) (.inr ⟨'e',_,rfl,by decide⟩)
    rw [String.ofList_toList] at same
    simp [arguments,same]
    rfl
  rw [this] at h
  cases h
  rfl

theorem constraint_step {files : Files} {s t : ScriptSource.State}
    (h : (constraint s "OUTPUT_FORMAT" ["elf64-x86-64"] : Snapshot _).run files = .ok t) : Same s t := by
  have elf : ("elf64-x86-64" : String).startsWith "elf" = true := by decide +kernel
  simp only [constraint,elf,Bool.not_true,Bool.false_eq_true,ite_false] at h
  have h : constrain s "elf64-x86-64" = .ok t := by
    cases e : constrain s "elf64-x86-64" with
    | ok u => rw [e] at h; exact h
    | error u => rw [e] at h; cases h
  simp only [constrain,target] at h
  split at h
  · cases h; exact ⟨rfl,rfl,rfl,rfl⟩
  · cases h

theorem body_plain {b ws ns} (h : Body b ws ns) : "INCLUDE".toList ∉ ws := by
  have marks : "INCLUDE".toList ∉ ["AS_NEEDED".toList,['('],[')']] := by decide +kernel
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at marks
  induction h with
  | nil => exact nofun
  | file is _ ih =>
    refine fun m => (List.mem_cons.mp m).elim (fun e => ?_) ih
    subst e
    rcases is with ⟨c,rest,e⟩ | ⟨c,rest,e,first⟩
    · exact absurd (congrArg List.head? e) (by simp)
    · obtain ⟨rfl,_⟩ := List.cons.inj ((show "INCLUDE".toList = 'I'::"NCLUDE".toList by decide +kernel).symm.trans e)
      revert first
      decide
  | «open» _ ih =>
    exact fun m => (List.mem_cons.mp m).elim marks.1 fun m => (List.mem_cons.mp m).elim marks.2.1 ih
  | close _ ih => exact fun m => (List.mem_cons.mp m).elim marks.2.2 ih

theorem commands_plain {rest cs} (h : Commands rest cs) : "INCLUDE".toList ∉ rest := by
  have marks : ∀ g, "INCLUDE".toList ≠ command g ∧ "INCLUDE".toList ≠ ['('] ∧ "INCLUDE".toList ≠ [')'] := by decide +kernel
  induction h with
  | nil => exact nofun
  | @cons g _ _ _ _ body _ _ ih =>
    intro m
    simp only [List.mem_cons,List.mem_append] at m
    rcases m with m | m | m | m | m
    · exact (marks g).1 m
    · exact (marks g).2.1 m
    · exact body_plain body m
    · exact (marks g).2.2 m
    · exact ih m

/-- A script without INCLUDE stays as it is. -/
theorem spliced_plain {files : Files} {dirs : List String} {n : Nat} {ts : Script.Words} {r} (none_ : "INCLUDE" ∉ ts)
    (h : (spliced dirs (n+1) ts : Snapshot _).run files = .ok r) : r = (ts,[]) := by
  unfold spliced at h
  rw [List.idxOf?_eq_none_iff.mpr none_] at h
  cases h
  rfl

set_option maxHeartbeats 1000000 in
/-- **The reference on a library script.** It opens the files of each command, in order. -/
theorem resolved {files : Files} {k : Nat} {s s' : ScriptSource.State} {flags : Flags} {path : String} {xs : List Argument} {src : String}
    (h : (ScriptSource.resolve (k+1) s flags path : Snapshot _).run files = .ok (s',xs))
    (text : (libraryScript path : Snapshot _).run files = .ok (some src)) {f : Bool} {rest : List Spelling}
    {cs : List (Bool × List (Spelling × Bool))} (split : words src = some (((if f then format else []) ++ rest).map String.ofList))
    (commands : Commands rest cs) : ∃ s0, Same s s0 ∧ Opened files k flags path s0 cs s' xs := by
  unfold ScriptSource.resolve at h
  obtain ⟨t,a,h⟩ := bound_run h
  rw [text] at a
  cases a
  simp only [split] at h
  obtain ⟨_,first,h⟩ := bound_run h
  have plain : "INCLUDE" ∉ ((if f then format else []) ++ rest).map String.ofList := by
    intro m
    obtain ⟨w,m,e⟩ := List.mem_map.mp m
    obtain rfl : w = "INCLUDE".toList := by rw [← e,String.toList_ofList]
    have : "INCLUDE".toList ∉ format := by decide +kernel
    rcases List.mem_append.mp m with m | m
    · split at m
      · exact this m
      · cases m
    · exact commands_plain commands m
  cases spliced_plain plain first
  obtain ⟨⟨ts,t,out⟩,loop,h⟩ := bound_run h
  cases h
  refine loop_run (fun n st => ∃ g rest more, st.1 = ((if g then format else []) ++ rest).map String.ofList ∧
      Commands rest more ∧ ((if g then format else []) ++ rest).length ≤ n ∧
      (g = true → Same s st.2.1 ∧ st.2.2 = #[] ∧ more = cs) ∧
      ∃ s0, Same s s0 ∧ ∃ before, before ++ more = cs ∧ Opened files k flags path s0 before st.2.1 st.2.2.toList)
    (fun st => ∃ s0, Same s s0 ∧ Opened files k flags path s0 cs st.2.1 st.2.2.toList) ?_ ?_ _ ⟨f,rest,cs,rfl,commands,by simp,
      fun _ => ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,{s with scripts := s.scripts.push path ++ ([] : List String).toArray},⟨rfl,rfl,rfl,rfl⟩,[],rfl,rfl,rfl⟩ loop
  · rintro n a ⟨ts,m,o⟩ r ⟨g,left_,more,e,grammar,len,first,s0,same,before,sum,opened⟩ one
    dsimp only at e first opened
    subst e
    cases g with
    | true =>
      obtain ⟨here,rfl,rfl⟩ := first rfl
      have arg := argument_body (body := ["elf64-x86-64".toList]) (ns := [("elf64-x86-64".toList,false)])
        (.file (.inr ⟨'e',_,rfl,by decide⟩) .nil) (left_.map String.ofList)
      simp only [format,ite_true,List.cons_append,List.nil_append,List.map_cons,List.map_nil,String.ofList_toList] at one arg
      simp only [show String.ofList ['('] = "(" from rfl,show String.ofList [')'] = ")" from rfl] at one
      split at one
      · rename_i e; cases e
      · rename_i e; exact absurd (List.cons.inj e).1 (by decide +kernel)
      · rename_i e
        obtain ⟨e1,e2⟩ := List.cons.inj e
        obtain ⟨_,e3⟩ := List.cons.inj e2
        subst e1
        subst e3
        rw [arg] at one
        simp only [show ("OUTPUT_FORMAT" == "ASSERT") = false by decide +kernel,Bool.false_eq_true,↓reduceIte] at one
        obtain ⟨names,got,one⟩ := bound_run one
        cases format_step got
        obtain ⟨m',set,one⟩ := bound_run one
        cases one
        have := constraint_step set
        exact ⟨false,left_,more,rfl,grammar,by simp [format] at len ⊢; omega,by simp,m',
          ⟨this.1.trans here.1,this.2.1.trans here.2.1,this.2.2.1.trans here.2.2.1,this.2.2.2.trans here.2.2.2⟩,[],rfl,rfl,rfl⟩
      · rename_i no e
        obtain ⟨_,e2⟩ := List.cons.inj e
        exact (no _ e2.symm).elim
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.nil_append] at one len
      cases grammar with
      | nil =>
        cases one
        rw [List.append_nil] at sum
        exact ⟨s0,same,sum ▸ opened⟩
      | @cons c body ns rest cs' b some_ commands =>
        have arg := argument_body b (rest.map String.ofList)
        simp only [List.map_cons,List.map_append,show String.ofList ['('] = "(" from rfl,show String.ofList [')'] = ")" from rfl] at one
        have finish : ∀ (m' : ScriptSource.State) (ys : List Argument), Items files k flags path m ns m' ys →
            r = .yield (rest.map String.ofList,m',if c && !flags.whole then o.push (.group ys) else o ++ ys.toArray) →
            match r with
            | .done st => ∃ s0, Same s s0 ∧ Opened files k flags path s0 cs st.2.1 st.2.2.toList
            | .yield st => ∃ g rest more, st.1 = ((if g then format else []) ++ rest).map String.ofList ∧
                Commands rest more ∧ ((if g then format else []) ++ rest).length ≤ n ∧
                (g = true → Same s st.2.1 ∧ st.2.2 = #[] ∧ more = cs) ∧
                ∃ s0, Same s s0 ∧ ∃ before, before ++ more = cs ∧ Opened files k flags path s0 before st.2.1 st.2.2.toList := by
          rintro m' ys items rfl
          refine ⟨false,rest,cs',rfl,commands,by simp at len ⊢; omega,by simp,s0,same,before ++ [(c,ns)],by simpa using sum,?_⟩
          have := opened_append opened (c := (c,ns)) (cs := []) ⟨m',ys,[],items,⟨rfl,rfl⟩,rfl⟩
          split <;> simp_all
        cases c with
        | true =>
          simp only [command,ite_true,String.ofList_toList] at one
          split at one
          · rename_i e; cases e
          · rename_i e; exact absurd (List.cons.inj e).1 (by decide +kernel)
          · rename_i e
            obtain ⟨e1,e2⟩ := List.cons.inj e
            obtain ⟨_,e3⟩ := List.cons.inj e2
            subst e1
            subst e3
            rw [arg] at one
            simp only [show ("GROUP" == "ASSERT") = false by decide +kernel,Bool.false_eq_true,↓reduceIte] at one
            obtain ⟨names,got,one⟩ := bound_run one
            cases arguments_body (by decide +kernel) b some_ got
            obtain ⟨⟨m',ys⟩,inner,one⟩ := bound_run one
            obtain ⟨zs,items,rfl⟩ := items_run ns inner
            cases one
            exact finish m' zs items (by simp)
          · rename_i no e
            obtain ⟨_,e2⟩ := List.cons.inj e
            exact (no _ e2.symm).elim
        | false =>
          simp only [command,Bool.false_eq_true,ite_false,String.ofList_toList] at one
          split at one
          · rename_i e; cases e
          · rename_i e; exact absurd (List.cons.inj e).1 (by decide +kernel)
          · rename_i e
            obtain ⟨e1,e2⟩ := List.cons.inj e
            obtain ⟨_,e3⟩ := List.cons.inj e2
            subst e1
            subst e3
            rw [arg] at one
            simp only [show ("INPUT" == "ASSERT") = false by decide +kernel,Bool.false_eq_true,↓reduceIte] at one
            obtain ⟨names,got,one⟩ := bound_run one
            cases arguments_body (by decide +kernel) b some_ got
            obtain ⟨⟨m',ys⟩,inner,one⟩ := bound_run one
            obtain ⟨zs,items,rfl⟩ := items_run ns inner
            cases one
            exact finish m' zs items (by simp)
          · rename_i no e
            obtain ⟨_,e2⟩ := List.cons.inj e
            exact (no _ e2.symm).elim
  · rintro ⟨ts,m,o⟩ ⟨g,rest,more,e,commands,len,first,s0,same,before,sum,opened⟩
    cases g with
    | true => simp [format] at len
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.nil_append] at len
      have : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
      subst this
      cases commands
      rw [List.append_nil] at sum
      exact ⟨s0,same,sum ▸ opened⟩

#print axioms resolved
end ScriptResolve
