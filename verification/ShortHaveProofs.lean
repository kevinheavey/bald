import ShortReachProofs
import ShortStartProofs

/-! Each reference leads to something that is in the file. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name} {changed : Nat → Nat → Nat → Option Nat}

/-- Constants and unwind records are never written, run or copied for a thread. -/
theorem plain_of (src : Parts x c common) (k : Checked c) {q : Nat × Nat} (mq : q ∈ keptIn x c) :
    ((x.at_ q).writes = true ∨ (x.at_ q).threads = true ∨ (x.at_ q).code = true) → (x.at_ q).merges = false ∧ (x.at_ q).frames = false := by
  obtain ⟨h1,h2,h3,h4,_⟩ := mem_kept.mp mq
  intro some_
  constructor
  · rw [Bool.eq_false_iff]
    intro merges
    have p := src.constants k.flat h1 h2 h3 merges
    have inside : q.1 < c.link.source.files.size := Nat.lt_of_lt_of_le h1 src.small
    have count := (src.parted q.1 h1).sections.1
    have mine := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp k.flat c.link.source.files[q.1]! (by rw [getElem!_pos _ q.1 inside]; exact Array.getElem_mem inside))
      (origin_ c q) (by show c.link.source.files[q.1]!.sections[q.2]! ∈ _; rw [getElem!_pos c.link.source.files[q.1]!.sections q.2 (by omega)]; exact Array.getElem_mem (by omega)))).2
    rw [(src.at_ h1 h2).loaded,h3,show Case.mergeable (origin_ c q) = true by rw [← src.merges h1 h2 h3]; exact merges] at mine
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at mine
    have bits := mine.1.1.1.1.1.1.1.1.1.1
    have threads : (x.at_ q).threads = false := by
      unfold Section.threads
      rw [← (src.at_ h1 h2).flags h3,show (origin_ c q).flags &&& 0x400 = 0 by rw [show 0x400 = 0x405 &&& 0x400 by decide,← Nat.and_assoc,bits,Nat.zero_and]]
      rfl
    rcases some_ with e | e | e
    · rw [show (x.at_ q).writes = false from p.writes] at e; cases e
    · rw [threads] at e; cases e
    · rw [show (x.at_ q).code = false from p.code] at e; cases e
  · rw [Bool.eq_false_iff]
    intro frames
    obtain ⟨_,_,_,_,_,_,_,ti,_⟩ := laid (changed := fun _ _ _ => none) src k.once k.tidy k.complete k.listed k.marked h1 h2 h3 h4 frames (fun _ => rfl)
    rcases some_ with e | e | e
    · rw [show (x.at_ q).writes = false from ti.writes] at e; cases e
    · rw [show (x.at_ q).threads = false from ti.threads] at e; cases e
    · rw [show (x.at_ q).code = false from ti.code] at e; cases e

theorem bounds_start (s : String) : SystemLink.Live.Graph.bounds ("__start_"++s) = some s := by
  obtain ⟨t,e,text⟩ := dropped_start s
  unfold SystemLink.Live.Graph.bounds
  rw [e]
  exact congrArg some text

theorem dropped_stop (s : String) : ∃ t, ("__stop_"++s).dropPrefix? "__stop_" = some t ∧ t.toString = s := by
  cases e : ("__stop_"++s).dropPrefix? "__stop_" with
  | none =>
    rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice] at e
    have : ("__stop_"++s).startsWith "__stop_" = true := by
      rw [String.startsWith_string_iff,String.toList_append]
      exact List.prefix_append _ _
    rw [this] at e; cases e
  | some t =>
    refine ⟨t,rfl,?_⟩
    have := String.eq_append_of_dropPrefix?_string_eq_some e
    have := congrArg String.toList this
    simp only [String.toList_append] at this
    exact String.toList_inj.mp (List.append_cancel_left this).symm

theorem bounds_stop (s : String) : SystemLink.Live.Graph.bounds ("__stop_"++s) = some s := by
  have no : ("__stop_"++s).dropPrefix? "__start_" = none := by
    rw [String.dropPrefix?_eq_dropPrefix?_toSlice,String.Slice.dropPrefix?_eq_none_iff,← String.startsWith_eq_startsWith_toSlice,Bool.eq_false_iff]
    intro yes
    rw [String.startsWith_string_iff,String.toList_append] at yes
    obtain ⟨t,e⟩ := yes
    simp at e
  obtain ⟨t,e,text⟩ := dropped_stop s
  unfold SystemLink.Live.Graph.bounds
  rw [no,e]
  exact congrArg some text

theorem split_name {p n : String} (yes : (ascii p).isPrefixOf (ascii n) = true) : ∃ s, n = p++s := by
  have := prefix_ascii yes
  rw [String.startsWith_string_iff] at this
  obtain ⟨t,e⟩ := this
  exact ⟨String.ofList t,String.toList_inj.mp (by rw [String.toList_append,String.toList_ofList]; exact e.symm)⟩

theorem edge_some {n : String} (there : c.places.edge.contains n = true) : ∃ a, c.places.edge[n]? = some a := by
  rw [← Std.HashMap.isSome_getElem?_eq_contains] at there
  exact Option.isSome_iff_exists.mp there

/-- Each name of the linker serves its purpose. -/
theorem serves_all (src : Parts x c common) (k : Checked c) (fit : Fit c β) (same : Same x c common) {n : String} {a : Nat} (at_ : c.places.edge[n]? = some a) {p : Purpose}
    (is : purpose x (ascii n) = some p) : Serves x (image c β) (layoutOf x c common changed) ((layoutOf x c common changed).names (ascii n)) p := by
  have ad := addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds
  have pl := places (changed := changed) src k.complete k.listed k.sections k.stems
  have plain := fun q mq => plain_of (q := q) src k mq
  have h := k.alone β fit
  have there : ["_DYNAMIC","__rela_iplt_start","__rela_iplt_end"].contains n = false → (layoutOf x c common changed).names (ascii n) = some a := by
    intro ne
    simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at ne
    have : c.nowhere n a = false := by simp [Case.nowhere,ne.1]
    rw [names_at,at_,Option.filter_some,this]
    rfl
  unfold purpose at is
  cases found : purposes.find? (ascii ·.1 == ascii n) with
  | some q =>
    rw [found] at is
    cases is
    have named : q.1 = n := ascii_inj (by simpa using List.find?_some found)
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨m,p⟩ := q
    dsimp only at named ⊢
    subst named
    change (m,p) ∈ [("__ehdr_start",.header),("__executable_start",.header),("etext",.codeEnd),("_etext",.codeEnd),("__etext",.codeEnd),
      ("edata",.dataEnd),("_edata",.dataEnd),("__bss_start",.dataEnd),("end",.end_),("_end",.end_),
      ("_GLOBAL_OFFSET_TABLE_",.table),("_TLS_MODULE_BASE_",.threads),("_DYNAMIC",.dynamic),
      ("__rela_iplt_start",.choices false),("__rela_iplt_end",.choices true),
      ("__preinit_array_start",.row (ascii ".preinit_array") false),("__preinit_array_end",.row (ascii ".preinit_array") true),
      ("__init_array_start",.row (ascii ".init_array") false),("__init_array_end",.row (ascii ".init_array") true),
      ("__fini_array_start",.row (ascii ".fini_array") false),("__fini_array_end",.row (ascii ".fini_array") true)] at mem
    have header : m = "__ehdr_start" ∨ m = "__executable_start" → Serves x (image c β) (layoutOf x c common changed) (some a) .header := by
      intro which
      have quiet := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.untouched).2 m (by simpa using which)
      rw [at_] at quiet
      simp only [Option.all_some,Bool.and_eq_true] at quiet
      exact serves_header h k.edges which at_ ⟨h.still quiet.1,h.still quiet.2⟩
    have code := fun which => serves_code pl (limited_code k.edges (name := m) which at_) (fun q mq yes => plain q mq (.inr (.inr yes))) (g := image c β)
    have data := fun which => serves_data pl (limited_data k.edges (name := m) which at_) (fun q mq yes => plain q mq (.inl yes)) (g := image c β)
    have end_ := fun which => serves_end pl (limited_end k.edges (name := m) which at_) (g := image c β)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [there (by decide)]; exact header (by simp)
    · rw [there (by decide)]; exact header (by simp)
    · rw [there (by decide)]; exact code (by simp)
    · rw [there (by decide)]; exact code (by simp)
    · rw [there (by decide)]; exact code (by simp)
    · rw [there (by decide)]; exact data (by simp)
    · rw [there (by decide)]; exact data (by simp)
    · rw [there (by decide)]; exact data (by simp)
    · rw [there (by decide)]; exact end_ (by simp)
    · rw [there (by decide)]; exact end_ (by simp)
    · exact True.intro
    · rw [there (by decide)]; rfl
    · exact (serves_dynamic h k.edges k.pages k.movable ad at_).1
    · exact serves_choices h k.edges k.movable ad rfl (end_ := false) at_
    · exact serves_choices h k.edges k.movable ad rfl (end_ := true) at_
    all_goals rw [there (by decide)]
    · exact family_there src k same (name := ".preinit_array") (start := "__preinit_array_start") (stop := "__preinit_array_end") (by simp) (end_ := false) at_
    · exact family_there src k same (name := ".preinit_array") (start := "__preinit_array_start") (stop := "__preinit_array_end") (by simp) (end_ := true) at_
    · exact family_there src k same (name := ".init_array") (start := "__init_array_start") (stop := "__init_array_end") (by simp) (end_ := false) at_
    · exact family_there src k same (name := ".init_array") (start := "__init_array_start") (stop := "__init_array_end") (by simp) (end_ := true) at_
    · exact family_there src k same (name := ".fini_array") (start := "__fini_array_start") (stop := "__fini_array_end") (by simp) (end_ := false) at_
    · exact family_there src k same (name := ".fini_array") (start := "__fini_array_start") (stop := "__fini_array_end") (by simp) (end_ := true) at_
  | none =>
    rw [found] at is
    dsimp only at is
    have ne : ["_DYNAMIC","__rela_iplt_start","__rela_iplt_end"].contains n = false := by
      rw [Bool.eq_false_iff]
      intro yes
      simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at yes
      rcases yes with rfl | rfl | rfl <;> exact absurd found (by decide +kernel)
    -- The name is `__start_` or `__stop_` with the name of a section.
    obtain ⟨end_,s,rfl,bound,rfl⟩ : ∃ (end_ : Bool) (s : String), n = (if end_ then "__stop_" else "__start_")++s ∧
        SystemLink.Live.Graph.bounds n = some s ∧ p = .row (ascii s) end_ := by
      by_cases one : (ascii "__start_").isPrefixOf (ascii n) = true
      · obtain ⟨s,rfl⟩ := split_name one
        rw [ite_eq_left one,Option.bind_some] at is
        dsimp only at is
        split at is
        · cases is
          refine ⟨false,s,rfl,bounds_start s,?_⟩
          rw [ascii_append,List.drop_left]
        · cases is
      · rw [ite_eq_right one] at is
        by_cases two : (ascii "__stop_").isPrefixOf (ascii n) = true
        · obtain ⟨s,rfl⟩ := split_name two
          rw [ite_eq_left two,Option.bind_some] at is
          dsimp only at is
          split at is
          · cases is
            refine ⟨true,s,rfl,bounds_stop s,?_⟩
            rw [ascii_append,List.drop_left]
          · cases is
        · rw [ite_eq_right two] at is
          cases is
    rw [there ne]
    exact range_there src k same at_ bound

/-- The target of a reference is in the file. -/
theorem has_of (src : Parts x c common) (def_ : Defined x c common) (k : Checked c) (fit : Fit c β) (same : Same x c common) {key : Key} {t : Target} {kind : Nat}
    (meets : Meets x c common key (c.place key) t) (sort_ : c.plan.kind key = kind) (alloc : ∀ g n off, c.place key = .inside g n off → (origin_ c (g,n)).alloc = true)
    {addend : Int} (dynamic : ∀ n weak, t = .open_ n weak → weak = true ∨ ∀ a, c.places.edge[c.label key]? = some a → c.nowhere (c.label key) a = false)
    (gone : ∀ n weak, t = .open_ n weak → c.place key = .missing → weak = true) (ok : c.targets key addend = true) : ((layoutOf x c common changed).shift β).Has x (running c β) (spot x t kind addend).1 := by
  have h := k.alone β fit
  have silent : β = 0 ∨ (layoutOf x c common changed).choices = [] := by
    by_cases two : c.view.kind = 2
    · exact .inl (fit.1 two)
    · exact .inr (ite_eq_right two)
  unfold Case.targets at ok
  generalize place : c.place key = p at meets alloc ok gone
  cases meets with
  | @inside g n off own =>
    obtain ⟨h1,h2,h3⟩ := inside_of src def_ own (alloc _ _ _ rfl)
    dsimp only at ok
    split at ok
    · rename_i merges
      have merges' : (x.at_ (g,n)).merges = true := by rw [src.merges h1 h2 h3]; exact merges
      have out : ∀ i, constantOut c (g,n) (if i < (origin_ c (g,n)).data.size then i else i-1) = false → (g,n) ∈ (layoutOf x c common changed).kept ∧
          (layoutOf x c common changed).omits g n i = false := by
        intro i no
        refine ⟨?_,by rw [(place_constant (q := (g,n)) merges' i).2]; split at no <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact no⟩
        have there : ∃ s a, entryAt c (g,n) s = some a := by
          unfold constantOut at no
          simp only [Bool.not_eq_false'] at no
          obtain ⟨a,e,_⟩ := any_some no
          exact ⟨_,a,e⟩
        obtain ⟨s,a,e⟩ := there
        obtain ⟨i,li,atom⟩ := entry_atom k.complete k.listed e
        exact mem_keptOf src own li atom (.inr (.inl merges'))
      by_cases three : kind = 3
      · unfold spot
        dsimp only
        rw [ite_eq_left ⟨three,merges'⟩]
        refine out _ ?_
        rw [sort_,three] at ok
        unfold constantOut
        dsimp only
        simp only [beq_self_eq_true,ite_true] at ok
        rw [Bool.not_eq_false']
        exact ok
      · unfold spot
        dsimp only
        rw [ite_eq_right fun e => three e.1]
        refine out _ ?_
        have no : (kind == 3) = false := by simpa using three
        rw [sort_,no] at ok
        unfold constantOut
        dsimp only
        simp only [Bool.false_eq_true,ite_false] at ok
        rw [Bool.not_eq_false']
        exact ok
    · rename_i merges
      have flat : (x.at_ (g,n)).merges = false := by rw [src.merges h1 h2 h3]; simpa using merges
      unfold spot
      dsimp only
      rw [ite_eq_right (by rw [flat]; simp)]
      rw [Bool.and_eq_true] at ok
      obtain ⟨b,at_⟩ := Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_eq_contains.trans ok.1)
      obtain ⟨i,li,atom,_⟩ := base_atom k.complete k.listed at_
      have here : (g,n) ∈ (layoutOf x c common changed).kept ∧ (layoutOf x c common changed).omits g n off = false :=
        ⟨mem_keptOf src own li atom (.inl (by rw [at_]; rfl)),(place_whole flat at_ off).2⟩
      exact here
  | @common g n name own =>
    dsimp only at ok
    rw [show Case.mergeable c.link.source.files[g]!.sections[n]! = false from src.unmerged (g,n) _ own,ite_eq_right Bool.false_ne_true,Bool.and_eq_true] at ok
    obtain ⟨b,at_⟩ := Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_eq_contains.trans ok.1)
    exact (common_at (changed := changed) src k.complete k.listed own at_).2
  | number => exact True.intro
  | @edge moves weak name is some_ =>
    dsimp only at ok
    obtain ⟨a,at_⟩ := edge_some ok
    unfold spot
    dsimp only
    subst is
    refine lift_has ⟨h.small,silent⟩ (rounds src k fit) (fun _ _ _ e => by cases e) (fun weak' e => ?_) ?_
    · have label : c.label key = "_DYNAMIC" := ascii_inj (Target.open_.inj e).1
      rw [label] at at_
      exact (serves_dynamic h k.edges k.pages k.movable (addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds) at_).2
    · unfold Layout.Has
      dsimp only
      obtain ⟨p,is⟩ := Option.isSome_iff_exists.mp some_
      rw [is]
      refine ⟨serves_all src k fit same at_ is,fun strong => ?_⟩
      rw [names_at,at_,Option.filter_some]
      rcases dynamic _ _ rfl with e | e
      · rw [e] at strong; cases strong
      · rw [e a at_]; rfl
  | @missing name none_ =>
    unfold spot
    dsimp only
    unfold Layout.Has
    dsimp only
    rw [none_]
  | @vain name weak _ no =>
    -- Such a program has no list of resolvers, so neither end has an address.
    have none_ : ∀ {n : Name}, Vain c n → (layoutOf x c common changed).names n = none := fun no =>
      (addressed (changed := changed) src k.flat k.complete k.listed k.entries k.bounds).gone no
    have weak_ := gone _ _ rfl rfl
    subst weak_
    have ends := fun n is => show ((layoutOf x c common changed).shift β).names n = none from
      (congrArg (Option.map (β+·)) (none_ (n := n) ⟨no.1,is⟩))
    have empty : ((layoutOf x c common changed).shift β).choices = [] := by
      show (layoutOf x c common changed).choices = []
      exact ite_eq_right (k.bounds.vain no.1).1
    unfold spot
    dsimp only
    obtain ⟨last,is⟩ : ∃ last, purpose x name = some (.choices last) := by
      obtain ⟨_,rfl | rfl⟩ := no
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    unfold Layout.Has
    dsimp only
    rw [is]
    refine ⟨?_,fun e => by cases e⟩
    unfold Serves
    dsimp only
    rw [ends _ (.inl rfl),ends _ (.inr rfl)]
    exact ⟨empty,ends _ no.2⟩

end Short
