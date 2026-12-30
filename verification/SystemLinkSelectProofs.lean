import SystemLinkResolve
import CoreLinkClaims
import CoreLinkSearchOrder
import CoreLinkLoop

/-! Which files and definitions a link chooses. `History` says what has
entered the link so far, and that the state of the search is exactly what
these files make of it. The rest follows from it: why each library is there,
which copy of a group stays and which definition of a name wins. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand Summary Table winner offersOf bind_ok require_ok)
open CoreLink.Search (Visits taken)

/-- A file in the link. -/
inductive Entered where
  /-- The input, the same without padding, and the sections of the latter that
  lost to an earlier group. -/
  | object (input tidy : ObjectFile) (lost : HashSet Nat)
  | shared (lib : SharedFile) (summary : Summary Claim)

namespace Entered

def summary : Entered → Summary Claim
  | .object input _ lost => input.summary lost
  | .shared _ s => s

@[simp] def object? : Entered → Option (ObjectFile × ObjectFile × HashSet Nat)
  | .object a b c => some (a,b,c)
  | _ => none

@[simp] def library? : Entered → Option SharedFile
  | .shared l _ => some l
  | _ => none

/-- The groups with which a file competes. -/
def signatures : Entered → List String
  | .object _ tidy _ => tidy.comdats.map (·.signature)
  | _ => []

end Entered

/-- The candidates of a command line know what they offer. -/
def Candidate.Honest (supplied : Outlook) : Candidate → Prop
  | .object f _ s => s = f.summary {}
  | .shared l _ s => s = l.summary supplied

namespace Choosing

/-- A section is lost if a group that contains it has the signature of an
earlier group, in an earlier file or in the same one. -/
def Lost (seen : String → Prop) (groups : List Comdat) (n : Nat) : Prop :=
  ∃ before g after, groups = before++g::after ∧ n ∈ g.members ∧ (seen g.signature ∨ g.signature ∈ before.map (·.signature))

private theorem compete_snoc (seen : HashSet String) (gs : List Comdat) (g : Comdat) :
    compete seen (gs++[g]) = if (compete seen gs).1.contains g.signature then ((compete seen gs).1,(compete seen gs).2.insertMany g.members)
      else ((compete seen gs).1.insert g.signature,(compete seen gs).2) := by
  simp [compete,List.foldl_append]

/-- Only the first group with a signature stays. -/
theorem compete_exact (seen : HashSet String) (groups : List Comdat) :
    (∀ s, s ∈ (compete seen groups).1 ↔ s ∈ seen ∨ s ∈ groups.map (·.signature)) ∧
    ∀ n, n ∈ (compete seen groups).2 ↔ Lost (· ∈ seen) groups n := by
  have grow : ∀ gs : List Comdat, (∀ s, s ∈ (compete seen gs).1 ↔ s ∈ seen ∨ s ∈ gs.map (·.signature)) ∧
      ∀ n, n ∈ (compete seen gs).2 ↔ Lost (· ∈ seen) gs n := by
    intro gs
    suffices ∀ rs : List Comdat, (∀ s, s ∈ (compete seen rs.reverse).1 ↔ s ∈ seen ∨ s ∈ rs.reverse.map (·.signature)) ∧
      ∀ n, n ∈ (compete seen rs.reverse).2 ↔ Lost (· ∈ seen) rs.reverse n by simpa using this gs.reverse
    intro rs
    induction rs with
    | nil => exact ⟨by simp [compete],by simp [compete,Lost]⟩
    | cons g rs ih =>
      obtain ⟨names,lost⟩ := ih
      have split : ∀ n, Lost (· ∈ seen) (rs.reverse++[g]) n ↔ Lost (· ∈ seen) rs.reverse n ∨
          (n ∈ g.members ∧ (g.signature ∈ seen ∨ g.signature ∈ rs.reverse.map (·.signature))) := by
        intro n
        constructor
        · rintro ⟨before,h,after,eq,mem,old⟩
          rcases List.eq_nil_or_concat after with rfl | ⟨rest,last,rfl⟩
          · obtain ⟨rfl,e⟩ := List.append_inj' eq rfl
            cases e
            exact .inr ⟨mem,old⟩
          · have eq : rs.reverse++[g] = (before++h::rest)++[last] := by simpa using eq
            obtain ⟨e,_⟩ := List.append_inj' eq rfl
            exact .inl ⟨before,h,rest,e,mem,old⟩
        · rintro (⟨before,h,after,eq,mem,old⟩ | ⟨mem,old⟩)
          · exact ⟨before,h,after++[g],by simp [eq],mem,old⟩
          · exact ⟨_,g,[],rfl,mem,old⟩
      rw [List.reverse_cons,compete_snoc]
      by_cases h : (compete seen rs.reverse).1.contains g.signature
      · rw [ite_eq_left h]
        have here := (names g.signature).mp (HashSet.contains_iff_mem.mp h)
        refine ⟨fun s => ?_,fun n => ?_⟩
        · rw [names s]
          simp only [List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton]
          exact ⟨fun a => a.imp_right .inl,fun a => a.elim .inl fun b => b.elim .inr fun e => e ▸ here⟩
        · rw [split,← lost n]
          simp only [HashSet.mem_insertMany_list,List.contains_iff_mem]
          exact or_congr_right ⟨fun a => ⟨a,here⟩,(·.1)⟩
      · rw [ite_eq_right h]
        have here : ¬(g.signature ∈ seen ∨ g.signature ∈ rs.reverse.map (·.signature)) := fun a =>
          h (HashSet.contains_iff_mem.mpr ((names _).mpr a))
        refine ⟨fun s => ?_,fun n => ?_⟩
        · simp only [HashSet.mem_insert,names s,List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton,beq_iff_eq]
          exact ⟨fun a => a.elim (fun e => .inr (.inr e.symm)) fun b => b.imp_right .inl,
            fun a => a.elim (.inr ∘ .inl) fun b => b.elim (.inr ∘ .inr) fun e => .inl e.symm⟩
        · rw [split,← lost n]
          exact ⟨.inl,fun a => a.resolve_right fun b => here b.2⟩
  exact grow groups

/-- The files `es` entered the link in this order, after the script's names in
`base`. `needs` are names that something other than a file asks for. -/
structure History (base : Summary Claim) (needs : List Demand) (c : Choosing) (es : List Entered) : Prop where
  table : ∃ ds, c.table.Settled (Claim.join c.multiple) (base :: es.map Entered.summary) ds ∧
    ∀ d, d ∈ ds ↔ d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands
  files : c.files.toList = (es.filterMap Entered.object?).map (·.2.1)
  dropped : c.dropped.toList = (es.filterMap Entered.object?).map (·.2.2)
  /-- In the order of the command at last, which can differ from that of loading in a group. -/
  libraries : c.libraries.toList.Perm (es.filterMap Entered.library?)
  start : c.order[0]? = some .script
  length : c.order.size = es.length+1
  order : ∀ (i : Nat) (e : Entered), es[i]? = some e → match e with
    | .object _ b d => ∃ f, c.order[i+1]? = some (.object f) ∧ c.files[f]? = some b ∧ c.dropped[f]? = some d
    | .shared l _ => ∃ k, c.order[i+1]? = some (.shared k) ∧ c.libraries[k]? = some l
  comdats : ∀ s, s ∈ c.comdats ↔ ∃ e ∈ es, s ∈ e.signatures
  groups : ∀ (before : List Entered) a b d (after : List Entered), es = before ++ Entered.object a b d :: after →
    Tidy.run a = .ok b ∧ ∀ n, n ∈ d ↔ Lost (fun s => ∃ e ∈ before, s ∈ e.signatures) b.comdats n
  machine : ∀ e ∈ es, match e with
    | .object a _ _ => a.machine = c.machine
    | .shared l _ => l.machine = c.machine

/-- The entry of a candidate that was loaded. -/
def Enters : Candidate → Entered → Prop
  | .object f _ _, .object g _ _ => f = g
  | .shared l _ s, .shared k t => l = k ∧ s = t
  | _, _ => False

variable {base : Summary Claim} {needs : List Demand} {c c' : Choosing} {es : List Entered} {supplied : Outlook}

theorem load_history {x : Candidate} (h : History base needs c es) (honest : x.Honest supplied) (ok : c.load x = .ok c') :
    ∃ e, Enters x e ∧ History base needs c' (es++[e]) ∧ c'.multiple = c.multiple ∧ c'.machine = c.machine := by
  obtain ⟨ds,table,asked⟩ := h.table
  have sizes : c.files.size = c.dropped.size := by
    have a := congrArg List.length h.files
    have b := congrArg List.length h.dropped
    simpa using a.trans (by simpa using b.symm)
  cases x with
  | object file always summary =>
    dsimp only [load,split_exact,release_exact] at ok
    simp only [bind_ok,require_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,same,tidy,run,flags,_,t,add,rfl⟩ := ok
    obtain ⟨seen,lost⟩ := compete_exact c.comdats tidy.comdats
    have sum : (if (compete c.comdats tidy.comdats).2.isEmpty then summary else file.summary (compete c.comdats tidy.comdats).2) =
        file.summary (compete c.comdats tidy.comdats).2 := by
      split
      · rename_i e
        rw [show summary = file.summary {} from honest]
        unfold ObjectFile.summary ObjectFile.loses
        have none_ : ∀ n, (compete c.comdats tidy.comdats).2.contains n = false := fun n =>
          HashSet.contains_of_isEmpty e
        simp [none_]
      · rfl
    rw [sum] at add
    have add := CoreLink.Table.add_settled table add
    refine ⟨.object file tidy (compete c.comdats tidy.comdats).2,rfl,⟨⟨_,by simpa [Entered.summary] using add,fun d => ?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · rw [List.mem_append,asked]
      simp only [List.mem_append,List.mem_singleton,Array.mem_toList_iff,or_and_right,exists_or,exists_eq_left,or_assoc]
      rfl
    · simp [h.files,Entered.object?]
    · simp [h.dropped,Entered.object?]
    · rw [List.filterMap_append,List.filterMap_cons_none rfl,List.filterMap_nil,List.append_nil]
      exact h.libraries
    · have := h.start; grind
    · simp [h.length]
    · intro i e hi
      by_cases last : i = es.length
      · subst last
        simp at hi; subst hi
        exact ⟨c.files.size,by simp [← h.length],by simp,by simp [sizes]⟩
      · have hi : es[i]? = some e := by grind
        have := h.order i e hi
        cases e <;> grind
    · intro s
      rw [seen,h.comdats]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      rfl
    · intro before a b d after eq
      rcases CoreLink.snoc_split eq with ⟨rfl,rfl,e⟩ | ⟨rest,eq⟩
      · cases e
        refine ⟨run,fun n => ?_⟩
        rw [lost]
        have : (fun s => s ∈ c.comdats) = fun s => ∃ e ∈ es, s ∈ e.signatures := funext fun s => propext (h.comdats s)
        rw [this]
      · exact h.groups before a b d rest eq
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.machine e he
      · cases List.mem_singleton.mp he; simpa using same
  | shared lib always summary =>
    simp only [load,split_exact,bind_ok,require_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,same,t,add,rfl⟩ := ok
    have add := CoreLink.Table.add_settled table add
    refine ⟨.shared lib summary,⟨rfl,rfl⟩,⟨⟨_,by simpa [Entered.summary] using add,fun d => ?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · rw [List.mem_append,asked]
      simp only [List.mem_append,List.mem_singleton,Array.mem_toList_iff,or_and_right,exists_or,exists_eq_left,or_assoc]
      rfl
    · simp [h.files,Entered.object?]
    · simp [h.dropped,Entered.object?]
    · simpa [Entered.library?] using h.libraries.append_right [lib]
    · have := h.start; grind
    · simp [h.length]
    · intro i e hi
      by_cases last : i = es.length
      · subst last
        simp at hi; subst hi
        exact ⟨c.libraries.size,by simp [← h.length],by simp⟩
      · have hi : es[i]? = some e := by grind
        have := h.order i e hi
        cases e <;> grind
    · intro s
      rw [h.comdats]
      simp [or_and_right,exists_or,Entered.signatures]
    · intro before a b d after eq
      rcases CoreLink.snoc_split eq with ⟨rfl,rfl,e⟩ | ⟨rest,eq⟩
      · cases e
      · exact h.groups before a b d rest eq
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.machine e he
      · cases List.mem_singleton.mp he; simpa using same

/-! ## Why a file is in the link -/

/-- No file or script so far defines the name, and something asks for it. -/
def Open (base : Summary Claim) (needs : List Demand) (es : List Entered) (name : String) : Prop :=
  (∀ s ∈ base :: es.map Entered.summary, ∀ o ∈ s.offers, o.name ≠ name) ∧
    ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = name ∧ d.pulls = true

/-- A file that is already there wants this name from the same output. -/
def Sheltered (es : List Entered) (name : String) : Prop :=
  ∃ f ∈ es.filterMap Entered.object?, ∃ s ∈ f.2.1.symbols, (s.location == .undefined) = true ∧ s.visibility ≠ 0 ∧ s.name = name

theorem History.sheltered_iff (h : History base needs c es) (name : String) : c.sheltered name = true ↔ Sheltered es name := by
  unfold sheltered Sheltered
  rw [← Array.any_toList,h.files,List.any_map,List.any_eq_true]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  simp only [Function.comp_apply,Array.any_eq_true',Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_assoc]

/-- An archive member supplies a missing name. A library has a new SONAME, and
is either wanted in any case or supplies a missing name that no file wants from
the same output. That a library asks
for the name counts only if the loader does not find this one through the others. -/
def Reason (base : Summary Claim) (needs : List Demand) (es : List Entered) : Candidate → Prop
  | .object _ always s => always = true ∨ ∃ o ∈ s.offers, Open base needs es o.name
  | .shared lib always s => (∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname) ∧ (always = true ∨
      ∃ o ∈ s.offers, Open base needs es o.name ∧
        ((∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = o.name ∧ d.strict = true) ∨
          lib.named (es.filterMap Entered.library?) = false) ∧ ¬Sheltered es o.name)

/-- The offers of one name, and which of them wins. -/
def Leads (multiple : Bool) (base : Summary Claim) (es : List Entered) (name : String) (claim : Claim) : Prop :=
  ∃ d, winner (Claim.join multiple) name (offersOf (base :: es.map Entered.summary) name) = .ok (some d) ∧ d.claim = claim

/-- In GNU ld's order, an archive member also comes in if it initializes a name
that only has tentative definitions so far. Its definition is strong, and not a
function. The same is true of a library, if none of the definitions is hidden
and no file wants the name from the same output. -/
def Initializes (multiple : Bool) (base : Summary Claim) (es : List Entered) : Candidate → Prop
  | .object f _ s => ∃ o ∈ s.offers, o.claim = .regular false ∧ f.symbols[o.symbol]!.kind ≠ 2 ∧
      ∃ n a h, Leads multiple base es o.name (.common n a h)
  | .shared lib _ s => (∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname) ∧ ∃ o ∈ s.offers, o.claim = .shared .replaces ∧
      (∃ n a, Leads multiple base es o.name (.common n a false)) ∧ ¬Sheltered es o.name

theorem History.open_iff (h : History base needs c es) (n : String) :
    (c.table.find? n).any CoreLink.Global.missing = true ↔ Open base needs es n := by
  obtain ⟨ds,table,asked⟩ := h.table
  simp only [table.missing,asked]
  rfl

theorem History.wants_iff (h : History base needs c es) (x : Candidate) : c.wants x = true ↔ Reason base needs es x := by
  cases x with
  | object file always s =>
    simp only [wants,Bool.or_eq_true,CoreLink.Table.wants,Array.any_eq_true',h.open_iff,Reason]
  | shared lib always s =>
    obtain ⟨ds,table,asked⟩ := h.table
    have libs : ∀ p : SharedFile → Bool, c.libraries.any p = true ↔ ∃ l ∈ es.filterMap Entered.library?, p l = true := fun p => by
      rw [← Array.any_toList,List.any_eq_true]
      exact exists_congr fun l => and_congr_left fun _ => h.libraries.mem_iff
    have strict : ∀ n, (c.table.find? n).any (·.strict) = true ↔
        ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ d.strict = true :=
      fun n => by simp only [table.strict n,asked]
    simp only [wants,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,libs,Bool.or_eq_true,Array.any_eq_true',Reason]
    refine and_congr (by simp) (or_congr_right (exists_congr fun o => and_congr_right fun _ => ?_))
    rw [← h.open_iff,← strict]
    have named : (!lib.named c.libraries.toList) = true ↔ ¬lib.named (es.filterMap Entered.library?) = true := by
      rw [SharedFile.named_perm h.libraries,Bool.not_eq_true',Bool.not_eq_true]
    rw [← named,← h.sheltered_iff,Bool.not_eq_true,← Bool.not_eq_true']
    cases c.table.find? o.name <;> simp only [Option.any_some,Option.any_none,Bool.and_eq_true,Bool.or_eq_true,Bool.false_eq_true,false_and,and_assoc]

theorem History.initializes_iff (h : History base needs c es) (x : Candidate) :
    c.initializes x = true ↔ Initializes c.multiple base es x := by
  obtain ⟨ds,table,_⟩ := h.table
  cases x with
  | shared lib always s =>
    have wins : ∀ n, ((c.table.find? n).bind (·.chosen)).any (·.claim matches .common _ _ false) = true ↔
        ∃ m a, Leads c.multiple base es n (.common m a false) := by
      intro n
      unfold Leads
      rw [table.chosen n]
      cases (c.table.find? n).bind (·.chosen) with
      | none => simp
      | some d => cases e : d.claim with
        | common m a h => cases h <;> simp [e]
        | _ => simp [e]
    have fresh : (!c.libraries.any (·.soname == lib.soname)) = true ↔ ∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname := by
      rw [Bool.not_eq_true',← Bool.not_eq_true,← Array.any_toList,List.any_eq_true]
      simp only [beq_iff_eq,not_exists,not_and,h.libraries.mem_iff,ne_eq]
    simp only [initializes,Initializes,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,fresh,Bool.not_eq_true',and_assoc]
    refine and_congr_right fun _ => exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← h.sheltered_iff,Bool.not_eq_true]
    exact and_congr_left fun _ => wins o.name
  | object f always s =>
    have wins : ∀ n, ((c.table.find? n).bind (·.chosen)).any (·.claim matches .common ..) = true ↔ ∃ m a h, Leads c.multiple base es n (.common m a h) := by
      intro n
      unfold Leads
      rw [table.chosen n]
      cases (c.table.find? n).bind (·.chosen) with
      | none => simp
      | some d => cases e : d.claim <;> simp [e]
    simp only [initializes,Initializes,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,and_assoc]
    exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => wins o.name

theorem History.search_iff (h : History base needs c es) (x : Candidate) :
    search.wants c x = true ↔ Initializes c.multiple base es x ∨ Reason base needs es x := by
  rw [← h.initializes_iff,← h.wants_iff]
  exact Bool.or_eq_true (c.initializes x) (c.wants x) ▸ Iff.rfl

inductive Pairs (r : α → β → Prop) : List α → List β → Prop
  | nil : Pairs r [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} (first : r a b) (rest : Pairs r as bs) : Pairs r (a::as) (b::bs)

/-- Everything that a search loads enters in this order, for its reason. -/
theorem loads_history {ms : List Candidate} (h : History base needs c es) (honest : ∀ m ∈ ms, m.Honest supplied)
    (ok : search.Loads c ms c') :
    ∃ more, History base needs c' (es++more) ∧ Pairs Enters ms more ∧ c'.multiple = c.multiple ∧ c'.machine = c.machine ∧
      ∀ before e after, more = before ++ e::after → ∃ m ∈ ms, Enters m e ∧
        (Initializes c.multiple base (es++before) m ∨ Reason base needs (es++before) m) := by
  induction ok generalizing es with
  | none => exact ⟨[],by simpa using h,.nil,rfl,rfl,by simp⟩
  | @more s t u m ms wanted loaded _ ih =>
    obtain ⟨e,enters,next,m1,m2⟩ := load_history h (honest m List.mem_cons_self) loaded
    obtain ⟨more,done,pairs,m3,m4,why⟩ := ih next fun n hn => honest n (List.mem_cons_of_mem _ hn)
    refine ⟨e::more,by simpa using done,.cons enters pairs,m3.trans m1,m4.trans m2,fun before f after eq => ?_⟩
    cases before with
    | nil =>
      cases eq
      exact ⟨m,List.mem_cons_self,enters,by simpa using (h.search_iff m).mp wanted⟩
    | cons _ before =>
      obtain ⟨e',tail⟩ := List.cons.inj eq
      subst e'
      obtain ⟨n,hn,a,b⟩ := why before f after tail
      exact ⟨n,List.mem_cons_of_mem _ hn,a,by rw [m1] at b; simpa using b⟩

/-! ## The order of the libraries -/

theorem places_perm (c : Choosing) : c.places.Perm (List.range c.libraries.size) := List.mergeSort_perm _ _

/-- To number the libraries in another order changes nothing else. -/
theorem arrange_history (h : History base needs c es) : History base needs c.arrange es := by
  unfold arrange
  split
  · exact h
  have whole : (List.range c.libraries.size).map (c.libraries[·]!) = c.libraries.toList := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < c.libraries.size <;> simp [lt]
  refine ⟨h.table,h.files,h.dropped,?_,?_,by simpa using h.length,fun i e hi => ?_,h.comdats,h.groups,h.machine⟩
  · refine List.Perm.trans ?_ h.libraries
    have := c.places_perm.map (c.libraries[·]!)
    rwa [whole] at this
  · simp [h.start]
  · have old := h.order i e hi
    cases e with
    | object a b d =>
      obtain ⟨f,at_,rest⟩ := old
      exact ⟨f,by simp [at_],rest⟩
    | shared l s =>
      obtain ⟨k,at_,lib⟩ := old
      have lt : k < c.libraries.size := (Array.getElem?_eq_some_iff.mp lib).1
      have mem : k ∈ c.places := c.places_perm.mem_iff.mpr (List.mem_range.mpr lt)
      have place := List.idxOf_lt_length_of_mem mem
      refine ⟨c.places.idxOf k,by simp [at_],?_⟩
      simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem place,List.getElem_idxOf place,Option.map_some]
      simp [getElem!_def,lib]

/-- They are in the order of the command. -/
theorem arrange_sorted (c : Choosing) : c.arrange.libraries.toList.Pairwise fun a b => a.place ≤ b.place := by
  have sorted : c.places.Pairwise fun i j => c.libraries[i]!.place ≤ c.libraries[j]!.place := by
    have := List.pairwise_mergeSort (le := fun i j => decide (c.libraries[i]!.place ≤ c.libraries[j]!.place))
      (fun a b c x y => by simp at x y ⊢; omega) (fun a b => by simp; omega) (List.range c.libraries.size)
    exact this.imp fun h => by simpa using h
  unfold arrange
  split
  · rename_i same
    rw [show c.places = _ from by simpa using same] at sorted
    have whole : (List.range c.libraries.size).map (c.libraries[·]!) = c.libraries.toList := by
      apply List.ext_getElem?
      intro i
      by_cases lt : i < c.libraries.size <;> simp [lt]
    rw [← whole]
    exact List.pairwise_map.mpr sorted
  · exact List.pairwise_map.mpr sorted

theorem arrange_same (c : Choosing) : c.arrange.table = c.table ∧ c.arrange.files = c.files ∧ c.arrange.dropped = c.dropped ∧
    c.arrange.multiple = c.multiple ∧ c.arrange.machine = c.machine ∧ c.arrange.flags = c.flags := by
  unfold arrange; split <;> simp

end Choosing

/-! ## The inputs of a command -/

/-- The candidates of an input. -/
inductive Input.Has (supplied : Outlook) : Input → Candidate → Prop
  | object (f : ObjectFile) : Has supplied (.object f) (.object f true (f.summary {}))
  | shared (l : SharedFile) (asNeeded : Bool) : Has supplied (.shared l asNeeded) (.shared l (!asNeeded) (l.summary supplied))
  | member {ms : Array ObjectFile} {f : ObjectFile} (whole : Bool) (mem : f ∈ ms) :
      Has supplied (.archive ms whole) (.object f whole (f.summary {}))
  | group {items : List Input} {i : Input} {x : Candidate} (mem : i ∈ items) (has : Has supplied i x) :
      Has supplied (.group items) x

theorem Input.Has.honest {supplied : Outlook} {i : Input} {x : Candidate} (h : i.Has supplied x) : x.Honest supplied := by
  induction h with
  | object | shared | member => rfl
  | group _ _ ih => exact ih

mutual
private theorem pools_has (supplied : Outlook) : ∀ (i : Input) (x : Candidate), x ∈ (i.pools supplied).flatten ↔ i.Has supplied x
  | .object f, x => by
    simp only [Input.pools,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton]
    exact ⟨fun h => h ▸ .object f,fun h => by cases h; rfl⟩
  | .shared l n, x => by
    simp only [Input.pools,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton]
    exact ⟨fun h => h ▸ .shared l n,fun h => by cases h; rfl⟩
  | .archive ms w, x => by
    simp only [Input.pools,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map,Array.mem_toList_iff]
    exact ⟨fun ⟨f,hf,e⟩ => e ▸ .member w hf,fun h => by cases h with | member _ m => exact ⟨_,m,rfl⟩⟩
  | .group items, x => by
    rw [Input.pools,go_has supplied items x]
    exact ⟨fun ⟨i,m,h⟩ => .group m h,fun h => by cases h with | group m h => exact ⟨_,m,h⟩⟩
  | .behind _, x | .asks _, x => ⟨fun h => by simp [Input.pools] at h,fun h => by cases h⟩
private theorem go_has (supplied : Outlook) : ∀ (is : List Input) (x : Candidate),
    x ∈ (Input.pools.go supplied is).flatten ↔ ∃ i ∈ is, i.Has supplied x
  | [], x => by simp [Input.pools.go]
  | i::is, x => by
    rw [Input.pools.go,List.flatten_append,List.mem_append,pools_has supplied i x,go_has supplied is x]
    simp
end

theorem Input.mem_pools {supplied : Outlook} {i : Input} {x : Candidate} :
    x ∈ (i.pools supplied).flatten ↔ i.Has supplied x := pools_has supplied i x

/-- The names that a script always assigns come first. -/
def Request.base (q : Request) : Summary Claim :=
  ⟨"linker script",(q.assigned.map fun n => ⟨n,0,.assigned⟩).toArray,#[]⟩

def Request.needs (q : Request) : List Demand := q.wanted.map fun name => ⟨name,0,true,true⟩

theorem Request.begin_history {q : Request} {c : Choosing} (ok : q.begin_ = .ok c) :
    c.History q.base [] [] ∧ c.multiple = q.multiple ∧ c.machine = q.machine := by
  simp only [begin_,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨t,add,rfl⟩ := ok
  have := CoreLink.Table.add_settled CoreLink.Table.empty_settled add
  exact ⟨⟨⟨_,this,by simp⟩,rfl,rfl,.refl _,rfl,rfl,by simp,by simp,by simp,by simp⟩,rfl,rfl⟩

/-- Only the names count that something asks for, not their order. -/
theorem Choosing.History.same {base : Summary Claim} {needs others : List Demand} {c : Choosing} {es : List Entered} (h : c.History base needs es)
    (eq : ∀ d, d ∈ needs ↔ d ∈ others) : c.History base others es := by
  obtain ⟨ds,table,each⟩ := h.table
  exact {h with table := ⟨ds,table,fun d => by rw [each,eq]⟩}

theorem Choosing.History.need {base : Summary Claim} {needs more : List Demand} {c : Choosing} {es : List Entered}
    {t : Table Claim} (h : c.History base needs es) (ok : c.table.need more = .ok t) :
    ({c with table := t} : Choosing).History base (needs++more) es := by
  obtain ⟨ds,table,asked⟩ := h.table
  exact ⟨⟨_,CoreLink.Table.need_settled table ok,fun d => by simp only [List.mem_append,asked]; grind⟩,
    h.files,h.dropped,h.libraries,h.start,h.length,h.order,h.comdats,h.groups,h.machine⟩

/-- The files that GNU ld's order chooses from a command line, before the
layout gives any names. -/
structure Request.Chooses (q : Request) (inputs : List Input) (c : Choosing) (es : List Entered) : Prop where
  history : c.History q.base q.needs es
  settings : c.multiple = q.multiple ∧ c.machine = q.machine
  /-- Each file comes from an input and has a reason when it enters. -/
  why : ∀ before e after, es = before ++ e::after → ∃ i ∈ inputs, ∃ x, i.Has q.supplied x ∧ Choosing.Enters x e ∧
    (Choosing.Initializes q.multiple q.base before x ∨ Choosing.Reason q.base q.needs before x)

/-- A name of the command between the inputs. If it is mentioned already, it isn't asked for before the end. -/
inductive Request.Asks (q : Request) (c : Choosing) (name : String) : Choosing → Prop
  | known (old : name ∉ q.wanted ∨ (c.table.find? name).isSome = true) : Asks q c name c
  | new {t : Table Claim} (wanted : name ∈ q.wanted) (new : c.table.find? name = none) (added : c.table.need [⟨name,0,true,true⟩] = .ok t) :
      Asks q c name {c with table := t}

/-- The first round over a group with such names: each archive is searched in turn, and a name is asked for where it stands. -/
inductive Request.Round (q : Request) : Choosing → List Input → Choosing → List (List Candidate) → Prop
  | done (c : Choosing) : Round q c [] c []
  | ask {c d e : Choosing} {x : Input} {xs : List Input} {name : String} {left : List (List Candidate)} (asked : x.asked = some name) (asks : q.Asks c name d)
      (next : Round q d xs e left) : Round q c (x::xs) e left
  | search {c d e : Choosing} {x : Input} {xs : List Input} {left more : List (List Candidate)} (file : x.asked = none)
      (once : CoreLink.Search.Rounds Choosing.search c (x.pools q.supplied) d left) (next : Round q d xs e more) : Round q c (x::xs) e (left++more)

/-- What happens to an input before the ordinary search. Only a group with such names has a round of its own. -/
inductive Request.Enters (q : Request) (c : Choosing) : Input → Choosing → List (List Candidate) → Prop
  | plain {x : Input} (names : x.names = []) : Enters q c x c (x.pools q.supplied)
  | group {items : List Input} {d : Choosing} {left : List (List Candidate)} (names : (Input.group items).names ≠ []) (first : q.Round c items d left) :
      Enters q c (.group items) d left

/-- The order in which GNU ld goes through the inputs. The rules leave no choice. -/
inductive Request.Walks (q : Request) : Choosing → List Input → Choosing → Prop
  | done (c : Choosing) : Walks q c [] c
  | ask {c d e : Choosing} {x : Input} {xs : List Input} {name : String} (asked : x.asked = some name) (asks : q.Asks c name d) (next : Walks q d xs e) :
      Walks q c (x::xs) e
  /-- An input is searched where it stands. -/
  | search {c d e f : Choosing} {x : Input} {xs : List Input} {pools rest : List (List Candidate)} (file : x.asked = none) (enters : q.Enters c x d pools)
      (settled : CoreLink.Search.Settles Choosing.search d pools e rest) (next : Walks q e xs f) : Walks q c (x::xs) f

theorem Request.ask_iff {q : Request} {c d : Choosing} {name : String} : q.ask c name = .ok d ↔ q.Asks c name d := by
  unfold ask
  constructor
  · intro ok
    split at ok
    · rename_i old; cases ok; exact .known (by simpa using old)
    · rename_i old
      simp only [Bool.or_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,not_or,Classical.not_not,Option.not_isSome_iff_eq_none] at old
      split at ok
      · cases ok
      · rename_i added; cases ok; exact .new old.1 old.2 added
  · intro h
    cases h with
    | known old => rw [ite_eq_left (by simpa using old)]
    | new wanted new added => rw [ite_eq_right (by simp [wanted,new])]; simp only [added]

theorem Request.round_iff {q : Request} {inputs : List Input} {c d : Choosing} {left : List (List Candidate)} :
    q.round c inputs = .ok (d,left) ↔ q.Round c inputs d left := by
  constructor
  · intro ok
    induction inputs generalizing c left with
    | nil => cases ok; exact .done _
    | cons x xs ih =>
      unfold round at ok
      split at ok
      · rename_i asked
        split at ok
        · cases ok
        · rename_i asks; exact .ask asked (ask_iff.mp asks) (ih ok)
      · rename_i file
        split at ok
        · cases ok
        · rename_i once
          split at ok
          · cases ok
          · rename_i more; cases ok; exact .search file (CoreLink.Search.rounds_iff.mp once) (ih more)
  · intro h
    induction h with
    | done => rfl
    | ask asked asks _ ih => unfold round; simp only [asked,ask_iff.mpr asks]; exact ih
    | search file once _ ih => unfold round; simp only [file,CoreLink.Search.rounds_iff.mpr once,ih]

theorem Request.enter_iff {q : Request} {x : Input} {c d : Choosing} {pools : List (List Candidate)} (file : x.asked = none) : q.enter c x = .ok (d,pools) ↔ q.Enters c x d pools := by
  constructor
  · intro ok
    unfold enter at ok
    split at ok
    · split at ok
      · rename_i names; cases ok; exact .plain (List.isEmpty_iff.mp names)
      · rename_i names; exact .group (by simpa using names) (round_iff.mp ok)
    · rename_i other
      cases ok
      cases x with
      | group items => exact absurd rfl (other items)
      | asks name => cases file
      | _ => exact .plain rfl
  · intro h
    cases h with
    | plain names => unfold enter; split <;> simp [names]
    | group names first => unfold enter; simp only [List.isEmpty_iff,names,ite_false]; exact round_iff.mpr first

theorem Request.walk_iff {q : Request} {inputs : List Input} {c d : Choosing} : q.walk c inputs = .ok d ↔ q.Walks c inputs d := by
  constructor
  · intro ok
    induction inputs generalizing c with
    | nil => cases ok; exact .done _
    | cons x xs ih =>
      unfold walk at ok
      split at ok
      · rename_i asked
        split at ok
        · cases ok
        · rename_i asks; exact .ask asked (ask_iff.mp asks) (ih ok)
      · rename_i file
        split at ok
        · cases ok
        · rename_i enters
          split at ok
          · cases ok
          · rename_i settled; exact .search file (enter_iff file |>.mp enters) (CoreLink.Search.settles_iff.mp settled) (ih ok)
  · intro h
    induction h with
    | done => rfl
    | ask asked asks _ ih => unfold walk; simp only [asked,ask_iff.mpr asks]; exact ih
    | search file enters settled _ ih => unfold walk; simp only [file,(enter_iff file).mpr enters,CoreLink.Search.settles_iff.mpr settled]; exact ih

theorem Input.unasked {x : Input} (plain : x.names = []) : x.asked = none := by
  cases x <;> first | rfl | cases plain

/-- Without such names, this is the search of all inputs. -/
theorem Request.walk_plain {q : Request} {inputs : List Input} (plain : ∀ x ∈ inputs, x.names = []) (c : Choosing) :
    q.walk c inputs = Choosing.search.run c (inputs.map (Input.pools q.supplied)) := by
  induction inputs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have none_ := plain x List.mem_cons_self
    unfold walk
    simp only [Input.unasked none_,(enter_iff (Input.unasked none_)).mpr (.plain none_),CoreLink.Search.run,List.map_cons,List.foldlM_cons]
    cases Choosing.search.settle c (x.pools q.supplied) with
    | error => rfl
    | ok r => exact ih (fun y hy => plain y (List.mem_cons_of_mem _ hy)) r.1

theorem Request.choose_plain {q : Request} {inputs : List Input} (plain : ∀ x ∈ inputs, x.names = []) : q.choose inputs = (do
    let c ← q.begin_
    let table ← c.table.need q.needs
    return (← Choosing.search.run {c with table} (inputs.map (Input.pools q.supplied))).arrange) := by
  have none_ : inputs.flatMap Input.names = [] := List.flatMap_eq_nil_iff.mpr plain
  have split : q.wanted.partition ([] : List String).contains = ([],q.wanted) := by
    rw [List.partition_eq_filter_filter]; simp
  unfold choose
  simp only [none_,split,walk_plain plain]
  refine bind_congr fun c => bind_congr fun t => ?_
  cases Choosing.search.run {c with table := t} (inputs.map (Input.pools q.supplied)) <;> rfl

namespace Choosing

/-- What somebody asks for stays a reason if more is asked for. -/
theorem Reason.more {base : Summary Claim} {needs more : List Demand} (sub : ∀ d ∈ needs, d ∈ more) {es : List Entered} {x : Candidate} (h : Reason base needs es x) :
    Reason base more es x := by
  have wider : ∀ {n : String} {p : Demand → Prop}, (∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ p d) →
      ∃ d, (d ∈ more ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ p d := fun ⟨d,h,rest⟩ => ⟨d,h.imp_left (sub d),rest⟩
  cases x with
  | object => exact h.imp_right fun ⟨o,ho,free,asked⟩ => ⟨o,ho,free,wider asked⟩
  | shared => exact ⟨h.1,h.2.imp_right fun ⟨o,ho,⟨free,asked⟩,why⟩ => ⟨o,ho,⟨free,wider asked⟩,why.imp_left (Or.imp_left wider)⟩⟩

/-- What a part of the walk adds: files for which `P` holds, each with its reason, and names that the command asks for. -/
structure Gains (q : Request) (P : Candidate → Prop) (c d : Choosing) : Prop where
  adds : ∀ {es : List Entered} {ns : List Demand}, c.History q.base ns es → (∀ n ∈ ns, n ∈ q.needs) → ∃ more ms, d.History q.base ms (es++more) ∧ (∀ n ∈ ns, n ∈ ms) ∧ (∀ n ∈ ms, n ∈ q.needs) ∧
    d.multiple = c.multiple ∧ d.machine = c.machine ∧ ∀ before e after, more = before ++ e::after → ∃ x, P x ∧ Enters x e ∧
      (Initializes c.multiple q.base (es++before) x ∨ Reason q.base q.needs (es++before) x)

variable {q : Request} {P Q : Candidate → Prop} {d e : Choosing}

theorem Gains.refl (c : Choosing) : Gains q P c c :=
  ⟨fun {_ ns} past sub => ⟨[],ns,by simpa using past,fun _ h => h,sub,rfl,rfl,by simp⟩⟩

theorem Gains.mono (h : Gains q P c d) (sub : ∀ x, P x → Q x) : Gains q Q c d := ⟨fun past asked => by
  obtain ⟨more,ms,a,b,c,d,e,why⟩ := h.adds past asked
  exact ⟨more,ms,a,b,c,d,e,fun x y z eq => by obtain ⟨i,hi,r⟩ := why x y z eq; exact ⟨i,sub i hi,r⟩⟩⟩

theorem Gains.trans (h : Gains q P c d) (k : Gains q P d e) : Gains q P c e := by
  constructor
  intro es ns past sub
  obtain ⟨one,ks,mid,b1,s1,m1,m2,why⟩ := h.adds past sub
  obtain ⟨more,ms,a,b,c',m3,m4,later⟩ := k.adds mid s1
  refine ⟨one++more,ms,by simpa using a,fun n hn => b n (b1 n hn),c',m3.trans m1,m4.trans m2,fun before e after eq => ?_⟩
  rcases List.append_eq_append_iff.mp eq with ⟨gap,rfl,tail⟩ | ⟨gap,rfl,tail⟩
  · obtain ⟨y,has,enters,reason⟩ := later gap e after tail
    exact ⟨y,has,enters,by rw [m1] at reason; simpa using reason⟩
  · cases gap with
    | nil =>
      obtain ⟨y,has,enters,reason⟩ := later [] e after (by simpa using tail.symm)
      exact ⟨y,has,enters,by rw [m1] at reason; simpa using reason⟩
    | cons f gap =>
      obtain ⟨rfl,_⟩ := List.cons.inj tail
      exact why before e gap rfl

theorem Gains.ask {name : String} (h : q.Asks c name d) : Gains q P c d := by
  cases h with
  | known => exact .refl _
  | new wanted _ added =>
    constructor
    intro es ns past sub
    refine ⟨[],_,by simpa using past.need added,fun n hn => List.mem_append_left _ hn,fun n hn => ?_,rfl,rfl,by simp⟩
    rcases List.mem_append.mp hn with hn | hn
    · exact sub n hn
    · rw [List.mem_singleton.mp hn]; exact List.mem_map_of_mem (f := fun name => (⟨name,0,true,true⟩ : Demand)) wanted

theorem Gains.visits {vs : List (Candidate × Bool)} (h : Visits search c vs d) (from_ : ∀ v ∈ vs, P v.1) (honest : ∀ x, P x → x.Honest q.supplied) :
    Gains q P c d := by
  constructor
  intro es ns past sub
  have from_ : ∀ m ∈ taken vs, P m := fun m hm => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    exact from_ v (List.mem_filter.mp hv).1
  obtain ⟨one,mid,_,m1,m2,why⟩ := loads_history past (fun m hm => honest m (from_ m hm)) h.loads
  exact ⟨one,ns,mid,fun _ h => h,sub,m1,m2,fun before e after eq => by
    obtain ⟨m,hm,enters,reason⟩ := why before e after eq
    exact ⟨m,from_ m hm,enters,reason.imp_right (Reason.more sub)⟩⟩

end Choosing

/-- What the first round over a group loads, and that the rest comes from the group. -/
theorem Request.Round.gains {q : Request} {inputs : List Input} {c d : Choosing} {left : List (List Candidate)} (h : q.Round c inputs d left) :
    Choosing.Gains q (fun x => ∃ i ∈ inputs, i.Has q.supplied x) c d ∧ ∀ x ∈ left.flatten, ∃ i ∈ inputs, i.Has q.supplied x := by
  have wider : ∀ {i : Input} {is : List Input} (x : Candidate), (∃ j ∈ is, j.Has q.supplied x) → ∃ j ∈ i::is, j.Has q.supplied x :=
    fun _ ⟨j,hj,has⟩ => ⟨j,List.mem_cons_of_mem _ hj,has⟩
  induction h with
  | done c => exact ⟨.refl c,by simp⟩
  | ask _ asks _ ih => exact ⟨(Choosing.Gains.ask asks).trans (ih.1.mono wider),fun x hx => wider x (ih.2 x hx)⟩
  | search _ once _ ih =>
    obtain ⟨vs,visits,_,within,rest⟩ := once.looks
    refine ⟨(Choosing.Gains.visits visits (fun v hv => ⟨_,List.mem_cons_self,Input.mem_pools.mp (within v hv)⟩) fun _ ⟨_,_,has⟩ => has.honest).trans
      (ih.1.mono wider),fun x hx => ?_⟩
    rw [List.flatten_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨_,List.mem_cons_self,Input.mem_pools.mp (within _ (rest x hx))⟩
    · exact wider x (ih.2 x hx)

/-- What a walk through the inputs loads. -/
theorem Request.Walks.gains {q : Request} {inputs : List Input} {c d : Choosing} (h : q.Walks c inputs d) :
    Choosing.Gains q (fun x => ∃ i ∈ inputs, i.Has q.supplied x) c d := by
  have wider : ∀ {i : Input} {is : List Input} (x : Candidate), (∃ j ∈ is, j.Has q.supplied x) → ∃ j ∈ i::is, j.Has q.supplied x :=
    fun _ ⟨j,hj,has⟩ => ⟨j,List.mem_cons_of_mem _ hj,has⟩
  induction h with
  | done c => exact .refl c
  | ask _ asks _ ih => exact (Choosing.Gains.ask asks).trans (ih.mono wider)
  | @search c d _ _ x _ pools _ _ enters settled _ ih =>
    have first : Choosing.Gains q (fun y => x.Has q.supplied y) c d ∧ ∀ y ∈ pools.flatten, x.Has q.supplied y := by
      cases enters with
      | plain => exact ⟨.refl c,fun y hy => Input.mem_pools.mp hy⟩
      | group _ first => exact ⟨first.gains.1.mono fun y ⟨i,hi,has⟩ => .group hi has,fun y hy => by obtain ⟨i,hi,has⟩ := first.gains.2 y hy; exact .group hi has⟩
    obtain ⟨vs,visits,_,within,_⟩ := settled.looks
    exact ((first.1.trans (.visits visits (fun v hv => first.2 _ (within v hv)) fun _ has => has.honest)).mono fun y has => ⟨x,List.mem_cons_self,has⟩).trans (ih.mono wider)

theorem Request.choose_chooses {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c) :
    ∃ es, q.Chooses inputs c es ∧ ∃ s d t first, s.History q.base first [] ∧ (∀ n ∈ first, n ∈ q.needs) ∧ q.Walks s inputs d ∧ c = ({d with table := t} : Choosing).arrange := by
  simp only [Request.choose,bind_ok] at ok
  obtain ⟨b,start,t,asked,d,ran,u,all,eq⟩ := ok
  cases eq
  rw [List.partition_eq_filter_filter] at asked all
  have walks := Request.walk_iff.mp ran
  obtain ⟨h,m1,m2⟩ := Request.begin_history start
  have h := h.need asked
  rw [List.nil_append] at h
  have early : ∀ (p : String → Bool), ∀ n ∈ (q.wanted.filter p).map (fun name => (⟨name,0,true,true⟩ : Demand)), n ∈ q.needs := fun p n hn => by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    exact List.mem_map_of_mem (f := fun name => (⟨name,0,true,true⟩ : Demand)) (List.mem_filter.mp hm).1
  obtain ⟨es,ms,past,more,sub,m3,m4,why⟩ := walks.gains.adds h (early _)
  have done := (past.need all).same (others := q.needs) fun n => by
    constructor
    · intro hn
      rcases List.mem_append.mp hn with hn | hn
      · exact sub n hn
      · exact early _ n hn
    · intro hn
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
      by_cases l : (inputs.flatMap Input.names).contains m = true
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun name => (⟨name,0,true,true⟩ : Demand)) (List.mem_filter.mpr ⟨hm,l⟩))
      · exact List.mem_append_left _ (more _
          (List.mem_map_of_mem (f := fun name => (⟨name,0,true,true⟩ : Demand)) (List.mem_filter.mpr ⟨hm,by simpa using l⟩)))
  have same := ({d with table := u} : Choosing).arrange_same
  exact ⟨es,⟨Choosing.arrange_history (by simpa using done),⟨same.2.2.2.1.trans (m3.trans m1),same.2.2.2.2.1.trans (m4.trans m2)⟩,
    fun before e after eq => by
      obtain ⟨x,⟨i,hi,has⟩,enters,reason⟩ := why before e after eq
      rw [show Choosing.multiple _ = q.multiple from m1] at reason
      exact ⟨i,hi,x,has,enters,by simpa using reason⟩⟩,_,d,u,_,h,early _,walks,rfl⟩

theorem Resolved.run_chooses {q : Request} {inputs : List Input} {out : Resolved × Option Scripted.Source}
    (ok : Resolved.run q inputs = .ok out) :
    ∃ c es, q.Chooses inputs c es ∧ out = q.finish (q.collect c) ∧
      ∃ s d t first, s.History q.base first [] ∧ (∀ n ∈ first, n ∈ q.needs) ∧ q.Walks s inputs d ∧ c = ({d with table := t} : Choosing).arrange := by
  simp only [Resolved.run,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨c,ran,rfl⟩ := ok
  obtain ⟨es,h,rest⟩ := Request.choose_chooses ran
  exact ⟨c,es,h,rfl,rest⟩

end SystemLink
