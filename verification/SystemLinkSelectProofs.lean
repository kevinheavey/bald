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
def Candidate.Honest (supplied : HashSet String) : Candidate → Prop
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
  libraries : c.libraries.toList = es.filterMap Entered.library?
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

variable {base : Summary Claim} {needs : List Demand} {c c' : Choosing} {es : List Entered} {supplied : HashSet String}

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
    · simp [h.libraries,Entered.library?]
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
    · simp [h.libraries,Entered.library?]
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

/-- An archive member supplies a missing name. A library has a new SONAME, and
is either wanted in any case or supplies a missing name. That a library asks
for the name counts only if no library names this one itself. -/
def Reason (base : Summary Claim) (needs : List Demand) (es : List Entered) : Candidate → Prop
  | .object _ always s => always = true ∨ ∃ o ∈ s.offers, Open base needs es o.name
  | .shared lib always s => (∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname) ∧ (always = true ∨
      ∃ o ∈ s.offers, Open base needs es o.name ∧
        ((∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = o.name ∧ d.strict = true) ∨
          ∀ l ∈ es.filterMap Entered.library?, lib.soname ∉ l.needed))

/-- The offers of one name, and which of them wins. -/
def Leads (multiple : Bool) (base : Summary Claim) (es : List Entered) (name : String) (claim : Claim) : Prop :=
  ∃ d, winner (Claim.join multiple) name (offersOf (base :: es.map Entered.summary) name) = .ok (some d) ∧ d.claim = claim

/-- In GNU ld's order, an archive member also comes in if it initializes a name
that only has tentative definitions so far. Its definition is strong, and not a
function. -/
def Initializes (multiple : Bool) (base : Summary Claim) (es : List Entered) : Candidate → Prop
  | .object f _ s => ∃ o ∈ s.offers, o.claim = .regular false ∧ f.symbols[o.symbol]!.kind ≠ 2 ∧
      ∃ n a, Leads multiple base es o.name (.common n a)
  | .shared .. => False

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
      rw [← h.libraries,← Array.any_toList,List.any_eq_true]
    have strict : ∀ n, (c.table.find? n).any (·.strict) = true ↔
        ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ d.strict = true :=
      fun n => by simp only [table.strict n,asked]
    simp only [wants,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,libs,Bool.or_eq_true,Array.any_eq_true',Reason]
    refine and_congr (by simp) (or_congr_right (exists_congr fun o => and_congr_right fun _ => ?_))
    rw [← h.open_iff,← strict]
    have named : (!c.libraries.any (·.needed.contains lib.soname)) = true ↔ ∀ l ∈ es.filterMap Entered.library?, lib.soname ∉ l.needed := by
      rw [Bool.not_eq_true',← Bool.not_eq_true,libs]; simp
    rw [← named]
    cases c.table.find? o.name <;> simp only [Option.any_some,Option.any_none,Bool.and_eq_true,Bool.or_eq_true,Bool.false_eq_true,false_and]

theorem History.initializes_iff (h : History base needs c es) (x : Candidate) :
    c.initializes x = true ↔ Initializes c.multiple base es x := by
  cases x with
  | shared => simp [initializes,Initializes]
  | object f always s =>
    obtain ⟨ds,table,_⟩ := h.table
    have wins : ∀ n, ((c.table.find? n).bind (·.chosen)).any (·.claim matches .common ..) = true ↔ ∃ m a, Leads c.multiple base es n (.common m a) := by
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

end Choosing

/-! ## The inputs of a command -/

/-- The candidates of an input. -/
inductive Input.Has (supplied : HashSet String) : Input → Candidate → Prop
  | object (f : ObjectFile) : Has supplied (.object f) (.object f true (f.summary {}))
  | shared (l : SharedFile) (asNeeded : Bool) : Has supplied (.shared l asNeeded) (.shared l (!asNeeded) (l.summary supplied))
  | member {ms : Array ObjectFile} {f : ObjectFile} (whole : Bool) (mem : f ∈ ms) :
      Has supplied (.archive ms whole) (.object f whole (f.summary {}))
  | group {items : List Input} {i : Input} {x : Candidate} (mem : i ∈ items) (has : Has supplied i x) :
      Has supplied (.group items) x

theorem Input.Has.honest {supplied : HashSet String} {i : Input} {x : Candidate} (h : i.Has supplied x) : x.Honest supplied := by
  induction h with
  | object | shared | member => rfl
  | group _ _ ih => exact ih

mutual
private theorem pools_has (supplied : HashSet String) : ∀ (i : Input) (x : Candidate), x ∈ (i.pools supplied).flatten ↔ i.Has supplied x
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
  | .behind _, x => ⟨fun h => by simp [Input.pools] at h,fun h => by cases h⟩
private theorem go_has (supplied : HashSet String) : ∀ (is : List Input) (x : Candidate),
    x ∈ (Input.pools.go supplied is).flatten ↔ ∃ i ∈ is, i.Has supplied x
  | [], x => by simp [Input.pools.go]
  | i::is, x => by
    rw [Input.pools.go,List.flatten_append,List.mem_append,pools_has supplied i x,go_has supplied is x]
    simp
end

theorem Input.mem_pools {supplied : HashSet String} {i : Input} {x : Candidate} :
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
  exact ⟨⟨⟨_,this,by simp⟩,rfl,rfl,rfl,rfl,rfl,by simp,by simp,by simp,by simp⟩,rfl,rfl⟩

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

theorem Request.choose_chooses {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c) :
    ∃ es, q.Chooses inputs c es ∧
      ∃ s parts, s.History q.base q.needs [] ∧ Visits Choosing.search s parts.flatten c ∧
        CoreLink.Search.Parts parts (inputs.map (Input.pools q.supplied)) ∧ Choosing.Pairs Choosing.Enters (taken parts.flatten) es := by
  simp only [Request.choose,bind_ok] at ok
  obtain ⟨b,start,t,asked,ran⟩ := ok
  obtain ⟨h,m1,m2⟩ := Request.begin_history start
  have h : Choosing.History q.base q.needs _ [] := h.need asked
  obtain ⟨parts,visits,all⟩ := CoreLink.Search.run_visits ran
  have from_ : ∀ m ∈ taken parts.flatten, ∃ i ∈ inputs, i.Has q.supplied m := fun m hm => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨g,hg,mem⟩ := all.within v (List.mem_filter.mp hv).1
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact ⟨i,hi,Input.mem_pools.mp mem⟩
  obtain ⟨es,done,pairs,m3,m4,why⟩ := Choosing.loads_history h (fun m hm => by
    obtain ⟨i,_,has⟩ := from_ m hm; exact has.honest) visits.loads
  refine ⟨es,⟨by simpa using done,⟨m3.trans m1,m4.trans m2⟩,fun before e after eq => ?_⟩,_,parts,h,visits,all,pairs⟩
  obtain ⟨m,hm,enters,reason⟩ := why before e after eq
  obtain ⟨i,hi,has⟩ := from_ m hm
  exact ⟨i,hi,m,has,enters,by rw [m1] at reason; simpa using reason⟩

theorem Resolved.run_chooses {q : Request} {inputs : List Input} {out : Resolved × Option Scripted.Source}
    (ok : Resolved.run q inputs = .ok out) :
    ∃ c es, q.Chooses inputs c es ∧ out = q.finish (q.collect c) ∧
      ∃ s parts, s.History q.base q.needs [] ∧ Visits Choosing.search s parts.flatten c ∧
        CoreLink.Search.Parts parts (inputs.map (Input.pools q.supplied)) ∧ Choosing.Pairs Choosing.Enters (taken parts.flatten) es := by
  simp only [Resolved.run,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨c,ran,rfl⟩ := ok
  obtain ⟨es,h,rest⟩ := Request.choose_chooses ran
  exact ⟨c,es,h,rfl,rest⟩

end SystemLink
