import PeScanReads

/-! What holds between two turns of Bald's walk for GNU ld, and the turn in which files of the command line are read. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
open PeScan (World Now Named Key Look Held Next Past Firsts)
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The place in the queue that an entry has in the model, and its name. -/
def key (e : Entry) : Key := ⟨e.1.val,e.2.1.val,e.2.2.1.val,e.2.2.2.1.val⟩
def item (e : Entry) : Key × Nat := (key e,e.2.2.2.2.val)
def plain (m : Std.Usize × Std.U64) : PeScan.Member := (m.1.val,m.2.val)
def target (e : Entry) : Std.Usize × Std.U64 := (e.2.2.1,e.2.2.2.1)

theorem key_member (e : Entry) : (key e).member = plain (target e) := rfl
theorem plain_same {a b : Std.Usize × Std.U64} (h : plain a = plain b) : a = b := by
  obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b
  injection h with h1 h2
  cases UScalar.eq_of_val_eq h1; cases UScalar.eq_of_val_eq h2; rfl

/-- An entry is for the visit in which its library is looked at for the name. -/
def Due (x : Answers) (e : Entry) : Prop := e.1 = x.arrival (target e) e.2.2.2.2

variable {F S D C R A : Type}

/-- The closures' answers are right for this scan: `when_` says when each name is asked for first. -/
structure Right (x : Answers) (w : World) (when_ : Nat → Look) (ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))) : Prop where
  sized : ∀ f ∈ w.named, ∀ n ∈ f.needs, ∃ id : Std.Usize, id.val = n
  file : ∀ f ∈ w.named, ∀ id : Std.Usize, id.val ∈ f.needs → when_ id.val = f.look →
    Next w [] f.look id.val ((rootKey x id).map key) ∧ ∀ e, rootKey x id = some e → f.event ≤ e.1.val
  member : ∀ (event : Std.U64) (pass : Std.Usize) (m : Std.Usize × Std.U64) (id : Std.Usize), when_ id.val = w.look (key (event,pass,m.1,m.2,id)) →
    (x.pick id = none → Next w [] (w.look (key (event,pass,m.1,m.2,id))) id.val none) ∧
      ∀ e, asks x event pass m id e → Next w [] (w.look (key (event,pass,m.1,m.2,id))) id.val (some (key e)) ∧ Due x e
  retry : ∀ (f f' : R) (o : Option (Std.Usize × Std.U64)) (event : Std.U64) (pass : Std.Usize) (m : Std.Usize × Std.U64) (id : Std.Usize) (loaded : List PeScan.Member),
    ri.call_mut f (id,m) = ok (o,f') → plain m ∈ loaded → Due x (event,pass,m.1,m.2,id) → Past w when_ loaded id.val (key (event,pass,m.1,m.2,id)) →
      (o = none → Next w loaded (w.look (key (event,pass,m.1,m.2,id))) id.val none) ∧
        ∀ e, again x event pass m o id e → Next w loaded (w.look (key (event,pass,m.1,m.2,id))) id.val (some (key e)) ∧ Due x e ∧ plain (target e) ∉ loaded

/-- What is left in the two lists is what the files that weren't read yet define and ask for. A name that was asked for before may be missing. -/
structure Lists (w : World) (now : Now) (r : events.Reads) : Prop where
  definitions : Down r.definitions.val
  references : Down r.references.val
  defines : ∀ e n, (∃ p ∈ r.definitions.val, p.1.val = e ∧ p.2.val = n) ↔ ∃ (i : Nat) (f : Named), now.read ≤ i ∧ w.named[i]? = some f ∧ f.event = e ∧ n ∈ f.defines
  needs : ∀ p ∈ r.references.val, ∃ (i : Nat) (f : Named), now.read ≤ i ∧ w.named[i]? = some f ∧ f.event = p.1.val ∧ p.2.val ∈ f.needs
  needed : ∀ (i : Nat) (f : Named) n, now.read ≤ i → w.named[i]? = some f → n ∈ f.needs → now.asked n = true ∨ ∃ p ∈ r.references.val, p.1.val ≤ f.event ∧ p.2.val = n
  before : ∀ (i : Nat) (f : Named) n, i < now.read → w.named[i]? = some f → n ∈ f.needs → now.asked n = true

/-- **Between two turns.** -/
structure Inv (x : Answers) (w : World) (when_ : Nat → Look) (s0 : Now) (log : F → List PeScan.Member) (st : bald_archive_extract.IdState) (r : events.Reads) (l : F)
    (m : bald_archive_extract.member_order.ScheduledMembers) (now : Now) (last : Option Look) : Prop where
  defined : ∀ a, isDefined st a = now.defined a
  asked : ∀ a, isAsked st a = now.asked a
  good : Good m
  pulled : ∀ p, p ∈ m.pulled.keys ↔ plain p ∈ now.loaded
  count : m.pulled.keys.length = now.loaded.length
  log : log l = now.loaded
  lists : Lists w now r
  held : Held w s0 when_ now last ((waits m).map item)
  due : ∀ e ∈ waits m, Due x e
  few : ∀ e ∈ waits m, e.2.1.val ≤ 2 * now.loaded.length + 1 ∧ (plain (target e) ∈ now.loaded → e.2.1.val ≤ 2 * now.loaded.length)

variable {x : Answers} {w : World} {when_ : Nat → Look} {s0 : Now} {log : F → List PeScan.Member} {ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}

/-- The files are in the order of their visits. -/
theorem visits (fine : w.Fine) {i j : Nat} {f g : Named} (hf : w.named[i]? = some f) (hg : w.named[j]? = some g) (le : i ≤ j) : f.event ≤ g.event := by
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · refine Nat.le_of_not_lt fun back => ?_
    have a := fine.later hf hg lt
    have b := fine.after g (List.mem_iff_getElem?.mpr ⟨_,hg⟩) ⟨g.event,0,0,0⟩ (Nat.le_refl _)
    have c := fine.before f (List.mem_iff_getElem?.mpr ⟨_,hf⟩) ⟨g.event,0,0,0⟩ back
    simp only [Look.Lt] at *; omega
  · rw [hf] at hg; cases hg; exact Nat.le_refl _

/-- Reading the files up to `event`, whose names are `defs` and `refs`. -/
theorem read_ok (fine : w.Fine) (firsts : Firsts w s0 when_) (right : Right x w when_ ri) {st su sv : bald_archive_extract.IdState} {r : events.Reads} {l : F}
    {m n : bald_archive_extract.member_order.ScheduledMembers} {now : Now} {last : Option Look} (inv : Inv x w when_ s0 log st r l m now last) (event : Nat)
    {defs refs : List Said} {rest : events.Reads} (d : r.definitions.val = rest.definitions.val ++ defs) (f : r.references.val = rest.references.val ++ refs)
    (dl : ∀ p ∈ rest.definitions.val, event < p.1.val) (dr : ∀ p ∈ defs, p.1.val ≤ event) (fl : ∀ p ∈ rest.references.val, event < p.1.val) (fr : ∀ p ∈ refs, p.1.val ≤ event)
    (none_ : ∀ e ∈ waits m, event ≤ e.1.val) (least : ∀ p ∈ refs, event ≤ p.1.val)
    (marked : Marked st.bits.val su.bits.val (defs.map (·.2.val))) (ask : Asked su sv (refs.reverse.map (·.2))) {new : List Entry} (news : News su (refs.reverse.map (·.2)) (rootKey x) new)
    (perm : (waits n).Perm (waits m ++ new)) (good : Good n) (pulled : n.pulled = m.pulled) :
    ∃ now' last', Inv x w when_ s0 log sv rest l n now' last' ∧ now'.loaded = now.loaded ∧ ∀ f, w.named[now'.read]? = some f → event < f.event := by
  classical
  -- The place of a name that a file asks for.
  let place (a : Nat) : Option Key := if h : ∃ id : Std.Usize, id.val = a then (rootKey x h.choose).map key else none
  have place_is (id : Std.Usize) : place id.val = (rootKey x id).map key := by
    have ex : ∃ i : Std.Usize, i.val = id.val := ⟨id,rfl⟩
    simp only [place,dite_eq_left ex]
    rw [UScalar.eq_of_val_eq ex.choose_spec]
  have lists := inv.lists
  -- A name that a file up to `event` asks for is in the list that was taken.
  have taken {i : Nat} {g : Named} {a : Nat} (le : now.read ≤ i) (hg : w.named[i]? = some g) (upto : g.event ≤ event) (m : a ∈ g.needs) (no : now.asked a = false) :
      ∃ p ∈ refs, p.1.val ≤ g.event ∧ p.2.val = a := by
    obtain ⟨p,mp,lp,is⟩ := (lists.needed i g a le hg m).resolve_left (by simp [no])
    rw [f] at mp
    rcases List.mem_append.mp mp with mp | mp
    · have := fl p mp; omega
    · exact ⟨p,mp,lp,is⟩
  obtain ⟨t,last',q,up,held,keep,added,just⟩ := inv.held.files fine firsts event place
    (fun g mg a ma when_a => by
      obtain ⟨id,rfl⟩ := right.sized g mg a ma
      rw [place_is]; exact (right.file g mg id ma when_a).1) _ rfl
    (fun e me => by obtain ⟨e',me',rfl⟩ := List.mem_map.mp me; exact none_ e' me')
    (fun a k pk no ⟨g,mg,upto,ma,when_a⟩ => by
      obtain ⟨id,rfl⟩ := right.sized g mg a ma
      rw [place_is] at pk
      obtain ⟨e,re,rfl⟩ := Option.map_eq_some_iff.mp pk
      have := (right.file g mg id ma when_a).2 e re
      obtain ⟨i,hg⟩ := List.mem_iff_getElem?.mp mg
      by_cases le : now.read ≤ i
      · obtain ⟨p,mp,lp,_⟩ := taken le hg upto ma no
        have := least p mp
        show event ≤ e.1.val; omega
      · rw [lists.before i g _ (by omega) hg ma] at no; cases no)
  -- A file is read now if its visit is at most `event`.
  have read_ {i : Nat} {g : Named} (hg : w.named[i]? = some g) (upto : g.event ≤ event) : i < t.read := by
    refine Nat.lt_of_not_le fun le => ?_
    have lt := (List.getElem?_eq_some_iff.mp hg).1
    have ht := List.getElem?_eq_getElem (show t.read < w.named.length by omega)
    have := up.passed _ ht
    have := visits fine ht hg le
    omega
  have later_ {i : Nat} {g : Named} (hg : w.named[i]? = some g) (le : t.read ≤ i) : event < g.event := by
    refine Nat.lt_of_not_le fun upto => ?_
    have := read_ hg upto; omega
  have defined_ (a : Nat) : isDefined sv a = t.defined a := by
    rw [ask.defined]
    have := (marked a).1
    unfold isDefined at this ⊢
    rw [this,show decide (bits st.bits.val a &&& 1 ≠ 0) = now.defined a from inv.defined a,Bool.eq_iff_iff,up.defined a,Bool.or_eq_true,decide_eq_true_iff,or_comm]
    refine or_congr .rfl ⟨fun h => ?_,fun ⟨i,g,a1,a2,hg,m⟩ => ?_⟩
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,g,le,hg,e,m⟩ := (lists.defines p.1.val p.2.val).mp ⟨p,by rw [d]; simp [mp],rfl,rfl⟩
      exact ⟨i,g,le,read_ hg (by rw [e]; exact dr p mp),hg,m⟩
    · obtain ⟨p,mp,e,rfl⟩ := (lists.defines g.event a).mpr ⟨i,g,a1,hg,rfl,m⟩
      rw [d] at mp
      rcases List.mem_append.mp mp with mp | mp
      · have := dl p mp; have := up.among i g a1 a2 hg; omega
      · exact List.mem_map.mpr ⟨p,mp,rfl⟩
  have asked_old (a : Nat) : isAsked su a = now.asked a := by
    rw [← inv.asked a]; unfold isAsked; exact (marked a).2
  have asked_ (a : Nat) : isAsked sv a = t.asked a := by
    rw [ask.asked,asked_old,Bool.eq_iff_iff,up.asked a,Bool.or_eq_true,decide_eq_true_iff,or_comm]
    constructor
    · rintro (h | h)
      · exact .inl h
      · obtain ⟨id,mid,rfl⟩ := List.mem_map.mp h
        obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mid
        have mp := List.mem_reverse.mp mp
        obtain ⟨i,g,le,hg,e,m⟩ := lists.needs p (by rw [f]; simp [mp])
        exact .inr ⟨i,g,le,read_ hg (by rw [e]; exact fr p mp),hg,m⟩
    · rintro (h | ⟨i,g,a1,a2,hg,m⟩)
      · exact .inl h
      · cases no : now.asked a with
        | true => exact .inl rfl
        | false =>
          obtain ⟨p,mp,_,rfl⟩ := taken a1 hg (up.among i g a1 a2 hg) m no
          exact .inr (List.mem_map.mpr ⟨p.2,List.mem_map.mpr ⟨p,by simpa using mp,rfl⟩,rfl⟩)
  have held : Held w s0 when_ t last' ((waits n).map item) := by
    refine held.fewer (fun e me o => ?_) fun e me => ?_
    · rcases just e me with m | ⟨no,yes,pk⟩
      · obtain ⟨e',me',rfl⟩ := List.mem_map.mp m
        exact List.mem_map.mpr ⟨e',perm.mem_iff.mpr (List.mem_append_left _ me'),rfl⟩
      · obtain ⟨i,g,a1,a2,hg,m⟩ := ((up.asked _).mp yes).resolve_left (by simp [no])
        obtain ⟨p,mp,_,is⟩ := taken a1 hg (up.among i g a1 a2 hg) m no
        obtain ⟨k,a⟩ := e
        dsimp only at *
        subst is
        rw [place_is] at pk
        obtain ⟨e,re,rfl⟩ := Option.map_eq_some_iff.mp pk
        have un : isDefined su p.2.val = false := by rw [← ask.defined,defined_]; exact o.2
        have me := news.all p.2 ⟨List.mem_map.mpr ⟨p,by simpa using mp,rfl⟩,by rw [asked_old]; exact no,un⟩ e re
        refine List.mem_map.mpr ⟨e,perm.mem_iff.mpr (List.mem_append_right _ me),?_⟩
        obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp re
        rfl
    · obtain ⟨e,me',rfl⟩ := List.mem_map.mp me
      rcases List.mem_append.mp (perm.mem_iff.mp me') with me | me
      · exact keep _ (List.mem_map.mpr ⟨e,me,rfl⟩)
      · obtain ⟨id,⟨mid,no,un⟩,re⟩ := news.just e me
        obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp re
        refine added id.val _ (by rw [← asked_old]; exact no) ⟨?_,?_⟩ (by rw [place_is,re]; rfl)
        · rw [← asked_,ask.asked,decide_eq_true (show id.val ∈ names _ from List.mem_map.mpr ⟨id,mid,rfl⟩)]; rfl
        · rw [← defined_,ask.defined]; exact un
  refine ⟨t,last',⟨defined_,asked_,good,fun p => by rw [pulled,up.loaded]; exact inv.pulled p,by rw [pulled,up.loaded]; exact inv.count,by rw [up.loaded]; exact inv.log,?_,held,?_,?_⟩,up.loaded,up.passed⟩
  · have dn := lists.definitions
    have rn := lists.references
    rw [d] at dn; rw [f] at rn
    refine ⟨(List.pairwise_append.mp dn).1,(List.pairwise_append.mp rn).1,fun e a => ⟨?_,?_⟩,fun p mp => ?_,fun i g a le hg m => ?_,fun i g a lt hg m => ?_⟩
    · rintro ⟨p,mp,rfl,rfl⟩
      obtain ⟨i,g,le,hg,e,m⟩ := (lists.defines p.1.val p.2.val).mp ⟨p,by rw [d]; simp [mp],rfl,rfl⟩
      refine ⟨i,g,Nat.le_of_not_lt fun lt => ?_,hg,e,m⟩
      have := up.among i g le lt hg; have := dl p mp; omega
    · rintro ⟨i,g,le,hg,rfl,m⟩
      obtain ⟨p,mp,e,rfl⟩ := (lists.defines g.event a).mpr ⟨i,g,Nat.le_trans up.read le,hg,rfl,m⟩
      rw [d] at mp
      rcases List.mem_append.mp mp with mp | mp
      · exact ⟨p,mp,e,rfl⟩
      · have := dr p mp; have := later_ hg le; omega
    · obtain ⟨i,g,le,hg,e,m⟩ := lists.needs p (by rw [f]; simp [mp])
      refine ⟨i,g,Nat.le_of_not_lt fun lt => ?_,hg,e,m⟩
      have := up.among i g le lt hg; have := fl p mp; omega
    · rcases lists.needed i g a (Nat.le_trans up.read le) hg m with h | ⟨p,mp,lp,rfl⟩
      · exact .inl ((up.asked a).mpr (.inl h))
      · rw [f] at mp
        rcases List.mem_append.mp mp with mp | mp
        · exact .inr ⟨p,mp,lp,rfl⟩
        · left
          rw [← asked_,ask.asked,decide_eq_true (show p.2.val ∈ names _ from List.mem_map.mpr ⟨p.2,List.mem_map.mpr ⟨p,by simpa using mp,rfl⟩,rfl⟩)]; rfl
    · refine (up.asked a).mpr ?_
      by_cases old : i < now.read
      · exact .inl (lists.before i g a old hg m)
      · exact .inr ⟨i,g,by omega,lt,hg,m⟩
  · intro e me
    rcases List.mem_append.mp (perm.mem_iff.mp me) with me | me
    · exact inv.due e me
    · obtain ⟨id,_,re⟩ := news.just e me
      obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp re
      rfl
  · intro e me
    rw [up.loaded]
    rcases List.mem_append.mp (perm.mem_iff.mp me) with me | me
    · exact inv.few e me
    · obtain ⟨id,_,re⟩ := news.just e me
      obtain ⟨m,_,rfl⟩ := Option.map_eq_some_iff.mp re
      exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩

end PeScanRust
