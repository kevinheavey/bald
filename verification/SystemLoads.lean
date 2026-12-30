import SystemLinkSelectProofs
import SystemLinkOfferProofs
import LinkResolveSearch

/-! **Which files the Lean linker loads for a system link.** `LinkResolve.Links` has the visits that Bald's archive scan is proved against. The Lean linker loads the same files in the
same order, if no file has tentative storage and every library of the command stays in the link. -/
namespace SystemLink
open Std
open CoreLink (Demand Offer Summary)
open LinkResolve (Object Provides Served Eligible Links Mirrors Shelf shelfOf search_links)

/-- What a file offers and asks for, as the object `o`. `num` numbers the names. Weak references load no member. -/
structure Says (num : String → Nat) (s : Summary Claim) (o : Object) : Prop where
  gives : ∀ k, Provides k o ↔ ∃ x ∈ s.offers, num x.name = k
  asks : ∀ k, (∃ r ∈ o.refs, r.key = k ∧ r.weak = false) ↔ ∃ d ∈ s.demands, d.pulls = true ∧ num d.name = k
  plain : ∀ x ∈ o.defs, x.common = none

/-- What is there before the first file: the names of the script, and those that the command asks for. -/
structure Starts (num : String → Nat) (base : Summary Claim) (needs : List Demand) (start : List Object) : Prop where
  gives : ∀ k, (∃ o ∈ start, Provides k o) ↔ ∃ x ∈ base.offers, num x.name = k
  asks : ∀ k, (∃ o ∈ start, ∃ r ∈ o.refs, r.key = k ∧ r.weak = false) ↔ ∃ d ∈ needs, d.pulls = true ∧ num d.name = k
  plain : ∀ o ∈ start, ∀ x ∈ o.defs, x.common = none

def Candidate.summary : Candidate → Summary Claim
  | .object _ _ s | .shared _ _ s => s

/-- The candidate is loaded without being asked for. -/
def Candidate.named : Candidate → Bool
  | .object _ always _ | .shared _ always _ => always

def Claim.tentative : Claim → Bool
  | .common .. => true
  | _ => false

/-- Without tentative storage, none wins. -/
theorem join_firm {multiple : Bool} {name : String} {old new claim : Claim} {b : Bool} (a : old.tentative = false) (c : new.tentative = false)
    (ok : Claim.join multiple name old new = .ok (b,claim)) : claim.tentative = false := by
  unfold Claim.join at ok
  split at ok <;> first | (cases ok; assumption) | (split at ok <;> cases ok <;> assumption) | cases ok <;> simp_all [Claim.tentative]

theorem winner_firm {multiple : Bool} {name : String} {es : List (Nat × Offer Claim)} (all : ∀ e ∈ es, e.2.claim.tentative = false) {d : CoreLink.Choice Claim}
    (ok : CoreLink.winner (Claim.join multiple) name es = .ok (some d)) : d.claim.tentative = false := by
  suffices ∀ (es : List (Nat × Offer Claim)) (a : Option (CoreLink.Choice Claim)), (∀ e ∈ es, e.2.claim.tentative = false) → (∀ c, a = some c → c.claim.tentative = false) →
      es.foldlM (CoreLink.contest (Claim.join multiple) name) a = .ok (some d) → d.claim.tentative = false from this es none all (by simp) ok
  intro es
  induction es with
  | nil => intro a _ h ok; cases ok; exact h _ rfl
  | cons e es ih =>
    intro a all h ok
    obtain ⟨b,one,ok⟩ := CoreLink.bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    refine ih b (fun e he => all e (by simp [he])) (fun c hc => ?_) ok
    subst hc
    unfold CoreLink.contest at one
    cases a with
    | none => cases one; exact all e (by simp)
    | some a =>
      dsimp only at one
      split at one
      · cases one
      · rename_i replace claim joined
        cases one
        have := join_firm (h a rfl) (all e (by simp)) joined
        split <;> exact this

variable {num : String → Nat} {base : Summary Claim} {needs : List Demand} {start : List Object} {obj : Candidate → Object} {mine : Candidate → Prop} {supplied : Outlook}

/-- What is assumed of the files of a command, for these theorems. -/
structure Firm (num : String → Nat) (base : Summary Claim) (needs : List Demand) (start : List Object) (obj : Candidate → Object) (mine : Candidate → Prop) (supplied : Outlook) : Prop where
  one : ∀ a b, num a = num b → a = b
  honest : ∀ m, mine m → m.Honest supplied
  says : ∀ m, mine m → Says num m.summary (obj m)
  starts : Starts num base needs start
  /-- No tentative storage. -/
  firm : (∀ x ∈ base.offers, x.claim.tentative = false) ∧ ∀ m, mine m → ∀ x ∈ m.summary.offers, x.claim.tentative = false
  strict : ∀ d ∈ needs, d.strict = true
  /-- GNU ld is more careful with a library of `--as-needed` than with an archive: a reference that needs a definition in the same output doesn't count, and one of another library doesn't if
  a library already names this one as its dependency. No name of such a library is wanted in only this way. -/
  spare : ∀ l s, mine (.shared l false s) → ∀ x ∈ s.offers,
    (∀ g a t tidy, mine (.object g a t) → Tidy.run g = .ok tidy → ∀ y ∈ tidy.symbols, (y.location == .undefined) = true → y.visibility ≠ 0 → y.name ≠ x.name) ∧
    ∀ k a t, mine (.shared k a t) → l.soname ∈ k.needed → ∀ k' a' t', mine (.shared k' a' t') → ∀ d ∈ t'.demands, d.name ≠ x.name
  /-- No two libraries have the same SONAME. -/
  sonames : ∀ l always s l' always' s', mine (.shared l always s) → mine (.shared l' always' s') → l.soname = l'.soname → obj (.shared l always s) = obj (.shared l' always' s')
  /-- If a section is dropped, since another file has its COMDAT group, then one of the files so far has each name that it defines. -/
  twins : ∀ (c : Choosing) ms es f tidy lost, c.History base needs (es ++ [.object f tidy lost]) → Choosing.Pairs Choosing.Enters ms (es ++ [.object f tidy lost]) → (∀ m ∈ ms, mine m) → ∀ x ∈ (f.summary {}).offers,
    ∃ s ∈ base :: (es ++ [Entered.object f tidy lost]).map Entered.summary, ∃ y ∈ s.offers, y.name = x.name

/-- The state `c` of the search, after the files `live`. -/
def Reached (num : String → Nat) (base : Summary Claim) (needs : List Demand) (start : List Object) (obj : Candidate → Object) (mine : Candidate → Prop) (c : Choosing) (live : List Object) : Prop :=
  ∃ es ms, c.History base needs es ∧ Choosing.Pairs Choosing.Enters ms es ∧ (∀ m ∈ ms, mine m) ∧ live = start ++ ms.map obj ∧
    (∀ k, (∃ o ∈ live, Provides k o) ↔ ∃ s ∈ base :: es.map Entered.summary, ∃ x ∈ s.offers, num x.name = k) ∧
    ∀ k, (∃ o ∈ live, ∃ r ∈ o.refs, r.key = k ∧ r.weak = false) ↔ ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.pulls = true ∧ num d.name = k

theorem Choosing.Pairs.mem_right {A B : Type} {r : A → B → Prop} {as : List A} {bs : List B} (h : Choosing.Pairs r as bs) {b : B} (mem : b ∈ bs) : ∃ a ∈ as, r a b := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,by simp,first⟩
    · obtain ⟨a,ha,hr⟩ := ih mem
      exact ⟨a,by simp [ha],hr⟩

theorem Choosing.Pairs.mem_left {A B : Type} {r : A → B → Prop} {as : List A} {bs : List B} (h : Choosing.Pairs r as bs) {a : A} (mem : a ∈ as) : ∃ b ∈ bs, r a b := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,by simp,first⟩
    · obtain ⟨b,hb,hr⟩ := ih mem
      exact ⟨b,by simp [hb],hr⟩

private theorem pairs_snoc {A B : Type} {r : A → B → Prop} {as : List A} {bs : List B} (h : Choosing.Pairs r as bs) {a : A} {b : B} (last : r a b) : Choosing.Pairs r (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons first _ ih => exact .cons first ih

/-- A file that loses sections offers no more, and asks for the same names. -/
theorem lost_summary (f : ObjectFile) (lost : HashSet Nat) : (∀ x ∈ (f.summary lost).offers, x ∈ (f.summary {}).offers) ∧ ∀ d, d ∈ (f.summary lost).demands ↔ d ∈ (f.summary {}).demands := by
  refine ⟨fun x hx => ?_,fun d => ((f.summary_exact lost).2 d).trans ((f.summary_exact {}).2 d).symm⟩
  obtain ⟨i,hi,a,b,c,d⟩ := ((f.summary_exact lost).1 x).mp hx
  refine ((f.summary_exact {}).1 x).mpr ⟨i,hi,a,b,?_,d⟩
  unfold ObjectFile.loses at c ⊢
  split at c <;> simp_all

/-- A file without COMDAT groups offers all that it defines. -/
theorem Choosing.History.whole {c : Choosing} {es : List Entered} {f tidy : ObjectFile} {lost : HashSet Nat} (h : c.History base needs (es ++ [.object f tidy lost]))
    (alone : ∀ t, Tidy.run f = .ok t → t.comdats = []) : ∀ x ∈ (f.summary {}).offers, x ∈ (Entered.object f tidy lost).summary.offers := by
  intro x hx
  obtain ⟨ran,each⟩ := h.groups es f tidy lost [] rfl
  have none_ : ∀ n, n ∉ lost := fun n hn => by
    obtain ⟨before,g,after,eq,_⟩ := (each n).mp hn
    rw [alone _ ran] at eq; simp at eq
  obtain ⟨i,hi,a,b,c,d⟩ := ((f.summary_exact {}).1 x).mp hx
  refine ((f.summary_exact lost).1 x).mpr ⟨i,hi,a,b,?_,d⟩
  unfold ObjectFile.loses at c ⊢
  split at c <;> simp_all

/-- What a file is asked for says whether the search wants it. -/
private theorem open_pull {live : List Object} {es : List Entered} (one : ∀ a b, num a = num b → a = b) (plain : ∀ o ∈ live, ∀ x ∈ o.defs, x.common = none)
    (provided : ∀ k, (∃ o ∈ live, Provides k o) ↔ ∃ s ∈ base :: es.map Entered.summary, ∃ x ∈ s.offers, num x.name = k)
    (asked : ∀ k, (∃ o ∈ live, ∃ r ∈ o.refs, r.key = k ∧ r.weak = false) ↔ ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.pulls = true ∧ num d.name = k)
    {s : Summary Claim} {o : Object} (says : Says num s o) :
    (∃ x ∈ s.offers, Choosing.Open base needs es x.name) ↔ ∃ d ∈ LinkResolve.demands .gnu live, Eligible .gnu live (d,o) := by
  have served (d : LinkResolve.Demand) (up : d.upgrade = false) : Served live d ↔ ∃ p ∈ live, Provides d.ref.key p := by
    unfold Served Provides LinkResolve.Answers
    exact exists_congr fun p => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => by simp [up]
  have offers (d : LinkResolve.Demand) (up : d.upgrade = false) : LinkResolve.Offers .gnu d o ↔ Provides d.ref.key o := by
    unfold LinkResolve.Offers Provides LinkResolve.Answers
    simp [up]
  have ask (d : LinkResolve.Demand) : d ∈ LinkResolve.demands .gnu live ↔ ∃ p ∈ live, ∃ r ∈ p.refs, d = ⟨p,r,false⟩ := by
    unfold LinkResolve.demands
    simp only [show (LinkResolve.ArchiveMode.gnu == LinkResolve.ArchiveMode.lazy) = false from rfl,Bool.false_eq_true,ite_false,List.mem_flatMap,List.mem_append,List.mem_map,List.mem_filterMap]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    constructor
    · rintro (⟨r,hr,rfl⟩ | ⟨x,hx,h⟩)
      · exact ⟨r,hr,rfl⟩
      · rw [plain p hp x hx] at h; simp at h
    · rintro ⟨r,hr,rfl⟩
      exact .inl ⟨r,hr,rfl⟩
  constructor
  · rintro ⟨x,hx,none_,d,hd,name_,pulls⟩
    obtain ⟨p,hp,r,hr,key,weak⟩ := (asked (num x.name)).mpr ⟨d,hd,pulls,by rw [name_]⟩
    refine ⟨⟨p,r,false⟩,(ask _).mpr ⟨p,hp,r,hr,rfl⟩,weak,fun yes => ?_,(offers _ rfl).mpr ?_⟩
    · obtain ⟨t,ht,y,hy,e⟩ := (provided _).mp ((served _ rfl).mp yes)
      exact none_ t ht y hy (one _ _ (e.trans key))
    · exact (says.gives _).mpr ⟨x,hx,key.symm⟩
  · rintro ⟨d,hd,weak,open_,offer⟩
    obtain ⟨p,hp,r,hr,rfl⟩ := (ask d).mp hd
    obtain ⟨x,hx,key⟩ := (says.gives _).mp ((offers _ rfl).mp offer)
    obtain ⟨e,he,pulls,same⟩ := (asked r.key).mp ⟨p,hp,r,hr,rfl,weak⟩
    refine ⟨x,hx,fun t ht y hy e => open_ ((served _ rfl).mpr ((provided _).mpr ⟨t,ht,y,hy,?_⟩)),e,he,one _ _ (same.trans key.symm),pulls⟩
    rw [e]; exact key

/-- No tentative storage wins. -/
private theorem never_common {c : Choosing} {es : List Entered} {ms : List Candidate} (f : Firm num base needs start obj mine supplied) (pairs : Choosing.Pairs Choosing.Enters ms es)
    (all : ∀ m ∈ ms, mine m) {n : String} {claim : Claim} (leads : Choosing.Leads c.multiple base es n claim) : claim.tentative = false := by
  obtain ⟨d,won,rfl⟩ := leads
  refine winner_firm (fun e he => ?_) won
  obtain ⟨t,ht,mem,_⟩ := CoreLink.mem_offersOf.mp (show (e.1,e.2) ∈ _ from he)
  rcases List.mem_cons.mp (List.mem_of_getElem? ht) with rfl | ht
  · exact f.firm.1 _ mem
  · obtain ⟨e',he',rfl⟩ := List.mem_map.mp ht
    obtain ⟨n,hn,enters⟩ := Choosing.Pairs.mem_right pairs he'
    cases e' with
    | object g tidy lost =>
      cases n with
      | shared => cases enters
      | object g' a' s' =>
        cases enters
        have own' := f.honest _ (all _ hn)
        refine f.firm.2 _ (all _ hn) _ ?_
        rw [show Candidate.summary (.object g a' s') = g.summary {} from own']
        exact (lost_summary _ _).1 _ mem
    | shared k t =>
      cases n with
      | object => cases enters
      | shared l' a' s' => obtain ⟨rfl,rfl⟩ := enters; exact f.firm.2 _ (all _ hn) _ mem

/-- The files of the search with the SONAME of a library that is not loaded. -/
private theorem fresh_name {es : List Entered} {ms : List Candidate} (f : Firm num base needs start obj mine supplied) (pairs : Choosing.Pairs Choosing.Enters ms es)
    (all : ∀ m ∈ ms, mine m) {lib : SharedFile} {always : Bool} {s : Summary Claim} (own : mine (.shared lib always s)) (out : obj (.shared lib always s) ∉ start ++ ms.map obj) :
    ∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname := by
  intro l hl same
  obtain ⟨e,he,is⟩ := List.mem_filterMap.mp hl
  obtain ⟨n,hn,enters⟩ := Choosing.Pairs.mem_right pairs he
  cases e with
  | object => cases is
  | shared k t =>
    cases is
    cases n with
    | object => cases enters
    | shared l' a' s' =>
      obtain ⟨rfl,rfl⟩ := enters
      exact out (List.mem_append_right _ (f.sonames _ _ _ _ _ _ (all _ hn) own same ▸ List.mem_map_of_mem hn))

/-- A missing name is reason enough to load a library of `--as-needed` that has it. -/
private theorem spare_reason {c : Choosing} {es : List Entered} {ms : List Candidate} (f : Firm num base needs start obj mine supplied) (h : c.History base needs es)
    (pairs : Choosing.Pairs Choosing.Enters ms es) (all : ∀ m ∈ ms, mine m) {lib : SharedFile} {s : Summary Claim} (own : mine (.shared lib false s)) {x : Offer Claim} (hx : x ∈ s.offers)
    (open_ : Choosing.Open base needs es x.name) :
    ((∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = x.name ∧ d.strict = true) ∨ ∀ l ∈ es.filterMap Entered.library?, lib.soname ∉ l.needed) ∧ ¬Choosing.Sheltered es x.name := by
  obtain ⟨sheltered,behind⟩ := f.spare lib s own x hx
  constructor
  · by_cases none_ : ∀ l ∈ es.filterMap Entered.library?, lib.soname ∉ l.needed
    · exact .inr none_
    · simp only [Classical.not_forall,Classical.not_not] at none_
      obtain ⟨l,hl,named⟩ := none_
      obtain ⟨e,he,is⟩ := List.mem_filterMap.mp hl
      obtain ⟨n,hn,enters⟩ := Choosing.Pairs.mem_right pairs he
      cases e with
      | object => cases is
      | shared k t =>
        cases is
        cases n with
        | object => cases enters
        | shared l' a' s' =>
          obtain ⟨rfl,rfl⟩ := enters
          obtain ⟨_,d,hd,name_,pulls⟩ := open_
          refine .inl ⟨d,hd,name_,?_⟩
          rcases hd with hd | ⟨e,he,hd⟩
          · exact f.strict d hd
          · obtain ⟨n',hn',enters⟩ := Choosing.Pairs.mem_right pairs he
            cases e with
            | object g tidy lost =>
              obtain ⟨i,_,asks⟩ := ((g.summary_exact lost).2 d).mp hd
              simp only [ObjectFile.Asks] at asks
              grind
            | shared k t =>
              cases n' with
              | object => cases enters
              | shared k' a t' =>
                obtain ⟨rfl,rfl⟩ := enters
                exact absurd name_ (behind _ _ _ (all _ hn) named _ _ _ (all _ hn') d hd)
  · rintro ⟨g,hg,y,hy,undefined,visibility,same⟩
    obtain ⟨e,he,is⟩ := List.mem_filterMap.mp hg
    obtain ⟨n,hn,enters⟩ := Choosing.Pairs.mem_right pairs he
    cases e with
    | shared => cases is
    | object a b d =>
      cases is
      cases n with
      | shared => cases enters
      | object a' always t =>
        cases enters
        obtain ⟨before,after,eq⟩ := List.append_of_mem he
        exact sheltered _ _ _ _ (all _ hn) (h.groups before a b d after eq).1 y hy undefined visibility same

/-- **The Lean linker wants the files that an open reference can pull.** -/
theorem mirrors (f : Firm num base needs start obj mine supplied) : Mirrors Choosing.search obj Candidate.named mine (Reached num base needs start obj mine) := by
  have plain : ∀ {ms : List Candidate}, (∀ m ∈ ms, mine m) → ∀ o ∈ start ++ ms.map obj, ∀ x ∈ o.defs, x.common = none := fun {ms} all o ho x hx => by
    rcases List.mem_append.mp ho with h | h
    · exact f.starts.plain o h x hx
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      exact (f.says m (all m hm)).plain x hx
  refine ⟨?_,?_,?_⟩
  · rintro c live m ⟨es,ms,h,pairs,all,rfl,_,_⟩ own out named
    refine (h.search_iff m).mpr (.inr ?_)
    cases m with
    | object file always s => exact .inl named
    | shared lib always s =>
      exact ⟨fresh_name f pairs all own out,.inl named⟩
  · rintro c live m ⟨es,ms,h,pairs,all,rfl,provided,asked⟩ own out lazy_
    rw [h.search_iff m]
    cases m with
    | shared lib always s =>
      obtain rfl : always = false := lazy_
      rw [← open_pull f.one (plain all) provided asked (f.says _ own)]
      constructor
      · rintro (⟨_,x,hx,_,n,a,leads⟩ | ⟨_,no | ⟨x,hx,open_,_⟩⟩)
        · cases never_common f pairs all leads
        · cases no
        · exact ⟨x,hx,open_⟩
      · rintro ⟨x,hx,open_⟩
        exact .inr ⟨fresh_name f pairs all own out,.inr ⟨x,hx,open_,spare_reason f h pairs all own hx open_⟩⟩
    | object file always s =>
      have lazy_ : always = false := lazy_
      rw [← open_pull f.one (plain all) provided asked (f.says _ own)]
      constructor
      · rintro (⟨x,hx,_,_,n,a,hid,leads⟩ | yes)
        · cases never_common f pairs all leads
        · exact yes.resolve_left (by simp [lazy_])
      · exact fun yes => .inr (.inr yes)
  · rintro c t live m ⟨es,ms,h,pairs,all,rfl,provided,asked⟩ own _ loaded
    obtain ⟨e,enters,h',_⟩ := Choosing.load_history h (f.honest m own) loaded
    have all' : ∀ n ∈ ms ++ [m], mine n := fun n hn => (List.mem_append.mp hn).elim (all n) fun hn => List.mem_singleton.mp hn ▸ own
    have pairs' := pairs_snoc pairs enters
    refine ⟨es ++ [e],ms ++ [m],h',pairs',all',by simp,fun k => ?_,fun k => ?_⟩
    · have left : (∃ o ∈ start ++ ms.map obj ++ [obj m], Provides k o) ↔ (∃ s ∈ base :: es.map Entered.summary, ∃ x ∈ s.offers, num x.name = k) ∨ ∃ x ∈ m.summary.offers, num x.name = k := by
        rw [← provided,← (f.says m own).gives]
        simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      have right : (∃ s ∈ base :: (es ++ [e]).map Entered.summary, ∃ x ∈ s.offers, num x.name = k) ↔ (∃ s ∈ base :: es.map Entered.summary, ∃ x ∈ s.offers, num x.name = k) ∨ ∃ x ∈ e.summary.offers, num x.name = k := by
        simp only [List.map_append,List.map_cons,List.map_nil,← List.cons_append,List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      rw [left,right]
      cases m with
      | shared l a s =>
        cases e with
        | object => cases enters
        | shared k t => obtain ⟨rfl,rfl⟩ := enters; exact Iff.rfl
      | object g a s =>
        cases e with
        | shared => cases enters
        | object g' tidy lost =>
          cases enters
          have own' : s = g.summary {} := f.honest _ own
          subst own'
          constructor
          · rintro (yes | ⟨x,hx,key⟩)
            · exact .inl yes
            · obtain ⟨t,ht,y,hy,same⟩ := f.twins _ _ _ _ _ _ h' pairs' all' x hx
              exact right.mp ⟨t,ht,y,hy,by rw [same]; exact key⟩
          · rintro (yes | ⟨x,hx,key⟩)
            · exact .inl yes
            · exact .inr ⟨x,(lost_summary _ _).1 x hx,key⟩
    · have left : (∃ o ∈ start ++ ms.map obj ++ [obj m], ∃ r ∈ o.refs, r.key = k ∧ r.weak = false) ↔
          (∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.pulls = true ∧ num d.name = k) ∨ ∃ d ∈ m.summary.demands, d.pulls = true ∧ num d.name = k := by
        rw [← asked,← (f.says m own).asks]
        simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      have same : ∀ d, d ∈ e.summary.demands ↔ d ∈ m.summary.demands := by
        cases m with
        | shared l a s =>
          cases e with
          | object => cases enters
          | shared k t => obtain ⟨rfl,rfl⟩ := enters; exact fun _ => Iff.rfl
        | object g a s =>
          cases e with
          | shared => cases enters
          | object g' tidy lost =>
            cases enters
            have own' : s = g.summary {} := f.honest _ own
            subst own'
            exact (lost_summary _ _).2
      rw [left]
      constructor
      · rintro (⟨d,hd,rest⟩ | ⟨d,hd,rest⟩)
        · exact ⟨d,hd.imp_right fun ⟨e',he,h⟩ => ⟨e',by simp [he],h⟩,rest⟩
        · exact ⟨d,.inr ⟨e,by simp,(same d).mpr hd⟩,rest⟩
      · rintro ⟨d,hd | ⟨e',he,h⟩,rest⟩
        · exact .inl ⟨d,.inl hd,rest⟩
        · rcases List.mem_append.mp he with he | he
          · exact .inl ⟨d,.inr ⟨e',he,h⟩,rest⟩
          · cases List.mem_singleton.mp he
            exact .inr ⟨d,(same d).mp h,rest⟩

theorem Input.pools_kinds (supplied : Outlook) : ∀ (i : Input), ∀ pool ∈ i.pools supplied, (∀ m ∈ pool, m.named = true) ∨ (pool ≠ [] ∧ ∀ m ∈ pool, m.named = false)
  | .object f, pool, h => by simp only [Input.pools,List.mem_singleton] at h; subst h; exact .inl (by simp [Candidate.named])
  | .shared l n, pool, h => by
    simp only [Input.pools,List.mem_singleton] at h; subst h
    cases n
    · exact .inl (by simp [Candidate.named])
    · exact .inr (by simp [Candidate.named])
  | .archive ms w, pool, h => by
    simp only [Input.pools,List.mem_singleton] at h; subst h
    cases w
    · by_cases e : ms.toList = []
      · exact .inl (by simp [e])
      · exact .inr ⟨by simpa using e,by simp [Candidate.named]⟩
    · exact .inl (by simp [Candidate.named])
  | .group items, pool, h => by rw [Input.pools] at h; exact go items pool h
  | .behind _, _, h | .asks _, _, h => by simp [Input.pools] at h
where go : ∀ (is : List Input), ∀ pool ∈ Input.pools.go supplied is, (∀ m ∈ pool, m.named = true) ∨ (pool ≠ [] ∧ ∀ m ∈ pool, m.named = false)
  | [], _, h => by simp [Input.pools.go] at h
  | i::is, pool, h => by
    rw [Input.pools.go,List.mem_append] at h
    exact h.elim (Input.pools_kinds supplied i pool) (go is pool)

/-- What the choice `c` keeps of the candidates. It drops the libraries of `--as-needed` that the link does without. -/
def Choosing.keeps (c : Choosing) : Candidate → Bool
  | .shared lib false _ => c.libraries.any (·.soname == lib.soname)
  | _ => true

/-- The candidates of a command that `c` keeps. -/
def Kept (q : Request) (inputs : List Input) (c : Choosing) (m : Candidate) : Prop := (∃ i ∈ inputs, i.Has q.supplied m) ∧ c.keeps m = true

/-- The inputs as the scan sees them: without the libraries that the link does without. -/
def Request.shelves (q : Request) (inputs : List Input) (c : Choosing) (obj : Candidate → Object) : List (List Shelf) :=
  inputs.map fun i => (i.pools q.supplied).map fun pool => shelfOf obj Candidate.named (pool.filter c.keeps)

/-- **The Lean linker loads the files that `Links` visits, in the same order.** `Links` is what Bald's archive scan is proved against. The command asks for no names between
its inputs, and no file is there twice. -/
theorem Request.loads {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c) (f : Firm num q.base q.needs start obj (Kept q inputs c) q.supplied)
    (plain : ∀ x ∈ inputs, x.names = []) (once : ((inputs.map fun i => (i.pools q.supplied).map (·.filter c.keeps)).flatten.flatten.map obj).Nodup)
    (fresh : ∀ m, Kept q inputs c m → obj m ∉ start) :
    ∃ es ms, c.History q.base q.needs es ∧ Choosing.Pairs Choosing.Enters ms es ∧ Links start (q.shelves inputs c obj) (start ++ ms.map obj) := by
  rw [choose_plain plain] at ok
  simp only [CoreLink.bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨b,begins,t,needs_,d,runs,arranged⟩ := ok
  have h := (begin_history begins).1.need needs_
  have has : ∀ m ∈ (inputs.map (Input.pools q.supplied)).flatten.flatten, ∃ i ∈ inputs, i.Has q.supplied m := fun m hm => by
    obtain ⟨pool,hp,hm⟩ := List.mem_flatten.mp hm
    obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact ⟨i,hi,Input.mem_pools.mp (List.mem_flatten.mpr ⟨pool,hp,hm⟩)⟩
  have kept : ∀ m ∈ (inputs.map fun i => (i.pools q.supplied).map (·.filter c.keeps)).flatten.flatten, Kept q inputs c m := fun m hm => by
    obtain ⟨pool,hp,hm⟩ := List.mem_flatten.mp hm
    obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    obtain ⟨pool,hp',rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm,k⟩ := List.mem_filter.mp hm
    exact ⟨⟨i,hi,Input.mem_pools.mp (List.mem_flatten.mpr ⟨pool,hp',hm⟩)⟩,k⟩
  obtain ⟨ks,loads,mem,without⟩ := LinkResolve.run_without c.keeps runs
  have runs := without fun k hk => by
    obtain ⟨es,h',pairs,_⟩ := Choosing.loads_history h (fun m hm => by obtain ⟨_,_,h⟩ := has m (mem m hm); exact h.honest) loads
    have h' := arranged ▸ Choosing.arrange_history h'
    obtain ⟨e,he,enters⟩ := Choosing.Pairs.mem_left pairs hk
    cases k with
    | object => rfl
    | shared lib always s =>
      cases always
      · cases e with
        | object => cases enters
        | shared l t =>
          obtain ⟨rfl,rfl⟩ := enters
          have mem : lib ∈ c.libraries.toList := h'.libraries.mem_iff.mpr (List.mem_filterMap.mpr ⟨_,he,rfl⟩)
          simp only [Choosing.keeps,Array.any_eq_true',beq_iff_eq]
          exact ⟨lib,Array.mem_toList_iff.mp mem,rfl⟩
      · rfl
  have first : Reached num q.base q.needs start obj (Kept q inputs c) {b with table := t} start :=
    ⟨[],[],by simpa using h,.nil,by simp,by simp,fun k => (f.starts.gives k).trans (by simp),fun k => (f.starts.asks k).trans (by simp)⟩
  rw [List.map_map] at runs
  obtain ⟨result,links,es,ms,h',pairs,_,rfl,_⟩ := search_links (mirrors f) runs first
    (fun g hg pool hp => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      obtain ⟨pool,hp',rfl⟩ := List.mem_map.mp hp
      rcases Input.pools_kinds _ i pool hp' with yes | ⟨_,no⟩
      · exact .inl fun m hm => yes m (List.mem_filter.mp hm).1
      · by_cases e : pool.filter c.keeps = []
        · exact .inl (by simp [e])
        · exact .inr ⟨e,fun m hm => no m (List.mem_filter.mp hm).1⟩) once
    (fun m hm => ⟨kept m hm,fresh m (kept m hm)⟩)
  exact ⟨es,ms,arranged ▸ Choosing.arrange_history h',pairs,by simpa only [shelves,List.map_map,Function.comp_def] using links⟩

/-- An object with what `Says` asks for. -/
def spoken (num : String → Nat) (slot : Option Nat) (offers : List (Offer Claim)) (demands : List Demand) : Object :=
  {groups := [], defs := offers.map fun x => ⟨num x.name,0,0,1,0,0,none⟩, required := [], fileSlot := slot, visibility := [], properties := [], ordinaryGroups := []
   undefined := demands.map fun d => ⟨num d.name,!d.pulls⟩, linkonce := {}}

theorem spoken_gives (slot : Option Nat) (offers : List (Offer Claim)) (demands : List Demand) (k : Nat) : Provides k (spoken num slot offers demands) ↔ ∃ x ∈ offers, num x.name = k := by
  simp only [Provides,spoken,List.mem_map]
  exact ⟨fun ⟨_,⟨x,hx,e⟩,key⟩ => ⟨x,hx,by subst e; exact key⟩,fun ⟨x,hx,key⟩ => ⟨_,⟨x,hx,rfl⟩,key⟩⟩

theorem spoken_asks (slot : Option Nat) (offers : List (Offer Claim)) (demands : List Demand) (k : Nat) :
    (∃ r ∈ (spoken num slot offers demands).refs, r.key = k ∧ r.weak = false) ↔ ∃ d ∈ demands, d.pulls = true ∧ num d.name = k := by
  simp only [spoken,Object.refs,List.nil_append,List.mem_map]
  exact ⟨fun ⟨_,⟨d,hd,e⟩,key,weak⟩ => ⟨d,hd,by subst e; simpa using weak,by subst e; exact key⟩,fun ⟨d,hd,pulls,key⟩ => ⟨_,⟨d,hd,rfl⟩,key,by simp [pulls]⟩⟩

theorem spoken_plain (slot : Option Nat) (offers : List (Offer Claim)) (demands : List Demand) : ∀ x ∈ (spoken num slot offers demands).defs, x.common = none := by
  simp [spoken]

theorem spoken_says (slot : Option Nat) (s : Summary Claim) : Says num s (spoken num slot s.offers.toList s.demands.toList) :=
  ⟨fun k => by simpa using spoken_gives slot s.offers.toList s.demands.toList k,fun k => by simpa using spoken_asks slot s.offers.toList s.demands.toList k,spoken_plain _ _ _⟩

theorem spoken_starts (slot : Option Nat) (base : Summary Claim) (needs : List Demand) : Starts num base needs [spoken num slot base.offers.toList needs] :=
  ⟨fun k => by simpa using spoken_gives slot base.offers.toList needs k,fun k => by simpa using spoken_asks slot base.offers.toList needs k,by simpa using spoken_plain slot base.offers.toList needs⟩

#print axioms Request.loads
end SystemLink
