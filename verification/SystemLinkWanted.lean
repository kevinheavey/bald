import SystemLinkLibraryProofs

/-! Bald decides which libraries stay with a few facts about each name instead of a table of definitions: whether a file has defined it, what the first
kept library has for it, and what still asks for it. After the same files, these facts give the same answer as the table. -/
namespace SystemLink.Wanted
open Std
open CoreLink (Offer Demand Summary Join offersOf winner contest)

/-- What Bald knows of one name. -/
structure Known where
  /-- A file or a script defines it. -/
  defined : Bool := false
  /-- With a definition that no library's data replaces. -/
  strong : Bool := false
  /-- A kept library's data has replaced its tentative storage. -/
  replaced : Bool := false
  /-- What the first kept library with the name has: data, which replaces tentative storage, or something else. -/
  supplied : Option Bool := none
  /-- An object or the command asks for it, and nothing defines it. -/
  regular : Bool := false
  /-- A kept library asks for it, and nothing defines it. -/
  dso : Bool := false
  /-- Its tentative storage is in force. -/
  common : Bool := false
  deriving DecidableEq, Repr

inductive Event where
  | demand | strong | weak | common
  deriving DecidableEq, Repr

/-- One event of an object, as `apply_regular_event` treats it. -/
def Known.arrive (k : Known) : Event → Known
  | .demand => if k.defined || k.supplied.isSome then k else {k with regular := true}
  | .strong => {defined := true, strong := true, supplied := k.supplied}
  | .weak => {defined := true, strong := k.strong, supplied := k.supplied}
  | .common => if k.strong || k.replaced then k else
    if !k.defined && k.supplied == some true then {defined := true, replaced := true, supplied := k.supplied} else
      {defined := true, supplied := k.supplied, common := true}

/-- Bald keeps a library. `has` says what it has for the name, if anything, and `asks` whether it needs it. -/
def Known.keep (k : Known) (has : Option Bool) (asks : Bool) : Known :=
  let k : Known := match has with
    | none => k
    | some data => if k.common && !data then {k with supplied := k.supplied.or has} else
      {k with supplied := k.supplied.or has, replaced := k.replaced || k.common, regular := false, dso := false, common := false}
  if asks && !k.defined && k.supplied.isNone then {k with dso := true} else k

/-- The events that a definition in an object makes, if the claim `lead` was in force. A weak one doesn't count against tentative storage,
and hidden tentative storage is a definition as good as any. -/
def events (lead : Option Claim) : Claim → List Event
  | .regular false | .common _ _ true | .assigned => [.strong]
  | .regular true => if lead matches some (.common ..) then [] else [.weak]
  | .common _ _ false => [.common]
  | .shared _ => []

/-- The claim in force after one more, if the two don't conflict. -/
def lead (multiple : Bool) (old : Option Claim) (new : Claim) : Option Claim := match old with
  | none => some new
  | some c => match Claim.join multiple "" c new with
    | .ok (_,d) => some d
    | .error _ => some c

/-- What a library's claim is worth to Bald. -/
def worth : Claim → Bool
  | .shared .replaces => true
  | _ => false

/-- An object that wants the name from the same output counts as one that defines it. -/
def shelters (tidy : ObjectFile) (n : String) : Bool := tidy.symbols.any fun s => s.location == .undefined && s.visibility != 0 && s.name == n

def Summary.claims (s : Summary Claim) (n : String) : List Claim := (s.offers.toList.filter (·.name == n)).map (·.claim)

abbrev State := Option Claim × Known

/-- An object enters: its definitions, its demand, and whether it wants the name for itself. -/
def object (multiple : Bool) (x : State) (claims : List Claim) (asks own : Bool) : State :=
  let x := claims.foldl (fun (x : State) c => (lead multiple x.1 c,(events x.1 c).foldl Known.arrive x.2)) x
  let k := if asks then x.2.arrive .demand else x.2
  (x.1,if own then k.arrive .strong else k)

/-- A kept library enters. -/
def library (multiple : Bool) (x : State) (claims : List Claim) (asks : Bool) : State :=
  (claims.foldl (lead multiple) x.1,x.2.keep (claims.head?.map worth) asks)

/-- Bald's facts agree with the claim in force, if no object wants the name for itself. `regular` and `dso` say who asked. -/
def Agree (regular dso : Bool) : State → Prop
  | (none,k) => k = {regular,dso}
  | (some (.shared m),k) => k.supplied.isSome = true ∧ k.strong = false ∧ k.regular = false ∧ k.dso = false ∧ k.common = false ∧
      (k.defined = false ∧ k.replaced = false ∧ k.supplied = some (worth (.shared m)) ∨ k.defined = true ∧ k.replaced = true ∧ m = .replaces)
  | (some (.common _ _ false),k) => k = {defined := true, supplied := k.supplied, common := true}
  | (some (.regular true),k) => k = {defined := true, supplied := k.supplied}
  | (some _,k) => k = {defined := true, strong := true, supplied := k.supplied}

/-- Some object wants the name for itself: then nothing asks for it any more. -/
def Settled (k : Known) : Prop := k = {defined := true, strong := true, supplied := k.supplied}

theorem Settled.arrive {k : Known} (h : Settled k) (e : Event) : Settled (k.arrive e) := by
  unfold Settled at h ⊢
  rw [h]
  cases e <;> simp [Known.arrive]

theorem Settled.keep {k : Known} (h : Settled k) (has : Option Bool) (asks : Bool) : Settled (k.keep has asks) := by
  unfold Settled at h ⊢
  rw [h]
  cases has <;> simp [Known.keep]

/-- A claim of an object. -/
def Own (c : Claim) : Prop := match c with | .regular _ | .common .. => True | _ => False

theorem agree_offer {multiple regular dso : Bool} {x : State} (h : Agree regular dso x) {c : Claim} (own : Own c)
    (fine : ∀ d, x.1 = some d → ∃ r, Claim.join multiple "" d c = .ok r) :
    Agree regular dso (lead multiple x.1 c,(events x.1 c).foldl Known.arrive x.2) := by
  obtain ⟨w,⟨d,s,r,su,re,ds,co⟩⟩ := x
  cases c with
  | shared => exact own.elim
  | assigned => exact own.elim
  | regular weak =>
    rcases w with _ | ⟨old | ⟨n,a,hid⟩ | m | _⟩
    · simp only [Agree,Known.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      cases weak <;> simp [lead,events,Known.arrive,Agree]
    · cases old <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> cases weak <;> cases multiple <;>
        first | (obtain ⟨_,no⟩ := fine _ rfl; cases no; done) | simp [lead,Claim.join,events,Known.arrive,Agree]
    · cases hid <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> cases weak <;>
        simp [lead,Claim.join,events,Known.arrive,Agree]
    · simp only [Agree] at h
      obtain ⟨some_,rfl,rfl,rfl,rfl,h⟩ := h
      cases weak <;> simp [lead,Claim.join,events,Known.arrive,Agree]
    · simp only [Agree,Known.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h
      cases weak <;> simp [lead,Claim.join,events,Known.arrive,Agree]
  | common n' a' hid' =>
    rcases w with _ | ⟨old | ⟨n,a,hid⟩ | m | _⟩
    · simp only [Agree,Known.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      cases hid' <;> simp [lead,events,Known.arrive,Agree]
    · cases old <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> cases hid' <;>
        simp [lead,Claim.join,events,Known.arrive,Agree]
    · cases hid <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> cases hid' <;>
        simp [lead,Claim.join,events,Known.arrive,Agree]
    · simp only [Agree] at h
      obtain ⟨some_,rfl,rfl,rfl,rfl,h⟩ := h
      rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> cases hid' <;> try cases m
      all_goals simp_all [lead,Claim.join,events,Known.arrive,Agree,worth]
    · simp only [Agree,Known.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h
      cases hid' <;> simp [lead,Claim.join,events,Known.arrive,Agree]

/-- A kept library that has the name at most once. -/
theorem agree_library {multiple regular dso asks : Bool} {x : State} (h : Agree regular dso x) (has : Option Meets) :
    Agree regular (dso || asks) (library multiple x (has.toList.map .shared) asks) := by
  obtain ⟨w,⟨d,s,r,su,re,ds,co⟩⟩ := x
  rcases w with _ | ⟨old | ⟨n,a,hid⟩ | m | _⟩
  · simp only [Agree,Known.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    rcases has with _ | m
    · cases asks <;> simp [library,Known.keep,Agree]
    · simp [library,lead,Known.keep,Agree]
  · cases old <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> rcases has with _ | m <;>
      simp [library,lead,Claim.join,Known.keep,Agree]
  · cases hid <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> rcases has with _ | _ | _ | _ <;>
      simp [library,lead,Claim.join,Known.keep,Agree,worth]
  · simp only [Agree] at h
    obtain ⟨some_,rfl,rfl,rfl,rfl,h⟩ := h
    obtain ⟨b,rfl⟩ := Option.isSome_iff_exists.mp some_
    rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,rfl⟩ <;> rcases has with _ | m' <;> simp_all [library,lead,Claim.join,Known.keep,Agree]
  · simp only [Agree,Known.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h
    rcases has with _ | m <;> simp [library,lead,Claim.join,Known.keep,Agree]

/-- An object's demand. -/
theorem agree_demand {regular dso : Bool} {x : State} (h : Agree regular dso x) : Agree true dso (x.1,x.2.arrive .demand) := by
  obtain ⟨w,⟨d,s,r,su,re,ds,co⟩⟩ := x
  rcases w with _ | ⟨old | ⟨n,a,hid⟩ | m | _⟩
  · simp only [Agree,Known.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    simp [Known.arrive,Agree]
  · cases old <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> simp [Known.arrive,Agree]
  · cases hid <;> simp only [Agree,Known.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h <;> simp [Known.arrive,Agree]
  · simp only [Agree] at h
    obtain ⟨some_,rfl,rfl,rfl,rfl,h⟩ := h
    simp_all [Known.arrive,Agree]
  · simp only [Agree,Known.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,-,rfl,rfl,rfl⟩ := h
    simp [Known.arrive,Agree]

/-- After an object that wants the name for itself, nothing asks for it any more. -/
theorem settles (k : Known) : Settled (k.arrive .strong) := by simp [Settled,Known.arrive]

/-! # All files -/

/-- What an object or the command has asked for so far, and what a library has. -/
def Entered.asks (n : String) (e : Entered) : Bool := e.summary.demands.any fun d => d.name == n && d.pulls

/-- One more file. -/
def step (multiple : Bool) (n : String) (x : State) : Entered → State
  | .object a tidy lost => object multiple x (Summary.claims (a.summary lost) n) (Entered.asks n (.object a tidy lost)) (shelters tidy n)
  | .shared l s => library multiple x (Summary.claims s n) (Entered.asks n (.shared l s))

/-- What the script and the command say of the name before the first file. -/
def start (base : Summary Claim) (needs : List Demand) (n : String) : State :=
  if (Summary.claims base n).isEmpty then (none,{regular := needs.any fun d => d.name == n && d.pulls}) else
    (some .assigned,{defined := true, strong := true})

/-- What Bald knows of the name after these files, next to the claim in force. -/
def run (multiple : Bool) (base : Summary Claim) (needs : List Demand) (es : List Entered) (n : String) : State := es.foldl (step multiple n) (start base needs n)

/-! # Next to the table -/

theorem join_name {multiple : Bool} {n : String} {a b : Claim} {r} (h : Claim.join multiple n a b = .ok r) : Claim.join multiple "" a b = .ok r := by
  unfold Claim.join at h ⊢
  split at h <;> simp_all
  all_goals (split at h <;> simp_all)

theorem lead_contest {multiple : Bool} {n : String} {w w' : Option (CoreLink.Choice Claim)} {e : Nat × Offer Claim}
    (h : contest (Claim.join multiple) n w e = .ok w') : w'.map (·.claim) = lead multiple (w.map (·.claim)) e.2.claim ∧
      ∀ d, w.map (·.claim) = some d → ∃ r, Claim.join multiple "" d e.2.claim = .ok r := by
  cases w with
  | none => cases h; exact ⟨rfl,by simp⟩
  | some c =>
    simp only [contest] at h
    split at h
    · cases h
    · rename_i replace claim ran
      cases h
      have ran := join_name ran
      refine ⟨?_,fun d is => ⟨_,by cases is; exact ran⟩⟩
      simp only [Option.map_some,lead,ran]
      cases replace <;> rfl

theorem lead_contests {multiple : Bool} {n : String} {l : List (Nat × Offer Claim)} {w w' : Option (CoreLink.Choice Claim)}
    (h : l.foldlM (contest (Claim.join multiple) n) w = .ok w') : w'.map (·.claim) = (l.map (·.2.claim)).foldl (lead multiple) (w.map (·.claim)) := by
  induction l generalizing w with
  | nil => cases h; rfl
  | cons e l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨m,one,rest⟩ := CoreLink.bind_ok.mp h
    rw [ih rest,(lead_contest one).1]; rfl

/-- The definitions of an object, one after another. -/
theorem offers_agree {multiple regular dso : Bool} {n : String} {l : List (Nat × Offer Claim)} {w w' : Option (CoreLink.Choice Claim)} {k : Known}
    (own : ∀ e ∈ l, Own e.2.claim) (h : l.foldlM (contest (Claim.join multiple) n) w = .ok w') (agree : Agree regular dso (w.map (·.claim),k)) :
    ∃ k', (l.map (·.2.claim)).foldl (fun (x : State) c => (lead multiple x.1 c,(events x.1 c).foldl Known.arrive x.2)) (w.map (·.claim),k) = (w'.map (·.claim),k') ∧
      Agree regular dso (w'.map (·.claim),k') := by
  induction l generalizing w k with
  | nil => cases h; exact ⟨k,rfl,agree⟩
  | cons e l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨m,one,rest⟩ := CoreLink.bind_ok.mp h
    obtain ⟨is,fine⟩ := lead_contest one
    have next := agree_offer agree (own e (by simp)) fine
    rw [← is] at next
    obtain ⟨k',ran,agree'⟩ := ih (fun x mem => own x (List.mem_cons_of_mem _ mem)) rest next
    refine ⟨k',?_,agree'⟩
    rw [List.map_cons,List.foldl_cons,← is]
    exact ran

/-- What the link must be like, for one name: a script only assigns it, an object defines it itself, and no library has it twice. -/
structure Usual (base : Summary Claim) (es : List Entered) (n : String) : Prop where
  script : ∀ c ∈ Summary.claims base n, c = .assigned
  objects : ∀ a tidy lost, Entered.object a tidy lost ∈ es → ∀ c ∈ Summary.claims (a.summary lost) n, Own c
  libraries : ∀ l s, Entered.shared l s ∈ es → ∃ has : Option Meets, Summary.claims s n = has.toList.map .shared

/-- Whether the command or an object has asked for the name, and whether a library has. -/
def byObjects (needs : List Demand) (es : List Entered) (n : String) : Bool :=
  (needs.any fun d => d.name == n && d.pulls) || es.any fun e => e.object?.isSome && Entered.asks n e
def byLibraries (es : List Entered) (n : String) : Bool := es.any fun e => e.library?.isSome && Entered.asks n e

theorem object_lead (multiple : Bool) (x : State) (claims : List Claim) (asks own : Bool) :
    (object multiple x claims asks own).1 = claims.foldl (lead multiple) x.1 := by
  unfold object
  dsimp only
  induction claims generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem object_settled {multiple : Bool} {x : State} (h : Settled x.2) (claims : List Claim) (asks own : Bool) :
    Settled (object multiple x claims asks own).2 := by
  have each : ∀ (cs : List Claim) (x : State), Settled x.2 →
      Settled (cs.foldl (fun (x : State) c => (lead multiple x.1 c,(events x.1 c).foldl Known.arrive x.2)) x).2 := by
    intro cs
    induction cs with
    | nil => exact fun _ h => h
    | cons c cs ih =>
      intro x h
      refine ih _ ?_
      have all : ∀ (l : List Event) (k : Known), Settled k → Settled (l.foldl Known.arrive k) := by
        intro l
        induction l with
        | nil => exact fun _ h => h
        | cons e l ih => exact fun k h => ih _ (h.arrive e)
      exact all _ _ h
  unfold object
  have h := each claims x h
  dsimp only
  split <;> split <;> first | exact settles _ | exact h.arrive _ | exact h

/-- **After any files, the claim in force is the table's, and what Bald knows agrees with it.** Once an object wants the name for itself, nothing asks for it. -/
theorem run_agrees {multiple : Bool} {base : Summary Claim} {needs : List Demand} {n : String} :
    ∀ {es : List Entered} {w}, Usual base es n → winner (Claim.join multiple) n (offersOf (base :: es.map Entered.summary) n) = .ok w →
      (run multiple base needs es n).1 = w.map (·.claim) ∧
        (Choosing.Sheltered es n → Settled (run multiple base needs es n).2) ∧
        (¬ Choosing.Sheltered es n → Agree (byObjects needs es n) (byLibraries es n) (run multiple base needs es n)) := by
  suffices ∀ (rs : List Entered) {w}, Usual base rs.reverse n → winner (Claim.join multiple) n (offersOf (base :: rs.reverse.map Entered.summary) n) = .ok w →
      (run multiple base needs rs.reverse n).1 = w.map (·.claim) ∧
        (Choosing.Sheltered rs.reverse n → Settled (run multiple base needs rs.reverse n).2) ∧
        (¬ Choosing.Sheltered rs.reverse n → Agree (byObjects needs rs.reverse n) (byLibraries rs.reverse n) (run multiple base needs rs.reverse n)) by
    intro es w; simpa using @this es.reverse w
  intro rs
  induction rs with
  | nil =>
    intro w usual won
    have none_ : ¬ Choosing.Sheltered [] n := by rintro ⟨f,mem,_⟩; simp at mem
    have offered : offersOf (base :: [].map Entered.summary) n = (base.offers.toList.filter (·.name == n)).map (0,·) := by simp [offersOf]
    have won : (((base.offers.toList.filter (·.name == n)).map (0,·)).foldlM (contest (Claim.join multiple) n) none) = .ok w := by
      rw [← offered]; exact won
    have claims := lead_contests won
    have mapped : ((base.offers.toList.filter (·.name == n)).map ((0 : Nat),·)).map (·.2.claim) = Summary.claims base n := by
      simp [Summary.claims,List.map_map,Function.comp_def]
    rw [mapped] at claims
    have assigned : ∀ l : List Claim, (∀ c ∈ l, c = .assigned) → l.foldl (lead multiple) (some .assigned) = some .assigned := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons c l ih => intro all; cases all c (by simp); exact ih fun c mem => all c (List.mem_cons_of_mem _ mem)
    have script := usual.script
    refine ⟨?_,fun h => absurd h none_,fun _ => ?_⟩
    · rw [claims]
      show (start base needs n).1 = _
      unfold start
      cases is : Summary.claims base n with
      | nil => simp
      | cons c l =>
        rw [is] at script
        cases script c (by simp)
        exact (assigned l fun c mem => script c (List.mem_cons_of_mem _ mem)).symm
    · show Agree _ _ (start base needs n)
      unfold start
      split
      · simp [Agree,byObjects,byLibraries]
      · simp [Agree]
  | cons e rs ih =>
    intro w usual won
    rw [List.reverse_cons] at usual won ⊢
    rw [List.map_append,← List.cons_append,List.map_singleton,CoreLink.offersOf_snoc] at won
    unfold winner at won
    rw [List.foldlM_append] at won
    obtain ⟨m,before,last⟩ := CoreLink.bind_ok.mp won
    obtain ⟨is,agree⟩ := ih ⟨usual.script,fun a t l mem => usual.objects a t l (List.mem_append_left _ mem),fun l s mem => usual.libraries l s (List.mem_append_left _ mem)⟩ before
    have next : run multiple base needs (rs.reverse ++ [e]) n = step multiple n (run multiple base needs rs.reverse n) e := by simp [run,List.foldl_append]
    rw [next]
    generalize run multiple base needs rs.reverse n = x at is agree
    obtain ⟨x1,k⟩ := x
    obtain rfl : x1 = m.map (·.claim) := is
    cases e with
    | object a tidy lost =>
      have own := usual.objects a tidy lost (by simp)
      have mapped : ((a.summary lost).offers.toList.filter (·.name == n)).map (·.claim) = Summary.claims (a.summary lost) n := rfl
      have leads := lead_contests last
      rw [List.map_map] at leads
      have shelter : Choosing.Sheltered (rs.reverse ++ [Entered.object a tidy lost]) n ↔ Choosing.Sheltered rs.reverse n ∨ shelters tidy n = true := by
        simp only [Choosing.Sheltered,List.filterMap_append,List.mem_append,or_and_right,exists_or]
        refine or_congr_right ?_
        simp only [List.filterMap_cons,List.filterMap_nil,Entered.object?,List.mem_singleton,exists_eq_left,shelters,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,
          bne_iff_ne,ne_eq,and_assoc]
      have asked : byObjects needs (rs.reverse ++ [.object a tidy lost]) n = (byObjects needs rs.reverse n || Entered.asks n (.object a tidy lost)) := by
        simp [byObjects,List.any_append,Bool.or_assoc]
      have same : byLibraries (rs.reverse ++ [.object a tidy lost]) n = byLibraries rs.reverse n := by simp [byLibraries,List.any_append]
      refine ⟨?_,fun h => ?_,fun h => ?_⟩
      · show (object ..).1 = _
        rw [object_lead,leads]; rfl
      · rcases shelter.mp h with old | new
        · exact object_settled (agree.1 old) _ _ _
        · show Settled (object _ _ _ _ (shelters tidy n)).2
          rw [new]
          exact settles _
      · obtain ⟨no,off⟩ := not_or.mp (mt shelter.mpr h)
        obtain ⟨k',ran,agree'⟩ := offers_agree (by
          intro e mem
          obtain ⟨o,ho,rfl⟩ := List.mem_map.mp mem
          exact own o.claim (List.mem_map.mpr ⟨o,ho,rfl⟩)) last (agree.2 no)
        rw [List.map_map] at ran
        have ran : (Summary.claims (a.summary lost) n).foldl (fun (x : State) c => (lead multiple x.1 c,(events x.1 c).foldl Known.arrive x.2)) (m.map (·.claim),k) =
          (w.map (·.claim),k') := ran
        rw [asked,same]
        show Agree _ _ (object multiple _ (Summary.claims (a.summary lost) n) (Entered.asks n (.object a tidy lost)) (shelters tidy n))
        rw [Bool.not_eq_true] at off
        unfold object
        rw [ran,off]
        cases Entered.asks n (.object a tidy lost) with
        | true => rw [Bool.or_true]; exact agree_demand agree'
        | false => rw [Bool.or_false]; exact agree'
    | shared l s =>
      obtain ⟨has,once⟩ := usual.libraries l s (by simp)
      have leads := lead_contests last
      rw [List.map_map] at leads
      have shelter : Choosing.Sheltered (rs.reverse ++ [Entered.shared l s]) n ↔ Choosing.Sheltered rs.reverse n := by
        simp [Choosing.Sheltered,List.filterMap_append]
      have same : byObjects needs (rs.reverse ++ [.shared l s]) n = byObjects needs rs.reverse n := by simp [byObjects,List.any_append]
      have asked : byLibraries (rs.reverse ++ [.shared l s]) n = (byLibraries rs.reverse n || Entered.asks n (.shared l s)) := by
        simp [byLibraries,List.any_append]
      refine ⟨leads.symm,fun h => (agree.1 (shelter.mp h)).keep _ _,fun h => ?_⟩
      rw [asked,same]
      show Agree _ _ (library multiple _ (Summary.claims s n) _)
      rw [once]
      exact agree_library (agree.2 (mt shelter.mpr h)) has

/-- Every library of the link has the name at most once, whatever its version. -/
def Once (es : List Entered) (n : String) : Prop := ∀ l s, Entered.shared l s ∈ es → (Summary.claims s n).length ≤ 1

theorem usual {q : Request} {es : List Entered} {n : String} (made : ∀ l s, Entered.shared l s ∈ es → s = l.summary q.supplied) (once : Once es n) :
    Usual q.base es n where
  script c mem := by
    simp only [Summary.claims,Request.base,List.mem_map,List.mem_filter] at mem
    obtain ⟨o,⟨⟨x,_,rfl⟩,_⟩,rfl⟩ := mem
    rfl
  objects a tidy lost there c mem := by
    simp only [Summary.claims,List.mem_map,List.mem_filter,Array.mem_toList_iff] at mem
    obtain ⟨o,⟨ho,_⟩,rfl⟩ := mem
    obtain ⟨i,_,offers⟩ := ((a.summary_exact lost).1 o).mp ho
    obtain ⟨_,_,_,_,_,is⟩ := offers
    rw [is]
    unfold InputSymbol.claim
    split <;> trivial
  libraries l s there := by
    have few := once l s there
    have each : ∀ c ∈ Summary.claims s n, ∃ m, c = .shared m := by
      intro c mem
      simp only [Summary.claims,List.mem_map,List.mem_filter,Array.mem_toList_iff] at mem
      obtain ⟨o,⟨ho,_⟩,rfl⟩ := mem
      rw [made l s there] at ho
      obtain ⟨i,_,offers⟩ := ((l.summary_exact q.supplied).1 o).mp ho
      exact ⟨_,offers.2.2.1⟩
    match is : Summary.claims s n with
    | [] => exact ⟨none,rfl⟩
    | [c] =>
      obtain ⟨m,rfl⟩ := each c (by simp [is])
      exact ⟨some m,rfl⟩
    | _ :: _ :: _ => simp [is] at few

/-- Bald's question about a name that a library has: `named` says that the loader already finds this one through the others,
and `data` that it has data for the name. -/
def Known.wanted (k : Known) (named data : Bool) : Bool := k.regular || k.dso && !named || k.common && data

theorem worth_iff {c : Claim} : worth c = true ↔ c = .shared .replaces := by
  unfold worth
  split <;> simp_all

theorem asks_iff {e : Entered} {n : String} : Entered.asks n e = true ↔ ∃ d ∈ e.summary.demands, d.name = n ∧ d.pulls = true := by
  simp only [Entered.asks,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq]

/-- A demand of an object or of the command is strict, and one of a library isn't. -/
theorem asked_strict {q : Request} {es : List Entered} {n : String} (made : ∀ l s, Entered.shared l s ∈ es → s = l.summary q.supplied) :
    byObjects q.needs es n = true ↔ ∃ d, (d ∈ q.needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ d.strict = true := by
  have command : ∀ d ∈ q.needs, d.strict = true ∧ d.pulls = true := by
    intro d mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩
  simp only [byObjects,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,asks_iff]
  constructor
  · rintro (⟨d,mem,is,_⟩ | ⟨e,there,own,d,mem,is,pulls⟩)
    · exact ⟨d,.inl mem,is,(command d mem).1⟩
    · cases e with
      | shared => cases own
      | object a tidy lost =>
        obtain ⟨i,_,_,_,rfl⟩ := ((a.summary_exact lost).2 d).mp mem
        exact ⟨_,.inr ⟨_,there,mem⟩,is,pulls⟩
  · rintro ⟨d,mem | ⟨e,there,mem⟩,is,strict⟩
    · exact .inl ⟨d,mem,is,(command d mem).2⟩
    · cases e with
      | object a tidy lost =>
        obtain ⟨i,_,_,_,rfl⟩ := ((a.summary_exact lost).2 d).mp mem
        exact .inr ⟨_,there,rfl,_,mem,is,strict⟩
      | shared l s =>
        have mem : d ∈ s.demands := mem
        rw [made l s there] at mem
        obtain ⟨i,_,_,_,rfl⟩ := ((l.summary_exact q.supplied).2 d).mp mem
        cases strict

theorem asked_pulls {needs : List Demand} {es : List Entered} {n : String} :
    (byObjects needs es n = true ∨ byLibraries es n = true) ↔ ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ d.pulls = true := by
  simp only [byObjects,byLibraries,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,asks_iff]
  constructor
  · rintro ((⟨d,mem,is⟩ | ⟨e,there,_,d,mem,is⟩) | ⟨e,there,_,d,mem,is⟩)
    · exact ⟨d,.inl mem,is⟩
    · exact ⟨d,.inr ⟨e,there,mem⟩,is⟩
    · exact ⟨d,.inr ⟨e,there,mem⟩,is⟩
  · rintro ⟨d,mem | ⟨e,there,mem⟩,is⟩
    · exact .inl (.inl ⟨d,mem,is⟩)
    · cases e with
      | object => exact .inl (.inr ⟨_,there,rfl,d,mem,is⟩)
      | shared => exact .inr ⟨_,there,rfl,d,mem,is⟩

/-- Nothing defines the name yet, and something asks for it. -/
theorem open_iff {multiple : Bool} {base : Summary Claim} {needs : List Demand} {es : List Entered} {n : String} {w}
    (won : winner (Claim.join multiple) n (offersOf (base :: es.map Entered.summary) n) = .ok w) :
    Choosing.Open base needs es n ↔ w = none ∧ (byObjects needs es n = true ∨ byLibraries es n = true) := by
  rw [asked_pulls]
  refine and_congr_left fun _ => ?_
  have some_ := CoreLink.winner_some won
  constructor
  · intro no
    have : offersOf (base :: es.map Entered.summary) n = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨i,o⟩ mem
      obtain ⟨s,hs,ho,eq⟩ := CoreLink.mem_offersOf.mp mem
      exact no s (List.mem_of_getElem? hs) o ho eq
    rw [this] at some_
    simpa using some_
  · rintro rfl s hs o ho eq
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hs
    have := CoreLink.mem_offersOf.mpr ⟨s,hi,ho,eq⟩
    simp only [Option.isSome_none] at some_
    cases is : offersOf (base :: es.map Entered.summary) n with
    | nil => rw [is] at this; cases this
    | cons => rw [is] at some_; cases some_

/-- **A library stays in the Lean linker exactly if it does by Bald's facts.** -/
theorem serves_iff {q : Request} {es : List Entered} {lib : SharedFile} {always : Bool} (made : ∀ l s, Entered.shared l s ∈ es → s = l.summary q.supplied)
    (once : ∀ o ∈ (lib.summary q.supplied).offers, Once es o.name)
    (settled : ∀ o ∈ (lib.summary q.supplied).offers, ∃ w, winner (Claim.join q.multiple) o.name (offersOf (q.base :: es.map Entered.summary) o.name) = .ok w) :
    Choosing.Serves q.multiple q.base q.needs es (.shared lib always (lib.summary q.supplied)) ↔
      (∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname) ∧ (always = true ∨ ∃ o ∈ (lib.summary q.supplied).offers,
        (run q.multiple q.base q.needs es o.name).2.wanted (lib.named (es.filterMap Entered.library?)) (worth o.claim) = true) := by
  have each : ∀ o ∈ (lib.summary q.supplied).offers,
      (run q.multiple q.base q.needs es o.name).2.wanted (lib.named (es.filterMap Entered.library?)) (worth o.claim) = true ↔
        (Choosing.Open q.base q.needs es o.name ∧ ((∃ d, (d ∈ q.needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = o.name ∧ d.strict = true) ∨
          lib.named (es.filterMap Entered.library?) = false) ∧ ¬Choosing.Sheltered es o.name) ∨
        o.claim = .shared .replaces ∧ (∃ n a, Choosing.Leads q.multiple q.base es o.name (.common n a false)) ∧ ¬Choosing.Sheltered es o.name := by
    intro o ho
    obtain ⟨w,won⟩ := settled o ho
    obtain ⟨is,own,agree⟩ := run_agrees (needs := q.needs) (usual made (once o ho)) won
    generalize run q.multiple q.base q.needs es o.name = x at is own agree
    obtain ⟨x1,k⟩ := x
    obtain rfl : x1 = w.map (·.claim) := is
    by_cases sheltered : Choosing.Sheltered es o.name
    · have := own sheltered
      unfold Settled at this
      rw [show k = _ from this]
      simp [Known.wanted,sheltered]
    · have agree := agree sheltered
      simp only [sheltered,not_false_eq_true,and_true]
      rw [open_iff won,← asked_strict made,← worth_iff]
      have leads : (∃ n a, Choosing.Leads q.multiple q.base es o.name (.common n a false)) ↔ ∃ n a, w.map (·.claim) = some (.common n a false) := by
        refine exists_congr fun n => exists_congr fun a => ?_
        unfold Choosing.Leads
        rw [won]
        cases w <;> simp
      rw [leads]
      generalize lib.named (es.filterMap Entered.library?) = known
      cases w with
      | none =>
        have : k = _ := agree
        rw [this]
        cases byObjects q.needs es o.name <;> cases byLibraries es o.name <;> cases known <;> simp [Known.wanted]
      | some d =>
        obtain ⟨file,symbol,claim⟩ := d
        rcases claim with weak | ⟨n,a,hid⟩ | m | _
        · cases weak <;> (have : k = _ := agree; rw [this]; simp [Known.wanted])
        · cases hid <;> (have : k = _ := agree; rw [this]; simp [Known.wanted])
        · obtain ⟨_,_,a,b,c,_⟩ := (show _ ∧ _ from agree)
          simp [Known.wanted,show k.regular = false from a,show k.dso = false from b,show k.common = false from c]
        · have : k = _ := agree
          rw [this]; simp [Known.wanted]
  unfold Choosing.Serves
  simp only [Choosing.Initializes,Choosing.Reason]
  constructor
  · rintro (⟨fresh,o,ho,data,leads,own⟩ | ⟨fresh,yes | ⟨o,ho,why⟩⟩)
    · exact ⟨fresh,.inr ⟨o,ho,(each o ho).mpr (.inr ⟨data,leads,own⟩)⟩⟩
    · exact ⟨fresh,.inl yes⟩
    · exact ⟨fresh,.inr ⟨o,ho,(each o ho).mpr (.inl why)⟩⟩
  · rintro ⟨fresh,yes | ⟨o,ho,why⟩⟩
    · exact .inr ⟨fresh,.inl yes⟩
    · rcases (each o ho).mp why with why | ⟨data,leads,own⟩
      · exact .inr ⟨fresh,.inr ⟨o,ho,why⟩⟩
      · exact .inl ⟨fresh,o,ho,data,leads,own⟩

#print axioms run_agrees
#print axioms serves_iff

end SystemLink.Wanted
