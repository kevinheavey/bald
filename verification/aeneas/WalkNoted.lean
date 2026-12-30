import WalkVisible
import SystemObjects
import ShortSeenProofs
import SystemLinkReadSeen
import SystemLinkFollow
import SystemLinkOnceProofs

/-! Bald and the Lean linker give a name the same visibility: the strictest that any object asks for. The Lean linker notes what each symbol of a chosen
object asks for (`Resolved.notes`), and `noted` is the strictest of these. With --allow-multiple-definition, neither listens to a strong definition that loses
in GNU mode. This is about names without a version, and links without --wrap and --exclude-libs. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_input_types (ObjectFile)
open Relr.Elf.Objects (FileInfo)
open CoreLink (ofLetters)
open SystemLink (Choosing Loaded Resolved Entered)
open Short (Strictest strictest_none noted_strictest noted_heard Mentioned)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]

private theorem stricter_strict (a b : Nat) : stricter a b = SystemLink.strict a b := by
  unfold stricter SystemLink.strict
  by_cases x : a = 0 <;> by_cases y : b = 0 <;> simp [x,y]

/-- Does the linker listen to this symbol, after these? -/
def Listens (policy : bald_resolve_binding.DefinitionPolicy) (before : List (Visit σ × Bool)) (o : Visit σ × Bool) : Prop :=
  policy.lld_duplicates = false → policy.allow_multiple_def = true → o.1.strong = true → (before.any fun x => x.1.strong) = false

/-- **The visibility is the strictest of all symbols to which the linker listens.** -/
theorem visible_strictest (policy : bald_resolve_binding.DefinitionPolicy) (os : List (Visit σ × Bool)) :
    Strictest (fun w => ∃ before o after, os = before ++ o :: after ∧ Listens policy before o ∧ spoken policy o.2 o.1.sym = w) (visible policy os) := by
  induction os using List.reverseRecOn with
  | nil => exact strictest_none.congr fun w _ => by simp
  | append_singleton os o ih =>
    have next : visible policy (os ++ [o]) = if !policy.lld_duplicates && policy.allow_multiple_def && (os.any fun x => x.1.strong) && o.1.strong then visible policy os
        else SystemLink.strict (visible policy os) (spoken policy o.2 o.1.sym) := by
      rw [visible,List.foldl_append,List.foldl_cons,List.foldl_nil,hear,hear_strong,stricter_strict]
      simp only [Bool.false_or]; rfl
    -- Another symbol at the end changes nothing for those before it.
    have older (w : Nat) : (∃ before x after, os ++ [o] = before ++ x :: after ∧ Listens policy before x ∧ spoken policy x.2 x.1.sym = w) ↔
        (∃ before x after, os = before ++ x :: after ∧ Listens policy before x ∧ spoken policy x.2 x.1.sym = w) ∨ Listens policy os o ∧ spoken policy o.2 o.1.sym = w := by
      constructor
      · rintro ⟨before,x,after,eq,rest⟩
        rcases List.eq_nil_or_concat' after with rfl | ⟨after,y,rfl⟩
        · obtain ⟨rfl,h⟩ := List.append_inj' eq rfl
          cases h; exact .inr rest
        · rw [show before ++ x :: (after ++ [y]) = (before ++ x :: after) ++ [y] by simp] at eq
          exact .inl ⟨before,x,after,(List.append_inj' eq rfl).1,rest⟩
      · rintro (⟨before,x,after,rfl,rest⟩ | rest)
        · exact ⟨before,x,after ++ [o],by simp,rest⟩
        · exact ⟨os,o,[],rfl,rest⟩
    rw [next]
    split
    · next h =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      refine ih.congr fun w _ => ?_
      rw [older]
      exact ⟨.inl,fun a => a.resolve_right fun no => by
        have := no.1 h.1.1.1 h.1.1.2 h.2
        rw [h.1.2] at this; cases this⟩
    · next h =>
      refine (ih.add (spoken policy o.2 o.1.sym)).congr fun w _ => ?_
      rw [older]
      refine or_congr Iff.rfl ⟨fun e => ⟨fun l m s => ?_,e.symm⟩,fun e => e.2.symm⟩
      cases a : os.any fun x => x.1.strong with
      | false => rfl
      | true => exact absurd (by simp [l,m,s,a]) h

/-! ## The symbols of a name -/

/-- The Lean linker has the options of Bald, and loads the files so. -/
structure Loads (inputs : Inputs (σ := σ)) (ch : Choosing) (entry : Nat → Nat) : Prop where
  multiple : ch.multiple = inputs.policy.allow_multiple_def
  /-- Every link has this (`Request.choose_once`). -/
  once : ch.Once inputs.policy.lld_duplicates
  /-- Where the first of several definitions counts, Bald has the files in the order of loading. -/
  rising : inputs.policy.lld_duplicates = false → inputs.policy.allow_multiple_def = true → ∀ a b, a < b → b < inputs.files.val.length → entry a < entry b

/-- Symbol `i` of file `f` in the Lean linker is the symbol `o` of the walk. -/
private structure Twin (ch : Choosing) (entry : Nat → Nat) (n : String) (o : Visit σ) (f i : Nat) : Prop where
  place : ch.order[entry o.file_+1]? = some (.object f)
  number : o.number = i
  there : Mentioned ch n f i
  called : ch.files[f]!.symbols[i]!.name = n
  plain : n.splitOn "@" = [n]
  seen : ch.files[f]!.symbols[i]!.visibility = o.sym.st_other.val % 4
  strong : o.strong = (ch.files[f]!.symbols[i]!.binding != 2 && (ch.files[f]!.symbols[i]!.location matches .inside _ | .absolute) &&
    !ch.files[f]!.loses ch.dropped[f]! ch.files[f]!.symbols[i]!)

variable {inputs : Inputs (σ := σ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat} {ch : Choosing} {es : List Entered} {entry : Nat → Nat}
  {base : CoreLink.Summary SystemLink.Claim} {needs : List CoreLink.Demand} {nm : Nat} {n : String}

private theorem claims_strong {o : Visit σ} {c : SystemLink.Claim} (h : o.Claims c) : o.strong = true ↔ c = .regular false := by
  rw [h.rank.1]
  cases c with
  | regular w => cases w <;> simp [SystemLink.Claim.rank]
  | common | shared | assigned => simp [SystemLink.Claim.rank]

/-- What the Lean linker has for file `a` of Bald. -/
private theorem ReadAll.placed (h : ReadAll τ inputs on infos es entry) (history : ch.History base needs es) {a : Nat} {v} (file : inputs.files.val[a]? = some v) :
    ∃ (u : BaldStage.Parsed τ) (b : ByteArray) (o : SystemLink.ObjectFile) (lost : Std.HashSet Nat) (f : Nat), es[entry a]? = some (.object o o lost) ∧
      ReadBoth v u b (infos a) o (maskOf inputs a) (on.leaves a) lost ∧ ch.order[entry a+1]? = some (.object f) ∧ ch.files[f]? = some o ∧ ch.dropped[f]? = some lost := by
  obtain ⟨u,b,o,tidy,lost,at_,both⟩ := h.object a v file
  have split : es = es.take (entry a) ++ .object o tidy lost :: es.drop (entry a+1) := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  obtain rfl := SystemLink.tidy_x86 both.x86 (history.groups _ _ _ _ _ split).1
  obtain ⟨f,order,files,dropped⟩ := history.order _ _ at_
  exact ⟨u,b,_,lost,f,at_,both,order,files,dropped⟩

/-- An object in the order of loading is a file of Bald. -/
private theorem ReadAll.reached (h : ReadAll τ inputs on infos es entry) (history : ch.History base needs es) {f : Nat} (mem : Loaded.object f ∈ ch.order) :
    ∃ a < inputs.files.val.length, ch.order[entry a+1]? = some (.object f) := by
  obtain ⟨p,at_⟩ := Array.getElem?_of_mem mem
  cases p with
  | zero => rw [history.start] at at_; cases at_
  | succ p =>
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    rw [history.length] at lt
    have here := List.getElem?_eq_getElem (l := es) (i := p) (by omega)
    have order := history.order p _ here
    cases e : es[p]'(by omega) with
    | shared l s =>
      rw [e] at order; obtain ⟨k,order,_⟩ := order
      rw [at_] at order; cases order
    | object o tidy lost =>
      obtain ⟨a,la,rfl⟩ := h.every p o tidy lost (by rw [here,e])
      exact ⟨a,la,at_⟩

private theorem twin_of (h : ReadAll τ inputs on infos es entry) {a : Nat} {v} {f : Nat} {o : SystemLink.ObjectFile} {lost : Std.HashSet Nat}
    {u : BaldStage.Parsed τ} {b : ByteArray} (file : inputs.files.val[a]? = some v) (both : ReadBoth v u b (infos a) o (maskOf inputs a) (on.leaves a) lost)
    (order : ch.order[entry a+1]? = some (.object f)) (files : ch.files[f]? = some o) (dropped : ch.dropped[f]? = some lost)
    {i : Nat} (pos : 1 ≤ i) (lt : i < o.symbols.size) (speaks : o.speaks n i = true) : Twin ch entry n (look v (maskOf inputs a) (on.leaves a) a i) f i := by
  have ef : ch.files[f]! = o := by rw [getElem!_def,files]
  have ed : ch.dropped[f]! = lost := by rw [getElem!_def,dropped]
  have global : o.symbols[i]!.binding ≠ 0 := by
    simp only [SystemLink.ObjectFile.speaks,Bool.and_eq_true,bne_iff_ne] at speaks; exact speaks.1
  have plain := both.unversioned i lt global
  have called : o.symbols[i]!.name = n := by
    have one : SystemLink.definedNames o.symbols[i]!.name = [o.symbols[i]!.name] := by rw [SystemLink.definedNames,plain]
    have two : SystemLink.referenceName o.symbols[i]!.name = o.symbols[i]!.name := by rw [SystemLink.referenceName,SystemLink.splitVersion,plain]
    unfold SystemLink.ObjectFile.speaks at speaks
    dsimp only at speaks
    rw [one,two] at speaks
    simp only [Bool.and_eq_true] at speaks
    have := speaks.2
    split at this
    · exact beq_iff_eq.mp this
    · simpa [eq_comm] using this
  have la := (List.getElem?_eq_some_iff.mp file).1
  have count := both.retained.decoded.count
  obtain ⟨e1,e2⟩ := look_spot (v := v) (mask := maskOf inputs a) (leaves := on.leaves a) (Nat.lt_of_lt_of_le la h.few) (Nat.lt_of_lt_of_le (count ▸ lt) both.few.1)
  refine ⟨by rw [e1]; exact order,e2,⟨Array.mem_of_getElem? order,⟨pos,by rw [ef]; exact lt⟩,by rw [ef]; exact global⟩,by rw [ef]; exact called,called ▸ plain,?_,?_⟩
  · obtain ⟨path,read⟩ := both.read
    have row := Array.getElem?_eq_getElem (count ▸ lt)
    rw [ef,SystemLink.Reader.seen read both.x86 both.reads.read row]
    obtain ⟨x,there,same⟩ := reading both.reads both.carried row
    have sym_ : (look v (maskOf inputs a) (on.leaves a) a i).sym = x := by simp [look,there]
    rw [sym_,← same.other]; rfl
  · obtain ⟨live,claims⟩ := both.same.live (a := a) (by omega) lt global
    rw [ef,ed]
    generalize look v (maskOf inputs a) (on.leaves a) a i = x at live claims
    cases l : x.live with
    | false =>
      have : x.strong = false := by unfold Visit.strong; rw [l]; rfl
      rw [this]
      rw [l] at live
      unfold SystemLink.ObjectFile.lives at live
      cases loc : o.symbols[i]!.location <;> simp_all
    | true =>
      have c := claims_strong (claims l)
      rw [l] at live
      unfold SystemLink.ObjectFile.lives at live
      unfold SystemLink.InputSymbol.claim at c
      rw [Bool.eq_iff_iff,c]
      cases loc : o.symbols[i]!.location <;> simp_all

private theorem twin (h : ReadAll τ inputs on infos es entry) (files : SameFiles inputs on nm n es entry) (history : ch.History base needs es) {o : Visit σ}
    (mem : o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm) : ∃ f i, Twin ch entry n o f i := by
  rw [by_file] at mem
  obtain ⟨a,ma,mem⟩ := List.mem_flatMap.mp mem
  have file := List.getElem?_eq_getElem (l := inputs.files.val) (List.mem_range.mp ma)
  obtain ⟨u,b,o',lost,f,at_,both,order,loaded,dropped⟩ := h.placed history file
  obtain ⟨o'',_,_,at'',_,_,seen⟩ := files.object a _ file
  cases Option.some.inj (at_.symm.trans at'')
  rw [seen] at mem
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mem
  obtain ⟨mi,speaks⟩ := List.mem_filter.mp mi
  simp only [List.mem_range'_1] at mi
  exact ⟨f,i,twin_of h file both order loaded dropped mi.1 (by omega) speaks⟩

private theorem untwin (h : ReadAll τ inputs on infos es entry) (files : SameFiles inputs on nm n es entry) (history : ch.History base needs es) {f i : Nat}
    (there : Mentioned ch n f i) (called : ch.files[f]!.symbols[i]!.name = n) : ∃ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, Twin ch entry n o f i := by
  obtain ⟨a,lt,order⟩ := h.reached history there.file
  have file := List.getElem?_eq_getElem lt
  obtain ⟨u,b,o,lost,f',at_,both,order',loaded,dropped⟩ := h.placed history file
  cases Option.some.inj (order.symm.trans order')
  have ef : ch.files[f]! = o := by rw [getElem!_def,loaded]
  obtain ⟨o'',_,_,at'',_,_,seen⟩ := files.object a _ file
  cases Option.some.inj (at_.symm.trans at'')
  have inside := there.symbol
  have global := there.global
  rw [ef] at inside global called
  have speaks : o.speaks n i = true := by
    have plain := both.unversioned i inside.2 global
    have one : SystemLink.definedNames o.symbols[i]!.name = [o.symbols[i]!.name] := by rw [SystemLink.definedNames,plain]
    have two : SystemLink.referenceName o.symbols[i]!.name = o.symbols[i]!.name := by rw [SystemLink.referenceName,SystemLink.splitVersion,plain]
    unfold SystemLink.ObjectFile.speaks
    dsimp only
    rw [one,two,called]
    simp [global]
  refine ⟨_,?_,twin_of h file both order loaded dropped inside.1 inside.2 speaks⟩
  rw [by_file]
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr lt,?_⟩
  rw [seen]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by simp only [List.mem_range'_1]; omega,speaks⟩)

/-! ## The first strong definition -/

private theorem in_turn (files : SameFiles inputs on nm n es entry) (rising : ∀ a b, a < b → b < inputs.files.val.length → entry a < entry b) :
    (symbolsOf inputs on (places on inputs.files.val.length) nm).Pairwise fun a b => turnAt entry a < turnAt entry b := by
  have small (o : Visit σ) : o.number < 2^32 := by have := (show Std.U32 from o.source.sym).hBounds; unfold Visit.number; scalar_tac
  rw [by_file]
  refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_,?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (files.rising a)
    intro x y mx my lt
    unfold turnAt
    rw [(files.from_ mx).1,(files.from_ my).1]; omega
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro a b lt x mx y my
    obtain ⟨fx,_⟩ := files.from_ mx
    obtain ⟨fy,at_⟩ := files.from_ my
    have := rising a b lt (List.getElem?_eq_some_iff.mp at_).1
    have := small x
    unfold turnAt
    rw [fx,fy]; omega

/-- If Bald has the files in the order of loading, then its first strong definition owns the name in the Lean linker. -/
private theorem first_owns (files : SameFiles inputs on nm n es entry) (rising : ∀ a b, a < b → b < inputs.files.val.length → entry a < entry b)
    (history : ch.History base needs es) (sorted : SystemLink.Sorted base es) (free : ∀ o ∈ base.offers, o.name ≠ n) {s : Visit σ}
    (mem : s ∈ symbolsOf inputs on (places on inputs.files.val.length) nm) (strong : s.strong = true) :
    ∃ o g, (symbolsOf inputs on (places on inputs.files.val.length) nm).find? (·.strong) = some o ∧ ch.order[entry o.file_+1]? = some (.object g) ∧
      ch.owner n = (.regular g o.number,false) := by
  have turns := in_turn files rising
  obtain ⟨loaded,perm,order,each⟩ := files.same sorted
  generalize symbolsOf inputs on (places on inputs.files.val.length) nm = os at *
  have same : loaded = os.filter (·.live) := perm.eq_of_pairwise (fun a b _ _ x y => by omega) order (turns.filter _)
  subst same
  have live {o : Visit σ} (s : o.strong = true) : o.live = true := (o.kinds.1 s).1
  -- The Lean linker has the strong definition, too, so that the owner is one.
  obtain ⟨e,me,_,claims⟩ := matched each (List.mem_filter.mpr ⟨mem,live strong⟩)
  have ce := (claims_strong claims).mp strong
  have me := (List.mem_filter.mp me).1
  obtain ⟨y,_,cy,owns⟩ := history.strong_exact sorted me ce free
  obtain ⟨r,won,own⟩ := history.owner_exact sorted n
  cases r with
  | none =>
    simp only [Choosing.Owns,cy] at owns
    obtain ⟨_,_,_,_,_,_,_,_,_,owns⟩ := owns
    dsimp only at own; rw [own] at owns; cases owns
  | some x =>
    have wins := SystemLink.wins_exact won
    have high := wins.top e me (by rw [ce]; decide)
    rw [ce] at high
    dsimp only at own
    have cx : x.claim = .regular false := by
      cases c : x.claim with
      | regular w => cases w with
        | false => rfl
        | true => rw [c] at high; simp [SystemLink.Claim.rank] at high
      | common | shared => rw [c] at high; simp [SystemLink.Claim.rank] at high
      | assigned =>
        rw [c] at own
        simp only [Choosing.Owns,cy] at owns
        obtain ⟨_,_,_,_,_,_,_,_,_,owns⟩ := owns
        dsimp only at own; rw [own] at owns; cases owns
    rw [cx] at own
    obtain ⟨p,g,xf,place,own⟩ := own
    obtain ⟨before,w,after,split,file,row,rank,order'⟩ := wins.first
    have low := (order' (.inr (by rw [cx]; decide))).1
    rw [cx] at rank
    have three : w.2.claim.rank = 3 := rank.symm
    rw [split,List.filter_append,List.filter_cons_of_pos (by simp [ofObject,three])] at each
    obtain ⟨l1,l2,eq,h1,h2⟩ := parted each
    cases h2 with
    | @cons o _ rest _ one _ =>
      have so : o.strong = true := one.2.rank.1.mpr three
      have none_ : l1.find? (·.strong) = none := List.find?_eq_none.mpr fun q mq sq => by
        obtain ⟨d,md,_,c⟩ := matched h1 mq
        have := low d (List.mem_filter.mp md).1
        rw [three,c.rank.1.mp sq] at this; omega
      have here : os.find? (·.strong) = some o := by
        have : (os.filter (·.live)).find? (·.strong) = some o := by
          rw [eq,List.find?_append,none_,List.find?_cons_of_pos so]; rfl
        rw [List.find?_filter] at this
        rw [← this]; congr 1; funext q
        cases s : q.strong with
        | false => simp
        | true => simp [live s]
      have spot_ := one.1
      simp only [spot,Prod.mk.injEq] at spot_
      refine ⟨o,g,here,?_,?_⟩
      · rw [spot_.1,← file,xf]; exact place
      · rw [spot_.2,← row]; exact own

/-- **Both linkers listen to the same symbols.** -/
private theorem listens (files : SameFiles inputs on nm n es entry) (history : ch.History base needs es) (sorted : SystemLink.Sorted base es) (loads : Loads inputs ch entry)
    (free : inputs.policy.lld_duplicates = false → inputs.policy.allow_multiple_def = true → ∀ o ∈ base.offers, o.name ≠ n) {before after : List (Visit σ)} {o : Visit σ} {f i : Nat} (split : symbolsOf inputs on (places on inputs.files.val.length) nm = before ++ o :: after)
    (t : Twin ch entry n o f i) : ch.overruled f i = false ↔
      (inputs.policy.lld_duplicates = false → inputs.policy.allow_multiple_def = true → o.strong = true → before.any (·.strong) = false) := by
  have head : (SystemLink.definedNames n).headD n = n := by rw [SystemLink.definedNames,t.plain]; rfl
  have open_ : ch.overruled f i = (inputs.policy.allow_multiple_def && !inputs.policy.lld_duplicates && o.strong && match ch.owner n with
      | (.regular g j,false) => g != f || j != i
      | _ => false) := by
    unfold Choosing.overruled
    dsimp only
    rw [t.strong,t.called,head,loads.multiple,loads.once.mode]
    simp only [Bool.and_assoc]
    rfl
  rw [open_]
  by_cases on_ : inputs.policy.lld_duplicates = false ∧ inputs.policy.allow_multiple_def = true ∧ o.strong = true
  swap
  · constructor
    · exact fun _ a b c => absurd ⟨a,b,c⟩ on_
    · intro _
      by_contra no
      simp only [Bool.not_eq_false,Bool.and_eq_true,Bool.not_eq_true'] at no
      exact on_ ⟨no.1.1.2,no.1.1.1,no.1.2⟩
  obtain ⟨gnu,many,strong⟩ := on_
  have rising := loads.rising gnu many
  obtain ⟨w,g,found,place,own⟩ := first_owns files rising history sorted (free gnu many) (s := o) (by rw [split]; simp) strong
  have turns := in_turn files rising
  rw [split] at found turns
  simp only [gnu,many,strong,own,Bool.not_false,Bool.true_and,true_implies,Bool.or_eq_false_iff,bne_eq_false_iff_eq]
  constructor
  · rintro ⟨rfl,num⟩
    have file := loads.once.once _ _ _ place t.place
    rw [Bool.eq_false_iff]
    intro some_
    rw [List.find?_append] at found
    cases first : before.find? (·.strong) with
    | none =>
      obtain ⟨q,mq,sq⟩ := List.any_eq_true.mp some_
      exact List.find?_eq_none.mp first q mq sq
    | some q =>
      rw [first] at found
      cases found
      have := (List.pairwise_append.mp turns).2.2 w (List.mem_of_find?_eq_some first) o List.mem_cons_self
      have := t.number
      unfold turnAt at *
      rw [show entry w.file_ = entry o.file_ by omega] at *
      omega
  · intro none_
    have : before.find? (·.strong) = none := List.find?_eq_none.mpr fun q mq sq => by
      rw [List.any_eq_true.mpr ⟨q,mq,sq⟩] at none_; cases none_
    rw [List.find?_append,this,List.find?_cons_of_pos strong] at found
    cases found
    exact ⟨by cases Option.some.inj (place.symm.trans t.place); rfl,t.number⟩

/-! ## The visibility -/

/-- **The visibility of a name is the one that the Lean linker notes for it**, in GNU and LLD mode, and with --allow-multiple-definition. --exclude-libs hides names of the archives that it lists in the notes, and
Bald hides them later. So with this option, the theorem is about the names that other modules can still see. -/
theorem noted_exact (h : ReadAll τ inputs on infos es entry) (occurs : Occurs inputs on infos route sh) (history : ch.History base needs es) (sorted : SystemLink.Sorted base es)
    (loads : Loads inputs ch entry) (unwrapped : ∀ p ∈ places on inputs.files.val.length, (on.at_ p.1 p.2).wrapped = false)
    (roots : List String) {p : Place} (here : p ∈ places on inputs.files.val.length)
    (free : inputs.policy.lld_duplicates = false → inputs.policy.allow_multiple_def = true → ∀ o ∈ base.offers, o.name ≠ ofLetters (spelling infos on p))
    (open_ : (∀ f ∈ ch.files, f.withheld = false) ∨ SystemLink.noted (Resolved.notes ch roots) (ofLetters (spelling infos on p)) = 0 ∨
      SystemLink.noted (Resolved.notes ch roots) (ofLetters (spelling infos on p)) = 3) :
    visible inputs.policy (mentions inputs on (places on inputs.files.val.length) (nameAt on p)) =
      SystemLink.noted (Resolved.notes ch roots) (ofLetters (spelling infos on p)) := by
  have files := h.files occurs here
  have order : ∀ f, Loaded.object f ∈ ch.order → f < ch.files.size := fun f mem => by
    obtain ⟨a,lt,at_⟩ := h.reached history mem
    obtain ⟨_,_,_,_,f',_,_,at',loaded,_⟩ := h.placed history (List.getElem?_eq_getElem lt)
    cases Option.some.inj (at_.symm.trans at')
    exact (Array.getElem?_eq_some_iff.mp loaded).1
  have plain : ∀ f ∈ ch.files, ∀ s ∈ f.symbols, s.binding ≠ 0 → s.name.splitOn "@" = [s.name] := by
    intro f mf s ms global
    have mf := Array.mem_toList_iff.mpr mf
    rw [history.files] at mf
    obtain ⟨⟨_,_,_⟩,entered,rfl⟩ := List.mem_map.mp mf
    obtain ⟨e,me,eq⟩ := List.mem_filterMap.mp entered
    cases e with
    | shared => cases eq
    | object o tidy lost =>
      cases eq
      obtain ⟨p,at_⟩ := List.getElem?_of_mem me
      obtain ⟨a,lt,rfl⟩ := h.every p _ _ _ at_
      obtain ⟨_,_,o',_,_,at',both,_⟩ := h.placed history (List.getElem?_eq_getElem lt)
      cases Option.some.inj (at_.symm.trans at')
      obtain ⟨i,li,rfl⟩ := Array.mem_iff_getElem.mp ms
      have := both.unversioned i li (by rw [getElem!_pos _ i li]; exact global)
      rwa [getElem!_pos _ i li] at this
  have unwrapped' : ∀ x ∈ mentions inputs on (places on inputs.files.val.length) (nameAt on p), x.2 = false := by
    intro x mx
    obtain ⟨q,mq,made⟩ := List.mem_filterMap.mp mx
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp made
    exact unwrapped q (List.mem_filter.mp mq).1
  have symbols := mentions_symbols inputs on (places on inputs.files.val.length) (nameAt on p)
  generalize mentions inputs on (places on inputs.files.val.length) (nameAt on p) = ms at symbols unwrapped' ⊢
  refine (visible_strictest _ _).unique ((noted_strictest _ _).congr fun w some_ => ?_)
  have clear : ∀ f i, Mentioned ch (ofLetters (spelling infos on p)) f i → ch.files[f]!.symbols[i]!.name = ofLetters (spelling infos on p) → ch.overruled f i = false →
      Short.conceals ch f i = false := by
    intro f i there called heard
    rcases open_ with shown | open_
    · have : ch.files[f]!.withheld = false := shown _ (by rw [getElem!_pos _ f (order f there.file)]; exact Array.getElem_mem _)
      simp [Short.conceals,this]
    · exact Short.noted_open open_ plain order there called heard
  rw [noted_heard some_ clear plain order]
  have before_ (before : List (Visit σ × Bool)) : (before.map Prod.fst).any (·.strong) = before.any fun x => x.1.strong := by rw [List.any_map]; rfl
  constructor
  · rintro ⟨f,i,there,called,v,heard⟩
    obtain ⟨o,mo,t⟩ := untwin h files history there called
    rw [← symbols] at mo
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mo
    obtain ⟨before,after,rfl⟩ := List.append_of_mem mx
    rw [List.map_append,List.map_cons] at symbols
    refine ⟨before,x,after,rfl,?_,?_⟩
    · have := (listens files history sorted loads free symbols.symm t).mp heard
      rwa [before_] at this
    · rw [← v,t.seen]; simp [spoken,unwrapped' x (by simp)]
  · rintro ⟨before,x,after,rfl,l,v⟩
    rw [List.map_append,List.map_cons] at symbols
    obtain ⟨f,i,t⟩ := twin h files history (o := x.1) (by rw [← symbols]; simp)
    refine ⟨f,i,t.there,t.called,?_,(listens files history sorted loads free symbols.symm t).mpr (by rw [before_]; exact l)⟩
    rw [← v,t.seen]; simp [spoken,unwrapped' x (by simp)]

#print axioms visible_strictest
#print axioms noted_exact
end bald_resolve_walk
