import SystemLinkAudit
import SystemLinkScanProofs

/-! Why the plan has each GOT entry, PLT entry, copy and dynamic relocation: some relocation of an input
section, or in a shared object an exported indirect function, asks for it. -/
namespace SystemLink
open Std

namespace Plan

/-- Relocation `r` of section `i` has this rule and refers to `k`. -/
structure Uses (p : Plan) (i : Nat) (r : Reloc) (rule : Rule) (k : Key) : Prop where
  listed : ∃ a, p.atoms[i]? = some a ∧ r ∈ a.data.relocs ∧ p.link.key a.file r.symbol = k ∧ r.offset+rule.width ≤ a.data.size
  known : p.machine.rule r.code = some rule
  real : p.machine.marker r.code = false

/-- These two names are for the same variable of library `l`. -/
def Shares (p : Plan) (l : Nat) (k j : Key) : Prop := ∃ s n, p.place k = .shared l s ∧ p.place j = .shared l n ∧
  p.link.source.libraries[l]!.symbols[s]!.value = p.link.source.libraries[l]!.symbols[n]!.value

/-- Why a relocation leads to this need. A copy can ask by a longer name of the same variable. -/
def Asks (p : Plan) (i : Nat) (r : Reloc) (rule : Rule) (k : Key) : Need → Prop
  | .slot s j => j = k ∧ rule.value.slot = some s
  | .call j => j = k ∧ p.dynamic k = true
  | .resolver j | .canonical j => j = k
  | .copy c => p.dynamic k = true ∧ p.Shares c.library k c.key
  | .field a => rule.value = .address ∧ (p.atoms[i]?.any fun s => s.data.writes) = true ∧
      (p.dynamic k = true ∧ a = ⟨.field i r.offset,.pointer,some k,.constant r.addend⟩ ∨
        p.dynamic k = false ∧ p.moves k = true ∧ a = ⟨.field i r.offset,.relative,none,.address k r.addend⟩)

/-- Everything that `q` lists has a reason in the sections of `p`. -/
structure Traced (p q : Plan) : Prop where
  slots : ∀ e ∈ q.slots, ∃ i r rule k, p.Uses i r rule k ∧ rule.value.slot = some e.1 ∧ e.2.1 = slotKey e.1 k
  calls : ∀ k ∈ q.calls, ∃ i r rule, p.Uses i r rule k ∧ p.dynamic k = true
  resolvers : ∀ k ∈ q.resolvers, p.indirect k = true ∧ (k ∈ exported p.options p.link ∨ ∃ i r rule, p.Uses i r rule k)
  copies : ∀ c ∈ q.copies, ∃ i r rule k, p.Uses i r rule k ∧ p.dynamic k = true ∧ p.Shares c.library k c.key
  fields : ∀ a ∈ q.fields, ∃ i r rule k, p.Uses i r rule k ∧ p.Asks i r rule k (.field a)

/-- The two plans are of the same link. -/
private structure Same (p q : Plan) : Prop where
  options : q.options = p.options
  link : q.link = p.link
  atoms : q.atoms = p.atoms

private theorem Same.dynamic {p q : Plan} (g : Same p q) (k : Key) : q.dynamic k = p.dynamic k := by
  simp only [Plan.dynamic,Plan.place,Plan.shared,Plan.visibility,Plan.joins,Plan.open',isData,Plan.kind,Plan.libraryRow,Plan.label,Plan.weak,
    g.options,g.link]

private theorem Same.indirect {p q : Plan} (g : Same p q) (k : Key) : q.indirect k = p.indirect k := by
  simp only [Plan.indirect,g.dynamic,Plan.kind,Plan.libraryRow,Plan.place,g.link]

private theorem Same.asks {p q : Plan} (g : Same p q) {i r rule k n} (h : q.Asks i r rule k n) : p.Asks i r rule k n := by
  cases n <;> simpa only [Asks,Shares,g.dynamic,Plan.place,Plan.moves,g.link,g.options,g.atoms] using h

private theorem Same.add {p q : Plan} (g : Same p q) (n : Need) : Same p (q.add n) := by
  cases n <;> simp only [Plan.add,addSlot,addCall,addResolver] <;> (repeat' split) <;> exact ⟨g.options,g.link,g.atoms⟩

private theorem add_traced {p q : Plan} (g : Same p q) (t : Traced p q) {i r rule k n} (uses : p.Uses i r rule k)
    (asks : p.Asks i r rule k n) : Traced p (q.add n) := by
  cases n with
  | slot s j =>
    obtain ⟨rfl,known⟩ := asks
    simp only [add,addSlot]
    split <;> split
    all_goals first
      | exact t
      | refine ⟨fun e he => ?_,t.calls,t.resolvers,t.copies,t.fields⟩
        rcases Array.mem_push.mp he with he | rfl
        · exact t.slots e he
        · exact ⟨i,r,rule,_,uses,known,by simp_all [slotKey]⟩
  | call j =>
    obtain ⟨rfl,open_⟩ := asks
    simp only [add,addCall]
    split
    · exact t
    · refine ⟨t.slots,fun e he => ?_,t.resolvers,t.copies,t.fields⟩
      rcases Array.mem_push.mp he with he | rfl
      · exact t.calls e he
      · exact ⟨i,r,rule,uses,open_⟩
  | resolver j =>
    cases asks
    simp only [add,addResolver]
    split
    · exact t
    · rename_i h
      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at h
      refine ⟨t.slots,t.calls,fun e he => ?_,t.copies,t.fields⟩
      rcases Array.mem_push.mp he with he | rfl
      · exact t.resolvers e he
      · exact ⟨by rw [← g.indirect]; exact h.1,.inr ⟨i,r,rule,uses⟩⟩
  | canonical j => exact ⟨t.slots,t.calls,t.resolvers,t.copies,t.fields⟩
  | copy c =>
    obtain ⟨open_,same⟩ := asks
    refine ⟨t.slots,t.calls,t.resolvers,fun e he => ?_,t.fields⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact t.copies e he
    · exact ⟨i,r,rule,_,uses,open_,same⟩
  | field a =>
    refine ⟨t.slots,t.calls,t.resolvers,t.copies,fun e he => ?_⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact t.fields e he
    · exact ⟨i,r,rule,k,uses,asks⟩

private theorem adds_traced {p q : Plan} (g : Same p q) (t : Traced p q) {i r rule k} {ns : List Need} (uses : p.Uses i r rule k)
    (asks : ∀ n ∈ ns, p.Asks i r rule k n) : Same p (ns.foldl add q) ∧ Traced p (ns.foldl add q) := by
  induction ns generalizing q with
  | nil => exact ⟨g,t⟩
  | cons n ns ih =>
    exact ih (g.add n) (add_traced g t uses (asks n List.mem_cons_self)) fun m hm => asks m (List.mem_cons_of_mem _ hm)

/-! ## One relocation -/

private theorem need_ok {α : Type} {b : Bool} {m : String} {f : Unit → Result α} {x : α} (ok : (require b m >>= f) = .ok x) :
    b = true ∧ f () = .ok x := by
  obtain ⟨u,h,rest⟩ := CoreLink.bind_ok.mp ok
  exact ⟨CoreLink.require_ok.mp h,rest⟩

private theorem global_place {p : Plan} {k : Key} {l s : Nat} (owner : p.link.source.globals[k]!.owner = .shared l s) :
    p.place k = .shared l s := by
  have inside : k < p.link.source.globals.size := by
    refine Decidable.byContradiction fun out => ?_
    rw [getElem!_neg p.link.source.globals k out] at owner
    cases owner
  have global_ : p.link.isGlobal k = true := by simpa [Linkage.isGlobal] using inside
  unfold place Linkage.place
  rw [ite_eq_left global_,owner]

/-- The search for a longer name starts with the relocation's own, and each step finds the same variable. -/
private theorem longest_shares {p : Plan} {l s : Nat} {k : Key} (at_ : p.place k = .shared l s) (xs : List SharedSymbol) :
    ∀ best, p.Shares l k best → p.Shares l k (xs.foldl (init := best) fun best x =>
      match p.link.source.index[x.request]? with
      | some j => match p.link.source.globals[j]!.owner with
        | .shared m n => if m == l && p.link.source.libraries[l]!.symbols[n]!.value == p.link.source.libraries[l]!.symbols[s]!.value &&
            p.link.source.libraries[l]!.symbols[n]!.size > ((p.libraryRow best).map (·.size)).getD 0 then j else best
        | _ => best
      | none => best) := by
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    refine fun best same => ih _ ?_
    dsimp only
    split
    · split
      · rename_i owner
        split
        · rename_i bigger
          simp only [Bool.and_eq_true,beq_iff_eq] at bigger
          obtain ⟨⟨rfl,value⟩,_⟩ := bigger
          exact ⟨s,_,at_,global_place owner,value.symm⟩
        · exact same
      · exact same
    · exact same

private theorem copy_asks {p : Plan} {i r rule l s k} {ns : List Need} (open_ : p.dynamic k = true) (place : p.place k = .shared l s)
    (ok : p.needCopy l s k = .ok ns) : ∀ n ∈ ns, p.Asks i r rule k n := by
  unfold needCopy at ok
  dsimp only at ok
  split at ok
  · cases ok; simp
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  cases ok
  intro n hn
  cases List.mem_singleton.mp hn
  refine ⟨open_,?_⟩
  dsimp only
  rw [← Array.foldl_toList]
  exact longest_shares place _ _ ⟨s,s,place,place,rfl⟩

private theorem fix_asks {p : Plan} {i r rule what k} {ns : List Need} (open_ : p.dynamic k = true)
    (ok : p.fix what k = .ok ns) : ∀ n ∈ ns, p.Asks i r rule k n := by
  unfold fix at ok
  obtain ⟨_,ok⟩ := need_ok ok
  split at ok
  · rename_i place
    obtain ⟨_,ok⟩ := need_ok ok
    split at ok
    · cases ok
      intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨rfl,open_⟩
      · rfl
    · exact copy_asks open_ place ok
  · obtain ⟨_,ok⟩ := need_ok ok
    cases ok; simp

private theorem own_asks {p : Plan} {i r rule k} {ns : List Need} (h : ∀ n ∈ ns, p.Asks i r rule k n) :
    ∀ n ∈ Need.resolver k :: ns, p.Asks i r rule k n := List.forall_mem_cons.mpr ⟨rfl,h⟩

private theorem direct_asks {p : Plan} {i a r rule what k} {ns : List Need} (at_ : p.atoms[i]? = some a)
    (ok : p.direct i a r rule what k = .ok ns) : ∀ n ∈ ns, p.Asks i r rule k n := by
  unfold direct at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,ok⟩ := need_ok ok
    split at ok
    · split at ok
      · obtain ⟨_,ok⟩ := need_ok ok
        cases ok; simp
      · cases ok; simp
    · cases ok
  case h_13 value =>
    split at ok
    · rename_i open_
      split at ok
      · rename_i h
        simp only [Bool.and_eq_true] at h
        cases ok
        exact own_asks (List.forall_mem_singleton.mpr ⟨value,by simpa [at_] using h.2,.inl ⟨open_,rfl⟩⟩)
      · obtain ⟨_,ok⟩ := need_ok ok
        obtain ⟨ms,fixed,ok⟩ := CoreLink.bind_ok.mp ok
        cases ok
        exact own_asks (fix_asks open_ fixed)
    · rename_i closed
      split at ok
      · cases ok; exact own_asks (by simp)
      · rename_i moves
        obtain ⟨_,ok⟩ := need_ok ok
        obtain ⟨writes,ok⟩ := need_ok ok
        cases ok
        exact own_asks (List.forall_mem_singleton.mpr
          ⟨value,by simpa [at_] using writes,.inr ⟨by simpa using closed,by simpa using moves,rfl⟩⟩)
  case h_14 => cases ok
  case h_2 | h_3 =>
    split at ok <;> cases ok
    · rename_i open_
      exact own_asks (List.forall_mem_singleton.mpr ⟨rfl,open_⟩)
    · exact own_asks (by simp)
  case h_4 => cases ok; exact own_asks (by simp)
  case h_5 => cases (need_ok ok).2; exact own_asks (by simp)
  case h_6 | h_7 => cases (need_ok (need_ok ok).2).2; exact own_asks (by simp)
  all_goals
    split at ok
    · rename_i open_
      obtain ⟨ms,fixed,ok⟩ := CoreLink.bind_ok.mp ok
      cases ok
      exact own_asks (fix_asks open_ fixed)
    · cases (need_ok ok).2; exact own_asks (by simp)

private theorem relocation_asks {p : Plan} {i a r} {ns : List Need} (at_ : p.atoms[i]? = some a) (mem : r ∈ a.data.relocs)
    (ok : p.relocation i a r = .ok ns) :
    ns = [] ∨ ∃ rule k, p.Uses i r rule k ∧ ∀ n ∈ ns, p.Asks i r rule k n := by
  unfold relocation at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .inl rfl
  rename_i real
  split at ok
  case h_2 => cases ok
  rename_i rule known
  obtain ⟨inside,ok⟩ := need_ok ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  refine .inr ⟨rule,_,⟨⟨a,at_,mem,rfl,by simpa using inside⟩,known,by simpa using real⟩,?_⟩
  split at ok
  · rename_i s hs
    have ok : [Need.resolver (p.link.key a.file r.symbol),.slot s (p.link.key a.file r.symbol)] = ns := by
      split at ok
      · exact Except.ok.inj (need_ok ok).2
      · exact Except.ok.inj ok
    subst ok
    exact own_asks (List.forall_mem_singleton.mpr ⟨rfl,hs⟩)
  · exact direct_asks at_ ok

/-! ## The whole scan -/

private theorem loop {α β : Type} {xs : List α} {f : α → β → Result (ForInStep β)} {b c : β} {I : β → Prop}
    (step : ∀ x ∈ xs, ∀ b r, I b → f x b = .ok r → ∃ c, r = .yield c ∧ I c) (ok : forIn xs b f = .ok c) (start : I b) : I c := by
  induction xs generalizing b with
  | nil => cases ok; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨r,first,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨d,rfl,inv⟩ := step x List.mem_cons_self b r start first
    exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) ok inv

private theorem seeded {p : Plan} (ks : List Key) (all : ∀ k ∈ ks, k ∈ exported p.options p.link) {q : Plan} (g : Same p q) (t : Traced p q) :
    Same p (ks.foldl addResolver q) ∧ Traced p (ks.foldl addResolver q) := by
  induction ks generalizing q with
  | nil => exact ⟨g,t⟩
  | cons k ks ih =>
    refine ih (fun j hj => all j (List.mem_cons_of_mem _ hj)) (g.add (.resolver k)) ?_
    simp only [addResolver]
    split
    · exact t
    · rename_i h
      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false] at h
      refine ⟨t.slots,t.calls,fun e he => ?_,t.copies,t.fields⟩
      rcases Array.mem_push.mp he with he | rfl
      · exact t.resolvers e he
      · exact ⟨by rw [← g.indirect]; exact h.1,.inl (all _ List.mem_cons_self)⟩

private theorem Same.uses {p q : Plan} (g : Same p q) {i r rule k} (h : q.Uses i r rule k) : p.Uses i r rule k := by
  have m : q.machine = p.machine := by unfold Plan.machine; rw [g.options]
  obtain ⟨⟨a,at_,mem,key,inside⟩,known,real⟩ := h
  exact ⟨⟨a,by rw [← g.atoms]; exact at_,mem,by rw [← g.link]; exact key,inside⟩,by rw [← m]; exact known,by rw [← m]; exact real⟩

/-- Everything in the tables of a plan has a reason in one of its sections. -/
theorem scan_traced {o : Options} {l : Linkage} {atoms : Array Atom} {p : Plan} (ok : scan o l atoms = .ok p) : p.Traced p := by
  obtain ⟨_,rfl,rfl,rfl⟩ := scan_ok ok
  unfold scan at ok
  simp only [List.forIn_pure_yield_eq_foldl,pure_bind] at ok
  obtain ⟨q,ran,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ran
  have start := seeded (p := p) (exported p.options p.link) (fun _ h => h) (q := {options := p.options, link := p.link, atoms := p.atoms})
    ⟨rfl,rfl,rfl⟩ (by constructor <;> simp)
  refine (loop (I := fun q => Same p q ∧ Traced p q) (fun i hi b r inv ok => ?_) ran start).2
  obtain ⟨c,inner,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine ⟨c,rfl,?_⟩
  have lt : i < p.atoms.size := by simpa [List.mem_range'_1,Std.Legacy.Range.size] using hi
  rw [← Array.forIn_toList] at inner
  refine loop (I := fun q => Same p q ∧ Traced p q) (fun r hr b x inv ok => ?_) inner inv
  obtain ⟨ns,wants,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine ⟨_,rfl,?_⟩
  have at_ : b.atoms[i]? = some p.atoms[i]! := by rw [inv.1.atoms,getElem!_pos p.atoms i lt]; exact Array.getElem?_eq_getElem lt
  rcases relocation_asks at_ (Array.mem_toList_iff.mp hr) wants with rfl | ⟨rule,k,uses,asks⟩
  · exact inv
  · exact adds_traced inv.1 inv.2 (inv.1.uses uses) fun n hn => inv.1.asks (asks n hn)

/-! ## Every dynamic relocation -/

/-- Why the loader has something to do: for a field of a section, for a GOT entry, for the copy or the function that
a relocation refers to, or for an indirect function. -/
inductive Cause (p : Plan) (a : Action) : Prop where
  | field {i r rule k} (uses : p.Uses i r rule k) (asks : p.Asks i r rule k (.field a))
  | table {i r rule k s n} (uses : p.Uses i r rule k) (slot : rule.value.slot = some s) (listed : (s,slotKey s k,n) ∈ p.slots)
      (mem : a ∈ (p.entry s (slotKey s k) n).2)
  | copy {i r rule k j c} (uses : p.Uses i r rule k) (open_ : p.dynamic k = true) (shared : p.Shares c.library k c.key)
      (listed : p.copies[j]? = some c) (is : a = ⟨.copy j,.copy,some c.key,.zero⟩)
  | call {i r rule k j} (uses : p.Uses i r rule k) (open_ : p.dynamic k = true) (listed : p.calls[j]? = some k)
      (spot : a.spot = .jump j) (named : a.symbol = some k)
  | resolver {k j} (local_ : p.indirect k = true) (why : k ∈ exported p.options p.link ∨ ∃ i r rule, p.Uses i r rule k)
      (listed : p.resolvers[j]? = some k) (is : a = ⟨.jump (p.calls.size+j),.indirect,none,.resolver k⟩)

private theorem Traced.resolution {p : Plan} (t : p.Traced p) {a : Action} (mem : a ∈ p.resolutions) : p.Cause a := by
  obtain ⟨j,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  simp only [resolutions,Array.size_mapIdx] at lt
  obtain ⟨local_,why⟩ := t.resolvers _ (Array.getElem_mem lt)
  exact .resolver local_ why (Array.getElem?_eq_getElem lt) (by simp [resolutions])

/-- No relocation is there without a cause. -/
theorem Traced.cause {p : Plan} (t : p.Traced p) {a : Action} (mem : a ∈ p.actions ++ p.jumps) : p.Cause a := by
  have call : ∀ (f : Nat → Key → Action), (∀ j k, (f j k).spot = .jump j ∧ (f j k).symbol = some k) → a ∈ p.calls.mapIdx f → p.Cause a := by
    intro f shape mem
    obtain ⟨j,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
    simp only [Array.size_mapIdx] at lt
    obtain ⟨i,r,rule,uses,open_⟩ := t.calls _ (Array.getElem_mem lt)
    rw [Array.getElem_mapIdx]
    exact .call uses open_ (Array.getElem?_eq_getElem lt) (shape _ _).1 (shape _ _).2
  rcases Array.mem_append.mp mem with mem | mem
  · unfold actions at mem
    dsimp only at mem
    generalize whole : (if p.machine.eager = true then _ else _ : Array Action) = all at mem
    have each : ∀ b ∈ all, a = b → p.Cause a := by
      rintro b hb rfl
      have main : a ∈ p.fields ++ (p.slots.flatMap fun (s,k,n) => (p.entry s k n).2.toArray) ++
          p.copies.mapIdx (fun i c => Action.mk (.copy i) .copy (some c.key) .zero) → p.Cause a := by
        intro h
        simp only [Array.mem_append,Array.mem_flatMap] at h
        rcases h with (h | ⟨⟨s,k,n⟩,slot,h⟩) | h
        · obtain ⟨i,r,rule,k,uses,asks⟩ := t.fields a h
          exact .field uses asks
        · obtain ⟨i,r,rule,j,uses,known,key⟩ := t.slots _ slot
          simp only at key known
          subst key
          exact .table uses known slot (List.mem_toArray.mp h)
        · obtain ⟨j,lt,rfl⟩ := Array.mem_iff_getElem.mp h
          simp only [Array.size_mapIdx] at lt
          obtain ⟨i,r,rule,k,uses,open_,same⟩ := t.copies _ (Array.getElem_mem lt)
          exact .copy uses open_ same (Array.getElem?_eq_getElem lt) (by simp)
      subst whole
      split at hb
      · rcases Array.mem_append.mp hb with h | h
        · exact main h
        · exact call _ (fun j k => by split <;> exact ⟨rfl,rfl⟩) h
      · exact main hb
    simp only [Array.mem_append] at mem
    rcases mem with ((mem | mem) | mem) | mem
    · exact each a (Array.mem_filter.mp mem).1 rfl
    · exact each a (Array.mem_filter.mp mem).1 rfl
    · exact each a (Array.mem_filter.mp mem).1 rfl
    · split at mem
      · simp at mem
      · exact t.resolution mem
  · unfold jumps at mem
    rcases Array.mem_append.mp mem with mem | mem
    · split at mem
      · simp at mem
      · exact call _ (fun _ _ => ⟨rfl,rfl⟩) mem
    · split at mem
      · exact t.resolution mem
      · simp at mem

end Plan

/-! ## In the finished file -/

private theorem site_listed (es : List Image.Entry) (m : HashMap Nat Image.Entry) {n : Nat} {e : Image.Entry}
    (h : (es.foldl (fun m e => m.insert e.site e) m)[n]? = some e) : e ∈ es ∨ m[n]? = some e := by
  induction es generalizing m with
  | nil => exact .inr h
  | cons d es ih =>
    rcases ih _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [HashMap.getElem?_insert] at h
      split at h
      · cases h; exact .inl List.mem_cons_self
      · exact .inr h

/-- Every relocation that a loader finds in the file is there because a relocation of an input asks for
it, or for an exported indirect function. -/
theorem request_caused {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) (t : x.plan.Traced x.plan) {e : Image.Entry}
    (mem : e ∈ v.entries) : ∃ a, x.entry a = e ∧ x.plan.Cause a := by
  have found := h.accounted e mem
  unfold Image.sites at found
  rw [← Array.foldl_toList] at found
  rcases site_listed _ _ found with found | none_
  · have found := Array.mem_toList_iff.mp found
    unfold Image.entries Image.jumps at found
    rw [← Array.map_append] at found
    obtain ⟨a,ha,rfl⟩ := Array.mem_map.mp found
    exact ⟨a,rfl,t.cause ha⟩
  · simp at none_

/-- Building keeps the plan, so a linked image has it too. -/
theorem build_traced {o : Options} {l : Linkage} {atoms : Array Atom} {p : Plan} {x : Image} (scanned : Plan.scan o l atoms = .ok p)
    (built : Image.build p = .ok x) : x.plan.Traced x.plan ∧ x.plan.options = o ∧ x.plan.link = l ∧ x.plan.atoms = atoms := by
  obtain ⟨s,options,link,same⟩ := Plan.scan_ok scanned
  rw [(Image.build_planned s built).2]
  exact ⟨Plan.scan_traced scanned,options,link,same⟩

end SystemLink
