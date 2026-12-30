import SystemLinkImage

/-! What the scan of the relocations establishes about a plan, before anything has an
address. Every GOT entry and PLT entry that code asks for is there once, and no two entries
share a word. -/
namespace SystemLink
open Std

namespace Plan

/-- The symbol that a GOT entry is listed under. All requests for this module share one. -/
def slotKey (s : Slot) (k : Key) : Key := if s == .module then 0 else k

/-- What a need leaves in the plan. -/
def Has (p : Plan) : Need → Prop
  | .slot s k => ∃ n, p.slotAt[(s,slotKey s k)]? = some n
  | .call k => k ∈ p.calls
  | .resolver k => p.indirect k = true → k ∈ p.resolvers
  | .field a => a ∈ p.fields
  | _ => True

/-- The GOT and the two lists of functions are in order. -/
structure Tidy (p : Plan) : Prop where
  slots : ∀ s k n, p.slotAt[(s,k)]? = some n ↔ (s,k,n) ∈ p.slots
  one : ∀ e ∈ p.slots, e.1 = .module → e.2.1 = 0
  apart : p.slots.toList.Pairwise fun a b => a.2.2+a.1.words ≤ b.2.2
  bound : ∀ e ∈ p.slots, e.2.2+e.1.words ≤ p.words
  calls : p.calls.toList.Nodup
  resolvers : p.resolvers.toList.Nodup

/-- A later plan of the same scan. -/
structure Grows (p q : Plan) : Prop where
  options : q.options = p.options
  link : q.link = p.link
  atoms : q.atoms = p.atoms
  has : ∀ n, p.Has n → q.Has n

theorem Grows.refl (p : Plan) : p.Grows p := ⟨rfl,rfl,rfl,fun _ h => h⟩

theorem Grows.trans {p q r : Plan} (a : p.Grows q) (b : q.Grows r) : p.Grows r :=
  ⟨b.options.trans a.options,b.link.trans a.link,b.atoms.trans a.atoms,fun n h => b.has n (a.has n h)⟩

private theorem empty (o : Options) (l : Linkage) (atoms : Array Atom) : Tidy {options := o, link := l, atoms} := by
  constructor <;> simp

theorem add_tidy {p : Plan} (h : p.Tidy) (n : Need) : (p.add n).Tidy ∧ p.Grows (p.add n) ∧ (p.add n).Has n := by
  cases n with
  | slot s k =>
    simp only [add,addSlot]
    generalize eq : (if (s == .module) = true then 0 else k) = key
    have key_ : slotKey s k = key := eq
    split
    · rename_i old
      refine ⟨h,.refl p,?_⟩
      simp only [Has,key_]
      exact Option.isSome_iff_exists.mp (by simpa using old)
    · rename_i new
      have new : p.slotAt[(s,key)]? = none := by simpa using new
      refine ⟨⟨?_,?_,?_,?_,h.calls,h.resolvers⟩,⟨rfl,rfl,rfl,?_⟩,?_⟩
      · intro t j n
        simp only [HashMap.getElem?_insert,Array.mem_push,Prod.mk.injEq]
        by_cases same : s = t ∧ key = j
        · obtain ⟨rfl,rfl⟩ := same
          have : ∀ n, (s,key,n) ∉ p.slots := fun n mem => by
            rw [(h.slots _ _ _).mpr mem] at new; cases new
          simp [this,eq_comm]
        · have no : ((s,key) == (t,j)) = false := by simpa using same
          simp only [no,Bool.false_eq_true,ite_false,h.slots]
          constructor
          · exact .inl
          · rintro (h | ⟨rfl,rfl,_⟩)
            · exact h
            · exact absurd ⟨rfl,rfl⟩ same
      · intro e he m
        rcases Array.mem_push.mp he with he | rfl
        · exact h.one e he m
        · simp only at m; subst m; simpa using eq.symm
      · rw [Array.toList_push,List.pairwise_append]
        refine ⟨h.apart,by simp,fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        exact h.bound a (Array.mem_toList_iff.mp ha)
      · intro e he
        rcases Array.mem_push.mp he with he | rfl
        · exact Nat.le_trans (h.bound e he) (Nat.le_add_right _ _)
        · exact Nat.le_refl _
      · intro n hn
        cases n <;> try exact hn
        rename_i t j
        obtain ⟨w,hw⟩ := hn
        refine ⟨if ((s,key) == (t,slotKey t j)) = true then p.words else w,?_⟩
        simp only [HashMap.getElem?_insert,hw]
        split <;> rfl
      · exact ⟨p.words,by simp [key_]⟩
  | call k =>
    simp only [add,addCall]
    split
    · rename_i old; exact ⟨h,.refl p,by simpa [Has] using old⟩
    · rename_i new
      refine ⟨⟨h.slots,h.one,h.apart,h.bound,?_,h.resolvers⟩,⟨rfl,rfl,rfl,?_⟩,by simp [Has]⟩
      · rw [Array.toList_push,List.nodup_append]
        refine ⟨h.calls,by simp,fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rintro rfl
        exact new (by simpa using ha)
      · intro n hn
        cases n <;> first | exact hn | exact Array.mem_push.mpr (.inl hn)
  | resolver k =>
    simp only [add,addResolver]
    split
    · rename_i old
      refine ⟨h,.refl p,fun ind => ?_⟩
      simpa [ind] using old
    · rename_i new
      refine ⟨⟨h.slots,h.one,h.apart,h.bound,h.calls,?_⟩,⟨rfl,rfl,rfl,?_⟩,by simp [Has]⟩
      · rw [Array.toList_push,List.nodup_append]
        refine ⟨h.resolvers,by simp,fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rintro rfl
        exact new (by simp [show a ∈ p.resolvers by simpa using ha])
      · intro n hn
        cases n <;> first | exact hn | exact fun i => Array.mem_push.mpr (.inl (hn i))
  | canonical k =>
    exact ⟨⟨h.slots,h.one,h.apart,h.bound,h.calls,h.resolvers⟩,⟨rfl,rfl,rfl,fun n hn => by cases n <;> exact hn⟩,trivial⟩
  | copy c =>
    exact ⟨⟨h.slots,h.one,h.apart,h.bound,h.calls,h.resolvers⟩,⟨rfl,rfl,rfl,fun n hn => by cases n <;> exact hn⟩,trivial⟩
  | field a =>
    refine ⟨⟨h.slots,h.one,h.apart,h.bound,h.calls,h.resolvers⟩,⟨rfl,rfl,rfl,?_⟩,by simp [add,Has]⟩
    intro n hn
    cases n <;> first | exact hn | exact Array.mem_push.mpr (.inl hn)

theorem adds_tidy {p : Plan} (h : p.Tidy) (ns : List Need) :
    (ns.foldl add p).Tidy ∧ p.Grows (ns.foldl add p) ∧ ∀ n ∈ ns, (ns.foldl add p).Has n := by
  induction ns generalizing p with
  | nil => exact ⟨h,.refl p,by simp⟩
  | cons n ns ih =>
    obtain ⟨one,grow,has⟩ := add_tidy h n
    obtain ⟨all,more,rest⟩ := ih one
    refine ⟨all,grow.trans more,?_⟩
    simp only [List.foldl_cons,List.forall_mem_cons]
    exact ⟨more.has n has,rest⟩

/-! ## Every relocation -/

private theorem loop {α β : Type} {xs : List α} {f : α → β → Result (ForInStep β)} {b c : β} {R : β → β → Prop} {P : α → β → Prop}
    {I : β → Prop} (refl : ∀ b, R b b) (trans : ∀ {a b c}, R a b → R b c → R a c) (keep : ∀ {x a b}, R a b → P x a → P x b)
    (step : ∀ x ∈ xs, ∀ b r, I b → f x b = .ok r → ∃ c, r = .yield c ∧ I c ∧ R b c ∧ P x c)
    (ok : forIn xs b f = .ok c) (start : I b) : I c ∧ R b c ∧ ∀ x ∈ xs, P x c := by
  induction xs generalizing b with
  | nil =>
    simp only [List.forIn_nil,pure,Except.pure,Except.ok.injEq] at ok
    subst ok
    exact ⟨start,refl _,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases h : f x b with
    | error => simp [h,bind,Except.bind] at ok
    | ok r =>
      obtain ⟨d,rfl,inv,grow,hold⟩ := step x List.mem_cons_self b r start h
      simp only [h,bind,Except.bind] at ok
      obtain ⟨last,more,rest⟩ := ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) ok inv
      exact ⟨last,trans grow more,List.forall_mem_cons.mpr ⟨keep more hold,rest⟩⟩

/-- What the plan has for one relocation of an input section. -/
structure Serves (p : Plan) (a : Atom) (r : Reloc) (rule : Rule) : Prop where
  inside : r.offset+rule.width ≤ a.data.size
  slot : ∀ s, rule.value.slot = some s → ∃ n, p.slotAt[(s,slotKey s (p.link.key a.file r.symbol))]? = some n
  call : rule.value = .branch → p.dynamic (p.link.key a.file r.symbol) = true → p.link.key a.file r.symbol ∈ p.calls
  /-- Offsets that the linker stores in code or data are of variables of this file. -/
  own : rule.value = .templateOffset ∨ rule.value = .threadOffset → p.dynamic (p.link.key a.file r.symbol) = false
  /-- Only a program knows how far its variables are from the thread pointer. -/
  program : rule.value = .threadOffset → p.shared = false
  /-- Thread-local references name thread-local variables. -/
  kind : p.place (p.link.key a.file r.symbol) ≠ .missing → rule.value ≠ .size → rule.value.slot ≠ some .module →
    rule.value.tls = p.threadLocal (p.link.key a.file r.symbol)
  /-- The name has a definition, or the file can do without one. -/
  supplied : p.lacks (p.link.key a.file r.symbol) = false

theorem Grows.dynamic {p q : Plan} (g : p.Grows q) (k : Key) : q.dynamic k = p.dynamic k := by
  simp only [Plan.dynamic,Plan.place,Plan.shared,Plan.visibility,Plan.joins,Plan.open',Plan.kind,Plan.libraryRow,Plan.label,Plan.weak,
    g.options,g.link]

theorem Grows.threadLocal {p q : Plan} (g : p.Grows q) (k : Key) : q.threadLocal k = p.threadLocal k := by
  simp only [Plan.threadLocal,Plan.place,Plan.kind,Plan.libraryRow,Plan.label,g.link]

theorem Grows.lacks {p q : Plan} (g : p.Grows q) (k : Key) : q.lacks k = p.lacks k := by
  simp only [Plan.lacks,Plan.idle,Plan.place,Plan.shared,g.options,g.link]

private theorem target_supplied {p : Plan} {file : ObjectFile} {what : Unit → String} {k : Key} (ok : p.checkTarget file what k = .ok ()) :
    p.lacks k = false := by
  cases lack : p.lacks k with
  | false => rfl
  | true =>
    simp only [lacks,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at lack
    obtain ⟨⟨⟨⟨global,missing⟩,strong⟩,closed⟩,_⟩ := lack
    unfold checkTarget at ok
    simp only [global,missing,beq_self_eq_true,ite_true,strong,closed,Bool.not_true,Bool.or_self,Bool.and_false] at ok
    obtain ⟨_,first,_⟩ := CoreLink.bind_ok.mp ok
    cases first

theorem Serves.keep {p q : Plan} (g : p.Grows q) {a : Atom} {r : Reloc} {rule : Rule} (h : p.Serves a r rule) :
    q.Serves a r rule := by
  constructor
  · exact h.inside
  · intro s hs
    rw [g.link]
    exact g.has (.slot s _) (h.slot s hs)
  · intro hs d
    rw [g.link] at d ⊢
    rw [g.dynamic] at d
    exact g.has (.call _) (h.call hs d)
  · rw [g.link,g.dynamic]; exact h.own
  · rw [Plan.shared,g.options]; exact h.program
  · rw [Plan.place,g.link,g.threadLocal]; exact h.kind
  · rw [g.link,g.lacks]; exact h.supplied

private theorem need_ok {α : Type} {b : Bool} {m : String} {f : Unit → Result α} {x : α} (ok : (require b m >>= f) = .ok x) :
    b = true ∧ f () = .ok x := by
  obtain ⟨u,h,rest⟩ := CoreLink.bind_ok.mp ok
  exact ⟨CoreLink.require_ok.mp h,rest⟩

private theorem direct_ok {p : Plan} {i : Nat} {a : Atom} {r : Reloc} {rule : Rule} {what : Unit → String} {k : Key} {ns : List Need}
    (ok : p.direct i a r rule what k = .ok ns) :
    (rule.value = .branch → p.dynamic k = true → Need.call k ∈ ns) ∧
      (rule.value = .templateOffset ∨ rule.value = .threadOffset → p.dynamic k = false) ∧
      (rule.value = .threadOffset → p.shared = false) := by
  unfold direct at ok
  split at ok <;> rename_i v <;> try simp [v]
  case h_14 => cases ok
  · simp only [pure,Except.pure,Except.ok.injEq] at ok
    intro d
    simp [← ok,d]
  · exact (by simpa using (need_ok ok).1)
  · obtain ⟨one,ok⟩ := need_ok ok
    exact ⟨by simpa using one,by simpa [v] using (need_ok ok).1⟩

theorem relocation_ok {p : Plan} {i : Nat} {a : Atom} {r : Reloc} {ns : List Need} (ok : p.relocation i a r = .ok ns)
    (real : p.machine.marker r.code = false) (tidy : p.Tidy) :
    ∃ rule, p.machine.rule r.code = some rule ∧ (ns.foldl add p).Serves a r rule := by
  unfold relocation at ok
  simp only [real,Bool.false_eq_true,ite_false] at ok
  split at ok
  case h_2 => cases ok
  rename_i rule known
  refine ⟨rule,known,?_⟩
  obtain ⟨inside,ok⟩ := need_ok ok
  obtain ⟨_,target,ok⟩ := CoreLink.bind_ok.mp ok
  have supplied := target_supplied target
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨kind,ok⟩ := need_ok ok
  obtain ⟨_,grow,has⟩ := adds_tidy tidy ns
  simp only [Bool.or_eq_true,beq_iff_eq] at kind
  have kind_ : p.place (p.link.key a.file r.symbol) ≠ .missing → rule.value ≠ .size → rule.value.slot ≠ some .module →
      rule.value.tls = p.threadLocal (p.link.key a.file r.symbol) := by
    intro x y z
    rcases kind with ((h | h) | h) | h
    · exact absurd h x
    · exact absurd h y
    · exact absurd h z
    · exact h
  split at ok
  · rename_i s hs
    have ok : [Need.resolver (p.link.key a.file r.symbol),.slot s (p.link.key a.file r.symbol)] = ns := by
      split at ok
      · exact Except.ok.inj (need_ok ok).2
      · exact Except.ok.inj ok
    have no : ∀ v : Value, v.slot = none → rule.value ≠ v := fun v h e => by rw [e,h] at hs; cases hs
    refine ⟨by simpa using inside,?_,fun e => absurd e (no _ rfl),fun e => ?_,fun e => absurd e (no _ rfl),?_,by rw [grow.link,grow.lacks]; exact supplied⟩
    · intro t ht
      rw [hs] at ht
      cases ht
      rw [grow.link]
      exact has (.slot s _) (by simp [← ok])
    · rcases e with e | e <;> exact absurd e (no _ rfl)
    · rw [Plan.place,grow.link,grow.threadLocal]; exact kind_
  · rename_i hs
    obtain ⟨one,two,three⟩ := direct_ok ok
    refine ⟨by simpa using inside,fun s h => (by rw [hs] at h; cases h),?_,?_,?_,?_,by rw [grow.link,grow.lacks]; exact supplied⟩
    · intro e d
      rw [grow.link] at d ⊢
      rw [grow.dynamic] at d
      exact has (.call _) (one e d)
    · rw [grow.link,grow.dynamic]; exact two
    · rw [Plan.shared,grow.options]; exact three
    · rw [Plan.place,grow.link,grow.threadLocal]; exact kind_

/-- Each relocation of a section is a note about an instruction, or it has a rule and what it needs. -/
def Row (p : Plan) (a : Atom) : Prop := ∀ r ∈ a.data.relocs, p.machine.marker r.code = false →
  ∃ rule, p.machine.rule r.code = some rule ∧ p.Serves a r rule

/-- What a finished scan has established. -/
structure Scanned (p : Plan) : Prop where
  tidy : p.Tidy
  serves : ∀ a ∈ p.atoms, p.Row a

private theorem seeded {p : Plan} (h : p.Tidy) (ks : List Key) :
    (ks.foldl addResolver p).Tidy ∧ p.Grows (ks.foldl addResolver p) := by
  have := adds_tidy h (ks.map .resolver)
  rw [List.foldl_map] at this
  exact ⟨this.1,this.2.1⟩

theorem scan_ok {o : Options} {l : Linkage} {atoms : Array Atom} {p : Plan} (ok : scan o l atoms = .ok p) :
    p.Scanned ∧ p.options = o ∧ p.link = l ∧ p.atoms = atoms := by
  unfold scan at ok
  simp only [List.forIn_pure_yield_eq_foldl,pure_bind] at ok
  obtain ⟨q,ran,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ran
  obtain ⟨tidy,grow⟩ := seeded (empty o l atoms) (exported o l)
  have keep : ∀ {a : Atom} {b c : Plan}, b.Grows c → Row b a → Row c a := fun {a b c} g h r hr real => by
    have m : c.machine = b.machine := by unfold Plan.machine; rw [g.options]
    rw [m] at real ⊢
    obtain ⟨rule,known,s⟩ := h r hr real
    exact ⟨rule,known,s.keep g⟩
  have section_ : ∀ {i : Nat} {b c : Plan}, b.Tidy → (forIn (atoms[i]!).data.relocs b fun r q => do
      let needs ← q.relocation i atoms[i]! r
      pure (ForInStep.yield (needs.foldl add q))) = .ok c → c.Tidy ∧ b.Grows c ∧ Row c atoms[i]! := by
    intro i b c inv inner
    rw [← Array.forIn_toList] at inner
    obtain ⟨tidy,grow,all⟩ := loop (I := Tidy) (R := Grows)
      (P := fun r q => q.machine.marker r.code = false → ∃ rule, q.machine.rule r.code = some rule ∧ q.Serves atoms[i]! r rule)
      Grows.refl Grows.trans (fun {r b c} g h real => by
        have m : c.machine = b.machine := by unfold Plan.machine; rw [g.options]
        rw [m] at real ⊢
        obtain ⟨rule,known,s⟩ := h real
        exact ⟨rule,known,s.keep g⟩) (fun r _ b x inv ok => by
        obtain ⟨ns,wants,ok⟩ := CoreLink.bind_ok.mp ok
        cases ok
        obtain ⟨tidy,grow,_⟩ := adds_tidy inv ns
        refine ⟨_,rfl,tidy,grow,fun real => ?_⟩
        have m : (ns.foldl add b).machine = b.machine := by unfold Plan.machine; rw [grow.options]
        rw [m] at real ⊢
        exact relocation_ok wants real inv) inner inv
    exact ⟨tidy,grow,fun r hr => all r (Array.mem_toList_iff.mpr hr)⟩
  obtain ⟨last,more,all⟩ := loop (I := Tidy) (R := Grows) (P := fun i q => Row q atoms[i]!) Grows.refl Grows.trans
    (fun g h => keep g h) (fun i _ b r inv ok => by
      obtain ⟨c,inner,ok⟩ := CoreLink.bind_ok.mp ok
      cases ok
      exact ⟨c,rfl,section_ inv inner⟩) ran tidy
  have g := grow.trans more
  refine ⟨⟨last,fun a ha => ?_⟩,g.options,g.link,g.atoms⟩
  rw [g.atoms] at ha
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp ha
  have := all i (by simp [List.mem_range'_1,Std.Legacy.Range.size]; exact lt)
  rwa [getElem!_pos atoms i lt] at this

end Plan

/-! ## The image -/

private theorem number_get (ks : List Key) (nodup : ks.Nodup) (from_ : Nat) (m : HashMap Key Nat) (k : Key) (n : Nat) :
    ((ks.zipIdx from_).foldl (fun m (k,i) => m.insert k i) m)[k]? = some n ↔
      (k,n) ∈ ks.zipIdx from_ ∨ k ∉ ks ∧ m[k]? = some n := by
  induction ks generalizing from_ m with
  | nil => simp
  | cons j ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nodup
    rw [List.zipIdx_cons,List.foldl_cons,ih nodup,HashMap.getElem?_insert]
    simp only [List.mem_cons,Prod.mk.injEq,not_or]
    by_cases eq : j = k
    · subst eq
      have : (j,n) ∉ ks.zipIdx (from_+1) := fun h => fresh (List.fst_mem_of_mem_zipIdx h)
      simp [this,fresh,eq_comm]
    · have no : (j == k) = false := by simpa using eq
      simp [no,Ne.symm eq]

namespace Image

/-- An image that comes from a scan, with its two lists of functions numbered. -/
structure Planned (x : Image) : Prop where
  scanned : x.plan.Scanned
  callAt : ∀ k n, x.callAt[k]? = some n ↔ (k,n) ∈ x.plan.calls.toList.zipIdx
  resolverAt : ∀ k n, x.resolverAt[k]? = some n ↔ (k,n) ∈ x.plan.resolvers.toList.zipIdx

private theorem assemble_planned {p : Plan} (h : p.Scanned) (t : Tables) (l : Layout) (offsets : Array (Bool × Nat)) :
    (assemble p t l offsets).Planned := by
  refine ⟨h,fun k n => ?_,fun k n => ?_⟩ <;>
    simp only [assemble,← Array.foldl_toList,Array.toList_zipIdx]
  · rw [number_get _ h.tidy.calls]; simp
  · rw [number_get _ h.tidy.resolvers]; simp

private theorem settle_planned {p : Plan} (h : p.Scanned) {t : Tables} {inputs : Array OutputSection} {fuel relr explicit tags : Nat}
    {x : Image} (ok : settle p t inputs fuel relr explicit tags = .ok x) : x.Planned ∧ x.plan = p := by
  induction fuel generalizing relr explicit tags with
  | zero => cases ok
  | succ fuel ih =>
    unfold settle at ok
    have step : ∀ y : Image, y.Planned ∧ y.plan = p → (if (decide (y.compact.length ≤ relr) && y.explicit.size == explicit &&
        y.dynamic.length == tags) = true then pure y else settle p t inputs fuel (max y.compact.length relr) y.explicit.size
          y.dynamic.length : Result Image) = .ok x → x.Planned ∧ x.plan = p := by
      intro y hy ok
      split at ok
      · cases ok; exact hy
      · exact ih ok
    simp only at ok
    split at ok
    · obtain ⟨l,_,ok⟩ := CoreLink.bind_ok.mp ok
      simp only [pure_bind] at ok
      exact step _ ⟨assemble_planned h _ _ _,rfl⟩ ok
    · obtain ⟨⟨l,final,orphans⟩,_,ok⟩ := CoreLink.bind_ok.mp ok
      simp only [pure_bind] at ok
      have base := assemble_planned h t l (packCopies p).1
      refine step _ ?_ ok
      exact ⟨⟨base.scanned,base.callAt,base.resolverAt⟩,rfl⟩

theorem build_planned {p : Plan} (h : p.Scanned) {x : Image} (ok : Image.build p = .ok x) : x.Planned ∧ x.plan = p := by
  unfold Image.build at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  simp only at ok
  split at ok
  · exact settle_planned h ok
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    exact settle_planned h ok

end Image
end SystemLink
