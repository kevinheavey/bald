import MachoNameChoice

/-! Each definition is offered by a thread of its own, one thread after another. `a.o` has a strong `_main` (0) and a weak `_t` (1), `b.o` a strong `_t` and the number `_n` (2), and `c.o` a second strong `_main`. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
namespace MachoNameChoiceExample
open MachoNameChoice

/-- The table, and what this thread stored. -/
abbrev Table_ := (Nat → Std.U64) × (Nat → Nat → Prop)
/-- The bits, and those that this thread was the first to set. -/
abbrev Bits := (Nat → Std.U8) × (Nat → Nat → Prop)

def store (w : Table_) (n : Nat) (x : Std.U64) : Table_ := (Function.update w.1 n (if x < w.1 n then x else w.1 n),fun m y => w.2 m y ∨ m = n ∧ y = x.val)
def mark (w : Bits) (n : Nat) (x : Std.U8) : Bits := (Function.update w.1 n (w.1 n ||| x),fun m b => w.2 m b ∨ m = n ∧ x.val.testBit b = true ∧ (w.1 n).val.testBit b = false)

def least_ : choose.Least Table_ where
  load w n := ok (w.1 n.val,w)
  lower w n x := ok (store w n.val x)

def kinds_ : choose.Kinds Bits where
  load w n := ok (w.1 n.val,w)
  set w n x := ok (w.1 n.val,mark w n.val x)

abbrev now (w : Table_) (n : Nat) : Nat := (w.1 n).val
abbrev gave (w : Table_) : Nat → Nat → Prop := w.2
abbrev on (w : Bits) (n b : Nat) : Prop := (w.1 n).val.testBit b = true

theorem store_now (w : Table_) (n m : Nat) (x : Std.U64) : now (store w n x) m = if m = n then min x.val (now w n) else now w m := by
  by_cases c : m = n
  · subst c
    simp only [now,store,Function.update_self,ite_true]
    split
    · rename_i h; have : x.val < (w.1 m).val := h; omega
    · rename_i h; have : ¬ x.val < (w.1 m).val := h; omega
  · simp [now,store,c]

theorem mark_on (w : Bits) (n m b : Nat) (x : Std.U8) : on (mark w n x) m b ↔ on w m b ∨ m = n ∧ x.val.testBit b = true := by
  by_cases c : m = n
  · subst c; simp [on,mark,UScalar.val_or]
  · simp [on,mark,c]

theorem lowers : Lowers least_ 3 now gave where
  load w n _ := ⟨_,_,rfl,fun _ => Nat.le_refl _,Nat.le_refl _,rfl⟩
  lower w n x _ := ⟨_,rfl,fun m => by rw [store_now]; split <;> [(subst m; omega);exact Nat.le_refl _],by rw [store_now]; simp,fun _ _ => Iff.rfl⟩

/-- For a table in which each thread won only bits that are set. -/
def Good (w : Bits) : Prop := ∀ m b, w.2 m b → on w m b

abbrev Kept := { w : Bits // Good w }

theorem mark_good {w : Bits} (h : Good w) (n : Nat) (x : Std.U8) : Good (mark w n x) := fun m b g => by
  rw [mark_on]
  rcases g with g | ⟨a,g,_⟩
  · exact .inl (h m b g)
  · exact .inr ⟨a,g⟩

def bits : choose.Kinds Kept where
  load w n := ok (w.1.1 n.val,w)
  set w n x := ok (w.1.1 n.val,⟨mark w.1 n.val x,mark_good w.2 _ _⟩)

theorem sets : Sets bits 3 (fun w => on w.1) (fun w => w.1.2) where
  owned w := w.2
  load _ _ _ := ⟨_,_,rfl,fun _ _ h => h,fun _ h => h,rfl⟩
  set _ _ _ _ := ⟨_,_,rfl,fun _ _ h => (mark_on ..).mpr (.inl h),fun _ h => (mark_on ..).mpr (.inr ⟨rfl,h⟩),fun _ h => h,fun _ _ => Iff.rfl⟩

/-- `least` lowers a number or leaves it. -/
theorem least_same (w : Table_) (n : Std.Usize) (x : Std.U64) : ∃ w', choose.least least_ w n x = ok w' ∧ ∀ m, now w' m = now w m ∨ gave w' m (now w' m) := by
  by_cases l : x < w.1 n.val
  · refine ⟨store w n.val x,by simp only [choose.least,least_,bind_ok,uncurry,l,ite_true],fun m => ?_⟩
    rw [store_now]
    have l : x.val < now w n.val := l
    split
    · subst m; right; right; exact ⟨rfl,by omega⟩
    · exact .inl rfl
  · exact ⟨w,by simp only [choose.least,least_,bind_ok,uncurry,l,ite_false],fun _ => .inl rfl⟩

/-- So `offer` leaves only numbers that were there or that it stored, and wins the bits that it is the first to set. -/
theorem offer_same (f c : Table_) (k : Kept) (none_ : ∀ m b, ¬ k.1.2 m b) (n : Std.Usize) (kind : Std.U8) (x : Std.U64) {rep : Bool} {f' c' : Table_} {k' : Kept}
    (run : choose.offer least_ bits (f,c) k n kind x = ok (rep,f',c',k')) : (∀ m, now f' m = now f m ∨ gave f' m (now f' m)) ∧ (∀ m, now c' m = now c m ∨ gave c' m (now c' m)) ∧
      ∀ m b, (on k'.1 m b → on k.1 m b ∨ k'.1.2 m b) ∧ (k'.1.2 m b → ¬ on k.1 m b) := by
  have marked (y : Std.U8) (m b : Nat) : (on (mark k.1 n.val y) m b → on k.1 m b ∨ (mark k.1 n.val y).2 m b) ∧ ((mark k.1 n.val y).2 m b → ¬ on k.1 m b) := by
    rw [mark_on]
    constructor
    · rintro (h | ⟨rfl,h⟩)
      · exact .inl h
      · by_cases o : on k.1 n.val b
        · exact .inl o
        · exact .inr (.inr ⟨rfl,h,by simpa [on] using o⟩)
    · rintro (h | ⟨rfl,_,h⟩)
      · exact absurd h (none_ m b)
      · simp [on,h]
  obtain ⟨f1,run1,h1⟩ := least_same f n x
  obtain ⟨l,later_,_⟩ := later
  by_cases s : kind = choose.STRONG
  · obtain ⟨c1,run2,h2⟩ := least_same c n x
    simp only [choose.offer,run1,run2,s,ite_true,bits,lift,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨_,rfl,rfl,rfl⟩ := run
    exact ⟨h1,h2,marked _⟩
  · obtain ⟨c1,run2,h2⟩ := least_same c n (x ||| l)
    simp only [choose.offer,run1,run2,s,ite_false,later_,bits,lift,bind_ok,uncurry] at run
    split at run <;> obtain ⟨_,rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using Result.ok_injective run)
    · exact ⟨h1,h2,marked _⟩
    · exact ⟨h1,h2,fun m b => ⟨.inl,fun h => absurd h (none_ m b)⟩⟩

abbrev Offer_ := Call now gave (fun w : Kept => on w.1) (fun w => w.1.2)

/-- The states after some calls. -/
structure After (calls : List Offer_) (f c : Nat → Std.U64) (k : Nat → Std.U8) : Prop where
  low : ∀ x ∈ calls, (∀ m, (f m).val ≤ now x.first' m) ∧ ∀ m, (c m).val ≤ now x.chosen' m
  first : ∀ n, (f n).val = 2^64-1 ∨ ∃ x ∈ calls, gave x.first' n (f n).val ∧ ¬ gave x.first n (f n).val
  chosen : ∀ n, (c n).val = 2^64-1 ∨ ∃ x ∈ calls, gave x.chosen' n (c n).val ∧ ¬ gave x.chosen n (c n).val
  someone : ∀ n b, (k n).val.testBit b = true → ∃ x ∈ calls, x.kinds'.1.2 n b ∧ ¬ x.kinds.1.2 n b
  grows : ∀ x ∈ calls, ∀ n b, on x.kinds'.1 n b → (k n).val.testBit b = true
  won : ∀ x ∈ calls, ∀ n b, x.kinds'.1.2 n b → on x.kinds'.1 n b
  once : ∀ x ∈ calls, ∀ y ∈ calls, ∀ n b, x.kinds'.1.2 n b → y.kinds'.1.2 n b → x = y

/-- One thread after another. -/
theorem offers (ds : List Def) (fine : ∀ d ∈ ds, d.object+1 < 2^31 ∧ d.symbol < 2^32 ∧ d.named < 3 ∧ d.kind < 2^8) : ∃ calls f c k, calls.map (·.d) = ds ∧ After calls f c k := by
  induction ds using List.reverseRecOn with
  | nil => exact ⟨[],fun _ => core.num.U64.MAX,fun _ => core.num.U64.MAX,fun _ => 0#u8,rfl,⟨by simp,fun _ => .inl rfl,fun _ => .inl rfl,by simp,by simp,by simp,by simp⟩⟩
  | append_singleton ds d ih =>
    obtain ⟨calls,f,c,k,are,h⟩ := ih fun d hd => fine d (List.mem_append_left _ hd)
    obtain ⟨ho,hs,hn,hk⟩ := fine d (by simp)
    have small : d.place < 2^63 := by unfold Def.place; omega
    let n : Std.Usize := Std.Usize.ofNat d.named (by scalar_tac)
    let kind : Std.U8 := Std.U8.ofNat d.kind (by scalar_tac)
    let x : Std.U64 := Std.U64.ofNat d.place (by scalar_tac)
    have nv : n.val = d.named := by simp [n]
    have kv : kind.val = d.kind := by simp [kind]
    have xv : x.val = d.place := by simp [x]
    let k0 : Kept := ⟨(k,fun _ _ => False),fun _ _ h => h.elim⟩
    obtain ⟨rep,f',c',k',run,offered⟩ := offer_is lowers sets (f,fun _ _ => False) (c,fun _ _ => False) k0 (nm := n) (by rw [nv]; exact hn) kind x (by rw [xv]; exact small)
    obtain ⟨sf,sc,sk⟩ := offer_same _ _ k0 (fun _ _ h => h) n kind x run
    rw [nv,kv,xv] at offered
    let call : Offer_ := ⟨d,_,f',_,c',k0,k',rep,offered⟩
    refine ⟨calls ++ [call],f'.1,c'.1,k'.1.1,by simp [are,call],⟨fun y hy => ?_,fun m => ?_,fun m => ?_,fun m b hb => ?_,fun y hy m b hb => ?_,fun y hy m b => ?_,fun y hy z hz m b a b' => ?_⟩⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact ⟨fun m => (offered.least.less m).trans ((h.low y hy).1 m),fun m => (offered.best.less m).trans ((h.low y hy).2 m)⟩
      · obtain rfl := List.mem_singleton.mp hy; exact ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩
    · rcases sf m with e | e
      · change (f'.1 m).val = (f m).val at e
        rw [e]; exact (h.first m).imp id fun ⟨y,hy,r⟩ => ⟨y,List.mem_append_left _ hy,r⟩
      · exact .inr ⟨call,by simp,e,fun h => h⟩
    · rcases sc m with e | e
      · change (c'.1 m).val = (c m).val at e
        rw [e]; exact (h.chosen m).imp id fun ⟨y,hy,r⟩ => ⟨y,List.mem_append_left _ hy,r⟩
      · exact .inr ⟨call,by simp,e,fun h => h⟩
    · rcases (sk m b).1 hb with e | e
      · obtain ⟨y,hy,r⟩ := h.someone m b e; exact ⟨y,List.mem_append_left _ hy,r⟩
      · exact ⟨call,by simp,e,fun h => h⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact offered.grows m b (h.grows y hy m b hb)
      · obtain rfl := List.mem_singleton.mp hy; exact hb
    · exact y.kinds'.2 m b
    · have old : ∀ y ∈ calls, y.kinds'.1.2 m b → ¬ k'.1.2 m b := fun y hy w w' => (sk m b).2 w' (h.grows y hy m b (h.won y hy m b w))
      rcases List.mem_append.mp hy with hy | hy <;> rcases List.mem_append.mp hz with hz | hz
      · exact h.once y hy z hz m b a b'
      · obtain rfl := List.mem_singleton.mp hz; exact absurd b' (old y hy a)
      · obtain rfl := List.mem_singleton.mp hy; exact absurd a (old z hz b')
      · rw [List.mem_singleton.mp hy,List.mem_singleton.mp hz]

/-- `STRONG` is 1, and a weak definition that other images see 6. -/
def definitions : List Def := [⟨0,0,0,1⟩,⟨0,1,1,6⟩,⟨1,0,1,1⟩,⟨1,1,2,1⟩,⟨2,0,0,1⟩]

theorem joined : ∃ (calls : List Offer_) (first chosen : Nat → Nat), calls.map (·.d) = definitions ∧ Joined calls first chosen := by
  obtain ⟨calls,f,c,k,are,h⟩ := offers definitions (by decide)
  exact ⟨calls,fun n => (f n).val,fun n => (c n).val,are,h.low,h.first,h.chosen,fun x hx n b o => h.someone n b (h.grows x hx n b o),fun x hx y hy n b a _ b' _ => h.once x hx y hy n b a b'⟩

theorem rows : Rows definitions := ⟨by decide,by decide⟩

/-- `_t` first comes as the weak definition of `a.o`. -/
theorem least_t {f : Def → Nat} {t : Nat → Nat} (h : Least definitions f t) (small : ∀ d ∈ definitions, f d < 2^64-1) : ∃ b ∈ [(⟨0,1,1,6⟩ : Def),⟨1,0,1,1⟩], t 1 = f b ∧ f b ≤ f ⟨0,1,1,6⟩ ∧ f b ≤ f ⟨1,0,1,1⟩ := by
  obtain ⟨b,hb,bn,is,least⟩ := h.there small (d := ⟨0,1,1,6⟩) (by decide)
  refine ⟨b,?_,is,least _ (by decide) rfl,least _ (by decide) rfl⟩
  clear is least; revert bn; revert b; decide

/-- The number that `choice` gets. -/
def word (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

theorem word_val {n : Nat} (lt : n < 2^64) : (word n).val = n := (BitVec.toNat_ofNat n 64).trans (Nat.mod_eq_of_lt lt)

theorem word_is {u : Std.U64} {n : Nat} (h : u.val = n) : u = word n := UScalar.eq_of_val_eq (h.trans (word_val (h ▸ (by scalar_tac))).symm)

def entry (first chosen : Nat → Nat) (d : Def) : List (Nat × Nat × Nat) :=
  match (choose.choice (word (first d.named)) (word (chosen d.named)) (word d.place)).match with | .ok (some (o,s)) => [(d.named,o.val,s.val)] | _ => []

/-- `_main` is repeated, and the only entry of `_t` is the strong definition of `b.o`, although the weak one comes first. -/
theorem entered : ∃ (calls : List Offer_) (first chosen : Nat → Nat), calls.map (·.d) = definitions ∧ first 1 = 1 ∧ chosen 1 = 2^32 ∧ (∃ c ∈ calls, c.repeated = true) ∧
    ∀ o s, (1,o,s) ∈ definitions.flatMap (entry first chosen) ↔ o = 1 ∧ s = 0 := by
  obtain ⟨calls,first,chosen,are,j⟩ := joined
  have hf := firsts_are j
  have hc := chosen_are j
  rw [are] at hf hc
  refine ⟨calls,first,chosen,are,?_,?_,?_,?_⟩
  · obtain ⟨b,hb,is,l1,l2⟩ := least_t hf (by decide)
    rw [is]; revert l1 l2; clear is; revert b; decide
  · obtain ⟨b,hb,is,l1,l2⟩ := least_t hc (by decide)
    rw [is]; revert l1 l2; clear is; revert b; decide
  · refine (repeated_is j fun c hc => ?_).mpr ?_
    · have : c.d ∈ definitions := are ▸ List.mem_map_of_mem hc
      revert this; generalize c.d = d; revert d; decide
    · have a : (calls.map (·.d))[0]? = some ⟨0,0,0,1⟩ := by rw [are]; rfl
      have b : (calls.map (·.d))[4]? = some ⟨2,0,0,1⟩ := by rw [are]; rfl
      rw [List.getElem?_map] at a b
      obtain ⟨x,hx,xd⟩ := Option.map_eq_some_iff.mp a
      obtain ⟨y,hy,yd⟩ := Option.map_eq_some_iff.mp b
      exact ⟨x,List.mem_of_getElem? hx,y,List.mem_of_getElem? hy,fun e => (by rw [e,yd] at xd; cases xd),by rw [xd,yd],by rw [xd],by rw [yd]⟩
  · have made (n o s : Nat) : (n,o,s) ∈ definitions.flatMap (entry first chosen) ↔ ∃ d ∈ definitions, d.named = n ∧ ∃ (f c p : Std.U64) (o' s' : Std.Usize), f.val = first d.named ∧ c.val = chosen d.named ∧
        p.val = d.place ∧ choose.choice f c p = ok (some (o',s')) ∧ o'.val = o ∧ s'.val = s := by
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨d,hd,h⟩
        have big := place_lt rows hd
        have f_ : first d.named < 2^64 := by have := hf.1 d hd; omega
        have c_ : chosen d.named < 2^64 := by have := hc.1 d hd; have := key_lt rows hd; omega
        obtain ⟨y,run⟩ : ∃ y, choose.choice (word (first d.named)) (word (chosen d.named)) (word d.place) = ok y := by
          obtain ⟨yes,no⟩ := choice_is rows hf hc hd (word_val f_) (word_val c_) (word_val (by omega))
          by_cases l : ∀ e ∈ definitions, e.named = d.named → d.place ≤ e.place
          · obtain ⟨_,_,run,_⟩ := yes l; exact ⟨_,run⟩
          · push Not at l; exact ⟨_,no l⟩
        unfold entry at h
        rw [run,Result.match.ok] at h
        cases y with
        | none => cases h
        | some y =>
          simp only [List.mem_singleton,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact ⟨d,hd,rfl,_,_,_,y.1,y.2,word_val f_,word_val c_,word_val (by omega),run,rfl,rfl⟩
      · rintro ⟨d,hd,rfl,f,c,p,o',s',hf',hc',hp',run,rfl,rfl⟩
        refine ⟨d,hd,?_⟩
        unfold entry
        rw [← word_is hf',← word_is hc',← word_is hp',run]
        simp
    obtain ⟨b,hb,bn,least,only_⟩ := (entries_are rows hf hc made 1).1 ⟨⟨0,1,1,6⟩,by decide,rfl⟩
    have : b = ⟨1,0,1,1⟩ := by revert bn; have := least ⟨1,0,1,1⟩ (by decide) rfl; revert this; clear least only_; revert b; decide
    subst this; exact only_

#print axioms joined
#print axioms entered
end MachoNameChoiceExample
