import GotLookup
/-! What `GotTable::add` does with a key: nothing if it has a slot, and otherwise it gets the next one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types
set_option linter.unusedSimpArgs false
namespace GotTables
open bald_got_key (GotEntry GotTarget)

/-- The dense index with another word at a place. -/
def put (a : local.Addresses) (i : Nat) (w : Std.U64) : local.Addresses := match a with
  | .Global v => .Global (v.set (Usize.ofNatCore (min i Std.Usize.max) (by scalar_tac)) w)
  | .ThreadOffsets v => .ThreadOffsets (v.set (Usize.ofNatCore (min i Std.Usize.max) (by scalar_tac)) w)
  | .Local s => .Local {s with values := s.values.set (Usize.ofNatCore (min i Std.Usize.max) (by scalar_tac)) w}

theorem seat_inside {a : local.Addresses} {k : GotEntry} {i : Nat} (h : seat a k = some i) : i < (words a).length := by
  unfold seat at h
  split at h <;> simp only [words] <;> (try split at h) <;> simp_all; omega

theorem words_put {a : local.Addresses} {i : Nat} (h : i < (words a).length) (w : Std.U64) : words (put a i w) = (words a).set i w := by
  have fits : min i Std.Usize.max = i := by
    cases a <;> simp only [words] at h
    all_goals exact Nat.min_eq_left (by have := (by assumption : i < _); scalar_tac)
  cases a <;> simp [put,words,fits]

/-- The places do not change. -/
theorem seat_put (a : local.Addresses) (i : Nat) (w : Std.U64) (k : GotEntry) : seat (put a i w) k = seat a k := by
  cases a <;> rcases k with (_|_)|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp [put,seat]

/-- Two keys have two places. -/
theorem seat_one {a : local.Addresses} {j k : GotEntry} {i : Nat} (x : seat a j = some i) (y : seat a k = some i) : j = k := by
  have same {a b : Std.U32} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h
  have apart {a b : Std.U32} {f : Nat} (h : (a.val+(Usize.size-f)) % Usize.size = (b.val+(Usize.size-f)) % Usize.size) : a = b := by
    have small (x : Std.U32) : x.val < Usize.size := by have := x.hBounds; have : x.val < 2^32 := this; scalar_tac
    have e : a.val ≡ b.val [MOD Usize.size] := Nat.ModEq.add_right_cancel' _ h
    exact same (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (small a),Nat.mod_eq_of_lt (small b)] using e)
  rcases a with v|s|v <;> rcases j with (_|_)|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp [seat] at x <;>
    rcases k with (_|_)|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp [seat] at y
  · rw [same (x.2.trans y.2.symm)]
  · obtain ⟨⟨rfl,_⟩,p⟩ := x
    obtain ⟨⟨rfl,_⟩,q⟩ := y
    rw [apart (p.2.trans q.2.symm)]
  · rw [same (x.2.trans y.2.symm)]

/-- What a mutable borrow of a word gives and takes: the word, and the index with whatever comes back. -/
structure Lent (a : local.Addresses) (k : GotEntry) (o : Option Std.U64) (back : Option Std.U64 → local.Addresses) : Prop where
  word : o = word a k
  same : back o = a
  write : ∀ i w, seat a k = some i → back (some w) = put a i w

private theorem lent (v : alloc.vec.Vec AddressSlot) (i : Std.Usize) : ∃ o back,
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice AddressSlot) v.slice i = ok (o,back) ∧ o = v.val[i.val]? ∧
      back o = v.slice ∧ ∀ w, (⟨back (some w)⟩ : alloc.vec.Vec AddressSlot) = v.set i w := by
  refine ⟨_,_,rfl,rfl,?_,fun w => ?_⟩
  · apply (Slice.eq_iff _ _).2
    rw [Slice.set_opt_val_eq]
    show List.set_opt v.val i.val v.val[i.val]? = v.val
    generalize v.val = l
    generalize i.val = n
    induction l generalizing n with
    | nil => cases n <;> rfl
    | cons x l ih => cases n <;> simp_all [List.set_opt]
  · have : (Slice.set_opt v.slice i (some w)).val = v.val.set i.val w := by
      rw [Slice.set_opt_val_eq]
      show List.set_opt v.val i.val (some w) = _
      generalize v.val = l
      generalize i.val = n
      induction l generalizing n with
      | nil => cases n <;> rfl
      | cons x l ih => cases n <;> simp_all [List.set_opt]
    apply (alloc.vec.Vec.eq_iff _ _).2
    rw [alloc.vec.Vec.set_val_eq]
    exact this

theorem lend_address (a : local.Addresses) (target : GotTarget) :
    ∃ o back, local.Addresses.get_mut a target = ok (o,back) ∧ Lent a (.Addr target) o back := by
  rcases a with v|s|v
  · rcases target with g|⟨file,symbol⟩
    · obtain ⟨o,back,run,is,keep,change⟩ := lent v (UScalar.cast .Usize g)
      refine ⟨o,fun o => .Global ⟨back o⟩,by simp only [local.Addresses.get_mut,alloc.vec.Vec.deref_mut,bald_input_types.GlobalId.index,lift,bind_ok,
        run,uncurry],?_,?_,?_⟩
      · rw [is,wide]; simp only [word,seat,words]; rw [inside]
      · simp only [keep]
      · intro i w h
        have in_ := seat_inside h
        simp only [seat] at h
        split at h <;> simp at h
        subst h
        simp only [change,put]
        congr 2
        apply UScalar.eq_of_val_eq
        rw [wide]
        simp only [words] at in_
        change g.val = min g.val Std.Usize.max
        exact (Nat.min_eq_left (by scalar_tac)).symm
    · exact ⟨_,_,rfl,rfl,rfl,fun _ _ h => by simp [seat] at h⟩
  · rcases target with g|⟨file,symbol⟩
    · refine ⟨none,fun _ => .Local s,by simp [local.Addresses.get_mut,local.Slots.get_mut,local.Slots.index,core.option.Try.branch,
        core.option.FromResidual.from_residual],rfl,rfl,fun _ _ h => by simp [seat] at h⟩
    · by_cases h : file = s.file
      · obtain ⟨o,back,run,is,keep,change⟩ := lent s.values (core.num.Usize.wrapping_sub (UScalar.cast .Usize symbol) s.first)
        refine ⟨o,fun o => .Local {s with values := ⟨back o⟩},by simp [local.Addresses.get_mut,local.Slots.get_mut,local.Slots.index,core.option.Try.branch,
          bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,h,core.bool.Bool.then,local.Slots.index.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once,
          bald_input_types.SymbolId.index,alloc.vec.Vec.deref_mut,lift,run],?_,?_,?_⟩
        · rw [is]; simp only [word,seat,words,h,true_and]; rw [inside]
        · simp only [keep]
        · intro i w e
          have in_ := seat_inside e
          simp only [seat,h,true_and] at e
          split at e <;> simp only [reduceCtorEq,Option.some.injEq] at e
          subst e
          simp only [change,put]
          congr 3
          apply UScalar.eq_of_val_eq
          simp only [words] at in_
          change _ = min _ Std.Usize.max
          exact (Nat.min_eq_left (by scalar_tac)).symm
      · refine ⟨none,fun _ => .Local s,by simp [local.Addresses.get_mut,local.Slots.get_mut,local.Slots.index,core.option.Try.branch,
          bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,h,core.bool.Bool.then,core.option.FromResidual.from_residual],?_,rfl,fun _ _ e => by simp [seat,h] at e⟩
        simp [word,seat,h]
  · exact ⟨_,_,rfl,rfl,rfl,fun _ _ h => by simp [seat] at h⟩

theorem lend_thread (a : local.Addresses) (g : bald_input_types.GlobalId) :
    ∃ o back, local.Addresses.thread_offset_mut a g = ok (o,back) ∧ Lent a (.TpOff (.Global g)) o back := by
  rcases a with v|s|v
  · exact ⟨_,_,rfl,rfl,rfl,fun _ _ h => by simp [seat] at h⟩
  · exact ⟨_,_,rfl,rfl,rfl,fun _ _ h => by simp [seat] at h⟩
  · obtain ⟨o,back,run,is,keep,change⟩ := lent v (UScalar.cast .Usize g)
    refine ⟨o,fun o => .ThreadOffsets ⟨back o⟩,by simp only [local.Addresses.thread_offset_mut,alloc.vec.Vec.deref_mut,bald_input_types.GlobalId.index,lift,bind_ok,
      run,uncurry],?_,?_,?_⟩
    · rw [is,wide]; simp only [word,seat,words]; rw [inside]
    · simp only [keep]
    · intro i w h
      have in_ := seat_inside h
      simp only [seat] at h
      split at h <;> simp at h
      subst h
      simp only [change,put]
      congr 2
      apply UScalar.eq_of_val_eq
      rw [wide]
      simp only [words] at in_
      change g.val = min g.val Std.Usize.max
      exact (Nat.min_eq_left (by scalar_tac)).symm

/-- The bytes of an entry, where a word has `word` bytes. -/
def bytes (word : Nat) : GotEntry → Nat
  | .TlsIndex _ | .TlsLdIndex | .TlsDesc _ | .AuthTlsDesc _ => word*2
  | _ => word

theorem size_exact (k : GotEntry) (word : Std.U64) (room : word.val*2 < 2^64) :
    ∃ n, bald_got_key.GotEntry.size k word = ok n ∧ n.val = bytes word.val k := by
  obtain ⟨n,twice,twice',vn⟩ := Straight.times64 word 2#u64 (by have : (2#u64 : Std.U64).val = 2 := rfl; rw [this]; scalar_tac)
  rcases k with (_|_)|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp only [bald_got_key.GotEntry.size,twice,twice',lift,bytes] <;>
    first | exact ⟨_,rfl,rfl⟩ | exact ⟨_,rfl,vn⟩

/-- How many global names the dense index covers. -/
def span : Option local.Addresses → Option Nat
  | some (.Global slots) => some slots.val.length
  | _ => none

theorem put_span (a : local.Addresses) (i : Nat) (w : Std.U64) : span (some (put a i w)) = span (some a) := by
  cases a <;> simp [span,put]

/-- The parts of the table that a new entry leaves as they are. -/
structure Kept (t u : GotTable) : Prop where
  word : u.word = t.word
  base : u.ppc32_base = t.ppc32_base
  relaxable : u.no_relaxable_addresses = t.no_relaxable_addresses
  addends : u.addends = t.addends
  span : span u.global_addr = span t.global_addr

theorem Kept.rfl (t : GotTable) : Kept t t := ⟨_root_.rfl,_root_.rfl,_root_.rfl,_root_.rfl,_root_.rfl⟩

theorem Kept.trans {t u v : GotTable} (a : Kept t u) (b : Kept u v) : Kept t v :=
  ⟨b.word.trans a.word,b.base.trans a.base,b.relaxable.trans a.relaxable,b.addends.trans a.addends,b.span.trans a.span⟩

/-- One step of a function, and what is left with its result. -/
theorem step {α β : Type} {m : Result α} {f : α → Result β} {Q : β → Prop} (P : α → Prop) (first : ∃ a, m = ok a ∧ P a)
    (rest : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) : ∃ b, (m >>= f) = ok b ∧ Q b := by
  obtain ⟨a,run,p⟩ := first
  obtain ⟨b,run',q⟩ := rest a p
  exact ⟨b,by rw [run]; exact (bind_tc_ok _ _).trans run',q⟩

/-- The borrow of the key's word in the dense index, if there is one. -/
structure Borrowed (t : GotTable) (k : GotEntry) (r : GotEntry × Option Std.U64 × (Option Std.U64 → Option local.Addresses)) : Prop where
  key : r.1 = k
  word : r.2.1 = t.global_addr.bind fun a => word a k
  same : r.2.2 r.2.1 = t.global_addr
  write : ∀ a i w, t.global_addr = some a → seat a k = some i → r.2.2 (some w) = some (put a i w)

private theorem unseated {k : GotEntry} (h : ∀ a, seat a k = none) (t : GotTable) : Borrowed t k (k,none,fun _ => t.global_addr) where
  key := rfl
  word := by cases t.global_addr <;> simp [word,h]
  same := rfl
  write a i w _ x := by simp [h] at x

/-- The new state of the two indexes after a new key. -/
def seated (t : GotTable) (k : GotEntry) (w : Std.U64) : Option local.Addresses × std.collections.hash.map.HashMap GotEntry Std.U64 :=
  match t.global_addr.bind fun a => (seat a k).map (a,·) with
  | some (a,i) => (some (put a i w),t.offsets)
  | none => (t.global_addr,⟨(k,w) :: t.offsets.entries⟩)

theorem seated_span (t : GotTable) (k : GotEntry) (w : Std.U64) : span (seated t k w).1 = span t.global_addr := by
  unfold seated
  cases t.global_addr with
  | none => rfl
  | some a => cases s : seat a k <;> simp [s,put_span]

/-- The number of signed entries, which AArch64 lists a second time. -/
def signs (t : GotTable) : Nat := (t.authenticated.map (·.val.length)).getD 0

/-- What `add` makes of the table. -/
structure Added (t : GotTable) (k : GotEntry) (u : GotTable) : Prop where
  kept : Kept t u
  descriptors : u.tlsdesc_count.val+t.entries.val.length ≤ t.tlsdesc_count.val+u.entries.val.length
  signs : signs u+t.entries.val.length ≤ signs t+u.entries.val.length
  old : found t k ≠ none → u.entries = t.entries ∧ u.size = t.size ∧ u.global_addr = t.global_addr ∧ u.offsets = t.offsets
  new : found t k = none → u.entries.val = t.entries.val ++ [(k,t.size)] ∧ u.size.val = t.size.val+bytes t.word.val k ∧
    (u.global_addr,u.offsets) = seated t k t.size

private theorem borrow (t : GotTable) (k : GotEntry) : ∃ r, (match k with
    | .Addr target => do
      let (o,as_mut_back) ← core.option.Option.as_mut t.global_addr
      let (o1,back1) ← match o with
        | none => let o2 := as_mut_back none; ok (none,fun (_ : Option AddressSlot) => o2)
        | some a => do
          let (indexed1,get_mut_back) ← local.Addresses.get_mut a target
          ok (indexed1,fun o2 => let a := get_mut_back o2; as_mut_back (some a))
      ok (k,o1,back1)
    | .TpOff gt => do
      let (o,back1) ← match gt with
        | .Global g => do
          let (o1,as_mut_back) ← core.option.Option.as_mut t.global_addr
          match o1 with
          | none => let o2 := as_mut_back none; ok (none,fun (_ : Option AddressSlot) => o2)
          | some a => do
            let (indexed1,get_mut_back) ← local.Addresses.thread_offset_mut a g
            ok (indexed1,fun o2 => let a := get_mut_back o2; as_mut_back (some a))
        | .Local _ _ => ok (none,fun (_ : Option AddressSlot) => t.global_addr)
      ok (k,o,back1)
    | _ => ok (k,none,fun (_ : Option AddressSlot) => t.global_addr) : Result (GotEntry × Option Std.U64 × (Option Std.U64 → Option local.Addresses))) = ok r ∧
      Borrowed t k r := by
  rcases k with target|_|(g|_)|_|_|_|_|_|_|_|_|_
  case Addr =>
    cases dense : t.global_addr with
    | none => exact ⟨(_,none,fun _ => none),by simp [core.option.Option.as_mut],⟨rfl,by simp [dense],by simp [dense],fun a _ _ h => by simp [dense] at h⟩⟩
    | some a =>
      obtain ⟨o,back,run,is,keep,change⟩ := lend_address a target
      refine ⟨(_,o,fun o => some (back o)),by simp only [core.option.Option.as_mut,bind_ok,uncurry,run],⟨rfl,by simp [dense,is],by simp [dense,keep],fun b i w h s => ?_⟩⟩
      rw [dense] at h; cases h; simp [change i w s]
  case TpOff.Global =>
    cases dense : t.global_addr with
    | none => exact ⟨(_,none,fun _ => none),by simp [core.option.Option.as_mut],⟨rfl,by simp [dense],by simp [dense],fun a _ _ h => by simp [dense] at h⟩⟩
    | some a =>
      obtain ⟨o,back,run,is,keep,change⟩ := lend_thread a g
      refine ⟨(_,o,fun o => some (back o)),by simp only [core.option.Option.as_mut,bind_ok,uncurry,run],⟨rfl,by simp [dense,is],by simp [dense,keep],fun b i w h s => ?_⟩⟩
      rw [dense] at h; cases h; simp [change i w s]
  all_goals exact ⟨(_,none,fun _ => t.global_addr),by simp,unseated (fun a => by cases a <;> rfl) t⟩

/-- The indexes after `add`, before the entry itself is written. -/
structure Indexed (t : GotTable) (k : GotEntry)
    (r : std.collections.hash.map.HashMap GotEntry Std.U64 × Option local.Addresses × Std.U32 × GotEntry × Bool) : Prop where
  key : r.2.2.2.1 = k
  new : r.2.2.2.2 = decide (found t k = none)
  fresh : found t k = none → (r.2.1,r.1) = seated t k t.size
  old : found t k ≠ none → r.2.1 = t.global_addr ∧ r.1 = t.offsets
  count : r.2.2.1.val ≤ t.tlsdesc_count.val + if found t k = none then 1 else 0

theorem word_none {a : local.Addresses} {k : GotEntry} (h : word a k = none) : seat a k = none := by
  cases e : seat a k with
  | none => rfl
  | some i => simp [word,e,seat_inside e] at h

/-- What `add` needs for a new key. -/
structure Fits (t : GotTable) (k : GotEntry) : Prop where
  bytes : t.size.val+bytes t.word.val k < 2^64
  few : t.entries.val.length < Std.Usize.max
  descriptors : t.tlsdesc_count.val < Std.U32.max
  signed : signs t < Std.Usize.max

theorem add_exact (t : GotTable) (k : GotEntry) (word_ : t.word.val*2 < 2^64) (fits : found t k = none → Fits t k) : ∃ u, GotTable.add t k = ok u ∧ Added t k u := by
  unfold GotTable.add
  refine step (Borrowed t k) ?_ ?_
  · obtain ⟨r,run,is⟩ := borrow t k
    refine ⟨r,?_,is⟩
    rw [← run]
    rcases k with _|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> rfl
  rintro ⟨k',o,back⟩ ⟨key,is,same,write⟩
  simp only at key is same write
  subst key
  refine step (Indexed t k') ?_ ?_
  · cases o with
    | none =>
      have absent : (t.global_addr.bind fun a => (seat a k').bind ((words a)[·]?)) = none := is.symm
      have look : found t k' = (t.offsets.entries.find? fun e => decide (k' = e.1)).map (·.2) := by unfold found; rw [absent]
      have fresh (w) : seated t k' w = (t.global_addr,⟨(k',w) :: t.offsets.entries⟩) := by
        unfold seated
        cases dense : t.global_addr with
        | none => rfl
        | some a =>
          rw [dense] at is
          simp [word_none (a := a) (k := k') is.symm]
      cases at_ : t.offsets.entries.findIdx? (fun e => decide (k' = e.1)) with
      | none =>
        have no : found t k' = none := by rw [look]; simpa using at_
        have descriptors := (fits no).descriptors
        obtain ⟨more,plus,plus',one⟩ := Straight.plus32 t.tlsdesc_count 1#u32 (by have : (1#u32 : Std.U32).val = 1 := rfl; rw [this]; omega)
        have conclude {m} (x : ∃ c : Std.U32, m = ok (⟨(k',t.size) :: t.offsets.entries⟩,back none,c,k',true) ∧ c.val ≤ t.tlsdesc_count.val+1) : ∃ a, m = ok a ∧ Indexed t k' a := by
          obtain ⟨c,e,small⟩ := x
          exact ⟨_,e,⟨rfl,by simp [no],fun _ => by rw [fresh]; simp [same],fun h => absurd no h,by simpa [no] using small⟩⟩
        apply conclude
        simp only [std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec bald_got_key.GotEntry.Insts.CoreCmpEq k' _ (key_eq k'),at_,bind_ok,
          std.collections.hash.map.VacantEntry.insert,std.collections.hash.map.Entry.entries]
        rcases k' with (_|_)|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp only [bind_ok,plus,plus',lift,ite_true,Bool.false_eq_true,ite_false] <;>
          first | (refine ⟨t.tlsdesc_count,?_,Nat.le_succ _⟩; simp; done) | (refine ⟨more,?_,Nat.le_of_eq one⟩; simp)
      | some n =>
        have yes : found t k' ≠ none := by
          rw [look]; intro h
          have : t.offsets.entries.findIdx? (fun e => decide (k' = e.1)) = none := by simpa using h
          rw [this] at at_; cases at_
        simp only [std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec bald_got_key.GotEntry.Insts.CoreCmpEq k' _ (key_eq k'),at_,bind_ok,
          std.collections.hash.map.Entry.entries]
        exact ⟨(t.offsets,back none,t.tlsdesc_count,k',false),by simp,⟨rfl,by simp [yes],fun h => absurd h yes,fun _ => ⟨same,rfl⟩,Nat.le_add_right _ _⟩⟩
    | some w =>
      have here : (t.global_addr.bind fun a => (seat a k').bind ((words a)[·]?)) = some w := is.symm
      have look : found t k' = if w = vacant then none else some w := by unfold found; rw [here]
      cases dense : t.global_addr with
      | none => rw [dense] at is; cases is
      | some a =>
        cases at_ : seat a k' with
        | none => rw [dense] at is; simp [word,at_] at is
        | some i =>
          by_cases e : w = vacant
          · have no : found t k' = none := by rw [look,ite_eq_left e]
            refine ⟨(t.offsets,back (some t.size),t.tlsdesc_count,k',true),?_,⟨rfl,by simp [no],fun _ => ?_,fun h => absurd no h,Nat.le_add_right _ _⟩⟩
            · simp only [AddressSlot.occupied,AddressSlot.EMPTY,bind_ok]
              simp [e,vacant]
            · simp [seated,dense,at_,write a i t.size dense at_]
          · have yes : found t k' ≠ none := by rw [look,ite_eq_right e]; simp
            refine ⟨(t.offsets,back (some w),t.tlsdesc_count,k',false),?_,⟨rfl,by simp [yes],fun h => absurd h yes,fun _ => ⟨same,rfl⟩,Nat.le_add_right _ _⟩⟩
            simp only [AddressSlot.occupied,AddressSlot.EMPTY,bind_ok]
            have e' : ¬ w = core.num.U64.MAX := e
            simp [e']
  · rintro ⟨hm,g,i,k,ins⟩ ⟨key,new,fresh,old,count⟩
    simp only at key new fresh old count
    subst key
    by_cases no : found t k = none
    · have : ins = true := by simp [new,no]
      subst this
      obtain ⟨room,few,_,signed⟩ := fits no
      obtain ⟨n,sized,vn⟩ := size_exact k t.word word_
      obtain ⟨total,sum,sum',vt⟩ := Straight.plus64 t.size n (by rw [vn]; scalar_tac)
      obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec t.entries (k,t.size) few)
      have sign (e : bald_got_key.AuthEntry) : ∃ x : Option (alloc.vec.Vec (bald_got_key.AuthEntry × Std.U64)), (do
          let (v1,back) ← core.option.Option.get_or_insert_with (P.Insts.CoreOpsFunctionFnOnceTupleBox
            (alloc.vec.Vec.Insts.CoreDefaultDefault (bald_got_key.AuthEntry × Std.U64))) t.authenticated
            (Box.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault (bald_got_key.AuthEntry × Std.U64)))
          let v2 ← alloc.vec.Vec.push v1 (e,t.size)
          ok (back v2)) = ok x ∧ signs {t with authenticated := x} ≤ signs t+1 := by
        cases have_ : t.authenticated with
        | none =>
          obtain ⟨w,push',pushed⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new _) (e,t.size) (by simp; scalar_tac))
          refine ⟨some w,?_,by simp [signs,pushed]⟩
          simp [core.option.Option.get_or_insert_with,Box.Insts.CoreDefaultDefault.default,P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,
            alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,push']
        | some v1 =>
          obtain ⟨w,push',pushed⟩ := Straight.result (alloc.vec.Vec.push_spec v1 (e,t.size) (by simpa [signs,have_] using signed))
          exact ⟨some w,by simp [core.option.Option.get_or_insert_with,push'],by simp [signs,pushed,have_]⟩
      simp only [uncurry,ite_true,push,bind_ok]
      refine step (fun x => signs {t with authenticated := x} ≤ signs t+1) ?_ fun x few => ?_
      rotate_left
      · refine ⟨{t with offsets := hm,global_addr := g,entries := v,size := total,tlsdesc_count := i,authenticated := x},by
          simp only [sized,bind_ok,sum,sum',lift],⟨⟨rfl,rfl,rfl,rfl,by rw [← seated_span t k t.size,← fresh no]⟩,by
          simp only [vv,List.length_append,List.length_singleton]; simp only [no,ite_true] at count; omega,by
          simp only [vv,List.length_append,List.length_singleton]; simp only [signs] at few ⊢; omega,fun h => absurd no h,fun _ => ⟨vv,?_,fresh no⟩⟩⟩
        rw [← vn]; exact vt
      rcases k with (_|_)|_|(_|_)|_|_|_|_|_|_|_|_|_
      case AuthAddr => exact sign _
      case AuthTlsDesc => exact sign _
      all_goals exact ⟨_,rfl,Nat.le_succ _⟩
    · have : ins = false := by simp [new,no]
      subst this
      simp only [uncurry,Bool.false_eq_true,ite_false]
      exact ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,by rw [(old no).1]⟩,by simpa [no] using count,Nat.le_refl _,fun h => ⟨rfl,rfl,(old h).1,(old h).2⟩,fun h => absurd h no⟩⟩

/-- After a new key, a lookup finds it at the old end of the table, and all others where they were. -/
theorem found_new {t u : GotTable} {k : GotEntry} {w : Std.U64} (h : (u.global_addr,u.offsets) = seated t k w) (some_ : w ≠ vacant) (j : GotEntry) :
    found u j = if j = k then some w else found t j := by
  obtain ⟨g,o⟩ := Prod.mk.injEq .. ▸ (h.trans (Prod.eta _).symm)
  unfold found
  rw [g,o]
  unfold seated
  cases dense : t.global_addr with
  | none =>
    simp only [Option.bind_none,List.find?_cons]
    by_cases e : j = k <;> simp [e]
  | some a =>
    cases at_ : seat a k with
    | none =>
      simp only [Option.bind_some,at_,Option.map_none,Option.bind_some]
      by_cases e : j = k
      · subst e; simp [at_]
      · simp only [e,ite_false,List.find?_cons,decide_false]
    | some i =>
      have inside_ := seat_inside at_
      simp only [Option.bind_some,at_,Option.map_some,seat_put,words_put inside_]
      by_cases e : j = k
      · subst e; simp [at_,inside_,some_]
      · simp only [e,ite_false]
        cases other : seat a j with
        | none => rfl
        | some n =>
          have ne : i ≠ n := fun x => e (seat_one other (x ▸ at_))
          simp only [Option.bind_some,List.getElem?_set_ne ne]

#print axioms add_exact
end GotTables
