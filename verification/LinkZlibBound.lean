import LinkZlib

/-! No zlib stream expands to more than 1032 times its size. Two bits give a match of at most 258 bytes. -/
namespace LinkZlib
open LinkObjects Relr.Elf

/-- The bits read before this state. -/
def used (s : Bits) : Nat := 8*s.pos - s.count.toNat

structure Good (b : ByteArray) (s : Bits) : Prop where
  inside : s.pos ≤ b.size
  held : s.count.toNat ≤ 8*s.pos
  few : s.count.toNat ≤ 40

/-- A step that starts with `n` bytes and pays 129 bytes for each bit that it reads. `w` is what it leaves. -/
def Within {α : Type} (b : ByteArray) (n : Nat) (m : Read α) (w : α → Nat) : Prop :=
  ∀ s v s', Good b s → m s = .ok (v,s') → Good b s' ∧ w v + 129*used s ≤ n + 129*used s'

variable {α β : Type} {b : ByteArray} {n : Nat}

theorem Within.bind {m : Read α} {f : α → Read β} {w : α → Nat} {u : β → Nat} (first : Within b n m w)
    (rest : ∀ v, Within b (w v) (f v) u) : Within b n (m >>= f) u := by
  intro s v s' good run
  change (m s >>= fun p => f p.1 p.2) = _ at run
  cases step : m s with
  | error e => rw [step] at run; cases run
  | ok p =>
    obtain ⟨a,t⟩ := p
    rw [step] at run
    obtain ⟨mid,one⟩ := first _ _ _ good step
    obtain ⟨last,two⟩ := rest a _ _ _ mid run
    exact ⟨last,by omega⟩

theorem Within.pure {v : α} {w : α → Nat} (h : w v ≤ n) : Within b n (pure v) w := by
  intro s v' s' good run
  cases run
  exact ⟨good,by omega⟩

theorem Within.throw {e : String} {w : α → Nat} : Within b n (throw e) w := by
  intro s v' s' good run
  cases run

theorem Within.fails {e : String} {f : α → Read β} {w : β → Nat} : Within b n ((MonadExcept.throw e : Read α) >>= f) w := by
  intro s v s' good run
  cases run

theorem Within.lift {m : ResultOf α} {w : α → Nat} (h : ∀ v, m = .ok v → w v ≤ n) : Within b n (liftM m : Read α) w := by
  intro s v s' good run
  change (m >>= fun a => Except.ok (a,s)) = _ at run
  cases m with
  | error e => cases run
  | ok a => cases run; exact ⟨good,by have := h _ rfl; omega⟩

theorem Within.less {m : Read α} {w u : α → Nat} (h : Within b n m w) (le : ∀ v, u v ≤ w v) : Within b n m u := by
  intro s v s' good run
  obtain ⟨good',cost⟩ := h _ _ _ good run
  exact ⟨good',by have := le v; omega⟩

/-- The end of one round. -/
def after (w : β → Nat) : ForInStep β → Nat
  | .yield v => w v
  | .done v => w v

theorem Within.list {l : List α} {init : β} {f : α → β → Read (ForInStep β)} {w : β → Nat}
    (h : ∀ a v, Within b (w v) (f a v) (after w)) : Within b (w init) (forIn l init f) w := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil]; exact .pure (Nat.le_refl _)
  | cons a l ih =>
    rw [List.forIn_cons]
    refine .bind (h a init) fun r => ?_
    cases r with
    | done v => exact .pure (Nat.le_refl _)
    | yield v => exact ih

theorem Within.range {r : Std.Legacy.Range} {init : β} {f : Nat → β → Read (ForInStep β)} {w : β → Nat}
    (h : ∀ a v, Within b (w v) (f a v) (after w)) : Within b (w init) (forIn r init f) w := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact .list h

/-- One round of the loop that reads whole bytes until there are `k` bits. -/
def refill (b : ByteArray) (k : UInt64) (_ : Nat) (s : Bits) : Read (ForInStep Bits) :=
  if s.count < k then
    if h : s.pos < b.size then
      pure (.yield { pos := s.pos + 1, hold := s.hold ||| b[s.pos].toUInt64 <<< s.count, count := s.count + 8 })
    else do
      throw "truncated DEFLATE data"
      pure (.yield s)
  else pure (.yield s)

theorem refilled {k : UInt64} (small : k.toNat ≤ 16) (l : List Nat) {s t : Bits} {x y} (good : Good b s)
    (run : forIn l s (refill b k) x = .ok (t,y)) :
    y = x ∧ Good b t ∧ used t = used s ∧ s.count.toNat ≤ t.count.toNat ∧ (k.toNat ≤ t.count.toNat ∨ s.count.toNat + 8*l.length ≤ t.count.toNat) := by
  induction l generalizing s with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨rfl,good,rfl,Nat.le_refl _,.inr (by simp)⟩
  | cons a l ih =>
    rw [List.forIn_cons] at run
    unfold refill at run
    by_cases less : s.count < k
    · rw [ite_eq_left less] at run
      by_cases more : s.pos < b.size
      · rw [dite_eq_left more] at run
        have less := UInt64.lt_iff_toNat_lt.mp less
        have sum : (s.count + 8).toNat = s.count.toNat + 8 := by
          rw [UInt64.toNat_add]
          exact Nat.mod_eq_of_lt (by simp; omega)
        obtain ⟨inside,held,few⟩ := good
        obtain ⟨same_,good,all,grow,enough⟩ := ih (s := ⟨s.pos+1,_,s.count+8⟩) ⟨more,by dsimp only; omega,by dsimp only; omega⟩ run
        dsimp only at grow
        refine ⟨same_,good,?_,by omega,?_⟩
        · rw [all]
          unfold used
          dsimp only
          omega
        · dsimp only at enough
          rw [List.length_cons]
          omega
      · rw [dite_eq_right more] at run
        cases run
    · rw [ite_eq_right less] at run
      obtain ⟨same_,good,all,grow,_⟩ := ih good run
      have enough : k.toNat ≤ s.count.toNat := by simpa [UInt64.lt_iff_toNat_lt] using less
      exact ⟨same_,good,all,grow,.inl (by omega)⟩

theorem bits_within {k : UInt64} (small : k.toNat ≤ 16) :
    Within b n (bits b k) fun _ => n + 129*k.toNat := by
  intro s _ s' good run
  unfold bits at run
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at run
  have finish {t : Bits} (good : Good b t) (all : used t = used s) (enough : k.toNat ≤ t.count.toNat)
      (e : (⟨t.pos,t.hold >>> k,t.count-k⟩ : Bits) = s') : Good b s' ∧ n + 129*k.toNat + 129*used s ≤ n + 129*used s' := by
    subst e
    have sub : (t.count - k).toNat = t.count.toNat - k.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough)
    obtain ⟨inside,held,few⟩ := good
    refine ⟨⟨inside,by dsimp only; omega,by dsimp only; omega⟩,?_⟩
    unfold used at *
    dsimp only
    omega
  change (if s.count < k then _ else _ : Read UInt64) s = _ at run
  by_cases less : s.count < k
  · rw [ite_eq_left less] at run
    change (forIn _ s (refill b k) s >>= _) = _ at run
    cases loop_ : forIn (List.range' 0 ((3 - 0 + 1 - 1) / 1)) s (refill b k) s with
    | error e => rw [loop_] at run; cases run
    | ok p =>
      obtain ⟨t,y⟩ := p
      rw [loop_] at run
      obtain ⟨rfl,good',all,_,enough⟩ := refilled small _ good loop_
      cases run
      refine finish good' all ?_ rfl
      simp at enough
      omega
  · rw [ite_eq_right less] at run
    cases run
    exact finish good rfl (by simpa [UInt64.lt_iff_toNat_lt] using less) rfl

theorem Within.either {c : Prop} [Decidable c] {x y : Read α} {w : α → Nat} (yes : c → Within b n x w) (no : ¬c → Within b n y w) :
    Within b n (if c then x else y) w := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem bit_within : Within b n (bits b 1) fun _ => n + 129 := bits_within (k := 1) (by decide)

/-- The number has as many bits as were asked for. -/
theorem bits_small {k : UInt64} (small : k.toNat ≤ 16) {s v s'} (run : bits b k s = .ok (v,s')) : v.toNat < 2^k.toNat := by
  have mask (x : UInt64) : (x &&& ((1 <<< k)-1)).toNat < 2^k.toNat := by
    have pow : 2^k.toNat ≤ 2^16 := Nat.pow_le_pow_right (by omega) small
    have pos : 0 < 2^k.toNat := Nat.two_pow_pos _
    have one : (1 <<< k : UInt64).toNat = 2^k.toNat := by
      rw [UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt (a := k.toNat) (by omega),UInt64.toNat_one,Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_and,UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [one]; simp; omega)),one]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp; omega)
  unfold bits at run
  change (if s.count < k then _ else _ : Read UInt64) s = _ at run
  by_cases less : s.count < k
  · rw [ite_eq_left less] at run
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at run
    change (forIn _ s (refill b k) s >>= _) = _ at run
    cases loop_ : forIn (List.range' 0 ((3 - 0 + 1 - 1) / 1)) s (refill b k) s with
    | error e => rw [loop_] at run; cases run
    | ok p => rw [loop_] at run; cases run; exact mask _
  · rw [ite_eq_right less] at run
    cases run
    exact mask _

/-- The same as `bind`, for a rest that needs to know where its value came from. -/
theorem Within.next {m : Read α} {f : α → Read β} {w : α → Nat} {u : β → Nat} (first : Within b n m w)
    (rest : ∀ v, (∃ s s', m s = .ok (v,s')) → Within b (w v) (f v) u) : Within b n (m >>= f) u := by
  intro s v s' good run
  change (m s >>= fun p => f p.1 p.2) = _ at run
  cases step : m s with
  | error e => rw [step] at run; cases run
  | ok p =>
    obtain ⟨a,t⟩ := p
    rw [step] at run
    obtain ⟨mid,one⟩ := first _ _ _ good step
    obtain ⟨last,two⟩ := rest a ⟨_,_,step⟩ _ _ _ mid run
    exact ⟨last,by omega⟩

theorem Within.first {l : List α} {a : α} {init : β} {f : α → β → Read (ForInStep β)} {w : β → Nat} (one : Within b n (f a init) (after w))
    (h : ∀ a v, Within b (w v) (f a v) (after w)) : Within b n (forIn (a :: l) init f) w := by
  rw [List.forIn_cons]
  refine .bind one fun r => ?_
  cases r with
  | done v => exact .pure (Nat.le_refl _)
  | yield v => exact .list h

/-- Every symbol takes at least one bit. -/
theorem symbol_within {c : Code} : Within b n (symbol b c) fun _ => n + 129 := by
  unfold symbol
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine .bind (w := fun _ => n + 129) (.first (a := 1) (l := List.range' 2 14) ?_ fun a v => ?_) fun r => ?_
  · exact .bind bit_within fun v => .either (fun _ => .pure (Nat.le_refl _)) fun _ => .pure (Nat.le_refl _)
  · exact .bind bit_within fun v => .either (fun _ => .pure (by simp only [after]; omega)) fun _ => .pure (by simp only [after]; omega)
  · split
    · exact .pure (Nat.le_refl _)
    · exact .throw

/-- The longest match has 258 bytes. -/
theorem lengths_small {i base : Nat} (h : lengthBase[i]? = some base) : lengthBits[i]!.toUInt64.toNat ≤ 5 ∧ base + 2^lengthBits[i]!.toUInt64.toNat ≤ 259 := by
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  have all : ∀ i : Fin 29, lengthBits[i.val]!.toUInt64.toNat ≤ 5 ∧ lengthBase[i.val]! + 2^lengthBits[i.val]!.toUInt64.toNat ≤ 259 := by decide
  have := all ⟨i,lt⟩
  rwa [getElem!_pos lengthBase i lt] at this

theorem distances_small {i base : Nat} (h : distanceBase[i]? = some base) : distanceBits[i]!.toUInt64.toNat ≤ 16 := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  have all : ∀ i : Fin 30, distanceBits[i.val]!.toUInt64.toNat ≤ 16 := by decide
  exact all ⟨i,lt⟩

/-- A loop that only pushes bytes. -/
theorem push_within {l : List Nat} {out : ByteArray} {g : ByteArray → UInt8} :
    Within b (out.size + l.length) (forIn l out fun _ s => (Pure.pure (.yield (s.push (g s))) : Read _)) ByteArray.size := by
  induction l generalizing out with
  | nil => rw [List.forIn_nil]; exact .pure (by simp)
  | cons a l ih =>
    rw [List.forIn_cons]
    have := ih (out := out.push (g out))
    rw [ByteArray.size_push] at this
    rw [List.length_cons,show out.size + (l.length+1) = out.size + 1 + l.length by omega]
    exact this

theorem bits_free {k : UInt64} (small : k.toNat ≤ 16) : Within b n (bits b k) fun _ => n :=
  .less (bits_within small) fun _ => Nat.le_add_right _ _

theorem symbol_free {c : Code} : Within b n (symbol b c) fun _ => n :=
  .less symbol_within fun _ => Nat.le_add_right _ _

theorem free {v : α} : Within b n (Pure.pure v : Read α) fun _ => n := .pure (Nat.le_refl _)

theorem code_free {l : Array Nat} : Within b n (liftM (code l) : Read Code) fun _ => n := .lift fun _ _ => Nat.le_refl _

theorem dynamic_within : Within b n (dynamic b) fun _ => n := by
  unfold dynamic
  refine .bind (bits_free (by decide)) fun _ => .bind (bits_free (by decide)) fun _ => .bind (bits_free (by decide)) fun _ => ?_
  refine .either (fun _ => .fails) fun _ => ?_
  refine .bind (w := fun _ => n) (.range (w := fun _ => n) fun i p => ?_) fun lens => .bind code_free fun c => ?_
  · refine .bind (bits_free (by decide)) fun _ => ?_
    exact .pure (Nat.le_refl _)
  refine .either (fun _ => .fails) fun _ => ?_
  refine .bind (w := fun _ => n) (.range (w := fun _ => n) fun i p => ?_) fun all => ?_
  · refine .either (fun _ => .pure (Nat.le_refl _)) fun _ => .bind symbol_free fun s => ?_
    refine .either (fun _ => .pure (Nat.le_refl _)) fun _ => .either (fun _ => ?_) fun _ => .either (fun _ => ?_) fun _ => ?_
    · split
      · exact .bind (bits_free (by decide)) fun _ => .bind free fun _ => .pure (Nat.le_refl _)
      · exact .fails
    · exact .bind (bits_free (by decide)) fun _ => .bind free fun _ => .pure (Nat.le_refl _)
    · exact .bind (bits_free (by decide)) fun _ => .bind free fun _ => .pure (Nat.le_refl _)
  refine .either (fun _ => .fails) fun _ => ?_
  exact .either (fun _ => .fails) fun _ => .bind code_free fun _ => .bind code_free fun _ => free

/-- The output of a loop that keeps what it returns beside its state. -/
def output (p : Option ByteArray × ByteArray) : Nat := max (p.1.getD .empty).size p.2.size

theorem yields {out : ByteArray} (h : out.size ≤ n) : Within b n (pure (.yield (none,out))) (after output) :=
  .pure (by simp only [after,output,Option.getD_none,ByteArray.size_empty]; omega)

theorem returns {out : ByteArray} (h : out.size ≤ n) : Within b n (pure (.done (some out,out))) (after output) :=
  .pure (by simp only [after,output,Option.getD_some]; omega)

theorem codes_within {limit lit dist} {start : ByteArray} : Within b start.size (codes b limit lit dist start) ByteArray.size := by
  unfold codes
  refine .bind (w := output) (.less (w := output) (n := output (none,start)) (.range fun a p => ?_) fun _ => Nat.le_refl _) fun r => ?_
  · have start : p.2.size ≤ output p := by unfold output; omega
    refine .bind symbol_within fun s => ?_
    refine .either (fun _ => ?_) fun _ => .either (fun _ => returns (by omega)) fun _ => ?_
    · refine .either (fun _ => .fails) fun _ => ?_
      exact yields (by rw [ByteArray.size_push]; omega)
    split
    · rename_i base found
      obtain ⟨few,short⟩ := lengths_small found
      refine .next (bits_within (by omega)) fun v ⟨_,_,read⟩ => ?_
      have small := bits_small (by omega) read
      refine .bind symbol_within fun d => ?_
      split
      · rename_i base' found'
        refine .bind (bits_within (distances_small found')) fun v' => ?_
        refine .either (fun _ => .fails) fun _ => ?_
        simp only [Std.Legacy.Range.forIn_eq_forIn_range']
        refine .bind (w := ByteArray.size) (.less (fun s x s' good run => ?_) fun _ => Nat.le_refl _) fun out => yields (Nat.le_refl _)
        have := push_within s x s' good run
        simp [Std.Legacy.Range.size] at this
        exact ⟨this.1,by omega⟩
      · exact .fails
    · exact .fails
  · dsimp only
    split
    · rename_i e; exact .pure (by unfold output; rw [e,Option.getD_some]; omega)
    · exact .throw

theorem stored_within {limit} {out : ByteArray} : Within b out.size (stored b limit out) ByteArray.size := by
  intro s v s' good run
  unfold stored at run
  obtain ⟨inside,held,few⟩ := good
  change (if s.pos-(s.count/8).toNat+4 > b.size then _ else _ : Read ByteArray) s = _ at run
  have back : (s.count/8).toNat = s.count.toNat/8 := by simp
  generalize at_ : s.pos-(s.count/8).toNat = p at run
  split at run
  · cases run
  dsimp only at run
  split at run
  · cases run
  split at run
  · cases run
  rename_i fits
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt] at fits
  cases run
  refine ⟨⟨fits.1,by simp,by simp⟩,?_⟩
  unfold used
  rw [ByteArray.size_append,ByteArray.size_extract]
  simp only [UInt64.toNat_zero]
  omega

theorem blocks_within {limit} : Within b 0 (blocks b limit) ByteArray.size := by
  unfold blocks
  refine .bind (w := output) (.less (w := output) (n := output (none,.empty)) (.range fun a p => ?_) fun _ => Nat.le_refl _) fun r => ?_
  · have start : p.2.size ≤ output p := by unfold output; omega
    refine .bind bit_within fun last => .bind (bits_within (k := 2) (by decide)) fun kind => ?_
    have more {m : Nat} (le : p.2.size ≤ m) {x : Read ByteArray} (h : Within b p.2.size x ByteArray.size) : Within b m x ByteArray.size := by
      intro s v s' good run
      obtain ⟨good',cost⟩ := h _ _ _ good run
      exact ⟨good',by omega⟩
    have last_ {out : ByteArray} : Within b out.size (if last == 1 then pure (.done (some out,out)) else pure (.yield (none,out))) (after output) :=
      .either (fun _ => returns (Nat.le_refl _)) fun _ => yields (Nat.le_refl _)
    refine .either (fun _ => .bind (more (by omega) stored_within) fun _ => last_) fun _ => ?_
    refine .either (fun _ => ?_) fun _ => .either (fun _ => ?_) fun _ => ?_
    · refine .bind (w := fun _ => p.2.size) (.lift fun _ _ => by omega) fun _ => ?_
      refine .bind (w := fun _ => p.2.size) (.lift fun _ _ => by omega) fun _ => ?_
      exact .bind codes_within fun _ => last_
    · refine .bind (w := fun _ => p.2.size) (.less dynamic_within fun _ => by omega) fun _ => ?_
      exact .bind codes_within fun _ => last_
    · exact .fails
  · dsimp only
    split
    · rename_i e; exact .pure (by unfold output; rw [e,Option.getD_some]; omega)
    · exact .throw

/-- A stream that expands to `size` bytes has at least one byte for every 1032 of them. -/
theorem inflate_bound {size : Nat} {out : ByteArray} (h : inflate b size = .ok out) : size ≤ 1032*b.size := by
  unfold inflate at h
  cases head : need _ "unsupported zlib header" with
  | error e => rw [head] at h; cases h
  | ok u =>
    rw [head] at h
    change (blocks b size ⟨2,0,0⟩ >>= _) = _ at h
    cases run : blocks b size ⟨2,0,0⟩ with
    | error e => rw [run] at h; cases h
    | ok p =>
      obtain ⟨o,s⟩ := p
      have long : 2 ≤ b.size := by
        refine Decidable.byContradiction fun short => ?_
        have : ¬6 ≤ b.size := by omega
        simp [need,this] at head
      obtain ⟨⟨inside,_,_⟩,cost⟩ := blocks_within ⟨2,0,0⟩ o s ⟨long,by simp,by simp⟩ run
      rw [run] at h
      change (need _ "wrong decompressed size" >>= _) = _ at h
      cases same_ : need (o.size == size && decide (s.pos-(s.count/8).toNat+4 ≤ b.size)) "wrong decompressed size" with
      | error e => rw [same_] at h; cases h
      | ok u =>
        have is : o.size = size := by
          refine Decidable.byContradiction fun no => ?_
          simp [need,no] at same_
        unfold used at cost
        simp at cost
        omega

/-- The stream expands to as many bytes as it should. -/
theorem inflate_size {size : Nat} {out : ByteArray} (h : inflate b size = .ok out) : out.size = size := by
  unfold inflate at h
  cases head : need _ "unsupported zlib header" with
  | error e => rw [head] at h; cases h
  | ok u =>
    rw [head] at h
    change (blocks b size ⟨2,0,0⟩ >>= _) = _ at h
    cases run : blocks b size ⟨2,0,0⟩ with
    | error e => rw [run] at h; cases h
    | ok p =>
      obtain ⟨o,s⟩ := p
      rw [run] at h
      change (need _ "wrong decompressed size" >>= _) = _ at h
      cases same_ : need (o.size == size && decide (s.pos-(s.count/8).toNat+4 ≤ b.size)) "wrong decompressed size" with
      | error e => rw [same_] at h; cases h
      | ok u =>
        rw [same_] at h
        change (need _ "wrong Adler-32 checksum" >>= _) = _ at h
        cases sum : need _ "wrong Adler-32 checksum" with
        | error e => rw [sum] at h; cases h
        | ok u =>
          rw [sum] at h
          cases h
          refine Decidable.byContradiction fun no => ?_
          simp [need,no] at same_

#print axioms inflate_bound
#print axioms inflate_size

end LinkZlib
