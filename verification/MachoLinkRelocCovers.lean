import MachoLinkReloc

/-! When a relocation means the same in two contexts.

Bald's tables answer for more than the claim asks: for an address in a section that the image does not have, for instance. They can also leave it to
the caller to add an offset. So the proofs about Bald use a context that says what the tables say, and `apply_covers` leads back to the claim's. -/
namespace MachoLink.Reloc
open CoreLink

/-- The addresses in sections of the object that a relocation is about: its target, and what a difference takes away. -/
def Asks (c : Context) (s : Site) (f : Fixup) (stored i : Nat) (a : Int) : Prop :=
  match rule c.arch f.kind with
  | none => False
  | some r =>
    let addend := implicit c.arch f.kind.code r.form stored+f.addend
    match f.kind.minus with
    | none => f.target = .section_ i ∧ match r.form with
      | .number _ => a = addend
      | .relative _ => a = addend+s.source+4
      | _ => False
    | some (.symbol _) => f.target = .section_ i ∧ a = addend
    | some (.section_ k) => f.target = .section_ i ∧ a = addend+c.start k ∨ k = i ∧ a = c.start k

/-- `d` says everything that `c` does, as far as it is `asked`. An offset from a symbol leads to the same address, whichever way it is stated. -/
structure Covers (asked : Nat → Int → Prop) (c d : Context) : Prop where
  arch : d.arch = c.arch
  slides : d.slides = c.slides
  symbol : ∀ i r, c.symbol i = some r → d.symbol i = some r
  start : ∀ i, d.start i = c.start i
  inside : ∀ i a b, asked i a → c.inside i a = some b → d.inside i a = some b
  offset : ∀ i r h a, c.symbol i = some r → r.home = .image h → d.offset i h a = c.offset i h a

theorem Covers.refl {asked : Nat → Int → Prop} (c : Context) : Covers asked c c := ⟨rfl,rfl,fun _ _ => id,fun _ => rfl,fun _ _ _ _ => id,fun _ _ _ _ _ _ => rfl⟩

variable {asked : Nat → Int → Prop} {c d : Context}

private theorem bind_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : m >>= f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error e => cases h
  | ok x => exact ⟨x,rfl,h⟩

private theorem ok_bind {α β : Type} (x : α) (f : α → Result β) : (Except.ok x >>= f : Result β) = f x := rfl

theorem place_covers (h : Covers asked c d) {t : Target} {a b : Int} (about : ∀ i, t = .section_ i → asked i a) (ok : c.place t a = .ok b) : d.place t a = .ok b := by
  unfold Context.place at ok ⊢
  cases t with
  | section_ i =>
    dsimp only at ok ⊢
    cases e : c.inside i a with
    | none => rw [e] at ok; cases ok
    | some x => rw [e] at ok; rw [h.inside i a x (about i rfl) e]; exact ok
  | symbol i =>
    dsimp only at ok ⊢
    cases e : c.symbol i with
    | none => rw [e] at ok; cases ok
    | some r =>
      rw [e] at ok; rw [h.symbol i r e]
      dsimp only at ok ⊢
      obtain ⟨u,req,rest⟩ := bind_ok ok
      rw [req,ok_bind]
      cases home : r.home with
      | image x => rw [home] at rest; dsimp only at rest ⊢; rw [h.offset i r x a e home]; exact rest
      | constant v => rw [home] at rest; exact rest
      | outside => rw [home] at rest; cases rest

theorem difference_covers (h : Covers asked c d) {t m : Target} {a b : Int} (about : ∀ i, t = .section_ i → asked i (a+match m with | .symbol _ => 0 | .section_ k => c.start k))
    (other : ∀ i, m = .section_ i → asked i (c.start i)) (ok : c.difference t m a = .ok b) : d.difference t m a = .ok b := by
  have ends (base offset : Int) (one : ∀ i, t = .section_ i → asked i (a+base)) (two : ∀ i, m = .section_ i → asked i offset) (ok : (do let to ← c.place t (a+base); let from_ ← c.place m offset; return to-from_ : Result Int) = .ok b) :
      (do let to ← d.place t (a+base); let from_ ← d.place m offset; return to-from_ : Result Int) = .ok b := by
    obtain ⟨x,hx,rest⟩ := bind_ok ok
    obtain ⟨y,hy,rest⟩ := bind_ok rest
    rw [place_covers h one hx,ok_bind,place_covers h two hy]
    exact rest
  unfold Context.difference at ok ⊢
  cases m with
  | symbol i => exact ends _ _ about nofun ok
  | section_ i => simp only [h.start]; exact ends _ _ about (fun j e => by cases e; exact other i rfl) ok

theorem aim_covers {s : Site} {f : Fixup} {stored : Nat} (h : Covers (Asks c s f stored) c d) {y : Rule × Aim} (ok : aim c s f stored = .ok y) :
    aim d s f stored = .ok y := by
  have placed {r : Rule} {t : Target} {a : Int} (about : ∀ i, t = .section_ i → Asks c s f stored i a) (ok : (do let x ← c.place t a; return (r,.address x false) : Result (Rule × Aim)) = .ok y) :
      (do let x ← d.place t a; return (r,.address x false) : Result (Rule × Aim)) = .ok y := by
    obtain ⟨x,hx,rest⟩ := bind_ok ok
    rw [place_covers h about hx]; exact rest
  unfold aim at ok ⊢
  rw [h.arch]
  cases e : rule c.arch f.kind with
  | none => rw [e] at ok; cases ok
  | some r =>
  rw [e] at ok
  dsimp only at ok ⊢
  cases minus : f.kind.minus with
  | some m =>
    rw [minus] at ok; dsimp only at ok ⊢
    obtain ⟨u,req,rest⟩ := bind_ok ok
    obtain ⟨x,hx,rest⟩ := bind_ok rest
    rw [req,ok_bind,difference_covers h (fun i to => ?_) (fun i to => ?_) hx]; exact rest
    · unfold Asks; rw [e]; dsimp only; rw [minus]
      cases m with
      | symbol k => exact ⟨to,by simp⟩
      | section_ k => exact .inl ⟨to,rfl⟩
    · unfold Asks; rw [e]; dsimp only; rw [minus,to]
      exact .inr ⟨rfl,rfl⟩
  | none =>
  rw [minus] at ok; dsimp only at ok ⊢
  cases target : f.target with
  | section_ i =>
    rw [target] at ok; dsimp only at ok ⊢
    split at ok <;> (
      rename_i form
      obtain ⟨x,hx,rest⟩ := bind_ok ok
      obtain ⟨u,req,rest⟩ := bind_ok rest
      rw [hx,ok_bind,req,ok_bind]
      refine placed (fun j to => ?_) rest
      cases hx
      all_goals (
        unfold Asks; rw [e]; dsimp only; rw [minus,form]
        exact ⟨target.trans to,rfl⟩))
  | symbol i =>
    rw [target] at ok; dsimp only at ok ⊢
    cases known : c.symbol i with
    | none => rw [known] at ok; cases ok
    | some q =>
    rw [known] at ok; rw [h.symbol i q known]
    dsimp only at ok ⊢
    obtain ⟨u,req,rest⟩ := bind_ok ok
    rw [req,ok_bind]
    cases reach : r.reach with
    | slot => rw [reach] at rest; exact rest
    | thread => rw [reach] at rest; exact rest
    | call =>
      rw [reach] at rest; dsimp only at rest ⊢
      cases stub : q.stub with
      | none => rw [stub] at rest; exact placed nofun rest
      | some a =>
        rw [stub] at rest; dsimp only at rest ⊢
        split
        · rename_i zero; rw [ite_eq_left zero] at rest; exact rest
        · rename_i other; rw [ite_eq_right other] at rest; exact placed nofun rest
    | address =>
      rw [reach] at rest; dsimp only at rest ⊢
      cases form : r.form with
      | number w =>
        rw [form] at rest
        cases home : q.home with
        | image x => rw [home] at rest; dsimp only at rest ⊢; rw [h.offset i q x _ known home]; exact rest
        | constant v => rw [home] at rest; exact rest
        | outside => rw [home] at rest; exact rest
      | _ => rw [form] at rest; cases home : q.home <;> rw [home] at rest <;> exact placed nofun rest

theorem emit_covers (h : Covers asked c d) (s : Site) (f : Fixup) (data : ByteArray) (stored : Nat) (form : Form) (a : Aim) :
    emit d s f data stored form a = emit c s f data stored form a := by
  unfold emit store
  rw [h.arch,h.slides]

/-- **What a relocation puts in its field in a context, it also puts there in one that says more** about the addresses it asks for. -/
theorem apply_covers {s : Site} {f : Fixup} {data : ByteArray} (h : ∀ stored, field data f.offset f.kind.width = .ok stored → Covers (Asks c s f stored) c d) {o : Output} (ok : apply c s f data = .ok o) :
    apply d s f data = .ok o := by
  unfold apply at ok ⊢
  obtain ⟨u,legal_,ok⟩ := bind_ok ok
  obtain ⟨stored,held,ok⟩ := bind_ok ok
  obtain ⟨⟨r,a⟩,aims,ok⟩ := bind_ok ok
  obtain ⟨u',width,ok⟩ := bind_ok ok
  have h := h stored held
  rw [h.arch,legal_,ok_bind,held,ok_bind,aim_covers h aims,ok_bind]
  dsimp only at width ⊢
  rw [width,ok_bind,emit_covers h]
  exact ok

#print axioms apply_covers

end MachoLink.Reloc
