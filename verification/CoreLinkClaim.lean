import CoreLink

/-! The claim that a linker is correct, and how proofs of its stages give it. Nothing here depends on
a format. `Subject` has what a format fills in: which commands the claim is about, what they select
and what a right file is. -/
namespace CoreLink

/-- What a claim is about. `α` is a command with the files that it can see, `γ` what it selects, and `β` a finished file. -/
structure Subject (α γ β : Type) where
  /-- The claim is about this command, and it selects this. -/
  asks : α → γ → Prop
  /-- The Lean linker links it. -/
  links : α → Prop
  /-- What is selected contradicts itself, so there is no such link. -/
  clashes : γ → Prop
  right : γ → β → Prop

/-- `bald` is correct on the commands that meet `on`, apart from those that `excused` lets it refuse. -/
structure Subject.EquivalentIf (s : Subject α γ β) (on : α → Prop) (excused : γ → Prop) (bald : α → Option β) : Prop where
  /-- It links what the Lean linker links. -/
  accepts : ∀ c g, on c → s.asks c g → s.links c → (bald c).isSome ∨ excused g
  /-- It refuses inputs that contradict each other. -/
  refuses : ∀ c g, on c → s.asks c g → s.clashes g → bald c = none
  /-- Every file that it writes is right, whether or not the Lean linker takes the command. -/
  right : ∀ c g b, on c → s.asks c g → bald c = some b → s.right g b

/-- A right file, cut into what the steps of a linker decide: what stays (`κ`) and where it goes (`ι`). -/
structure Zones (s : Subject α γ β) (κ ι : Type) where
  chosen : γ → Prop
  keeps : γ → κ → Prop
  places : γ → κ → ι → Prop
  written : γ → ι → β → Prop
  /-- Together they say exactly what a right file is, so none asks for more than the claim needs. -/
  exact_ : ∀ g b, chosen g → (s.right g b ↔ ∃ k i, keeps g k ∧ places g k i ∧ written g i b)

/-- The four steps of a linker, with whatever records it passes from one to the next. -/
structure Pipeline (α β σ₁ σ₂ σ₃ : Type) where
  select : α → Option σ₁
  mark : σ₁ → Option σ₂
  place : σ₁ → σ₂ → Option σ₃
  write : σ₁ → σ₂ → σ₃ → Option β

def Pipeline.link (p : Pipeline α β σ₁ σ₂ σ₃) (c : α) : Option β := do
  let x ← p.select c
  let y ← p.mark x
  p.write x y (← p.place x y)

/-- What those records stand for in the words of the claim. -/
structure Meanings (γ κ ι σ₁ σ₂ σ₃ : Type) where
  selected : σ₁ → γ → Prop
  kept : σ₁ → σ₂ → κ → Prop
  placed : σ₁ → σ₂ → σ₃ → ι → Prop

/-- What the owner of each stage has to prove, on the commands that meet `on`. Each may use what the earlier stages have
established, and none needs to know how another is proved. -/
structure Pipeline.Correct {s : Subject α γ β} (p : Pipeline α β σ₁ σ₂ σ₃) (z : Zones s κ ι) (on : α → Prop) (excused : γ → Prop)
    (means : Meanings γ κ ι σ₁ σ₂ σ₃) : Prop where
  selects : ∀ c g x, on c → s.asks c g → p.select c = some x → means.selected x g ∧ z.chosen g
  refuses : ∀ c g, on c → s.asks c g → s.clashes g → p.select c = none
  marks : ∀ x g y, means.selected x g → z.chosen g → p.mark x = some y → ∃ k, means.kept x y k ∧ z.keeps g k
  places : ∀ x g y k w, means.selected x g → means.kept x y k → z.keeps g k → p.place x y = some w →
    ∃ i, means.placed x y w i ∧ z.places g k i
  writes : ∀ x g y k w i b, means.selected x g → means.kept x y k → z.keeps g k → means.placed x y w i → z.places g k i →
    p.write x y w = some b → z.written g i b
  /-- Each step succeeds if the Lean linker links the command. -/
  selecting : ∀ c g, on c → s.asks c g → s.links c → (p.select c).isSome ∨ excused g
  marking : ∀ c g x, on c → s.asks c g → s.links c → p.select c = some x → (p.mark x).isSome ∨ excused g
  placing : ∀ c g x y, on c → s.asks c g → s.links c → p.select c = some x → p.mark x = some y → (p.place x y).isSome ∨ excused g
  writing : ∀ c g x y w, on c → s.asks c g → s.links c → p.select c = some x → p.mark x = some y → p.place x y = some w →
    (p.write x y w).isSome ∨ excused g

/-- Proofs of the stages prove the claim. -/
theorem Pipeline.join {s : Subject α γ β} {p : Pipeline α β σ₁ σ₂ σ₃} {z : Zones s κ ι} {on excused means}
    (h : p.Correct z on excused means) : s.EquivalentIf on excused p.link where
  accepts c g here asks made := by
    by_cases ex : excused g
    · exact .inr ex
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((h.selecting _ _ here asks made).resolve_right ex)
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ((h.marking _ _ _ here asks made hx).resolve_right ex)
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ((h.placing _ _ _ _ here asks made hx hy).resolve_right ex)
    exact .inl (by simpa [Pipeline.link,hx,hy,hw] using (h.writing _ _ _ _ _ here asks made hx hy hw).resolve_right ex)
  refuses c g here asks clash := by simp [Pipeline.link,h.refuses c g here asks clash]
  right c g b here asks ok := by
    simp only [Pipeline.link,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,w,hw,hb⟩ := ok
    obtain ⟨hs,chosen⟩ := h.selects _ _ _ here asks hx
    obtain ⟨k,hk,keeps⟩ := h.marks _ _ _ hs chosen hy
    obtain ⟨i,hi,places⟩ := h.places _ _ _ _ _ hs hk keeps hw
    exact (z.exact_ g b chosen).mpr ⟨k,i,keeps,places,h.writes _ _ _ _ _ _ _ hs hk keeps hi places hb⟩

/-! ## The assumptions hold together -/

/-- A linker cut into steps, though it does all of its work in the first. `pick` finds what a command selects. -/
def whole (pick : α → Option γ) (bald : α → Option β) : Pipeline α β (γ × β) Unit Unit where
  select c := do return (← pick c,← bald c)
  mark _ := some ()
  place _ _ := some ()
  write x _ _ := some x.2

/-- All that `join` assumes can hold at once: the steps of `whole` meet it if the linker is correct. They are made up, so this
says nothing about those of a real linker. -/
theorem whole_correct {s : Subject α γ β} {on excused bald} (h : s.EquivalentIf on excused bald) (z : Zones s κ ι) {pick : α → Option γ}
    (picks : ∀ c g, s.asks c g → pick c = some g) (chosen : ∀ c g, on c → s.asks c g → (bald c).isSome → z.chosen g) :
    (whole pick bald).Correct z on excused
      ⟨fun x g => x.1 = g ∧ s.right g x.2,fun x _ k => z.keeps x.1 k ∧ ∃ i, z.places x.1 k i ∧ z.written x.1 i x.2,
        fun x _ _ i => z.written x.1 i x.2⟩ where
  selects c g x here asks ok := by
    cases hb : bald c with
    | none => simp [whole,picks c g asks,hb] at ok
    | some b =>
      simp only [whole,picks c g asks,hb,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at ok
      cases ok
      exact ⟨⟨rfl,h.right c g b here asks hb⟩,chosen c g here asks (by simp [hb])⟩
  refuses c g here asks clash := by simp [whole,picks c g asks,h.refuses c g here asks clash]
  marks x g _ sel ok _ := by
    obtain ⟨rfl,right⟩ := sel
    obtain ⟨k,i,keeps,rest⟩ := (z.exact_ _ _ ok).mp right
    exact ⟨k,⟨keeps,i,rest⟩,keeps⟩
  places x g _ k _ sel kept _ _ := by
    obtain ⟨rfl,_⟩ := sel
    obtain ⟨_,i,places,written⟩ := kept
    exact ⟨i,written,places⟩
  writes x g _ k _ i b sel _ _ written _ ok := by
    obtain ⟨rfl,_⟩ := sel
    cases ok
    exact written
  selecting c g here asks links := by
    refine (h.accepts c g here asks links).imp (fun ok => ?_) id
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok
    simp [whole,picks c g asks,hb]
  marking _ _ _ _ _ _ _ := .inl rfl
  placing _ _ _ _ _ _ _ _ _ := .inl rfl
  writing _ _ _ _ _ _ _ _ _ _ _ := .inl rfl

end CoreLink
