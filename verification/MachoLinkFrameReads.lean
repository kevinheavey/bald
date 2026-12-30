import MachoLinkFunctions
import MachoLinkFrames

/-! How the Lean linker goes through the unwind records of an object: from one to the next, past lengths of zero. -/
namespace MachoLink
open CoreLink

namespace Read

/-- The cuts from `p` on. -/
inductive Cuts (b : ByteArray) : Nat → List Nat → Prop
  | done : Cuts b b.size []
  | stop {p} : field b p 4 = .ok 0 → blank b p = true → Cuts b p [p]
  | skip {p ps} : field b p 4 = .ok 0 → Cuts b (p+4) ps → Cuts b p (p::ps)
  | next {p n ps} : field b p 4 = .ok n → n ≠ 0 → n ≠ 0xffffffff → p+4+n ≤ b.size → Cuts b (p+4+n) ps → Cuts b p (p::ps)
  | wide {p n ps} : field b p 4 = .ok 0xffffffff → field b (p+4) 8 = .ok n → p+12+n ≤ b.size → Cuts b (p+12+n) ps → Cuts b p (p::ps)

theorem field_fits {b : ByteArray} {p w n : Nat} (h : field b p w = .ok n) : p+w ≤ b.size := by
  unfold field at h
  split at h
  · next fits => simpa using fits
  · cases h

theorem frameCuts_ok {b : ByteArray} {cuts : List Nat} (run : frameCuts b = .ok cuts) : Cuts b 0 cuts := by
  unfold frameCuts at run
  obtain ⟨⟨last,out⟩,loop,run⟩ := bind_ok.mp run
  cases run
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  simp only [Std.Legacy.Range.size] at loop
  suffices ∀ (l : List Nat) (p : Nat) (cs : List Nat) last out, p ≤ b.size → b.size < p+4*l.length → (forIn l (p,cs) (fun _ s =>
      if (s.1 == b.size) = true then pure (.done (s.1,s.2)) else do
        let short ← field b s.1 4
        if (short == 0) = true then if blank b s.1 = true then pure (.done (s.1,s.1 :: s.2)) else pure (.yield (s.1+4,s.1 :: s.2)) else
          if (short == 4294967295) = true then do
            let long ← field b (s.1+4) 8
            let next ← pure (s.1+12+long)
            require (decide (next ≤ b.size)) (toString "truncated unwind record at " ++ toString s.1)
            pure (.yield (next,s.1 :: s.2))
          else do
            let next ← pure (s.1+4+short)
            require (decide (next ≤ b.size)) (toString "truncated unwind record at " ++ toString s.1)
            pure (.yield (next,s.1 :: s.2))) : Result (Nat × List Nat)) = .ok (last,out) → ∃ ps, out = ps.reverse ++ cs ∧ Cuts b p ps by
    have all := fun short => this _ 0 [] last out (Nat.zero_le _) short loop
    obtain ⟨ps,is,cut⟩ := all (by simp; omega)
    rw [is]; simpa using cut
  intro l
  induction l with
  | nil =>
    intro p cs last out le short run
    exact absurd short (by simp only [List.length_nil]; omega)
  | cons a l ih =>
    intro p cs last out le short run
    rw [List.forIn_cons] at run
    obtain ⟨r,one,run⟩ := bind_ok.mp run
    simp only at one
    split at one
    · next e =>
      cases one; cases run
      have := eq_of_beq e
      subst this
      exact ⟨[],rfl,.done⟩
    · obtain ⟨n,size,one⟩ := bind_ok.mp one
      split at one
      · next z =>
        rw [eq_of_beq z] at size
        split at one
        · next zeros => cases one; cases run; exact ⟨[p],rfl,.stop size zeros⟩
        · cases one
          obtain ⟨ps,is,cut⟩ := ih (p+4) (p::cs) last out (field_fits size) (by simp only [List.length_cons] at short; omega) run
          exact ⟨p::ps,by rw [is]; simp,.skip size cut⟩
      · next some_ =>
        split at one
        · next w =>
          obtain ⟨m,long,one⟩ := bind_ok.mp one
          obtain ⟨q,step,one⟩ := bind_ok.mp one
          cases step
          obtain ⟨_,fits,one⟩ := bind_ok.mp one
          have fits := require_ok.mp fits
          simp only [decide_eq_true_eq] at fits
          cases one
          obtain ⟨ps,is,cut⟩ := ih (p+12+m) (p::cs) last out fits (by simp only [List.length_cons] at short; omega) run
          rw [eq_of_beq w] at size
          exact ⟨p::ps,by rw [is]; simp,.wide size long fits cut⟩
        · next w =>
          obtain ⟨q,step,one⟩ := bind_ok.mp one
          cases step
          obtain ⟨_,fits,one⟩ := bind_ok.mp one
          have fits := require_ok.mp fits
          simp only [decide_eq_true_eq] at fits
          cases one
          obtain ⟨ps,is,cut⟩ := ih (p+4+n) (p::cs) last out fits (by simp only [List.length_cons] at short; omega) run
          exact ⟨p::ps,by rw [is]; simp,.next size (by simpa using some_) (by simpa using w) fits cut⟩
end Read

namespace Frames

/-- The step that `section_` makes at `p`: a CIE or the record of a function. -/
def State.one (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (x : State) (p : Nat) : Result State := do
  let s := f.sections[k]!
  let size ← field s.data p 4
  let next := p+4+size
  if !fixups.contains (p+4) && (← field s.data (p+4) 4) == 0 then x.common f k p next else x.frame f k fixups p next

/-- The records from `p` on, and what is known after each. -/
inductive Records (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) : Nat → State → List (Nat × Nat) → State → Prop
  | done {x} : Records f k fixups (f.sections[k]!).data.size x [] x
  | stop {p x} : field (f.sections[k]!).data p 4 = .ok 0 → Read.blank (f.sections[k]!).data p = true → Records f k fixups p x [] x
  | skip {p x y ps} : field (f.sections[k]!).data p 4 = .ok 0 → Records f k fixups (p+4) x ps y → Records f k fixups p x ps y
  | next {p n x y z ps} : field (f.sections[k]!).data p 4 = .ok n → 4 < n → n < 0xfffffff0 → p+4+n ≤ (f.sections[k]!).data.size → x.one f k fixups p = .ok y →
    Records f k fixups (p+4+n) y ps z → Records f k fixups p x ((p,p+4+n)::ps) z

theorem section_ok {f : ObjectFile} {k : Nat} {x y : State} {s : Section} (run : section_ f k x = .ok (y,s)) :
    ∃ ps, Records f k ((f.sections[k]!).fixups.foldl (fun (m : Std.HashMap Nat Fixup) q => m.insert q.offset q) {}) 0 { x with commons := {}, added := #[] } ps y := by
  unfold section_ at run
  simp only at run
  obtain ⟨cuts,cut,run⟩ := bind_ok.mp run
  obtain ⟨z,loop,run⟩ := bind_ok.mp run
  cases run
  replace cut := Read.frameCuts_ok cut
  generalize (Array.foldl (fun (m : Std.HashMap Nat Fixup) q => m.insert q.offset q) {} (f.sections[k]!).fixups) = fixups at loop ⊢
  generalize ({ x with commons := {}, added := #[] } : State) = u at loop ⊢
  clear run
  generalize 0 = p at cut ⊢
  induction cut generalizing u with
  | done => cases loop; exact ⟨[],.done⟩
  | @stop p zero zeros =>
    rw [List.forIn_cons] at loop
    obtain ⟨r,one,loop⟩ := bind_ok.mp loop
    simp only [zero] at one
    cases one; cases loop
    exact ⟨[],.stop zero zeros⟩
  | @skip p ps zero _ ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨r,one,loop⟩ := bind_ok.mp loop
    simp only [zero] at one
    cases one
    obtain ⟨qs,rs⟩ := ih u loop
    exact ⟨qs,.skip zero rs⟩
  | @wide p n ps size _ _ _ _ =>
    rw [List.forIn_cons] at loop
    obtain ⟨r,one,loop⟩ := bind_ok.mp loop
    simp only [size] at one
    cases one
  | @next p n ps size some_ _ fits rest ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨r,step,loop⟩ := bind_ok.mp loop
    obtain ⟨n',size',step⟩ := bind_ok.mp step
    rw [size] at size'; cases size'
    rw [ite_eq_right (by simpa using some_)] at step
    obtain ⟨_,test,step⟩ := bind_ok.mp step
    have test := require_ok.mp test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨m,mark,step⟩ := bind_ok.mp step
    have one : ∃ v, u.one f k fixups p = .ok v ∧ r = .yield v := by
      unfold State.one
      simp only [size,mark,bind,Except.bind]
      split at step
      · next c =>
        obtain ⟨v,ran,step⟩ := bind_ok.mp step
        cases step
        rw [ite_eq_left c]
        exact ⟨v,ran,rfl⟩
      · next c =>
        obtain ⟨v,ran,step⟩ := bind_ok.mp step
        cases step
        rw [ite_eq_right c]
        exact ⟨v,ran,rfl⟩
    obtain ⟨v,one,rfl⟩ := one
    obtain ⟨qs,rs⟩ := ih v loop
    exact ⟨_,.next size test.1 test.2 fits one rs⟩

#print axioms section_ok
end Frames
end MachoLink
