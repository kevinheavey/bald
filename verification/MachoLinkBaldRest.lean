import MachoLinkBaldFile

/-! What Bald keeps of an object besides its sections, relocations and symbols, in the words of the Lean linker. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink Read

/-- What else Bald keeps of an object, in plain types. -/
structure Rest where
  options : List (List String)
  codes : List DataInCode
  hints : List (Nat × List Nat)
  /-- The platform and the oldest system, or zeros. -/
  platform : Nat × Nat

/-- The hints that Bald keeps, those that a linker can use: LOH_ARM64_* with the right number of addresses. -/
def usable (h : Nat × List Nat) : Bool := [1,2,7,8].contains h.1 && h.2.length == 2 || [3,4,5,6].contains h.1 && h.2.length == 3

/-- **The object that Bald's record stands for.** -/
structure Rest.Means (r : Rest) (f : ObjectFile) : Prop where
  /-- Commands without arguments ask for nothing. -/
  options : r.options = f.options.filter (!·.isEmpty)
  codes : r.codes = f.dataInCode.toList
  hints : r.hints = f.hints.toList.filter usable
  /-- The last of a file's platforms. Bald looks at the others in the file itself. -/
  platform : r.platform = (f.platforms.getLast?.map fun p => (p.id,p.minimum)).getD (0,0)

/-! ## The loops of the Lean linker's reader -/

/-- `n` numbers from `p` to `e`. -/
inductive Numbers (t : ByteArray) : Nat → Nat → List Nat → Nat → Prop
  | nil {p} : Numbers t p 0 [] p
  | cons {p a q n l e} (one : Image.uleb t t.size p = .ok (a,q)) (more : Numbers t q n l e) : Numbers t p (n+1) (a :: l) e

/-- At most `n` hints from `p` on. -/
inductive Hinted (t : ByteArray) : Nat → Nat → List (Nat × List Nat) → Prop
  | full {p} : Hinted t 0 p []
  | stop {n p} (done : p = t.size ∨ ∃ q, Image.uleb t t.size p = .ok (0,q)) : Hinted t (n+1) p []
  | more {n p kind q count q' places e rest} (first : Image.uleb t t.size p = .ok (kind,q)) (some_ : kind ≠ 0) (second : Image.uleb t t.size q = .ok (count,q'))
      (args : Numbers t q' count places e) (then_ : Hinted t n e rest) : Hinted t (n+1) p ((kind,places) :: rest)

theorem numbers_ok {t : ByteArray} : ∀ (l : List Nat) (p : Nat) (places : List Nat) (r : Nat × List Nat),
    forIn (m := Result) l (p,places) (fun _ s => do
      let (a,q) ← Image.uleb t t.size s.1
      pure (.yield (q,a :: s.2))) = .ok r → ∃ more, Numbers t p l.length more r.1 ∧ r.2 = more.reverse ++ places
  | [], p, places, r, h => by cases h; exact ⟨[],.nil,by simp⟩
  | x :: l, p, places, r, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s,step,h⟩ := bind_ok.mp h
    obtain ⟨⟨a,q⟩,one,step⟩ := bind_ok.mp step
    cases step
    obtain ⟨more,all,e⟩ := numbers_ok l _ _ r h
    exact ⟨a :: more,.cons one all,by rw [e]; simp⟩

theorem hints_loop {t : ByteArray} : ∀ (l : List Nat) (p : Nat) (out : Array (Nat × List Nat)) (r : Nat × Array (Nat × List Nat)),
    forIn (m := Result) l (p,out) (fun _ s =>
      if s.1 == t.size then pure (.done s) else do
        let (kind,q) ← Image.uleb t t.size s.1
        if kind == 0 then pure (.done s) else do
          let (count,q) ← Image.uleb t t.size q
          require (count ≤ t.size) "invalid optimization hint"
          let u ← forIn (List.range' 0 count) (q,([] : List Nat)) fun _ s => do
            let (a,q) ← Image.uleb t t.size s.1
            pure (.yield (q,a :: s.2))
          pure (.yield (u.1,s.2.push (kind,u.2.reverse)))) = .ok r → ∃ more, Hinted t l.length p more ∧ r.2.toList = out.toList ++ more
  | [], p, out, r, h => by cases h; exact ⟨[],.full,by simp⟩
  | x :: l, p, out, r, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s,step,h⟩ := bind_ok.mp h
    dsimp only at step
    split at step
    · rename_i e
      cases step
      cases h
      exact ⟨[],.stop (.inl (by simpa using e)),by simp⟩
    obtain ⟨⟨kind,q⟩,first,step⟩ := bind_ok.mp step
    dsimp only at step
    split at step
    · rename_i e
      cases step
      cases h
      have : kind = 0 := by simpa using e
      subst this
      exact ⟨[],.stop (.inr ⟨q,first⟩),by simp⟩
    rename_i some_
    obtain ⟨⟨count,q'⟩,second,step⟩ := bind_ok.mp step
    obtain ⟨_,_,step⟩ := bind_ok.mp step
    obtain ⟨u,inner,step⟩ := bind_ok.mp step
    cases step
    obtain ⟨places,args,e⟩ := numbers_ok _ _ _ _ inner
    obtain ⟨more,all,e'⟩ := hints_loop l _ _ r h
    rw [List.length_range'] at args
    exact ⟨(kind,places) :: more,.more first (by simpa using some_) second args all,by rw [e',e]; simp⟩

theorem hints_read {b : ByteArray} {c : Command} {out} (h : readHints b c = .ok out) :
    ∃ start size table, field c.data 8 4 = .ok start ∧ field c.data 12 4 = .ok size ∧ slice b start size = .ok table ∧ Hinted table table.size 0 out.toList := by
  unfold readHints at h
  obtain ⟨start,h1,h⟩ := bind_ok.mp h
  obtain ⟨size,h2,h⟩ := bind_ok.mp h
  obtain ⟨table,h3,h⟩ := bind_ok.mp h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at h
  obtain ⟨r,loop,h⟩ := bind_ok.mp h
  cases h
  obtain ⟨more,all,e⟩ := hints_loop _ _ _ r (by simpa using loop)
  simp at all e
  exact ⟨start,size,table,h1,h2,h3,by rw [e]; exact all⟩

theorem codes_read {b : ByteArray} {c : Command} {out} (h : readDataInCode b c = .ok out) :
    ∃ start size table, field c.data 8 4 = .ok start ∧ field c.data 12 4 = .ok size ∧ slice b start size = .ok table ∧ 8 ∣ table.size ∧ out.toList.length = table.size/8 ∧
      ∀ (i : Nat) (x : DataInCode), out.toList[i]? = some x → field table (8*i) 4 = .ok x.address ∧ field table (8*i+4) 2 = .ok x.length ∧ field table (8*i+6) 2 = .ok x.kind := by
  unfold readDataInCode at h
  obtain ⟨start,h1,h⟩ := bind_ok.mp h
  obtain ⟨size,h2,h⟩ := bind_ok.mp h
  obtain ⟨table,h3,h⟩ := bind_ok.mp h
  obtain ⟨_,whole,h⟩ := bind_ok.mp h
  obtain ⟨long,each⟩ := array_mapM_ok h
  refine ⟨start,size,table,h1,h2,h3,Nat.dvd_of_mod_eq_zero (by simpa using require_ok.mp whole),by simpa using long,fun i x hx => ?_⟩
  have lt : i < table.size/8 := by have := (List.getElem?_eq_some_iff.mp hx).1; simp at long this; omega
  obtain ⟨y,hy,run⟩ := each i i (by simp [lt])
  obtain rfl : y = x := by rw [Array.getElem?_toList] at hx; rw [hx] at hy; cases hy; rfl
  obtain ⟨a,ha,run⟩ := bind_ok.mp run
  obtain ⟨b,hb,run⟩ := bind_ok.mp run
  obtain ⟨c,hc,run⟩ := bind_ok.mp run
  cases run
  exact ⟨ha,hb,hc⟩

/-- `n` words from `p` on, each with its zero. -/
inductive Worded (d : ByteArray) : Nat → Nat → List String → Prop
  | nil {p} : Worded d 0 p []
  | cons {n p w l} (one : name d p d.size = .ok w) (more : Worded d n (findZero d p d.size+1) l) : Worded d (n+1) p (w :: l)

theorem option_loop {d : ByteArray} : ∀ (l : List Nat) (p : Nat) (words : List String) (r : Nat × List String),
    forIn (m := Result) l (p,words) (fun _ s => do
      let w ← name d s.1 d.size
      pure (.yield (findZero d s.1 d.size+1,w :: s.2))) = .ok r → ∃ more, Worded d l.length p more ∧ r.2 = more.reverse ++ words
  | [], p, places, r, h => by cases h; exact ⟨[],.nil,by simp⟩
  | x :: l, p, places, r, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s,step,h⟩ := bind_ok.mp h
    obtain ⟨w,one,step⟩ := bind_ok.mp step
    cases step
    obtain ⟨more,all,e⟩ := option_loop l _ _ r h
    exact ⟨w :: more,.cons one all,by rw [e]; simp⟩

theorem option_read {c : Command} {out} (h : readOption c = .ok out) : ∃ count, field c.data 8 4 = .ok count ∧ Worded c.data count 12 out := by
  unfold readOption at h
  obtain ⟨count,h1,h⟩ := bind_ok.mp h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at h
  obtain ⟨r,loop,h⟩ := bind_ok.mp h
  cases h
  obtain ⟨more,all,e⟩ := option_loop _ _ _ r (by simpa using loop)
  simp at all e
  exact ⟨count,h1,by rw [e]; simpa using all⟩

/-- The platform of a command, if it names one. -/
def platformOf (arch : Arch) (c : Command) : Result (Option Platform) :=
  if c.code == buildVersion then do return some ⟨← field c.data 8 4,← field c.data 12 4,← field c.data 16 4⟩
  else if let some id := oldPlatform c.code then do
    return some ⟨if arch == .x64 && id != 1 then id+5 else id,← field c.data 8 4,← field c.data 12 4⟩
  else return none

/-- The platforms of commands, in order. -/
inductive Platformed (arch : Arch) : List Command → List Platform → Prop
  | nil : Platformed arch [] []
  | skip {c l ps} (none_ : platformOf arch c = .ok none) (more : Platformed arch l ps) : Platformed arch (c :: l) ps
  | cons {c l p ps} (one : platformOf arch c = .ok (some p)) (more : Platformed arch l ps) : Platformed arch (c :: l) (p :: ps)

theorem platforms_read {h : Header} {out} (run : h.platforms = .ok out) : Platformed h.arch h.commands.toList out := by
  unfold Header.platforms at run
  obtain ⟨r,loop,run⟩ := bind_ok.mp run
  cases run
  rw [← Array.forIn_toList] at loop
  have go : ∀ (l : List Command) (found r : List Platform), forIn (m := Result) l found (fun c found => do
      match ← platformOf h.arch c with
      | some p => pure (.yield (p :: found))
      | none => pure (.yield found)) = .ok r → ∃ more, Platformed h.arch l more ∧ r = more.reverse ++ found := by
    intro l
    induction l with
    | nil => intro found r e; cases e; exact ⟨[],.nil,rfl⟩
    | cons c l ih =>
      intro found r e
      rw [List.forIn_cons] at e
      obtain ⟨s,step,e⟩ := bind_ok.mp e
      obtain ⟨o,one,step⟩ := bind_ok.mp step
      cases o with
      | none =>
        cases step
        obtain ⟨more,all,e⟩ := ih _ _ e
        exact ⟨more,.skip one all,e⟩
      | some p =>
        cases step
        obtain ⟨more,all,e⟩ := ih _ _ e
        exact ⟨p :: more,.cons one all,by rw [e]; simp⟩
  obtain ⟨more,all,e⟩ := go h.commands.toList [] r (by
    rw [← loop]
    congr 1
    funext c found
    unfold platformOf
    split
    · simp only [bind_assoc,pure_bind]
    · cases e : oldPlatform c.code with
      | some id => simp only [bind_assoc,pure_bind]
      | none => rfl)
  rw [e]; simpa using all

end MachoLink.Bald
