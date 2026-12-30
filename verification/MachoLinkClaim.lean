import MachoLinkMeaningFind
import MachoLinkWrite
import CoreLinkCommand

/-! What it means that a linker is correct for Mach-O: `EquivalentIf`, about whole links from the command line and
the files on the disk to the finished image. See clanker-docs/macho-link-claim.md.

What a right image is does not mention how any linker makes one. The Lean linker as a program only matters for which
links have to succeed. It meets the claim (`reference_equivalent`). -/
namespace MachoLink.Meaning
open CoreLink

/-! ## The Lean linker -/

/-- The image that the Lean linker makes. It checks each like that of any other linker. -/
def deliver (j : Job) : Result ByteArray := do
  let x ← Write.arrange (← Plan.make j)
  let b ← x.link
  let l ← Link.make j
  let _ ← label "internal error" (l.audit (fun y => .ok (l.choose y x.layout.places)) b)
  return b

/-- What a command names, as read from the disk. -/
def readJob [Disk m] (rules : Rules) (args : List String) : m Job := do
  Job.read (← Disk.lift (Options.parse (← Command.expand .llvm 16 args))) rules

/-- The same on a fixed set of files. -/
def jobOf (rules : Rules) (files : Files) (args : List String) : Result Job := (readJob rules args : Snapshot Job).run files

/-- The arguments after the program's name, and the files that a link can see. The result is the image that
the command writes, if it succeeds. -/
abbrev Linker := Files → List String → Option ByteArray

/-- The Lean linker as a function of the files. It goes by the first rules, but could go by others. -/
def reference (rules : Rules := {}) : Linker := fun files args =>
  (jobOf rules files args >>= deliver).toOption

/-! ## The claim -/

/-- What a command can select. Linkers for macOS differ on some of it (`Rules`), and each way is right. But `passedLast`
says which of two orders the linker uses to search libraries that others only pass on, because otherwise a program could
get another library than its command asks for. It is `true` for Apple's linkers and Bald, and `false` for LLD. -/
def Selects (passedLast : Bool) (files : Files) (args : List String) (l : Link) : Prop :=
  ∃ rules j, rules.lax = true ∧ rules.passedLast = passedLast ∧ jobOf rules files args = .ok j ∧ Link.make j = .ok l

/-- The claim is about commands and files that can be read. -/
def Asks (passedLast : Bool) (files : Files) (args : List String) : Prop := ∃ l, Selects passedLast files args l

/-- Two strong definitions of one name in the files that are linked. -/
def Link.Twice (l : Link) : Prop :=
  ∃ f g i k s t, (f,i) ≠ (g,k) ∧ l.symbol? f i = some s ∧ l.symbol? g k = some t ∧ s.name = t.name ∧ s.strong = true ∧ t.strong = true

/-- `bald` is correct on the links that meet `on`, apart from those that `excused` lets it refuse. -/
structure EquivalentIf (passedLast : Bool) (on : Files → List String → Prop) (excused : Files → List String → Prop) (bald : Linker) : Prop where
  /-- It links what the Lean linker links, whichever way that selects files. -/
  accepts : ∀ files args, on files args → Asks passedLast files args →
    (∀ rules : Rules, rules.lax = false → rules.passedLast = passedLast → (reference rules files args).isSome) → (bald files args).isSome ∨ excused files args
  /-- It refuses files that contradict each other. -/
  refuses : ∀ files args, on files args → Asks passedLast files args → (∀ l, Selects passedLast files args l → l.Twice) → bald files args = none
  /-- Every image that it writes is right, whether or not the Lean linker takes the command. -/
  right : ∀ files args b, on files args → Asks passedLast files args → bald files args = some b → ∃ l, Selects passedLast files args l ∧ l.Right b

/-! ## Links without contradictions do not notice `lax` -/

theorem Claim.first_of {name : String} {a b : Claim} {x} (ok : Claim.join name a b = .ok x) : Claim.first name a b = .ok x := by
  simp [Claim.first,ok]

theorem foldlM_of {f g : β → α → Result β} (step : ∀ b a c, f b a = .ok c → g b a = .ok c) :
    ∀ {l : List α} {b c : β}, l.foldlM f b = .ok c → l.foldlM g b = .ok c
  | [], _, _, h => h
  | a :: l, b, c, h => by
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨d,first,rest⟩ := bind_ok.mp h
    exact bind_ok.mpr ⟨d,step _ _ _ first,foldlM_of step rest⟩

theorem define_first {files : Array String} {file : Nat} {o : Offer Claim} {g h : Global Claim}
    (ok : CoreLink.Table.define Claim.join files file o g = .ok h) : CoreLink.Table.define Claim.first files file o g = .ok h := by
  unfold CoreLink.Table.define at ok ⊢
  split at ok
  · exact ok
  · split at ok
    · cases ok
    · rename_i joined
      simp only [Claim.first_of joined]
      exact ok

theorem put_of {f g : Global Claim → Result (Global Claim)} (step : ∀ a b, f a = .ok b → g a = .ok b) {t u : CoreLink.Table Claim}
    {name : String} (ok : t.put name f = .ok u) : t.put name g = .ok u := by
  unfold CoreLink.Table.put at ok ⊢
  split at ok
  · split at ok
    · obtain ⟨g,made,h⟩ := bind_ok.mp ok
      exact bind_ok.mpr ⟨g,step _ _ made,h⟩
    · cases ok
  · obtain ⟨g,made,h⟩ := bind_ok.mp ok
    exact bind_ok.mpr ⟨g,step _ _ made,h⟩

theorem add_first {t u : CoreLink.Table Claim} {s : Summary Claim} (ok : t.add Claim.join s = .ok u) : t.add Claim.first s = .ok u := by
  unfold CoreLink.Table.add at ok ⊢
  obtain ⟨v,offers,rest⟩ := bind_ok.mp ok
  exact bind_ok.mpr ⟨v,foldlM_of (fun _ _ _ h => put_of (fun _ _ => define_first) h) offers,rest⟩

/-- The same state, but later definitions do not count as errors. -/
def loose (c : Choosing) : Choosing := { c with lax := true }

theorem step_loose {c d : Choosing} {t : Task} {is} (strict : c.lax = false) (h : c.step t = .ok (d,is)) :
    (loose c).step t = .ok (loose d,is) ∧ d.lax = false := by
  cases t with
  | start x =>
    obtain ⟨f,read,h⟩ := bind_ok.mp h
    obtain ⟨table,added,h⟩ := bind_ok.mp h
    cases h
    simp only [strict,Bool.false_eq_true,ite_false] at added
    exact ⟨bind_ok.mpr ⟨f,read,bind_ok.mpr ⟨table,by simpa [loose] using add_first added,rfl⟩⟩,strict⟩
  | need d =>
    obtain ⟨table,added,h⟩ := bind_ok.mp h
    cases h
    exact ⟨bind_ok.mpr ⟨table,added,rfl⟩,strict⟩
  | finish =>
    simp only [Choosing.step] at h
    split at h
    · cases h
    · rename_i f outer reading
      cases h
      exact ⟨by simp [Choosing.step,loose,reading],strict⟩
  | offer name member position =>
    simp only [Choosing.step] at h
    split at h
    · rename_i have_
      cases h
      exact ⟨by simp only [Choosing.step]; rw [ite_eq_left (show (loose c).provided name position = true from have_)],strict⟩
    · rename_i have_
      cases h
      exact ⟨by simp only [Choosing.step]; rw [ite_eq_right (show ¬(loose c).provided name position = true from have_)]; rfl,strict⟩

theorem go_loose {c d : Choosing} {pool rest : Pool Task} {front back : List Task} (strict : c.lax = false)
    (h : Choosing.walk.go c pool front back = .ok (d,rest)) :
    Choosing.walk.go (loose c) pool front back = .ok (loose d,rest) ∧ d.lax = false := by
  fun_induction Walk.go Choosing.walk c pool front back with
  | case1 => cases h; unfold Walk.go; exact ⟨rfl,strict⟩
  | case2 c pool e es ih => rw [Walk.go]; exact ih strict h
  | case3 => cases h
  | case4 c pool back e front d asked ok r deep ih =>
    obtain ⟨ok,strict⟩ := step_loose strict ok
    rw [Walk.go]
    simp only [show Choosing.walk.step (loose c) e = .ok (loose d,asked) from ok,deep,ite_true]
    exact ih strict h
  | case5 _ _ _ _ _ _ _ _ _ shallow => exact absurd rfl shallow

theorem improve_loose : ∀ {fuel : Nat} {c d : Choosing} {pool : Pool Task}, c.lax = false → c.improve fuel pool = .ok d →
    (loose c).improve fuel pool = .ok (loose d) ∧ d.lax = false
  | 0, _, _, _, strict, h => by cases h; exact ⟨rfl,strict⟩
  | fuel+1, c, d, pool, strict, h => by
    unfold Choosing.improve at h ⊢
    have same : (loose c).better pool = c.better pool := rfl
    rw [same]
    split at h
    · cases h; exact ⟨rfl,strict⟩
    · obtain ⟨⟨e,rest⟩,ran,h⟩ := bind_ok.mp h
      obtain ⟨more,still⟩ := go_loose strict ran
      obtain ⟨again,last⟩ := improve_loose still h
      exact ⟨bind_ok.mpr ⟨_,more,again⟩,last⟩

theorem run_loose {start r : Resolved} {pools roots} {rules : Rules} (strict : rules.lax = false)
    (h : start.run pools roots rules = .ok r) : start.run pools roots { rules with lax := true } = .ok r := by
  unfold Resolved.run at h ⊢
  dsimp only at h ⊢
  obtain ⟨⟨c,rest⟩,ran,h⟩ := bind_ok.mp h
  obtain ⟨d,improved,h⟩ := bind_ok.mp h
  cases h
  rw [strict] at ran
  obtain ⟨ran,still⟩ := go_loose rfl ran
  refine bind_ok.mpr ⟨_,ran,?_⟩
  refine bind_ok.mpr ⟨loose d,?_,rfl⟩
  unfold Choosing.finish at improved ⊢
  dsimp only
  split at improved
  · rename_i on
    rw [ite_eq_left on]
    exact (improve_loose still improved).1
  · rename_i off
    cases improved
    rw [ite_eq_right off]

/-- Whatever `a` returns, `b` does. -/
def Under (a b : Snapshot α) : Prop := ∀ files v, a.run files = .ok v → b.run files = .ok v

theorem Under.refl (a : Snapshot α) : Under a a := fun _ _ h => h

theorem Under.bind {a b : Snapshot α} {f g : α → Snapshot β} (h : Under a b) (k : ∀ v, Under (f v) (g v)) :
    Under (a >>= f) (b >>= g) := fun files v ok => by
  obtain ⟨x,first,rest⟩ := bind_ok.mp ok
  exact bind_ok.mpr ⟨x,h _ _ first,k x _ _ rest⟩

theorem Under.lift {a b : Result α} (h : ∀ v, a = .ok v → b = .ok v) : Under (Disk.lift a) (Disk.lift b) := fun files v ok => by
  cases a with
  | error => cases ok
  | ok x => rw [h x rfl]; exact ok

theorem settle_loose {o p want loader roots} {rules : Rules} (strict : rules.lax = false) : ∀ {fuel x done needs},
    Under (Inputs.settle (m := Snapshot) o p want loader roots rules fuel x done needs)
      (Inputs.settle o p want loader roots { rules with lax := true } fuel x done needs)
  | 0, _, _, _ => Under.refl _
  | fuel+1, x, done, needs => by
    unfold Inputs.settle
    refine Under.bind (Under.refl _) fun last => ?_
    refine Under.bind (Under.lift fun _ => run_loose strict) fun r => ?_
    refine Under.bind (Under.refl _) fun s => ?_
    refine Under.bind (Under.refl _) fun next => ?_
    split
    · exact settle_loose strict
    · exact Under.refl _

theorem choose_loose {n : Job.Named} {rules : Rules} {gone} (strict : rules.lax = false) :
    Under (n.choose (m := Snapshot) rules gone) (n.choose { rules with lax := true } gone) := by
  unfold Job.Named.choose
  dsimp only
  exact Under.bind (Under.refl _) fun _ => Under.bind (settle_loose strict) fun _ => Under.refl _

theorem named_loose {o : Options} {rules : Rules} : Job.named (m := Snapshot) o { rules with lax := true } = Job.named o rules := by unfold Job.named; rfl
theorem strongly_loose {n : Job.Named} {rules : Rules} : n.strongly (m := Snapshot) { rules with lax := true } = n.strongly rules := by unfold Job.Named.strongly; rfl

theorem read_loose {o : Options} {rules : Rules} (strict : rules.lax = false) :
    Under (Job.read (m := Snapshot) o rules) (Job.read o { rules with lax := true }) := by
  unfold Job.read
  rw [named_loose]
  refine Under.bind (Under.refl _) fun n => ?_
  by_cases h : (rules.aliasStrong || !n.renames) = true
  · rw [ite_eq_left h,ite_eq_left (show (({ rules with lax := true } : Rules).aliasStrong || !n.renames) = true from h)]
    exact choose_loose strict
  · rw [ite_eq_right h,ite_eq_right (show ¬(({ rules with lax := true } : Rules).aliasStrong || !n.renames) = true from h)]
    rw [strongly_loose]
    exact Under.bind (Under.refl _) fun _ => choose_loose strict

theorem readJob_loose {rules : Rules} {args : List String} (strict : rules.lax = false) :
    Under (readJob rules args) (readJob { rules with lax := true } args) := by
  unfold readJob
  exact Under.bind (Under.refl _) fun _ => Under.bind (Under.refl _) fun _ => read_loose strict

/-! ## The Lean linker meets the claim -/

theorem deliver_right {j : Job} {b : ByteArray} (ok : deliver j = .ok b) : ∃ l, Link.make j = .ok l ∧ l.Right b := by
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨l,made,ok⟩ := bind_ok.mp ok
  obtain ⟨right,_,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨l,made,right.down⟩

/-- Files with a right image do not contradict each other. -/
theorem Link.Right.once {l : Link} {b : ByteArray} (h : l.Right b) : ¬l.Twice := by
  obtain ⟨_,_,_,_,_,_,e⟩ := h
  rintro ⟨f,g,i,k,s,t,ne,hs,ht,same,one,two⟩
  obtain ⟨c,hc,rfl,rfl⟩ := e.chosen.strong f i s hs one
  obtain ⟨d,hd,rfl,rfl⟩ := e.chosen.strong g k t ht two
  rw [same] at hc
  cases hc.symm.trans hd
  exact ne rfl

/-- What the Lean linker writes is right for the files that it selects. -/
theorem reference_job {rules : Rules} {files : Files} {args : List String} {b : ByteArray} (strict : rules.lax = false)
    (ok : reference rules files args = some b) :
    ∃ j l, jobOf { rules with lax := true } files args = .ok j ∧ Link.make j = .ok l ∧ l.Right b := by
  unfold reference at ok
  cases read : jobOf rules files args with
  | error => simp [read,bind,Except.bind,Except.toOption] at ok
  | ok j =>
    simp only [read,bind,Except.bind] at ok
    cases done : deliver j with
    | error => simp [done,Except.toOption] at ok
    | ok c =>
      simp only [done,Except.toOption,Option.some.injEq] at ok
      subst ok
      obtain ⟨l,made,right⟩ := deliver_right done
      exact ⟨j,l,readJob_loose strict _ _ read,made,right⟩

theorem reference_right {rules : Rules} {files : Files} {args : List String} {b : ByteArray} (strict : rules.lax = false)
    (ok : reference rules files args = some b) : ∃ l, Selects rules.passedLast files args l ∧ l.Right b := by
  obtain ⟨j,l,read,made,right⟩ := reference_job strict ok
  exact ⟨l,⟨{ rules with lax := true },j,rfl,rfl,read,made⟩,right⟩

/-- The Lean linker is correct on every link, and needs no excuse. -/
theorem reference_equivalent {rules : Rules} (strict : rules.lax = false) :
    EquivalentIf rules.passedLast (fun _ _ => True) (fun _ _ => False) (reference rules) where
  accepts _ _ _ _ ok := .inl (ok rules strict rfl)
  refuses files args _ _ twice := by
    cases ok : reference rules files args with
    | none => rfl
    | some b =>
      obtain ⟨l,selected,right⟩ := reference_right strict ok
      exact absurd (twice l selected) right.once
  right _ _ _ _ _ ok := reference_right strict ok

end MachoLink.Meaning
