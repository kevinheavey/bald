import PeLinkBald

/-! What it takes that a linker keeps everything a program needs (`Keeps`), in terms of what Bald's garbage collector marks. See
clanker-docs/pe-link-claim.md.

`Marked` says of Bald's records what stays, as `Assigned` says where it goes. `Marked.Closed` is what the walk makes true: whatever stays leads
only to what stays. `Marked.Roots` says what has to stay from the start. `Marked.keeps` proves the stage from the two. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr
open Std

/-- **What stays,** by Bald's records. A section counts only if something reaches it. Bald also writes debug information, which may
mention functions that are gone. The rows of `.pdata` and the resources count here, though they get no place of their own (`Link.remade`). -/
structure Marked where
  /-- By object and number. -/
  part : Nat → Nat → Bool
  /-- Tentative storage, by the object and the row of the definition that counts. -/
  common : Nat → Nat → Bool
  slot : String → Bool
  jump : String → Bool
  cell : String → Bool
  made : String → Bool
  own : Nat → Bool

/-- The linker fills in fields for these itself, and they have no place. -/
def Sense.filled (m : Machine) : Sense → Bool
  | .made name => m == .i386 && ["___safe_se_handler_table","___safe_se_handler_count"].contains name
  | _ => false

/-- The linker sorts the exception rows of all files and joins their resources, so such a section has no place of its own. -/
def Link.remade (l : Link) (s : Section) : Bool := isRows l.options.job s.name || s.name == ".rsrc" || s.name.startsWith ".rsrc$"

namespace Marked

/-- What this stands for stays, if it is a place. -/
def Has (m : Marked) (x : Selected) : Sense → Prop
  | .symbol o k => ∀ b s, x.file o = some b → b.symbols[k]? = some s → match s.location with
    | .inside n => m.part o n = true
    | .common => m.common o k = true
    | _ => True
  | .slot name => m.slot name = true
  | .jump name => m.jump name = true
  | .data inner => m.Has x inner
  | .cell name => m.cell name = true
  | .number _ => True
  | .made name => m.made name = true
  | .own n => m.own n = true

/-- **How the marks stand for the things of the claim.** Those have a place each. -/
structure Fits (m : Marked) (x : Selected) (l : Link) (kept : Thing → Bool) : Prop where
  part : ∀ (f o : Nat) (b : ObjectFile) (n : Nat) (s : Section), x.object f = some o → x.file o = some b → b.sections[n]? = some s →
    l.remade s = false → l.slotOf f n = none → kept (.part f n) = m.part o n
  slotted : ∀ (f o : Nat) (b : ObjectFile) (n : Nat), x.object f = some o → x.file o = some b → n < b.sections.size →
    (l.slotOf f n).isSome = true → kept (.slot f n) = m.part o n
  common : ∀ (f o : Nat) (b p : ObjectFile) (k : Nat) (s t : Symbol) (n : Nat), x.object f = some o → x.file o = some b → l.object? f = some p →
    p.symbols[k]? = some s → b.symbols[k]? = some t → t.location = .common → s.location = .inside n →
    kept (if (l.slotOf f n).isSome then .slot f n else .part f n) = m.common o k
  slot : ∀ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) → kept (.slot f 0) = m.slot i.symbol
  jump : ∀ (f : Nat) (i : ImportFile), l.resolved.files[f]? = some (.import i) → kept (.jump f) = m.jump i.symbol
  cell : ∀ f name, l.object? f = some (localImport l.options.machine name) → kept (.part f 0) = m.cell name
  made : ∀ name, kept (.made name) = m.made name
  own : ∀ n, kept (.part 0 n) = m.own n
  /-- Nothing else stays. -/
  parts : ∀ f n, kept (.part f n) = true → l.slotOf f n = none ∧ ∃ s, l.section? f n = some s ∧ l.remade s = false
  slots : ∀ f n, kept (.slot f n) = true → (l.slotOf f n).isSome = true
  jumps : ∀ f, kept (.jump f) = true → ∃ i, l.resolved.files[f]? = some (.import i)
  names : ∀ name, kept (.made name) = true → name ∈ madeNames.map l.options.machine.decorate

/-- **What stays leads only to what stays.** -/
structure Closed (m : Marked) (x : Selected) (machine : Machine) : Prop where
  fields : ∀ (o : Nat) (b : ObjectFile) (n : Nat) (s : Section), x.file o = some b → b.sections[n]? = some s → m.part o n = true →
    ∀ q ∈ s.fixups.toList, ∀ h, x.to o q.target = some h → h.filled machine = false → m.Has x h
  cells : ∀ name h, m.cell name = true → x.names name = some h → h.filled machine = false → m.Has x h
  jumps : ∀ name, m.jump name = true → m.slot name = true

end Marked

/-! ## The files of a link -/

/-- Every file with sections is one of Bald's objects, the linker's own, or stands for a pointer that the linker makes. What Bald doesn't
have as a section has no fields. -/
structure Link.Known (l : Link) (x : Selected) : Prop where
  file : ∀ f n s, l.section? f n = some s → (x.object f).isSome = true ∨ f = 0 ∨ ∃ name, l.object? f = some (localImport l.options.machine name)
  own : ∀ n s, l.section? 0 n = some s → s.fixups = #[]
  tentative : ∀ f o b n s, x.object f = some o → x.file o = some b → l.section? f n = some s → b.sections.size ≤ n → s.fixups = #[]
  symbols : ∀ f n s, l.section? f n = some s → ∀ q ∈ s.fixups.toList, ((l.object? f).bind (·.symbols[q.target]?)).isSome = true
  /-- Only Bald's objects have exception rows, and the lists of the C runtime are in them or are the linker's own. -/
  rows : ∀ f n s, l.section? f n = some s → isRows l.options.job s.name = true → (x.object f).isSome = true
  listed : ∀ f n s, l.section? f n = some s → listed l.options.job s.name = true →
    l.slotOf f n = none ∧ l.remade s = false ∧ (f = 0 ∨ ∃ o b, x.object f = some o ∧ x.file o = some b ∧ n < b.sections.size)

/-- What a referent is a place in. -/
def Link.Referent.thing? : Link.Referent → Option Thing
  | .place t _ | .imported t => some t
  | .number _ => none

/-- Nothing needs the place of exception rows or resources. The system finds them through the directories of the image. -/
structure Link.Apart (l : Link) : Prop where
  fields : ∀ f n s, l.section? f n = some s → ∀ q ∈ s.fixups.toList, l.remade s = false ∨ isRows l.options.job s.name = true →
    ∀ r g k s', l.referent f q.target = .ok r → r.thing? = some (.part g k) → l.section? g k = some s' → l.remade s' = false
  names : ∀ name ∈ l.wanted, ∀ g k offset s', l.named name = .ok (.place (.part g k) offset) → l.section? g k = some s' → l.remade s' = false

/-- What is used has a meaning. This is about undefined names and types of relocations that nobody knows, for which linkers have errors. -/
structure Link.Means (l : Link) (kept : Thing → Bool) : Prop where
  fields : ∀ f n s, kept (.part f n) = true → l.section? f n = some s → ∀ q ∈ s.fixups.toList, ∃ rule, l.rule? q = .ok rule ∧
    (rule.isSome = true → l.lists f q = false → ∃ to, l.referent f q.target = .ok to)
  entry : ∀ name, l.entry = some name → ∃ t offset, l.named name = .ok (.place t offset)
  exports : ∀ a ∈ l.asked, ∀ name, a.target = .inr name → ∃ t offset, l.named name = .ok (.place t offset)
  helper : l.options.delayed ≠ [] → ∃ t offset, l.named l.options.helper = .ok (.place t offset)

/-- Whether a section has to stay if any of its table does (`Member.needed`), and is in one at all. -/
structure Link.Needed (l : Link) (kept : Thing → Bool) (f : Nat) (o : ObjectFile) (n : Nat) (s : Section) : Prop where
  object : l.object? f = some o
  section_ : o.sections[n]? = some s
  listed : listed l.options.job s.name = true
  loaded : s.dropped = false ∧ s.discardable = false ∧ s.flags &&& 0x20000000 = 0
  chosen : l.resolved.discarded f o n = false
  full : s.size ≠ 0
  stays : match s.parent o.leaders with
    | some p => kept (.part f p) = true
    | none => l.fixed s = true

/-- Something of the table with this name stays. -/
def Link.Used (l : Link) (kept : Thing → Bool) (table : String) : Prop :=
  ∃ f n s, kept (.part f n) = true ∧ l.section? f n = some s ∧ listed l.options.job s.name = true ∧ tableName l.options.job s.name = table

/-- The exception rows of a function that stays. `q` is where the row at `p` names it. -/
structure Link.Row (l : Link) (kept : Thing → Bool) (f : Nat) (o : ObjectFile) (n : Nat) (s : Section) (p : Nat) (q : Fixup) : Prop where
  object : l.object? f = some o
  section_ : o.sections[n]? = some s
  rows : isRows l.options.job s.name = true
  machine : l.options.machine ≠ .i386
  chosen : l.resolved.discarded f o n = false
  named : Section.nameless s = false
  mem : q ∈ s.fixups.toList
  at_ : q.offset = p
  function : ∃ g k offset, l.referent f q.target = .ok (.place (.part g k) offset) ∧ kept (.part g k) = true

/-- How inputs write exception rows: only with addresses of sections, and with each address in full. -/
structure Link.Rowed (l : Link) : Prop where
  kinds : ∀ f o n s, l.object? f = some o → o.sections[n]? = some s → isRows l.options.job s.name = true → l.options.machine ≠ .i386 →
    l.resolved.discarded f o n = false → ∀ q ∈ s.fixups.toList, l.rule? q = l.rule? ⟨0,if l.options.machine = .arm64 then 2 else 3,0,0⟩
  places : ∀ kept f o n s p q, l.Row kept f o n s p q → ∀ q' ∈ s.fixups.toList, q'.offset = p+4 ∨ q'.offset = p+8 →
    ∃ g k offset, l.referent f q'.target = .ok (.place (.part g k) offset)

/-- **What has to stay from the start,** and with its owner. -/
structure Marked.Roots (m : Marked) (x : Selected) (l : Link) (kept : Thing → Bool) : Prop where
  named : ∀ name ∈ l.wanted, ∀ h, x.names name = some h → m.Has x h
  /-- Of a table that nothing uses, no member has to stay. -/
  listed : ∀ f i o n s, x.object f = some i → l.Needed kept f o n s → l.Used kept (tableName l.options.job s.name) → m.part i n = true
  /-- The ends of the lists of constructors. -/
  ends : ∀ o n s, l.Needed kept 0 o n s → l.Used kept (tableName l.options.job s.name) → m.own n = true
  rows : ∀ f i o n s p q, x.object f = some i → l.Row kept f o n s p q → m.part i n = true

variable {m : Marked} {x : Selected} {l : Link} {kept : Thing → Bool}

private theorem must_ok {x : Option α} {reason : String} {y : α} (h : must x reason = .ok y) : x = some y := by
  cases x <;> cases h; rfl

/-! ## What is marked is kept -/

private theorem Marked.Fits.place (hx : x.Fits l) (hm : m.Fits x l kept) {h : Sense} {t : Thing} {offset : Nat} (is : h.Is x l (.place t offset))
    (has : m.Has x h) (whole : ∀ g k s, t = .part g k → l.section? g k = some s → l.remade s = false) : kept t = true := by
  cases h with
  | symbol o k =>
    obtain ⟨f,p,s,hf,hp,hs,is⟩ := is
    obtain ⟨b,p',hb,hp',same⟩ := hx.same f o hf
    cases hp.symm.trans hp'
    obtain ⟨u,hu,_,_,kind⟩ := same.symbols k s hs
    have has := has b u hb hu
    split at is
    · cases is
    · rename_i n loc
      cases is
      rcases kind with ⟨el,ev,inside⟩ | ⟨el,ev,_⟩
      · rw [el,loc] at has
        have lt := inside n loc
        have here := Array.getElem?_eq_getElem lt
        have there : l.section? f n = some b.sections[n] := by simp [Link.section?,hp,same.sections n lt]
        by_cases slot : (l.slotOf f n).isSome = true
        · rw [ite_eq_left slot]
          exact (hm.slotted f o b n hf hb lt slot).trans has
        · rw [ite_eq_right slot]
          exact (hm.part f o b n _ hf hb here (whole f n _ (by rw [ite_eq_right slot]) there) (by simpa using slot)).trans has
      · rw [el] at has
        exact (hm.common f o b p k s u n hf hb hp hs hu el loc).trans has
    · exact is.elim
  | slot name => obtain ⟨f,i,hf,rfl,is⟩ := is; cases is; exact (hm.slot f i hf).trans has
  | jump name => obtain ⟨f,i,hf,rfl,is⟩ := is; cases is; exact (hm.jump f i hf).trans has
  | data => obtain ⟨_,is,_⟩ := is; cases is
  | cell name => obtain ⟨f,hf,is⟩ := is; cases is; exact (hm.cell f name hf).trans has
  | number => cases is
  | made name => cases is; exact (hm.made name).trans has
  | own n => cases is; exact (hm.own n).trans has

theorem Marked.Fits.sense (hx : x.Fits l) (hm : m.Fits x l kept) {h : Sense} {r : Link.Referent} (is : h.Is x l r) (has : m.Has x h)
    (whole : ∀ g k s, r.thing? = some (.part g k) → l.section? g k = some s → l.remade s = false) :
    r.Kept kept := by
  cases r with
  | number => trivial
  | place t offset => exact hm.place hx is has fun g k s e => whole g k s (by rw [e]; rfl)
  | imported t =>
    cases h with
    | data inner => obtain ⟨_,e,is⟩ := is; cases e; exact hm.place hx is has fun g k s e => whole g k s (by rw [e]; rfl)
    | symbol =>
      obtain ⟨_,_,_,_,_,_,is⟩ := is
      split at is <;> first | cases is | exact is.elim
    | slot | jump => obtain ⟨_,_,_,_,is⟩ := is; cases is
    | cell => obtain ⟨_,_,is⟩ := is; cases is
    | number | made | own => cases is

/-- A field that the linker doesn't fill in itself is for something that it doesn't fill in itself. -/
private theorem filled_not {f : Nat} {q : Fixup} {h : Sense} {r : Link.Referent} (hr : l.referent f q.target = .ok r) (is : h.Is x l r)
    (no : l.lists f q = false) : h.filled l.options.machine = false := by
  cases h with
  | made name =>
    have is : r = .place (.made name) 0 := is
    subst is
    simpa [Link.lists,hr,Sense.filled] using no
  | _ => rfl

/-- What a section leads to that Bald has reached. -/
theorem section_leads (hx : x.Fits l) (hm : m.Fits x l kept) (known : l.Known x) (apart : l.Apart) (closed : m.Closed x l.options.machine)
    {f i n : Nat} {s : Section} (hi : x.object f = some i) (hs : l.section? f n = some s) (stays : m.part i n = true)
    (kind : l.remade s = false ∨ isRows l.options.job s.name = true) {q : Fixup} (mem : q ∈ s.fixups.toList) (no : l.lists f q = false)
    {r : Link.Referent} (hr : l.referent f q.target = .ok r) : r.Kept kept := by
  obtain ⟨b,p,hb,hp,same⟩ := hx.same f i hi
  have inside : n < b.sections.size := by
    rcases Nat.lt_or_ge n b.sections.size with h | h
    · exact h
    · have := known.tentative f i b n s hi hb hs h
      simp [this] at mem
  have hs' : b.sections[n]? = some s := by
    rw [← same.sections n inside]
    simpa [Link.section?,hp] using hs
  obtain ⟨h,hto,is⟩ := hx.to_is hi hr (known.symbols f n s hs q mem)
  exact hm.sense hx is (closed.fields i b n s hb hs' stays q mem h hto (filled_not hr is no)) fun g k s' => apart.fields f n s hs q mem kind r g k s' hr

private theorem fields (hx : x.Fits l) (hm : m.Fits x l kept) (known : l.Known x) (apart : l.Apart) (means : l.Means kept)
    (closed : m.Closed x l.options.machine) : ∀ f n s, kept (.part f n) = true → l.section? f n = some s → ∀ q ∈ s.fixups.toList,
      ∃ rule, l.rule? q = .ok rule ∧ (rule.isSome = true → l.lists f q = false → ∃ to, l.referent f q.target = .ok to ∧ to.Kept kept) := by
  intro f n s stays hs q mem
  obtain ⟨rule,hr,means⟩ := means.fields f n s stays hs q mem
  refine ⟨rule,hr,fun does no => ?_⟩
  obtain ⟨to,ht⟩ := means does no
  refine ⟨to,ht,?_⟩
  obtain ⟨slot,s',hs',whole⟩ := hm.parts f n stays
  cases hs.symm.trans hs'
  have some_ : s.fixups ≠ #[] := by rintro e; simp [e] at mem
  rcases known.file f n s hs with at_ | rfl | ⟨name,hp⟩
  · obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp at_
    obtain ⟨b,p,hb,hp,same⟩ := hx.same f i hi
    have inside : n < b.sections.size := by
      rcases Nat.lt_or_ge n b.sections.size with h | h
      · exact h
      · exact absurd (known.tentative f i b n s hi hb hs h) some_
    have here : b.sections[n]? = some s := by
      rw [← same.sections n inside]
      simpa [Link.section?,hp] using hs
    exact section_leads hx hm known apart closed hi hs ((hm.part f i b n s hi hb here whole slot).symm.trans stays) (.inl whole) mem no ht
  · exact absurd (known.own n s hs) some_
  · have e : n = 0 ∧ q.target = 1 := by
      have hs : (localImport l.options.machine name).sections[n]? = some s := by simpa [Link.section?,hp] using hs
      cases n with
      | zero =>
        cases hs
        exact ⟨rfl,by rw [List.mem_singleton.mp mem]⟩
      | succ => simp [localImport] at hs
    obtain ⟨rfl,one⟩ := e
    have ht' := ht
    rw [one] at ht
    obtain ⟨h,hn,is⟩ := (hx.cells f name hp).2 to ht
    exact hm.sense hx is (closed.cells name h ((hm.cell f name hp).symm.trans stays) hn (filled_not (q := q) (one ▸ ht) is no))
      fun g k s' => apart.fields f 0 s hs q mem (.inl whole) to g k s' ht'

/-! ## Tables -/

/-- What a loop over a list makes true of its state, if each step keeps it so. -/
private theorem forIn_keeps {α β : Type} {P : β → Prop} {f : α → β → Id (ForInStep β)} : ∀ {xs : List α} {b : β}, P b →
    (∀ a ∈ xs, ∀ b, P b → P (f a b).run.value) → P (forIn xs b f).run
  | [], _, h, _ => h
  | a :: xs, b, h, step => by
    rw [List.forIn_cons]
    have one := step a (.head _) b h
    change P (Id.run (match f a b with
      | .done c => pure c
      | .yield c => forIn xs c f))
    change P (ForInStep.value (f a b)) at one
    cases e : f a b with
    | done c => rw [e] at one; exact one
    | yield c => rw [e] at one; exact forIn_keeps one fun a mem => step a (.tail _ mem)

/-- A member of a table has to stay, or stays. -/
private structure Good (l : Link) (kept : Thing → Bool) (table : String) (p : Member) : Prop where
  stays : kept (.part p.file p.number) = true ∨ ∃ o, l.Needed kept p.file o p.number p.section_
  section_ : l.section? p.file p.number = some p.section_
  listed : listed l.options.job p.section_.name = true
  table : tableName l.options.job p.section_.name = table

private theorem insert_good {out : HashMap String (List Member)} (ok : ∀ (name : String) (ps : List Member), out[name]? = some ps → ∀ p ∈ ps, Good l kept name p) {p : Member}
    {key : String} (good : Good l kept key p) : ∀ (name : String) (ps : List Member), (out.insert key (p :: out.getD key []))[name]? = some ps → ∀ p ∈ ps, Good l kept name p := by
  intro name ps h p' hp
  rw [HashMap.getElem?_insert] at h
  split at h
  · cases h
    rename_i same
    have same : key = name := by simpa using same
    subst same
    rcases List.mem_cons.mp hp with rfl | hp
    · exact good
    · rw [HashMap.getD_eq_getD_getElem?] at hp
      cases old : out[key]? with
      | none => simp [old] at hp
      | some ps => exact ok _ ps old p' (by simpa [old] using hp)
  · exact ok name ps h p' hp

private theorem member {t : String × List Member} (mem : t ∈ (l.tablesOf kept).toList) : ∀ p ∈ t.2, Good l kept t.1 p := by
  let P : HashMap String (List Member) → Prop := fun out => ∀ (name : String) (ps : List Member), out[name]? = some ps → ∀ p ∈ ps, Good l kept name p
  suffices P (l.tablesOf kept) from this t.1 t.2 (HashMap.mem_toList_iff_getElem?_eq_some.mp mem)
  unfold Link.tablesOf
  refine forIn_keeps (P := P) (by intro _ _ h; simp at h) fun f _ out ok => ?_
  split
  case h_2 => exact ok
  rename_i o ho
  split
  · exact ok
  simp only [Id.run_bind,Id.run_pure]
  refine forIn_keeps (P := P) ok fun n _ out ok => ?_
  split
  case h_2 => exact ok
  rename_i s hs
  split
  · exact ok
  rename_i no
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Bool.not_eq_true',Bool.not_eq_false] at no
  obtain ⟨⟨⟨dropped,_⟩,isListed⟩,chosen⟩ := no
  split <;> rename_i parent <;> split
  · exact ok
  · rename_i needed
    refine insert_good ok ⟨?_,by simp [Link.section?,ho,hs],isListed,rfl⟩
    cases stays : kept (.part f n) with
    | true => exact .inl rfl
    | false =>
      simp only [stays,Bool.not_false,Bool.and_true,Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,Bool.or_eq_false_iff,bne_iff_ne,bne_eq_false_iff_eq] at needed
      exact .inr ⟨o,ho,hs,isListed,⟨dropped,needed.1.2⟩,chosen,needed.1.1,by rw [parent]; exact needed.2⟩
  · exact ok
  · rename_i needed
    refine insert_good ok ⟨?_,by simp [Link.section?,ho,hs],isListed,rfl⟩
    cases stays : kept (.part f n) with
    | true => exact .inl rfl
    | false =>
      simp only [stays,Bool.not_false,Bool.and_true,Bool.not_eq_true',Bool.not_eq_false,Bool.and_eq_true,Bool.or_eq_false_iff,bne_iff_ne,bne_eq_false_iff_eq] at needed
      exact .inr ⟨o,ho,hs,isListed,⟨dropped,needed.1.2⟩,chosen,needed.1.1,by rw [parent]; exact needed.2⟩

private theorem tables (hm : m.Fits x l kept) (known : l.Known x) (hx : x.Fits l) (roots : m.Roots x l kept) :
    ∀ t ∈ (l.tablesOf kept).toList, (∃ m ∈ t.2, kept (.part m.file m.number) = true) → ∀ p ∈ t.2, kept (.part p.file p.number) = true := by
  intro _ mem ⟨u,hu,there⟩ p hp
  have good := member mem p hp
  have other := member mem u hu
  have used : l.Used kept (tableName l.options.job p.section_.name) :=
    ⟨_,_,_,there,other.section_,other.listed,other.table.trans good.table.symm⟩
  refine good.stays.elim id fun ⟨o,needed⟩ => ?_
  have hs := good.section_
  obtain ⟨slot,whole,own | ⟨i,b,hi,hb,inside⟩⟩ := known.listed _ _ _ hs needed.listed
  · rw [own,hm.own]
    exact roots.ends o p.number _ (own ▸ needed) used
  · obtain ⟨b',o',hb',ho',same⟩ := hx.same _ i hi
    cases hb.symm.trans hb'
    cases needed.object.symm.trans ho'
    rw [hm.part _ i b _ _ hi hb ((same.sections _ inside).symm.trans needed.section_) whole slot]
    exact roots.listed _ i o _ _ hi needed used

/-! ## Exception rows

The stage asks for rows in some layout. Any layout does whose addresses are large enough that no distance leads below zero. -/

private def things (l : Link) : List Thing :=
  ((List.range l.resolved.files.size).flatMap fun f => Thing.slot f 0 :: Thing.jump f ::
    (List.range ((l.object? f).elim 0 (·.sections.size))).flatMap fun n => [.part f n,.slot f n]) ++
    (madeNames.map l.options.machine.decorate).map .made

private theorem file_lt {f : Nat} {y : Loaded} (h : l.resolved.files[f]? = some y) : f < l.resolved.files.size :=
  (Array.getElem?_eq_some_iff.mp h).1

private theorem object_file {f : Nat} {o : ObjectFile} (h : l.object? f = some o) : l.resolved.files[f]? = some (.object o) := by
  unfold Link.object? at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

private theorem slot_there {f n : Nat} (h : (l.slotOf f n).isSome = true) : f < l.resolved.files.size ∧
    (n = 0 ∨ ∃ o, l.object? f = some o ∧ n < o.sections.size) := by
  unfold Link.slotOf at h
  split at h
  · rename_i o e
    refine ⟨file_lt e,.inr ⟨o,by simp [Link.object?,e],?_⟩⟩
    cases hs : o.sections[n]? with
    | none => simp [hs] at h
    | some => exact (Array.getElem?_eq_some_iff.mp hs).1
  · split at h
    · rename_i e
      refine ⟨file_lt e,.inl ?_⟩
      split at h
      · assumption
      · cases h
    · cases h

private theorem known_thing (hm : m.Fits x l kept) {t : Thing} (h : kept t = true) : t ∈ things l := by
  have section_ : ∀ {f n o}, l.object? f = some o → n < o.sections.size → Thing.part f n ∈ things l ∧ Thing.slot f n ∈ things l := by
    intro f n o ho lt
    have : ∀ t ∈ [Thing.part f n,.slot f n], t ∈ things l := fun t mem =>
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (file_lt (object_file ho)),.tail _ (.tail _
        (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by simpa [ho] using lt),mem⟩))⟩)
    exact ⟨this _ (.head _),this _ (.tail _ (.head _))⟩
  cases t with
  | part f n =>
    obtain ⟨_,s,hs,_⟩ := hm.parts f n h
    obtain ⟨o,ho,hs⟩ := Option.bind_eq_some_iff.mp hs
    exact (section_ ho (Array.getElem?_eq_some_iff.mp hs).1).1
  | slot f n =>
    obtain ⟨lt,rfl | ⟨o,ho,inside⟩⟩ := slot_there (hm.slots f n h)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,List.mem_range.mpr lt,.head _⟩)
    · exact (section_ ho inside).2
  | jump f =>
    obtain ⟨i,hi⟩ := hm.jumps f h
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (file_lt hi),.tail _ (.head _)⟩)
  | made name => exact List.mem_append_right _ (List.mem_map_of_mem (hm.names name h))

/-- All things at one address. -/
private def pile (ts : List Thing) (a : Nat) : Image := { place := ts.foldl (fun p t => p.insert t a) {} }

private theorem pile_at (ts : List Thing) (a : Nat) (t : Thing) : (pile ts a).at t = if t ∈ ts then some a else none := by
  have : ∀ (ts : List Thing) (p : HashMap Thing Nat), (ts.foldl (fun p t => p.insert t a) p)[t]? = if t ∈ ts then some a else p[t]? := by
    intro ts
    induction ts with
    | nil => simp
    | cons u ts ih =>
      intro p
      rw [List.foldl_cons,ih,HashMap.getElem?_insert]
      by_cases one : t ∈ ts
      · simp [one]
      · by_cases two : u = t
        · simp [two]
        · simp [one,two,Ne.symm two]
  simp [pile,Image.at,this]

/-- An addend is at most their sum. -/
private def addends (l : Link) : List Nat :=
  (List.range l.resolved.files.size).flatMap fun f => ((l.object? f).elim [] (·.sections.toList)).flatMap fun s => s.fixups.toList.map (·.addend.natAbs)

private theorem le_sum : ∀ {xs : List Nat} {n : Nat}, n ∈ xs → n ≤ xs.sum
  | _ :: xs, _, .head _ => by simp
  | _ :: xs, _, .tail _ h => Nat.le_trans (le_sum h) (by simp)

private theorem addend_le {f n : Nat} {o : ObjectFile} {s : Section} {q : Fixup} (ho : l.object? f = some o) (hs : o.sections[n]? = some s)
    (mem : q ∈ s.fixups.toList) : q.addend.natAbs ≤ (addends l).sum :=
  le_sum (List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (file_lt (object_file ho)),List.mem_flatMap.mpr
    ⟨s,by simpa [ho] using Array.mem_of_getElem? hs,List.mem_map_of_mem mem⟩⟩)

private theorem mapM_total {f : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = .ok y) → ∃ ys, xs.mapM f = .ok ys
  | [], _ => ⟨[],rfl⟩
  | x :: xs, h => by
    obtain ⟨y,hy⟩ := h x (.head _)
    obtain ⟨ys,hs⟩ := mapM_total fun z mem => h z (.tail _ mem)
    exact ⟨y :: ys,by rw [List.mapM_cons,hy]; change (xs.mapM f >>= fun ys => .ok (y :: ys)) = _; rw [hs]; rfl⟩

private theorem byOffset_mem {s : Section} {p : Nat} {q : Fixup} (h : (byOffset s)[p]? = some q) : q ∈ s.fixups.toList ∧ q.offset = p := by
  have : ∀ (qs : List Fixup) (r : HashMap Nat Fixup), (∀ (p : Nat) (q : Fixup), r[p]? = some q → q ∈ s.fixups.toList ∧ q.offset = p) → (∀ q ∈ qs, q ∈ s.fixups.toList) →
      ∀ (p : Nat) (q : Fixup), (qs.foldl (fun m q => m.insert q.offset q) r)[p]? = some q → q ∈ s.fixups.toList ∧ q.offset = p := by
    intro qs
    induction qs with
    | nil => exact fun r ok _ => ok
    | cons q qs ih =>
      intro r ok all
      refine ih _ (fun p q' h => ?_) fun q mem => all q (.tail _ mem)
      rw [HashMap.getElem?_insert] at h
      split at h
      · rename_i e; cases h; exact ⟨all q (.head _),by simpa using e⟩
      · exact ok p q' h
  unfold byOffset at h
  rw [← Array.foldl_toList] at h
  exact this _ {} (by simp) (fun _ h => h) p q h

/-- The view of an empty file, which has no functions. -/
private def blank : Output :=
  { bytes := .empty, view := default, relocations := {}, imports := {}, rows := {}, functions := {}, handlers := [], resources := [] }

private theorem extend_ge (w : Nat) : -(2^31 : Int) ≤ Reloc.extend 32 w := by unfold Reloc.extend; split <;> omega

private theorem bind_total {r : Result α} {g : α → Result β} (h : ∃ a, r = .ok a) (next : ∀ a, r = .ok a → ∃ b, g a = .ok b) :
    ∃ b, (r >>= g) = .ok b := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,next⟩ := next a h
  exact ⟨b,by rw [h]; exact next⟩

/-- Reading an address in a row fails for nothing, and finds one if what it is of stays. -/
private theorem read_total {f p a : Nat} {s : Section} {im : Image} (reason : String) (inside : p+4 ≤ s.data.size)
    (at_ : ∀ t, im.at t = if kept t = true then some a else none) (high : ∀ q ∈ s.fixups.toList, 2^31+q.addend.natAbs ≤ a)
    (to : ∀ q, (byOffset s)[p]? = some q → ∃ g k offset, l.referent f q.target = .ok (.place (.part g k) offset)) :
    ∃ y, label reason (do
        let w ← CoreLink.field s.data p 4
        let some q := (byOffset s)[p]? | return some (w,false)
        match ← l.referent f q.target with
        | .place (.part g k) offset => match im.at (.part g k) with
          | some a => do
            require (0 ≤ ((a+offset : Nat) : Int)+Reloc.extend 32 w+q.addend) "negative address"
            return some ((((a+offset : Nat) : Int)+Reloc.extend 32 w+q.addend).toNat,true)
          | none => return none
        | _ => throw "not a function") = .ok y ∧
      ((∀ q, (byOffset s)[p]? = some q → ∀ g k offset, l.referent f q.target = .ok (.place (.part g k) offset) → kept (.part g k) = true) →
        y.isSome = true) := by
  have hw : CoreLink.field s.data p 4 = .ok (Elf.number s.data p 4) := by simp [CoreLink.field,inside]
  rw [hw]
  cases hq : (byOffset s)[p]? with
  | none => exact ⟨some (_,false),rfl,fun _ => rfl⟩
  | some q =>
    have mem := (byOffset_mem hq).1
    obtain ⟨g,k,offset,ht⟩ := to q hq
    cases stays : kept (.part g k) with
    | false =>
      refine ⟨none,?_,fun all => by rw [all q rfl g k offset ht] at stays; cases stays⟩
      simp only [bind,Except.bind,ht,at_,stays]
      rfl
    | true =>
      refine ⟨some ((((a+offset : Nat) : Int)+Reloc.extend 32 (Elf.number s.data p 4)+q.addend).toNat,true),?_,fun _ => rfl⟩
      have := extend_ge (Elf.number s.data p 4)
      have := high q mem
      have low : (0 : Int) ≤ ((a+offset : Nat) : Int)+Reloc.extend 32 (Elf.number s.data p 4)+q.addend := by omega
      simp only [bind,Except.bind,ht,at_,stays,ite_true,require,low,decide_true]
      rfl

/-- Some layout gives each function that stays its rows. -/
private theorem rows (hm : m.Fits x l kept) (rowed : l.Rowed) (roots : m.Roots x l kept)
    (hx : x.Fits l) (known : l.Known x) (apart : l.Apart) (closed : m.Closed x l.options.machine) :
    ∃ x im rows, (∀ t, (Image.at im t).isSome = kept t) ∧ l.rows x im = .ok rows := by
  let a := 2^31+(addends l).sum
  let im := pile ((things l).filter kept) a
  have at_ : ∀ t, im.at t = if kept t = true then some a else none := by
    intro t
    simp only [im,pile_at,List.mem_filter]
    by_cases h : kept t = true
    · simp [h,known_thing hm h]
    · simp [h]
  refine ⟨blank,im,?_⟩
  suffices ∃ rows, l.rows blank im = .ok rows by
    obtain ⟨rows,h⟩ := this
    exact ⟨rows,fun t => by rw [at_]; cases kept t <;> simp,h⟩
  unfold Link.rows
  dsimp only
  split
  · exact ⟨_,rfl⟩
  rename_i machine
  have other : ∀ f q, l.lists f q = false := by intro f q; simp [Link.lists,machine]
  obtain ⟨r,hr⟩ : ∃ r, l.rule? ⟨0,if l.options.machine = .arm64 then 2 else 3,0,0⟩ = .ok (some r) := by
    unfold Link.rule?
    cases e : l.options.machine with
    | i386 => exact absurd e machine
    | x64 | arm64 => cases l.dialect <;> exact ⟨_,rfl⟩
  refine bind_total (mapM_total fun f _ => ?_) fun _ _ => ⟨_,rfl⟩
  split
  case h_2 => exact ⟨_,rfl⟩
  rename_i o ho
  refine bind_total (mapM_total fun n _ => ?_) fun _ _ => ⟨_,rfl⟩
  split
  case h_2 => exact ⟨_,rfl⟩
  rename_i s hs
  split
  · exact ⟨_,rfl⟩
  rename_i no
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true',Bool.not_eq_false,Bool.not_eq_true] at no
  have kinds := rowed.kinds f o n s ho hs no.1 machine no.2
  rw [hr]
  dsimp only [Except.toOption,Option.join]
  refine bind_total ⟨(),?_⟩ fun _ _ => bind_total (mapM_total fun i lt => ?_) fun _ _ => ⟨_,rfl⟩
  · have : (s.fixups.all fun q => (l.rule? q).toOption.join.all (· == r)) = true := by
      rw [Array.all_eq_true_iff_forall_mem]
      intro q mem
      rw [kinds q (Array.mem_toList_iff.mpr mem),hr]
      simp [Except.toOption]
    simp only [require]
    rw [ite_eq_left (by exact this)]
  have lt := List.mem_range.mp lt
  have high : ∀ q ∈ s.fixups.toList, 2^31+q.addend.natAbs ≤ a := fun q mem => Nat.add_le_add_left (addend_le ho hs mem) _
  split
  case h_2 => exact ⟨_,rfl⟩
  rename_i g k offset first
  obtain ⟨q,hq,to⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨mem,here⟩ := byOffset_mem hq
  split
  · exact ⟨_,rfl⟩
  rename_i there
  have stays : kept (.part g k) = true := by
    cases h : kept (.part g k) <;> simp [at_,h] at there ⊢
  generalize hz : (if l.options.machine = .arm64 then 8 else 12) = size at *
  have room : size*i+size ≤ s.data.size := by
    have := Nat.mul_div_le s.data.size size
    have := Nat.mul_le_mul_left size (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at this
    omega
  have eight : 8 ≤ size := by rw [← hz]; split <;> omega
  have twelve : l.options.machine ≠ .arm64 → size = 12 := fun h => by rw [← hz,ite_eq_right h]
  obtain ⟨y,hy,found⟩ := read_total (l := l) (f := f) (p := size*i) s!"{o.path}: {s.name}+{size*i}" (by omega) at_ high
    fun q' h => by cases hq.symm.trans h; exact ⟨g,k,offset,to⟩
  obtain ⟨⟨start,_⟩,rfl⟩ := Option.isSome_iff_exists.mp (found fun q' h g' k' _ to' => by
    cases hq.symm.trans h; rw [to] at to'; cases to'; exact stays)
  refine bind_total ⟨_,hy⟩ fun v hv => ?_
  cases hv.symm.trans hy
  dsimp only
  split
  · exact ⟨_,rfl⟩
  rename_i named
  have named : Section.nameless s = false := by simpa [blank] using named
  have row : l.Row kept f o n s (size*i) q := ⟨ho,hs,no.1,machine,no.2,named,mem,here,g,k,offset,to,stays⟩
  obtain ⟨number,hi⟩ := Option.isSome_iff_exists.mp (known.rows f n s (by simp [Link.section?,ho,hs]) no.1)
  have mine := roots.rows _ _ _ _ _ _ _ hi row
  have hs' : l.section? f n = some s := by simp [Link.section?,ho,hs]
  -- The other addresses of the row.
  have places : ∀ j, j = 4 ∨ j = 8 → ∀ q', (byOffset s)[size*i+j]? = some q' →
      ∃ g k offset, l.referent f q'.target = .ok (.place (.part g k) offset) := by
    intro j hj q' h
    obtain ⟨mem',here'⟩ := byOffset_mem h
    exact rowed.places _ _ _ _ _ _ _ row q' mem' (hj.imp (fun e => by rw [here',e]) fun e => by rw [here',e])
  have keeps : ∀ j q', (byOffset s)[size*i+j]? = some q' → ∀ g k offset, l.referent f q'.target = .ok (.place (.part g k) offset) →
      kept (.part g k) = true := by
    intro j q' h g' k' offset' to'
    have mem' := (byOffset_mem h).1
    exact section_leads hx hm known apart closed hi hs' mine (.inr no.1) mem' (other f q') to'
  obtain ⟨y4,h4,f4⟩ := read_total (l := l) (f := f) (p := size*i+4) s!"{o.path}: {s.name}+{size*i+4}" (by omega) at_ high (places 4 (.inl rfl))
  obtain ⟨⟨v4,_⟩,rfl⟩ := Option.isSome_iff_exists.mp (f4 (keeps 4))
  split
  · refine bind_total ⟨_,h4⟩ fun v hv => ?_
    cases hv.symm.trans h4
    exact ⟨_,rfl⟩
  · rename_i arm
    have := twelve arm
    obtain ⟨y8,h8,f8⟩ := read_total (l := l) (f := f) (p := size*i+8) s!"{o.path}: {s.name}+{size*i+8}" (by omega) at_ high (places 8 (.inr rfl))
    obtain ⟨⟨v8,_⟩,rfl⟩ := Option.isSome_iff_exists.mp (f8 (keeps 8))
    refine bind_total ⟨_,h4⟩ fun v hv => ?_
    cases hv.symm.trans h4
    refine bind_total ⟨_,h8⟩ fun v hv => ?_
    cases hv.symm.trans h8
    exact ⟨_,rfl⟩

/-! ## The stage -/

/-- **Bald keeps everything that a program needs,** if its marks are closed and have the roots. -/
theorem Marked.keeps (hx : x.Fits l) (hm : m.Fits x l kept) (known : l.Known x) (apart : l.Apart) (means : l.Means kept) (rowed : l.Rowed)
    (closed : m.Closed x l.options.machine) (roots : m.Roots x l kept) : Keeps l kept := by
  have root : ∀ name ∈ l.wanted, ∀ t offset, l.named name = .ok (.place t offset) → kept t = true := by
    intro name mem t offset h
    obtain ⟨held,hn,is⟩ := hx.wanted name mem _ h
    exact hm.place hx is (roots.named name mem held hn) fun g k s e => apart.names name mem g k offset s (by rw [h,e])
  exact {
    entry := fun name e => by
      obtain ⟨t,offset,h⟩ := means.entry name e
      exact ⟨t,offset,h,root name (by simp [Link.wanted,e]) t offset h⟩
    exports := fun a mem name e => by
      obtain ⟨t,offset,h⟩ := means.exports a mem name e
      refine ⟨t,offset,h,root name ?_ t offset h⟩
      have : name ∈ l.asked.filterMap (·.target.getRight?) := List.mem_filterMap.mpr ⟨a,mem,by simp [e]⟩
      simp only [Link.wanted,List.mem_append]
      exact .inl (.inl (.inr this))
    directories := fun name mem t offset h => root name (by
      simp only [Link.wanted,List.mem_append]
      exact .inl (.inr mem)) t offset h
    fields := fields hx hm known apart means closed
    jumps := fun f h => by
      obtain ⟨i,hi⟩ := hm.jumps f h
      rw [hm.slot f i hi]
      exact closed.jumps _ ((hm.jump f i hi).symm.trans h)
    late := fun f n library source _ _ late => by
      have some_ : l.options.delayed ≠ [] := by rintro e; simp [e] at late
      obtain ⟨t,offset,h⟩ := means.helper some_
      exact ⟨t,offset,h,root _ (by simp [Link.wanted,some_]) t offset h⟩
    tables := tables hm known hx roots
    rows := rows hm rowed roots hx known apart closed }

end PeLink.Meaning
