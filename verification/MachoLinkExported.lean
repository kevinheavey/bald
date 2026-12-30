import MachoLinkBald

/-! Which rows of an export table make the stage `Exports` true, in terms of Bald's records. See clanker-docs/macho-link-claim.md.

Bald goes through the symbols of its objects and exports each that others may see (`Offering.shown`). It asks no table whether a strong
definition was chosen, since a second one is an error. Tentative storage and aliases come after that, then `-exported_symbol` and
`-unexported_symbol` select by name. `Listed` says that a list of exports is the one that results. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

/-- **What Bald knows when it collects exports**, besides `Selected.names`. -/
structure Offering where
  /-- The symbols of each object, by Bald's numbers. -/
  rows : Nat → Nat → Option Read.Row
  /-- The address of a symbol in a section, if the image has that part of the object. -/
  own : Nat → Nat → Option Nat
  /-- Whether that is the descriptor of a thread-local variable. -/
  thread : Nat → Nat → Bool
  /-- Tentative storage that other images may see. -/
  common : String → Option Nat
  /-- Tentative storage, also what they may not. -/
  storage : String → Option Nat
  /-- Names with weak definitions that are all hidden. -/
  hidden : String → Bool
  /-- Each alias, after the name that it stands for in the end. -/
  aliases : List (String × String)
  /-- Aliases that an object keeps to this image. -/
  concealed : String → Bool

/-- Whether the name stands for something in this image. -/
def Selected.defines (x : Selected) (name : String) : Bool :=
  match x.names name with
  | some (.place ..) | some (.number _) => true
  | _ => false

/-- A weak definition. Only those in a section can be weak. -/
def _root_.MachoLink.Read.Row.weak (r : Read.Row) : Bool := r.kind == 0xe && r.desc &&& 0x80 != 0
def _root_.MachoLink.Read.Row.hides (r : Read.Row) : Bool := r.type &&& 0x10 != 0

/-- What a row says of its symbol. -/
theorem _root_.MachoLink.Read.readSymbol_is {r : Read.Row} {sections : Array Section} {s : Symbol} (h : Read.readSymbol r sections = .ok s) :
    s.name = r.name ∧ s.value = r.value ∧ s.external = r.external ∧ s.hidden = r.hides ∧ s.desc = r.desc ∧
      (r.kind = 2 ↔ s.location = .absolute) ∧ (r.kind = 0xe ↔ ∃ n, s.location = .inside n) ∧
      ∀ n, s.location = .inside n → ∃ p, sections[n]? = some p := by
  unfold Read.readSymbol at h
  obtain ⟨loc,found,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases h
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  show (r.kind = 2 ↔ loc = .absolute) ∧ (r.kind = 0xe ↔ ∃ n, loc = .inside n) ∧ ∀ n, loc = .inside n → ∃ p, sections[n]? = some p
  unfold Read.symbolLocation at found
  split at found
  · rename_i k
    split at found <;> cases found <;> exact ⟨by simp [k],by simp [k],by simp⟩
  · rename_i k
    cases found
    exact ⟨by simp [k],by simp [k],by simp⟩
  · rename_i k
    cases found
    exact ⟨by simp [k],by simp [k],by simp⟩
  · rename_i k
    split at found
    · rename_i p there
      obtain ⟨_,_,found⟩ := bind_ok.mp found
      obtain ⟨_,_,found⟩ := bind_ok.mp found
      cases found
      exact ⟨by simp [k],by simp [k],by simp [there]⟩
    · cases found
  · cases found

/-- What competes for the name of a definition that is not tentative storage. -/
theorem _root_.MachoLink.Read.claim_is {r : Read.Row} {sections : Array Section} {s : Symbol} (h : Read.readSymbol r sections = .ok s)
    (ext : s.external = true) (loc : s.location = .absolute ∨ ∃ n, s.location = .inside n) :
    ∃ d, s.claim = some d ∧ d.common = none ∧ (r.kind = 0xe → d.weak = r.weak) := by
  obtain ⟨_,_,_,_,desc,abs,ins,_⟩ := Read.readSymbol_is h
  rcases loc with loc | ⟨n,loc⟩
  · have kind := abs.mpr loc
    exact ⟨_,by simp only [Symbol.claim,ext,loc]; rfl,rfl,by simp [kind]⟩
  · have kind := ins.mpr ⟨n,loc⟩
    exact ⟨_,by simp only [Symbol.claim,ext,loc]; rfl,rfl,by simp [Read.Row.weak,kind,Symbol.weak,desc]⟩

/-- What symbol `k` of object `o` stands for, and whether it is weak. -/
def Offering.meant (t : Offering) (o k : Nat) (r : Read.Row) : Option (ExportTarget × Bool) :=
  if r.kind = 2 then some (.absolute r.value,false)
  else if r.kind = 0xe then (t.own o k).map fun a => (if t.thread o k then .threadLocal a else .regular a,r.weak)
  else none

/-- Whether Bald exports the symbol, before names are selected. -/
def Offering.shows (t : Offering) (x : Selected) (o : Nat) (r : Read.Row) : Bool :=
  !r.stab && r.external && !(r.hides && !r.weak) &&
    if r.kind = 2 then x.defines r.name else !r.weak || x.names r.name == some (.place o r.value) && !t.hidden r.name

/-- What a name of this image stands for, whether or not others may see it. -/
def Offering.Is (t : Offering) (x : Selected) (name : String) (y : ExportTarget × Bool) : Prop :=
  (∃ o k r, t.rows o k = some r ∧ r.stab = false ∧ r.external = true ∧ r.name = name ∧ (r.kind = 0xe → x.names name = some (.place o r.value)) ∧
    t.meant o k r = some y) ∨ ∃ a, t.storage name = some a ∧ y = (.regular a,false)

/-- Whether the command lets others see a name. -/
def picked (o : Options) (name : String) : Bool :=
  let any := fun (ps : List String) => ps.any (Options.matches_ · name)
  if o.exported.isEmpty && o.exportedFiles.isEmpty then !any o.unexported else any o.exported

/-- **An export that Bald collects**, with its name. -/
inductive Offering.Lists (t : Offering) (x : Selected) : Export → Prop
  | symbol {o k r y} : t.rows o k = some r → t.shows x o r = true → t.meant o k r = some y → Lists t x ⟨r.name,y.1,y.2⟩
  | common {name a} : t.common name = some a → Lists t x ⟨name,.regular a,false⟩
  | alias {name real y} : (real,name) ∈ t.aliases → t.concealed name = false → t.Is x real y → Lists t x ⟨name,y.1,y.2⟩

/-- What the tables say about a link. Reading, selection and layout owe this. -/
structure Offering.Fits (t : Offering) (x : Selected) (l : Link) (im : Image) : Prop where
  apart : ∀ f g o, x.object f = some o → x.object g = some o → f = g
  /-- Each symbol is a row of an object that takes part. -/
  symbols : ∀ (f o : Nat) (p : ObjectFile) (i : Nat) (s : Symbol), x.object f = some o → l.files[f]? = some p → p.symbols[i]? = some s →
    s.external = true → ∃ k r, x.row o k = some i ∧ t.rows o k = some r
  rows : ∀ (o k : Nat) (r : Read.Row), t.rows o k = some r → r.stab = false → ∃ (f : Nat) (p : ObjectFile) (i : Nat) (s : Symbol),
    x.object f = some o ∧ l.files[f]? = some p ∧ x.row o k = some i ∧ p.symbols[i]? = some s ∧ Read.readSymbol r p.sections = .ok s
  plain : ∀ (o k i : Nat) (r : Read.Row), x.row o k = some i → t.rows o k = some r → r.stab = false
  numbered : ∀ (o k j i : Nat), x.row o k = some i → x.row o j = some i → k = j
  /-- What selection remembers of the definition that it has chosen. -/
  claims : ∀ (name : String) (c : Choice Claim) (s : Symbol), l.job.resolved.chosen name = some c → l.symbol? c.file c.symbol = some s →
    ∃ d, s.claim = some d ∧ c.claim.weak = d.weak ∧ (d.weak = false → d.common = none → c.claim.hidden = s.hidden) ∧
      (d.weak = true → (∃ n, s.location = .inside n) → c.claim.hidden = t.hidden name)
  /-- The image has a symbol exactly if it has the piece of it. -/
  places : ∀ (f o : Nat) (p : ObjectFile) (k i : Nat) (s : Symbol), x.object f = some o → l.files[f]? = some p → x.row o k = some i →
    p.symbols[i]? = some s → s.external = true → ∀ n, s.location = .inside n →
      t.own o k = (l.pieces.of l.job.resolved (.inside f n s.value)).bind im.spot ∧
      t.thread o k = (p.sections[n]?).any (·.type == 0x13)
  /-- What others see is in an object, or is tentative storage. -/
  owned : ∀ (name : String), l.job.visible name = true → ∃ d s, l.job.resolved.chosen (l.job.resolved.follow name) = some d ∧
    l.symbol? d.file d.symbol = some s ∧ (∀ n, s.location ≠ .alias n) ∧ ((∃ a b, s.location = .common a b) ∨ (x.object d.file).isSome = true)
  /-- The table of definitions has the chosen one. -/
  winners : ∀ (f o k i : Nat) (r : Read.Row), x.object f = some o → x.row o k = some i → t.rows o k = some r → r.external = true → r.kind = 0xe →
    (x.names r.name = some (.place o r.value) ↔ ∃ c, l.job.resolved.chosen r.name = some c ∧ c.file = f ∧ c.symbol = i)
  /-- An absolute symbol is the only definition of its name. Bald drops it if nothing uses it and `-dead_strip` allows that. -/
  numbers : ∀ (f o k i : Nat) (r : Read.Row), x.object f = some o → x.row o k = some i → t.rows o k = some r → r.external = true → r.kind = 2 →
    (x.defines r.name = true ∨ l.idle im r.name = true) ∧ ∃ c, l.job.resolved.chosen r.name = some c ∧ c.file = f ∧ c.symbol = i ∧ c.claim.hidden = r.hides
  commons : ∀ name c s, l.job.resolved.chosen name = some c → l.symbol? c.file c.symbol = some s → (∃ a b, s.location = .common a b) →
    t.storage name = (l.pieces.of l.job.resolved (.common name)).bind im.spot ∧ t.common name = if c.claim.hidden then none else t.storage name
  onlyCommons : ∀ name a, t.storage name = some a ∨ t.common name = some a → ∃ c s, l.job.resolved.chosen name = some c ∧
    l.symbol? c.file c.symbol = some s ∧ ∃ a b, s.location = .common a b
  concealed : ∀ name c, l.job.resolved.chosen name = some c → (l.job.resolved.aliased name).isSome = true → c.claim.hidden = t.concealed name
  aliased : ∀ n a, (n,a) ∈ t.aliases ↔ (l.job.resolved.aliased a).isSome = true ∧ n = l.job.resolved.follow a

section
variable {t : Offering} {x : Selected} {l : Link} {im : Image} {seen : Seen}

/-- What the claim expects other images to find under a name, by the definition that it leads to. -/
theorem Offering.Fits.offer (h : t.Fits x l im) {g : Global Claim} {c d : Choice Claim} {s : Symbol} {o : Nat} (some_ : g.chosen = some c)
    (chosen : l.job.resolved.chosen (l.job.resolved.follow g.name) = some d) (is : l.symbol? d.file d.symbol = some s) (claimed : s.claim.isSome = true)
    (there : x.object d.file = some o) (noResolver : ∀ f ∈ l.files.toList, f.resolvers = #[]) :
    (∀ a b, s.location ≠ .common a b) → (∀ n, s.location ≠ .alias n) →
      ∃ k r w, x.row o k = some d.symbol ∧ t.rows o k = some r ∧ (r.kind = 0xe → w = r.weak) ∧
        l.offer seen im g = (t.meant o k r).map fun y => ⟨g.name,y.1,w⟩ := by
  intro plain noAlias
  obtain ⟨p,file,at_⟩ := Option.bind_eq_some_iff.mp is
  have ext : s.external = true := by
    unfold Symbol.claim at claimed
    split at claimed
    · simp at claimed
    · rename_i e; simpa using e
  obtain ⟨k,r,row,rows⟩ := h.symbols _ _ _ _ _ there file at_ ext
  obtain ⟨f',p',i',s',there',file',row',at',read⟩ := h.rows _ _ _ rows (h.plain _ _ _ _ row rows)
  obtain rfl := h.apart _ _ _ there' there
  obtain rfl : p' = p := Option.some.inj (file'.symm.trans file)
  obtain rfl : i' = d.symbol := Option.some.inj (row'.symm.trans row)
  obtain rfl : s' = s := Option.some.inj (at'.symm.trans at_)
  refine ⟨k,r,d.claim.weak,row,rows,?_⟩
  obtain ⟨name,value,_,_,weak,abs,ins,secs⟩ := Read.readSymbol_is read
  have located : s'.location = .absolute ∨ ∃ n, s'.location = .inside n := by
    cases loc : s'.location with
    | undefined => simp [Symbol.claim,ext,loc] at claimed
    | absolute => exact .inl rfl
    | inside n => exact .inr ⟨n,rfl⟩
    | common a b => exact absurd loc (plain a b)
    | alias n => exact absurd loc (noAlias n)
  have weak_ : r.kind = 0xe → d.claim.weak = r.weak := fun kind => by
    obtain ⟨e,is_,_,weak⟩ := Read.claim_is read ext located
    obtain ⟨e',is',same,_⟩ := h.claims _ _ _ chosen is
    obtain rfl := Option.some.inj (is_.symm.trans is')
    exact same.trans (weak kind)
  refine ⟨weak_,?_⟩
  have file_ : l.job.resolved.files[d.file]? = some p' := file
  have home : l.job.resolved.home (l.job.resolved.named g.name) = Resolved.symbolHome d.file s' := by
    simp only [Resolved.named,Resolved.home,chosen,file_,Option.bind_some,at_]
  have none_ : p'.resolvers = #[] := noResolver p' (Array.mem_toList_iff.mpr (Array.mem_of_getElem? file))
  have files_ : l.files[d.file]? = some p' := file
  unfold Link.offer Link.resolve
  simp only [some_,chosen,home,Option.any_some,files_,none_,Option.bind_eq_bind,Option.bind_some]
  cases loc : s'.location with
  | common a b => exact absurd loc (plain a b)
  | alias n => exact absurd loc (noAlias n)
  | undefined => simp [Symbol.claim,ext,loc] at claimed
  | absolute =>
    have := abs.mpr loc
    simp [Resolved.symbolHome,loc,Offering.meant,this,value]
  | inside n =>
    have kind := ins.mpr ⟨n,loc⟩
    obtain ⟨own,thread⟩ := h.places _ _ _ _ _ _ there file row at_ ext n loc
    simp only [Resolved.symbolHome,loc,Offering.meant,kind,own,thread,files_,Option.bind_some]
    cases (l.pieces.of l.job.resolved (.inside d.file n s'.value)) with
    | none => simp
    | some z =>
      cases spot : im.spot z <;> simp [spot]

/-- The same for tentative storage. -/
theorem Offering.Fits.offer_common (h : t.Fits x l im) {g : Global Claim} {c d : Choice Claim} {s : Symbol} {size align : Nat} (some_ : g.chosen = some c)
    (chosen : l.job.resolved.chosen (l.job.resolved.follow g.name) = some d) (is : l.symbol? d.file d.symbol = some s)
    (loc : s.location = .common size align) (ext : s.external = true)
    (noResolver : ∀ f ∈ l.files.toList, f.resolvers = #[]) :
    l.offer seen im g = ((l.pieces.of l.job.resolved (.common s.name)).bind im.spot).map fun a => ⟨g.name,.regular a,false⟩ := by
  obtain ⟨p,file,at_⟩ := Option.bind_eq_some_iff.mp is
  have file_ : l.job.resolved.files[d.file]? = some p := file
  have files_ : l.files[d.file]? = some p := file
  have weak_ : d.claim.weak = false := by
    obtain ⟨e,is',same,_⟩ := h.claims _ _ _ chosen is
    simp only [Symbol.claim,ext,loc] at is'
    cases is'
    exact same
  have home : l.job.resolved.home (l.job.resolved.named g.name) = .common s.name := by
    simp only [Resolved.named,Resolved.home,chosen,file_,Option.bind_some,at_,Resolved.symbolHome,loc]
  have none_ : p.resolvers = #[] := noResolver p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? file))
  unfold Link.offer Link.resolve
  simp only [some_,chosen,home,Option.any_some,weak_,files_,none_,Option.bind_eq_bind,Option.bind_some]
  cases l.pieces.of l.job.resolved (.common s.name) with
  | none => simp
  | some z => cases spot : im.spot z <;> simp [spot]
/-- A symbol of a file of the link, from its row. -/
theorem Offering.Fits.symbol (h : t.Fits x l im) {o k : Nat} {r : Read.Row} (row : t.rows o k = some r) (stab : r.stab = false) :
    ∃ f p i s, x.object f = some o ∧ l.files[f]? = some p ∧ x.row o k = some i ∧ p.symbols[i]? = some s ∧ l.symbol? f i = some s ∧
      Read.readSymbol r p.sections = .ok s := by
  obtain ⟨f,p,i,s,a,b,c,d,e⟩ := h.rows _ _ _ row stab
  exact ⟨f,p,i,s,a,b,c,d,by
    have : l.job.resolved.files[f]? = some p := b
    simp [Link.symbol?,this,d],e⟩

private theorem visible_is {l : Link} {name : String} {c : Choice Claim} (chosen : l.job.resolved.chosen name = some c) :
    l.job.visible name = (!c.claim.hidden && picked l.job.options name) := by
  simp only [Job.visible,Job.shows,chosen,picked,Option.any_some]

private theorem visible_perhaps {j : Job} {name : String} (h : j.visible name = true) : j.perhaps name = true := by
  unfold Job.visible at h
  unfold Job.perhaps
  cases c : j.resolved.chosen name with
  | none => rw [c] at h; exact h
  | some c' =>
    rw [c] at h
    simp only [Option.any_some,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨.inl h.1,h.2⟩

private theorem found {l : Link} (exact : l.job.resolved.table.Exact) {name : String} {c : Choice Claim} (h : l.job.resolved.chosen name = some c) :
    ∃ g ∈ l.job.resolved.table.globals.toList, l.job.resolved.table.find? name = some g ∧ g.name = name ∧ g.chosen = some c := by
  obtain ⟨g,there,chosen⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,_,at_⟩ := Option.bind_eq_some_iff.mp there
  exact ⟨g,Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_),there,Table.find_name exact there,chosen⟩

/-- A chosen definition has the name. -/
private theorem honest {l : Link} (chosen : l.Chosen) (exact : l.job.resolved.table.Exact) {name : String} {c : Choice Claim}
    (h : l.job.resolved.chosen name = some c) : ∃ s, l.symbol? c.file c.symbol = some s ∧ s.name = name ∧ s.external = true ∧ s.claim.isSome = true := by
  obtain ⟨g,mem,_,named,is⟩ := found exact h
  have := chosen.honest g mem
  unfold Resolved.Honest at this
  rw [is] at this
  obtain ⟨s,a,b,c,d⟩ := this
  exact ⟨s,a,b.trans named,c,d⟩

private theorem claimed {s : Symbol} (ext : s.external = true) (loc : s.location = .absolute ∨ ∃ n, s.location = .inside n) : s.claim.isSome = true := by
  rcases loc with h | ⟨n,h⟩ <;> simp [Symbol.claim,ext,h]

/-- The definition of a name, from what Bald takes for it. -/
theorem Offering.Fits.is_chosen (h : t.Fits x l im) (chosen : l.Chosen) (exact : l.job.resolved.table.Exact) {name : String} {y} (is : t.Is x name y) :
    ∃ d s, l.job.resolved.chosen name = some d ∧ l.symbol? d.file d.symbol = some s ∧ s.claim.isSome = true ∧ s.name = name ∧
      (∀ n, s.location ≠ .alias n) ∧
      ((∃ o k r, x.object d.file = some o ∧ x.row o k = some d.symbol ∧ t.rows o k = some r ∧ t.meant o k r = some y ∧ ∀ a b, s.location ≠ .common a b) ∨
        (∃ a, t.storage name = some a ∧ y = (.regular a,false)) ∧ ∃ a b, s.location = .common a b) := by
  rcases is with ⟨o,k,r,row,stab,ext,rfl,place,meant⟩ | ⟨a,at_,rfl⟩
  · obtain ⟨f,p,i,s,there,file,num,at_,sym,read⟩ := h.symbol row stab
    obtain ⟨name,_,ext',_,weak,abs,ins,_⟩ := Read.readSymbol_is read
    have ext' := ext'.trans ext
    unfold Offering.meant at meant
    split at meant
    · rename_i kind
      have loc := abs.mp kind
      have claim := claimed ext' (.inl loc)
      obtain ⟨_,c,mem,rfl,rfl,_⟩ := h.numbers _ _ _ _ _ there num row ext kind
      exact ⟨c,s,mem,sym,claim,name,by simp [loc],.inl ⟨o,k,r,there,num,row,by unfold Offering.meant; rw [ite_eq_left kind]; exact meant,by simp [loc]⟩⟩
    · rename_i other
      split at meant
      · rename_i kind
        obtain ⟨n,loc⟩ := ins.mp kind
        have claim := claimed ext' (.inr ⟨n,loc⟩)
        obtain ⟨c,mem,rfl,rfl⟩ := (h.winners _ _ _ _ _ there num row ext kind).mp (place kind)
        exact ⟨c,s,mem,sym,claim,name,by simp [loc],.inl ⟨o,k,r,there,num,row,
          by unfold Offering.meant; rw [ite_eq_right other,ite_eq_left kind]; exact meant,by simp [loc]⟩⟩
      · cases meant
  · obtain ⟨c,s,mem,sym,loc⟩ := h.onlyCommons _ _ (.inl at_)
    obtain ⟨s',sym',named,_,claim⟩ := honest chosen exact mem
    obtain rfl := Option.some.inj (sym'.symm.trans sym)
    exact ⟨c,_,mem,sym,claim,named,by obtain ⟨_,_,loc⟩ := loc; simp [loc],.inr ⟨⟨a,at_,rfl⟩,loc⟩⟩

theorem follow_self {r : Resolved} {name : String} (h : r.aliased name = none) : r.follow name = name := by
  unfold Resolved.follow
  cases r.table.globals.size with
  | zero => rfl
  | succ n =>
    change (match r.aliased name with | some target => _ | none => name) = name
    simp only [h]

private theorem not_aliased {l : Link} {name : String} {c : Choice Claim} {s : Symbol} (chosen : l.job.resolved.chosen name = some c)
    (sym : l.symbol? c.file c.symbol = some s) (loc : ∀ n, s.location ≠ .alias n) : l.job.resolved.aliased name = none := by
  obtain ⟨p,file,at_⟩ := Option.bind_eq_some_iff.mp sym
  simp only [Resolved.aliased,chosen,file,at_,Option.bind_eq_bind,Option.bind_some]

/-- What a name stands for is what the claim lets others find under it, and under its aliases. -/
theorem Offering.Fits.is_offered (h : t.Fits x l im) (chosen : l.Chosen) (exact : l.job.resolved.table.Exact)
    (noResolver : ∀ f ∈ l.files.toList, f.resolvers = #[]) {g : Global Claim} (some_ : g.chosen.isSome = true) {y}
    (is : t.Is x (l.job.resolved.follow g.name) y) :
    ∃ w, l.offer seen im g = some ⟨g.name,y.1,w⟩ ∧ (w = y.2 ∨ (∃ v, y.1 = .absolute v) ∧ y.2 = false) := by
  obtain ⟨c,some_⟩ := Option.isSome_iff_exists.mp some_
  obtain ⟨d,s,mem,sym,claim,name,noAlias,⟨o,k,r,there,num,row,meant,plain⟩ | ⟨⟨a,at_,rfl⟩,_,_,loc⟩⟩ := h.is_chosen chosen exact is
  · have ext : s.external = true := by
      cases e : s.external with
      | true => rfl
      | false => simp [Symbol.claim,e] at claim
    obtain ⟨k',r',w,num',row',weak,offer⟩ := h.offer (seen := seen) some_ mem sym claim there noResolver plain noAlias
    obtain rfl := h.numbered _ _ _ _ num num'
    obtain rfl := Option.some.inj (row.symm.trans row')
    refine ⟨w,by rw [offer,meant]; rfl,?_⟩
    unfold Offering.meant at meant
    split at meant
    · cases meant; exact .inr ⟨⟨_,rfl⟩,rfl⟩
    · split at meant
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp meant
        exact .inl (weak ‹_›)
      · cases meant
  · have ext : s.external = true := by
      cases e : s.external with
      | true => rfl
      | false => simp [Symbol.claim,e] at claim
    have offer := h.offer_common (seen := seen) some_ mem sym loc ext noResolver
    exact ⟨false,by rw [offer,name,← (h.commons _ _ _ mem sym ⟨_,_,loc⟩).1,at_]; rfl,.inl rfl⟩

/-- **Everything that Bald collects is what the claim wants under that name.** -/
theorem Offering.Fits.lists_true (h : t.Fits x l im) (chosen : l.Chosen) (exact : l.job.resolved.table.Exact)
    (noResolver : ∀ f ∈ l.files.toList, f.resolvers = #[]) {e : Export} (lists : t.Lists x e) (pick : picked l.job.options e.name = true) :
    ∃ g ∈ l.job.resolved.table.find? e.name, l.job.visible g.name = true ∧ ∃ o ∈ l.offer seen im g, Link.Same o e := by
  suffices ∃ c y, l.job.resolved.chosen e.name = some c ∧ c.claim.hidden = false ∧ t.Is x (l.job.resolved.follow e.name) y ∧
      e = ⟨e.name,y.1,y.2⟩ by
    obtain ⟨c,y,mem,shown,is,eq⟩ := this
    obtain ⟨g,_,find,name,some_⟩ := found exact mem
    refine ⟨g,find,?_,?_⟩
    · rw [name,visible_is mem,shown,pick]; rfl
    · obtain ⟨w,offer,same⟩ := h.is_offered (g := g) (seen := seen) chosen exact noResolver (by rw [some_]; rfl) (by rw [name]; exact is)
      refine ⟨_,offer,?_⟩
      rw [name,eq]
      rcases same with rfl | ⟨⟨v,abs⟩,weak⟩
      · exact .inl rfl
      · exact .inr ⟨by simp [abs],by rw [weak]⟩
  cases lists with
  | @symbol o k r y row shows meant =>
    simp only [Offering.shows,Bool.and_eq_true,Bool.not_eq_true'] at shows
    obtain ⟨⟨⟨stab,ext⟩,open_⟩,shows⟩ := shows
    obtain ⟨f,p,i,s,there,_,num,_,sym,read⟩ := h.symbol row stab
    obtain ⟨name,_,ext',hid,weak,abs,ins,_⟩ := Read.readSymbol_is read
    have ext' := ext'.trans ext
    -- The definition that was chosen is this one.
    obtain ⟨c,mem,shown⟩ : ∃ c, l.job.resolved.chosen r.name = some c ∧ c.claim.hidden = false ∧ c.file = f ∧ c.symbol = i := by
      cases w : r.weak with
      | false =>
        by_cases kind : r.kind = 2
        · obtain ⟨_,c,mem,file,sym_,hidden⟩ := h.numbers _ _ _ _ _ there num row ext kind
          exact ⟨c,mem,by rw [hidden]; simpa [w] using open_,file,sym_⟩
        have kind : r.kind = 0xe := by
          unfold Offering.meant at meant
          rw [ite_eq_right kind] at meant
          split at meant
          · assumption
          · cases meant
        obtain ⟨d,is,common,weak⟩ := Read.claim_is read ext' (.inr (ins.mp kind))
        have weak := weak kind
        have strong : s.strong = true := by simp [Symbol.strong,is,common,weak,w]
        obtain ⟨c,mem,rfl,rfl⟩ := chosen.strong _ _ _ sym strong
        rw [name] at mem
        refine ⟨c,mem,?_,rfl,rfl⟩
        obtain ⟨d',is',_,seen_,_⟩ := h.claims _ _ _ mem sym
        obtain rfl := Option.some.inj (is.symm.trans is')
        rw [seen_ (weak.trans w) common,hid]
        simpa [w] using open_
      | true =>
        have kind : r.kind = 0xe := by
          have := w
          simp only [Read.Row.weak,Bool.and_eq_true,beq_iff_eq] at this
          exact this.1
        rw [ite_eq_right (by omega),w] at shows
        simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at shows
        obtain ⟨c,mem,rfl,rfl⟩ := (h.winners _ _ _ _ _ there num row ext kind).mp shows.1
        obtain ⟨d,is,_,weak⟩ := Read.claim_is read ext' (.inr (ins.mp kind))
        have weak := weak kind
        obtain ⟨d',is',_,_,seen_⟩ := h.claims _ _ _ mem sym
        obtain rfl := Option.some.inj (is.symm.trans is')
        exact ⟨c,mem,(seen_ (weak.trans w) (ins.mp kind)).trans shows.2,rfl,rfl⟩
    obtain ⟨shown,rfl,rfl⟩ := shown
    have is : t.Is x r.name y :=
      .inl ⟨o,k,r,row,stab,ext,rfl,fun kind => (h.winners _ _ _ _ _ there num row ext kind).mpr ⟨c,mem,rfl,rfl⟩,meant⟩
    have self : l.job.resolved.follow r.name = r.name := by
      obtain ⟨_,_,mem',sym',_,_,noAlias,_⟩ := h.is_chosen chosen exact is
      exact follow_self (not_aliased mem' sym' noAlias)
    exact ⟨c,y,mem,shown,by rw [self]; exact is,rfl⟩
  | @common name a at_ =>
    obtain ⟨c,s,mem,sym,loc⟩ := h.onlyCommons _ _ (.inr at_)
    obtain ⟨_,rule⟩ := h.commons _ _ _ mem sym loc
    have open_ : c.claim.hidden = false := by
      cases hid : c.claim.hidden with
      | false => rfl
      | true => simp [rule,hid] at at_
    simp only [rule,open_,Bool.false_eq_true,ite_false] at at_
    have self : l.job.resolved.follow name = name := by
      obtain ⟨_,_,loc⟩ := loc
      exact follow_self (not_aliased mem sym (by simp [loc]))
    exact ⟨c,(.regular a,false),mem,open_,by rw [self]; exact .inr ⟨a,at_,rfl⟩,rfl⟩
  | @alias name real y mem open_ is =>
    obtain ⟨some_,rfl⟩ := (h.aliased _ _).mp mem
    obtain ⟨target,is_⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨c,mem,_⟩ := Option.bind_eq_some_iff.mp is_
    exact ⟨c,y,mem,(h.concealed _ _ mem some_).trans open_,is,rfl⟩

/-- **And it leaves nothing out.** -/
theorem Offering.Fits.lists_all (h : t.Fits x l im) (chosen : l.Chosen) (exact : l.job.resolved.table.Exact)
    (noResolver : ∀ f ∈ l.files.toList, f.resolvers = #[])
    {g : Global Claim} (mem : g ∈ l.job.resolved.table.globals.toList) (visible : l.job.visible g.name = true) {e : Export}
    (offer : l.offer seen im g = some e) : (∃ e', t.Lists x e' ∧ picked l.job.options e'.name = true ∧ e'.name = e.name ∧ Link.Same e e') ∨
      (e.target matches .absolute _) = true ∧ l.idle im g.name = true := by
  by_cases idle : (e.target matches .absolute _) = true ∧ l.idle im g.name = true
  · exact .inr idle
  refine .inl ?_
  -- Something is found, so there is a definition.
  obtain ⟨c,some_⟩ : ∃ c, g.chosen = some c := by
    cases some_ : g.chosen with
    | some c => exact ⟨c,rfl⟩
    | none => simp [Link.offer,some_] at offer
  have there : l.job.resolved.chosen g.name = some c := by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    have find : l.job.resolved.table.find? g.name = some g := by
      have := (exact g.name i).mpr ⟨g,by simpa using at_,rfl⟩
      unfold Table.find?
      rw [this]
      simpa using at_
    simp [Resolved.chosen,find,some_]
  rw [visible_is there] at visible
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at visible
  obtain ⟨shown,pick⟩ := visible
  suffices ∃ y, t.Lists x ⟨g.name,y.1,y.2⟩ ∧ t.Is x (l.job.resolved.follow g.name) y by
    obtain ⟨y,lists,is⟩ := this
    obtain ⟨w,offer',same⟩ := h.is_offered (seen := seen) chosen exact noResolver (by simp [some_]) is
    obtain rfl := Option.some.inj (offer'.symm.trans offer)
    refine ⟨_,lists,pick,rfl,?_⟩
    rcases same with rfl | ⟨⟨v,abs⟩,weak⟩
    · exact .inl rfl
    · exact .inr ⟨by simp [abs],by rw [weak]⟩
  obtain ⟨d,s,mem',sym,noAlias,home⟩ := h.owned g.name (by rw [visible_is there,shown,pick]; rfl)
  obtain ⟨s',sym',name,ext,claim⟩ := honest chosen exact mem'
  obtain rfl := Option.some.inj (sym'.symm.trans sym)
  -- An alias is listed as one.
  have aliased : (l.job.resolved.aliased g.name).isSome = true → ∀ y, t.Is x (l.job.resolved.follow g.name) y → t.Lists x ⟨g.name,y.1,y.2⟩ :=
    fun some_ y is => .alias ((h.aliased _ _).mpr ⟨some_,rfl⟩) ((h.concealed _ _ there some_).symm.trans shown) is
  have direct : l.job.resolved.aliased g.name = none → l.job.resolved.follow g.name = g.name ∧ d = c := fun none_ => by
    have self := follow_self none_
    rw [self,there] at mem'
    exact ⟨self,(Option.some.inj mem').symm⟩
  by_cases common : ∃ a b, s'.location = .common a b
  · obtain ⟨a,b,loc⟩ := common
    have found := h.offer_common (seen := seen) some_ mem' sym loc ext noResolver
    obtain ⟨storage,open_⟩ := h.commons _ _ _ mem' sym ⟨a,b,loc⟩
    rw [found,name,← storage] at offer
    obtain ⟨at_,is_,_⟩ := Option.map_eq_some_iff.mp offer
    refine ⟨(.regular at_,false),?_,.inr ⟨at_,is_,rfl⟩⟩
    cases al : l.job.resolved.aliased g.name with
    | some _ => exact aliased (by simp [al]) _ (.inr ⟨at_,is_,rfl⟩)
    | none =>
      obtain ⟨self,rfl⟩ := direct al
      rw [self] at open_ is_
      exact .common (by rw [open_,shown]; simpa using is_)
  · have plain : ∀ a b, s'.location ≠ .common a b := fun a b e => common ⟨a,b,e⟩
    obtain ⟨o,obj⟩ := Option.isSome_iff_exists.mp (home.resolve_left common)
    have located : s'.location = .absolute ∨ ∃ n, s'.location = .inside n := by
      cases loc : s'.location with
      | undefined => simp [Symbol.claim,ext,loc] at claim
      | absolute => exact .inl rfl
      | inside n => exact .inr ⟨n,rfl⟩
      | common a b => exact absurd loc (plain a b)
      | alias n => exact absurd loc (noAlias n)
    obtain ⟨k,r,_,num,row,_,found⟩ := h.offer (seen := seen) some_ mem' sym claim obj noResolver plain noAlias
    rw [found] at offer
    obtain ⟨y,meant,made⟩ := Option.map_eq_some_iff.mp offer
    have stab := h.plain _ _ _ _ num row
    obtain ⟨f,p,i,q,obj',_,num',_,symq,read⟩ := h.symbol row stab
    obtain rfl := h.apart _ _ _ obj' obj
    obtain rfl : i = d.symbol := Option.some.inj (num'.symm.trans num)
    obtain rfl := Option.some.inj (symq.symm.trans sym)
    obtain ⟨name',_,ext',hid,weak,abs,ins,_⟩ := Read.readSymbol_is read
    have ext' := ext'.symm.trans ext
    have name' := name'.symm.trans name
    have is : t.Is x (l.job.resolved.follow g.name) y := .inl ⟨o,k,r,row,stab,ext',name',fun kind => by
      rw [← name']
      exact (h.winners _ _ _ _ _ obj num row ext' kind).mpr ⟨d,by rw [name']; exact mem',rfl,rfl⟩,meant⟩
    refine ⟨y,?_,is⟩
    cases al : l.job.resolved.aliased g.name with
    | some _ => exact aliased (by simp [al]) _ is
    | none =>
      obtain ⟨self,rfl⟩ := direct al
      rw [self] at name' mem'
      rw [← name']
      refine .symbol row ?_ meant
      obtain ⟨d',is_,common_,weak⟩ := Read.claim_is read ext located
      obtain ⟨d'',is',_,claims⟩ := h.claims _ _ _ mem' sym
      obtain rfl := Option.some.inj (is_.symm.trans is')
      simp only [Offering.shows,stab,ext',Bool.not_false,Bool.true_and,Bool.and_eq_true]
      constructor
      · cases w : r.weak with
        | true => simp
        | false =>
          rcases located with loc | loc
          · obtain ⟨_,c,mem,_,_,hidden⟩ := h.numbers _ _ _ _ _ obj num row ext' (abs.mpr loc)
            rw [name',mem'] at mem
            obtain rfl := Option.some.inj mem
            rw [shown] at hidden
            simp [← hidden]
          · have := claims.1 ((weak (ins.mpr loc)).trans w) common_
            rw [shown,hid] at this
            simp [← this]
      · split
        · rename_i kind
          refine (h.numbers _ _ _ _ _ obj num row ext' kind).1.resolve_right fun unused => idle ⟨?_,by rw [← name']; exact unused⟩
          simp only [Offering.meant,kind,ite_true] at meant
          rw [← made,← Option.some.inj meant]
        · rename_i other
          have kind : r.kind = 0xe := by
            rcases located with loc | loc
            · exact absurd (abs.mpr loc) other
            · exact ins.mpr loc
          cases w : r.weak with
          | false => simp
          | true =>
            have hidden := claims.2 ((weak kind).trans w) (ins.mp kind)
            rw [shown] at hidden
            have at_ := (h.winners _ _ _ _ _ obj num row ext' kind).mpr ⟨d,by rw [name']; exact mem',rfl,rfl⟩
            rw [name'] at at_
            simp [at_,name',← hidden]
/-- **The list that Bald's writer gets**: what it has collected and may show, the header of a program, and what it passes on from libraries. -/
structure Offering.Listed (t : Offering) (x : Selected) (l : Link) (seen : Seen) (rows : List Export) : Prop where
  only : ∀ e ∈ rows, t.Lists x e ∧ picked l.job.options e.name = true ∨
    (e.name = Link.headerName ∧ seen.view.kind = 2 ∧ e.target = .regular seen.view.base) ∨ l.passes seen e
  /-- Strong names that Rust makes up can be missing from programs. -/
  all : ∀ e, t.Lists x e → picked l.job.options e.name = true →
    (∃ f ∈ rows, f.name = e.name) ∨ seen.view.kind = 2 ∧ e.weak = false ∧ View.mangled e.name = true
  passed : ∀ r ∈ l.job.reexports, ∃ e ∈ rows, e.name = r.1
  /-- Strong definitions that replace a library's weak ones are announced. -/
  replaces : ∀ e ∈ rows, e.weak = false → Link.isPassed e = false → (l.job.resolved.offered[e.name]?).any (·.provider.weak) = true →
    Image.bit seen.view.flags 15 = true ∧ (seen.view.tables.toList.any (·.name == "chained fixups") = true ∨ e.name ∈ seen.view.strong)

/-- **The export stage.** If dyld finds the rows of that list, it finds what the command asks for. -/
theorem exports_right (h : t.Fits x l im) (chosen : l.Chosen) (exact : l.job.resolved.table.Exact) (noResolver : ∀ f ∈ l.files.toList, f.resolvers = #[])
    {rows : List Export} (listed : t.Listed x l seen rows) (found : ∀ e, e ∈ seen.view.exports.toList ↔ e ∈ rows) : l.Exports seen im where
  offered g mem visible e offer := by
    obtain ⟨e',lists,pick,name,same⟩ | idle := h.lists_all chosen exact noResolver mem visible offer
    case inr => exact .inr (.inr idle)
    rcases listed.all e' lists pick with ⟨f,there,is⟩ | ⟨kind,weak,made⟩
    · exact .inl ⟨f,(found f).mpr there,is.trans name⟩
    · rw [name] at made
      refine .inr (.inl ⟨kind,?_,made⟩)
      rcases same with rfl | ⟨abs,_⟩
      · exact .inl weak
      · exact .inr abs
  true_ e mem := by
    rcases listed.only e ((found e).mp mem) with ⟨lists,pick⟩ | header | passes
    · obtain ⟨g,find,visible,offer⟩ := h.lists_true chosen exact noResolver lists pick
      exact .inr (.inr ⟨g,find,visible_perhaps visible,offer⟩)
    · exact .inr (.inl header)
    · exact .inl passes
  passed r mem := by
    obtain ⟨e,there,name⟩ := listed.passed r mem
    exact ⟨e,(found e).mpr there,name⟩
  replaces e mem := listed.replaces e ((found e).mp mem)

end

end MachoLink.Bald
