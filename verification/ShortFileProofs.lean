import ShortCodeProofs

/-! **The whole file.** A program without a loader that meets the detailed description also meets the short one, under the conditions that the checker tests. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name} {changed : Nat → Nat → Nat → Option Nat}

/-- What the request says is what the detailed description reads from the command, and what it asks of the inputs is the same for both. -/
structure Requested (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (r : Request) : Prop where
  members : ∀ i < c.program.atoms.size, common (from_ c i) = none → x[(from_ c i).1]!.member = false → c.program.named.contains c.program.atoms[i]!.file = true
  index : r.index = true → c.options.frameHeader = true
  entry : r.entry = ascii (c.options.entry.getD "_start")
  begins : ∀ (n : String) k g m off, c.link.source.index[n]? = some k → c.place k = .inside g m off →
    ∃ o i t kind, Wins x o i ∧ x[o]!.symbols[i]!.name = ascii n ∧ Refers x o i t kind ∧ Meets x c common k (c.place k) t
  silent : c.silent = true → ∃ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).name ≠ ascii ".note.GNU-stack"
  asks : c.options.execStack = true → ∃ o < x.size, ∀ s < x[o]!.sections.size, (x.at_ (o,s)).name = ascii ".note.GNU-stack" → (x.at_ (o,s)).code = true

/-- A reference to a name that nothing defines. -/
theorem refers_open (src : Sources x c common) {f i : Nat} (hf : f < x.size) {n : Name} {weak : Bool} {kind : Nat} (refers : Refers x f i (.open_ n weak) kind) :
    i < x[f]!.symbols.size ∧ i ≠ 0 ∧ x[f]!.symbols[i]!.bind ≠ 0 ∧ x[f]!.symbols[i]!.name = n ∧ weak = (x[f]!.symbols[i]!.bind == 2) ∧ kind = 0 ∧
      ∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = x[f]!.symbols[i]!.name → strength x p x[p]!.symbols[j]! = 0 := by
  have other : ∀ (o : Nat) (s : Symbol), .open_ n weak ≠ s.target o := by
    intro o s
    unfold Symbol.target
    split
    · nofun
    · split
      · nofun
      · split <;> nofun
  unfold Refers at refers
  dsimp only at refers
  split at refers
  · exact absurd refers.2.1 (other _ _)
  · rename_i global
    rcases refers with ⟨p,j,_,_,e,_⟩ | ⟨none_,e,z⟩
    · exact absurd e (other _ _)
    · cases e
      have hi : i < x[f]!.symbols.size := by
        apply Classical.byContradiction
        intro no
        rw [getElem!_neg _ i no] at global
        exact global rfl
      refine ⟨hi,?_,global,rfl,rfl,z,none_⟩
      rintro rfl
      exact global ((src.objects f hf).first _ (by rw [getElem!_pos x[f]!.symbols 0 hi]; exact Array.getElem?_eq_getElem hi)).1

/-- A record that an unwinder finds is among those that the checker tests. -/
theorem shown_all {i s a : Nat} (is : Shown c i s a) : ∃ a, ((i,s),a) ∈ c.allShown := by
  have found : ∀ {rows : Array SystemLink.Unwind.Row}, Lists c rows → rows.size ≠ 0 → ∀ y ∈ c.shown rows, y ∈ c.allShown := by
    intro rows list some_ y my
    unfold Case.allShown
    cases list with
    | none => exact absurd rfl some_
    | table h => rw [h]; exact List.mem_append_left _ my
    | listed mem h => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem,by rw [h]; exact my⟩)
  cases is with
  | own seen =>
    obtain ⟨n,back,_⟩ := seen.hit.back
    exact ⟨_,found seen.list seen.hit.row.1 _ (shown_mem seen back).1⟩
  | header seen back => exact ⟨_,found seen.list seen.hit.row.1 _ (shown_mem seen back).2⟩

/-- The references of unwind records, as both read them. -/
theorem record_referring (k : Checked c) {i : Nat} (li : i < c.program.atoms.size) (named : SystemLink.Frames.named c.program.atoms[i]!.data = true)
    (codes : ∀ r ∈ (c.data i).relocs, r.code ∈ [1,2,10,24]) {r : SystemLink.Reloc} (mr : r ∈ (c.data i).relocs) :
    Referring c c.program.atoms[i]!.file (c.data i) r := by
  obtain ⟨n,lt,rfl⟩ := Array.getElem_of_mem mr
  have ok := List.all_eq_true.mp k.referring i (List.mem_range.mpr li)
  dsimp only at ok
  rw [named,Bool.true_or,Bool.not_true,Bool.false_or] at ok
  have ok := List.all_eq_true.mp ok n (List.mem_range.mpr lt)
  have free : Case.follows (c.data i) n = false := by
    unfold Case.follows
    by_cases pos : n = 0
    · subst pos; rfl
    · have := codes (c.data i).relocs[n-1]! (by rw [getElem!_pos _ (n-1) (by omega)]; exact Array.getElem_mem (by omega))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      have : [19,20].contains (c.data i).relocs[n-1]!.code = false := by
        rcases this with e | e | e | e <;> rw [e] <;> rfl
      rw [this,Bool.and_false]
  rw [free] at ok
  simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
  rw [← getElem!_pos _ n lt]
  exact referring_of ok.1

theorem frames_loaded (src : Sources x c common) (flat : c.flat = true) {q : Nat × Nat} (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size) (frames : (x.at_ q).frames = true) :
    (x.at_ q).loaded = true := by
  have inside : q.1 < c.link.source.files.size := Nat.lt_of_lt_of_le h1 src.small
  have count := (src.parted q.1 h1).sections.1
  have mine := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp flat c.link.source.files[q.1]! (by rw [getElem!_pos _ q.1 inside]; exact Array.getElem_mem inside))
    (origin_ c q) (by show c.link.source.files[q.1]!.sections[q.2]! ∈ _; rw [getElem!_pos c.link.source.files[q.1]!.sections q.2 (by omega)]; exact Array.getElem_mem (by omega)))).1
  rw [← named_frames src.toParts h1 h2,frames,Bool.not_true,Bool.or_false,(src.at_ h1 h2).loaded] at mine
  exact mine

/-- Everything that an unwinder needs about the records of the inputs. -/
theorem covered (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) (still : ∀ q, (x.at_ q).frames = true → ∀ n, changed q.1 q.2 n = none) :
    Covered x (layoutOf x c common changed) c := by
  have ad := addressed (changed := changed) src.toParts k.flat k.complete k.listed k.entries k.bounds
  intro q h1 h2 h4 f mf code size covers some_
  have frames : (x.at_ q).frames = true := by
    unfold Section.records at mf
    split at mf
    · assumption
    · cases mf
  have h3 := frames_loaded src k.flat h1 h2 frames
  obtain ⟨i,li,rfl,named,rs,read,described,ti,plain,w⟩ := laid (changed := changed) src.toParts k.once k.tidy k.complete k.listed k.marked h1 h2 h3 h4 frames (still q frames)
  refine ⟨mem_kept.mpr ⟨h1,h2,h3,h4,.inr (.inr frames)⟩,i,li,rfl,named,rs,read,w,?_⟩
  obtain ⟨r,mr,matches_⟩ := w.alike.back f mf
  refine ⟨r,mr,matches_,fun header _ cie => ?_⟩
  obtain ⟨_,_,kd,_,_,_⟩ := src.own i li (src.plain _ h1)
  rw [plain] at kd
  have like := w.alike
  rw [plain] at like
  refine covers_for ad rfl kd like ti ?_ ?_ mr cie (described r mr) matches_ covers
  · intro q mq own flat other
    obtain ⟨h1,h2,h3,_,why⟩ := mem_kept.mp mq
    rw [src.merges h1 h2 h3,flat,named_frames src.toParts h1 h2,other] at why
    exact Option.isSome_iff_exists.mp (why.resolve_right (by simp))
  · intro r mr
    have ok := record_referring k li named (fun r mr => by rw [plain] at mr; exact (ti.codes r mr).1) (r := r) (by rw [plain]; exact mr)
    obtain ⟨t,kind,refers,meets,_⟩ := def_.refer _ _ (usable_of src def_ k.titled h1 ok)
    exact ⟨t,kind,refers,meets⟩

/-! ## The replacements -/

/-- The replacements for one section, as `sound_at` finds them. -/
def Replaces (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (q : Nat × Nat) (pick : Nat → Option Nat) : Prop :=
  let l := layoutOf x c common fun _ _ _ => none
  (∀ β, Fit c β → q ∈ keptIn x c → Coded x q → ∀ i cs p, (i,l.start q) ∈ c.present → from_ c i = q → Stored c i (l.start q) cs p →
    ((∀ n r, x[q.1]!.relocs[q.2]![n]? = some r → Case.follows (c.data i) n = false ∧ LinkedAt x l β c (l.start q) q.1 q.2 (l.gap q.1 q.2) (pick n) r ∨
        n ≠ 0 ∧ pick n = none ∧ ∃ q' e, x[q.1]!.relocs[q.2]![n-1]? = some q' ∧ swapAt x[q.1]! q.2 (l.gap q.1 q.2) (pick (n-1)) q' = some e ∧ e.call = true ∧ q'.offset < r.offset ∧
          r.offset+e.back < q'.offset+e.code.length) ∧
      ∀ ch ∈ cs, ∃ n r, x[q.1]!.relocs[q.2]![n]? = some r ∧ LinkedAt x l β c (l.start q) q.1 q.2 (l.gap q.1 q.2) (pick n) r ∧
        ∀ j, ch.1 ≤ j ∧ j < ch.1+ch.2 → coversAt x[q.1]! q.2 (l.gap q.1 q.2) (pick n) r j) ∧
    ∀ n r, x[q.1]!.relocs[q.2]![n]? = some r → r.kind ∈ [34,35,45] → (pick n).isSome = true) ∧
  ((x.at_ q).frames = true → ∀ n, pick n = none)

theorem replaces_all (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) :
    ∃ changed : Nat → Nat → Nat → Option Nat, ∀ q : Nat × Nat, Replaces x c common q fun n => changed q.1 q.2 n := by
  have each : ∀ q, ∃ pick, Replaces x c common q pick := by
    intro q
    by_cases here : q ∈ keptIn x c ∧ Coded x q
    · obtain ⟨pick,ok⟩ := sound_at (changed := fun _ _ _ => none) src def_ k here.1 here.2
      exact ⟨pick,fun β fit _ _ => ok β fit,fun frames => by rw [here.2.2.1] at frames; cases frames⟩
    · exact ⟨fun _ => none,fun _ _ a b => absurd ⟨a,b⟩ here,fun _ _ => rfl⟩
  obtain ⟨f,ok⟩ := Classical.axiomOfChoice each
  exact ⟨fun o s n => f (o,s) n,fun q => ok q⟩

theorem replaced_sound (fit : Fit c β) {q : Nat × Nat} (r : Replaces x c common q fun n => changed q.1 q.2 n) (mq : q ∈ keptIn x c) (coded : Coded x q) {i : Nat} {cs : List Case.Change} {p : Nat}
    (mem : (i,(layoutOf x c common changed).start q) ∈ c.present) (e : from_ c i = q) (st : Stored c i ((layoutOf x c common changed).start q) cs p) :
    Whole.Sound x (layoutOf x c common changed) β c q i cs ∧ ∀ n r, x[q.1]!.relocs[q.2]![n]? = some r → r.kind ∈ [34,35,45] → (changed q.1 q.2 n).isSome = true :=
  r.1 β fit mq coded i cs p mem e st

/-! ## What the references lead to -/

theorem same_binding (src : Sources x c common) {f i : Nat} (hf : f < x.size) (hi : i < x[f]!.symbols.size) (ne : i ≠ 0) :
    c.link.source.files[f]!.symbols[i]!.binding = x[f]!.symbols[i]!.bind :=
  ((src.objects f hf).symbols i _ (by rw [getElem!_pos x[f]!.symbols i hi]; exact Array.getElem?_eq_getElem hi) ne).2.1

/-- A reference that the checker has tested leads to something in the file. -/
theorem has_target (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) (fit : Fit c β) (same : Same x c common) {file : Nat} (hf : file < x.size)
    {d : SystemLink.Contribution} {r : SystemLink.Reloc} (ok : Referring c file d r) (targets : c.targets (c.link.key file r.symbol) r.addend = true) {t : Target} {kind : Nat}
    (refers : Refers x file r.symbol t kind) : ((layoutOf x c common changed).shift β).Has x (running c β) (spot x t kind r.addend).1 := by
  have use := usable_of src def_ k.titled hf ok
  obtain ⟨t',kind',refers',meets,sort_⟩ := def_.refer _ _ use
  obtain ⟨rfl,rfl⟩ := refers_one refers refers'
  refine has_of src.toParts def_ k fit same meets sort_ ok.alloc ?_ ?_ targets
  all_goals rintro n weak rfl
  all_goals obtain ⟨hi,ne,_,_,is,_⟩ := refers_open src hf refers
  · refine ok.dynamic.imp (fun e => ?_) id
    rw [is,← same_binding src hf hi ne,e]
    rfl
  · intro none_
    rw [is,← same_binding src hf hi ne,ok.missing none_]
    rfl

theorem has_whole (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) (fit : Fit c β) (same : Same x c common) {q : Nat × Nat} (hf : q.1 < x.size) {i base : Nat}
    (mem : (i,base) ∈ c.present) (w : Whole x (layoutOf x c common changed) c q i) {n : Nat} {r : Reloc} (at_ : x[q.1]!.relocs[q.2]![n]? = some r)
    (free : Case.follows (c.data i) n = false) {t : Target} {kind : Nat} (refers : Refers x q.1 r.symbol t kind) :
    ((layoutOf x c common changed).shift β).Has x (running c β) (spot x t kind r.addend).1 := by
  rw [w.contents.relocs,List.getElem?_map] at at_
  obtain ⟨s,there,rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp there
  have lt : n < (c.data i).relocs.size := by simpa using lt
  have e : (c.data i).relocs[n]! = s := by rw [getElem!_pos _ n lt]; simpa using e
  obtain ⟨ok,targets⟩ := refers_at k mem lt free
  rw [e] at ok targets
  have atom := w.atom.2
  rw [atom] at ok targets
  refine has_target src def_ k fit same hf ok (targets.resolve_left ?_) refers
  intro named
  have frames := w.frames
  have : SystemLink.Frames.named (c.data i) = false := (named_contents w.contents.titled).trans frames
  have one : (c.data i).name = c.program.atoms[i]!.data.name := by
    unfold Case.data
    dsimp only
    split
    · rfl
    · split
      · rename_i yes
        simp only [Bool.and_eq_true,beq_iff_eq] at yes
        exact yes.2
      · rfl
  unfold SystemLink.Frames.named at named this
  rw [one,named] at this
  cases this

/-- The same for the unwind records that are in the file. -/
theorem has_record (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) (fit : Fit c β) (same : Same x c common) {q : Nat × Nat} (hf : q.1 < x.size) {i : Nat}
    (li : i < c.program.atoms.size) (named : SystemLink.Frames.named c.program.atoms[i]!.data = true)
    {rs : Array SystemLink.Frames.Record} (read : recordsOf c i = some rs) (some_ : (x.at_ q).size ≠ 0)
    (w : Laid x (layoutOf x c common changed) c q i rs (placeOf c i)) {s : SystemLink.Reloc} (ms : s ∈ (c.data i).relocs) {t : Target} {kind : Nat}
    (refers : Refers x q.1 s.symbol t kind) (no : (layoutOf x c common changed).omits q.1 q.2 s.offset = false) :
    ((layoutOf x c common changed).shift β).Has x (running c β) (spot x t kind s.addend).1 := by
  obtain ⟨r,mr,a,_,_,_,low,high,found,_⟩ := w.kept some_ no
  have own : s ∈ r.relocs := by
    rcases w.alike.relocs s ms with ⟨r',mr',h⟩ | late
    · have in_ := (w.alike.inside r' mr' s h).2
      rcases w.alike.apart r mr r' mr' with e | e | e
      · rw [e]; exact Array.mem_toList_iff.mp h
      · omega
      · omega
    · have := late r mr; omega
  have ok := record_referring k li named w.alike.codes ms
  rw [w.file] at ok
  refine has_target src def_ k fit same hf ok ?_ refers
  obtain ⟨b,mem⟩ := shown_all (placeOf_shown found)
  have tested := List.all_eq_true.mp k.recording _ mem
  dsimp only at tested
  unfold recordsOf at read
  rw [read,Option.getD_some] at tested
  have := Array.all_eq_true_iff_forall_mem.mp tested r mr
  rw [show (r.start != r.start) = false by simp,Bool.false_or] at this
  have := Array.all_eq_true_iff_forall_mem.mp this s own
  rw [w.file] at this
  exact this

theorem named_records (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) {q : Nat × Nat} (hf : q.1 < x.size) {i : Nat}
    (li : i < c.program.atoms.size) (file : c.program.atoms[i]!.file = q.1) (named : SystemLink.Frames.named c.program.atoms[i]!.data = true)
    (codes : ∀ r ∈ (c.data i).relocs, r.code ∈ [1,2,10,24]) : Laid.Named x c common q (c.data i) := by
  intro s ms
  have ok := record_referring k li named codes ms
  rw [file] at ok
  obtain ⟨t,kind,size,refers,sized,⟨width,widths,refer⟩,_⟩ := written_of src def_ k.titled hf ok
  exact ⟨t,kind,size,width,refers,sized,widths,refer⟩

theorem joined_name {d e : SystemLink.Contribution} (same : d.name = e.name) : c.joined d = c.joined e := by
  unfold Case.joined
  rw [same]

/-- Which kind of section it is. -/
theorem three_kinds (q : Nat × Nat) : (x.at_ q).merges = true ∨ (x.at_ q).merges = false ∧ (x.at_ q).frames = true ∨ (x.at_ q).merges = false ∧ (x.at_ q).frames = false := by
  cases (x.at_ q).merges <;> cases (x.at_ q).frames <;> simp

/-- A relocation without a replacement of its own in a section without relocations. -/
theorem no_relocs {q : Nat × Nat} (none_ : x[q.1]!.relocs[q.2]! = []) {P : Reloc × Nat → Prop} : ∀ r ∈ x[q.1]!.relocs[q.2]!.zipIdx, P r := by
  rw [none_]; nofun

/-- A section in one piece without bytes has no relocations. -/
theorem empty_relocs (k : Checked c) {q : Nat × Nat} {i base : Nat} (mem : (i,base) ∈ c.present) {l : Layout} (w : Whole x l c q i) (one : Case.whole (c.data i) = true)
    (merges : (x.at_ q).merges = false) (frames : (x.at_ q).frames = false) (no : ¬Coded x q) : x[q.1]!.relocs[q.2]! = [] := by
  have ok := (Bool.and_eq_true_iff.mp (replaces_of k mem one).1).1
  rw [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at ok
  rcases ok with ⟨size,zero⟩ | none_
  · exact absurd ⟨merges,frames,w.zero.symm.trans zero,by rw [← w.size]; exact size⟩ no
  · rw [w.contents.relocs,Array.isEmpty_iff.mp none_]
    rfl

theorem empty_sound {q : Nat × Nat} {i : Nat} {l : Layout} (w : Whole x l c q i) (none_ : x[q.1]!.relocs[q.2]! = []) {cs : List Case.Change} {p : Nat}
    (st : Stored c i (l.start q) cs p) : Whole.Sound x l β c q i cs := by
  refine ⟨fun n r at_ => (by rw [none_] at at_; cases at_),fun ch mem => ?_⟩
  obtain ⟨_,_,_,_,_,_,made⟩ := changes_each st.changes
  obtain ⟨n,lt,_⟩ := made ch mem
  have := w.contents.relocs
  rw [none_] at this
  have := List.map_eq_nil_iff.mp this.symm
  have : (c.data i).relocs.size = 0 := by rw [← Array.length_toList,this]; rfl
  omega

theorem base_purpose : (purpose x (ascii Case.moduleBase)).isSome = true := by
  have same : (fun p : String × Purpose => ascii p.1 == ascii Case.moduleBase) = (fun p => p.1 == Case.moduleBase) := by
    funext p
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    exact ⟨ascii_inj,congrArg ascii⟩
  have : purposes.find? (ascii ·.1 == ascii Case.moduleBase) = some ("_TLS_MODULE_BASE_",.threads) := by
    rw [same]
    decide
  unfold purpose
  rw [this]
  rfl

/-- The name for the start of the block has the address that a section counts from. -/
theorem names_base (src : Sources x c common) (def_ : Defined x c common) {f i : Nat} (hf : f < x.size) {weak : Bool} {kind : Nat}
    (refers : Refers x f i (.open_ (ascii Case.moduleBase) weak) kind) : c.label (c.link.key f i) = Case.moduleBase := by
  obtain ⟨hi,ne,global,name,_,_,none_⟩ := refers_open src hf refers
  obtain ⟨moves,place⟩ := (def_.known f i hf hi ne global none_ (by rw [name]; exact base_purpose)).resolve_right (by
    rintro ⟨_,_,e | e⟩ <;> rw [name] at e <;> exact absurd (ascii_inj e) (by decide))
  exact ascii_inj ((def_.called f i hf hi ne moves place).trans name)

/-- **The detailed description implies the short one**, for a program without a loader: one layout is right wherever the program is. -/
theorem program (src : Sources x c common) (def_ : Defined x c common) (k : Checked c) {req : Request} (ask : Requested x c common req) :
    ∃ l : Layout, l.choices = listOf c ∧ ∀ β, Fit c β → Program x (running c β) (l.shift β) req := by
  obtain ⟨changed,replaced⟩ := replaces_all src def_ k
  have still : ∀ q, (x.at_ q).frames = true → ∀ n, changed q.1 q.2 n = none := fun q => (replaced q).2
  have same := same_of src.toParts k ask.members
  have ad := addressed (changed := changed) src.toParts k.flat k.complete k.listed k.entries k.bounds
  have pl := places (changed := changed) src.toParts k.complete k.listed k.sections k.stems
  have plain := fun q mq => plain_of (q := q) src.toParts k mq
  have writes : ∀ q ∈ (layoutOf x c common changed).kept, (x.at_ q).writes = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false := fun q mq yes => plain q mq (.inl yes)
  have alone := fun s ok => pl.foreign writes s ok
  have split : ∀ g ∈ loads c.bytes, g.size ≠ 0 → g.flags &&& 3 ≠ 3 := by
    intro g mg some_
    have heads := k.headers
    unfold Case.headers at heads
    simp only [Bool.and_eq_true] at heads
    obtain ⟨mg,is⟩ := mem_loads.mp mg
    have mine := List.all_eq_true.mp heads.2 (g.segment,g.flags,g.align) (by rw [(k.alone 0 fit_zero).reads.access]; exact List.mem_map_of_mem mg)
    simp only [Header.segment,is,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at mine
    rcases mine.1.1.1.1.1 with (e | e) | e
    · exact absurd rfl e
    · exact absurd e some_
    · exact e.1
  -- The three kinds of sections.
  have piece := fun q (mq : q ∈ keptIn x c) merges frames => whole_at (common := common) (changed := changed) src.toParts k.complete k.listed k.sections k.stems mq merges frames
  have part : ∀ q ∈ keptIn x c, (x.at_ q).merges = true → Parted x[q.1]! q.2 (origin_ c q) := fun q mq merges =>
    let ⟨h1,h2,h3,_,_⟩ := mem_kept.mp mq
    src.constants k.flat h1 h2 h3 merges
  have record := fun q (mq : q ∈ keptIn x c) frames =>
    let ⟨h1,h2,h3,h4,_⟩ := mem_kept.mp mq
    laid (changed := changed) src.toParts k.once k.tidy k.complete k.listed k.marked h1 h2 h3 h4 frames (still q frames)
  have entries := fun q merges => entries_at (x := x) (c := c) (common := common) (changed := changed) (q := q) merges
  refine ⟨layoutOf x c common changed,rfl,fun β fit => ?_⟩
  have h := k.alone β fit
  have store := pl.storage h k.sections split
  have round := rounds (changed := changed) src.toParts k fit
  have fits := movable_fits h k.movable
  constructor
  case kept => exact ⟨pl.once.1,fun q mq => let ⟨h1,h2,h3,h4,_⟩ := mem_kept.mp mq; ⟨h1,h2,h3,h4⟩⟩
  case whole =>
    intro q mq _ i lt no
    rcases three_kinds (x := x) q with merges | ⟨merges,frames⟩ | ⟨merges,frames⟩
    · obtain ⟨a,b⟩ := (entries q merges).whole (part q mq merges) i lt no
      exact ⟨congrArg (β+·) a,.inr b⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := record q mq frames
      exact ⟨congrArg (β+·) (w.whole i lt no),.inl frames⟩
    · obtain ⟨_,_,_,w,_⟩ := piece q mq merges frames
      have next : (layoutOf x c common changed).place q.1 q.2 (i+1) = (layoutOf x c common changed).place q.1 q.2 i+1 := by rw [w.place,w.place]; rfl
      exact ⟨congrArg (β+·) next,.inr ((w.omits _).trans (w.omits _).symm)⟩
  case omitted =>
    intro q mq merges frames i _
    obtain ⟨_,_,_,w,_⟩ := piece q mq merges frames
    exact w.omits i
  case aligned =>
    refine ⟨fun q mq frames i lt no here start => ?_,fun n mn => ?_⟩
    rotate_left
    · obtain ⟨i,mem,_,s⟩ := pl.common n mn
      have := common_rounds k fit mem
      rw [s.align,show max 1 (max 1 (commonSize x n).2) = max 1 (commonSize x n).2 by omega] at this
      exact (mod_lift this).trans (store n mn).1
    refine (mod_lift (round q mq)).trans ?_
    revert i
    cases merges : (x.at_ q).merges with
    | true => exact (entries q merges).aligned h (part q mq merges)
    | false =>
      obtain ⟨_,_,_,w,_⟩ := piece q mq merges frames
      exact w.aligned
  case copied =>
    intro q mq _ seen i lt no free
    refine lift_byte ?_
    replace no : (layoutOf x c common changed).omits q.1 q.2 i = false := no
    replace free : ¬(layoutOf x c common changed).relocated x q.1 q.2 i := free
    rcases three_kinds (x := x) q with merges | ⟨merges,frames⟩ | ⟨merges,frames⟩
    · exact (entries q merges).copied h (part q mq merges) i lt no
    · obtain ⟨j,lj,e,named,rs,read,_,ti,same_,w⟩ := record q mq frames
      exact w.copied h ad (named_records src def_ k (mem_kept.mp mq).1 lj w.file named w.alike.codes) alone i lt no free
    · obtain ⟨j,mj,e,w,one⟩ := piece q mq merges frames
      refine w.copied h (fun cs p st => ?_) seen i lt no free
      by_cases coded : Coded x q
      · exact (replaced_sound fit (replaced q) mq coded mj e st).1
      · exact empty_sound w (empty_relocs k mj w one merges frames coded) st
  case cleared => exact fun n mn i lt => (lift_offset ..).trans (by rw [((store n mn).2 i lt).1]; rfl)
  case linked =>
    intro q mq
    have hf := (mem_kept.mp mq).1
    rcases three_kinds (x := x) q with merges | ⟨merges,frames⟩ | ⟨merges,frames⟩
    · exact no_relocs (part q mq merges).relocs
    · obtain ⟨j,lj,e,named,rs,read,_,ti,same_,w⟩ := record q mq frames
      by_cases size : (x.at_ q).size = 0
      · exact no_relocs (by rw [w.alike.same.relocs,w.bare size]; rfl)
      · exact w.linked h ad (named_records src def_ k hf lj w.file named w.alike.codes) alone fun s ms t kind refers no =>
          has_record src def_ k fit same hf lj named read size w ms refers no
    · obtain ⟨j,mj,e,w,one⟩ := piece q mq merges frames
      by_cases coded : Coded x q
      · obtain ⟨cs,p,st⟩ := w.stored h coded.2.2.2 coded.2.2.1
        exact w.linked (replaced_sound fit (replaced q) mq coded mj e st).1 fun n r t kind at_ free refers => has_whole src def_ k fit same hf mj w at_ free refers
      · exact no_relocs (empty_relocs k mj w one merges frames coded)
  case allowed =>
    refine ⟨fun q mq seen i lt no => ?_,fun n mn i lt => ?_⟩
    rotate_left
    · rw [show ((layoutOf x c common changed).shift β).common n+i = β+((layoutOf x c common changed).common n+i) from Nat.add_assoc ..,lift_access]
      exact ((store n mn).2 i lt).2
    replace no : (layoutOf x c common changed).omits q.1 q.2 i = false := no
    rw [show ((layoutOf x c common changed).shift β).place q.1 q.2 i = β+(layoutOf x c common changed).place q.1 q.2 i from rfl,lift_access]
    rcases three_kinds (x := x) q with merges | ⟨merges,frames⟩ | ⟨merges,frames⟩
    · have p := part q mq merges
      refine (entries q merges).allowed h p (fun join => ?_) i lt no
      obtain ⟨a,_,keeps⟩ := (entries q merges).there (by rw [p.size]; exact lt) no
      have own := src.plain q (mem_kept.mp mq).1
      have there : ∃ j < c.program.atoms.size, from_ c j = q := by
        have := (entries q merges).omits i (by rw [p.size]; exact lt)
        rw [no] at this
        have : (entryAt c q (Case.entryStart (origin_ c q) i)).any (c.keeps (origin_ c q) (Case.entryStart (origin_ c q) i)) = true := by simpa using this.symm
        obtain ⟨a,e,_⟩ := any_some this
        exact entry_atom k.complete k.listed e
      obtain ⟨j,lj,rfl⟩ := there
      refine joins_of src.toParts k.stems lj own ?_
      obtain ⟨_,_,kd,_,_,_⟩ := src.own j lj own
      rw [joined_name (e := origin_ c (from_ c j)) (ascii_inj (kd.name.symm.trans p.same.name))]
      exact join
    · obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := record q mq frames
      exact w.allowed h i lt no
    · obtain ⟨_,_,_,w,_⟩ := piece q mq merges frames
      exact w.allowed h split seen i lt no
  case protected_ =>
    intro g mg is
    obtain ⟨g,there,rfl⟩ := List.mem_map.mp mg
    obtain ⟨a,b⟩ := pl.protected_ h k.pages k.guarded writes g there is
    have low := floor_lift (a := g.address) (Nat.dvd_trans (by decide : page ∣ 2^21) fit.2.2) (by decide)
    have high := floor_lift (a := g.address+g.size) (Nat.dvd_trans (by decide : page ∣ 2^21) fit.2.2) (by decide)
    rw [← Nat.add_assoc] at high
    refine ⟨fun q mq w s => ?_,fun n mn => ?_⟩
    · have := a q mq w s
      show _ ∨ (β+g.address+g.size)/page*page ≤ (β+g.address)/page*page ∨ β+(layoutOf x c common changed).start q+_ ≤ (β+g.address)/page*page ∨ (β+g.address+g.size)/page*page ≤ β+(layoutOf x c common changed).start q
      rw [low,high]
      dsimp only at this
      omega
    · have := b n mn
      show _ ∨ (β+g.address+g.size)/page*page ≤ (β+g.address)/page*page ∨ β+(layoutOf x c common changed).common n+_ ≤ (β+g.address)/page*page ∨ (β+g.address+g.size)/page*page ≤ β+(layoutOf x c common changed).common n
      rw [low,high]
      dsimp only at this
      omega
  case apart =>
    rw [lift_data,List.pairwise_map]
    exact (pl.apart k.apart).imp fun far => by dsimp only; omega
  case threads =>
    intro q mq s tls some_
    obtain ⟨t,mt,a,b,low,high⟩ := pl.threads h k.pages k.headers (fun q mq yes => plain q mq (.inr (.inl yes))) q mq tls some_
    refine ⟨{t with address := β+t.address},by rw [template_lift,show template (image c β).headers = some t from mt]; rfl,(mod_lift (fits t mt)).trans a,b,?_,?_⟩
    · show β+t.address+_ ≤ β+(layoutOf x c common changed).start q
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left low β
    · show β+(layoutOf x c common changed).start q+_ ≤ β+t.address+_
      rw [Nat.add_assoc,Nat.add_assoc]
      exact Nat.add_le_add_left high β
  case threadsApart =>
    refine (pl.threadsApart k.apart fun q mq yes => plain q mq (.inr (.inl yes))).imp fun {p q} far => ?_
    show β+(layoutOf x c common changed).start p+_ ≤ β+(layoutOf x c common changed).start q ∨ β+(layoutOf x c common changed).start q+_ ≤ β+(layoutOf x c common changed).start p
    omega
  case block =>
    intro q mq
    have hf := (mem_kept.mp mq).1
    rw [size_lift fits,image_headers]
    have size := block_size k
    have order := block_order k
    have pointer := block_pointer h k.pages k.headers
    -- Data counts from the start of the block.
    have data : (x.at_ q).code = false → (layoutOf x c common changed).gap q.1 q.2 = threadSize (headers c.bytes) := by
      intro code
      rw [size]
      show c.block.2-(if (x.at_ q).code then _ else c.block.1) = _
      rw [code]
      rfl
    by_cases one_piece : (x.at_ q).merges = false ∧ (x.at_ q).frames = false
    · obtain ⟨j,mj,e,w,one⟩ := piece q mq one_piece.1 one_piece.2
      obtain ⟨lj,at_⟩ := mem_present.mp mj
      obtain ⟨all,starts,from_all,names⟩ := counts_of (replaces_of k mj one).2
      have count : countOf c q = all.headD none := by
        unfold countOf
        rw [← e,numbered_of k.complete lj,Option.bind_some,show c.places.base[from_ c j]? = _ from at_]
        show ((c.starts _ c.program.atoms[j]!.file (c.data j)).getD []).headD none = _
        rw [Option.getD_some,starts]
        rfl
      have gap_ : (layoutOf x c common changed).gap q.1 q.2 = c.block.2-if (c.data j).code then (all.headD none).getD c.block.2 else c.block.1 := by
        rw [w.code,← count]
        rfl
      have which : (if (c.data j).code then (all.headD none).getD c.block.2 else c.block.1) = c.block.1 ∨
          (c.data j).code = true ∧ (if (c.data j).code then (all.headD none).getD c.block.2 else c.block.1) = c.block.2 := by
        cases code : (c.data j).code with
        | false => exact .inl rfl
        | true =>
          rcases from_all with e | ⟨_,e | e⟩ <;> rw [e]
          · exact .inr ⟨rfl,rfl⟩
          · exact .inl rfl
          · exact .inr ⟨rfl,rfl⟩
      constructor
      · rcases which with e | ⟨code,e⟩
        · left; rw [show ((layoutOf x c common changed).shift β).gap q.1 q.2 = (layoutOf x c common changed).gap q.1 q.2 from rfl,gap_,e,size]
        · right; exact ⟨w.code.symm.trans code,by rw [show ((layoutOf x c common changed).shift β).gap q.1 q.2 = (layoutOf x c common changed).gap q.1 q.2 from rfl,gap_,e,Nat.sub_self]⟩
      · intro r mr base weak refers
        have label := names_base src def_ hf refers
        rw [w.contents.relocs] at mr
        obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mr
        rw [← w.atom.2] at label
        obtain ⟨there,_,edge⟩ := names s (Array.mem_toList_iff.mp ms) label
        show ((layoutOf x c common changed).names (ascii "_TLS_MODULE_BASE_")).map (β+·) = some (threadPointer (running c β).headers-(layoutOf x c common changed).gap q.1 q.2)
        rw [names_at,show c.places.edge["_TLS_MODULE_BASE_"]? = _ from edge,gap_,pointer_lift fits (template_some h k.pages there),← pointer,Option.filter_some,
          show c.nowhere "_TLS_MODULE_BASE_" _ = false by simp [Case.nowhere]]
        simp only [Bool.not_false,ite_true,Option.map_some]
        rcases which with e | ⟨_,e⟩ <;> rw [e]
        · congr 1; omega
        · congr 1; omega
    · have code : (x.at_ q).code = false := by
        rw [Bool.eq_false_iff]
        exact fun yes => one_piece (plain q mq (.inr (.inr yes)))
      refine ⟨.inl (data code),?_⟩
      intro r mr base weak refers
      exfalso
      rcases three_kinds (x := x) q with merges | ⟨merges,frames⟩ | yes
      · rw [(part q mq merges).relocs] at mr; cases mr
      · obtain ⟨j,lj,e,named,rs,read,_,ti,same_,w⟩ := record q mq frames
        have label := names_base src def_ hf refers
        rw [w.alike.same.relocs] at mr
        obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mr
        have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.marked).1 j (List.mem_range.mpr lj)
        dsimp only at ok
        rw [named,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
        have := Array.all_eq_true_iff_forall_mem.mp ok.2 s (by rw [← same_]; exact Array.mem_toList_iff.mp ms)
        rw [w.file,label] at this
        simp at this
      · exact one_piece yes
  case routines =>
    intro name mem _
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp mem
    obtain ⟨stop,row⟩ := routine_there src.toParts k fit same hn
    exact ⟨_,lift_row round row⟩
  case chosen =>
    intro some_
    have two : c.view.kind = 2 := Classical.byContradiction fun no => some_ (ite_eq_right no)
    have ok := k.requested
    unfold Case.requested at ok
    have : c.view.entries.isEmpty = false := by
      cases e : c.view.entries with
      | nil => exact absurd (by show listOf c = []; unfold listOf choicesOf; rw [e]; exact ite_self _) some_
      | cons a as => rfl
    rw [this,two,bne_self_eq_false,Bool.false_or,Bool.false_or,List.any_eq_true] at ok
    obtain ⟨⟨i,b⟩,mem,ok⟩ := ok
    dsimp only at ok
    rw [Bool.and_eq_true,List.any_eq_true] at ok
    obtain ⟨one,n,mn,ok⟩ := ok
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    obtain ⟨free,label,place⟩ := ok
    have lt := List.mem_range.mp mn
    obtain ⟨li,at_⟩ := mem_present.mp mem
    have own : common (from_ c i) = none := by
      cases own : common (from_ c i) with
      | none => rfl
      | some m => rw [src.bare i li m own] at lt; exact absurd lt (Nat.not_lt_zero n)
    obtain ⟨h1,h2,kd,_,_,_⟩ := src.own i li own
    obtain ⟨good,_⟩ := refers_at k mem lt free
    obtain ⟨t,kind,refers,meets,_⟩ := def_.refer _ _ (usable_of src def_ k.titled h1 good)
    refine ⟨from_ c i,mem_keptOf (changed := changed) src.toParts own li rfl (.inl (by rw [show c.places.base[from_ c i]? = _ from at_]; rfl)),
      ⟨(c.data i).relocs[n]!.offset,(c.data i).relocs[n]!.code,(c.data i).relocs[n]!.symbol,(c.data i).relocs[n]!.addend⟩,?_,?_⟩
    · rw [kd.relocs]
      exact List.mem_map.mpr ⟨_,Array.mem_toList_iff.mpr (by rw [getElem!_pos _ n lt]; exact Array.getElem_mem lt),rfl⟩
    · split at place
      · rename_i moves e
        rw [show c.place (c.link.key (from_ c i).1 _) = _ from e] at meets
        cases meets with
        | @edge _ weak name is _ =>
          rw [label] at is
          subst is
          have zero := (refers_open src h1 refers).2.2.2.2.2.1
          rw [zero] at refers
          exact ⟨weak,refers⟩
      · cases place
  case filled => exact filled h
  case stubs => exact stubs h alone
  case present =>
    refine present k.required ?_ ?_
    · intro o lo s ls h3 some_ h4 own stays
      have row := src.at_ (q := (o,s)) lo ls
      have implicit := stays_implicit (o := x[o]!) (s := s) (d := origin_ c (o,s)) row.name.symm row.kind (row.flags h3) stays
      obtain ⟨i,li,e⟩ := complete_atom src.toParts k.complete (q := (o,s)) lo ls h3 h4 own (.inl ⟨some_,by unfold Case.tabled; rw [implicit]; rfl⟩)
      have kd := (src.own i li (by rw [e]; exact src.plain _ lo)).2.2.2.1
      have one := congrArg Prod.fst e
      have two := congrArg Prod.snd e
      dsimp only at one two
      rw [e] at kd
      exact ⟨i,li,one,two,kd⟩
    · intro q why lq
      have own := src.plain q lq
      rcases why with ⟨b,at_⟩ | ⟨merges,h3,h4⟩
      · obtain ⟨i,li,e,_⟩ := base_atom k.complete k.listed at_
        exact mem_keptOf (changed := changed) src.toParts own li e (.inl (by rw [at_]; rfl))
      · refine mem_kept.mpr ⟨lq,?_,h3,h4,.inr (.inl merges)⟩
        apply Classical.byContradiction
        intro no
        unfold Inputs.at_ at merges
        rw [getElem!_neg _ q.2 no] at merges
        cases merges
  case recorded =>
    intro q mq f mf
    have frames : (x.at_ q).frames = true := by
      unfold Section.records at mf
      split at mf
      · assumption
      · cases mf
    obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := record q mq frames
    intro no
    obtain ⟨stop,s1,s2,s3,s4,s5⟩ := w.recorded h f mf no
    refine ⟨stop,s1,(lift_number ..).trans s2,fun i a b => (lift_offset ..).trans (by rw [s3 i a b]; rfl),s4,fun s hs => ⟨(s5 s hs).1,?_⟩⟩
    have := lift_holds (β := β) (s5 s hs).2
    rw [← Nat.add_assoc] at this
    refine cast ?_ this
    congr 1
    show _ = ((β+_ : Nat) : Int)+4-((β+_ : Nat) : Int)
    omega
  case registered =>
    intro q mq r mr o s v kind refers frames
    have hf := (mem_kept.mp mq).1
    obtain ⟨place,lo⟩ := def_.found _ _ _ _ _ _ hf refers
    have ls : s < x[o]!.sections.size := by
      apply Classical.byContradiction
      intro no
      unfold Inputs.at_ at frames
      dsimp only at frames
      rw [getElem!_neg _ s no] at frames
      cases frames
    have own := src.plain (o,s) lo
    have named_ : SystemLink.Frames.named (origin_ c (o,s)) = true := by rw [← named_frames src.toParts (q := (o,s)) lo ls]; exact frames
    -- The checker has seen the reference.
    obtain ⟨there,zero,static⟩ : c.places.base.contains (o,s) = true ∧ v = 0 ∧ c.options.static = true := by
      rcases three_kinds (x := x) q with merges | ⟨merges,fr⟩ | ⟨merges,fr⟩
      · rw [(part q mq merges).relocs] at mr; cases mr
      · exfalso
        obtain ⟨j,lj,e,named,rs,read,_,ti,same_,w⟩ := record q mq fr
        rw [w.alike.same.relocs] at mr
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mr
        have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k.marked).1 j (List.mem_range.mpr lj)
        dsimp only at ok
        rw [named,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
        have := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp ok.2 z (by rw [← same_]; exact Array.mem_toList_iff.mp mz))).2
        unfold Case.apartFrom at this
        rw [w.file,place] at this
        dsimp only at this
        rw [show SystemLink.Frames.named c.link.source.files[o]!.sections[s]! = true from named_] at this
        cases this
      · obtain ⟨j,mj,e,w,one⟩ := piece q mq merges fr
        obtain ⟨lj,at_⟩ := mem_present.mp mj
        rw [w.contents.relocs] at mr
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mr
        obtain ⟨n,lt,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mz)
        dsimp only at place
        have here : c.places.base.contains (c.program.atoms[j]!.file,c.program.atoms[j]!.data.index) = true := by
          rw [← Std.HashMap.isSome_getElem?_eq_contains,at_]; rfl
        have ok := List.all_eq_true.mp k.referring j (List.mem_range.mpr lj)
        dsimp only at ok
        rw [here,Bool.or_true,Bool.not_true,Bool.false_or] at ok
        have ok := List.all_eq_true.mp ok n (List.mem_range.mpr lt)
        rw [getElem!_pos _ n lt,w.atom.2] at ok
        have other : SystemLink.Frames.named c.program.atoms[j]!.data = false := by
          obtain ⟨_,_,_,kd,_,_⟩ := src.own j lj (by rw [e]; exact src.plain q hf)
          rw [e] at kd
          exact (named_contents kd).trans fr
        split at ok
        · unfold Case.apartFrom at ok
          rw [place] at ok
          dsimp only at ok
          rw [show SystemLink.Frames.named c.link.source.files[o]!.sections[s]! = true from named_] at ok
          cases ok
        · rw [other,Bool.false_or,Bool.and_eq_true] at ok
          have ok := ok.2
          unfold Case.targets at ok
          rw [place] at ok
          dsimp only at ok
          rw [show SystemLink.Frames.named c.link.source.files[o]!.sections[s]! = true from named_] at ok
          split at ok
          · exfalso
            rename_i merges
            have h3 := frames_loaded src k.flat (q := (o,s)) lo ls frames
            have p := src.constants k.flat (q := (o,s)) lo ls h3 (by rw [src.merges (q := (o,s)) lo ls h3]; exact merges)
            rw [show (x.at_ (o,s)).frames = false from p.frames] at frames
            cases frames
          · simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
            exact ⟨ok.1,ok.2.1,ok.2.2⟩
    subst zero
    obtain ⟨b,at_⟩ := Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_eq_contains.trans there)
    obtain ⟨j,lj,e,mj⟩ := base_atom k.complete k.listed at_
    obtain ⟨h1,h2,kd,_,h3,h4⟩ := src.own j lj (by rw [e]; exact own)
    rw [e] at h1 h2 kd h3 h4
    have listed : SystemLink.Frames.named (c.data j) = true := (named_contents kd.titled).trans frames
    have merges := (laid (changed := changed) (q := (o,s)) src.toParts k.once k.tidy k.complete k.listed k.marked h1 h2 h3 h4 frames (still (o,s) frames)).choose_spec.2.2.2.choose_spec.2.2.1.merges
    rw [show ((layoutOf x c common changed).shift β).place o s 0 = β+(b+0) from congrArg (β+·) (place_whole (q := (o,s)) merges at_ 0).1]
    have ok := (Bool.and_eq_true_iff.mp k.unwinds).2
    rw [static,Bool.not_true,Bool.false_or] at ok
    have ok := List.all_eq_true.mp ok _ mj
    dsimp only at ok
    rw [listed,Bool.not_true,Bool.false_or,show c.program.atoms[j]!.file = o from congrArg Prod.fst e] at ok
    refine registered h k.once (covered src def_ k still) k.calm ?_ ok
    unfold Case.lists
    rw [static]
    exact List.mem_filterMap.mpr ⟨_,mj,by dsimp only; rw [listed]; rfl⟩
  case indexed =>
    intro yes
    have ok := (Bool.and_eq_true_iff.mp k.unwinds).1
    rw [ask.index yes,Bool.not_true,Bool.false_or] at ok
    exact indexed h k.once (covered src def_ k still) k.calm ok
  case stack =>
    refine (stack h k.headers ask.silent ask.asks).imp (fun ⟨g,mg,a,b⟩ => ⟨{g with address := β+g.address},?_,a,b⟩) id
    exact List.mem_map_of_mem (f := fun h : Header => {h with address := β+h.address}) mg
  case entry =>
    right
    obtain ⟨key,index,ok⟩ := any_some k.entered
    split at ok
    · rename_i g n off place
      obtain ⟨o,i,t,kind,wins,name,refers,meets⟩ := ask.begins _ key g n off index place
      exact entry h ad k.enters index wins (name.trans ask.entry.symm) refers meets place (by simpa using ok)
    · cases ok
  case paired =>
    intro q mq r mr s ms _ first_ second
    have ar := List.mem_zipIdx_iff_getElem?.mp mr
    have as := List.mem_zipIdx_iff_getElem?.mp ms
    rcases three_kinds (x := x) q with merges | ⟨merges,frames⟩ | ⟨merges,frames⟩
    · rw [(part q mq merges).relocs] at ar; cases ar
    · obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := record q mq frames
      show (layoutOf x c common changed).changed q.1 q.2 r.2 = none ↔ (layoutOf x c common changed).changed q.1 q.2 s.2 = none
      rw [w.changed,w.changed]
    · obtain ⟨j,mj,e,w,one⟩ := piece q mq merges frames
      by_cases coded : Coded x q
      · obtain ⟨cs,p,st⟩ := w.stored h coded.2.2.2 coded.2.2.1
        have both := (replaced_sound fit (replaced q) mq coded mj e st).2
        have a := both _ _ ar (by rcases first_ with e | e <;> simp [e])
        have b := both _ _ as (by simp [second])
        constructor <;> intro no
        · rw [show changed q.1 q.2 r.2 = none from no] at a; cases a
        · rw [show changed q.1 q.2 s.2 = none from no] at b; cases b
      · rw [empty_relocs k mj w one merges frames coded] at ar; cases ar

end Short
