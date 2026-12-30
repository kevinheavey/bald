import WasmLinkFilled
import WasmLinkClaimed
import WasmLinkExportRows

/-! Each field of a kept thing has a claim (`Filling.claimed`), if the link answers what its relocations ask. `Link.Allows` has the conditions for
one field. Those that are about the files alone follow here from what the reader checks, and those about types from `Link.beyond`. `Answers`
has the rest, which different steps of a linker check. See clanker-docs/wasm-link-claim.md. -/
namespace WasmLink.Meaning
open CoreLink

/-- The types that a file's fields and symbols name are ones that the claim can express. They mention no other types by number. -/
structure Expressible (o : ObjectFile) : Prop where
  types : ∀ n, n < o.module.types.size → (typeAt o.module n).isSome = true
  functions : ∀ f ∈ o.module.functions, f.type < o.module.types.size
  imports : ∀ i ∈ o.module.imports, ∀ t, i.item = .func t → t < o.module.types.size

/-- A relocation names a type, or a symbol of a kind that its type can take. -/
def Aims (o : ObjectFile) (fx : Fixup) : Prop := ∃ format role, field? fx.kind = some (format, role) ∧ match fx.target with
  | .type n => role = .type ∧ n < o.module.types.size
  | .symbol i => ∃ s, o.symbols[i]? = some s ∧ role.takes s.kind = true

private theorem rule_takes {k : Nat} {format : Format} {role : Role} {r : Rule} (known : field? k = some (format, role)) (hr : rule k = some r) :
    (r.accepts none = true → role = .type) ∧ ∀ kind, r.accepts (some kind) = true → role.takes kind = true := by
  have small : k < 28 := by
    refine Decidable.byContradiction fun big => ?_
    obtain ⟨n, rfl⟩ : ∃ n, k = n+28 := ⟨k-28, by omega⟩
    cases known
  have all : ∀ k < 28, ∀ x ∈ (field? k).toList, ∀ r ∈ (rule k).toList, (r.accepts none = true → x.2 = .type) ∧
      ∀ kind ∈ [SymbolKind.func, .data, .global, .section_, .tag, .table], r.accepts (some kind) = true → x.2.takes kind = true := by decide +kernel
  obtain ⟨a, b⟩ := all k small (format, role) (by simp [known]) r (by simp [hr])
  exact ⟨a, fun kind => b kind (by cases kind <;> simp)⟩

theorem aims_of {o : ObjectFile} {b : Bytes} {size : Nat} {fs : List Fixup} (takes : ∀ fx ∈ fs, Takes b fx) :
    ∀ {p}, Fields o size p fs → ∀ fx ∈ fs, Aims o fx := by
  induction fs with
  | nil => intros; contradiction
  | cons fx fs ih =>
    intro p ⟨r, known, _, _, target, rest⟩ x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨format, role, r', _, kind, known', _⟩ := takes x (by simp)
      cases known.symm.trans known'
      obtain ⟨type, symbol⟩ := rule_takes kind known
      refine ⟨format, role, kind, ?_⟩
      unfold targetOk at target
      split at target
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at target
        rename_i e; rw [e]
        exact ⟨type target.1, target.2⟩
      · rename_i i e; rw [e]
        obtain ⟨s, hs, ok⟩ := (Option.any_eq_true _ _).mp target
        exact ⟨s, hs, symbol _ ok⟩
    · exact ih (fun x h => takes x (by simp [h])) rest x mem

/-- The fields of a function or segment of a file do. -/
theorem Fillable.aims {l : Link} (h : ∀ o ∈ l.files, Fillable o) {t f fixups} (fields : l.fields? t = some (f, fixups)) :
    ∃ o, l.files[f]? = some o ∧ ∀ fx ∈ fixups, Aims o fx := by
  cases t with
  | func g i =>
    simp only [Link.fields?, Option.bind_eq_bind, Option.bind_eq_some_iff] at fields
    obtain ⟨o, ho, o', ho', x, hx, e⟩ := fields
    cases e
    cases ho.symm.trans ho'
    have good := h o (Array.mem_of_getElem? ho)
    refine ⟨o, ho, ?_⟩
    have at_ : ∃ b, (b, x) ∈ o.module.functions.toList.zip o.code.toList := by
      unfold defined? at hx
      dsimp only at hx
      split at hx
      · cases hx
      · have lt := (Array.getElem?_eq_some_iff.mp hx).1
        rw [good.formed.code] at lt
        refine ⟨o.module.functions[i-(importsOf o.module isFunc).size], List.mem_of_getElem? (i := i-(importsOf o.module isFunc).size) ?_⟩
        rw [List.getElem?_zip_eq_some]
        exact ⟨by rw [Array.getElem?_toList]; exact Array.getElem?_eq_getElem lt, by simpa using hx⟩
    obtain ⟨b, mem⟩ := at_
    exact aims_of (good.code _ mem) (good.formed.codeFields _ mem)
  | data g s p =>
    simp only [Link.fields?, Option.bind_eq_bind, Option.bind_eq_some_iff] at fields
    obtain ⟨⟨info, bytes, xs⟩, hs, e⟩ := fields
    cases e
    unfold Link.segment? at hs
    obtain ⟨o, ho, hs⟩ := Option.bind_eq_some_iff.mp hs
    split at hs
    · obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp hs
      cases hs
      have good := h o (Array.mem_of_getElem? ho)
      have mem : (d, x) ∈ o.module.data.toList.zip o.data.toList := by
        refine List.mem_of_getElem? (i := s) ?_
        rw [List.getElem?_zip_eq_some]
        exact ⟨by simpa using hd, by simpa using hx⟩
      exact ⟨o, ho, aims_of (good.data _ mem) (good.formed.dataFields _ mem)⟩
    · cases hs
  | _ => cases fields

/-- A function symbol has a type. -/
theorem Expressible.declared {l : Link} {f i : Nat} {o : ObjectFile} {s : Symbol} (h : Expressible o) (formed : WellFormed o) (ho : l.files[f]? = some o)
    (hs : o.symbols[i]? = some s) (kind : s.kind = .func) : (l.declared f i).isSome = true := by
  have ok := formed.symbols s (Array.mem_of_getElem? hs)
  unfold symbolOk at ok
  unfold Link.declared
  simp only [ho, hs, Option.bind_eq_bind, Option.bind_some]
  split at ok
  · next d =>
    rw [d]
    split at ok
    · next space k hk hi =>
      rw [kind] at hk
      cases hk
      obtain ⟨imp, himp, same⟩ := (Option.any_eq_true _ _).mp ok
      simp only [hi, himp, Option.bind_some]
      cases item : imp.item with
      | func t => exact h.types t (h.imports imp (Array.mem_of_getElem? himp) t item)
      | _ => rw [item] at same; cases same
    · next a b => rw [kind] at a; cases a
    · cases ok
  · next n d =>
    rw [d]
    simp only [Bool.and_eq_true, kind, SymbolKind.space, Option.any_some, decide_eq_true_eq] at ok
    obtain ⟨_, low, high⟩ := ok
    have count : o.module.imported .func = (importsOf o.module isFunc).size := by
      unfold Module.imported importsOf
      rw [← Array.countP_eq_size_filter]
      congr 1
      funext x
      cases x.item <;> rfl
    rw [count] at low high
    have inside : n-(importsOf o.module isFunc).size < o.module.functions.size := by
      change n < _+o.module.functions.size at high; omega
    have found : defined? o.module isFunc o.module.functions n = some o.module.functions[n-(importsOf o.module isFunc).size] := by
      unfold defined?
      dsimp only
      rw [ite_eq_right (by omega)]
      exact Array.getElem?_eq_getElem inside
    simp only [found, Option.bind_some]
    exact h.types _ (h.functions _ (Array.getElem_mem inside))
  all_goals (rw [kind] at ok; simp at ok)

/-! ## Types that agree -/

/-- A symbol that refers to a function of a file leads to the row that defines it. -/
theorem Link.function_row {l : Link} {f i g j offset : Nat} (means : l.referent f i = .ok (.thing (.func g j) offset)) :
    ∃ (r : Row) (o : ObjectFile) (d : Symbol), r.1 = g ∧ l.files[g]? = some o ∧ o.symbols[r.2]? = some d ∧ d.kind = .func ∧ d.definition = .index j := by
  unfold Link.referent at means
  obtain ⟨o, file, means⟩ := bind_ok means
  obtain ⟨s, sym, means⟩ := bind_ok means
  dsimp only at means
  split at means
  · obtain ⟨_, _, means⟩ := bind_ok means
    obtain ⟨k, d, rfl⟩ := definition_func means
    exact ⟨(f, i), o, s, rfl, must_ok file, must_ok sym, k, d⟩
  split at means
  · next r _ =>
    obtain ⟨d, at_, means⟩ := bind_ok means
    obtain ⟨_, _, means⟩ := bind_ok means
    obtain ⟨k, hd, rfl⟩ := definition_func means
    obtain ⟨o', file', sym'⟩ := Option.bind_eq_some_iff.mp (must_ok at_)
    exact ⟨r, o', d, rfl, file', sym', k, hd⟩
  · exact absurd (undefined_file means) (by simp [Thing.file?])

/-- **An address is no trap** if files agree on types, and call the linker's own functions with the types that these have. -/
theorem Link.untrapped {l : Link} (agree : l.beyond = none) (right : Chosen l) (files : ∀ o ∈ l.files, Expressible o ∧ WellFormed o)
    (own : ∀ f i name offset, l.referent f i = .ok (.thing (.made name) offset) → l.calls f i = true → l.typeOf (.made name) = l.declared f i)
    {f i : Nat} {near : Bool} {type : FuncType} : l.address f i near ≠ .ok (.trap type) := by
  intro h
  unfold Link.address at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  have hs := must_ok hs
  dsimp only at h
  split at h
  · cases h
  split at h
  rotate_left
  · obtain ⟨_, _, h⟩ := bind_ok h
    exact (referent_usual hs h).2 _ rfl
  next kind =>
  obtain ⟨r, means, h⟩ := bind_ok h
  have suits := referent_suits hs means
  rw [kind] at suits
  split at h
  · cases h
  · rename_i t offset no
    obtain ⟨c, called, h⟩ := bind_ok h
    split at h
    · split at h
      · next calls =>
        cases h
        -- The callee would only trap if its type were another.
        unfold Link.callee at called
        obtain ⟨declared, hd, called⟩ := bind_ok called
        have hd := must_ok hd
        rw [means] at called
        change (Except.ok _ : Result Referent) = _ at called
        split at called
        · cases called
        · next other =>
          refine other ?_
          cases t with
          | func g j =>
            obtain ⟨r, o, d, rfl, file, sym, k, index⟩ := Link.function_row means
            have good := files o (Array.mem_of_getElem? file)
            obtain ⟨found, there⟩ := Option.isSome_iff_exists.mp (good.1.declared good.2 file sym k)
            have there : l.typeOf (.func r.1 j) = some found := by
              rw [← there]; simp [typeOf, Link.declared, file, sym, index]
            rw [there, Link.callee_file agree right hs kind calls hd means there]
          | made name => rw [own f i name offset means calls, hd]
          | outside => exact absurd rfl (no _ _ _)
          | slot | command => exact absurd (referent_plain means) (by simp [Thing.plain])
          | _ => simp [Suits] at suits
      · cases h
    · cases h
  · exact (referent_usual hs means).2 _ (Except.ok.inj h)

/-! ## What is left -/

/-- A field of something in the module names symbol `i` of file `f`, which is `s`. `here` is the place of its segment if it is in data. -/
def Link.Refers (l : Link) (im : Image) (f i : Nat) (role : Role) (here : Option Nat) (s : Symbol) : Prop :=
  ∃ t n fixups fx format, im.at t = some n ∧ l.fields? t = some (f, fixups) ∧ fx ∈ fixups ∧ fx.target = .symbol i ∧
    field? fx.kind = some (format, role) ∧ here = t.here n ∧ l.symbol? (f, i) = some s ∧ role.takes s.kind = true

/-- **What neither the files nor their types say of a reference:** these conditions of `Allows` depend on the options and on what the names mean. -/
structure Link.Answers (l : Link) (f i : Nat) (role : Role) (here : Option Nat) (s : Symbol) : Prop where
  means : ∃ x, l.referent f i = .ok x
  there : s.kind = .global ∨ s.kind = .table → l.referent f i ≠ .ok .null
  tagged : s.kind = .tag → ∃ t, l.tag f i = .ok t
  stored : role.far = true → here = none → l.options.movable = false ∧
    ∀ t offset, l.address f i false = .ok (.thing t offset) → t.isLoaderAddress = false
  /-- The function has a table entry here that code can count from the base. -/
  entry : role = .slotFromBase → (∀ t offset, l.address f i true = .ok (.thing t offset) → t.isLoaderAddress = false) ∧
    (l.options.movable = true → l.address f i true ≠ .ok .null)
  /-- `from_loader` finds what a pointer counts to from its own place `Here`. -/
  own : role = .fromHere → ∀ t offset, l.address f i true = .ok (.thing t offset) → l.yields s = false ∧ (l.options.shared = true → l.threadLocal t = false)
  thread : role = .fromThread → l.options.shared = true → ∀ t offset, l.address f i true = .ok (.thing t offset) → l.threadLocal t = true
  /-- The patcher needs the place of such a field too, unless the symbol is missing. -/
  place : role = .fromHere → l.address f i true = .ok .null → here.isSome = true

/-- **The patcher fills in no offset to missing data,** neither from the base of thread-locals nor in a movable module. -/
theorem Records.Fits.null {r : Records} {l : Link} {out : Module} {im : Image} {fields : Nat → Fixup → Prop} (fits : r.Fits l out im fields)
    {f i : Nat} {fx : Fixup} {format : Format} {role : Role} {s : Symbol} {data : Option Nat} {v : Int} (mine : fields f fx) (target : fx.target = .symbol i)
    (known : field? fx.kind = some (format, role)) (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data) (takes : role.takes s.kind = true)
    (near : role.near = true) (missing : l.address f i true = .ok .null) (run : r.field (r.object f) data fx = some v) :
    role ≠ .fromThread ∧ l.options.movable = false := by
  have which : role = .fromBase ∨ role = .fromThread ∨ role = .fromHere := by
    rw [kind] at takes
    cases role <;> first | (cases near; done) | (cases takes; done) | simp
  have run : r.addressField (r.object f) (r.at_ f i) format role data fx.offset fx.addend = some v := by
    unfold Records.field at run
    rw [known] at run
    simp only [Option.bind_some, target] at run
    rcases which with rfl | rfl | rfl <;> exact run
  have away : role ≠ .address ∧ role ≠ .slot := by rcases which with rfl | rfl | rfl <;> decide
  unfold Records.addressField at run
  simp only [Records.loaded, away.1, away.2, and_false, false_and, ite_false, decide_false, Bool.or_false, Bool.false_and, Bool.and_false, Bool.false_eq_true] at run
  split at run
  · cases run
  next defined =>
  obtain ⟨n, value, _⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨-, -, undefined, whole⟩ := fits.absent f i true n s fx format role mine target known hs kind missing value
  refine ⟨fun e => defined ⟨e, undefined⟩, ?_⟩
  rw [← fits.movable]
  cases p : r.pic with
  | false => rfl
  | true => exact absurd (whole p).1 away.1

/-- What data means has an address. -/
private theorem Link.data_exists {l : Link} {f i : Nat} {s : Symbol} (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data)
    (means : ∃ x, l.referent f i = .ok x) : ∃ x, l.address f i true = .ok x := by
  obtain ⟨x, hx⟩ := means
  refine ⟨x, ?_⟩
  unfold Link.address
  simp [hs, must, bind, Except.bind, kind, hx, require]

/-- The number of an offset to data. -/
private theorem Records.offset {r : Records} {f i : Nat} {fx : Fixup} {format : Format} {role : Role} {data : Option Nat} {v : Int}
    (target : fx.target = .symbol i) (known : field? fx.kind = some (format, role)) (which : role = .fromBase ∨ role = .fromThread ∨ role = .fromHere)
    (run : r.field (r.object f) data fx = some v) :
    ∃ n, r.value (r.at_ f i) = some n ∧ ¬(r.dynamic (r.at_ f i) = true ∧ (r.symbol (r.at_ f i)).undefined = true) ∧ ((r.symbol (r.at_ f i)).missing = false →
      ¬(r.pic = true ∧ (r.symbol (r.at_ f i)).absolute = true) ∧ (role = .fromHere → data.isSome = true)) := by
  have run : r.addressField (r.object f) (r.at_ f i) format role data fx.offset fx.addend = some v := by
    unfold Records.field at run
    rw [known] at run
    simp only [Option.bind_some, target] at run
    rcases which with rfl | rfl | rfl <;> exact run
  have away : role ≠ .address ∧ role ≠ .slot := by rcases which with rfl | rfl | rfl <;> decide
  unfold Records.addressField at run
  simp only [Records.loaded, away.1, away.2, and_false, false_and, ite_false, decide_false, Bool.or_false, Bool.false_and, Bool.and_false, Bool.false_eq_true] at run
  split at run
  · cases run
  obtain ⟨n, value, run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  · cases run
  next reach =>
  refine ⟨n, value, fun ⟨a, b⟩ => reach ⟨a, not_false, by simp [b]⟩, fun there => ?_⟩
  simp only [there, Bool.false_eq_true, ite_false] at run
  split at run
  · cases run
  next moves =>
  refine ⟨fun ⟨a, b⟩ => moves ⟨away.1, a, b⟩, ?_⟩
  rintro rfl
  split at run
  · cases run
  obtain ⟨_, base, _⟩ := Option.bind_eq_some_iff.mp run
  cases data with
  | some => rfl
  | none => simp [Records.base] at base

/-- **Where an offset to data can lead,** if the patcher fills it in: to something of this module, or in a module with a fixed place also to a
fixed address. -/
theorem Records.Fits.offset {r : Records} {l : Link} {out : Module} {im : Image} {fields : Nat → Fixup → Prop} (fits : r.Fits l out im fields)
    {f i : Nat} {fx : Fixup} {format : Format} {role : Role} {s : Symbol} {data : Option Nat} {v : Int} (mine : fields f fx) (target : fx.target = .symbol i)
    (known : field? fx.kind = some (format, role)) (hs : l.symbol? (f, i) = some s) (kind : s.kind = .data)
    (which : role = .fromBase ∨ role = .fromThread ∨ role = .fromHere) (run : r.field (r.object f) data fx = some v) :
    (∀ t offset, l.address f i true = .ok (.thing t offset) → t.isLoaderAddress = false ∧ (role = .fromHere → data.isSome = true)) ∧
    (∀ a, l.address f i true = .ok (.number a) → l.options.movable = false ∧ (role = .fromHere → data.isSome = true)) := by
  obtain ⟨n, value, reach, there⟩ := Records.offset target known which run
  have names : Names fields f i := ⟨fx, mine, target⟩
  refine ⟨fun t offset at_ => ?_, fun a at_ => ?_⟩
  · cases own : t.isLoaderAddress with
    | true => exact absurd (fits.outside f i t offset n s names hs kind at_ own value) reach
    | false => exact ⟨rfl, (there (fits.addresses f i true t offset n s names hs kind at_ own value).2.2).2⟩
  · obtain ⟨_, _, here, absolute⟩ := fits.numbers f i true a n names at_ value
    obtain ⟨moves, place⟩ := there here
    refine ⟨?_, place⟩
    rw [← fits.movable]
    cases p : r.pic with
    | false => rfl
    | true => exact absurd ⟨p, absolute⟩ moves

/-- **Each field of what is in the module has a claim,** if the patcher finds a number for it. -/
theorem Link.claimed {l : Link} {im : Image} {r : Records} {out : Module} (fits : r.Fits l out im (l.Uses im)) (files : ∀ o ∈ l.files, Fillable o ∧ Expressible o) (agree : l.beyond = none) (right : Chosen l)
    (own : ∀ f i name offset, l.referent f i = .ok (.thing (.made name) offset) → l.calls f i = true → l.typeOf (.made name) = l.declared f i)
    (answers : ∀ f i role here s, l.Refers im f i role here s → l.Answers f i role here s) :
    ∀ t n f fixups fx, im.at t = some n → l.fields? t = some (f, fixups) → fx ∈ fixups → r.Fills f (t.here n) fx →
      ∃ c, l.claim im f (t.here n) fx = .ok c := by
  intro t n f fixups fx at_ fields mem ⟨data, v, inside, run⟩
  obtain ⟨o, file, aims⟩ := Fillable.aims (fun o h => (files o h).1) fields
  obtain ⟨format, role, known, target⟩ := aims fx mem
  have good := files o (Array.mem_of_getElem? file)
  cases aim : fx.target with
  | type k =>
    rw [aim] at target
    obtain ⟨rfl, lt⟩ := target
    obtain ⟨type, ht⟩ := Option.isSome_iff_exists.mp (good.2.types k lt)
    refine ⟨.type type, ?_⟩
    unfold Link.claim
    simp only [known, aim, file, ht, must, bind, Except.bind]
  | symbol i =>
    rw [aim] at target
    obtain ⟨s, sym, takes⟩ := target
    have hs : l.symbol? (f, i) = some s := by simp [Link.symbol?, file, sym]
    have a := answers f i role (t.here n) s ⟨t, n, fixups, fx, format, at_, fields, mem, aim, known, rfl, hs, takes⟩
    have untrapped : ∀ near type, l.address f i near ≠ .ok (.trap type) := fun _ _ =>
      Link.untrapped agree right (fun o h => ⟨(files o h).2, (files o h).1.formed⟩) own
    have null : role.near = true → s.kind = .data → l.address f i true = .ok .null → role ≠ .fromThread ∧ l.options.movable = false := fun near kind missing =>
      fits.null ⟨t, n, fixups, at_, fields, mem⟩ aim known hs kind takes near missing run
    have mine : l.Uses im f fx := ⟨t, n, fixups, at_, fields, mem⟩
    have offsets : role.near = true → role ≠ .slotFromBase → s.kind = .data ∧ (role = .fromBase ∨ role = .fromThread ∨ role = .fromHere) := by
      intro near other
      cases role <;> first | (cases near; done) | exact absurd rfl other | (cases k : s.kind <;> rw [k] at takes <;> first | (cases takes; done) | simp)
    have leads := fun near other => fits.offset mine aim known hs (offsets near other).1 (offsets near other).2 run
    have untrapped_ := untrapped
    exact Link.claim_exists known aim {
      symbol := hs, takes, typed := good.2.declared good.1.formed file sym, means := a.means, there := a.there, tagged := a.tagged
      stored := a.stored
      reaches := fun near u offset hx => by
        refine ⟨?_, fun e => (a.own e u offset hx).1, fun shared => ⟨fun e => a.thread e shared u offset hx, fun e => (a.own e u offset hx).2 shared⟩⟩
        by_cases e : role = .slotFromBase
        · exact (a.entry e).1 u offset hx
        · exact ((leads near e).1 u offset hx).1
      place := fun e => by
        subst e
        obtain ⟨x, hx⟩ := Link.data_exists hs (offsets rfl nofun).1 a.means
        rw [← inside]
        cases x with
        | thing u offset => exact ((leads rfl nofun).1 u offset hx).2 rfl
        | number b => exact ((leads rfl nofun).2 b hx).2 rfl
        | trap type => exact absurd hx (untrapped _ _)
        | null => rw [inside]; exact a.place rfl hx
      fixed := fun near movable x hx => by
        cases x with
        | thing u offset => exact ⟨u, offset, rfl⟩
        | trap type => exact absurd hx (untrapped _ _)
        | number b =>
          by_cases e : role = .slotFromBase
          · subst e
            exact absurd rfl ((Link.func_address hs (by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes) hx).1 b)
          · rw [((leads near e).2 b hx).1] at movable; cases movable
        | null =>
          by_cases e : role = .slotFromBase
          · exact absurd hx ((a.entry e).2 movable)
          · rw [(null near (offsets near e).1 hx).2] at movable; cases movable
      thread := by
        rintro rfl missing
        exact (null rfl (by cases k : s.kind <;> rw [k] at takes <;> first | rfl | cases takes) missing).1 rfl
      untrapped := fun _ _ => untrapped, global := fun _ type h => absurd h (untrapped false type) }

#print axioms Records.Fits.null
#print axioms Link.untrapped
#print axioms Link.claimed
#print axioms Fillable.aims
#print axioms Expressible.declared
end WasmLink.Meaning
