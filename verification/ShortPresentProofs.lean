import ShortTextProofs
import ShortNameProofs

/-! An exported row leads to the place that the short description gives the definition. With its name and version (`exported_text`), it is what others have to
know about it (`Presents`). -/
namespace Short
open SystemLink (Key Place)
open SystemLink.Meaning
open CoreLink (letters)
open Relr

variable {x : Inputs} {l : Layout} {c : Case} {moves : Bool} {common : Nat × Nat → Option Name}

/-- A string or constant, or the end of its section, is at the same address for both. -/
theorem constant_place (ad : Addressed x l c common) {g n i a : Nat} (own : common (g,n) = none) (merges : Case.mergeable (origin_ c (g,n)) = true)
    (ok : (c.equal (g,n) (origin_ c (g,n)) i a || i == (origin_ c (g,n)).size && 0 < i && 0 < a && c.equal (g,n) (origin_ c (g,n)) (i-1) (a-1)) = true) :
    l.place g n i = a ∧ (g,n) ∈ l.kept ∧ l.omits g n i = false := by
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  · obtain ⟨lt,at_,_⟩ := equal_place ad own merges ok
    have here := ad.there _ own merges i lt a ok
    exact ⟨at_,here.1,here.2.1⟩
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨size,pos⟩,first_⟩,ok⟩ := ok
    obtain ⟨lt,_,next⟩ := equal_place ad own merges ok
    have here := ad.there _ own merges (i-1) lt (a-1) ok
    have at_ := next (by omega)
    have omits := here.2.2 (by omega)
    rw [show i-1+1 = i by omega] at at_ omits
    dsimp only at at_ omits
    exact ⟨by omega,here.1,omits⟩

/-- What the row of a definition says about its address. `own` has the second address of an indirect function, if the file gives it one. -/
theorem exposes_constant {k : Key} {a : Nat} (lt : a < 2^64) (direct : c.indirect k = false) {g n off : Nat} (place : c.place k = .inside g n off)
    (merges : Case.mergeable (origin_ c (g,n)) = true) (ok : c.exposes k a = true) :
    (c.equal (g,n) (origin_ c (g,n)) off a || off == (origin_ c (g,n)).size && 0 < off && 0 < a && c.equal (g,n) (origin_ c (g,n)) (off-1) (a-1)) = true := by
  unfold Case.exposes at ok
  rcases Bool.or_eq_true_iff.mp ok with ok | ok
  · unfold Case.stands at ok
    rw [place] at ok
    dsimp only at ok
    split at ok
    · cases ok
    · rw [ite_eq_right (by simp [direct])] at ok
      have zero : (if c.plan.kind k == 3 then max 0 (0 : Int) else 0) = 0 := by split <;> rfl
      rw [zero] at ok
      have one : (((a : Nat) : Int)+0) % 2^64 = (a : Int) := by omega
      have two : (((off : Nat) : Int)+0).toNat = off := by omega
      rw [one,two,Int.toNat_natCast] at ok
      exact ok
  · rw [direct,place] at ok
    simp only [Bool.not_false,Bool.true_and,Bool.and_eq_true] at ok
    exact ok.2

/-- The definition is a thread-local variable. -/
def Threaded (c : Case) (t : Target) : Prop := ∃ o s i, t = .inside o s i ∧ (origin_ c (o,s)).tls = true

namespace Loaded

/-- **The row leads to the definition**, and the definition is in the file. `block` says that both descriptions have the same template for threads, and `flat` that
none of its sections is divided. -/
theorem exported_place (ad : Addressed x l c common) {k : Key} {r : NameRow} (leads : Leads c k r) (lt : r.value < 2^64) {t : Target}
    (meets : Meets x c common k (c.place k) t) (known : ∀ n weak, t ≠ .open_ n weak) (direct : c.indirect k = false) {g : Image}
    (block : ∀ t ∈ c.view.template, t.1 = (template (headers c.bytes)).elim 0 (·.address))
    (flat : ∀ q, (origin_ c q).tls = true → Case.mergeable (origin_ c q) = false ∧ common q = none) : l.Has x g t ∧
      (Threaded c t ∧ l.address x t = (template (headers c.bytes)).elim 0 (·.address)+r.value ∨ ¬Threaded c t ∧ r.value = l.address x t) := by
  unfold Leads at leads
  generalize place : c.place k = p at meets leads
  cases meets with
  | @inside g' n off own =>
    dsimp only at leads
    rw [ite_eq_right (by simp [direct])] at leads
    -- A whole section.
    have whole : ∀ {f}, c.home (g',n) off = some f → Case.mergeable (origin_ c (g',n)) = false →
        l.place g' n off = f ∧ (g',n) ∈ l.kept ∧ l.omits g' n off = false := by
      intro f home flat
      obtain ⟨base,at_,rfl⟩ := Option.map_eq_some_iff.mp home
      have here := ad.here _ _ at_
      rw [own] at here
      exact ⟨ad.whole _ own flat base at_ off,here.1,here.2 flat off⟩
    by_cases tls : (origin_ c (g',n)).tls = true
    · rw [ite_eq_left (show (c.link.source.files[g']!.sections[n]!).tls = true from tls)] at leads
      obtain ⟨u,mem,home⟩ := leads
      obtain ⟨at_,kept,here⟩ := whole home (flat _ tls).1
      exact ⟨⟨kept,here⟩,.inl ⟨⟨g',n,off,rfl,tls⟩,by rw [← block u mem]; exact at_⟩⟩
    · rw [ite_eq_right (show ¬(c.link.source.files[g']!.sections[n]!).tls = true from tls)] at leads
      have no : ¬Threaded c (.inside g' n off) := by
        rintro ⟨_,_,_,e,yes⟩; cases e; exact tls yes
      by_cases merges : Case.mergeable (origin_ c (g',n)) = true
      · rw [ite_eq_left (.inl merges)] at leads
        obtain ⟨at_,kept,here⟩ := constant_place ad own merges (exposes_constant lt direct place merges leads)
        exact ⟨⟨kept,here⟩,.inr ⟨no,at_.symm⟩⟩
      · rw [ite_eq_right (by simp only [direct,Bool.false_eq_true,or_false]; exact merges)] at leads
        obtain ⟨at_,kept,here⟩ := whole leads (by simpa using merges)
        exact ⟨⟨kept,here⟩,.inr ⟨no,at_.symm⟩⟩
  | @common g' n name own =>
    dsimp only at leads
    rw [ite_eq_right (by simp [direct])] at leads
    obtain ⟨apart,storage⟩ := ad.storage _ _ own
    have no : ¬Threaded c (.common name) := by rintro ⟨_,_,_,e,_⟩; cases e
    have plain : ¬(c.link.source.files[g']!.sections[n]!).tls = true := fun yes => by rw [(flat _ yes).2] at own; cases own
    rw [ite_eq_right plain,ite_eq_right (by simp only [direct,Bool.false_eq_true,or_false,Bool.not_eq_true]; exact apart)] at leads
    obtain ⟨base,at_,value⟩ := Option.map_eq_some_iff.mp leads
    have here := ad.here _ _ at_
    rw [own] at here
    exact ⟨here,.inr ⟨no,by rw [← value]; exact (storage base at_).symm⟩⟩
  | number =>
    exact ⟨trivial,.inr ⟨(by rintro ⟨_,_,_,e,_⟩; cases e),leads⟩⟩
  | edge => exact absurd rfl (known _ _)
  | missing => exact absurd rfl (known _ _)
  | vain => exact absurd rfl (known _ _)

/-- **The row of an indirect function**, which has the function's own address or its second one. `lone` says that a file with a second address doesn't
show others the function's own. -/
theorem exported_resolver {k : Key} {r : NameRow} (e : Exported c k r) (sort_ : (defined c k).2.2.1 = 10) {g' n off f : Nat} (place : c.place k = .inside g' n off)
    (home : c.home (g',n) off = some f) (code : (origin_ c (g',n)).tls = false ∧ Case.mergeable (origin_ c (g',n)) = false) (kind : c.plan.kind k = 10)
    (stub : StubAt l c f c.places.spot[((g',n),off)]?) (lone : r.kind = 10 → c.places.spot[((g',n),off)]? = none) :
    match l.stub f with
      | none => r.kind = 10 ∧ r.value = f
      | some p => r.kind = 2 ∧ r.value = p := by
  have leads := e.leads
  unfold Leads at leads
  rw [place] at leads
  dsimp only at leads
  have known : r.kind = 10 ∨ c.indirect k = true ∧ r.kind = 2 := by
    rcases e.kind with same | ⟨own,two | ten⟩ | ⟨⟨_,layout⟩,_⟩ | ⟨⟨_,layout⟩,_⟩
    · exact .inl (same.trans sort_)
    · exact .inr ⟨own,two⟩
    · exact .inl ten
    · rw [place] at layout; cases layout
    · rw [place] at layout; cases layout
  have thread : ¬(c.link.source.files[g']!.sections[n]!).tls = true := by rw [code.1]; decide
  rcases known with ten | ⟨own,two⟩
  · have at_ : c.home (g',n) off = some r.value := by
      by_cases own : c.indirect k = true
      · rwa [ite_eq_left ⟨own,ten⟩] at leads
      · rwa [ite_eq_right (fun h => own h.1),ite_eq_right thread,ite_eq_right (fun h => h.elim (fun m => by rw [code.2] at m; cases m) own)] at leads
    rw [stub.2 (lone ten)]
    exact ⟨ten,Option.some.inj (at_.symm.trans home)⟩
  · rw [ite_eq_right (fun h => by omega),ite_eq_right thread,ite_eq_left (.inr own)] at leads
    unfold Case.exposes at leads
    simp only [own,Bool.not_true,Bool.false_and,Bool.or_false] at leads
    unfold Case.stands at leads
    rw [place] at leads
    dsimp only at leads
    split at leads
    · cases leads
    · simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at leads
      rw [stub.1 r.value leads.2 ⟨k,true,g',n,off,leads.1,kind,place,home⟩]
      exact ⟨two,rfl⟩

end Loaded

/-- What the inputs say about definition `i` of object `o`, in both descriptions: the key `k` stands for it, and its symbol is `y`. -/
structure DefinedBoth (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (o i : Nat) (k : Key) (n : String) (y : SystemLink.InputSymbol) : Prop where
  name : (objects x)[o]!.symbols[i]!.name = letters n
  bind : y.binding = (objects x)[o]!.symbols[i]!.bind
  kind : y.kind = (objects x)[o]!.symbols[i]!.kind
  size : (objects x)[o]!.symbols[i]!.common = false → y.size = (objects x)[o]!.symbols[i]!.size
  /-- No name of `--defsym`. -/
  same : (objects x)[o]!.symbols[i]!.same = none
  meets : Meets (objects x) c common k (c.place k) ((objects x)[o]!.symbols[i]!.target o)
  /-- A thread-local variable is in a section for those. -/
  threads : Threaded c ((objects x)[o]!.symbols[i]!.target o) ↔ (objects x)[o]!.symbols[i]!.kind = 6
  row : ∃ f, c.link.definition k = some (f,y)

/-- An indirect function is whole code, and a file that gives it a second address shows others that one. -/
structure Resolver (l : Layout) (c : Case) (common : Nat × Nat → Option Name) (k : Key) (r : NameRow) (g n off f : Nat) : Prop where
  place : c.place k = .inside g n off
  own : common (g,n) = none
  home : c.home (g,n) off = some f
  code : (origin_ c (g,n)).tls = false ∧ Case.mergeable (origin_ c (g,n)) = false
  kind : c.plan.kind k = 10
  stub : StubAt l c f c.places.spot[((g,n),off)]?
  lone : r.kind = 10 → c.places.spot[((g,n),off)]? = none

/-- **An exported row says what others have to know about the definition.** `text` is `exported_text`. The premises about COMMON storage say that the linker's storage is large
enough for the objects and for a library's variable, and that nothing else is there. -/
theorem Loaded.presents (h : Loaded c moves) {r : Request} {o i : Nat} {k : Key} {n : String} {y : SystemLink.InputSymbol} (d : DefinedBoth x c common o i k n y)
    {row : Nat} (ok : c.exportsName k row = true) (ad : Addressed (objects x) l c common) (lt : (nameRow c.bytes row).value < 2^64)
    (text : let q := nameRow c.bytes row; q.name = (splitName (letters n)).1 ∧ some (q.version,q.hidden) = offers x r (letters n) ∧ q.bind = y.binding ∧
      q.visibility = visibility x (letters n) ∧ q.place ≠ 0)
    (block : ∀ t ∈ c.view.template, t.1 = (template (headers c.bytes)).elim 0 (·.address))
    (flat : ∀ q, (origin_ c q).tls = true → Case.mergeable (origin_ c q) = false ∧ common q = none)
    (direct : (objects x)[o]!.symbols[i]!.kind ≠ 10 → c.indirect k = false)
    (resolver : (objects x)[o]!.symbols[i]!.kind = 10 → ∃ g n off f, Resolver l c common k (nameRow c.bytes row) g n off f)
    (storage : let s := (objects x)[o]!.symbols[i]!; s.common = true → s.kind = 1 ∧ (commonSize (objects x) s.name).1 ≤ (nameRow c.bytes row).size ∧
      (∀ d ∈ supplied x s.name, (d.1.lld = true ∨ d.2.bind = 1) → d.2.kind = 1 → d.2.size ≤ (nameRow c.bytes row).size) ∧
      ∀ e ∈ l.data (objects x), e.1 = l.address (objects x) (s.target o) ∨ e.1+e.2.1 ≤ l.address (objects x) (s.target o) ∨
        l.address (objects x) (s.target o)+(nameRow c.bytes row).size ≤ e.1) : Presents x r c.bytes l o i (nameRow c.bytes row) := by
  obtain ⟨e,_⟩ := h.exported_row ok
  obtain ⟨f,def_⟩ := d.row
  have facts : (defined c k).2 = (y.binding,y.kind,y.size) := by unfold defined; rw [def_]
  have sort_ : (defined c k).2.2.1 = y.kind := by rw [facts]
  have extent : (defined c k).2.2.2 = y.size := by rw [facts]
  have known : ∀ n weak, (objects x)[o]!.symbols[i]!.target o ≠ .open_ n weak := by
    intro n weak
    unfold Symbol.target
    rw [d.same]
    dsimp only
    repeat' split
    all_goals exact fun e => by cases e
  have placed : ¬∃ e, c.place k = .layout e := by
    rintro ⟨e,at_⟩
    have := d.meets
    rw [at_] at this
    generalize (objects x)[o]!.symbols[i]!.target o = t at this known
    cases this
    exact known _ _ rfl
  -- The mark for a plain number.
  have number : (num c.bytes 16 2 = 3 → (nameRow c.bytes row).kind ≠ 6 → ((nameRow c.bytes row).place = 0xfff1 ↔ ((objects x)[o]!.symbols[i]!.target o matches .number _) = true)) := by
    intro moves kind
    refine (e.moving (by rw [(linked_reads h.read).kind,moves]; decide) kind).trans ?_
    have := d.meets
    generalize (objects x)[o]!.symbols[i]!.target o = t at this known
    generalize c.place k = p at this
    cases this <;> simp
  unfold Presents
  dsimp only
  have name := d.name
  have binding := d.bind
  have kinds := d.kind
  have sizes := d.size
  have plain := d.same
  have meets := d.meets
  have threads := d.threads
  clear d
  generalize (objects x)[o]!.symbols[i]! = s at *
  rw [name]
  refine ⟨text.1,text.2.1,.inl (text.2.2.1.trans binding),text.2.2.2.1,?_,text.2.2.2.2,number,?_⟩
  · by_cases ten : s.kind = 10
    · obtain ⟨g,n,off,f,z⟩ := resolver ten
      rw [z.place] at meets
      generalize s.target o = t at meets known
      obtain ⟨base,at_,_⟩ := Option.map_eq_some_iff.mp z.home
      have here := ad.here _ _ at_
      cases meets with
      | inside own => rw [own] at here; exact ⟨here.1,here.2 z.code.2 off⟩
      | common own => rw [z.own] at own; cases own
    · exact (exported_place ad e.leads lt meets known (direct ten) block flat).1
  · by_cases ten : s.kind = 10
    · rw [ite_eq_right (by rw [plain]; simp [ten]),ite_eq_left ten]
      obtain ⟨g,n,off,f,z⟩ := resolver ten
      have at_ : l.address (objects x) (s.target o) = f := by
        rw [z.place] at meets
        generalize s.target o = t at meets
        obtain ⟨base,at_,value⟩ := Option.map_eq_some_iff.mp z.home
        cases meets with
        | inside own => exact (ad.whole _ own z.code.2 base at_ off).trans value
        | common own => rw [z.own] at own; cases own
      rw [at_]
      exact exported_resolver e (by rw [sort_,kinds,ten]) z.place z.home z.code z.kind z.stub z.lone
    · have own := direct ten
      by_cases bare : Given c k (nameRow c.bytes row)
      · have zero : s.kind = 0 := by rw [← kinds,← sort_]; exact bare.2.1
        rw [ite_eq_right (by rw [plain]; simp [zero]),ite_eq_right ten]
        rcases (exported_place (g := .fixed c.bytes []) ad e.leads lt meets known own block flat).2 with ⟨yes,_⟩ | ⟨_,at_⟩
        · have := threads.mp yes; omega
        · exact ⟨at_,.inl ⟨zero,bare.2.2.1⟩⟩
      have sort_ : (nameRow c.bytes row).kind = s.kind := by
        rcases e.kind with same | ⟨no,_⟩ | ⟨layout,_⟩ | given
        · exact same.trans (sort_.trans kinds)
        · rw [own] at no; cases no
        · exact absurd layout placed
        · exact absurd given bare
      have extent : (nameRow c.bytes row).size = y.size := by
        rcases e.size with no | same | ⟨layout,_⟩ | given
        · rw [own] at no; cases no
        · exact same.trans extent
        · exact absurd layout placed
        · exact absurd given bare
      have place := (exported_place (g := .fixed c.bytes []) ad e.leads lt meets known own block flat).2
      by_cases six : s.kind = 6
      · rw [ite_eq_left (.inl six)]
        rcases place with ⟨_,at_⟩ | ⟨no,_⟩
        · refine ⟨sort_.trans six,.inr ?_,at_⟩
          refine extent.trans (sizes ?_)
          cases common_ : s.common with
          | false => rfl
          | true => have := (storage common_).1; omega
        · exact absurd (threads.mpr six) no
      · rw [ite_eq_right (by rw [plain]; simp [six]),ite_eq_right ten]
        rcases place with ⟨yes,_⟩ | ⟨_,at_⟩
        · exact absurd (threads.mp yes) six
        · refine ⟨at_,.inr ?_⟩
          split
          · rename_i common_
            obtain ⟨one,rest⟩ := storage common_
            rw [name] at rest
            exact ⟨sort_.trans one,rest⟩
          · rename_i no
            exact ⟨sort_,extent.trans (sizes (by simpa using no))⟩

/-- **Each name that the Lean linker exports has a row that the loader finds.** So the clause `Exports.complete` holds for a definition of which `presents` speaks. That the Lean linker
exports what the short description asks for is a premise. -/
theorem Loaded.complete_row (h : Loaded c moves) (hash : c.hashed = true) (tagged : tags c.bytes ≠ []) (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true)
    (ok : c.exports = true) (loaded : c.loaded = true) {k : Nat} (listed : k ∈ SystemLink.exported c.options c.link)
    (inside : ∀ j ∈ c.places.row[k]?, j < c.places.count) {r : Request} {o i : Nat} {base : Name}
    (presents : ∀ j, c.places.row[k]? = some j → c.exportsName k j = true → Presents x r c.bytes l o i (nameRow c.bytes j) ∧ (nameRow c.bytes j).name = base) :
    ∃ t ∈ tables c.bytes, ∃ j ∈ t base, Presents x r c.bytes l o i (nameRow c.bytes j) := by
  unfold Case.exports at ok
  rw [loaded] at ok
  simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
  obtain ⟨j,at_,shown⟩ := any_some (ok k listed)
  obtain ⟨says,name⟩ := presents j at_ shown
  have place := (h.exported_row shown).1.place
  obtain ⟨t,mt,there⟩ := h.defined_found hash tagged readable (inside j at_) place
  exact ⟨t,mt,j,name ▸ there,says⟩

end Short
