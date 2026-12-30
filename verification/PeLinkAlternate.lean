import PeLinkChosen
import PeLinkOrigins

/-! What the rows for alternate names have to say. The Lean linker reads `/alternatename:A=B` as a small file with a weak definition of `A`, whose fallback is `B`,
and loads it if `A` is still missing. So a name that gives way to an alternate one means what that means, if Bald's table has the pair. `Lookup.Hears` says what
the walk's tables need for that, and `Lookup.Hears.fits` gives `Lookup.Fits`. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- The weak definition in such a file. -/
theorem alternate_weaks {a : String × String} {n : String} : (alternate a).weaksOf n = if a.1 = n then [⟨n,0,.fallback (some a.2) false 3⟩] else [] := by
  by_cases e : a.1 = n <;>
    simp [alternate,ObjectFile.weaksOf,ObjectFile.weakAt,ObjectFile.stand,Symbol.isGlobal,List.range_succ,e]

variable {r : Resolved} {x : Selected} {l : Link} {T : Lookup}

/-- A definition is found from the name in so many steps. -/
def At (r : Resolved) (fuel : Nat) (n : String) (d : Nat × Nat) : Prop := ∃ c, (r.table.find? n).bind (·.chosen) = some c ∧ r.follow fuel (c.file,c.symbol) = some d

/-- The fallback is closer to it. -/
theorem Weakly.closer {n m f k o y z w} (h : Weakly r n m f k o y z w) {fuel : Nat} {d : Nat × Nat} (at_ : At r fuel n d) : ∃ less < fuel, At r less m d := by
  obtain ⟨c,hc,found⟩ := at_
  obtain ⟨c',hc',rfl,rfl⟩ := h.chosen
  cases hc.symm.trans hc'
  match fuel with
  | 0 => cases found
  | 1 =>
    unfold Resolved.follow at found
    simp only [h.file,h.symbol,h.shared,h.name,h.weak,hc,Option.bind_some,Option.bind_eq_bind,Bool.not_true,Bool.false_eq_true,ite_false,bne_self_eq_false] at found
    cases found
  | fuel+2 =>
    unfold Resolved.follow at found
    simp only [h.file,h.symbol,h.shared,h.name,h.weak,hc,Option.bind_some,Option.bind_eq_bind,Bool.not_true,Bool.false_eq_true,ite_false,bne_self_eq_false] at found
    have on := found
    unfold Resolved.follow at found
    simp only [h.file,h.fallback,h.shared',h.name',Option.bind_some,Option.bind_eq_bind,Bool.not_true,Bool.false_eq_true,ite_false] at found
    obtain ⟨e,he,found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · exact ⟨fuel,by omega,e,he,found⟩
    · rename_i here
      have here : (e.file,e.symbol) = (c.file,w.fallback) := by simpa using here
      exact ⟨fuel+1,by omega,e,he,here ▸ on⟩

theorem Link.Lies.at {n : String} {s : Nat × Nat} (lies : l.Lies x n s) : ∃ fuel d, At l.resolved fuel n d := by
  obtain ⟨_,p,means,_⟩ := lies
  unfold Link.named at means
  split at means
  · next f g to_ =>
    unfold Resolved.named at to_
    obtain ⟨c,hc,to_⟩ := Option.bind_eq_some_iff.mp to_
    exact ⟨_,_,c,hc,to_⟩
  · cases means

/-- A name leads to one that something defines, by pairs of alternate names. -/
inductive Lookup.Ends (T : Lookup) (pairs : String → Option String) : String → Prop
  | here {n} (known : ¬T.Open n) : Ends T pairs n
  | on {n m} (is : pairs n = some m) (rest : Ends T pairs m) : Ends T pairs n

/-- **What the walk's tables have to have**, as far as names count that lie in a section of an input. `pairs` is Bald's table of alternate names before pointers are dropped
that lead nowhere. -/
structure Lookup.Hears (T : Lookup) (pairs : String → Option String) (q : Request) (x : Selected) (l : Link) (stays : Nat × Nat → Prop) : Prop where
  /-- The section of a definition is the one that counts. -/
  definition : ∀ n r d, l.Lies x n r → T.definition n = some d → d = some r ∨ stays r
  /-- A row for a weak name has the fallback that counts. -/
  weak : ∀ n m, T.definition n = none → T.weak n = some m → (∃ s, l.Lies x n s) → ∃ f k o y z w, Weakly l.resolved n m f k o y z w
  imported : ∀ n r, l.Lies x n r → T.definition n = none → T.weak n = none → T.imported n = true → stays r
  /-- What no table has, no object of the command defines, not even as a weak name, and no import record. -/
  objects : ∀ n o, (∃ s, l.Lies x n s) → T.Open n → q.Gives o → .object o ∈ l.resolved.files →
    ∀ (k : Nat) s, o.symbols[k]? = some s → s.isGlobal = true → s.name = n → s.location = .undefined ∧ s.weak = none ∨ s.location = .debug
  records : ∀ n i, (∃ s, l.Lies x n s) → T.Open n → .import i ∈ l.resolved.files → n ≠ "__imp_" ++ i.symbol ∧ (n = i.symbol → i.kind = .data)
  /-- A pointer that the linker makes is in no section of an input. -/
  made : ∀ m p s, .object (localImport m p) ∈ l.resolved.files → ¬l.Lies x ("__imp_" ++ p) s
  /-- Bald makes a weak name of its own for data that a DLL has (GNU `ld`). -/
  automatic : ∀ n s, .object (PeLink.automatic n) ∈ l.resolved.files → l.Lies x n s → ¬T.Open n
  /-- Bald has the pairs for which the Lean linker has made files. -/
  has : ∀ a, (q.Noted l.resolved.files a ∨ q.guessed a.1 = true) → .object (PeLink.alternate a) ∈ l.resolved.files → (∃ s, l.Lies x a.1 s) → T.Open a.1 → pairs a.1 = some a.2
  /-- And it drops none that leads somewhere. -/
  kept : ∀ n m, pairs n = some m → T.Ends pairs m → T.alternate n = some m
  cells : ∀ n, x.names ("__imp_" ++ n) = some (.cell n) → T.Open ("__imp_" ++ n) ∧ T.alternate ("__imp_" ++ n) = none

namespace Lookup.Hears
variable {pairs : String → Option String} {q : Request} {stays : Nat × Nat → Prop} (h : T.Hears pairs q x l stays)
include h

theorem no_weak {n : String} (lies : ∃ s, l.Lies x n s) (open_ : T.Open n) {o : ObjectFile} (given : q.Gives o) (mem : .object o ∈ l.resolved.files) : o.weaksOf n = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun k _ => ?_
  unfold ObjectFile.weakAt
  cases hs : o.symbols[k]? with
  | none => rfl
  | some s =>
    simp only [Option.bind_some]
    split
    · next is =>
      simp only [Bool.and_eq_true,beq_iff_eq] at is
      rcases h.objects n o lies open_ given mem k s hs is.1.1 is.2 with e | e
      · rw [e.2]; rfl
      · rw [is.1.2] at e; cases e
    · rfl

/-- **An open name that lies in a section has a pair, and that is the one that the link used.** -/
theorem alternate (built : l.resolved.Built) (from_ : ∀ o, .object o ∈ l.resolved.files → q.Origin (q.Noted l.resolved.files) o) (own : l.resolved.own = true → ∃ o, l.resolved.files[0]? = some (.object o) ∧ q.own = some o)
    {n : String} (open_ : T.Open n) (lies : ∃ s, l.Lies x n s) : ∃ m, pairs n = some m ∧ ∃ f k o y z w, Weakly l.resolved n m f k o y z w := by
  -- An object has a weak definition of the name only if it was made for a pair.
  have used : ∀ o, .object o ∈ l.resolved.files → o.weaksOf n ≠ [] → ∃ a, (q.Noted l.resolved.files a ∨ q.guessed a.1 = true) ∧ o = PeLink.alternate a := by
    intro o mem some_
    rcases from_ o mem with given | ⟨a,h,rfl⟩ | ⟨_,p,rfl⟩ | ⟨m,p,rfl⟩
    · exact absurd (h.no_weak lies open_ given mem) some_
    · exact ⟨a,h,rfl⟩
    · -- Such a name has a row.
      obtain ⟨s,lies⟩ := lies
      have weaks := alternate_weaks (a := (p,"__imp_" ++ p)) (n := n)
      by_cases e : p = n
      · subst e; exact (h.automatic p s mem lies open_).elim
      · rw [show (PeLink.automatic p).weaksOf n = (PeLink.alternate (p,"__imp_" ++ p)).weaksOf n from rfl,weaks,ite_eq_right e] at some_
        exact absurd rfl some_
    · exact absurd (by simp [localImport,ObjectFile.weaksOf,ObjectFile.weakAt,List.range_succ]) some_
  have quiet : l.resolved.Silent n := by
    refine ⟨fun f mem => ?_,fun on f first => ?_⟩
    · cases f with
      | «import» i => exact h.records n i lies open_ mem
      | object o =>
        intro k s hs shared name
        rcases from_ o mem with given | ⟨a,_,rfl⟩ | ⟨_,p,rfl⟩ | ⟨m,p,rfl⟩
        · exact (h.objects n o lies open_ given mem k s hs shared name).imp_left (·.1)
        · match k with
          | 0 | 1 => cases hs; exact .inl rfl
          | _+2 => simp [PeLink.alternate] at hs
        · match k with
          | 0 | 1 => cases hs; exact .inl rfl
          | _+2 => simp [PeLink.automatic,PeLink.alternate] at hs
        · match k with
          | 0 => cases hs; subst name; obtain ⟨s,lies⟩ := lies; exact (h.made m p s mem lies).elim
          | 1 => cases hs; exact .inl rfl
          | _+2 => simp [localImport] at hs
    · obtain ⟨o,file,given⟩ := own on
      cases first.symm.trans file
      by_cases none_ : o.weaksOf n = []
      · exact none_
      · exact (none_ (h.no_weak lies open_ (.inl given) (Array.mem_of_getElem? file))).elim
  -- The definition that counts is a weak one of some file.
  obtain ⟨d,chosen⟩ : ∃ d, (l.resolved.table.find? n).bind (·.chosen) = some d := by
    obtain ⟨_,lies⟩ := lies
    obtain ⟨_,_,d,chosen,_⟩ := lies.at
    exact ⟨d,chosen⟩
  have won := (built.weighs quiet).won
  rw [chosen] at won
  have weak : ∀ e ∈ l.resolved.weaksOf n, ∃ x y z, e.2.claim = .fallback x y z := fun ⟨i,x⟩ mem => by
    obtain ⟨o,_,w,_,_,_,_,_,claim⟩ := Resolved.mem_weaksOf mem
    exact ⟨_,_,_,claim⟩
  rcases winner_weak (lax := l.resolved.lax) (rule := l.resolved.weaks) weak (fun _ h => by cases h) won d rfl with h | ⟨⟨i,e⟩,mem,rfl⟩
  · cases h
  obtain ⟨o,file,there⟩ : ∃ o, l.resolved.files[i]? = some (.object o) ∧ e ∈ o.weaksOf n := by
    simp only [Resolved.weaksOf,List.mem_flatMap,List.mem_map,Prod.exists,List.mem_zipIdx_iff_getElem?,Prod.mk.injEq] at mem
    obtain ⟨f,j,at_,x',mem,rfl,rfl⟩ := mem
    have at_ : l.resolved.files[j]? = some f := by simpa using at_
    cases f with
    | «import» => cases mem
    | object o => exact ⟨o,at_,mem⟩
  obtain ⟨a,noted,rfl⟩ := used o (Array.mem_of_getElem? file) (List.ne_nil_of_mem there)
  rw [alternate_weaks] at there
  split at there
  case isFalse => cases there
  rename_i name
  subst name
  obtain rfl := List.mem_singleton.mp there
  obtain ⟨o,y,z,w,weakly⟩ := weakly_chosen built quiet chosen rfl
  exact ⟨a.2,h.has a noted (Array.mem_of_getElem? file) lies open_,_,_,o,y,z,w,weakly⟩

variable (built : l.resolved.Built) (from_ : ∀ o, .object o ∈ l.resolved.files → q.Origin (q.Noted l.resolved.files) o)
  (own : l.resolved.own = true → ∃ o, l.resolved.files[0]? = some (.object o) ∧ q.own = some o)
include built from_ own

/-- The pairs lead to a name that something defines. -/
theorem ends {fuel : Nat} : ∀ {n : String} {d : Nat × Nat}, At l.resolved fuel n d → (∃ s, l.Lies x n s) → T.Ends pairs n := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro n d at_ ⟨s,lies⟩
    by_cases open_ : T.Open n
    · obtain ⟨m,is,_,_,_,_,_,_,weakly⟩ := h.alternate built from_ own open_ ⟨s,lies⟩
      obtain ⟨less,lt,at_⟩ := weakly.closer at_
      exact .on is (ih less lt at_ ⟨s,weakly.lies lies⟩)
    · exact .here open_

/-- So its row stays, and leads on to a name that means the same. -/
theorem row {n : String} (open_ : T.Open n) {s : Nat × Nat} (lies : l.Lies x n s) : ∃ m, T.alternate n = some m ∧ ∃ f k o y z w, Weakly l.resolved n m f k o y z w := by
  obtain ⟨m,is,f,k,o,y,z,w,weakly⟩ := h.alternate built from_ own open_ ⟨s,lies⟩
  have lies' := weakly.lies lies
  obtain ⟨_,_,at_⟩ := lies'.at
  exact ⟨m,h.kept n m is (h.ends built from_ own at_ ⟨s,lies'⟩),f,k,o,y,z,w,weakly⟩

/-- The search ends for a name that lies in a section. -/
theorem leads {fuel : Nat} : ∀ {n : String} {d s : Nat × Nat}, At l.resolved fuel n d → l.Lies x n s → ∃ i e, T.Leads i n e := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro n d s at_ lies
    cases defined : T.definition n with
    | some e => exact ⟨0,e,.stop (.definition defined)⟩
    | none =>
      cases weak : T.weak n with
      | some m =>
        obtain ⟨_,_,_,_,_,_,weakly⟩ := h.weak n m defined weak ⟨s,lies⟩
        obtain ⟨less,lt,at_⟩ := weakly.closer at_
        obtain ⟨i,e,rest⟩ := ih less lt at_ (weakly.lies lies)
        exact ⟨i+1,e,.go (.weak defined weak) rest⟩
      | none =>
        cases imported : T.imported n with
        | true => exact ⟨0,none,.stop (.imported defined weak imported)⟩
        | false =>
          have open_ : T.Open n := ⟨defined,weak,imported⟩
          obtain ⟨m,is,_,_,_,_,_,_,weakly⟩ := h.row built from_ own open_ lies
          obtain ⟨less,lt,at_⟩ := weakly.closer at_
          obtain ⟨i,e,rest⟩ := ih less lt at_ (weakly.lies lies)
          exact ⟨i+1,e,.go (.alternate open_ is) rest⟩

/-- **The rows of the tables mean what the link does.** -/
theorem fits : T.Fits x l stays where
  definition := h.definition
  weak := Lookup.weak_rows h.weak
  alternate := Lookup.weak_rows (open_ := T.Open) fun n m open_ is ⟨s,lies⟩ => by
    obtain ⟨m',is',weakly⟩ := h.row built from_ own open_ lies
    cases is.symm.trans is'
    exact weakly
  imported := h.imported
  nothing n r lies open_ no := by
    obtain ⟨m,is,_⟩ := h.row built from_ own open_ lies
    cases no.symm.trans is
  ends n r lies := by
    obtain ⟨_,_,at_⟩ := lies.at
    exact .inr (h.leads built from_ own at_ lies)
  cells := h.cells

end Lookup.Hears

#print axioms Lookup.Hears.fits
end PeLink.Meaning
