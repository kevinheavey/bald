import MachoGlobals
import MachoNamesRight

/-! Bald's tables hold what `MachoNamesRight.Tables` asks for, if they start with the chosen definitions and get the names of the image. -/
open MachoLink MachoLink.Meaning MachoLink.Bald
open MachoNameChoice (Def)
open MachoNamesRight (Defines sense Tables)
open MachoGlobals (isNumber)
namespace MachoNameTables

variable {κ : Type} [DecidableEq κ]

/-- **What Bald has for a name:** tentative storage comes first, then the definitions, and then the libraries and the stubs that pass on a selector. -/
def start (storage definitions elsewhere : κ → Option Sense) (k : κ) : Option Sense := (storage k).or ((definitions k).or (elsewhere k))

/-- **How the tables begin.** `chosen` has the definition of each name by `choice_is`, `storage` the tentative ones that no definition replaces, and `elsewhere` the names of libraries (`library_is`) and of stubs. -/
structure Begins (f : String → κ) (x : Selected) (l : Link) (read : List ObjectFile) (to_ : Nat → Nat) (id : String → Nat) (ds : List Def) (at_ : Nat → Nat → Def)
    (chosen storage elsewhere : κ → Option Sense) : Prop where
  definitions : ∀ n, (∃ d ∈ ds, d.named = id n) → storage (f n) = none ∧ ∃ b ∈ ds, b.named = id n ∧ (∀ e ∈ ds, e.named = id n → b.key ≤ e.key) ∧
    ∀ i j s, Defines read i j s → (x.object (to_ i)).isSome = true → at_ i j = b → chosen (f n) = some (sense b s)
  commons : ∀ n, (¬∃ d ∈ ds, d.named = id n) → l.job.resolved.home (.global n) = .common n → x.dropped n ∨ storage (f n) = some (.common n)
  /-- No object has the name. -/
  free : ∀ n, l.job.resolved.chosen n = none → storage (f n) = none ∧ chosen (f n) = none
  libraries : ∀ n p, l.job.resolved.chosen n = none → l.job.resolved.home (.global n) = .outside p → elsewhere (f n) = some (.import_ p.origin)
  stubs : ∀ n c, l.job.resolved.chosen n = some c → x.object c.file = none → l.job.resolved.home (.global n) ≠ .missing → storage (f n) = none ∧ chosen (f n) = none ∧
    ∃ h, elsewhere (f n) = some h ∧ h.Is x l (l.job.resolved.home (.global n))

/-- **They then hold what the proofs about names ask for.** `last` is the table of definitions in the end, by `MachoGlobals.table_is`. `headers` are the image's names in Bald. An object may refer only to the header
of this kind of image, and may not define it. -/
theorem tables_hold {f : String → κ} (inj : Function.Injective f) {x : Selected} {l : Link} {read : List ObjectFile} {to_ : Nat → Nat} {id : String → Nat} {ds : List Def} {at_ : Nat → Nat → Def}
    {chosen storage elsewhere last : κ → Option Sense} (begins : Begins f x l read to_ id ds at_ chosen storage elsewhere) {headers : List κ} {used : κ → Bool}
    (is : ∀ n, l.job.resolved.aliased n = none → last (f n) = if f n ∈ headers then some .header else if isNumber (chosen (f n)) ∧ used (f n) = false then none else chosen (f n))
    (unused : ∀ n, used (f n) = false → x.dropped n) (known : ∀ k ∈ headers, ∃ n ∈ headerNames, f n = k)
    (kind : ∀ n ∈ headerNames, l.job.resolved.chosen n = none → x.dropped n ∨ f n ∈ headers) (alone : ∀ n ∈ headerNames, l.job.resolved.chosen n = none ∧ ¬∃ d ∈ ds, d.named = id n) :
    Tables f x l read to_ id ds at_ (start storage last elsewhere) := by
  have name_ : ∀ n, f n ∈ headers → n ∈ headerNames := fun n h => by
    obtain ⟨m,hm,e⟩ := known _ h; exact inj e ▸ hm
  constructor
  · intro n plain some_
    obtain ⟨none_,b,hb,bn,least,value⟩ := begins.definitions n some_
    refine ⟨b,hb,bn,least,fun i j s d ob e => ?_⟩
    have here := value i j s d ob e
    have no : f n ∉ headers := fun h => (alone n (name_ n h)).2 some_
    by_cases gone : used (f n) = false
    · exact .inl (unused n gone)
    · right; unfold start; rw [none_,is n plain,here]; simp [no,gone]
  · intro n _ no at_
    rcases begins.commons n no at_ with h | h
    · exact .inl h
    · right; unfold start; rw [h]; rfl
  · intro n plain none_ there
    obtain ⟨c,d⟩ := begins.free n none_
    by_cases h : n ∈ headerNames
    · rcases kind n h none_ with k | k
      · exact .inl k
      · refine .inr ⟨.header,by unfold start; rw [c,is n plain]; simp [k],?_⟩
        change l.job.resolved.home (.global n) = .header
        unfold Resolved.home; simp only [none_]; rw [ite_eq_left (by simpa using h)]
    · have no : f n ∉ headers := fun k => h (name_ n k)
      obtain ⟨p,hp⟩ : ∃ p, l.job.resolved.home (.global n) = .outside p := by
        unfold Resolved.home at there ⊢
        simp only [none_] at there ⊢
        rw [ite_eq_right (by simpa using h)] at there ⊢
        revert there
        split
        · exact fun _ => ⟨_,rfl⟩
        · split
          · exact fun _ => ⟨_,rfl⟩
          · exact fun h => absurd rfl h
      refine .inr ⟨.import_ p.origin,?_,by rw [hp]; exact ⟨p,rfl,rfl⟩⟩
      unfold start; rw [c,is n plain,d,begins.libraries n p none_ hp]; simp [no,isNumber]
  · intro n c plain ch own there
    obtain ⟨a,b,h,e,k⟩ := begins.stubs n c ch own there
    have no : f n ∉ headers := fun k => by have := (alone n (name_ n k)).1; rw [ch] at this; cases this
    exact .inr ⟨h,by unfold start; rw [a,is n plain,b,e]; simp [no,isNumber],k⟩

#print axioms tables_hold
end MachoNameTables
