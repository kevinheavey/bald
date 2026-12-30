import MachoSelected
import MachoNameTables
import MachoNamesFit

/-! All that the proofs about names and files say together: `Selected.Fits`. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open bald_macho_types (Nlist64)
open MachoLink MachoLink.Meaning MachoLink.Bald
open MachoSelected MachoNamesListed MachoNamesRight MachoNameTables
open MachoNameChoice (Def Rows)
namespace MachoSelectedNames

variable {κ F : Type} [DecidableEq κ]

/-- **What Bald read and chose is `Selected.Fits`.** `objs` and what comes with it is about files, `begins` and `last` about the tables of names before the aliases, and `settled` about these after them. -/
theorem selected_fits {j : Job} {lax : Bool} {read : List Candidate} {now : List ObjectFile} {to_ : Nat → Nat} (o : Ordered j lax read now to_) {l : Link} (job : l.job = j)
    {held : Nat → Held} (means : ∀ (i : Nat) c f, read[i]? = some c → c.file = .ok f → (held i).Means f) {x : Selected} (object : x.object = objectOf to_ read.length) (row : ∀ o k, x.row o k = (held o).number k)
    {sym : Nat → Nat → Option Nlist64} (rows : ∀ o k y, sym o k = some y → ∃ r, (held o).rows[k]? = some r ∧ MachoNameKinds.Same y r)
    (long : ∀ (o k : Nat) r, (held o).rows[k]? = some r → (sym o k).isSome = true)
    {fn : core.ops.function.Fn F Unit Std.U8} {letter : Nat → Nat → F} {id : String → Nat} (inj : Function.Injective id) {ds : List Def} (apart : Rows ds)
    (counts : Counts fn letter x now to_ held sym id ds) (usual : Usual fn letter x now to_ held)
    {f : String → κ} (names_apart : Function.Injective f) {chosen storage elsewhere last : κ → Option Sense}
    (begins : Begins f x l now to_ id ds (fun i j => entry fn letter held sym id ((x.object (to_ i)).getD 0) (rowOf (held ((x.object (to_ i)).getD 0)) j)) chosen storage elsewhere)
    {headers : List κ} {used : κ → Bool}
    (last_ : ∀ n, l.job.resolved.aliased n = none → last (f n) = if f n ∈ headers then some .header else if MachoGlobals.isNumber (chosen (f n)) ∧ used (f n) = false then none else chosen (f n))
    (unused : ∀ n, used (f n) = false → x.dropped n) (known : ∀ k ∈ headers, ∃ n ∈ headerNames, f n = k)
    (kind : ∀ n ∈ headerNames, l.job.resolved.chosen n = none → x.dropped n ∨ f n ∈ headers) (free : ∀ n ∈ headerNames, l.job.resolved.chosen n = none ∧ ¬∃ d ∈ ds, d.named = id n)
    (own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, l.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → l.job.resolved.aliased s.name = some t)
    (alone : ∀ i j s i' j' s', Defines now i j s → Defines now i' j' s' → s.name = s'.name → (x.object (to_ i)).isSome = true → (x.object (to_ i')).isSome = true)
    (exact : l.job.resolved.table.Exact) (follows : ∀ g ∈ l.job.resolved.table.globals.toList, l.job.resolved.Follows g)
    {pairs : List (κ × κ)} (lists : MachoAliasNames.Lists f l.job.resolved pairs) {after : κ → Option Sense} {parked : κ → List Nat}
    (new : ∀ p ∈ pairs, start storage last elsewhere p.2 = none) (settled : MachoAliasChains.Settled pairs (start storage last elsewhere) after parked)
    (names : ∀ n, x.names n = after (f n)) (gone : ∀ n, x.dropped (l.job.resolved.follow n) → x.dropped n) : x.Fits l := by
  have listed := listed_is (o.stands means object rows long) apart counts usual
  have tables := tables_hold names_apart begins last_ unused known kind free
  have right := right_is (job ▸ o.from_) inj apart listed tables own alone
  exact o.fits job means object row fun f' _ p i s _ file at_ ext there =>
    MachoNamesFit.names_fit exact follows lists names_apart new settled right names gone own file at_ ext there

#print axioms selected_fits
end MachoSelectedNames
