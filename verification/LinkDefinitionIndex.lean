import LinkBuckets
import LinkResolve

/-! All uses of a name in a single link share the same surviving definitions.
Build the table after selection, group removal and COMMON allocation. -/
namespace LinkResolve
open LinkBuckets

def indexedValid (i : Input) : Bool :=
  let ds := surviving i
  let t := build Defn.key ds
  ds.all (fun d => !(resolve (get t d.key)).collision) &&
    ((select i).flatMap Object.required).all (fun r =>
      r.weak || (resolve (get t r.key)).winner.isSome)

@[csimp] theorem valid_indexed : valid = indexedValid := by
  funext i
  simp only [valid,indexedValid,lookup,candidates,exact_rows]

/-- Materialize the ordered buckets once, even when the consumer
only asks for a winner deep inside a loop over input labels. -/
structure Winners where
  find : Nat → Option Defn

def winners (i : Input) : Winners := ⟨lookup i⟩

def indexedWinners (i : Input) : Winners :=
  let t := build Defn.key (surviving i)
  ⟨fun k => (resolve (get t k)).winner⟩

@[csimp] theorem winners_exact : winners = indexedWinners := by
  funext i
  unfold winners indexedWinners
  congr 1
  funext k
  simp only [lookup,candidates,exact_rows]

end LinkResolve
