import IndexedList
import DynScratchX86

namespace Relr.Dynamic.Scratch
open Store PltX86

structure Missing where
  lazy : Bool
  got : Bool
  rel : Bool
  bound : Bool

def guarded (v f : Bases) (dynamic : Nat) (marked : Bool) (syms : List Nat) (m : Missing) :=
  [(Mir.initial m.got,Write.mk f.got (octets 8 dynamic)),
   (Mir.header m.lazy,Write.mk f.plt (PltX86.Mir.header v true))] ++
  syms.indexed.flatMap fun (i,sym) =>
    [(Mir.bound m.bound,Write.mk (entryPC f i true) (PltX86.Mir.entry v i true)),
     (Mir.tail m.lazy,Write.mk (landing f i true) (PltX86.Mir.tailCode v i)),
     (Mir.slot m.got,Write.mk (slot f i) (octets 8 (PltX86.Mir.cold v i true))),
     (Mir.rel m.rel,Write.mk (f.rel+24*i) (serialize 8 false (PltX86.Mir.fields v i sym marked true)))]

def retain (pairs : List (Bool × Write)) := (pairs.filter Prod.fst).map Prod.snd

theorem route (allMissing anyMissing : Bool) :
    Mir.divert true anyMissing = false ∧ Mir.divert false anyMissing = anyMissing ∧
    Mir.skip allMissing = allMissing := ⟨rfl,rfl,rfl⟩

theorem gates (m : Missing) :
    (Mir.initial m.got = !m.got) ∧ (Mir.header m.lazy = !m.lazy) ∧
    (Mir.bound m.bound = !m.bound) ∧ (Mir.tail m.lazy = !m.lazy) ∧
    (Mir.slot m.got = !m.got) ∧ (Mir.rel m.rel = !m.rel) := by
  simp [Mir.initial,Mir.header,Mir.bound,Mir.tail,Mir.slot,Mir.rel]

theorem same_payload (v f : Bases) (dynamic : Nat) (marked : Bool) (syms : List Nat) (m : Missing) :
    (guarded v f dynamic marked syms m).map Prod.snd = program v f dynamic true marked syms := by
  unfold guarded program
  generalize syms.indexed = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp [List.flatMap,stores] at ih ⊢
    exact ih

theorem retained (pairs : List (Bool × Write)) (w : Write) :
    w ∈ retain pairs ↔ (true,w) ∈ pairs := by
  simp [retain,List.mem_map]

theorem partial_exact (pairs : List (Bool × Write)) (f : File) (w : Write)
    (enabled : (true,w) ∈ pairs)
    (separated : ∀ u, (true,u) ∈ pairs → u ≠ w →
      u.offset+u.bytes.length ≤ w.offset ∨ w.offset+w.bytes.length ≤ u.offset) :
    read (queue f (retain pairs)) w.offset w.bytes.length = w.bytes := by
  have yes := (retained pairs w).mpr enabled
  have ok : ∀ u ∈ retain pairs, u ≠ w →
      u.offset+u.bytes.length ≤ w.offset ∨ w.offset+w.bytes.length ≤ u.offset :=
    fun u hu => separated u ((retained pairs u).mp hu)
  generalize retain pairs = xs at *
  induction xs generalizing f with
  | nil => cases yes
  | cons x xs ih =>
    by_cases h : w ∈ xs
    · rw [queue_cons]
      exact ih _ h (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    · have e := (List.mem_cons.mp yes).resolve_right h
      subst x
      apply read_last _ [] xs
      intro u hu
      exact ok u (List.mem_cons_of_mem _ hu) (fun eq => h (eq ▸ hu))

end Relr.Dynamic.Scratch
