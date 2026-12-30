import PeWeakLists
import ParLaws

/-! A large link has the same alias in many files. Bald first leaves out those that only repeat the first of their name. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open core.iter.traits.iterator core.iter.adapters.flatten
open PartialLoop (bound)
namespace PeWeakRust

/-- Each result is that of its call. -/
theorem each_zip {A B : Type} {f : A → Result B} : ∀ {xs : List A} {ys}, bald_par.each f xs = ok ys → xs.length = ys.length ∧ ∀ z ∈ xs.zip ys, f z.1 = ok z.2
  | [], ys, h => by cases ok_injective h; exact ⟨rfl,fun _ m => by cases m⟩
  | x::xs, ys, h => by
    obtain ⟨y,one,h⟩ := bound h
    obtain ⟨ys,rest,h⟩ := bound h
    cases ok_injective h
    obtain ⟨len,all⟩ := each_zip rest
    exact ⟨by simp [len],List.forall_mem_cons.mpr ⟨one,all⟩⟩

/-- What is collected is what an iterator yields. -/
theorem collected {I T : Type} {it : Iterator I T} {i : I} {xs : List T} (h : it.Yields i xs) {v}
    (run : Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec T) i = ok v) : v.val = xs := by
  simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok,h.contents,
    List.reverse_nil,List.nil_append] at run
  split at run
  · cases ok_injective run; simp
  · simp at run

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Other files see the symbol that the alias falls back to. -/
def Open (objects : Objects (σ := σ)) (a : Alias) : Prop := ∃ t, target objects a = ok t ∧ t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL

/-- `b` is the alias `a` in another file. -/
def Repeats (objects : Objects (σ := σ)) (a b : Alias) : Prop := b.fallback = a.fallback ∧ b.search = a.search ∧ Open objects b

/-- **`out` is `all`, less some aliases that only repeat the one that stays.** That one is marked `false`. -/
def Thin (objects : Objects (σ := σ)) (all : List Alias) (out : List (Alias × Bool)) : Prop := ∀ n,
  (out.filter fun p => decide (p.1.name = n)) = (named n all).map (·,true) ∨
    ∃ a ∈ named n all, (out.filter fun p => decide (p.1.name = n)) = [(a,false)] ∧ ∀ b ∈ named n all, Repeats objects a b

end PeWeakRust
