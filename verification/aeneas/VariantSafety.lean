import VariantLookup

/-! Obligations on an edit. An append introduces a fresh class. A
rewrite targets only the selected slot. Only a disposable singleton
can change class in place. -/
open Aeneas Aeneas.Std Result variants Binding
namespace Wasm.Signature

def count (xs : Rows) (u : Update) := xs.length + if u.append then 1 else 0

def AllKept (xs : Rows) : Prop := ∀ a ∈ xs, retained a.2 = true

structure Safe (xs : Rows) (e : Entry) (u : Update) (s : Entry) : Prop where
  fresh : u.append = true → Missing xs e.1 ∧ (xs = [] ∨ retained e.2 = true)
  current :
    (u.primary.val = xs.length ∧ u.append = true ∧ u.rewrite = none ∧ s = e) ∨
    ∃ before, xs[u.primary.val]? = some before ∧
      ((u.rewrite = none ∧ s = before) ∨ u.rewrite = some (u.primary,s)) ∧
      (before.1 = s.1 ∨
        (xs.length = 1 ∧ retained before.2 = false ∧ u.append = false ∧ Missing xs s.1))
  kept : count xs u = 1 ∨ (AllKept xs ∧ retained s.2 = true)

variable {xs : Rows} {i n : Slot} {p : Entry} {c : Std.U32}

theorem Valid.all (v : Valid xs i) (old : head xs i = some p) (saved : retained p.2 = true) :
    AllKept xs := by
  intro e mem
  rcases v.kept e mem with one|yes
  · obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
    have pm := List.mem_of_getElem? old
    rw [eq,List.mem_singleton] at mem pm
    rw [mem,← pm]
    exact saved
  · exact yes

theorem Valid.alone (v : Valid xs i) (old : head xs i = some p) (unused : retained p.2 = false) :
    xs = [p] := by
  have pm := List.mem_of_getElem? old
  have one := (v.kept p pm).resolve_right (by simp [unused])
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
  rw [eq,List.mem_singleton] at pm
  rw [eq,pm]

theorem Safe.first (len : n.val = xs.length) (empty : xs = []) (e : Entry) :
    Safe xs e (keep n true) e := by
  subst xs
  exact ⟨by simp [Missing],.inl ⟨len,rfl,rfl,rfl⟩,.inl rfl⟩

theorem Safe.append (len : n.val = xs.length) (all : AllKept xs)
    (e : Entry) (fresh : Missing xs e.1) (yes : retained e.2 = true) :
    Safe xs e (keep n true) e :=
  ⟨fun _ => ⟨fresh,.inr yes⟩,.inl ⟨len,rfl,rfl,rfl⟩,.inr ⟨all,yes⟩⟩

theorem Safe.discard (old : head xs i = some p) (single : xs = [p])
    (unused : retained p.2 = false) (input e : Entry) : Safe xs input (write i e) e := by
  refine ⟨by simp [write],.inr ⟨p,old,.inr rfl,?_⟩,.inl (by simp [count,single,write])⟩
  by_cases eq : p.1 = e.1
  · exact .inl eq
  · exact .inr ⟨by simp [single],unused,rfl,by simpa [Missing,single] using Ne.symm eq⟩

theorem Safe.retarget (old : head xs i = some p) (all : AllKept xs) (e : Entry)
    (same : p.1 = e.1) (yes : retained e.2 = true) : Safe xs e (write i e) e :=
  ⟨by simp [write],.inr ⟨p,old,.inr rfl,.inl same⟩,.inr ⟨all,yes⟩⟩

theorem Safe.stay (old : head xs i = some p) (all : AllKept xs) (e : Entry)
    (append : Bool) (allowed : append = true → Missing xs e.1 ∧ retained e.2 = true) :
    Safe xs e (keep i append) p :=
  ⟨fun a => ⟨(allowed a).1,.inr (allowed a).2⟩,
    .inr ⟨p,old,.inl ⟨rfl,rfl⟩,.inl rfl⟩,.inr ⟨all,all _ (List.mem_of_getElem? old)⟩⟩

end Wasm.Signature
