import WasmLinkParseShares
import WasmLinkFilled

/-! The files that the Lean linker reads are `Fillable` if their fields hold numbers. It checks everything else itself. -/
namespace WasmLink.Meaning
open CoreLink WasmLink.Parse

/-- The bytes of a field hold a number in the format of its relocation, and the number takes up all of them. -/
def Numeral (b : Bytes) (fx : Fixup) : Prop := ∃ f role r was, field? fx.kind = some (f, role) ∧ rule fx.kind = some r ∧
  f.read ((b.drop fx.offset).take r.field.width) = some (was, [])

/-- A record has an addend only if its type has one. -/
def Bare (fx : Fixup) : Prop := ∀ r, rule fx.kind = some r → r.adds = false → fx.addend = 0

theorem Bare.plain {fx : Fixup} (h : Bare fx) : Plain fx := by
  intro format role known slot
  have small : fx.kind < 28 := by
    refine Decidable.byContradiction fun big => ?_
    obtain ⟨n, e⟩ : ∃ n, fx.kind = n+28 := ⟨fx.kind-28, by omega⟩
    rw [e] at known; cases known
  have all : ∀ k < 28, ∀ x ∈ (field? k).toList, x.2 = .slot ∨ x.2 = .slotFromBase → (rule k).any (!·.adds) = true := by decide +kernel
  obtain ⟨r, hr, adds⟩ := (Option.any_eq_true _ _).mp (all fx.kind small (format, role) (by simp [known]) slot)
  exact h r hr (by simpa using adds)

private theorem entry_bare {b : ByteArray} {p q : Nat} {f : Fixup} (h : relocEntry b p = .ok (f, q)) : Bare f := by
  unfold relocEntry at h
  obtain ⟨c, _, _, h⟩ := get_bind.1 h
  cases known : rule c.toNat with
  | none => simp only [known] at h; exact absurd h get_fail
  | some row =>
    simp only [known] at h
    obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨_, _, _, h⟩ := get_bind.1 h
    by_cases adds : row.adds = true
    · rw [ite_eq_left adds] at h
      obtain ⟨_, _, _, h⟩ := get_bind.1 h
      obtain ⟨rfl, _⟩ := get_pure.1 h
      intro r hr no
      cases known.symm.trans hr
      rw [adds] at no; cases no
    · rw [ite_eq_right adds] at h
      obtain ⟨_, _, zero, h⟩ := get_bind.1 h
      obtain ⟨rfl, _⟩ := get_pure.1 zero
      obtain ⟨rfl, _⟩ := get_pure.1 h
      exact fun _ _ _ => rfl

private theorem many_bare {n : Nat} {b : ByteArray} : ∀ {p q : Nat} {found ys : Array Fixup}, (∀ f ∈ found, Bare f) →
    relocEntry.many n found b p = .ok (ys, q) → ∀ f ∈ ys, Bare f := by
  induction n with
  | zero => intro p q found ys old h; obtain ⟨rfl, rfl⟩ := get_pure.1 h; exact old
  | succ n ih =>
    intro p q found ys old h
    obtain ⟨f, r, one, h⟩ := get_bind.1 h
    refine ih (fun x mem => ?_) h
    rcases Array.mem_push.1 mem with mem | rfl
    · exact old x mem
    · exact entry_bare one

private theorem vec_bare {b : ByteArray} {p q : Nat} {ys : Array Fixup} (h : vec relocEntry b p = .ok (ys, q)) : ∀ f ∈ ys, Bare f := by
  obtain ⟨n, r, _, h⟩ := get_bind.1 h
  exact many_bare (by simp) h

private theorem fold_keeps {α β : Type} {g : β → α → Result β} {P : β → Prop} {Q : α → Prop} (step : ∀ b a b', P b → Q a → g b a = .ok b' → P b') :
    ∀ (l : List α) {b b'}, P b → (∀ a ∈ l, Q a) → l.foldlM g b = .ok b' → P b'
  | [], _, _, h, _, run => by cases run; exact h
  | a :: l, _, _, h, all, run => by
    rw [List.foldlM_cons] at run
    obtain ⟨_, one, run⟩ := bind_ok run
    exact fold_keeps step l (step _ _ _ h (all a (by simp)) one) (fun x m => all x (by simp [m])) run

private theorem divide_bare {starts : Array Nat} {fs : Array Fixup} {out : Array (Array Fixup)} (all : ∀ f ∈ fs, Bare f)
    (h : divide starts fs = .ok out) : ∀ xs ∈ out, ∀ f ∈ xs, Bare f := by
  unfold divide at h
  rw [← Array.foldlM_toList] at h
  refine fold_keeps (P := fun (b : Array (Array Fixup)) => ∀ xs ∈ b, ∀ f ∈ xs, Bare f) (Q := Bare) ?_ _ ?_ (fun f m => all f (by simpa using m)) h
  · intro b f b' old new run
    dsimp only at run
    split at run
    · cases run
    · obtain ⟨_, _, run⟩ := bind_ok run
      cases run
      intro xs mem g hg
      obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
      rw [Array.getElem?_modify] at at_
      split at at_
      · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp at_
        rcases Array.mem_push.1 hg with hg | rfl
        · exact old ys (Array.mem_of_getElem? hy) g hg
        · exact new
      · exact old xs (Array.mem_of_getElem? at_) g hg
  · intro xs mem f hf
    obtain ⟨_, _, rfl⟩ := Array.mem_map.1 mem
    cases hf; rename_i h; cases h

/-- **All records for code and data are so in a file that the Lean linker reads.** -/
theorem object_bare {path : String} {b : ByteArray} {o : ObjectFile} (h : readObject path b = .ok o) :
    (∀ xs ∈ o.code, ∀ f ∈ xs, Bare f) ∧ ∀ xs ∈ o.data, ∀ f ∈ xs, Bare f := by
  obtain ⟨raw, written, rfl⟩ := readObject_ok.mp h
  have h := label_ok written
  obtain ⟨⟨m, ss⟩, _, h⟩ := bind_ok h
  obtain ⟨file, dec, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  obtain ⟨-, found, run, code, data, -⟩ := decoded_lists dec
  rw [show raw.marked.code = raw.code from rfl, show raw.marked.data = raw.data from rfl, code, data]
  refine fold_keeps (P := fun (x : Fixups) => (∀ xs ∈ x.code, ∀ f ∈ xs, Bare f) ∧ ∀ xs ∈ x.data, ∀ f ∈ xs, Bare f) (Q := fun _ => True) ?_ _ ?_ (fun _ _ => trivial) run
  · intro x c x' old _ run
    unfold addRelocs at run
    split at run
    · cases run; exact old
    have run := label_ok run
    obtain ⟨⟨target, fixups⟩, read, run⟩ := bind_ok run
    have bare : ∀ f ∈ fixups, Bare f := by
      unfold whole at read
      split at read
      · next v stop got =>
        split at read
        · cases read
          obtain ⟨_, _, _, got⟩ := get_bind.1 got
          obtain ⟨_, _, got, last⟩ := get_bind.1 got
          cases get_pure.1 last
          exact vec_bare got
        · cases read
      · cases read
    dsimp only at run
    obtain ⟨_, _, run⟩ := bind_ok run
    obtain ⟨_, _, run⟩ := bind_ok run
    split at run
    · obtain ⟨_, _, run⟩ := bind_ok run
      obtain ⟨_, cut, run⟩ := bind_ok run
      cases run
      exact ⟨divide_bare bare cut, old.2⟩
    · obtain ⟨_, _, run⟩ := bind_ok run
      obtain ⟨_, cut, run⟩ := bind_ok run
      cases run
      exact ⟨old.1, divide_bare bare cut⟩
    · cases run; exact old
    · cases run
  · constructor <;> (intro xs mem f hf; obtain ⟨_, _, rfl⟩ := Array.mem_map.1 mem; cases hf; rename_i h; cases h)

/-- **So such a file is `Fillable`** if each field of code and data has a type that they can use, and holds a number that takes up its bytes. -/
theorem object_fillable {path : String} {b : ByteArray} {o : ObjectFile} (h : readObject path b = .ok o)
    (code : ∀ x ∈ o.module.functions.toList.zip o.code.toList, ∀ fx ∈ x.2.toList, Numeral x.1.body.toList fx)
    (data : ∀ x ∈ o.module.data.toList.zip o.data.toList, ∀ fx ∈ x.2.toList, Numeral x.1.bytes.toList fx) : Fillable o where
  formed := readObject_wellFormed h
  code := fun x mem fx hx => by
    obtain ⟨f, role, r, was, a, b, c⟩ := code x mem fx hx
    exact ⟨f, role, r, was, a, b, c, ((object_bare h).1 x.2 (by simpa using (List.of_mem_zip mem).2) fx (by simpa using hx)).plain⟩
  data := fun x mem fx hx => by
    obtain ⟨f, role, r, was, a, b, c⟩ := data x mem fx hx
    exact ⟨f, role, r, was, a, b, c, ((object_bare h).2 x.2 (by simpa using (List.of_mem_zip mem).2) fx (by simpa using hx)).plain⟩

#print axioms object_fillable
end WasmLink.Meaning
