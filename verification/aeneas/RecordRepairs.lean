import PatchBack
import FieldRepairs

/-! **What the record of an object holds after a patch wrote into it.** The writes renew sizes, hashes and relocation records in their places. -/
open Aeneas Aeneas.Std Result
namespace RecordRepairs
open CacheImage CacheFields CacheWrites CacheBytes PatchRows PatchTables FieldRepairs
set_option linter.unusedSimpArgs false

/-- Two objects with the same sections and symbols, but for sizes and hashes. -/
structure Alike (t n : Tables) : Prop where
  flags : n.flags = t.flags
  sizes : n.sizes.length = t.sizes.length
  hashes : n.hashes.length = t.hashes.length
  windows : n.windows.length = t.windows.length
  offsets : n.offsets = t.offsets
  lengths : n.lengths = t.lengths
  symbols : n.symbols.length = t.symbols.length
  slots : n.slots = t.slots
  dynamic : n.dynamic = t.dynamic
  frames : n.frames = t.frames
  jobs : n.jobs = t.jobs

/-- A write that puts a value of the new tables `n` in its place in the old ones, or one of the relocation records `r` behind the tables. -/
inductive Field (t n : Tables) (r : List Write) : Write → Prop
  | size (k : Nat) (x) (h : n.sizes[k]? = some x) : Field t n r (t.sizesAt + 4 * k,le32 x)
  | hash (k : Nat) (x) (h : n.hashes[k]? = some x) : Field t n r (t.hashesAt + 8 * k,le64 x)
  | window (k : Nat) (x) (h : n.windows[k]? = some x) : Field t n r (t.windowsAt + 8 * k,le64 x)
  | symbol (k : Nat) (x) (h : n.symbols[k]? = some x) : Field t n r (t.symbolsAt + 4 * k,le32 x)
  | record (w) (h : w ∈ r) : Field t n r w

/-- Each value that changed is written. -/
structure Renewed (t n : Tables) (ws : List Write) : Prop where
  sizes : ∀ (k : Nat) a b, t.sizes[k]? = some a → n.sizes[k]? = some b → a = b ∨ (t.sizesAt + 4 * k,le32 b) ∈ ws
  hashes : ∀ (k : Nat) a b, t.hashes[k]? = some a → n.hashes[k]? = some b → a = b ∨ (t.hashesAt + 8 * k,le64 b) ∈ ws
  windows : ∀ (k : Nat) a b, t.windows[k]? = some a → n.windows[k]? = some b → a = b ∨ (t.windowsAt + 8 * k,le64 b) ∈ ws
  symbols : ∀ (k : Nat) a b, t.symbols[k]? = some a → n.symbols[k]? = some b → a = b ∨ (t.symbolsAt + 4 * k,le32 b) ∈ ws

/-- The relocation records are behind the tables, and no two of the writes disagree. -/
structure Behind (t : Tables) (r : List Write) : Prop where
  after : ∀ w ∈ r, t.stop ≤ w.1
  agree : ∀ a ∈ r, ∀ b ∈ r, FieldRepairs.Agree a b

theorem order (t : Tables) : 112 + t.flags.length ≤ t.sizesAt ∧ t.sizesAt + 4 * t.sizes.length ≤ t.hashesAt ∧ t.hashesAt + 8 * t.hashes.length = t.windowsAt ∧
    t.windowsAt + 8 * t.windows.length = t.offsetsAt ∧ t.offsetsAt + 4 * t.offsets.length ≤ t.lengthsAt ∧ t.lengthsAt + 4 * t.lengths.length ≤ t.symbolsAt ∧
    t.symbolsAt + 4 * t.symbols.length ≤ t.slotsAt ∧ t.slotsAt + 8 * t.slots.length = t.dynamicAt ∧ t.dynamicAt + 8 * t.dynamic.length = t.framesAt ∧
    t.framesAt + 16 * t.frames.length = t.jobsAt ∧ t.jobsAt + 16 * t.jobs.length = t.stop :=
  ⟨up_le _,up_le _,rfl,rfl,up_le _,up_le _,up_le _,rfl,rfl,rfl,rfl⟩

/-- Where such a write can be. -/
theorem Field.place {t n : Tables} {r w} (alike : Alike t n) (behind : Behind t r) (h : Field t n r w) :
    (∃ k x, n.sizes[k]? = some x ∧ k < t.sizes.length ∧ w = (t.sizesAt + 4 * k,le32 x)) ∨ (∃ k x, n.hashes[k]? = some x ∧ k < t.hashes.length ∧ w = (t.hashesAt + 8 * k,le64 x)) ∨
    (∃ k x, n.windows[k]? = some x ∧ k < t.windows.length ∧ w = (t.windowsAt + 8 * k,le64 x)) ∨ (∃ k x, n.symbols[k]? = some x ∧ k < t.symbols.length ∧ w = (t.symbolsAt + 4 * k,le32 x)) ∨
    (w ∈ r ∧ t.stop ≤ w.1) := by
  have lt {A : Type} {l : List A} {k : Nat} {x} (h : l[k]? = some x) : k < l.length := (List.getElem?_eq_some_iff.mp h).1
  cases h with
  | size k x h => exact .inl ⟨k,x,h,alike.sizes ▸ lt h,rfl⟩
  | hash k x h => exact .inr (.inl ⟨k,x,h,alike.hashes ▸ lt h,rfl⟩)
  | window k x h => exact .inr (.inr (.inl ⟨k,x,h,alike.windows ▸ lt h,rfl⟩))
  | symbol k x h => exact .inr (.inr (.inr (.inl ⟨k,x,h,alike.symbols ▸ lt h,rfl⟩)))
  | record w h => exact .inr (.inr (.inr (.inr ⟨h,behind.after w h⟩)))

/-- Such writes never disagree. -/
theorem agree {t n : Tables} {r ws} (alike : Alike t n) (behind : Behind t r) (fields : ∀ w ∈ ws, Field t n r w) {len : Nat} (room : ∀ w ∈ ws, w.1 + w.2.length ≤ len) : Sound ws len := by
  refine ⟨room,fun a ma b mb => ?_⟩
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩ := order t
  have same {A : Type} {l : List A} {j k : Nat} {x y : A} (e : j = k) (hx : l[j]? = some x) (hy : l[k]? = some y) : x = y := by subst e; exact Option.some.inj (hx.symm.trans hy)
  rcases (fields a ma).place alike behind with ⟨j,x,hx,lj,rfl⟩ | ⟨j,x,hx,lj,rfl⟩ | ⟨j,x,hx,lj,rfl⟩ | ⟨j,x,hx,lj,rfl⟩ | ⟨ha,la⟩ <;>
    rcases (fields b mb).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩ <;>
    first
    | exact behind.agree _ ha _ hb
    | (refine agree_of ?_
       by_cases e : j = k
       · left; have := same e hx hy; subst e; subst this; rfl
       · right; unfold Apart; simp only [le32_length,le64_length]; omega)
    | (refine agree_of (.inr ?_); unfold Apart; simp only [le32_length,le64_length]; omega)

/-- **The writes leave the new tables**, and the header before them. -/
theorem tables_renewed {t n : Tables} {r ws : List Write} {d : Bytes} (alike : Alike t n) (behind : Behind t r) (stored : Stored t d) (fields : ∀ w ∈ ws, Field t n r w)
    (room : ∀ w ∈ ws, w.1 + w.2.length ≤ d.length) (renewed : Renewed t n ws) : Stored n (written d ws) ∧ (written d ws).take 112 = d.take 112 := by
  have sound := agree alike behind fields room
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩ := order t
  have a1 : n.sizesAt = t.sizesAt := by simp only [Tables.sizesAt,alike.flags]
  have a2 : n.hashesAt = t.hashesAt := by simp only [Tables.hashesAt,a1,alike.sizes]
  have a3 : n.windowsAt = t.windowsAt := by simp only [Tables.windowsAt,a2,alike.hashes]
  have a4 : n.offsetsAt = t.offsetsAt := by simp only [Tables.offsetsAt,a3,alike.windows]
  have a5 : n.lengthsAt = t.lengthsAt := by simp only [Tables.lengthsAt,a4,alike.offsets]
  have a6 : n.symbolsAt = t.symbolsAt := by simp only [Tables.symbolsAt,a5,alike.lengths]
  have a7 : n.slotsAt = t.slotsAt := by simp only [Tables.slotsAt,a6,alike.symbols]
  have a8 : n.dynamicAt = t.dynamicAt := by simp only [Tables.dynamicAt,a7,alike.slots]
  have a9 : n.framesAt = t.framesAt := by simp only [Tables.framesAt,a8,alike.dynamic]
  have a10 : n.jobsAt = t.jobsAt := by simp only [Tables.jobsAt,a9,alike.frames]
  -- What is outside of the four tables stays.
  have stays {p : Nat} {x : Bytes} (was : At d p x) (out : p + x.length ≤ t.sizesAt ∨ (t.offsetsAt ≤ p ∧ p + x.length ≤ t.symbolsAt) ∨ (t.slotsAt ≤ p ∧ p + x.length ≤ t.stop)) :
      At (written d ws) p x := by
    refine kept sound was fun w m => ?_
    rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩ <;>
      (unfold Apart; simp only [le32_length,le64_length]; omega)
  have l4 := CacheGc.words4_length; have l8 := CacheGc.words8_length
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [alike.flags]; exact stays stored.flags (by omega)
    · rw [a1]
      refine table_renewed (enc := le32) le32_length sound stored.sizes alike.sizes.symm renewed.sizes fun w m => ?_
      change Apart w (_,CacheGc.words4 _) ∨ _
      rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩
      · exact .inr ⟨k,y,hy,rfl⟩
      all_goals (left; unfold Apart; simp only [le32_length,le64_length,l4]; omega)
    · rw [a2]
      refine table_renewed (enc := le64) le64_length sound stored.hashes alike.hashes.symm renewed.hashes fun w m => ?_
      change Apart w (_,CacheGc.words8 _) ∨ _
      rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩
      · left; unfold Apart; simp only [le32_length,le64_length,l8]; omega
      · exact .inr ⟨k,y,hy,rfl⟩
      all_goals (left; unfold Apart; simp only [le32_length,le64_length,l8]; omega)
    · rw [a3]
      refine table_renewed (enc := le64) le64_length sound stored.windows alike.windows.symm renewed.windows fun w m => ?_
      change Apart w (_,CacheGc.words8 _) ∨ _
      rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩
      · left; unfold Apart; simp only [le32_length,le64_length,l8]; omega
      · left; unfold Apart; simp only [le32_length,le64_length,l8]; omega
      · exact .inr ⟨k,y,hy,rfl⟩
      all_goals (left; unfold Apart; simp only [le32_length,le64_length,l8]; omega)
    · rw [a4,alike.offsets]; exact stays stored.offsets (by rw [l4]; omega)
    · rw [a5,alike.lengths]; exact stays stored.lengths (by rw [l4]; omega)
    · rw [a6]
      refine table_renewed (enc := le32) le32_length sound stored.symbols alike.symbols.symm renewed.symbols fun w m => ?_
      change Apart w (_,CacheGc.words4 _) ∨ _
      rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩
      case inr.inr.inr.inl => exact .inr ⟨k,y,hy,rfl⟩
      all_goals (left; unfold Apart; simp only [le32_length,le64_length,l4]; omega)
    · rw [a7,alike.slots]; exact stays stored.slots (by rw [pairs_length]; omega)
    · rw [a8,alike.dynamic]; exact stays stored.dynamic (by rw [pairs_length]; omega)
    · rw [a9,alike.frames]; exact stays stored.frames (by rw [triples_length]; omega)
    · rw [a10,alike.jobs]; exact stays stored.jobs (by rw [triples_length]; omega)
  · have room : 112 ≤ d.length := by have := stored.flags.2; omega
    have head : At d 0 (d.take 112) := ⟨by simp [part,Stub.field],by rw [List.length_take]; omega⟩
    have := (stays head (by rw [List.length_take]; omega)).1
    rw [part,Stub.field,List.drop_zero,List.length_take,Nat.min_eq_left room] at this
    exact this

/-! ### From rows to sections -/

/-- Row `k` belongs to a section, and that is its value. -/
theorem row_section {A : Type} (has : Std.U8 → Bool) (zero : A) : ∀ (fs : Bytes) (xs : List A) (n k : Nat) (x : A), xs.length = fs.countP has → xs[k]? = some x →
    ∃ s : Nat, (places has fs n)[s]? = some (some (n + k + 1)) ∧ (spread has zero fs xs)[s]? = some x
  | [], xs, n, k, x, len, h => by
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst this; simp at h
  | f :: fs, xs, n, k, x, len, h => by
    by_cases yes : has f = true
    · rw [List.countP_cons_of_pos yes] at len
      rcases xs with _ | ⟨y,xs⟩
      · simp at h
      · rw [places,spread,ite_eq_left yes,ite_eq_left yes]
        cases k with
        | zero => exact ⟨0,rfl,by simpa using h⟩
        | succ k =>
          obtain ⟨s,a,b⟩ := row_section has zero fs xs (n+1) k x (by simpa using len) (by simpa using h)
          exact ⟨s+1,by rw [List.getElem?_cons_succ,a]; congr 2; omega,by simpa using b⟩
    · rw [List.countP_cons_of_neg yes] at len
      obtain ⟨s,a,b⟩ := row_section has zero fs xs n k x len h
      exact ⟨s+1,by rw [places,ite_eq_right yes]; exact a,by rw [spread,ite_eq_right yes]; exact b⟩

/-- A section with a row has the value there. -/
theorem section_row {A : Type} (has : Std.U8 → Bool) (zero : A) : ∀ (fs : Bytes) (n s m : Nat), (places has fs n)[s]? = some (some m) →
    ∃ k, m = n + k + 1 ∧ k < fs.countP has ∧ ∀ xs : List A, xs.length = fs.countP has → (spread has zero fs xs)[s]? = xs[k]?
  | [], n, s, m, h => by simp [places] at h
  | f :: fs, n, s, m, h => by
    by_cases yes : has f = true
    · rw [places,ite_eq_left yes] at h
      rw [List.countP_cons_of_pos yes]
      cases s with
      | zero =>
        refine ⟨0,by simpa using h.symm,by omega,fun xs len => ?_⟩
        rcases xs with _ | ⟨y,xs⟩
        · simp at len
        · rw [spread,ite_eq_left yes]; rfl
      | succ s =>
        obtain ⟨k,e,lt,all⟩ := section_row has zero fs (n+1) s m h
        refine ⟨k+1,by omega,by omega,fun xs len => ?_⟩
        rcases xs with _ | ⟨y,xs⟩
        · simp at len
        · rw [spread,ite_eq_left yes]; exact all xs (by simpa using len)
    · rw [places,ite_eq_right yes] at h
      rw [List.countP_cons_of_neg yes]
      cases s with
      | zero => simp at h
      | succ s =>
        obtain ⟨k,e,lt,all⟩ := section_row has zero fs n s m h
        exact ⟨k,e,lt,fun xs len => by rw [spread,ite_eq_right yes]; exact all xs len⟩

#print axioms tables_renewed
end RecordRepairs
