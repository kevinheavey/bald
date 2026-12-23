import SystemLinkLoaded

/-! Each word that a `View` describes has the described value in memory, after any sequence
of first calls. So the results about views, for our own files and for those of other linkers,
are results about running programs. -/
namespace SystemLink.View
open Std Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Cell Call)

variable {v : View} {b : ByteArray} {l : Loader}

/-- A jump slot that is bound late has its value only after the first call. -/
def Ready (v : View) (l : Loader) (history : List Call) (a : Nat) : Prop :=
  ∀ e ∈ v.entries, e.site = a → v.machine.request e.code = some .jump →
    v.eager = true ∨ (Runtime.first (l.bias+a) history).isSome = true

theorem Word.eval_lt (c : Choice) (w : Word) : w.eval c < 2^64 := by
  cases w <;> simp only [Word.eval] <;> omega

/-- What a relocated word holds. -/
theorem relocated_word (usual : v.Usual) (apart : (v.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) {e : Entry} (mem : e ∈ v.entries) {w : Word}
    (means : v.word b e.site = some w) (listed : v.sites[e.site]? = some e) (history : List Call)
    (ready : Ready v l history e.site) :
    peek 8 (v.memory b l history) (l.bias+e.site) = w.eval l.toChoice := by
  have ready := ready e mem rfl
  simp only [word,listed,whole_usual usual,Bool.false_eq_true,ite_false] at means
  have value := entry_loaded (l := l) usual apart mem
  unfold written Runtime.content cell action at value
  cases h : v.machine.request e.code with
  | none => simp [h] at means
  | some r =>
    simp only [h] at means value ready
    cases r <;> simp only [Option.some.injEq,reduceCtorEq] at means <;> subst means <;>
      simp only [Machine.written,slot_eight usual,written_eight usual] at value
    case jump =>
      have value := peek_word (n := l.find e.row) (by
        rw [value (by simp) history]
        rcases ready rfl with now | called
        · simp only [now,ite_true]
          split
          · rename_i eq _; injection eq with eq; subst eq; simp [Ifunc.Plan.value]
          · rfl
        · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp called
          simp [hc,Ifunc.Plan.value])
      simpa [Word.eval] using value
    all_goals exact peek_word (value (by simp) history)

/-- What the slot of a late function holds before the first call. -/
theorem pending_word (usual : v.Usual) (apart : (v.writes b).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) {e : Entry} (mem : e ∈ v.entries)
    (jump : v.machine.request e.code = some .jump) (late : v.eager = false) {history : List Call}
    (cold : Runtime.first (l.bias+e.site) history = none) :
    peek 8 (v.memory b l history) (l.bias+e.site) = (l.bias+v.stored b e.site) % 2^64 := by
  have size : v.written b e = 8 := by simp [written,jump,Machine.written,written_eight usual]
  have value := entry_loaded (l := l) usual apart mem (by rw [size]; decide) history
  rw [size] at value
  apply peek_word
  rw [value]
  simp [Runtime.content,cell,action,jump,late,cold]

theorem mapped_byte (ok : Mapping.layoutOk v.segments b.size = true) {a n p : Nat}
    (at_ : v.offset b a n = some p) (bias : Nat) {i : Nat} (lt : i < n) :
    v.mapped b bias (bias+(a+i)) = bytes b (p+i) := by
  have := (Mapping.loaded_range ok at_ (bytes b) i lt).2
  simp [mapped,this]

/-- The memory of this model is one that the comparison of files speaks about. -/
theorem memory_loads (usual : v.Usual) (ok : Mapping.layoutOk v.segments b.size = true) (history : List Call) :
    Compare.Loads v b l.bias (v.memory b l history) := by
  intro a n p q at_ lt away
  rw [Nat.add_assoc,untouched usual away,mapped_byte ok at_ _ lt]

/-- What a word holds that the loader leaves alone. -/
theorem fixed_word (usual : v.Usual) (ok : Mapping.layoutOk v.segments b.size = true) {a p : Nat} (at_ : v.offset b a 8 = some p)
    (away : ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+8 ≤ w.1) (history : List Call) :
    peek 8 (v.memory b l history) (l.bias+a) = number b p 8 := by
  unfold peek number
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  rw [memory_loads usual ok history a 8 p i at_ hi fun w hw => by have := away w hw; omega]

theorem number_small (b : ByteArray) (p n : Nat) : number b p n < 256^n := by
  have small : ∀ xs : List Nat, (∀ x ∈ xs, x < 256) → value xs < 256^xs.length := by
    intro xs
    induction xs with
    | nil => simp [value]
    | cons x xs ih =>
      intro h
      have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      simp only [value,List.length_cons,Nat.pow_succ]
      omega
  have := small (Store.read (bytes b) p n) fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    unfold bytes
    split
    · exact UInt8.toNat_lt _
    · decide
  simpa [number] using this

/-! ## What reading a file promises -/

/-- The relocation found at an address is one of the file's. -/
theorem Read.listed (r : v.Read b) {a : Nat} {e : Entry} (hit : v.sites[a]? = some e) : e ∈ v.entries ∧ e.site = a := by
  rw [r.sites] at hit
  have : ∀ (es : List Entry) (m : HashMap Nat Entry), (es.foldl (fun m e => m.insert e.site e) m)[a]? = some e →
      (e ∈ es ∧ e.site = a) ∨ m[a]? = some e := by
    intro es
    induction es with
    | nil => exact fun m h => .inr h
    | cons d es ih =>
      intro m h
      rcases ih _ h with ⟨mem,eq⟩ | h
      · exact .inl ⟨List.mem_cons_of_mem _ mem,eq⟩
      · rw [HashMap.getElem?_insert] at h
        split at h
        · rename_i same
          injection h with h
          subst h
          exact .inl ⟨List.mem_cons_self,by simpa using same⟩
        · exact .inr h
  rcases this _ _ hit with h | h
  · exact h
  · simp at h

/-- After startup, a word of the file holds what the view says. The two conditions
matter for a function that is bound late, and for a word next to a relocation. -/
theorem word_loaded (usual : v.Usual) (r : v.Read b) {a : Nat} {w : Word} (means : v.word b a = some w)
    (history : List Call) (ready : Ready v l history a)
    (alone : v.sites[a]? = none → ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+8 ≤ w.1) :
    peek 8 (v.memory b l history) (l.bias+a) = w.eval l.toChoice := by
  cases hit : v.sites[a]? with
  | some e =>
    obtain ⟨mem,eq⟩ := r.listed hit
    subst eq
    exact relocated_word usual r.apart mem means hit history ready
  | none =>
    have means := means
    simp only [word,hit,Option.map_eq_some_iff] at means
    obtain ⟨p,at_,rfl⟩ := means
    rw [written_eight usual] at at_
    rw [address_usual usual,fixed_word usual r.layout at_ (alone hit) history,Word.eval,Nat.mod_eq_of_lt (number_small b p 8)]

end SystemLink.View
