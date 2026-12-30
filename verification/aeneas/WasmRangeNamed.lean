import WasmRange
import WasmCustomNames
import WasmLinkNumbered
import WasmLinkEnclosed

/-! The names of read-only data and of the ends of sections, in terms of the claim. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_values
open WasmLink.Meaning (Link Image Thing)
open WasmCustomNames (Named)
namespace WasmRange

/-! ## Names -/

private theorem prefix_ok {n k : String} {label : Str} {h} (named : Named n label) (plain : CoreLink.spell k.toByteArray = k) :
    (toStr k h).val <+: label.val ↔ n.startsWith k = true := by
  have := named.starts (h := h) plain
  rw [starts_ok] at this
  have := (Result.ok.injEq ..).mp this
  rw [← this,decide_eq_true_eq]

private theorem empty_ok {n : String} {label : Str} (named : Named n label) : label.val = [] ↔ n = "" := by
  have := named.letters
  constructor
  · intro e
    rw [e] at this
    exact String.toList_inj.mp (by simpa [CoreLink.letters] using this)
  · rintro rfl
    simpa [CoreLink.letters] using this.symm

/-- All segments whose names begin with `.rodata` are read-only data. -/
theorem read_only {n : String} {label : Str} {tls : Bool} (named : Named n label) : sectionOf label tls = some (toStr "") ↔ n.startsWith ".rodata" = true := by
  refine Iff.trans ?_ (prefix_ok (h := by rw [U32.max_eq]; decide +kernel) named (by decide))
  unfold sectionOf
  split
  · next h => simp [h]
  · next h =>
    simp only [h,iff_false]
    split
    · simp
    · next h' =>
      intro e
      exact h' (.inr (.inl (by rw [Option.some.inj e]; simp [toStr])))

/-- The section of a name that C can spell has the segments of that name, except for thread-locals. -/
theorem same_section {n target : String} {label q : Str} {tls : Bool} (named : Named n label) (own : Named target q) (some_ : target ≠ "")
    (plain : target.startsWith "." = false) : sectionOf label tls = some q ↔ n = target ∧ tls = false := by
  have long : q.val ≠ [] := fun e => some_ ((empty_ok own).mp e)
  have dotted : ¬(toStr ".").val <+: q.val := fun h => by rw [(prefix_ok own (by decide)).mp h] at plain; cases plain
  have long_dotted : ¬(toStr ".rodata").val <+: q.val := fun h => by
    have := (prefix_ok own (by decide)).mp h
    rw [String.startsWith_string_iff] at this
    rw [Bool.eq_false_iff,ne_eq,String.startsWith_string_iff] at plain
    exact plain (List.IsPrefix.trans (by decide) this)
  have same : label = q → n = target := by rintro rfl; exact named.trans own.symm
  unfold sectionOf
  constructor
  · intro h
    split at h
    · exact absurd (by rw [← Option.some.inj h]; simp [toStr]) long
    · split at h
      · cases h
      · next h' => exact ⟨same (Option.some.inj h),by cases tls <;> simp_all⟩
  · rintro ⟨rfl,rfl⟩
    have : label = q := by
      refine Slice.ext _ _ ((List.map_inj_right (f := fun b : Std.U8 => b.val) fun _ _ => UScalar.eq_of_val_eq).mp ?_)
      exact named.letters.symm.trans own.letters
    subst this
    rw [ite_eq_right long_dotted,ite_eq_right (by simp [dotted,long])]

/-! ## Numbers -/

/-- The rows that `assign` passes for the live segments, with the place that each got: what a number covers is within that of its segment. -/
def Placed (l : Link) (im : Image) (rows : List Row) (at_ : Key → Nat × Nat) : Prop :=
  ∀ f s p n x info bytes fixups, im.at (.data f s p) = some n → l.span? (.data f s p) n = some x → l.segment? f s = some (info,bytes,fixups) →
    ∃ r ∈ rows, Named info.«name» r.1 ∧ (r.2.1 = true ↔ info.flags &&& 2 ≠ 0) ∧ (at_ r.2.2).1 ≤ n ∧ n+x.size ≤ (at_ r.2.2).2

/-- What Bald gives a symbol about section `q`, one end of its range. It is `empty` for a section without segments. -/
def Gives (v : Table) (q : Str) (empty : Std.U64) (first : Bool) (n : Nat) : Prop := ∃ r m, look v q = some r ∧ range.bound r first empty = ok m ∧ m.val = n

private theorem outer {v : Table} {q : Str} {empty : Std.U64} {spans : List (Nat × Nat)} (right : ∀ r, look v q = some r → Around r spans) {s} (mem : s ∈ spans) :
    (∀ n, Gives v q empty true n → n ≤ s.1) ∧ ∀ n, Gives v q empty false n → s.2 ≤ n := by
  constructor <;>
  · rintro n ⟨r,m,found,run,rfl⟩
    have := right r found
    rw [bound_exact run]
    cases r with
    | none => rw [show spans = [] from this] at mem; cases mem
    | some p => exact (by first | exact (this.1 s mem).1 | exact (this.1 s mem).2)

/-- **`__rodata_start` and `__rodata_end`** are around all read-only data. -/
theorem read_only_ok {empty : Std.U64} {l : Link} {im : Image} {rows : List Row} {at_ : Key → Nat × Nat} (placed : Placed l im rows at_) {v : Table}
    (right : ∀ r, look v (toStr "") = some r → Around r (spansOf at_ (toStr "") rows)) {t : Thing} {a : Nat} {x} (at' : im.at t = some a)
    (is : l.readOnly t = true) (span : l.span? t a = some x) :
    (∀ n, Gives v (toStr "") empty true n → n ≤ x.start) ∧ ∀ n, Gives v (toStr "") empty false n → x.start+x.size ≤ n := by
  cases t with
  | data f s p =>
    unfold Link.readOnly at is
    obtain ⟨⟨info,bytes,fixups⟩,seg,called⟩ := (Option.any_eq_true ..).mp is
    obtain ⟨r,mem,named,_,lo,hi⟩ := placed f s p a x info bytes fixups at' span seg
    have start : x.start = a := by
      unfold Link.span? at span
      dsimp only at span
      rw [seg] at span
      cases span; rfl
    have := outer (empty := empty) right (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,by simpa using (read_only named).mpr called⟩,rfl⟩)
    rw [start]
    exact ⟨fun n h => Nat.le_trans (this.1 n h) lo,fun n h => Nat.le_trans hi (this.2 n h)⟩
  | _ => cases is

/-- **Nothing of a section is outside its bounds.** -/
theorem bounds_within {empty : Std.U64} {l : Link} {im : Image} {rows : List Row} {at_ : Key → Nat × Nat} (placed : Placed l im rows at_) {v : Table} {q : Str} {target : String}
    (own : Named target q) (some_ : target ≠ "") (plain : target.startsWith "." = false)
    (right : ∀ r, look v q = some r → Around r (spansOf at_ q rows)) {a b : Nat} (start : Gives v q empty true a) (stop : Gives v q empty false b) :
    ∀ c ∈ l.section_ target, ∀ p n x, im.at (.data c.1 c.2 p) = some n → l.span? (.data c.1 c.2 p) n = some x → a ≤ n ∧ n+x.size ≤ b := by
  rintro ⟨f,s⟩ mem p n x at' span
  unfold Link.section_ at mem
  obtain ⟨f',_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨sg,i⟩,there,mem⟩ := List.mem_filterMap.mp mem
  dsimp only at mem
  split at mem
  · next is =>
    cases mem
    cases file : l.files[f]? with
    | none => simp [file] at there
    | some o =>
      have inside := (List.mem_zipIdx_iff_getElem?.mp there)
      cases seg : l.segment? f s with
      | none => unfold Link.span? at span; dsimp only at span; rw [seg] at span; cases span
      | some found =>
        obtain ⟨info,bytes,fixups⟩ := found
        have : info = sg := by
          unfold Link.segment? at seg
          rw [file] at seg
          simp only [Option.bind_eq_bind,Option.bind_some,is.2.2,ite_true] at seg
          obtain ⟨g,got,seg⟩ := Option.bind_eq_some_iff.mp seg
          obtain ⟨_,_,seg⟩ := Option.bind_eq_some_iff.mp seg
          obtain ⟨_,_,seg⟩ := Option.bind_eq_some_iff.mp seg
          cases seg
          simp only [file,Option.map_some,Option.getD_some,Array.getElem?_toList] at inside
          exact Option.some.inj (got.symm.trans inside)
        subst this
        obtain ⟨r,mem,named,tls,lo,hi⟩ := placed f s p n x info bytes fixups at' span seg
        have free : r.2.1 = false := by
          cases h : r.2.1 with
          | false => rfl
          | true => exact absurd is.2.1 (tls.mp h)
        have := outer (empty := empty) right (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,by simpa using (same_section named own some_ plain).mpr ⟨is.1,free⟩⟩,rfl⟩)
        exact ⟨Nat.le_trans (this.1 _ start) lo,Nat.le_trans hi (this.2 _ stop)⟩
  · cases mem

/-- **`__start_` and `__stop_`** are the first start and the last end of the section's segments. `Run.walk` in
[WasmPlaceWalk](WasmPlaceWalk.lean) goes on from here, and `encloses_strings` in [WasmLinkEnclosed](../WasmLinkEnclosed.lean) if there are strings. -/
theorem bounds_ends {v : Table} {q : Str} {empty : Std.U64} {spans : List (Nat × Nat)} (right : ∀ r, look v q = some r → Around r spans) {a b : Nat}
    (start : Gives v q empty true a) (stop : Gives v q empty false b) :
    spans = [] ∧ a = b ∨ (∀ s ∈ spans, a ≤ s.1) ∧ (∃ s ∈ spans, s.1 = a) ∧ (∀ s ∈ spans, s.2 ≤ b) ∧ ∃ s ∈ spans, s.2 = b := by
  obtain ⟨r,m,found,run,rfl⟩ := start
  obtain ⟨r',m',found',run',rfl⟩ := stop
  cases found.symm.trans found'
  have around := right r found
  rw [bound_exact run,bound_exact run']
  cases r with
  | none => exact .inl ⟨around,rfl⟩
  | some p => exact .inr ⟨fun s mem => (around.1 s mem).1,around.2.1,fun s mem => (around.1 s mem).2,around.2.2⟩

#print axioms read_only_ok
#print axioms bounds_ends
#print axioms bounds_within
end WasmRange
