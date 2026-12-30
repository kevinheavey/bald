import WasmLinkParseExpr
import WasmLinkParseLists

/-! The sections of a file by number: they are its frames, and the Lean linker counts the custom ones in order. -/
namespace WasmLink.Parse
open CoreLink
open _root_.WasmLink.Tables

theorem blob_local : Local Codec.blob.get := Local.bind (.unsigned 32) fun n => by
  intro e i v j b p h stands
  unfold Get.bytes at h ⊢
  split at h
  · rename_i fits
    cases h
    have := stands.bound
    rw [ite_eq_left (show p+i+n ≤ b.size by omega)]
    have same : e.extract i (i+n) = b.extract (p+i) (p+i+n) := by
      conv => lhs; rw [← stands.extract]
      rw [ByteArray.extract_extract, Nat.min_eq_left (by omega), Nat.add_assoc]
    rw [same, Nat.add_assoc]
  · cases h

theorem frame_local : Local (Codec.pair .byte .blob).get := Local.bind .byte fun _ => Local.bind blob_local fun _ => .pure _

/-- The frames after the header, as `readSections` finds them. -/
theorem sections_frames {b e : ByteArray} {o : Nat} (stands : At b o e) (all_ : o+e.size = b.size) (n : Nat) : ∀ {m i q : Nat} {found w : Array WasmLink.Tables.Part} {ss ss' : Array Section},
    Get.fill (Codec.pair .byte .blob).get n found e i = .ok (w, q) → readSections b m (o+i) ss = .ok ss' →
    ss.toList.map (fun s => (s.id, s.contents)) = found.toList → ss'.toList.map (fun s => (s.id, s.contents)) = w.toList := by
  have stop {m i : Nat} {ss ss' : Array Section} (h : readSections b m (o+i) ss = .ok ss') (last : i = e.size) : ss' = ss := by
    cases m with
    | zero => cases h
    | succ m =>
      unfold readSections at h
      rw [ite_eq_left (by omega)] at h
      cases h; rfl
  induction n with
  | zero =>
    intro m i q found w ss ss' h k same
    unfold Get.fill at h
    split at h
    · rename_i last
      cases h
      rw [stop k last, same]
    · cases h
  | succ n ih =>
    intro m i q found w ss ss' h k same
    unfold Get.fill at h
    split at h
    · rename_i last
      cases h
      rw [stop k last, same]
    · rename_i more
      obtain ⟨x, r, one, rest⟩ := get_bind.1 h
      cases m with
      | zero => cases k
      | succ m =>
        unfold readSections at k
        rw [ite_eq_right (by omega)] at k
        unfold readSection at k
        rw [frame_local _ _ _ _ _ _ one stands] at k
        exact ih (i := r) (ss := ss.push { id := x.1, first := o+i, stop := o+r, contents := x.2 }) rest k (by simp [same])

theorem layout_frames {b : ByteArray} {m : Module} {ss : Array Section} (h : readLayout b = .ok (m, ss)) : ∃ parts, frames.get (b.extract header.size b.size) = .ok parts ∧
    ss.toList.map (fun s => (s.id, s.contents)) = parts.toList ∧ ((parts.toList.filter (·.1 != 0)).map (·.1)).Sublist order := by
  unfold readLayout at h
  obtain ⟨m', dec, h⟩ := bind_ok.1 h
  obtain ⟨ss', run, h⟩ := bind_ok.1 h
  cases h
  unfold decode at dec
  obtain ⟨_, start, dec⟩ := bind_ok.1 dec
  obtain ⟨parts, read, dec⟩ := bind_ok.1 dec
  obtain ⟨customs, _, dec⟩ := bind_ok.1 dec
  unfold Tables.tables at dec
  obtain ⟨_, ordered, _⟩ := bind_ok.1 dec
  have start := require_ok.1 start
  simp only [Bool.and_eq_true, decide_eq_true_eq] at start
  refine ⟨parts, read, ?_, by simpa [getParts] using require_ok.1 ordered⟩
  unfold frames Codec.all at read
  obtain ⟨⟨w, q⟩, fill, read⟩ := bind_ok.1 read
  cases read
  exact sections_frames (stands_extract start.1 (Nat.le_refl _)) (by simp; omega) _ fill run (by simp)

/-- The numbers of the custom sections after `n` of them. -/
def counted : Nat → List Section → List (Option Nat)
  | _, [] => []
  | n, s :: ss => if s.id == 0 then some n :: counted (n+1) ss else none :: counted n ss

theorem number_customs (m : Module) (ss : Array Section) : (number m ss).customs.toList = counted 0 ss.toList := by
  suffices all : ∀ (l : List Section) (found : Array (Option Nat)) (n : Nat),
      (l.foldl (init := (found, n)) fun (found, n) s => if s.id == 0 then (found.push (some n), n+1) else (found.push none, n)).1.toList = found.toList ++ counted n l by
    unfold number
    rw [← Array.foldl_toList]
    simpa using all ss.toList #[] 0
  intro l
  induction l with
  | nil => intro found n; simp [counted]
  | cons s l ih =>
    intro found n
    rw [List.foldl_cons, counted]
    dsimp only
    by_cases h : (s.id == 0) = true
    · rw [ite_eq_left h, ite_eq_left h, ih]; simp
    · rw [ite_eq_right h, ite_eq_right h, ih]; simp

theorem counted_at {l : List Section} : ∀ {n t i : Nat}, (counted n l)[t]? = some (some i) → n ≤ i ∧ ∃ s, l[t]? = some s ∧ s.id = 0 := by
  induction l with
  | nil => intro n t i h; simp [counted] at h
  | cons s l ih =>
    intro n t i h
    unfold counted at h
    by_cases zero : (s.id == 0) = true
    · rw [ite_eq_left zero] at h
      cases t with
      | zero => simp at h; exact ⟨by omega, s, rfl, by simpa using zero⟩
      | succ t =>
        have ⟨a, b⟩ := ih (n := n+1) (t := t) (i := i) (by simpa using h)
        exact ⟨by omega, by simpa using b⟩
    · rw [ite_eq_right zero] at h
      cases t with
      | zero => simp at h
      | succ t =>
        have ⟨a, b⟩ := ih (n := n) (t := t) (i := i) (by simpa using h)
        exact ⟨a, by simpa using b⟩

theorem counted_once {l : List Section} : ∀ {n a b i : Nat}, (counted n l)[a]? = some (some i) → (counted n l)[b]? = some (some i) → a = b := by
  induction l with
  | nil => intro n a b i h; simp [counted] at h
  | cons s l ih =>
    intro n a b i h k
    unfold counted at h k
    by_cases zero : (s.id == 0) = true
    · rw [ite_eq_left zero] at h k
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ b =>
          have := (counted_at (l := l) (n := n+1) (t := b) (i := i) (by simpa using k)).1
          simp at h; omega
      | succ a =>
        cases b with
        | zero =>
          have := (counted_at (l := l) (n := n+1) (t := a) (i := i) (by simpa using h)).1
          simp at k; omega
        | succ b => rw [ih (n := n+1) (a := a) (b := b) (i := i) (by simpa using h) (by simpa using k)]
    · rw [ite_eq_right zero] at h k
      cases a with
      | zero => simp at h
      | succ a => cases b with
        | zero => simp at k
        | succ b => rw [ih (n := n) (a := a) (b := b) (i := i) (by simpa using h) (by simpa using k)]

theorem numbered_customs {l : List Section} : ∀ {n t : Nat} {s : Section}, l[t]? = some s → s.id = 0 → ∃ i, (counted n l)[t]? = some (some i) := by
  induction l with
  | nil => intro n t s h; simp at h
  | cons x l ih =>
    intro n t s h zero
    unfold counted
    cases t with
    | zero => simp at h; subst h; simp [zero]
    | succ t =>
      split
      · simpa using ih (n := n+1) (t := t) (by simpa using h) zero
      · simpa using ih (n := n) (t := t) (by simpa using h) zero

/-- The custom sections of the module are those of the file, in order. -/
theorem customs_at {f : WasmLink.Tables.Part → Result Custom} {l : List Section} : ∀ {n t i : Nat} {cs : List Custom} {s : Section},
    ((l.map fun s => (s.id, s.contents)).filter (·.1 == 0)).mapM f = .ok cs → (counted n l)[t]? = some (some i) → l[t]? = some s →
    ∃ c, cs[i-n]? = some c ∧ f (s.id, s.contents) = .ok c := by
  induction l with
  | nil => intro n t i cs s h k; simp [counted] at k
  | cons x l ih =>
    intro n t i cs s h k e
    unfold counted at k
    by_cases zero : (x.id == 0) = true
    · rw [ite_eq_left zero] at k
      rw [List.map_cons, List.filter_cons, ite_eq_left zero, List.mapM_cons] at h
      obtain ⟨c, one, h⟩ := bind_ok.1 h
      obtain ⟨rest, more, h⟩ := bind_ok.1 h
      cases h
      cases t with
      | zero =>
        simp at k e
        subst k; subst e
        exact ⟨c, by simp, one⟩
      | succ t =>
        have k : (counted (n+1) l)[t]? = some (some i) := by simpa using k
        have low := (counted_at k).1
        obtain ⟨d, a, b⟩ := ih more k (by simpa using e)
        exact ⟨d, by rw [show i-n = (i-(n+1))+1 by omega]; simpa using a, b⟩
    · rw [ite_eq_right zero] at k
      rw [List.map_cons, List.filter_cons, ite_eq_right zero] at h
      cases t with
      | zero => simp at k
      | succ t => exact ih h (n := n) (t := t) (by simpa using k) (by simpa using e)

theorem tables_customs {parts : List WasmLink.Tables.Part} {customs : Array Custom} {m : Module} (h : Tables.tables parts customs = .ok m) : m.customs = customs := by
  unfold Tables.tables at h
  iterate 16 obtain ⟨_, _, h⟩ := bind_ok.1 h
  cases h; rfl

theorem layout_customs {b : ByteArray} {m : Module} {ss : Array Section} (h : readLayout b = .ok (m, ss)) {t i : Nat} {s : Section}
    (at_ : (number m ss).customs[t]? = some (some i)) (there : ss[t]? = some s) : ∃ c, m.customs[i]? = some c ∧ customSection.get s.contents = .ok c := by
  obtain ⟨parts, frames_, same, _⟩ := layout_frames h
  have dec := (readLayout_ok h).1
  unfold decode at dec
  obtain ⟨_, _, dec⟩ := bind_ok.1 dec
  obtain ⟨parts', read, dec⟩ := bind_ok.1 dec
  cases frames_.symm.trans read
  obtain ⟨customs, each_, dec⟩ := bind_ok.1 dec
  have all := tables_customs dec
  rw [← same] at each_
  obtain ⟨c, a, e⟩ := customs_at each_ (n := 0) (t := t) (i := i) (by rw [← number_customs m, Array.getElem?_toList]; exact at_) (by simpa using there)
  exact ⟨c, by rw [all]; simpa using a, e⟩

theorem lone_id {parts : List WasmLink.Tables.Part} {n : UInt8} (known : n ≠ 0) (nodup : ((parts.filter (·.1 != 0)).map (·.1)).Nodup) :
    ∀ {a b : Nat} {x y : WasmLink.Tables.Part}, parts[a]? = some x → parts[b]? = some y → x.1 = n → y.1 = n → a = b := by
  induction parts with
  | nil => intro a b x y h; simp at h
  | cons p parts ih =>
    have tail : ((parts.filter (·.1 != 0)).map (·.1)).Nodup := by
      by_cases z : (p.1 != 0) = true
      · rw [List.filter_cons, ite_eq_left z, List.map_cons, List.nodup_cons] at nodup; exact nodup.2
      · rwa [List.filter_cons, ite_eq_right z] at nodup
    have head {c : Nat} {z : WasmLink.Tables.Part} (at_ : parts[c]? = some z) (e : z.1 = n) (e' : p.1 = n) : False := by
      rw [List.filter_cons, ite_eq_left (by simpa [e'] using known), List.map_cons, List.nodup_cons] at nodup
      exact nodup.1 (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨List.mem_of_getElem? at_, by simpa [e] using known⟩, e.trans e'.symm⟩)
    intro a b x y h k hx hy
    cases a with
    | zero =>
      simp at h; subst h
      cases b with
      | zero => rfl
      | succ b => exact (head (by simpa using k) hy hx).elim
    | succ a =>
      cases b with
      | zero => simp at k; subst k; exact (head (by simpa using h) hx hy).elim
      | succ b => rw [ih tail (a := a) (b := b) (by simpa using h) (by simpa using k) hx hy]

theorem single_of {b : ByteArray} {m : Module} {ss : Array Section} (h : readLayout b = .ok (m, ss)) : Single (number m ss) := by
  obtain ⟨parts, _, same, sub⟩ := layout_frames h
  have nodup : ((parts.toList.filter (·.1 != 0)).map (·.1)).Nodup := sub.nodup (by decide)
  have one (n : UInt8) (known : n ≠ 0) (a b : Nat) (x : isId ss n a = true) (y : isId ss n b = true) : a = b := by
    unfold isId at x y
    obtain ⟨s, ha, ea⟩ := (Option.any_eq_true _ _).1 x
    obtain ⟨s', hb, eb⟩ := (Option.any_eq_true _ _).1 y
    have at_ {c : Nat} {s : Section} (h : ss[c]? = some s) : parts.toList[c]? = some (s.id, s.contents) := by
      rw [← same, List.getElem?_map, Array.getElem?_toList, h]; rfl
    exact lone_id known nodup (at_ ha) (at_ hb) (by simpa using ea) (by simpa using eb)
  have customs {a i : Nat} (h : (number m ss).customs[a]? = some (some i)) : (counted 0 ss.toList)[a]? = some (some i) := by
    rw [← number_customs m, Array.getElem?_toList]; exact h
  refine ⟨one 10 (by decide), one 11 (by decide), fun a b i x y => counted_once (customs x) (customs y), fun a i x => ?_⟩
  obtain ⟨-, s, at_, zero⟩ := counted_at (customs x)
  have at_ : ss[a]? = some s := by simpa using at_
  change isId ss 10 a = false ∧ isId ss 11 a = false
  simp [isId, at_, zero]

#print axioms layout_frames
#print axioms single_of
#print axioms layout_customs
end WasmLink.Parse
