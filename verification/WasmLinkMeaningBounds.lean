import WasmLinkMeaningMemory

/-! Decide `Link.Bounds`: what `__start_` and `__stop_` bound. -/
namespace WasmLink.Meaning
open CoreLink

theorem require_iff {p : Prop} {_ : Decidable p} {reason u} (h : require (decide p) reason = .ok u) : p := by
  simpa using require_ok.mp h

theorem mem_place {im : Image} {t n} (h : im.at t = some n) : (t, n) ∈ im.place.toList :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h

def Link.checkWalk (l : Link) (im : Image) : Nat → List (Nat × Nat) → Nat → Result Unit
  | a, [], b => require (a = b) s!"ends at {a} instead of {b}"
  | a, (f, s) :: rest, b => do
    let (info, bytes, _) ← must (l.segment? f s) "missing segment"
    let n ← must (im.at (.data f s 0)) s!"segment {s} of file {f} has no address"
    require (n = (a+2^info.align-1)/2^info.align*2^info.align) s!"a gap at {n} after {a}"
    l.checkWalk im (n+bytes.size) rest b

theorem Link.checkWalk_sound {l : Link} {im a segments b}
    (h : l.checkWalk im a segments b = .ok ()) : Walk l im a segments b := by
  induction segments generalizing a with
  | nil =>
    have : a = b := require_iff h
    exact this ▸ .done
  | cons p rest ih =>
    obtain ⟨f, s⟩ := p
    obtain ⟨⟨info, bytes, fixups⟩, hs, h⟩ := bind_ok.mp h
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    obtain ⟨_, ha, h⟩ := bind_ok.mp h
    exact .next (must_ok hs) (must_ok hn) (require_iff ha) (ih h)

/-- Where the strings of a segment start, and how long they are. -/
def stringsOf (bytes : ByteArray) : List (Nat × Nat) :=
  ((List.range bytes.size).filter fun q => pieceStart true bytes q = q).map fun q => (q, pieceSize true bytes q)

theorem of_strings {bytes : ByteArray} {q size : Nat} (h : (q, size) ∈ stringsOf bytes) :
    q < bytes.size ∧ pieceStart true bytes q = q ∧ size = pieceSize true bytes q := by
  obtain ⟨_, mem, e⟩ := List.mem_map.mp h
  cases e
  obtain ⟨lt, start⟩ := List.mem_filter.mp mem
  exact ⟨List.mem_range.mp lt, by simpa using start, rfl⟩

/-- Whether memory has these bytes of a segment at `n`. -/
def sameBytes (memory bytes : ByteArray) (n q size : Nat) : Bool := (List.range size).all fun i => readByte memory (n+i) == bytes.get! (q+i)

/-- All places of a string between `a` and `b`. -/
def finds (memory bytes : ByteArray) (a b : Nat) (s : Nat × Nat) : List Nat :=
  ((List.range (b-a)).map (a+·)).filter fun n => n+s.2 ≤ b && sameBytes memory bytes n s.1 s.2

/-- What of a segment is between `a` and `b`, as starts and sizes. -/
def Link.found (l : Link) (memory : ByteArray) (im : Image) (a b : Nat) (p : Nat × Nat) : List (Nat × Nat) :=
  match l.segment? p.1 p.2 with
  | some (info, bytes, _) =>
    if Segment.strings info then (stringsOf bytes).flatMap fun s => (finds memory bytes a b s).map fun n => (n, s.2)
    else match im.at (.data p.1 p.2 0) with
      | some n => if a ≤ n ∧ n+bytes.size ≤ b then [(n, bytes.size)] else []
      | none => []
  | none => []

theorem sameBytes_sound {m : Module} {bytes n q size} (room : n+size ≤ memorySize m) (h : sameBytes (startMemory m) bytes n q size = true) :
    ∀ i < size, byteAt m (n+i) = bytes.get! (q+i) := by
  intro i lt
  have := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  rw [← startMemory_read (by omega)]
  simpa using this

theorem finds_sound {m : Module} {bytes a b s n} (room : b ≤ memorySize m) (h : n ∈ finds (startMemory m) bytes a b s) :
    a ≤ n ∧ n+s.2 ≤ b ∧ ∀ i < s.2, byteAt m (n+i) = bytes.get! (s.1+i) := by
  obtain ⟨mem, h⟩ := List.mem_filter.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Nat.le_add_right .., h.1, sameBytes_sound (Nat.le_trans h.1 room) h.2⟩

theorem Link.found_sound {l : Link} {m : Module} {im a b p n size} (room : b ≤ memorySize m) (h : (n, size) ∈ l.found (startMemory m) im a b p) :
    a ≤ n ∧ n+size ≤ b ∧ l.Holds m im p n size := by
  unfold Link.found at h
  split at h
  · next info bytes fixups seg =>
    split at h
    · next strings =>
      obtain ⟨⟨q, size'⟩, mem, h⟩ := List.mem_flatMap.mp h
      obtain ⟨n', at_, e⟩ := List.mem_map.mp h
      cases e
      obtain ⟨lt, start⟩ := of_strings mem
      obtain ⟨lo, hi, same⟩ := finds_sound room at_
      refine ⟨lo, hi, info, bytes, fixups, seg, ?_⟩
      rw [ite_eq_left strings]
      exact ⟨q, lt, start.1, start.2, same⟩
    · next strings =>
      split at h
      · next n' at_ =>
        split at h
        · next inside =>
          cases List.mem_singleton.mp h
          refine ⟨inside.1, inside.2, info, bytes, fixups, seg, ?_⟩
          rw [ite_eq_right strings]
          exact ⟨at_, rfl⟩
        · cases h
      · cases h
  · cases h

def Link.checkEncloses (l : Link) (out : Module) (memory : ByteArray) (im : Image) (segments : List (Nat × Nat)) (a b : Nat) : Result Unit := do
  require (a ≤ b) "it ends before it starts"
  require (b ≤ memorySize out) "outside memory"
  require (im.place.toList.all fun (t, n) => match t with
    | .data f s _ => !segments.contains (f, s) || (l.span? t n).all fun x => a ≤ n && n+x.size ≤ b
    | _ => true) "a string outside"
  require (segments.all fun p => (l.segment? p.1 p.2).all fun (info, bytes, _) =>
    !Segment.strings info || (stringsOf bytes).all fun s => !(finds memory bytes a b s).isEmpty) "a string is missing"
  let found := segments.flatMap (l.found memory im a b)
  require ((List.range (b-a)).all fun i => readByte memory (a+i) == 0 || found.any fun (n, size) => n ≤ a+i && a+i < n+size)
    "something else lies in it"

theorem Link.checkEncloses_sound {l : Link} {m im segments a b} (h : l.checkEncloses m (startMemory m) im segments a b = .ok ()) :
    l.Encloses m im segments a b := by
  obtain ⟨_, order, h⟩ := bind_ok.mp h
  obtain ⟨_, room, h⟩ := bind_ok.mp h
  obtain ⟨_, within, h⟩ := bind_ok.mp h
  obtain ⟨_, strings, h⟩ := bind_ok.mp h
  have room := require_iff room
  refine ⟨require_iff order, fun p hp q n x at_ span => ?_, fun p hp info bytes fixups seg is q lt start => ?_, fun x lo hi ne => ?_⟩
  · have := List.all_eq_true.mp (require_ok.mp within) _ (mem_place at_)
    simp only [Prod.eta, List.contains_eq_mem, hp, decide_true, Bool.not_true, span, Option.all_some, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at this
    exact this
  · have := List.all_eq_true.mp (require_ok.mp strings) p hp
    simp only [seg, Option.all_some, is, Bool.not_true, Bool.false_or] at this
    have := List.all_eq_true.mp this (q, pieceSize true bytes q)
      (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_range.mpr lt, by simpa using start⟩, rfl⟩)
    cases found : finds (startMemory m) bytes a b (q, pieceSize true bytes q) with
    | nil => simp [found] at this
    | cons n rest => exact ⟨n, finds_sound room (by rw [found]; exact List.mem_cons_self)⟩
  · have := List.all_eq_true.mp (require_ok.mp h) (x-a) (List.mem_range.mpr (by omega))
    rw [show a+(x-a) = x by omega, startMemory_read (by omega)] at this
    simp only [Bool.or_eq_true, beq_iff_eq, ne, false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨n, size⟩, mem, le, lt⟩ := this
    obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨lo', hi', holds⟩ := Link.found_sound room mem
    exact ⟨p, hp, n, size, lo', le, lt, hi', holds⟩

def Link.checkBounds (l : Link) (out : Module) (memory : ByteArray) (im : Image) (name : String) (a b : Nat) : Result Unit := do
  require ((l.section_ name).all fun p => !l.retains im.live p || im.places p) s!"a segment of {name} is missing"
  let placed := (l.section_ name).filter im.places
  if placed.any l.hasStrings then l.checkEncloses out memory im placed a b else l.checkWalk im a placed b

theorem Link.checkBounds_sound {l : Link} {m im name a b}
    (h : l.checkBounds m (startMemory m) im name a b = .ok ()) : l.Bounds m im name a b := by
  obtain ⟨_, hr, h⟩ := bind_ok.mp h
  refine ⟨fun p hp hk => ?_, ?_⟩
  · have := List.all_eq_true.mp (require_ok.mp hr) p hp
    simpa [hk] using this
  · dsimp only at h
    split at h
    · next is => rw [ite_eq_left is]; exact Link.checkEncloses_sound h
    · next is => rw [ite_eq_right is]; exact Link.checkWalk_sound h

end WasmLink.Meaning
