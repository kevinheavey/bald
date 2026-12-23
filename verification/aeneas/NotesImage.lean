import CacheImage

/-! The notes of a cache: every file that a link read, the paths where it found nothing, and its direct inputs.
`NotesHold d n` says that the bytes `d` store the notes `n`. At most one `n` fits, so the reader's answer is about
these bytes only. -/
open Aeneas Aeneas.Std
namespace NotesImage
open CacheImage

/-- A file as a link read it. -/
structure Note where
  path : Bytes
  stamp : Nat
  size : Nat
  mtime : Nat
  hash : Nat

structure Notes where
  files : List Note
  misses : List Bytes
  inputs : List Bytes

/-- The next multiple of eight. -/
def up (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The length of a record with `head` bytes before the path, up to the next record. -/
def next (head a : Nat) (p : Bytes) : Nat := up (a + head + p.length)

/-- A record at `a`: the length of the path, other fields, then the path. -/
structure PathAt (head : Nat) (d : Bytes) (a : Nat) (p : Bytes) : Prop where
  count : num d a 4 = p.length
  path : part d (a + head) p.length = p
  room : next head a p ≤ d.length

structure NoteAt (d : Bytes) (a : Nat) (n : Note) : Prop where
  path : PathAt 32 d a n.path
  stamp : num d (a + 4) 4 = n.stamp
  size : num d (a + 8) 8 = n.size
  mtime : num d (a + 16) 8 = n.mtime
  hash : num d (a + 24) 8 = n.hash

def Files (d : Bytes) : Nat → List Note → Nat → Prop
  | a, [], e => a = e
  | a, n :: ns, e => NoteAt d a n ∧ Files d (next 32 a n.path) ns e

def Paths (d : Bytes) : Nat → List Bytes → Nat → Prop
  | a, [], e => a = e
  | a, p :: ps, e => PathAt 8 d a p ∧ Paths d (next 8 a p) ps e

structure NotesHold (d : Bytes) (n : Notes) : Prop where
  long : 16 ≤ d.length
  files : num d 0 4 = n.files.length
  misses : num d 4 4 = n.misses.length
  inputs : num d 8 4 = n.inputs.length
  rows : ∃ b c, Files d 16 n.files b ∧ Paths d b n.misses c ∧ Paths d c n.inputs d.length

theorem up_le (n : Nat) : n ≤ up n := by unfold up; omega
theorem next_le (head a : Nat) (p : Bytes) : a + head + p.length ≤ next head a p := up_le _

theorem path_unique {head : Nat} {d : Bytes} {a : Nat} {p q : Bytes} (x : PathAt head d a p) (y : PathAt head d a q) : p = q := by
  have len : p.length = q.length := x.count.symm.trans y.count
  rw [← x.path,← y.path,len]

theorem note_unique {d : Bytes} {a : Nat} {n m : Note} (x : NoteAt d a n) (y : NoteAt d a m) : n = m := by
  obtain ⟨p,s,z,t,h⟩ := x; obtain ⟨p',s',z',t',h'⟩ := y
  have := path_unique p p'
  cases n; cases m; simp only at *; subst_vars; rfl

theorem files_unique {d : Bytes} : ∀ {ns ms : List Note} {a b c : Nat}, ns.length = ms.length → Files d a ns b → Files d a ms c → ns = ms ∧ b = c
  | [], [], _, _, _, _, x, y => ⟨rfl,x.symm.trans y⟩
  | [], _ :: _, _, _, _, l, _, _ => by simp at l
  | _ :: _, [], _, _, _, l, _, _ => by simp at l
  | n :: ns, m :: ms, a, b, c, l, x, y => by
    obtain rfl := note_unique x.1 y.1
    obtain ⟨rfl,e⟩ := files_unique (by simpa using l) x.2 y.2
    exact ⟨rfl,e⟩

theorem paths_unique {d : Bytes} : ∀ {ps qs : List Bytes} {a b c : Nat}, ps.length = qs.length → Paths d a ps b → Paths d a qs c → ps = qs ∧ b = c
  | [], [], _, _, _, _, x, y => ⟨rfl,x.symm.trans y⟩
  | [], _ :: _, _, _, _, l, _, _ => by simp at l
  | _ :: _, [], _, _, _, l, _, _ => by simp at l
  | p :: ps, q :: qs, a, b, c, l, x, y => by
    obtain rfl := path_unique x.1 y.1
    obtain ⟨rfl,e⟩ := paths_unique (by simpa using l) x.2 y.2
    exact ⟨rfl,e⟩

/-- **The bytes store one manifest.** -/
theorem notes_unique {d : Bytes} {n m : Notes} (x : NotesHold d n) (y : NotesHold d m) : n = m := by
  obtain ⟨_,_,f,g,_⟩ := x.rows
  obtain ⟨_,_,f',g',_⟩ := y.rows
  obtain ⟨e1,rfl⟩ := files_unique (x.files.symm.trans y.files) f f'
  obtain ⟨e2,rfl⟩ := paths_unique (x.misses.symm.trans y.misses) g g'
  have e3 := (paths_unique (x.inputs.symm.trans y.inputs) (by assumption) (by assumption)).1
  cases n; cases m; simp only at e1 e2 e3; rw [e1,e2,e3]

/-! ### Room -/

theorem files_room {d : Bytes} : ∀ {ns : List Note} {a b : Nat}, Files d a ns b → a + ns.length * 32 ≤ b
  | [], _, _, h => by simp only [Files] at h; simp [h]
  | n :: ns, a, b, h => by
    have := files_room h.2
    have := next_le 32 a n.path
    simp only [List.length_cons]; omega
theorem paths_room {d : Bytes} : ∀ {ps : List Bytes} {a b : Nat}, Paths d a ps b → a + ps.length * 8 ≤ b
  | [], _, _, h => by simp only [Paths] at h; simp [h]
  | p :: ps, a, b, h => by
    have := paths_room h.2
    have := next_le 8 a p
    simp only [List.length_cons]; omega

#print axioms notes_unique
end NotesImage
