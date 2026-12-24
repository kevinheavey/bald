import SystemLinkCompare
import SystemLinkMemoryProofs
import DynPltX86

/-! What memory holds at the places that an unwinder or a C++ runtime reads, in any file that
compares equal to a plan: bytes that never change, distances from a field, and pointers. Each
condition can be checked in the file. The theorems say what it means in memory, at any load
address and after any sequence of first calls. -/
namespace SystemLink
open Std Relr Relr.Elf Relr.Store Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Call)

/-- A place in an input section: the atom and an offset. -/
abbrev InputPlace := Nat × Nat

/-- The relocation at an offset, which most sections list in order. -/
def Image.relocAt (x : Image) (i off : Nat) : Option Reloc :=
  let rs := x.plan.atoms[i]!.data.relocs
  let near := rs[Compare.bisect (fun n => off ≤ rs[n]!.offset) rs.size 0 rs.size]?
  (near.filter (·.offset == off)).or (rs.find? (·.offset == off))

theorem relocAt_mem {x : Image} {i off : Nat} {r : Reloc} (h : x.relocAt i off = some r) :
    r ∈ x.plan.atoms[i]!.data.relocs ∧ r.offset = off := by
  unfold Image.relocAt at h
  simp only [Option.or_eq_some_iff,Option.filter_eq_some_iff,beq_iff_eq] at h
  rcases h with ⟨h,eq⟩ | ⟨_,h⟩
  · exact ⟨Array.mem_of_getElem? h,eq⟩
  · exact ⟨Array.mem_of_find?_eq_some h,by simpa using Array.find?_some h⟩

/-- The symbol whose address a pointer of the inputs holds, and the addend. -/
def Image.refers (x : Image) (s : InputPlace) : Option (Key × Int) := do
  let r ← x.relocAt s.1 s.2
  guard (r.code == 1)
  return (x.plan.link.key x.plan.atoms[s.1]!.file r.symbol,r.addend)

/-- The atom of each input section, by file and index. -/
structure Atoms (x : Image) where
  map : HashMap (Nat × Nat) Nat

namespace Atoms
variable {x : Image} (m : Atoms x)

def of (x : Image) : Atoms x := ⟨x.plan.atoms.zipIdx.foldl (fun m (a,i) => m.insert (a.file,a.data.index) i) {}⟩

/-- The row is checked, so nothing depends on how the map was made. -/
def atom (f n : Nat) : Option Nat :=
  (m.map[(f,n)]?).filter fun i => i < x.plan.atoms.size && x.plan.atoms[i]!.file == f && x.plan.atoms[i]!.data.index == n

/-- Where an input defines a symbol. -/
def find (k : Key) : Option InputPlace :=
  match x.plan.place k with
  | .inside f n off => (m.atom f n).map (·,off)
  | _ => none

/-- The place in the inputs whose distance from it a field holds. -/
def points (s : InputPlace) : Option InputPlace := do
  let r ← x.relocAt s.1 s.2
  let k := x.plan.link.key x.plan.atoms[s.1]!.file r.symbol
  let (i,off) ← m.find k
  guard (r.code == 2 && !x.plan.dynamic k && 0 ≤ (off : Int)+r.addend)
  return (i,((off : Int)+r.addend).toNat)

end Atoms

/-- A file with the places where the comparison has found the input sections. -/
structure Sight {x : Image} (m : Atoms x) (b : ByteArray) where
  view : View
  read : view.Read b
  usual : view.Usual
  /-- The address in the file of each input section. -/
  base : Nat → Option Nat
  /-- What the loader writes, in order. -/
  spans : Array Compare.Span
  same : spans = view.spans b
  /-- The search table of the unwinder. -/
  table : Array Unwind.Row
  sorted : Unwind.sorted table = true

namespace Sight
variable {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b)

def place (p : InputPlace) : Option Nat := (s.base p.1).map (·+p.2)

def home (k : Key) : Option Nat := (m.find k).bind s.place

/-- Memory by address in the file, so that the load address does not matter. -/
def mem (l : View.Loader) (history : List Call) : File := fun p => s.view.memory b l history (l.bias+p)

/-- Neither the loader nor a first call changes these bytes. -/
def Quiet (a n : Nat) : Prop := ∀ w ∈ Compare.beside s.spans a n, w.1+w.2 ≤ a ∨ a+n ≤ w.1

instance (a n) : Decidable (s.Quiet a n) := by unfold Quiet; infer_instance

/-- The file has these bytes at position `p`, and they stay. -/
def Still (a n p : Nat) : Prop := s.view.offset b a n = some p ∧ s.Quiet a n

instance (a n p) : Decidable (s.Still a n p) := by unfold Still; infer_instance

/-- A field holds the distance from itself to an address. -/
def Leads (a target : Nat) : Prop := ∃ p ∈ s.view.offset b a 4, s.Quiet a 4 ∧ fits target a ∧ number b p 4 = disp target a

instance (a target) : Decidable (s.Leads a target) := by unfold Leads fits; infer_instance

/-- A dynamic symbol has the name, library and version of a symbol of the inputs. -/
def Named (row : Nat) (k : Key) : Prop :=
  ∃ y ∈ s.view.symbol b row, y.name = (x.wantedSymbol k).name ∧ y.version = (x.wantedSymbol k).version

instance (row k) : Decidable (s.Named row k) := by unfold Named; infer_instance

/-- The loader copies the library's variable to this address. -/
def Copied (k : Key) (t : Nat) : Prop := ∃ e ∈ s.view.sites[t]?, s.view.machine.request e.code = some .copy ∧ s.Named e.row k

instance (k t) : Decidable (s.Copied k t) := by unfold Copied; infer_instance

/-- The file itself fixes where the symbol is. -/
def Stands (k : Key) (t : Nat) : Prop :=
  if x.plan.dynamic k = true then s.Copied k t else s.home k = some t

instance (k t) : Decidable (s.Stands k t) := by unfold Stands; infer_instance

/-- After loading, the word at `a` is the address of the symbol plus the addend. Relocations for the GOT have no addend. -/
def Points (a : Nat) (k : Key) (addend : Int) : Prop :=
  match s.view.sites[a]? with
  | some e =>
    (s.view.machine.request e.code = some .pointer ∧ x.plan.dynamic k = true ∧ s.Named e.row k ∧ (e.addend : Int) = addend % 2^64) ∨
    (s.view.machine.request e.code = some .slot ∧ addend = 0 ∧ x.plan.dynamic k = true ∧ s.Named e.row k) ∨
    (s.view.machine.request e.code = some .relative ∧ e.addend < 2^64 ∧ s.Stands k (((e.addend : Int)-addend) % 2^64).toNat)
  | none => x.plan.options.kind.pic = false ∧ ∃ p ∈ s.view.offset b a 8, s.Quiet a 8 ∧
      s.Stands k (((number b p 8 : Int)-addend) % 2^64).toNat

instance (a k addend) : Decidable (s.Points a k addend) := by
  unfold Points
  split <;> infer_instance

/-- The loader and the file agree on the run-time address of each symbol. The first condition is
about the kernel, and the others are the loader's rules for symbols. -/
structure Meets (l : View.Loader) (address : Key → Nat) : Prop where
  fixed : x.plan.options.kind.pic = false → l.bias = 0
  own : ∀ k t, x.plan.dynamic k = false → s.home k = some t → address k = l.bias+t
  found : ∀ k row, x.plan.dynamic k = true → s.Named row k → l.find row = address k
  copied : ∀ k t, x.plan.dynamic k = true → s.Copied k t → address k = l.bias+t

variable {s} {l : View.Loader} {address : Key → Nat} {history : List Call}

theorem Quiet.away {a n : Nat} (h : s.Quiet a n) : ∀ w ∈ s.view.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1 :=
  s.read.beside (by rw [← s.same]; exact h)

theorem Still.byte {a n p i : Nat} (h : s.Still a n p) (lt : i < n) : s.mem l history (a+i) = bytes b (p+i) := by
  unfold mem
  rw [← Nat.add_assoc]
  exact View.memory_loads s.usual s.read.layout history a n p i h.1 lt fun w hw => by have := h.2.away w hw; omega

theorem Still.part {a n p i k : Nat} (h : s.Still a n p) (fit : i+k ≤ n) :
    Store.read (s.mem l history) (a+i) k = Store.read (bytes b) (p+i) k := by
  unfold Store.read
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  rw [Nat.add_assoc,Nat.add_assoc]
  exact h.byte (by omega)

theorem Still.word {a n p i k : Nat} (h : s.Still a n p) (fit : i+k ≤ n) :
    peek k (s.mem l history) (a+i) = number b (p+i) k := congrArg value (h.part fit)

theorem Leads.loaded {a t : Nat} (h : s.Leads a t) :
    rip (l.bias+a) (peek 4 (s.mem l history) a) = l.bias+t := by
  obtain ⟨p,at_,quiet,fit,eq⟩ := h
  have : peek 4 (s.mem l history) a = number b p 4 := Still.word (i := 0) ⟨at_,quiet⟩ (Nat.le_refl _)
  rw [this,eq]
  exact displacement fit _

theorem Stands.found (h : s.Stands k t) (ok : s.Meets l address) : address k = l.bias+t := by
  unfold Stands at h
  split at h
  next d => exact ok.copied k t d h
  next d => exact ok.own k t (by simpa using d) h

/-- Two relocations of whole words are not at one place. -/
private theorem ready {a : Nat} {e : Entry} (hit : s.view.sites[a]? = some e) (jump : s.view.machine.request e.code ≠ some .jump)
    (wide : s.view.written b e = 8) : View.Ready s.view l history a := by
  intro d hd eq late
  exfalso
  obtain ⟨he,same⟩ := s.read.listed hit
  have size : s.view.written b d = 8 := by simp [View.written,late,Machine.written,View.written_eight s.usual]
  have apart := s.read.apart
  unfold View.writes at apart
  have apart := (List.pairwise_append.mp apart).1
  obtain ⟨i,hi,di⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp he
  have pairs := List.pairwise_iff_getElem.mp apart
  simp only [List.length_map,List.getElem_map] at pairs
  rcases Nat.lt_trichotomy i j with lt | same' | lt
  · have := pairs i j hi hj lt
    simp only [di,ej,size,wide] at this
    omega
  · subst same'
    rw [di] at ej
    exact jump (ej ▸ late)
  · have := pairs j i hj hi lt
    simp only [di,ej,size,wide] at this
    omega

theorem Points.loaded {a : Nat} {k : Key} {addend : Int} (h : s.Points a k addend) (ok : s.Meets l address) :
    (peek 8 (s.mem l history) a : Int) = (address k+addend) % 2^64 := by
  have shift : peek 8 (s.mem l history) a = peek 8 (s.view.memory b l history) (l.bias+a) := by
    simp only [peek,Store.read,mem,Nat.add_assoc]
  unfold Points at h
  split at h
  next e hit =>
    obtain ⟨mem,eq⟩ := s.read.listed hit
    have eight := View.written_eight s.usual
    rcases h with ⟨kind,dynamic,named,add⟩ | ⟨kind,rfl,dynamic,named⟩ | ⟨kind,small,stands⟩
    · have word : s.view.word b a = some (.found e.row e.addend) := by simp [View.word,hit,kind]
      have value := View.relocated_word (l := l) s.usual s.read.apart mem (eq ▸ word) (eq ▸ hit) history
        (eq ▸ ready hit (by simp [kind]) (by simp [View.written,kind,Machine.written,eight]))
      rw [shift,← eq,value,View.Word.eval,ok.found k _ dynamic named]
      omega
    · have word : s.view.word b a = some (.found e.row 0) := by simp [View.word,hit,kind]
      have value := View.relocated_word (l := l) s.usual s.read.apart mem (eq ▸ word) (eq ▸ hit) history
        (eq ▸ ready hit (by simp [kind]) (by simp [View.written,kind,Machine.written,eight]))
      rw [shift,← eq,value,View.Word.eval,ok.found k _ dynamic named]
      omega
    · have word : s.view.word b a = some (.moved e.addend) := by simp [View.word,hit,kind]
      have value := View.relocated_word (l := l) s.usual s.read.apart mem (eq ▸ word) (eq ▸ hit) history
        (eq ▸ ready hit (by simp [kind]) (by simp [View.written,kind,Machine.written,eight]))
      rw [shift,← eq,value,View.Word.eval,stands.found ok]
      omega
  next none_ =>
    obtain ⟨still,p,at_,quiet,stands⟩ := h
    have : peek 8 (s.mem l history) a = number b p 8 := Still.word (i := 0) ⟨at_,quiet⟩ (Nat.le_refl _)
    have small := View.number_small b p 8
    rw [this,stands.found ok,ok.fixed still]
    omega

/-- Two words that stand for one symbol hold the same address, such as the type that a function throws and the one
that a handler catches. -/
theorem Points.agree {a c : Nat} {k : Key} {addend : Int} (h : s.Points a k addend) (h' : s.Points c k addend) (ok : s.Meets l address) :
    peek 8 (s.mem l history) a = peek 8 (s.mem l history) c := by
  have := h.loaded (history := history) ok
  have := h'.loaded (history := history) ok
  omega

end Sight
end SystemLink
