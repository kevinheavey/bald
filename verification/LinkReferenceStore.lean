import RelrByteStore

/-! A sparse ELF directory. Each entry describes one integer in the
file. Check the physical encoding by reading the number back, with
no comparison to a second run of the serializer. -/
namespace LinkReference
open Relr Relr.Elf Relr.Store

structure Cell where
  pos : Nat
  width : Nat
  val : Nat
  deriving DecidableEq, Repr

namespace Cell

def stop (c : Cell) := c.pos + c.width
def write (c : Cell) := FileHistory.word c.width false c.pos c.val

def fits (c : Cell) : Prop := c.val < 256 ^ c.width
instance (c : Cell) : Decidable c.fits := by unfold fits; infer_instance

def follows (c d : Cell) : Prop := c.stop ≤ d.pos
instance (c d : Cell) : Decidable (c.follows d) := by unfold follows; infer_instance

@[simp] theorem length (c : Cell) : c.write.bytes.length = c.width := word_size _ _ false

/-- One linear pass checks widths, order, separation and space. -/
def ready (limit : Nat) : Nat → List Cell → Bool
  | cursor, [] => decide (cursor ≤ limit)
  | cursor, c :: cs => decide (cursor ≤ c.pos ∧ c.fits) && ready limit c.stop cs

def Fits (lo hi : Nat) (cs : List Cell) :=
  lo ≤ hi ∧ (∀ c ∈ cs, lo ≤ c.pos ∧ c.fits ∧ c.stop ≤ hi) ∧ cs.Pairwise follows

theorem ready_iff (lo hi : Nat) (cs : List Cell) :
    ready hi lo cs = true ↔ Fits lo hi cs := by
  induction cs generalizing lo with
  | nil => simp [ready,Fits]
  | cons c cs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq,ih,Fits,List.forall_mem_cons,
      List.pairwise_cons,follows]
    have le : c.pos ≤ c.stop := Nat.le_add_right _ _
    constructor
    · rintro ⟨⟨a,b⟩,h,tail,ordered⟩
      exact ⟨Nat.le_trans a (Nat.le_trans le h),
        ⟨⟨a,b,h⟩,fun d m => ⟨Nat.le_trans (Nat.le_trans a le) (tail d m).1,(tail d m).2⟩⟩,
        (fun d m => (tail d m).1),ordered⟩
    · rintro ⟨_,⟨⟨a,b,h⟩,tail⟩,sep,ordered⟩
      exact ⟨⟨a,b⟩,h,fun d m => ⟨sep d m,(tail d m).2⟩,ordered⟩

def Holds (file : File) (c : Cell) := value (read file c.pos c.width) = c.val

theorem installed (file : File) {cs : List Cell} (bounds : ∀ c ∈ cs, c.fits)
    (order : cs.Pairwise follows) :
    ∀ c ∈ cs, Holds (queue file (cs.map write)) c := by
  induction cs generalizing file with
  | nil => simp
  | cons c cs ih =>
    rw [List.pairwise_cons] at order
    rw [List.forall_mem_cons] at bounds ⊢
    rw [List.map_cons,queue_cons]
    refine ⟨?_,ih _ bounds.2 order.2⟩
    unfold Holds
    rw [read_frame]
    · exact read_word file c.pos c.width c.val false bounds.1
    intro w hw
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp hw
    exact .inr (order.1 d m)

def zero (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

@[simp] theorem size_zero (n : Nat) : (zero n).size = n := by
  simp [zero,ByteArray.size]

def pack (n : Nat) (cs : List Cell) : Option ByteArray := do
  guard (ready n 0 cs)
  ByteStore.batch (zero n) (cs.map write)

theorem pack_iff (n : Nat) (cs : List Cell) : (∃ b, pack n cs = some b) ↔ Fits 0 n cs := by
  constructor
  · rintro ⟨b,h⟩
    by_cases ok : ready n 0 cs = true
    · exact (ready_iff ..).mp ok
    · simp [pack,guard,ok,failure] at h
  intro ok
  have done : ∃ b, ByteStore.batch (zero n) (cs.map write) = some b := by
    apply ByteStore.batchTotal
    intro w hw
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp hw
    refine ⟨by rw [length,size_zero]; exact (ok.2.1 c m).2.2,?_⟩
    simpa only [write,FileHistory.word,serialize,List.append_nil] using validBytes c.width false [c.val]
  simpa [pack,guard,(ready_iff ..).mpr ok] using done

theorem pack_correct {n : Nat} {cs : List Cell} {b : ByteArray} (ok : pack n cs = some b) :
    b.size = n ∧ ∀ c ∈ cs, number b c.pos c.width = c.val := by
  have h := (pack_iff ..).mp ⟨b,ok⟩
  simp [pack,guard,(ready_iff ..).mpr h] at ok
  obtain ⟨sz,eq⟩ := ByteStore.batchExact _ _ _ ok
  refine ⟨sz.trans (size_zero _),?_⟩
  unfold number
  rw [eq]
  exact installed _ (fun c m => (h.2.1 c m).2.1) h.2.2

end Cell
end LinkReference
