import RelrStoreCore

namespace Relr.Store

@[simp] theorem queue_nil (f : File) : queue f [] = f := rfl

theorem queue_cons (f : File) (a : Write) (as : List Write) :
    queue f (a :: as) = queue (applyWrite f a) as := rfl

theorem queue_append (f : File) (as bs : List Write) :
    queue f (as ++ bs) = queue (queue f as) bs := by simp only [queue, List.foldl_append]

theorem unchanged (f : File) (a : Write) (p : Nat)
    (h : p < a.offset ∨ a.offset + a.bytes.length ≤ p) : applyWrite f a p = f p := by
  unfold applyWrite
  split
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  · rfl

theorem changed (f : File) (a : Write) (p : Nat)
    (h : a.offset ≤ p ∧ p < a.offset + a.bytes.length) :
    applyWrite f a p = a.bytes[p - a.offset]'(by omega) := by
  rw [applyWrite, ite_eq_left h.1, List.getElem?_eq_getElem (by omega)]
  rfl

@[simp] theorem read_length (f : File) (o n : Nat) : (read f o n).length = n := by
  simp [read]

theorem read_at (f : File) (o n i : Nat) (h : i < (read f o n).length) :
    (read f o n)[i] = f (o + i) := by
  simp [read]

@[simp] theorem read_write (f : File) (a : Write) :
    read (applyWrite f a) a.offset a.bytes.length = a.bytes := by
  apply List.ext_getElem (read_length _ _ _)
  intro i hi hj
  rw [read_at, changed _ _ _ (by omega)]
  congr 1 <;> omega

theorem read_disjoint (f : File) (a : Write) (o n : Nat)
    (h : a.offset + a.bytes.length ≤ o ∨ o + n ≤ a.offset) :
    read (applyWrite f a) o n = read f o n := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [read_at, read_at]
  rw [read_length] at hi
  exact unchanged _ _ _ (by omega)

def stop (a : Write) := a.offset + a.bytes.length

/-- Writes::put discards zero-length writes, even at a file offset
beyond the output. They have no effect on the serial specification. -/
def putAll (ws : List Write) := ws.filter (fun a => !a.bytes.isEmpty)

theorem putAll_queue (f : File) (ws : List Write) : queue f (putAll ws) = queue f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons a as ih =>
    by_cases nil : a.bytes = []
    · have same : applyWrite f a = f := by
        funext p
        exact unchanged f a p (by rw [nil, List.length_nil]; omega)
      have skip : putAll (a :: as) = putAll as := by simp [putAll, nil]
      rw [skip, queue_cons, same, ih]
    · have keep : putAll (a :: as) = a :: putAll as := by simp [putAll, nil]
      rw [keep, queue_cons, queue_cons, ih]

theorem read_frame (f : File) (as : List Write) (o n : Nat)
    (h : ∀ a ∈ as, a.offset + a.bytes.length ≤ o ∨ o + n ≤ a.offset) :
    read (queue f as) o n = read f o n := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    rw [queue_cons, ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact read_disjoint f a o n (h a (by simp))

end Relr.Store
