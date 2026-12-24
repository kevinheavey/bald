import DynTlsElf

/-! The contents of a thread-local variable in two processes that each made changes of their own. Only the
writes of the thread itself to this module have to agree, by their place in its block. -/
namespace LinkHistoryTls
open Relr.Dynamic.Tls Relr.Store

def relative (x : Block) (cs : List Change) : List Write :=
  (cs.filter fun c => c.owner.key == x.key).map fun c => ⟨c.offset,c.data⟩

private def shift (base : Nat) (w : Write) : Write := ⟨base+w.offset,w.bytes⟩

private theorem owner {bs : List Block} {x y : Block} (ok : layout bs)
    (one : x ∈ bs) (two : y ∈ bs) (same : x.key = y.key) : x = y := by
  have h := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  clear ok
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp one with rfl | hx <;>
      rcases List.mem_cons.mp two with rfl | hy
    · rfl
    · exact (miss (List.mem_map.mpr ⟨y,hy,same.symm⟩)).elim
    · exact (miss (List.mem_map.mpr ⟨x,hx,same⟩)).elim
    · exact ih hx hy nd

variable {xs ys : List Block} {x y : Block} {i : Nat}

private theorem equal_at {f g : File} {p q n m : Nat}
    (eq : read f p n = read g q m) (lt : i < n) : f (p+i) = g (q+i) := by
  have l : i < (read f p n).length := by simpa using lt
  have r : i < (read g q m).length := by rwa [← eq]
  have a := congrArg (fun xs => xs[i]?) eq
  simpa only [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,read_at,Option.some.injEq] using a

def memory (f : File) (xs : List Block) (cs : List Change) :=
  queue (initialMemory f xs) (cs.map Change.write)

private theorem read_one (f : File) (cs : List Change) (ok : layout xs) (mem : x ∈ xs)
    (valid : ∀ c ∈ cs, admitted xs c) (lt : i < x.init.length) :
    memory f xs cs (x.base+i) =
      queue (initialMemory f xs) ((relative x cs).map (shift x.base)) (x.base+i) := by
  have h := isolation ok mem (initialMemory f xs) cs valid
  have same : (relative x cs).map (shift x.base) =
      (cs.filter fun c => c.owner.key == x.key).map Change.write := by
    rw [relative,List.map_map]
    apply List.map_congr_left
    intro c hc
    obtain ⟨m,eq⟩ := List.mem_filter.mp hc
    have id := owner ok (valid _ m).1 mem (eq_of_beq eq)
    simp only [Function.comp_apply,shift,Change.write,id]
  rw [same]
  exact equal_at h lt

private theorem replay_at (p q i : Nat) (ws : List Write) (f g : File)
    (same : f (p+i) = g (q+i)) :
    queue f (ws.map (shift p)) (p+i) = queue g (ws.map (shift q)) (q+i) := by
  induction ws generalizing f g with
  | nil => exact same
  | cons w ws ih =>
    apply ih
    simp only [applyWrite,shift,Nat.add_le_add_iff_left,Nat.add_sub_add_left,same]

theorem memory_eq (f g : File) (us vs : List Change)
    (left : layout xs) (right : layout ys) (a : x ∈ xs) (b : y ∈ ys)
    (l : ∀ c ∈ us, admitted xs c) (r : ∀ c ∈ vs, admitted ys c)
    (same : x.init = y.init) (changes : relative x us = relative y vs) (lt : i < x.init.length) :
    memory f xs us (x.base+i) = memory g ys vs (y.base+i) := by
  have lt' : i < y.init.length := same ▸ lt
  rw [read_one f us left a l lt,read_one g vs right b r lt',changes]
  apply replay_at
  have h := (initialized left a f).trans (same.trans (initialized right b g).symm)
  exact equal_at h lt

end LinkHistoryTls
