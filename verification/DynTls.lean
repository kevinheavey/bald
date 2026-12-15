import DynDirectory

/-!
x86-64 static TLS. A block is indexed by the live thread pointer and
loader-assigned module ID. Its base is below the thread pointer (variant II).
The descriptor service returns the descriptor's second machine word.
-/
namespace Relr.Dynamic.Tls

open Elf Mapping Store

def template (b : ByteArray) (s : Segment) : List Nat :=
  read (bytes b) s.offset s.filesz ++ List.replicate (s.memsz - s.filesz) 0

theorem template_size {b : ByteArray} {s : Segment} (h : s.filesz ≤ s.memsz) :
    (template b s).length = s.memsz := by
  simp only [template,List.length_append,List.length_replicate,read_length]
  omega

/-- File bytes after p_filesz may contain other program data. Never
copy them into the zero-filled part of a thread's TLS block. -/
theorem template_exact (b : ByteArray) (s : Segment) (i : Nat) (hi : i < s.memsz) :
    (template b s)[i]? = some (if i < s.filesz then bytes b (s.offset+i) else 0) := by
  by_cases h : i < s.filesz
  · have len : i < (read (bytes b) s.offset s.filesz).length := by simpa
    rw [template,List.getElem?_append_left len,List.getElem?_eq_getElem len,read_at,if_pos h]
  · rw [template,List.getElem?_append_right (by simp; omega),read_length,
      List.getElem?_replicate,if_pos (by omega),if_neg h]

structure Block where
  tp : Nat
  id : Nat
  delta : Nat
  init : List Nat
  deriving DecidableEq, Repr

def Block.base (x : Block) := x.tp - x.delta
def Block.key (x : Block) := (x.tp,x.id)
def Block.install (x : Block) : Write := ⟨x.base,x.init⟩

def layout (xs : List Block) : Bool :=
  decide (xs.map Block.key).Nodup &&
  xs.all fun x => decide (0 < x.id ∧ x.id < 2^64 ∧ x.tp < 2^64 ∧
    x.delta ≤ x.tp ∧ x.init.length ≤ x.delta) &&
    xs.all fun y => decide (x.key = y.key ∨ x.base + x.init.length ≤ y.base ∨
      y.base + y.init.length ≤ x.base)

def dtv (xs : List Block) (tp id : Nat) :=
  (xs.find? fun x => x.key == (tp,id)).map Block.base

def dtpmod (x : Block) := x.id % 2^64
def dtpoff (v a : Nat) := (v + a) % 2^64
def tpoff (x : Block) (v a : Nat) := (v + a + 2^64 - x.delta) % 2^64
def desc (resolver : Nat) (x : Block) (v a : Nat) := (resolver,tpoff x v a)

def gd (xs : List Block) (tp id off : Nat) :=
  (dtv xs tp id).map fun p => (p+off) % 2^64

def ie (tp off : Nat) := (tp+off) % 2^64

def runDesc (resolver tp : Nat) (d : Nat × Nat) : Option Nat :=
  if d.1 == resolver then some (ie tp d.2) else none

variable {xs : List Block} {x : Block}

private theorem found (ok : layout xs) (hx : x ∈ xs) : dtv xs x.tp x.id = some x.base := by
  have h := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  clear ok
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [dtv,List.find?_cons,Block.key]
    · have ne : (y.key == (x.tp,x.id)) = false := (beq_eq_false_iff_ne _ _).mpr fun eq =>
        miss (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
      simp only [dtv,List.find?_cons,ne]
      exact ih hx nd

/-- General-dynamic, initial-exec and static TLSDESC agree at every
in-block offset, even if the addend is the bit pattern of a negative
number. The DTV is searched by module ID within the calling thread. -/
theorem addresses (ok : layout xs) (hx : x ∈ xs) (resolver v a : Nat)
    (live : dtpoff v a < x.init.length) :
    gd xs x.tp (dtpmod x) (dtpoff v a) = some (x.base + dtpoff v a) ∧
    ie x.tp (tpoff x v a) = x.base + dtpoff v a ∧
    runDesc resolver x.tp (desc resolver x v a) = some (x.base + dtpoff v a) := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨_,hi,htp,hd,hs⟩ := (ok.2 x hx).1
  have h : layout xs := by
    simpa only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using ok
  have base := found h hx
  have ieEq : ie x.tp (tpoff x v a) = x.base + dtpoff v a := by
    unfold ie tpoff Block.base dtpoff
    unfold dtpoff at live
    omega
  refine ⟨?_,ieEq,by simp [runDesc,desc,ieEq]⟩
  rw [gd,dtpmod,Nat.mod_eq_of_lt hi,base]
  simp only [Option.map]
  rw [Nat.mod_eq_of_lt (by unfold Block.base; omega)]

def initialMemory (m : File) (bs : List Block) := queue m (bs.map Block.install)

theorem initialized (ok : layout xs) (hx : x ∈ xs) (m : File) :
    read (initialMemory m xs) x.base x.init.length = x.init := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hx
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have h : (x.key :: post.map Block.key).Nodup := by
    have nd := ok.1
    rw [List.map_append,List.map_cons] at nd
    exact (List.pairwise_append.mp nd).2.1
  unfold initialMemory
  rw [List.map_append,List.map_cons]
  apply read_last m _ _ x.install
  intro other hy
  obtain ⟨y,inside,rfl⟩ := List.mem_map.mp hy
  have ne : y.key ≠ x.key := fun eq =>
    (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨y,inside,eq⟩)
  exact ((ok.2 y (by simp [inside])).2 x (by simp)).resolve_left ne

structure Change where
  owner : Block
  offset : Nat
  data : List Nat

def Change.write (c : Change) : Write := ⟨c.owner.base+c.offset,c.data⟩
def admitted (bs : List Block) (c : Change) :=
  c.owner ∈ bs ∧ c.offset + c.data.length ≤ c.owner.init.length

/-- All bytes of the chosen block after arbitrary in-bounds writes
are determined solely by writes to that thread and module. -/
theorem isolation (ok : layout xs) (hx : x ∈ xs) (m : File) (writes : List Change)
    (valid : ∀ c ∈ writes, admitted xs c) :
    read (queue m (writes.map Change.write)) x.base x.init.length =
      read (queue m ((writes.filter fun c => c.owner.key == x.key).map Change.write))
        x.base x.init.length := by
  simp only [layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [read_at,read_at,last_byte,last_byte]
  rw [read_length] at hi
  suffices events (x.base+i) (writes.map Change.write) =
      events (x.base+i) ((writes.filter fun c => c.owner.key == x.key).map Change.write) by
    rw [this]
  clear hi'
  unfold events
  induction writes with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,fit⟩ := valid c (by simp)
    have eq := ih (fun d hd => valid d (by simp [hd]))
    by_cases same : c.owner.key = x.key
    · simp only [List.map_cons,List.filter_cons,same,beq_self_eq_true,if_true,List.filterMap_cons,eq]
    · have off : Store.hit (x.base+i) c.write = none := by
        apply (miss _ _).mpr
        have := ((ok.2 c.owner hc).2 x hx).resolve_left same
        simp only [Change.write]
        omega
      simp only [List.map_cons,List.filter_cons,(beq_eq_false_iff_ne _ _).mpr same,
        Bool.false_eq_true,if_false,List.filterMap_cons,off,eq]

end Relr.Dynamic.Tls
