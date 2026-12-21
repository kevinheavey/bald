import DynIncrementalPhysical

/-! Version-table comparison normalizes addresses. For relocation-free
exports also recover each symbol's size and initialized bytes from its
own load map, independently of section names and dynamic row order. -/
namespace Relr.Dynamic.Incremental.Exports
open Relr.Elf Relr.Mapping

structure Entry where
  name : NameBytes
  info : Nat
  body : List Nat
  deriving DecidableEq

private def payload (o : Dso) (s : DynSym) (n : Nat) : Option Entry := do
  guard (0 < n && s.shndx < 0xff00)
  let off ← mapRange o.dir.ss o.src.bytes.size s.value n
  return ⟨s.name,s.info,Store.read (bytes o.src.bytes) off n⟩

def entry (o : Dso) (table index : Nat) : Option Entry := do
  let s ← o.raw[index]?
  payload o s (number o.src.bytes (table + index*24 + 16) 8)

def view (o : Dso) : Option (List Entry) := do
  guard (o.rs.isEmpty && o.dir.needed.isEmpty)
  let addr ← o.dir.ts.lookup 6
  let off ← mapRange o.dir.ss o.src.bytes.size addr (o.raw.length*24)
  (publicIndices o.symbols).mapM (entry o off)

def agree (a b : Dso) : Bool :=
  match view a, view b with
  | some xs, some ys => decide (xs.Perm ys)
  | _, _ => false

def Present (o : Dso) (e : Entry) : Prop :=
  ∃ table addr index s, o.dir.ts.lookup 6 = some addr ∧
    mapRange o.dir.ss o.src.bytes.size addr (o.raw.length*24) = some table ∧
    index ∈ publicIndices o.symbols ∧ o.raw[index]? = some s ∧
    e.name = s.name ∧ e.info = s.info ∧
    e.body.length = number o.src.bytes (table+index*24+16) 8 ∧
    ∀ i (h : i < e.body.length),
      loadedByte o.dir.ss (bytes o.src.bytes) (s.value+i) = some e.body[i]

private theorem bound {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => contradiction
  | some a => exact ⟨a,rfl,h⟩

private theorem member {xs : List Nat} {ys : List Entry} {f : Nat → Option Entry}
    (pass : xs.mapM f = some ys) (e : Entry) (m : e ∈ ys) :
    ∃ i ∈ xs, f i = some e := by
  induction xs generalizing ys with
  | nil => cases pass; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at pass
    obtain ⟨a,ha,rest⟩ := bound pass
    obtain ⟨tail,ht,eq⟩ := bound rest
    change some (a :: tail) = some ys at eq
    cases eq
    rcases List.mem_cons.mp m with rfl | rest
    · exact ⟨x,List.mem_cons_self,ha⟩
    obtain ⟨i,mem,ok⟩ := ih ht rest
    exact ⟨i,List.mem_cons_of_mem _ mem,ok⟩

private theorem mappedBody {o : Dso} {addr len off : Nat}
    (span : mapRange o.dir.ss o.src.bytes.size addr len = some off) :
    let body := Store.read (bytes o.src.bytes) off len
    body.length = len ∧ ∀ i (h : i < body.length),
      loadedByte o.dir.ss (bytes o.src.bytes) (addr+i) = some body[i] := by
  refine ⟨Store.read_length ..,?_⟩
  intro i h
  rw [Store.read_at]
  exact (loaded_range (header_sound o.directoryRead).loads span _ i (by simpa using h)).2

private theorem contents {o : Dso} {s : DynSym} {n : Nat} {e : Entry}
    (ok : payload o s n = some e) :
    e.name = s.name ∧ e.info = s.info ∧ e.body.length = n ∧
    ∀ i (h : i < e.body.length),
      loadedByte o.dir.ss (bytes o.src.bytes) (s.value+i) = some e.body[i] := by
  obtain ⟨_,_,next⟩ := bound ok
  obtain ⟨off,span,eq⟩ := bound next
  simp only [Option.pure_def,Option.some.injEq] at eq
  subst e
  exact ⟨rfl,rfl,mappedBody (o := o) span⟩

private theorem row_present {o : Dso} {addr table index : Nat} {e : Entry}
    (tag : o.dir.ts.lookup 6 = some addr)
    (placed : mapRange o.dir.ss o.src.bytes.size addr (o.raw.length*24) = some table)
    (pub : index ∈ publicIndices o.symbols) (found : entry o table index = some e) :
    Present o e := by
  unfold entry at found
  obtain ⟨s,row,next⟩ := bound found
  exact ⟨table,addr,index,s,tag,placed,pub,row,contents next⟩

theorem present {o : Dso} {xs : List Entry} {e : Entry}
    (ok : view o = some xs) (mem : e ∈ xs) : Present o e := by
  unfold view at ok
  obtain ⟨_,_,rest⟩ := bound ok
  obtain ⟨addr,tag,rest⟩ := bound rest
  obtain ⟨table,placed,read⟩ := bound rest
  obtain ⟨index,pub,found⟩ := member read e mem
  exact row_present tag placed pub found

theorem shared {a b : Dso} (ok : agree a b) :
    ∃ xs ys, view a = some xs ∧ view b = some ys ∧ xs.Perm ys ∧
      ∀ e ∈ xs, Present a e ∧ Present b e := by
  unfold agree at ok
  split at ok
  · rename_i xs ys left right
    have perm := of_decide_eq_true ok
    exact ⟨xs,ys,left,right,perm,fun _ m => ⟨present left m,present right (perm.mem_iff.mp m)⟩⟩
  · contradiction

end Relr.Dynamic.Incremental.Exports
