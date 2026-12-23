import LinkReferenceDynamicChainStartupWords

/-! Freestanding PIE startup. glibc visits the breadth-first scope
backwards, descending through still-unvisited DT_NEEDED edges. The
result can differ from picking the next ready object in reverse BFS. -/
namespace LinkReference.Dynamic.Compare.Chain.Startup
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Loaded src files}

structure Record where
  node : Node
  pre : List Nat
  direct : List Nat
  init : List Nat
  deriving DecidableEq

def Record.item (r : Record) : Lifecycle.Item :=
  ⟨r.node,⟨r.pre,r.direct ++ r.init,[]⟩⟩

/-- There is no libc startup stub to run the root's own DT_INIT or
DT_INIT_ARRAY. A raw exit syscall does not run finalizers either. -/
def read (o : Member g) : Except String Record := do
  let d := o.val.dir
  need (!((d.ts.lookup 0x6ffffffb).getD 0).testBit 5) "unsupported DF_1_INITFIRST"
  if o.val.dir.soname = g.main.dir.soname then
    return ⟨o.val.node,← words o 32 33,[],[]⟩
  need ((d.ts.lookup 32).isNone && (d.ts.lookup 33).isNone) "preinit outside executable"
  return ⟨o.val.node,[],Lifecycle.direct o.val 12,← words o 25 27⟩

def Matches (o : Member g) (r : Record) :=
  r.node = o.val.node ∧
    if o.val.dir.soname = g.main.dir.soname then
      words o 32 33 = .ok r.pre ∧ r.direct = [] ∧ r.init = []
    else r.pre = [] ∧ r.direct = Lifecycle.direct o.val 12 ∧ words o 25 27 = .ok r.init

theorem read_spec {o : Member g} {r} (ok : read o = .ok r) : Matches o r := by
  unfold read at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  unfold Matches
  split at ok
  · rename_i h
    obtain ⟨_,w,done⟩ := Dir.bound ok
    cases done
    exact ⟨rfl,by rw [ite_eq_left h]; exact ⟨w,rfl,rfl⟩⟩
  · rename_i h
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,w,done⟩ := Dir.bound ok
    cases done
    exact ⟨rfl,by rw [ite_eq_right h]; exact ⟨rfl,rfl,w⟩⟩

/-- Accumulate in reverse postorder. Mark the active path so a cycle
fails without searching through every path around it. -/
def visit (all : List Record) : Nat → List Name → List Record → Record → Option (List Record)
  | 0, _, _, _ => none
  | n+1, path, done, r => do
    if done.contains r then return done
    guard (!path.contains r.node.soname)
    let earlier ← r.node.needed.foldlM (fun acc name => do
      let dep ← all.find? (·.node.soname == name)
      visit all n (r.node.soname::path) acc dep) done
    return r::earlier

def Silent (rs : List Record) := ∀ r ∈ rs, r.direct = [] ∧ r.init = []

instance (rs) : Decidable (Silent rs) := by
  unfold Silent
  infer_instance

def arrange (rs : List Record) : Except String (List Record) := do
  if _ : Silent rs then return rs
  let some rev := rs.reverse.foldlM (visit rs rs.length []) []
    | throw "cyclic startup dependencies"
  let sorted := rev.reverse
  let items := sorted.map Record.item
  if _ : sorted.Perm rs ∧ Lifecycle.order items.length [] items = some items then return sorted
  throw "invalid startup order"

theorem arrange_exact {rs sorted} (ok : arrange rs = .ok sorted) :
    sorted.Perm rs ∧ (Silent sorted ∨ Lifecycle.Precedes [] (sorted.map Record.item)) := by
  unfold arrange at ok
  split at ok
  · cases ok; exact ⟨.refl _,.inl (by assumption)⟩
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  exact ⟨valid.1,.inr (Lifecycle.order_exact valid.2).2⟩

def schedule (g : Loaded src files) : Except String (List Record) := do
  arrange (← g.objects.attach.mapM read)

theorem mapped {α β γ : Type} {f : α → Except String β}
    {ys : List β} {xs : List α} {a : α → γ} {d : β → γ}
    (same : ∀ x y, f x = .ok y → d y = a x) (ok : xs.mapM f = .ok ys) :
    ys.map d = xs.map a ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  obtain ⟨len,each⟩ := Dir.mapped ok
  constructor
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map,List.getElem?_map]
    cases h : xs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff.mpr (len.symm ▸ List.getElem?_eq_none_iff.mp h)]
      rfl
    | some x =>
      obtain ⟨y,hy,eq⟩ := each _ _ h
      simp only [hy,Option.map_some,same x y eq]
  · intro y hy
    obtain ⟨i,hi,ey⟩ := List.getElem_of_mem hy
    have lt : i < xs.length := by omega
    obtain ⟨z,hz,eq⟩ := each _ _ (List.getElem?_eq_getElem lt)
    rw [List.getElem?_eq_getElem hi,ey] at hz
    cases hz
    exact ⟨_,List.getElem_mem lt,eq⟩

theorem schedule_exact {rs} (ok : schedule g = .ok rs) :
    (rs.map Record.node).Perm (g.objects.map Dso.node) ∧
    (Silent rs ∨ Lifecycle.Precedes [] (rs.map Record.item)) ∧
    ∀ r ∈ rs, ∃ o : Member g, Matches o r := by
  unfold schedule at ok
  obtain ⟨src,readAll,sorted⟩ := Dir.bound ok
  obtain ⟨perm,earlier⟩ := arrange_exact sorted
  obtain ⟨eq,each⟩ := mapped (a := fun (o : Member g) => o.val.node) (d := Record.node)
    (fun _ _ h => (read_spec h).1) readAll
  rw [List.attach_map_val] at eq
  refine ⟨eq ▸ perm.map _,earlier,fun r hr => ?_⟩
  obtain ⟨o,_,hit⟩ := each r (perm.mem_iff.mp hr)
  exact ⟨o,read_spec hit⟩

end LinkReference.Dynamic.Compare.Chain.Startup
