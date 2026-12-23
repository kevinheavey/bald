import DynLifecycle
import LinkReferenceDynamicChainMemoryProofs

/-! The loader reads each array word just before calling it. A planned
callback must still be in that slot after any earlier callbacks have
resolved lazy calls or changed application data. -/
namespace LinkReference.Dynamic.Compare.Chain.Startup
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Loaded src files} {o : Member g}

/-- A static pointer or an address supplied by symbol resolution.
Never interpret a lazy resolver trampoline as a constructor. -/
def ordinary : Expr → Bool
  | .jump _ => false
  | _ => true

def Installed (o : Dso) (p : Nat) :=
  Lazy.Preserved policy o p 8 ∧ ∃ r ∈ o.rs, r.site = p ∧ ordinary r.expr

instance (o p) : Decidable (Installed o p) := by
  unfold Installed
  infer_instance

def Backed (o : Dso) (tag n : Nat) :=
  ∀ a ∈ (o.dir.ts.lookup tag).toList, ∀ i ∈ List.range n, Installed o (a+8*i)

instance (o tag n) : Decidable (Backed o tag n) := by
  unfold Backed
  infer_instance

def words (o : Member g) (tag size : Nat) : Except String (List Nat) := do
  let xs ← Lifecycle.array o.val (g.after o.val []).mem tag size
  if _ : Backed o.val tag xs.length then return xs
  throw "unrelocated or lazy startup pointer"

def image (o : Member g) (calls : List Request) (ws : List Edit) (p : Nat) :=
  ((commit (catalog g) ws []).lookup (o.val.dir.soname,p)).getD ((g.after o.val calls).mem p)

private theorem owner {x y : Dso} (hx : x ∈ g.objects) (hy : y ∈ g.objects)
    (same : x.dir.soname = y.dir.soname) : x = y := by
  have h := (Lazy.group_sound g).1.unique
  rw [← (Lazy.group_sound g).2.1] at h
  obtain ⟨i,hi,ex⟩ := List.getElem_of_mem hx
  obtain ⟨k,hk,ey⟩ := List.getElem_of_mem hy
  subst x y
  have eq : i = k := h.getElem_inj (hi := by simpa using hi) (hj := by simpa using hk) |>.mp
    (by simpa [Dso.node] using same)
  subst k
  rfl

theorem untouched {r : Request} (hr : r ∈ o.val.rs) {ws : List Edit}
    (ok : ∀ e ∈ ws, Approved g e) {i : Nat} (hi : i < 8) :
    (commit (catalog g) ws []).lookup (o.val.dir.soname,r.site+i) = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simp only [commit,List.append_nil,List.mem_filterMap,List.mem_reverse] at hp
  obtain ⟨e,mem,he⟩ := hp
  obtain ⟨q,pos,_,_,d,hd,name,write⟩ := approved (ok e mem)
  simp only [Edit.physical,pos,Option.map_some,Option.some.injEq] at he
  subst p
  apply bne_iff_ne.mpr
  intro eq
  change (o.val.dir.soname,r.site+i) = q at eq
  subst q
  have hit := owner hd o.property name
  subst d
  have := write.2.2.2.2 r hr
  dsimp only at this
  omega

theorem installed {p : Nat} (slot : Installed o.val p) (calls : List Request)
    {ws : List Edit} (ok : ∀ e ∈ ws, Approved g e) :
    peek 8 (image o calls ws) p = peek 8 (g.after o.val []).mem p ∧
    ∃ r ∈ o.val.rs, r.site = p ∧ ordinary r.expr ∧
      Value (scopeOf g.objects) o.val.src.bias r.expr (peek 8 (image o calls ws) p) := by
  obtain ⟨pres,r,hr,rfl,kind⟩ := slot
  have eq : peek 8 (image o calls ws) r.site = peek 8 (g.after o.val calls).mem r.site := by
    apply congrArg Relr.value
    apply List.map_congr_left
    intro i hi
    simp only [image,untouched hr ok (List.mem_range.mp hi),Option.getD_none]
  have stable := Lazy.stableRange (scopeOf g.objects) pres calls
  have value := (((Lazy.group_sound g).2.2 _ o.property).2.2.2.2 calls).1.rows _ hr
  rw [eq]
  refine ⟨congrArg Relr.value stable,r,hr,rfl,kind,?_⟩
  have active : ∀ delay, (Lazy.startup delay o.val.mem r).expr = r.expr := by
    intro delay
    cases r with
    | mk p e => cases e <;> first | rfl | contradiction
  rw [active] at value
  exact value

theorem array {tag size : Nat} {xs : List Nat} (read : words o tag size = .ok xs)
    (calls : List Request) {ws : List Edit} (ok : ∀ e ∈ ws, Approved g e) :
    Lifecycle.ArrayAt o.val (image o calls ws) tag size xs ∧ Backed o.val tag xs.length := by
  unfold words at read
  obtain ⟨ys,found,h⟩ := Dir.bound read
  split at h <;> try contradiction
  rename_i valid
  cases h
  refine ⟨?_,valid⟩
  rcases Lifecycle.array_exact found with empty|⟨a,n,off,addr,sz,mapped,len,contents⟩
  · exact .inl empty
  refine .inr ⟨a,n,off,addr,sz,mapped,len,fun i hi => ?_⟩
  rw [(installed (o := o) (valid a (by simp [addr]) i (List.mem_range.mpr hi)) calls ok).1]
  exact contents i hi

end LinkReference.Dynamic.Compare.Chain.Startup
