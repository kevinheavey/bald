import ResourceRows
import PeLinkRuntimeResources

/-! Bald and the Lean linker find the same resources in an object file, if both can read its tree. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resources_read
open bald_pe_resource_values.names (Name)
open ResourceStore (num)
open ResourceRows
open PeLink
namespace ResourceMatch

def idOf : Name → ResourceId
  | .Id id => .id id.val
  | .String cs => .name (cs.val.map (·.val))

/-- Relocations leave a number as it is in the file. -/
def Kept (m : Memory) (l : List Std.U8) (p n : Nat) : Prop := m.number (0+p) n = .ok (num l p n)

/-- They change nothing that the directory at `p` says. -/
structure Still (m : Memory) (l : List Std.U8) (p : Nat) (es : List tree.Entry) : Prop where
  named : Kept m l (p+12) 2
  numbered : Kept m l (p+14) 2
  entries : ∀ (i : Nat) e, es[i]? = some e → Kept m l (p+16+8*i) 4 ∧ Kept m l (p+20+8*i) 4 ∧
    ∀ cs, e.name = .String cs → ∀ s, num l (p+16+8*i) 4 = s+2^31 → Kept m l s 2 ∧ ∀ j < cs.val.length, Kept m l (s+2+2*j) 2

private theorem same {m : Memory} {l : List Std.U8} {p n v : Nat} (k : Kept m l p n) (h : m.number (0+p) n = .ok v) : v = num l p n := by
  unfold Kept at k; rw [k] at h; cases h; rfl

/-- Two readers of a directory find the same names and offsets. -/
private theorem directory_same {α : Type} {m : Memory} {l : List Std.U8} {p : Nat} {deeper : Bool} {found : List (ResourceId × α)} {child : Nat → α → Prop} {es : List tree.Entry}
    (h : m.Says 0 p deeper found child) (d : DirAt l p es) (still : Still m l p es) :
    List.Forall₂ (fun f e => f.1 = idOf e.name ∧ e.offset.val.testBit 31 = deeper ∧ child (e.offset.val%2^31) f.2) found es := by
  obtain ⟨n,k,hn,hk,len⟩ := h.count
  have en := same still.named hn
  have ek := same still.numbered hk
  have lens : found.length = es.length := by rw [len,en,ek,d.count]
  refine List.forall₂_iff_get.mpr ⟨lens,fun i lt lt' => ?_⟩
  obtain ⟨w,v,hw,hv,bit,ch,key⟩ := h.each i _ (List.getElem?_eq_getElem lt)
  obtain ⟨name1,off⟩ := d.each i _ (List.getElem?_eq_getElem lt')
  obtain ⟨kw,kv,ks⟩ := still.entries i _ (List.getElem?_eq_getElem lt')
  have ew := same kw hw
  have ev := (same kv hv).trans off
  subst ev
  refine ⟨?_,bit,ch⟩
  simp only [List.get_eq_getElem]
  generalize es[i] = e at *
  generalize found[i] = f at *
  obtain ⟨id,x⟩ := f
  cases en1 : e.name with
  | Id n1 =>
    rw [en1] at name1
    obtain ⟨small,is⟩ := name1
    cases id with
    | id n2 => simp only at key; simp only [idOf,ResourceId.id.injEq]; rw [← key.1,ew,is]
    | «name» us =>
      simp only at key
      rw [ew,is,Nat.testBit_lt_two_pow small] at key
      exact absurd key.1 (by simp)
  | String cs =>
    rw [en1] at name1
    obtain ⟨s,small,is,_,count,units⟩ := name1
    obtain ⟨k1,k2⟩ := ks cs en1 s is
    cases id with
    | id n2 =>
      simp only at key
      rw [ew,is] at key
      simp only [Nat.reducePow] at key
      omega
    | «name» us =>
      simp only at key
      have rest : w%2^31 = s := by rw [ew,is]; simp only [Nat.reducePow] at small ⊢; omega
      rw [rest] at key
      have ul := (same k1 key.2.1).trans count
      simp only [idOf,ResourceId.name.injEq]
      apply List.ext_getElem?
      intro j
      by_cases lt : j < cs.val.length
      · have a := key.2.2 j _ (List.getElem?_eq_getElem (by omega))
        have b := (same (k2 j lt) a).trans (units j _ (List.getElem?_eq_getElem lt))
        rw [List.getElem?_eq_getElem (by omega),List.getElem?_map,List.getElem?_eq_getElem lt,b]; rfl
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

/-- Relocations change only the word of a data entry that leads to the data. -/
structure Apart (m : Memory) (l : List Std.U8) (ts : List (tree.Entry × List (tree.Entry × List (tree.Entry × tree.Row)))) : Prop where
  root : Still m l 0 (ts.map (·.1))
  types : ∀ t ∈ ts, Still m l (t.1.offset.val%2^31) (t.2.map (·.1))
  names : ∀ t ∈ ts, ∀ n ∈ t.2, Still m l (n.1.offset.val%2^31) (n.2.map (·.1))
  leaves : ∀ t ∈ ts, ∀ n ∈ t.2, ∀ x ∈ n.2, Kept m l (x.2.leaf.val+4) 4 ∧ Kept m l (x.2.leaf.val+8) 4

/-- All resources of a tree with what identifies them. -/
def flat (t : Resources) : List ((ResourceId × ResourceId × ResourceId) × Resource) :=
  t.entries.flatMap fun y => y.2.entries.flatMap fun n => n.2.entries.map fun g => ((y.1,n.1,g.1),g.2)

/-- A resource is what Bald's row says. Its data are at an address that a relocation has made from `addend`. -/
structure Is (m : Memory) (f : (ResourceId × ResourceId × ResourceId) × Resource) (r : tree.Row) : Prop where
  key : f.1 = (idOf r.typ,idOf r.name,.id r.language.val)
  address : m.number r.leaf.val 4 = .ok f.2.address
  size : f.2.size = r.size.val
  codepage : f.2.codePage = r.codepage.val

private theorem deeper {e : tree.Entry} {d : Nat} (leads : Leads e d) : e.offset.val%2^31 = d := by
  obtain ⟨small,is⟩ := leads
  rw [is]; simp only [Nat.reducePow] at small ⊢; omega

private theorem members {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : List.Forall₂ (fun a b => R a b ∧ b ∈ ys) xs ys := by
  have : ∀ zs : List β, (∀ y ∈ ys, y ∈ zs) → List.Forall₂ (fun a b => R a b ∧ b ∈ zs) xs ys := by
    induction h with
    | nil => intro _ _; exact .nil
    | cons h _ ih => intro zs sub; exact .cons ⟨h,sub _ (List.mem_cons_self ..)⟩ (ih zs fun y m => sub y (List.mem_cons_of_mem _ m))
  exact this ys fun _ h => h

private theorem flattened {α β γ δ : Type} {P : γ → δ → Prop} {f : α → List γ} {g : β → List δ} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun a b => List.Forall₂ P (f a) (g b)) xs ys) : List.Forall₂ P (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => simp only [List.flatMap_cons]; exact List.rel_append h ih

/-- **The same resources in the same order.** -/
theorem rows_match {s : Slice Std.U8} {rows : alloc.vec.Vec tree.Row} {m : Memory} {size : Nat} {t : Resources} (run : tree.rows s = ok (.Ok rows))
    (read : m.resourcesAt 0 size = .ok t)
    (apart : ∀ types, DirAt s.val 0 (types.map (·.1)) → (∀ t ∈ types, NamesAt s.val t.1 t.2) → Apart m s.val types) :
    List.Forall₂ (Is m) (flat t) rows.val := by
  obtain ⟨types,root,names_,are⟩ := rows_run run
  have apart := apart types root names_
  have said := Memory.resourcesAt_says read
  rw [are]
  have level1 := directory_same said root apart.root
  rw [List.forall₂_map_right_iff] at level1
  refine flattened ((members level1).imp ?_)
  rintro y tt ⟨⟨ky,_,sub⟩,mt⟩
  obtain ⟨d,leads,dir,inner⟩ := names_ tt mt
  have still := apart.types tt mt
  rw [deeper leads] at sub still
  have level2 := directory_same sub dir still
  rw [List.forall₂_map_right_iff] at level2
  refine flattened ((members level2).imp ?_)
  rintro n nn ⟨⟨kn,_,sub⟩,mn⟩
  obtain ⟨d,leads,dir,each⟩ := inner nn mn
  have still := apart.names tt mt nn mn
  rw [deeper leads] at sub still
  have level3 := directory_same sub dir still
  rw [List.forall₂_map_right_iff] at level3
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine (members level3).imp ?_
  rintro g x ⟨⟨kg,_,at_⟩,mx⟩
  have row := each x mx
  obtain ⟨k4,k8⟩ := apart.leaves tt mt nn mn x mx
  rw [Nat.mod_eq_of_lt row.leaf.2,← row.leaf.1,Nat.zero_add] at at_
  refine ⟨?_,at_.1,(same k4 at_.2.1).trans row.size.symm,(same k8 at_.2.2).trans row.codepage.symm⟩
  rw [ky,kn,kg,row.typ,row.title,row.language]; rfl

#print axioms rows_match

end ResourceMatch
