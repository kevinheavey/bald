import LinkReferenceDynamicRuntimeBindings
import LinkReferenceDynamicTlsCrtProofs

/-! A replacement TLS provider keeps all application callbacks in
loader order. A relative address must lead either to the same unique
named function or to the same unique normalized indexed body. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Routines
open Relr.Dynamic.Runtime (Record)
open Crt (View)
open TlsUse.Dependencies
open TlsCompare (initial)

variable {l r : View} {p q n i : Nat}

def Corresponds (l r : View) (p q : Nat) :=
  ∃ n, 0 < n ∧ Code l.obj l.rows p n ∧ Code r.obj r.rows q n ∧
    ((∃ name, named l name n = [p] ∧ named r name n = [q] ∧ leading l p n = leading r q n) ∨
    (body l p n = body r q n ∧
      matchingBodies l n (body l p n) = [p] ∧ matchingBodies r n (body l p n) = [q]))

theorem identified (ok : Identified l r p q) : Corresponds l r p q := by
  unfold Identified at ok
  split at ok
  · obtain ⟨h,_,f,_,_,size,lc,rc,onlyL,onlyR⟩ := ok
    refine ⟨f.span.size,size,lc,rc,Or.inr ⟨?_,onlyL,onlyR⟩⟩
    · have mem : q ∈ matchingBodies r f.span.size (body l p f.span.size) := by simp [onlyR]
      have same := (List.mem_filter.mp mem).2
      exact (eq_of_beq (Bool.and_eq_true_iff.mp same).2).symm
  · obtain ⟨f,h,a,b,lc,rc,first⟩ := ok
    have name := (List.mem_filter.mp h).1
    have size := (List.mem_filter.mp name).2
    refine ⟨f.size,?_,lc,rc,Or.inl ⟨f.name,a,b,first⟩⟩
    simp only [Bool.and_eq_true,bne_iff_ne] at size
    exact Nat.pos_of_ne_zero size.2

/-- A normalized byte belongs to a verified TLS or GOT request. The
remaining bytes (including opcodes and stack adjustment) are compared
verbatim. GD also checks the versioned resolver and both branches. -/
theorem normalized {a : Operation} (ok : access l p n i = some a) :
    a.Valid l p n ∧
      ((a.field ≤ i ∧ i < a.field+4) ∨ (a.model = some .gd ∧ a.field+8 ≤ i ∧ i < a.field+12)) := by
  simp only [access,leading,Option.filter_eq_some_iff,decide_eq_true_eq,Operation.covers,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.2,by simpa only [and_assoc] using ok.2⟩

theorem matchedByte (same : body l p n = body r q n) (inside : i < n) :
    (access l p n i = none ∧ access r q n i = none ∧ initial l.obj (p+i) = initial r.obj (q+i)) ∨
    ∃ a, access l p n i = some a ∧ access r q n i = some a := by
  have value := congrArg (fun bs => bs[i]?) same
  simp only [body,List.getElem?_map,List.getElem?_range,inside,Option.map_some,
    Option.some.injEq] at value
  cases h : access l p n i <;> cases k : access r q n i <;> simp_all [token]

theorem sameSequence {init : Bool} (ok : Sequence l r init) {a : Record}
    (row : (slots l init)[i]? = some a) :
    ∃ b, (slots r init)[i]? = some b ∧
      ((a.kind = 1 ∧ b.kind = 1) ∨
       (Relative a ∧ Relative b ∧ Corresponds l r a.addend b.addend)) := by
  obtain ⟨_,_,length,paired⟩ := ok
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp row
  have within : i < (slots r init).length := length ▸ lt
  let b := (slots r init)[i]
  have second : (slots r init)[i]? = some b := List.getElem?_eq_getElem within
  have pair : (a,b) ∈ (slots l init).zip (slots r init) := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [List.zip,List.getElem?_zipWith,row,second]⟩
  refine ⟨b,second,?_⟩
  rcases paired _ pair with h | ⟨ha,hb,ok⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha,hb,identified ok⟩

/-- Both direct call sites lead to an independently checked PLT branch
or to corresponding private code. The symbolic sites also participate
in the loader-order binding check. -/
def Via (s : View) (f : Nat) :=
  ∃ r ∈ s.rows, Initializers.jump s f = some r ∧
    Branch s.obj s.rows f false r.offset r.index

private theorem via {s : View} {f : Nat} {r : Record} (h : Initializers.jump s f = some r) :
    Via s f := by
  refine ⟨r,List.mem_of_find?_eq_some h,h,?_⟩
  unfold Initializers.jump at h
  have valid := List.find?_some h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  rw [valid.1.1.1]
  exact valid.2

def Delivered (l r : View) (f g : Nat) :=
  (Via l f ∧ Via r g) ∨ (Target l.obj f (dest l.obj f) ∧ Target r.obj g (dest r.obj g) ∧
    Corresponds l r (dest l.obj f) (dest r.obj g))

private theorem delivered {f g : Nat} (matched : Transfer l r f g) : Delivered l r f g := by
  unfold Transfer at matched
  split at matched
  · rename_i u v hl hr
    exact Or.inl ⟨via hl,via hr⟩
  · exact Or.inr ⟨matched.1,matched.2.1,identified matched.2.2⟩
  · contradiction

private theorem byIndex {fs gs : List Nat} {f : Nat} (length : fs.length = gs.length)
    (paired : ∀ e ∈ fs.zip gs, Transfer l r e.1 e.2) (row : fs[i]? = some f) :
    ∃ g, gs[i]? = some g ∧ Delivered l r f g := by
  have lt := (List.getElem?_eq_some_iff.mp row).1
  have within : i < gs.length := length ▸ lt
  let g := gs[i]
  have second : gs[i]? = some g := List.getElem?_eq_getElem within
  have pair : (f,g) ∈ fs.zip gs := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [List.zip,List.getElem?_zipWith,row,second]⟩
  refine ⟨g,second,?_⟩
  exact delivered (f := f) (g := g) (l := l) (r := r) (paired (f,g) pair)

theorem sameCall {tag f : Nat} (ok : Calls l r tag) (row : (Crt.trace l tag).fields[i]? = some f) :
    ∃ g, (Crt.trace r tag).fields[i]? = some g ∧ Delivered l r f g :=
  byIndex ok.2.2.1 ok.2.2.2 row

theorem sameProvider {x : Subject} {b : ByteArray} {p : Pair x b} (a : Agreement p)
    {o : Object} (row : (providers a.left)[i]? = some o) :
    ∃ t, (providers a.right)[i]? = some t ∧ Equivalent o t := by
  obtain ⟨length,paired⟩ := a.routines
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp row
  have within : i < (providers a.right).length := length ▸ lt
  let t := (providers a.right)[i]
  have second : (providers a.right)[i]? = some t := List.getElem?_eq_getElem within
  have pair : (o,t) ∈ (providers a.left).zip (providers a.right) := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [List.zip,List.getElem?_zipWith,row,second]⟩
  exact ⟨t,second,paired _ pair⟩

open Relr.Dynamic

def WordAt (cs : List Runtime.Cell) (o : Object) (r : Record) :=
  Runtime.valid cs ∧ ∀ all, cs ⊆ all → Runtime.valid all → ∀ mem calls,
    Relr.Store.read (Runtime.loaded mem all calls) (o.src.bias+r.offset) 8 =
      Runtime.word (o.src.bias+r.addend)

private theorem placed {x : TlsUse.Image} {root o : Object} {j : Nat} {init : Bool}
    (g : Group x root) (member : (providers g)[i]? = some o) {rs : List Record}
    (rows : Runtime.records o = .ok rs) {a : Record}
    (row : (slots ⟨o,rs⟩ init)[j]? = some a) (localRow : Relative a) :
    WordAt g.batches.flatten o a := by
  have present := List.mem_iff_getElem?.mpr ⟨i,member⟩
  have entry := List.mem_iff_getElem?.mpr ⟨j,row⟩
  have found : a ∈ rs := by
    cases init <;> simp [slots,Initializers.ordered] at entry <;> exact entry.1.1
  refine ⟨g.safe,relativeCell g present rows ?_⟩
  exact localRow ▸ found

/-- If a dependency has been replaced, a private callback at a given
position is still a private callback at the same position. Each
loader installs the corresponding target with its own load bias. -/
theorem loadedPair {x : Subject} {b : ByteArray} {p : Pair x b} (cert : Agreement p)
    {o t : Object} (left : (providers cert.left)[i]? = some o)
    (right : (providers cert.right)[i]? = some t) (changed : o.src.bytes ≠ t.src.bytes)
    {rs : List Record} (rows : Runtime.records o = .ok rs) {init : Bool} {j : Nat}
    {a : Record} (row : (slots ⟨o,rs⟩ init)[j]? = some a) (kind : a.kind = 8) :
    ∃ ts d, Runtime.records t = .ok ts ∧ (slots ⟨t,ts⟩ init)[j]? = some d ∧
      Corresponds ⟨o,rs⟩ ⟨t,ts⟩ a.addend d.addend ∧
      WordAt cert.left.batches.flatten o a ∧ WordAt cert.right.batches.flatten t d := by
  obtain ⟨other,found,_,eq⟩ := sameProvider cert left
  rw [right] at found
  cases found
  obtain ⟨ls,lr,ts,tr,_,_,_,initSeq,finiSeq⟩ := eq.resolve_left changed
  simp [rows,Except.toOption] at lr
  subst ls
  have second : Runtime.records t = .ok ts := by
    cases h : Runtime.records t <;> simp [h,Except.toOption] at tr
    exact congrArg Except.ok tr
  have seq : Sequence ⟨o,rs⟩ ⟨t,ts⟩ init := by cases init <;> assumption
  obtain ⟨d,hd,pair⟩ := sameSequence seq row
  rcases pair with ⟨ha,_⟩ | ⟨ha,hb,same⟩
  · omega
  exact ⟨ts,d,second,hd,same,placed cert.left left rows row ha,placed cert.right right second hd hb⟩

end LinkReference.Dynamic.RuntimeCompare.Application.Routines
