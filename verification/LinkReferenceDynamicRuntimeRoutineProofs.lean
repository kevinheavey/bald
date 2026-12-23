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
    ((∃ name, named l name n = [p] ∧ named r name n = [q] ∧ requests l p n = requests r q n) ∨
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

/-- Each substitution starts at a decoded instruction boundary, is
entirely inside the indexed body and passes the operand checks. -/
theorem normalized {a : Operation} (ok : access l p n i = some a) :
    a.Valid l p n ∧ a.site ∈ sites l p n ∧ a.site.start ≤ i ∧ i < a.site.stop := by
  have mem := List.mem_of_find?_eq_some ok
  have cov := List.find?_some ok
  simp only [Operation.covers,Bool.and_eq_true,decide_eq_true_eq] at cov
  obtain ⟨src,valid⟩ := List.mem_filter.mp mem
  obtain ⟨site,h,found⟩ := List.mem_filterMap.mp src
  refine ⟨of_decide_eq_true valid,?_,cov⟩
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  exact h

private theorem scanned {acc : Prefix} (ok : ∀ t ∈ acc.traps, t.Valid l p n)
    (fuel pos : Nat) : ∀ t ∈ (scan l p n fuel pos acc).traps, t.Valid l p n := by
  induction fuel generalizing acc pos with
  | zero => exact ok
  | succ k ih =>
    rw [scan]
    split
    · exact ok
    split <;> dsimp only
    · split
      · apply ih
        exact ok
      · exact ok
    · split
      · rename_i valid
        apply ih
        intro t ht
        rcases List.mem_cons.mp ht with h | h
        · subst t
          exact of_decide_eq_true valid
        · exact ok t h
      · split
        · exact ok
        · exact ih ok _

theorem checkedTrap {t : Trap} (hit : trap l p n i = some t) :
    t.Valid l p n ∧ t.start+2 ≤ i ∧ i < t.start+6 := by
  have mem := List.mem_of_find?_eq_some hit
  have cov := List.find?_some hit
  have valid := scanned (l := l) (p := p) (n := n) (acc := {}) (by simp) n (Crt.skip l p-p)
  exact ⟨valid t (List.mem_reverse.mp mem),by simpa only [Bool.and_eq_true,decide_eq_true_eq] using cov⟩

theorem plainByte (same : plain l p n i = plain r q n i) :
    (trap l p n i = none ∧ trap r q n i = none ∧ initial l.obj (p+i) = initial r.obj (q+i)) ∨
    ∃ t, trap l p n i = some t ∧ trap r q n i = some t ∧ t.Valid l p n ∧ t.Valid r q n := by
  cases h : trap l p n i <;> cases k : trap r q n i <;> simp [plain,h,k] at same ⊢
  · exact same
  · cases same
    exact ⟨rfl,(checkedTrap h).1,(checkedTrap k).1⟩

theorem matchedByte (same : body l p n = body r q n) (inside : i < n) :
    (access l p n i = none ∧ access r q n i = none ∧ plain l p n i = plain r q n i) ∨
    ∃ a b, access l p n i = some a ∧ access r q n i = some b ∧ a.key = b.key := by
  have value := congrArg (fun bs => bs[i]?) same
  simp only [body,List.getElem?_map,List.getElem?_range,inside,Option.map_some,
    Option.some.injEq] at value
  cases h : access l p n i <;> cases k : access r q n i <;> simp_all [token]

/-- A checked trap in a matched indexed function keeps its condition
and still reaches an executable UD2 at the independently read target. -/
theorem sameTrap {t : Trap} (same : body l p n = body r q n)
    (free : access l p n i = none) (hit : trap l p n i = some t) :
    trap r q n i = some t ∧ t.Valid l p n ∧ t.Valid r q n := by
  have lt := Nat.lt_of_lt_of_le (checkedTrap hit).2.2 (checkedTrap hit).1.1
  rcases matchedByte same lt with ⟨_,_,eq⟩ | ⟨a,_,h,_⟩
  · rcases plainByte eq with ⟨empty,_⟩ | ⟨u,h,other,ok⟩
    · simp [hit] at empty
    rw [hit] at h
    cases h
    exact ⟨other,ok⟩
  · simp [free] at h

/-- Even where the two linkers choose different encodings, both
lookups use the same private offset. Each side supplies its own row. -/
theorem privateRow {a : Operation} {v : Nat} (ok : access l p n i = some a)
    (own : a.target = .owned v) :
    let slot := dest l.obj (p+a.site.field)
    ∃ r ∈ l.rows, r.offset = slot ∧ Owner l a.site.code slot v r := by
  obtain ⟨r,mem,hit,row⟩ := (normalized ok).1.2.2.2.1
  exact ⟨r,mem,hit,by simpa only [Operation.Row,own] using row⟩

/-- At a private access in an indexed body, the same logical form,
byte range and module offset survive replacement. The slot addresses
and even the concrete access models may differ. -/
theorem privatePair {a : Operation} {v : Nat} (same : body l p n = body r q n)
    (ok : access l p n i = some a) (own : a.target = .owned v) :
    ∃ b, access r q n i = some b ∧ a.site.start = b.site.start ∧
      a.site.stop = b.site.stop ∧ a.site.code.form = b.site.code.form ∧
      b.target = .owned v ∧ b.Valid r q n := by
  have lt := Nat.lt_of_lt_of_le (normalized ok).2.2.2 (normalized ok).1.2.1
  rcases matchedByte same lt with ⟨empty,_⟩ | ⟨c,b,left,right,key⟩
  · simp [ok] at empty
  rw [ok] at left
  cases left
  simp only [Operation.key,Prod.mk.injEq] at key
  exact ⟨b,right,key.1,key.2.1,key.2.2.1,key.2.2.2.symm.trans own,(normalized right).1⟩

theorem checkedResolver {a : Operation} {got : Bool} (ok : access l p n i = some a)
    (call : a.site.code.resolver = some got) :
    let j := l.obj.raw.findIdx (·.name == TlsUse.resolverName)
    let f := p+a.site.stop-4
    Imported l.obj j TlsUse.service ∧ Branch l.obj l.rows f got (cell l.obj f got) j :=
  (normalized ok).1.2.2.2.2.2 got call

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
  refine ⟨g.safe,relativeCell g.toGraph present g.lowered rows ?_⟩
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
