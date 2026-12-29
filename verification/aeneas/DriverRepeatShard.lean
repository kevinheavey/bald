import Std

/-! Keyless, unwrapped names. The observations here are projections of
FirstPass.shard_lists, number_names and Names.enter/number. In particular
the numbering cursor is relative to the slice, whereas walk_shard uses
absolute positions. The ID returned by number is local, before rebase. -/
namespace LinkReference.Equivalence.DriverRepeatShard

abbrev Place := Nat × Nat

def positions (bounds : Nat × Nat) := List.range' bounds.1 (bounds.2 - bounds.1)

/-- Definitionally the list used by bald_resolve_walk.places. -/
def places (span : Nat → Nat × Nat) (files : Nat) :=
  (List.range files).flatMap fun f => (positions (span f)).map (f,·)

structure View (K : Type) where
  files : Nat
  span : Nat → Nat × Nat
  occ : Nat → Nat → Option Nat
  lookup : K → Option Nat
  got : Place → Option Nat
  symbol : Place → Nat
  nameAt : Place → Nat

variable {A K : Type} {v : View K} {hash : A → Nat} {key : A → K}
  {global : A → Bool} {syms : Nat → List A} {s f j : Nat} {x : A}

/-- Per-worker equations, independent of the two rows to be looked up.
The scatter equation keeps original symbol indices. The unkeyed table
contract applies to *all* entries of the slice. Readback connects those
atomic writes to the later walk, without any assumption of injectivity. -/
structure Laws (v : View K) (syms : Nat → List A) (global : A → Bool)
    (hash : A → Nat) (key : A → K) (s : Nat) : Prop where
  scatter : ∀ f < v.files,
    (positions (v.span f)).map (v.occ f) =
      ((((syms f).zipIdx.map Prod.swap).filter fun r =>
        global r.2 && hash r.2 % 16 == s).map Prod.fst).map some
  assigned : ∀ f < v.files, ∀ i < (v.span f).2 - (v.span f).1, ∀ j x,
    v.occ f ((v.span f).1 + i) = some j → (syms f)[j]? = some x →
    ∃ id, v.lookup (key x) = some id ∧ v.got (f,i) = some id
  readback : ∀ f < v.files, ∀ a ∈ positions (v.span f),
    v.occ f a = some (v.symbol (f,a)) ∧
    v.got (f,a - (v.span f).1) = some (v.nameAt (f,a))

/-- The routing part of DriverProductionDuplicate.Located. -/
def Member (v : View K) (id f j : Nat) : Prop :=
  ∃ p ∈ places v.span v.files, p.1 = f ∧ v.nameAt p = id ∧ v.symbol p = j

private theorem atPosition (laws : Laws v syms global hash key s) (hf : f < v.files)
    (row : (syms f)[j]? = some x) {a : Nat} (mem : a ∈ positions (v.span f))
    (atA : v.occ f a = some j) :
    v.lookup (key x) = some (v.nameAt (f,a)) ∧ v.symbol (f,a) = j := by
  obtain ⟨i,lt,eq⟩ := List.mem_range'.mp mem
  obtain ⟨sym,read⟩ := laws.readback f hf a mem
  obtain ⟨id,table,write⟩ := laws.assigned f hf (a - (v.span f).1) (by omega) j x
    (by rw [Nat.add_sub_of_le (show (v.span f).1 ≤ a by omega)]; exact atA) row
  exact ⟨table.trans (write.symm.trans read),Option.some.inj (sym.symm.trans atA)⟩

theorem locate (laws : Laws v syms global hash key s) (hf : f < v.files)
    (row : (syms f)[j]? = some x) (visible : global x = true) (route : hash x % 16 = s) :
    ∃ id, v.lookup (key x) = some id ∧ Member v id f j := by
  have src : (j,x) ∈ ((syms f).zipIdx.map Prod.swap) := by
    apply List.mem_of_getElem? (i := j)
    simp [List.getElem?_zipIdx, row]
  have hit : some j ∈ (positions (v.span f)).map (v.occ f) := by
    rw [laws.scatter f hf]
    exact List.mem_map_of_mem (List.mem_map.mpr
      ⟨(j,x),List.mem_filter.mpr ⟨src,by simp [visible,route]⟩,rfl⟩)
  obtain ⟨a,mem,atA⟩ := List.mem_map.mp hit
  obtain ⟨table,sym⟩ := atPosition laws hf row mem atA
  refine ⟨_,table,(f,a),List.mem_flatMap.mpr ⟨f,List.mem_range.mpr hf,?_⟩,rfl,rfl,sym⟩
  exact List.mem_map.mpr ⟨a,mem,rfl⟩

/-- A local number can recur in another shard. Inverting the scatter
rules out that worker even if the number alone would match. -/
theorem Member.only {id : Nat} (h : Member v id f j) (laws : Laws v syms global hash key s)
    (row : (syms f)[j]? = some x) :
    hash x % 16 = s ∧ v.lookup (key x) = some id := by
  obtain ⟨p,mem,rfl,rfl,rfl⟩ := h
  obtain ⟨f,hf,atFile⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp atFile
  have lt := List.mem_range.mp hf
  have atA := (laws.readback f lt a ha).1
  refine ⟨?_,(atPosition laws lt row ha atA).1⟩
  have hit : some (v.symbol (f,a)) ∈ (positions (v.span f)).map (v.occ f) :=
    List.mem_map.mpr ⟨a,ha,atA⟩
  rw [laws.scatter f lt] at hit
  obtain ⟨j,atJ,eq⟩ := List.mem_map.mp hit
  cases eq
  obtain ⟨⟨k,y⟩,mem,eq⟩ := List.mem_map.mp atJ
  obtain ⟨src,ok⟩ := List.mem_filter.mp mem
  obtain ⟨⟨z,i⟩,atI,swap⟩ := List.mem_map.mp src
  change (i,z) = (k,y) at swap
  obtain ⟨first,second⟩ := Prod.mk.inj swap
  subst k y
  change i = v.symbol (f,a) at eq
  subst i
  cases Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp atI).symm.trans row)
  simp at ok
  exact ok.2

/-- Keep the three inputs to Drain.work separate. Each normal worker
return retains its index before location suffixes are added. -/
structure Join (N G B S : Type) where
  numbers : List N
  regions : List G
  sections : List B
  publish : Nat → ((N × G) × B) → S

variable {N G B S : Type} (w : Join N G B S)

def Join.rows := ((w.numbers.zip w.regions).zip w.sections).mapIdx w.publish

structure Site (s : Nat) where
  n : N
  g : G
  b : B
  numbered : w.numbers[s]? = some n
  region : w.regions[s]? = some g
  section_ : w.sections[s]? = some b

def Site.shard (q : Site w s) := w.publish s ((q.n,q.g),q.b)

theorem found (q : Site w s) : w.rows[s]? = some (q.shard w) := by
  have atS : ((w.numbers.zip w.regions).zip w.sections)[s]? = some ((q.n,q.g),q.b) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_zip_eq_some.mpr
      ⟨q.numbered,q.region⟩,q.section_⟩
  simp [Join.rows,atS,Site.shard]

/-- The selected worker is computed from the first hash. Its three
lookups, both places and the common local ID are outputs. -/
theorem repeated (view : ∀ i, Site w i → View K)
    (size : w.numbers.length = 16) (regions : w.regions.length = w.numbers.length)
    (sections : w.sections.length = w.numbers.length)
    {y : A} (left : (syms 0)[1]? = some x) (right : (syms 1)[1]? = some y)
    (gx : global x = true) (gy : global y = true)
    (sameHash : hash x = hash y) (sameKey : key x = key y)
    (laws : ∀ q : Site w (hash x % 16), Laws (view _ q) syms global hash key (hash x % 16))
    (files : ∀ q : Site w (hash x % 16), 2 ≤ (view _ q).files) :
    let i := hash x % 16
    ∃ q : Site w i, w.rows[i]? = some (q.shard w) ∧
      ∃ id, (view i q).lookup (key x) = some id ∧
        Member (view i q) id 0 1 ∧ Member (view i q) id 1 1 := by
  intro i
  have hi : i < 16 := Nat.mod_lt _ (by decide)
  let q : Site w i := ⟨w.numbers[i],w.regions[i],w.sections[i],
    List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)⟩
  have enough := files q
  obtain ⟨id,one,a⟩ := locate (laws q) (by omega) left gx rfl
  obtain ⟨other,two,b⟩ := locate (laws q) (by omega) right gy (by rw [← sameHash])
  rw [← sameKey] at two
  cases Option.some.inj (one.symm.trans two)
  exact ⟨q,found w q,id,one,a,b⟩

#print axioms locate
#print axioms Member.only
#print axioms found
#print axioms repeated
end LinkReference.Equivalence.DriverRepeatShard
