import DynRustRetain

/-! Normal-path MIR execution of selected_metadata and its input loop. -/
namespace Relr.Dynamic.Rust
open Select

structure Fields where
  lld : Bool
  strong : Bool
  original : Option Meta
  ids : List Nat
  found : Option (Library × Export)
  undef : Nat
  fallback : Nat

structure Locals where
  branch : Nat := 0
  old : Option Meta := none
  provider : Option Nat := none
  chosen : Option (Library × Export) := none
  kind : Nat := 0
  result : Option Meta := none

def applyMeta (f : Fields) (op : MetaOp) (s : Locals) : Locals :=
  match op with
  | .tag => {s with branch := if f.original.isSome then 6 else 0}
  | .unpack => {s with old := f.original}
  | .providerA | .providerB => {s with provider := s.old.bind Meta.provider}
  | .contains => {s with branch := (s.provider.any f.ids.contains).toNat}
  | .keep => {result := s.old}
  | .strong => {s with branch := f.strong.toNat}
  | .weak => {s with branch := (s.branch == 0).toNat}
  | .removed => {s with branch := (s.provider.any fun i => !f.ids.contains i).toNat}
  | .unresolved => {s with kind := f.undef}
  | .drop | .emitRef => {result := some ⟨none,s.kind,0⟩}
  | .find => {s with chosen := f.found}
  | .testHit => {s with branch := s.chosen.isSome.toNat}
  | .selected => {s with provider := s.chosen.map (·.1.id)}
  | .convert => {s with kind := (s.chosen.map fun x => Select.Mir.importType x.2.kind).getD 0}
  | .emit => {result := s.chosen.map fun x => ⟨s.provider,s.kind,x.2.size⟩}
  | .fallback => {s with kind := f.fallback}
  | .iterate | .nop | .iterRefs | .filter | .findRef => s

def machine (f : Fields) : Machine MetaOp Locals where
  apply op s := some (applyMeta f op s)
  read i s := if i == 4 then some f.lld.toNat else
    if [5,9,12,15,23].contains i then some s.branch else none

def model (f : Fields) : Meta :=
  let prior := f.original.bind Meta.provider
  let missing : Meta := ⟨none,f.undef,0⟩
  match Select.Mir.route f.original.isSome f.lld f.strong
      (prior.any f.ids.contains) (prior.any fun i => !f.ids.contains i) with
  | .original => f.original.getD missing
  | .drop => missing
  | .search =>
    if Select.Mir.hit f.found.isSome then
      (f.found.map fun x => Meta.mk (some x.1.id) (Select.Mir.importType x.2.kind)
        x.2.size).getD missing
    else ⟨none,f.fallback,0⟩

def lookupResult (f : Fields) : Meta :=
  match f.found with
  | some (d,s) => ⟨some d.id,Select.Mir.importType s.kind,s.size⟩
  | none => ⟨none,f.fallback,0⟩

def finalState (m : Meta) : Result Locals := .stopped {result := some m}

private theorem search (f : Fields) (s : Locals) :
    steps (machine f) MetaOp.body.code 9 (.pending 15 s) = finalState (lookupResult f) := by
  obtain ⟨l,a,b,c,d,u,k⟩ := f
  cases d <;> rfl

private theorem searchEnough (f : Fields) (s : Locals) (n : Nat) (h : 9 ≤ n) :
    steps (machine f) MetaOp.body.code n (.pending 15 s) = finalState (lookupResult f) :=
  stable (search f s) h

private theorem resultEq (f : Fields) (h : Select.Mir.route f.original.isSome f.lld f.strong
    ((f.original.bind Meta.provider).any f.ids.contains)
    ((f.original.bind Meta.provider).any fun i => !f.ids.contains i) = .search) :
    model f = lookupResult f := by
  unfold model
  dsimp only
  rw [h]
  cases e : f.found <;> simp [lookupResult,e,Select.Mir.hit]

private theorem gnu (f : Fields) (m : Meta) (l : f.lld = false) (old : f.original = some m) :
    run MetaOp.body (machine f) 20 {} = finalState (model f) := by
  let s : Locals := {branch := (m.provider.any f.ids.contains).toNat,old := some m,provider := m.provider}
  have path : steps (machine f) MetaOp.body.code 4 (.pending 0 {}) = .pending 4 s := by
    obtain ⟨_,_,_,_,_,_,_⟩ := f
    simp only at l old
    subst_vars
    rfl
  rw [run,show 20 = 4+16 by rfl,compose,path]
  dsimp only [s]
  cases kept : m.provider.any f.ids.contains
  · rw [resultEq f (by simp [old,l,kept,Select.Mir.route])]
    rw [show 16 = 2+14 by rfl,compose]
    have skip : steps (machine f) MetaOp.body.code 2
        (.pending 4 {branch := 0,old := some m,provider := m.provider}) =
        .pending 15 {branch := 0,old := some m,provider := m.provider} := by
      obtain ⟨_,_,_,_,_,_,_⟩ := f
      simp only at l
      subst_vars
      rfl
    rw [show false.toNat = 0 by rfl,skip]
    exact searchEnough _ _ _ (by decide)
  · have eq : model f = m := by simp [model,old,l,Select.Mir.route,kept]
    rw [eq]
    rfl

private theorem lld (f : Fields) (m : Meta) (l : f.lld = true) (old : f.original = some m) :
    run MetaOp.body (machine f) 20 {} = finalState (model f) := by
  let s : Locals := {branch := (!f.strong).toNat,old := some m}
  have path : steps (machine f) MetaOp.body.code 5 (.pending 0 {}) = .pending 9 s := by
    obtain ⟨_,a,_,_,_,_,_⟩ := f
    simp only at l old
    subst_vars
    cases a <;> rfl
  rw [run,show 20 = 5+15 by rfl,compose,path]
  dsimp only [s]
  cases hs : f.strong
  · let gone := m.provider.any (fun i => !f.ids.contains i)
    have path2 : steps (machine f) MetaOp.body.code 3
        (.pending 9 {branch := (!false).toNat,old := some m}) =
        .pending 12 {branch := gone.toNat,old := some m,provider := m.provider} := rfl
    rw [show 15 = 3+12 by rfl,compose,path2]
    dsimp only [gone]
    cases hg : m.provider.any (fun i => !f.ids.contains i)
    all_goals simp at hg
    · rw [resultEq f (by simp [old,l,hs,hg,Select.Mir.route])]
      exact searchEnough f {branch := 0,old := some m,provider := m.provider} 11 (by decide)
    · have eq : model f = ⟨none,f.undef,0⟩ := by simp [model,l,hs,hg,old,Select.Mir.route]
      rw [eq]
      rfl
  · rw [resultEq f (by simp [old,l,hs,Select.Mir.route])]
    exact searchEnough f {branch := 0,old := some m} 14 (by decide)

theorem control (f : Fields) :
    run MetaOp.body (machine f) 20 {} = finalState (model f) := by
  cases old : f.original with
  | none =>
    rw [resultEq f (by simp [old,Select.Mir.route])]
    have miss : tick (machine f) MetaOp.body.code (.pending 0 {}) = .pending 15 {} := by
      obtain ⟨_,_,_,_,_,_,_⟩ := f
      simp only at old
      subst_vars
      rfl
    rw [run,steps,miss]
    exact searchEnough _ _ _ (by decide)
  | some m =>
    cases l : f.lld
    · exact gnu f m l old
    · exact lld f m l old

def fields (ds : List Library) (q : Query) : Fields :=
  ⟨q.lld,q.strong,q.original,ds.map Library.id,Select.resolve ds q,q.undefType,refType ds q⟩

theorem provider {text : String} (ok : MetaOp.body.valid text) (ds : List Library) (q : Query) :
    execute (machine (fields ds q)) MetaOp.body.dict text MetaOp.body.signature 20 {} =
      finalState (metadata ds q) := by
  rw [raw ok,control]
  rfl

private theorem subsequence (xs acc : List Library) :
    (xs.foldl keep acc).Sublist (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine (ih (keep acc x)).trans ?_
    unfold keep
    split
    · simp
    · exact List.Sublist.append (List.Sublist.refl acc)
        (List.Sublist.cons x (List.Sublist.refl xs))

def selectText (loader policy : String) (ds : List Library) (q : Query) : Option Meta := do
  let .stopped cursor := execute (retainMachine ds) RetainOp.body.dict loader
      RetainOp.body.signature (3+(12*ds.length+3)) ⟨[],[],none,false⟩ | none
  let .stopped values := execute (machine (fields cursor.kept q)) MetaOp.body.dict policy
      MetaOp.body.signature 20 {} | none
  values.result

theorem chosen {loader policy : String} (r : RetainOp.body.valid loader)
    (p : MetaOp.body.valid policy) (ds : List Library) (ids : (ds.map Library.id).Nodup)
    (q : Query) :
    selectText loader policy ds q = some (metadata (retained ds) q) := by
  unfold selectText
  rw [retainedText r ds ids]
  exact congrArg (fun res => match res with
    | Result.stopped s => s.result
    | _ => none) (provider p (retained ds) q)

open LayoutWriter in
theorem publication {loader policy : String} (r : RetainOp.body.valid loader)
    (p : MetaOp.body.valid policy) (ds : List Library) (ids : (ds.map Library.id).Nodup)
    (q : Query) (d : Library) (s : Export) (v : NameBytes)
    (search : route (retained ds) q = .search)
    (hit : Select.resolve (retained ds) q = some (d,s)) (ver : s.version = some v)
    (allow : q.lld || (!d.indirect && !d.copied))
    (count : Nat) (base : Bool) (f : Store.File) (atByte : Nat) (before after : List Item)
    (ok : ∀ y ∈ before ++ item (retained ds) q::after, admissible count y)
    (fit : Layout.Mir.fits (final count (before ++ item (retained ds) q::after)).next) :
    selectText loader policy ds q =
      some ⟨some d.id,if s.kind = 10 then 2 else s.kind,s.size⟩ ∧
    let xs := before ++ item (retained ds) q::after
    ∃ i, (final count xs).rows (d.id,v) =
      some (i,if Layout.strength (demands xs) (d.id,v) then 2 else 0) ∧ count+2 ≤ i ∧
      (readbackAt f atByte (words count base xs))[1+LayoutWriter.slots before]? = some i := by
  have kept : (retained ds).Sublist ds := by simpa [retained] using subsequence ds []
  rw [chosen r p ds ids q]
  exact ⟨congrArg some (selected _ _ _ _ search hit).1,
    Select.publication _ q d s v ((kept.map Library.id).nodup ids) search hit ver
      allow count base f atByte before after ok fit⟩

end Relr.Dynamic.Rust
