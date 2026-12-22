import DynRelro

/-! Lazy binding uses the same dynamic symbol tables, breadth-first
scope, version contracts and hash order as eager binding. -/
namespace Relr.Dynamic.Lazy

open Elf

/-- The standard x86-64 resolver header reserves three words.
Prelinked GOTs (a nonzero second word) use a different startup rule. -/
def resolverHeader (policy : Policy) (o : Dso) : Bool :=
  eager policy o.dir.ts || (o.dir.ts.lookup 23).isNone ||
    match o.dir.ts.lookup 3 with
    | none => false
    | some got =>
      (Mapping.mapRange o.dir.ss o.src.bytes.size got 24).isSome &&
      peek 8 o.mem (got+8) == 0 &&
      o.rs.all fun r => decide (r.site+8 ≤ got ∨ got+24 ≤ r.site)

def acceptable (policy : Policy) (rw : Rewrites) (os : List Dso) (o : Dso) : Bool :=
  respectsRelro policy o && number o.src.bytes 18 2 == 62 && resolverHeader policy o &&
    needsMet policy.strict rw os o && ready policy (scopeOf os) o

structure Group (root : Source) (libs : List Source) (policy : Policy) (rw : Rewrites) where
  main : Dso
  files : List Dso
  rootRead : main.src = root
  filesRead : files.map Dso.src = libs
  compatible : files.all (fun f => f.src.machine == 62 && f.src.library f.dir)
  consistent : (main::files).all (namesAgree rw)
  order : List NameBytes
  discovery : discover (selectedNode rw main) (files.map (selectedNode rw)) = .ok order
  exactOrder : (orderedObjects (main::files) order).map (fun o => o.node.soname) = order
  valid : (orderedObjects (main::files) order).all
    (acceptable policy rw (orderedObjects (main::files) order))

def verify (root : Source) (libs : List Source) (policy : Policy) (rw : Rewrites := []) :
    Except String (Group root libs policy rw) := do
  let ⟨main,hm⟩ ← readLazyObject root
  let ⟨files,hf⟩ ← readAllWith readLazyObject libs
  if compatible : files.all (fun f => f.src.machine == 62 && f.src.library f.dir) then
   if consistent : (main::files).all (namesAgree rw) then
    match h : discover (selectedNode rw main) (files.map (selectedNode rw)) with
    | .error e => throw e
    | .ok ord =>
      let os := orderedObjects (main::files) ord
      if exactOrder : os.map (fun o => o.node.soname) = ord then
        if valid : os.all (acceptable policy rw os) then
          return ⟨main,files,hm,hf,compatible,consistent,ord,h,exactOrder,valid⟩
        else if !(os.all (respectsRelro policy)) then throw "lazy jump slot overlaps GNU_RELRO"
        else if !(os.all (needsMet policy.strict rw os)) then throw "missing provider version"
        else if os.any (fun o => (initialRows policy o).any fun r =>
          r.expr.ref.any fun s => (resolveWith policy.dynamicWeak (scopeOf os) s).isNone) then
          throw "unresolved eager symbol"
        else throw "unsupported architecture or invalid relocation"
      else throw "inconsistent object ordering"
   else throw "inconsistent dependency aliases"
  else throw "incompatible dependency"

variable {root : Source} {libs : List Source} {policy : Policy} {rw : Rewrites}

def Group.objects (g : Group root libs policy rw) := orderedObjects (g.main::g.files) g.order

theorem Group.shared (g : Group root libs policy rw) {o : Dso} (ho : o ∈ g.files) :
    o.src.elfType = 3 ∧ o.dir.pie = false := by
  have valid := List.all_eq_true.mp g.compatible o ho
  simp [Source.library] at valid
  exact valid.2

def Group.after (g : Group root libs policy rw) (o : Dso) (calls : List Request) : State :=
  let syms := scopeOf g.objects
  calls.foldl (fun st r => (invoke policy syms o st r).2) (start policy syms o)

/-- Every successful group check validates mandatory and optional
version needs before any call. At every prefix, a call to any declared
PLT slot has the same target as resolving that reference from scratch. -/
theorem group_sound (g : Group root libs policy rw) :
    Discovery (selectedNode rw g.main) (g.files.map (selectedNode rw)) g.order ∧
    g.objects.map (fun o => o.node.soname) = g.order ∧
    ∀ o ∈ g.objects, Indexed o ∧ number o.src.bytes 18 2 = 62 ∧ resolverHeader policy o ∧
      needsMet policy.strict rw g.objects o ∧
      ∀ calls, Valid policy (scopeOf g.objects) o (g.after o calls) ∧
        ∀ p s, Request.mk p (.jump s) ∈ o.rs →
          (invoke policy (scopeOf g.objects) o (g.after o calls) ⟨p,.jump s⟩).1 =
            (resolveWith policy.dynamicWeak (scopeOf g.objects) s).map (· % 2^64) := by
  refine ⟨discover_sound g.discovery,g.exactOrder,?_⟩
  intro o ho
  have ok : acceptable policy rw g.objects o := List.all_eq_true.mp g.valid o ho
  simp only [acceptable,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨indexed o,ok.1.1.1.2,ok.1.1.2,ok.1.2,?_⟩
  intro calls
  have valid := history ok.2 calls
  exact ⟨valid,fun _ _ h => target valid h⟩

/-- Every complete GNU_RELRO page in every reachable object keeps
its post-relocation bytes through all modeled binding histories. -/
theorem relro_stable (g : Group root libs policy rw) (o : Dso) (ho : o ∈ g.objects)
    {s : Mapping.Segment} (hs : s ∈ o.dir.ss) (kind : s.kind = 0x6474e552) (calls : List Request) :
    let (p,n) := protectedPages o.src.bias s
    Store.read (g.after o calls).mem p n = Store.read (g.after o []).mem p n := by
  have ok : acceptable policy rw g.objects o := List.all_eq_true.mp g.valid o ho
  simp only [acceptable,Bool.and_eq_true] at ok
  have range := List.all_eq_true.mp ok.1.1.1.1 s hs
  simp [kind] at range
  exact stableRange (scopeOf g.objects) range calls

theorem eager_resolved (g : Group root libs policy rw) (o : Dso) (ho : o ∈ g.objects)
    (now : eager policy o.dir.ts) (p : Nat) (s : Symbol)
    (hr : Request.mk p (.jump s) ∈ o.rs) :
    ∃ v, ResolvedWith policy.dynamicWeak (scopeOf g.objects) s v ∧
      peek 8 (g.after o []).mem p = v % 2^64 := by
  have row := ((group_sound g).2.2 o ho).2.2.2.2 []
  have got := row.1.rows _ hr
  have wait : (g.after o []).pending p = false := by simp [Group.after,start,now]
  simpa only [startup,wait,Bool.false_eq_true,ite_false,Value] using got

/-- Exact address stored at any PLT slot after any finite call history.
Pending uses the rebased initial GOT word. A successfully resolved
address is cached exactly when eager mode or a demand required it. -/
theorem slot_word (g : Group root libs policy rw) (o : Dso) (ho : o ∈ g.objects)
    (p : Nat) (s : Symbol) (hr : Request.mk p (.jump s) ∈ o.rs)
    (calls : List Request) :
    peek 8 (g.after o calls).mem p =
      if eager policy o.dir.ts = false ∧
        (resolveWith policy.dynamicWeak (scopeOf g.objects) s = none ∨
          Request.mk p (.jump s) ∉ calls)
      then (o.src.bias + peek 8 o.mem p) % 2^64
      else (resolveWith policy.dynamicWeak (scopeOf g.objects) s).getD 0 % 2^64 := by
  have ok : acceptable policy rw g.objects o := List.all_eq_true.mp g.valid o ho
  have valid := (((group_sound g).2.2 o ho).2.2.2.2 calls).1
  have got := valid.rows _ hr
  have wait := pending_exact ((Bool.and_eq_true _ _).mp ok).2 hr calls
  change (g.after o calls).pending p = true ↔ _ at wait
  simp only [← wait]
  cases h : (g.after o calls).pending p with
  | true =>
    simpa only [startup,h,ite_true,Value] using got
  | false =>
    simp only [startup,h,Bool.false_eq_true,ite_false,Value,← resolveWith_iff] at got
    obtain ⟨v,hv,eq⟩ := got
    simpa [hv] using eq

end Relr.Dynamic.Lazy
