import LinkReferenceDynamicChainHandoff

/-! Connect dynamic tags, relocation words, binding histories, observed
constructor identities and the state seen by the raw PIE entry. -/
namespace LinkReference.Dynamic.Compare.Chain.Startup
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Compare.Loaded src files} {o : Member g} {c : Cpu g}
  {xs : List Event} {n : Nat}

def Loaded (o : Member g) (r : Record) :=
  r.node = o.val.node ∧ ∀ (calls : List Request) (ws : List Edit), (∀ e ∈ ws, Approved g e) →
    if o.val.dir.soname = g.main.dir.soname then
      (Lifecycle.ArrayAt o.val (image o calls ws) 32 33 r.pre ∧ Backed o.val 32 r.pre.length) ∧
        r.direct = [] ∧ r.init = []
    else r.pre = [] ∧ r.direct = Lifecycle.direct o.val 12 ∧
      Lifecycle.ArrayAt o.val (image o calls ws) 25 27 r.init ∧ Backed o.val 25 r.init.length

theorem loaded {r} (h : Matches o r) : Loaded o r := by
  obtain ⟨same,h⟩ := h
  refine ⟨same,fun calls ws ok => ?_⟩
  split at h <;> rename_i cond
  · rw [ite_eq_left cond]
    exact ⟨array h.1 calls ok,h.2⟩
  · rw [ite_eq_right cond]
    exact ⟨h.1,h.2.1,array h.2.2 calls ok⟩

theorem target {root : Region g} {p a} (ok : launch root p = .ok a) :
    Located p a ∧ ∃ text, ∀ h, a.area.text (live g h) = .ok text := by
  unfold launch at ok
  split at ok <;> try contradiction
  obtain ⟨area,_,ok⟩ := Dir.bound ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i found
  obtain ⟨text,code,done⟩ := Dir.bound ok
  cases done
  exact ⟨found,text,fun h => by rw [loadedView]; exact code⟩

/-- Even a provider with no constructors remains represented once in
the checked dependency order. All addresses, including local entries,
are actual code positions in the corresponding loaded layout. -/
structure Planned (g : Compare.Loaded src files) (rs : List Record) (as : List (Launch g)) : Prop where
  objects : (rs.map Record.node).Perm (g.objects.map Dso.node)
  order : Silent rs ∨ Lifecycle.Precedes [] (rs.map Record.item)
  tables : ∀ r ∈ rs, ∃ o : Member g, Loaded o r
  sequence : as.map (fun a => (a.key.slot,address a)) = pointers rs
  code : ∀ a ∈ as, Located (a.key.slot,address a) a ∧
    ∃ text, ∀ h, a.area.text (live g h) = .ok text

theorem planned {root : Region g} {as} (ok : plan root = .ok as) :
    ∃ rs, Planned g rs as := by
  unfold plan at ok
  obtain ⟨rs,check,ok⟩ := Dir.bound ok
  obtain ⟨perm,earlier,valid⟩ := schedule_exact check
  have id : ∀ p a, launch root p = .ok a → (a.key.slot,address a) = p := by
    intro p a hit
    have found := (target hit).1
    exact Prod.ext found.1 found.2.2.2.1
  obtain ⟨seq,each⟩ := mapped (a := _root_.id) (d := fun a => (a.key.slot,address a)) id ok
  refine ⟨rs,perm,earlier,?_,by simpa only [List.map_id] using seq,?_⟩
  · intro r hr
    obtain ⟨o,matchObj⟩ := valid r hr
    exact ⟨o,loaded matchObj⟩
  · intro a ha
    obtain ⟨p,_,hit⟩ := each a ha
    rw [id _ _ hit]
    exact target hit

private theorem entryAddress {e p q len : Nat} {msg u}
    (ok : need (e == p+q && p+len < 2^47) msg = .ok u) : p+q = e := by
  simp [need] at ok
  exact ok.1.symm

theorem initialState [Program src files] {m} (ok : start g m = .ok c) :
    Fresh c c.frame ∧ c.frame.area.file.val = g.main ∧
    c.frame.area.base+c.frame.pc = number src.bytes 24 8 ∧ ∃ rs, Planned g rs c.pending := by
  unfold start at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,entry,ok⟩ := Dir.bound ok
  obtain ⟨_,schedule,done⟩ := Dir.bound ok
  cases done
  have address := entryAddress entry
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,address,planned schedule⟩

/-- Starting from the actual loaded state, reach the entry with just
the approved startup writes, then run the remainder to its exit. -/
structure Started [Program src files] (g : Compare.Loaded src files) (xs : List Event) (n : Nat) (t : Cpu g) : Prop where
  initial : ∃ c, (∀ h, start g (live g h) = .ok c) ∧ Prefix g c (before xs) t ∧
    Fresh t c.frame ∧ (∃ rs, Planned g rs c.pending) ∧ xs.filterMap Event.phase = phases c.pending
  entry : t.frame.area.file.val = g.main ∧ t.frame.area.base+t.frame.pc = number src.bytes 24 8
  ready : remaining t = []
  application : ∃ tail, xs = before xs ++ tail ∧ Run g t tail n

theorem starts [Program src files] (ex : Exits g xs n) : ∃ t, Started g xs n t := by
  obtain ⟨c,init,ran⟩ := ex
  obtain ⟨startState,main,pc,hooks⟩ := initialState (init (fun _ => []))
  obtain ⟨t,tail,eq,p,reset,app⟩ := handoff (.inr startState) ran
  refine ⟨t,⟨⟨c,init,p,reset,hooks,?_⟩,?_,(written p).1,tail,eq,app⟩⟩
  · simp [consumed ran,remaining,startState.1]
  · rw [reset.2.1]
    exact ⟨main,pc⟩

theorem state [Program src files] {t : Cpu g} (h : Started g xs n t) (k : Label) :
    (locate (catalog g) k).bind (fun p => t.heap.lookup p) = stored (updates (before xs)) k := by
  obtain ⟨_,init,p,_⟩ := h.initial
  obtain ⟨_,valid,eq⟩ := written p
  rw [eq,empty (init (fun _ => []))]
  exact (lastWrite valid k).symm

/-- Constructor writes agree at entry even when later calls overwrite
those same bytes. Addresses may differ and either layout may bind now. -/
theorem _root_.LinkReference.Dynamic.Compare.Chain.Twin.startup {dst : Source} {others : List Source}
    [Program src files] [Program dst others] {left : Compare.Loaded src files} {right : Compare.Loaded dst others}
    {fuel} (a : Twin left right n fuel) :
    ∃ l r, Started left a.trace n l ∧ Started right a.trace n r ∧
      ∀ k, (locate (catalog left) k).bind (fun p => l.heap.lookup p) =
        (locate (catalog right) k).bind (fun p => r.heap.lookup p) := by
  obtain ⟨_,one,two⟩ := a.exits
  obtain ⟨l,hl⟩ := starts one
  obtain ⟨r,hr⟩ := starts two
  exact ⟨l,r,hl,hr,fun k => by rw [state hl,state hr]⟩

theorem startupAgreement {j : Job} {b : ByteArray} {libs fuel} (a : AgreementAt j b libs n fuel) :
    ∃ l r, Started a.left a.trace n l ∧ Started a.right a.trace n r ∧
      ∀ k, (locate (catalog a.left) k).bind (fun p => l.heap.lookup p) =
        (locate (catalog a.right) k).bind (fun p => r.heap.lookup p) :=
  a.toTwin.startup

end LinkReference.Dynamic.Compare.Chain.Startup
