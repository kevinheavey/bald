import LinkHistoryClientsFailure
import LinkHistoryClientsElf
import LinkReferenceDynamicRuntimeReplacementProofs
import LinkReferenceDynamicRuntimeInitializerProofs
import LinkReferenceDynamicRuntimeRoutineProofs
import LinkReferenceDynamicRuntimeAgreed
import LinkReferenceDynamicRuntimeLibraryTlsProofs

/-! Recover the two *current* closures, their application certificates
and the physical replacements under any sequence of other edits. -/
namespace LinkHistoryClients.Elf
open LinkDelta.Dynamic
open LinkReference.Dynamic LinkReference.Dynamic.RuntimeCompare
open LinkObjects (bind_read)

def Supplies (fs : Files) (ks : List Nat) (bs : List ByteArray) :=
  bs.length = ks.length ∧ ∀ (i : Nat) k, ks[i]? = some k → ∃ b, bs[i]? = some b ∧ fs k = some b

def Uses (c : Client) (fs : Files) (i : Inputs) :=
  Supplies fs c.direct i.direct ∧ Supplies fs c.runtime i.runtime

private theorem supplies {c : Client} {fs : Files} {ks : List Nat} {bs : List ByteArray}
    (subset : ∀ k ∈ ks, k ∈ c.keys)
    (read : ks.mapM (readLibraryAt (c.scope fs)) = .ok bs) : Supplies fs ks bs := by
  obtain ⟨len,each⟩ := Relr.Dynamic.Dir.mapped read
  refine ⟨len,?_⟩
  intro i k index
  obtain ⟨b,pos,h⟩ := each _ _ index
  have used := subset k (List.mem_of_getElem? index)
  refine ⟨b,pos,?_⟩
  simp only [readLibraryAt,Recipe.scope,used,↓reduceIte] at h
  cases file : fs k <;> rw [file] at h <;> cases h
  rfl

theorem uses {c : Client} {fs : Files} {i : Inputs}
    (read : inputs c (c.scope fs) = .ok i) : Uses c fs i := by
  unfold inputs at read
  obtain ⟨_,direct,read⟩ := bind_read read
  obtain ⟨_,extra,read⟩ := bind_read read
  cases read
  exact ⟨supplies (fun _ h => List.mem_append_left _ h) direct,
    supplies (fun _ h => List.mem_append_right _ h) extra⟩

structure Live (s : Directory Source) (c : Client) where
  a : ByteArray
  b : ByteArray
  l : Inputs
  r : Inputs
  task : Task
  first : s.files.reference c.dst = some a
  second : s.files.native c.dst = some b
  left : Uses c s.files.reference l
  right : Uses c s.files.native r
  computed : prepare c.job l = .ok task
  linked : task.target.fresh = .ok a
  checked : Checked l r a b task
  interface : c.job.mode ≠ .startup → Nonempty (LinkHistoryLookup.Signature a b)

variable {s : Directory Source} {c : Client}

theorem live (ok : Consistent policy s) (member : c ∈ s.live) : Nonempty (Live s c) := by
  obtain ⟨a,b,first,second,linked,compared⟩ := current ok member
  simp only [policy] at compared
  obtain ⟨l,left,h⟩ := bind_read compared
  obtain ⟨r,right,h⟩ := bind_read h
  obtain ⟨t,computed,h⟩ := bind_read h
  obtain ⟨view,_,h⟩ := bind_read h
  obtain ⟨signature,_,_⟩ := bind_read h
  refine ⟨a,b,l,r,t,first,second,uses left,uses right,computed,?_,view,signature.down⟩
  simp only [Recipe.edit,policy,rebuild,fresh,left] at linked
  change ((prepare c.job l >>= fun t => pure t.target) >>= Target.fresh) = .ok a at linked
  rw [computed] at linked
  exact linked

/-- Subsequent caller edits at other paths and provider replacements
leave *both* physical clients fixed. The graph and binding proofs now
refer to the new dependencies, with no assumption about future checks. -/
theorem incumbent (ok : Consistent policy s) (member : c ∈ s.live)
    {xs : List (Change Source)} (untouched : ∀ e ∈ xs, c.dst ≠ e.recipe.dst) :
    let t := run policy true s xs
    ∃ view : Live t c, s.files.reference c.dst = some view.a ∧
      s.files.native c.dst = some view.b := by
  obtain ⟨remains,l,r,_⟩ := survives ok member untouched
  obtain ⟨view⟩ := live (history ok xs).1 remains
  exact ⟨view,l.symm.trans view.first,r.symm.trans view.second⟩

private theorem sameFiles {xs ys : List ByteArray}
    (eq : xs.map ByteArray.data = ys.map ByteArray.data) : xs = ys := by
  have h := congrArg (List.map ByteArray.mk) eq
  simpa [List.map_map,Function.comp_def] using h

variable {x : Subject} {l r : Inputs} {a b : ByteArray}

theorem Runtime.physical (h : Runtime x l r a b) :
    h.program.reference = a ∧ h.program.application.inputs = r.all ∧
    Application.runtimeOnly (Application.original x) = l.runtime ∧
    Application.runtimeOnly h.program.application.other = r.runtime :=
  ⟨congrArg ByteArray.mk h.current,sameFiles h.supplied,sameFiles h.first.2.2.2,
    sameFiles h.second.2.2.2⟩

theorem Runtime.indirect (h : Runtime x l r a b) (align : l.direct.length = r.direct.length)
    (extra : r.runtime ≠ []) :
    let other := h.program.application.other
    other.direct = (Application.original x).direct ∧
    other.modules.map (·.name) = (Application.original x).modules.map (·.name) ∧
    ∃ ns ms, Application.identities r.runtime = .ok ns ∧
      Application.identities l.runtime = .ok ms ∧ ns.Perm ms := by
  have length := h.first.2.1.trans align
  have more : (Application.original x).direct.length < h.program.application.inputs.length := by
    rw [length,h.physical.2.1,Inputs.all,List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr extra)
  obtain ⟨same,ids,_,names⟩ := Application.runtimeReplaced h.program.application more
  simp only [h.physical.2.1,length,Inputs.all,List.drop_left,h.physical.2.2.1] at names
  exact ⟨same,ids,names⟩

theorem Runtime.privateTls (h : Runtime x l r a b) :
    let g := h.program.application
    Application.PrivateTls.Preserved g.left.libs g.right.libs ∧
    Application.PrivateTls.Preserved g.right.libs g.left.libs :=
  Application.PrivateTls.both h.program.application

open Application.Initializers in
theorem Runtime.callbacks (h : Runtime x l r a b) :
    let g := h.program.application
    (sites g.left).length = (sites g.right).length ∧
    ∀ (i : Nat) s, (sites g.left)[i]? = some s →
      ∃ t k, (sites g.right)[i]? = some t ∧ Resolved g.left s k ∧ Resolved g.right t k :=
  sameCallbacks h.program.application

open Application.Routines in
/-- Each private constructor and finalizer of a replaced DSO still has
a corresponding target at that very slot. Both pointers are installed
at the appropriate bases, even after any legal lazy calls. -/
theorem Runtime.slots (h : Runtime x l r a b) :
    let g := h.program.application
    ∀ (i : Nat) o, (providers g.left)[i]? = some o →
      ∃ t, (providers g.right)[i]? = some t ∧ o.dir.soname = t.dir.soname ∧
      (o.src.bytes ≠ t.src.bytes → ∀ rs, Relr.Dynamic.Runtime.records o = .ok rs →
        ∀ (init : Bool) (j : Nat) z, (Application.Routines.slots ⟨o,rs⟩ init)[j]? = some z →
          z.kind = 8 → ∃ ts d, Relr.Dynamic.Runtime.records t = .ok ts ∧
            (Application.Routines.slots ⟨t,ts⟩ init)[j]? = some d ∧
            Corresponds ⟨o,rs⟩ ⟨t,ts⟩ z.addend d.addend ∧
            WordAt g.left.batches.flatten o z ∧ WordAt g.right.batches.flatten t d) := by
  intro g i o left
  obtain ⟨t,right,eq⟩ := sameProvider g left
  refine ⟨t,right,eq.1,?_⟩
  intro changed rs rows init j z slot kind
  exact loadedPair g left right changed rows slot kind

theorem Live.replaced (v : Live s c) (h : Runtime x v.l v.r v.a v.b) (more : c.runtime ≠ []) :
    let other := h.program.application.other
    other.direct = (Application.original x).direct ∧
    other.modules.map (·.name) = (Application.original x).modules.map (·.name) ∧
    ∃ ns ms, Application.identities v.r.runtime = .ok ns ∧
      Application.identities v.l.runtime = .ok ms ∧ ns.Perm ms := by
  apply h.indirect (v.left.1.1.trans v.right.1.1.symm)
  intro empty
  have len := v.right.2.1
  rw [empty,List.length_nil] at len
  exact more (List.length_eq_zero_iff.mp len.symm)

run_cmd do
  for name in [``uses,``live,``incumbent,``Runtime.physical,``Live.replaced,``Runtime.slots,
      ``Runtime.callbacks,``Runtime.privateTls,``LinkHistoryClients.downstream] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryClients.Elf
