import DriverRefusalReturnsScan
import DriverRefusalReturnsVerdict

/-! The ordinary GNU path through the mask, collector, verdict and
pending-message loops. Formatting laws concern just the one PC32 site. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive
open DriverProductionRefusal DriverRefusalRows DriverRefusalWeak
open bald_args_diagnostics (ResolveError Diagnostics)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {σ α : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  {j : Job σ} {a : Access σ} {p : BaldStage.Program α}

abbrev Omitted (σ : Type) [Foreign σ] :=
  core.cell.once.OnceCell (σ := σ) (std.collections.hash.set.HashSet (Slice Std.U8))

abbrev context (j : Job σ) (lc : bald_undefined_references.lines.LineCache (σ := σ)) (oc : Omitted σ) :
    messages.Context (σ := σ) :=
  ⟨j.diagnostics,j.args.files,j.res.globals.deref,lc,j.args.ld_lld,oc⟩

/-- The opaque functions are required to return, with no constraint
on rendered text, the byte search answer or the anyhow payload. -/
structure Primitives (j : Job σ) : Prop where
  required : DriverPositiveDiag.EmptyRequired σ
  cache : ∃ lc oc, bald_undefined_references.lines.LineCache.new (σ := σ) false = ok lc ∧
    core.cell.once.OnceCell.new (σ := σ) (std.collections.hash.set.HashSet (Slice Std.U8)) = ok oc ∧
    ∀ (k : Nat) g, j.res.globals.val[k]? = some g → ¬ DriverPositiveDiag.Quiet g →
      PrintCalls (context j lc oc) position g
  find : ∀ bytes, ∃ answer, bald_byte_search.find (σ := σ) 64#u8 bytes = ok answer
  formatError : ∀ es : alloc.vec.Vec ResolveError, es.val.length = 1 →
    ∃ text, Diagnostics.undefined_errors j.diagnostics es false = ok text
  wrap : ∀ text : String, ∃ e, bald_error.resolution (σ := σ)
    (core.convert.IntoFrom (core.convert.FromSame String)) text = ok e

theorem ordinary (t : Tables j a) (w : Work j) (calls : Primitives j)
    (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site) (two : j.args.files.val.length = 2) :
    ∃ cs es, choose j = ok cs ∧ diagnose_undefined .alone j.diagnostics cs
      j.res.globals.deref j.res.file_globals.deref j.args j.res.strong_dynamic_references
        (alloc.vec.Vec.new ResolveError) = ok (j.res.strong_dynamic_references,es) ∧
      es.val.length = 1 := by
  obtain ⟨cs,f,g,ran,one,here,rank,clean⟩ := selectOne h w
  obtain ⟨x,slot,_,weak,_,high⟩ := h.chosen
  have eq : x = g := Option.some.inj (slot.symm.trans here)
  subst x
  have loud : ¬ DriverPositiveDiag.Quiet g := by
    intro quiet
    rw [quiet rank weak] at high
    contradiction
  have atG : j.res.globals.deref.val[(show Std.U32 from h.id).val]? = some g := by
    simpa [alloc.vec.Vec.deref] using here
  have valid : ∀ c ∈ cs.val, (show Std.U32 from c.1).val < j.res.globals.deref.len.val := by
    rw [one]
    simpa using (List.getElem?_eq_some_iff.mp atG).1
  obtain ⟨initial,it,marks,i,b,rest,made,start,looped,len,begin_,any⟩ :=
    masks j.res.globals.deref.len cs valid
  have bit := marked (cs := cs) (c := (h.id,some (.File f),0#u8))
    (by rw [one]; exact List.mem_cons_self) start looped
  obtain ⟨first,dead,all,l,collected,live,placed,sites,_⟩ := singleSite t h same two marks.deref b
    (by simpa [alloc.vec.Vec.deref] using len) (by simpa [alloc.vec.Vec.deref] using bit)
  obtain ⟨lc,oc,created,fresh,printer⟩ := calls.cache
  have printer := printer _ _ here loud
  obtain ⟨bytes,_,_,_,_,_,spelling,_⟩ := printer.render
  obtain ⟨_,search⟩ := calls.find bytes
  obtain ⟨m,out,initialM,verdict,queue⟩ := verdictReturn h.strict cs one atG rank spelling search
    live placed sites j.diagnostics j.res.strong_dynamic_references (alloc.vec.Vec.new _) dead lc oc
  obtain ⟨es,done_,size⟩ := concludeReturn (g := h.id) printer h.strict.gnu atG clean queue
    (errors := alloc.vec.Vec.new _) rfl
  have nonempty : alloc.vec.Vec.is_empty cs = ok false := by simp [alloc.vec.Vec.is_empty,one]
  have cache : bald_undefined_references.lines.LineCache.new (σ := σ) j.args.ld_lld = ok lc := by
    rw [h.strict.gnu]; exact created
  have into : alloc.vec.IntoIteratorVec.into_iter cs = ok (show alloc.vec.into_iter.IntoIter MaskItem from cs) := rfl
  refine ⟨_,_,ran,?_,size⟩
  unfold scan seen at collected
  unfold context at done_
  have ignored : ignored_names (σ := σ) j.args.ignore_unresolved = ok none := by
    rw [h.strict.ignored]
    have empty : (Slice.new String).val = [] := rfl
    simp [ignored_names,core.slice.Slice.is_empty,empty]
  simp only [diagnose_undefined,nonempty,Bool.false_eq_true,ite_false,bind_ok,made,start,
    looped,begin_,any,uncurry,collected,cache,fresh,ignored,initialM,into]
  refine (bind_ok _ _).trans ?_
  simp only [verdict,uncurry,bind_ok,done_]

#print axioms ordinary
end LinkReference.Equivalence.DriverRefusalReturns
