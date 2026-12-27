import DriverDiagLiveUse
import DriverRefusalReturnsConclude

/-! The live GNU verdict loop for a single ordinary file reference.
The name borrow and byte search are foreign in this extraction. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagLive bald_undefined_collect
open bald_input_types (GlobalId FileId)
open bald_resolve_types (Global StrongReference)
open bald_undefined_references (Locations)
open std.collections.hash.map (HashMap)
open std.collections.hash.set (HashSet)

namespace LinkReference.Equivalence.DriverRefusalReturns
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem fileVerdict (gc shared versioned gone : Bool) (file : Std.Usize) (f : FileId) :
    verdict.judge ⟨false,gc,shared,.Default,.Fail⟩ ⟨0#u8,versioned,false⟩
      ⟨some file,gone⟩ (some (.File f)) = ok (.Undefined (.File f) .Fail) := by
  cases shared <;> cases versioned <;> simp [verdict.judge,verdict.DiagnosticOrigin.from_reference,
    core.option.Option.is_none,bald_args_elf.UndefAction.diagnostic]

private theorem fetch {V : Type} (m : HashMap GlobalId V) (k : GlobalId) :
    HashMap.get (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq m k = ok (look m k) :=
  HashMap.get.spec (core.borrow.Borrow.Blanket _) _ m k id (fun _ _ => rfl) (fun _ => rfl)

private theorem unignored (text : Slice Std.U8) :
    is_ignored (Slice.new _) text = ok false := by
  unfold is_ignored
  simp only [core.slice.Slice.iter,bind_ok,core.slice.iter.IteratorSliceIter.any,
    core.iter.traits.iterator.Iterator.any.default,core.iter.traits.iterator.Iterator.find.default]
  rw [loop.eq_1]
  simp [LoopRounds.noItem (Slice.new String) 0 rfl]

private abbrev Item := GlobalId × Option StrongReference × Std.U8

private def stop : alloc.vec.into_iter.IntoIter Item := alloc.vec.Vec.new _
private theorem stopped : alloc.vec.into_iter.IteratorIntoIter.next stop = ok (none,stop) := rfl
private theorem singleStep (cs : alloc.vec.Vec Item) {x} (one : cs.val = [x]) :
    alloc.vec.into_iter.IteratorIntoIter.next cs = ok (some x,stop) := by
  have rep : cs = alloc.vec.Vec.from [x] (by simp; scalar_tac) := alloc.vec.Vec.ext _ _ one
  rw [rep]
  rfl

variable {inputs : UndefinedDiagnosticInputs (σ := σ)} {globals : Slice (Global (σ := σ))}
  {k : GlobalId} {f : FileId} {g : Global (σ := σ)} {text : Slice Std.U8} {opt : Option Std.Usize}
  {referenced : HashMap GlobalId Std.Usize} {locations : HashMap GlobalId Locations}
  {file : Std.Usize} {l : Locations}

private theorem finishVerdict (p : Strict inputs) (cs : alloc.vec.Vec Item)
    (singleton : cs.val = [(k,some (.File f),0#u8)])
    (here : globals.val[(show Std.U32 from k).val]? = some g) (rank : g.rank = 0#u8)
    (spelling : bald_global_name.ShortBytes.get (σ := σ) g.name = ok text)
    (find : bald_byte_search.find (σ := σ) 64#u8 text = ok opt)
    (live : look referenced k = some file) (placed : look locations k = some l)
    (diagnostics strong errors) (discarded : HashSet GlobalId) (lc) {m out}
    (call : messages.ordinary (σ := σ) ⟨diagnostics,inputs.files,globals,lc,false⟩
      ⟨k,g,some l,true,.File f,.Fail⟩ m = ok out) :
    diagnose_undefined_loop1 cs diagnostics globals inputs.files inputs.ignore_unresolved strong errors
      referenced discarded locations lc inputs.ld_lld inputs.ld_lld inputs.gc_sections inputs.shared
      inputs.unresolved inputs.undef_action m = ok (strong,errors,out) := by
  have read : Slice.index_usize globals (UScalar.cast .Usize k) = ok g := indexed (by simpa using here)
  have contains := HashSet.contains.spec (core.borrow.Borrow.Blanket GlobalId)
    GlobalId.Insts.CoreCmpEq discarded k id (fun _ _ => rfl) (fun _ => rfl)
  rw [p.ignored,p.gnu,p.unresolved,p.action]
  unfold diagnose_undefined_loop1
  erw [LoopRounds.more (y := (stop,strong,errors,out)) (by
    simp only [diagnose_undefined_loop1.body,singleStep cs singleton,bind_ok,uncurry,GlobalId.index,read,
      bald_resolve_types.RANK_UNDEF,rank,bne_self_eq_false,Bool.false_eq_true,ite_false,
      fetch,live,core.option.Option.copied,Global.impl.name,spelling,find,unignored,contains,
      fileVerdict,placed,core.option.Option.is_some,Option.isSome_some,call])]
  exact LoopRounds.last (by simp only [diagnose_undefined_loop1.body,stopped,uncurry,bind_ok])

theorem verdictReturn {site : Site} (p : Strict inputs) (cs : alloc.vec.Vec Item)
    (singleton : cs.val = [(k,some (.File f),0#u8)])
    (here : globals.val[(show Std.U32 from k).val]? = some g) (rank : g.rank = 0#u8)
    (spelling : bald_global_name.ShortBytes.get (σ := σ) g.name = ok text)
    (find : bald_byte_search.find (σ := σ) 64#u8 text = ok opt)
    (live : look referenced k = some file) (placed : look locations k = some l)
    (one : l.sites.val = [site]) (diagnostics strong errors) (discarded : HashSet GlobalId) (lc) :
    ∃ m out, messages.Messages.Insts.CoreDefaultDefault.default = ok m ∧
      diagnose_undefined_loop1 cs diagnostics globals inputs.files inputs.ignore_unresolved strong errors
        referenced discarded locations lc inputs.ld_lld inputs.ld_lld inputs.gc_sections inputs.shared
        inputs.unresolved inputs.undef_action m = ok (strong,errors,out) ∧ OnePending out site k := by
  let m : messages.Messages := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  obtain ⟨out,call,queue⟩ := ordinaryReturn (σ := σ) (c := ⟨diagnostics,inputs.files,globals,lc,false⟩)
    (u := ⟨k,g,some l,true,.File f,.Fail⟩) (m := m) rfl rfl rfl rfl one ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨m,out,?_,finishVerdict p cs singleton here rank spelling find live placed diagnostics strong
    errors discarded lc call,queue⟩
  simp [messages.Messages.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,m]

#print axioms verdictReturn
end LinkReference.Equivalence.DriverRefusalReturns
