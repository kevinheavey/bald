import Batteries.Tactic.OpenPrivate
import DriverRefusalTablesRead

/-! Specialize the Returns budget, scan and diagnostic proofs to the
guarded read. Their public lemmas require all of Tables, including an
unreachable disposition call. Keep the translated functions and all
worklist and formatting obligations unchanged. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalTables
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive DriverDiagnosticRoom
open bald_input_types (ObjectFile)
open DriverProductionRefusal DriverRefusalRows DriverRefusalReturns
open DriverRefusalWeak (ResultForPair Boundary)
open DriverReadJoin (Reader)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {r : Reader ρ α} {j : Job σ} {p : BaldStage.Program α} {a : Access σ}

open DriverRefusalWeak
open bald_args_diagnostics (ResolveError Diagnostics)
open private ok_split candidate_is from CollectedUses
open private policy from DriverPositiveDiag

private theorem elsewhere (t : InputsFor r p a j) {k : Nat} {o : ObjectFile (σ := σ)}
    (here : j.args.files.val[k]? = some o) (i : Nat) (inside : i < o.sections.val.length)
    (other : k ≠ 0 ∨ i ≠ 1) : rows a.toIteratorLaws o i = [] := by
  have eq : (bald_undefined_collect.numbered i).val = i := by
    have := o.sections.property
    change (BitVec.ofNat _ i).toNat = i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  simpa only [eq] using (DriverRefusalTables.other t.parsed t.handoff k o here (bald_undefined_collect.numbered i)
    (by rw [eq];exact inside) (by rw [eq];exact other)).2

theorem exactCount (t : InputsFor r p a j) (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (two : j.args.files.val.length = 2) :
    (j.args.files.val.map (fileCount (rows a.toIteratorLaws))).sum = 1 := by
  obtain ⟨x,y,pair⟩ := List.length_eq_two.mp two
  have src := h.ref.source.atFile
  rw [h.file,pair] at src
  have eq : x = h.ref.source.obj := Option.some.inj src
  subst x
  have second : fileCount (rows a.toIteratorLaws) y = 0 := by
    unfold fileCount records
    apply List.length_eq_zero_iff.mpr
    apply List.flatMap_eq_nil_iff.mpr
    intro i mem
    exact elsewhere (k := 1) t (by rw [pair];rfl) i
      (by have := List.mem_range'_1.mp mem;omega) (.inl (by decide))
  obtain ⟨_,_,pos,_,_,⟨_,_,_,_,_,_,code,raw⟩,_⟩ := same
  have bound := (List.getElem?_eq_some_iff.mp site.atSection).1
  rw [pos] at bound
  change 1 < _ at bound
  have first : fileCount (rows a.toIteratorLaws) h.ref.source.obj = 1 := by
    unfold fileCount records
    obtain ⟨n,len⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h.ref.source.obj.sections.val.length by omega)
    have tail : (List.range' 2 n).flatMap (rows a.toIteratorLaws h.ref.source.obj) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i mem
      have := List.mem_range'_1.mp mem
      exact elsewhere (k := 0) t (by rw [pair];rfl) i (by omega) (.inr (by omega))
    have zero := elsewhere (k := 0) (o := h.ref.source.obj) t (by rw [pair];rfl) 0
      (by omega) (.inr (by decide))
    rw [len,Nat.add_comm]
    simp [List.range',zero,tail,← raw,code]
  simp [pair,first,second]

theorem countBound (t : InputsFor r p a j) (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (two : j.args.files.val.length = 2) :
    (j.args.files.val.map (fileCount (rows a.toIteratorLaws))).sum ≤ 1 :=
  (exactCount t h same two).le

theorem location (t : InputsFor r p a j)
    (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (two : j.args.files.val.length = 2)
    (marks : Slice Bool) (b : Bool) (size : marks.val.length = j.res.globals.val.length)
    (set : marks.val[(show Std.U32 from h.id).val]? = some true) :
    ∃ first dead all l, collect .alone (scan j marks b) = ok (first,dead,all) ∧
      look first h.id = some position.1 ∧ look all h.id = some l ∧ l.sites.val = [position] ∧
      l.count.val = 1 := by
  have room' := DriverDiagnosticRoom.room (inputs := j.args) (rows := rows a.toIteratorLaws) h.strict.gnu (fun o _ => decoded a.toIteratorLaws o)
    ((countBound t h same two).trans (by scalar_tac)) j.res.globals.deref j.res.file_globals.deref
  have head := site.atMask
  rw [h.file] at head
  obtain ⟨⟨first,dead,all⟩,run,files,read,joinedRun⟩ := collectReturn
    (inputs := scan j marks b) .alone (mask t.adapter) h.strict.script two ⟨_,head⟩
    (guardedRead t h same marks b size) (fun files => room' marks b true none files)
  let u := used h.strict site (decoded _ _) (beyond a.toIteratorLaws _)
  let z := scan j marks b
  obtain ⟨out,here,ran⟩ := read.2 _ _ u.is_file
  have zero : u.file = 0 := h.file
  have num : (numbered u.file).val = u.file := by rw [zero]; rfl
  have search : names_candidate (scan j marks b).file_globals (scan j marks b).candidate (numbered u.file) = ok true := by
    have copy := ran
    unfold file_references at copy
    obtain ⟨_,found,_⟩ := ok_split copy
    rw [found,searched found (by rw [num]; exact u.names.is_globals)
      (List.mem_of_getElem? u.names.is_global) set]
  have drop : droppable z = ok none := by
    simp [droppable,z,seen,h.strict.script,core.option.Option.filter]
  have hit := uses_found (inputs := z) h.strict.gnu u.readable ran search u.inside
    (u.placed marks b none drop) u.reads u.mem
    (candidate_is (inputs := z) h.strict.gnu (by rw [num]; exact u.names) set)
  have member := in_joined (n := 0) here hit
  have pos : (numbered (0+u.file),u.sec,u.relocation.r_offset) = position := by
    change (numbered (0+u.file),site.sec,site.relocation.r_offset) = _
    rw [zero,same.2.2.1,same.2.2.2.1]
    rfl
  rw [pos] at member
  obtain ⟨live,l,atL,one,count⟩ := oneLocation (inputs := z) h.strict.gnu
    (fun o _ => decoded a.toIteratorLaws o) (countBound t h same two) read joinedRun member
  exact ⟨_,_,_,_,run,live,atL,one,count⟩

theorem serial (t : InputsFor r p a j) (w : Work j) (calls : Primitives j)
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
  obtain ⟨first,dead,all,l,collected,live,placed,sites,_⟩ := location t h same two marks.deref b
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

theorem guardedReport (t : InputsFor r p a j) (w : Work j) (calls : Primitives j) (empty : j.args.require_defined.val = []) :
    ∃ e back, j.call = ok (.Err e,j.res,back) := by
  obtain ⟨h,⟨site,same⟩,_⟩ := DriverRefusalJoined.localRow t.reached t.handoff t.pair
  obtain ⟨u,v,both,_⟩ := t.reached
  have two : j.args.files.val.length = 2 := by rw [t.handoff.same.files,both]; rfl
  obtain ⟨cs,es,chosen,diag,one⟩ := serial t w calls h same two
  obtain ⟨_,contains⟩ := policy j.args.unresolved
  have req := calls.required _ j.res j.diagnostics empty
  obtain ⟨text,formatted⟩ := calls.formatError es one
  obtain ⟨e,wrapped⟩ := calls.wrap text
  have nonempty : alloc.vec.Vec.is_empty es = ok false := by
    have ne : es.val ≠ [] := by intro eq; rw [eq] at one; contradiction
    simp [alloc.vec.Vec.is_empty,ne]
  unfold choose at chosen
  refine ⟨e,fun later => { j.res with file_globals := later.file_globals },?_⟩
  simp only [Job.call,diagnose_live_undefined,lift,bind_ok,contains,h.strict.gnu,h.strict.final,
    t.handoff.same.fixed,t.handoff.same.exe,Bool.false_eq_true,ite_false,chosen,req,diag,uncurry,
    nonempty,formatted,wrapped]

#print axioms exactCount
#print axioms location
#print axioms serial
#print axioms guardedReport
end LinkReference.Equivalence.DriverRefusalTables
