import DriverScanPrepareExtractMir

/-! The projections here are those of DriverProductionFlags.policy,
DriverProductionFlags.Reached.built and DriverScanSeeds.context, options,
start and seed. Files, resolution and Par are fixed in the arbitrary
builder, as in the MIR call with _1, _2 and _4. This proof does not
implement the builder, or assume anything about the bits it produces. -/
namespace LinkReference.Equivalence.DriverScanPrepareExtract

/-- At bb168 the length has been taken. Only non-shared outputs with
DSOs can reach either source of names. In particular no property of the
cache or the result of batch_lookup is needed on the ordinary path. -/
theorem exportSource (shared empty cacheEmpty : Bool) :
    exportLookup shared empty cacheEmpty =
      (if shared || empty then none else some (if cacheEmpty then .batch else .cache)) := by
  cases shared <;> cases empty <;> cases cacheEmpty <;> rfl

theorem emptyBypass (cacheEmpty : Bool) : exportLookup false true cacheEmpty = none := rfl

/-- Both the direct and held paths return the scan_file result verbatim,
including an error, on normal return from the diagnostic operations.
The held context has its own diagnostic sink. -/
theorem warningDispatch {α : Type} (scan : ScanCall α) (c : Common × X86)
    (elf32 report diagnostics messagesEmpty : Bool) :
    perFileWithWarnings scan c elf32 report diagnostics messagesEmpty =
      scan c elf32 report (report && diagnostics) diagnostics := by
  cases report <;> cases messagesEmpty <;> rfl

/-- Observe only the inputs used by the x86-64 dispatch slice. -/
def dispatchFields : ScanCall (Option (Bool × List Bool × Bool)) :=
  fun pair elf32 _ _ _ => dispatch pair elf32

def perFile (c : Common × X86) (elf32 : Bool) :=
  perFileWithWarnings dispatchFields c elf32 false false true

theorem warningIndependent (c : Common × X86) (elf32 report diagnostics messagesEmpty : Bool) :
    perFileWithWarnings dispatchFields c elf32 report diagnostics messagesEmpty = perFile c elf32 := by
  rw [warningDispatch]
  rfl

def scanPre (build : Call → List UInt8) (files : List File) (empty : Bool) (a : Args)
    (pie emit relax noOverflow : Bool) (prior : Option Prepared) :=
  (scanPreWithWarnings build files empty a pie emit relax noOverflow prior false false).map Prod.fst

theorem predicate (lld pie : Bool) (f : UInt8) :
    interposes lld pie f =
      ((f &&& 1 != 0) || (!lld && pie && (f &&& 32 != 0))) := by
  unfold interposes
  change (if (f &&& 1 != 0) == false then _ else _) = _
  cases h : (f &&& 1 != 0) <;> cases lld <;> cases pie <;> rfl

private theorem folded (xs : List UInt8) (init : Bool) :
    xs.foldl (step false) init = (init || xs.any (fun f => f &&& 14 == 2)) := by
  induction xs generalizing init with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    change ((init || (f &&& 14 == 2) || false) || _) = _
    simp [Bool.or_assoc]

theorem chunked (xs : List UInt8) :
    (chunks xs).any (chunk false) = xs.any (fun f => f &&& 14 == 2) := by
  induction xs using chunks.induct with
  | case1 => simp [chunks]
  | case2 xs h ih =>
    rw [chunks,dite_eq_right h,List.any_cons,ih,chunk,folded,Bool.false_or,
      ← List.any_append,List.take_append_drop]

/-- The last three arguments of build_global_flags, plus the default
preemption set. The weak TLS switch is distinct from publish_weak. -/
def productionCall (publishWeak : Bool) : Call :=
  ⟨.defaultSet,0,false,!publishWeak,true⟩

variable (build : Call → List UInt8) (files : List File) (w : Option Bool)
  (arch : (files.find? fun f => f.machine != 0).map File.machine = some 62)

include arch in
theorem prepare :
    let flags := build (productionCall (w == some true))
    scanPrepare build files true { dynamicWeak := w } =
      some ⟨.defaultSet,flags,flags.any (fun f => f &&& 1 != 0),
        flags.any (fun f => f &&& 14 == 2),files.any File.hasIfunc⟩ := by
  have test : interposes false false = fun f => f &&& 1 != 0 := by
    funext f
    simp [predicate]
  change (files.find? nonzero).map machine = some 62 at arch
  simp only [scanPrepare,arch,test,chunked]
  cases w with
  | none => rfl
  | some b => cases b <;> rfl

include arch in
theorem firstScanWithWarnings (diagnostics noinhibit emit relax overflow : Bool) :
    let flags := build (productionCall (w == some true))
    let inter := flags.any fun f => f &&& 1 != 0
    scanPreWithWarnings build files true { dynamicWeak := w } false emit relax overflow none diagnostics noinhibit =
      some ((⟨false,true,false,flags,.defaultSet,false,false,files.any File.hasIfunc,inter,false⟩,
        ⟨inter,w == some true,flags.any (fun f => f &&& 14 == 2),false,overflow,true⟩),diagnostics && noinhibit,diagnostics) := by
  simp only [scanPreWithWarnings,prepare build files w arch]
  cases emit <;> cases relax <;> rfl

include arch in
theorem firstScan (emit relax overflow : Bool) :
    let flags := build (productionCall (w == some true))
    let inter := flags.any fun f => f &&& 1 != 0
    scanPre build files true { dynamicWeak := w } false emit relax overflow none =
      some (⟨false,true,false,flags,.defaultSet,false,false,files.any File.hasIfunc,inter,false⟩,
        ⟨inter,w == some true,flags.any (fun f => f &&& 14 == 2),false,overflow,true⟩) := by
  rw [scanPre,firstScanWithWarnings build files w arch]
  rfl

/- Erasure commutes with the actual first scan, including the
diagnostics filter and the choice of held vs direct dispatch. -/
include arch in
theorem firstDispatch (diagnostics noinhibit messagesEmpty emit relax overflow elf32 : Bool) :
    (scanPreWithWarnings build files true {dynamicWeak := w} false emit relax overflow none
      diagnostics noinhibit).bind (fun (c,report,sink) =>
        perFileWithWarnings dispatchFields c elf32 report sink messagesEmpty) =
    (scanPre build files true {dynamicWeak := w} false emit relax overflow none).bind
      (fun c => perFile c elf32) := by
  rw [firstScanWithWarnings build files w arch,firstScan build files w arch]
  exact warningIndependent _ _ _ _ _

#print axioms firstDispatch

theorem needs (c : Common) (x : X86) (fixed : x.pie = false) (elf32 : Bool) :
    scanFileIn c x elf32 =
      some (elf32,[false,c.shared,x.interposable || c.ifuncs,x.noOverflow,x.absolute],
        x.interposable) ∧ filterImports x.interposable = x.interposable := by
  simp only [scanFileIn,fixed]
  cases x.absolute <;> cases x.interposable <;> cases c.ifuncs <;> exact ⟨rfl,rfl⟩

/- From the first prepared scan to link_classes and the capture in
new_demands. The final bit is whether it calls filter_imports. -/
include arch in
theorem firstScanNeeds (emit relax overflow elf32 : Bool) :
    let flags := build (productionCall (w == some true))
    let inter := flags.any fun f => f &&& 1 != 0
    ((scanPre build files true { dynamicWeak := w } false emit relax overflow none).bind
      (fun c => perFile c elf32)).map (fun (wide,args,capture) =>
        (wide,args,filterImports capture)) =
      some (elf32,[false,false,inter || files.any File.hasIfunc,overflow,
        flags.any (fun f => f &&& 14 == 2)],inter) := by
  rw [firstScan build files w arch]
  simp only [Option.bind,perFile,warningDispatch,dispatchFields,dispatch,scanFileX86]
  rw [(needs _ _ rfl elf32).1]
  simp only [beq_self_eq_true,ite_true,Option.map_some]
  have eq (b : Bool) : filterImports b = b := by cases b <;> rfl
  rw [eq]

#print axioms exportSource
#print axioms emptyBypass
#print axioms warningDispatch
#print axioms warningIndependent
#print axioms firstScanWithWarnings
#print axioms predicate
#print axioms firstScanNeeds
#print axioms chunked
#print axioms prepare
#print axioms firstScan
#print axioms needs
end LinkReference.Equivalence.DriverScanPrepareExtract
