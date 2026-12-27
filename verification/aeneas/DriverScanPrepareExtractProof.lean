import DriverScanPrepareExtractMir

/-! The projections here are those of DriverProductionFlags.policy,
DriverProductionFlags.Reached.built and DriverScanSeeds.context, options,
start and seed. Files, resolution and Par are fixed in the arbitrary
builder, as in the MIR call with _1, _2 and _4. This proof does not
implement the builder, or assume anything about the bits it produces. -/
namespace LinkReference.Equivalence.DriverScanPrepareExtract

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
theorem firstScan (emit relax overflow : Bool) :
    let flags := build (productionCall (w == some true))
    let inter := flags.any fun f => f &&& 1 != 0
    scanPre build files true { dynamicWeak := w } false emit relax overflow none =
      some (⟨false,true,false,flags,.defaultSet,false,false,files.any File.hasIfunc,inter,false⟩,
        ⟨inter,w == some true,flags.any (fun f => f &&& 14 == 2),false,overflow,true⟩) := by
  simp only [scanPre,prepare build files w arch]
  cases emit <;> cases relax <;> rfl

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
  dsimp only [Option.bind,perFile,dispatch,scanFileX86]
  rw [(needs _ _ rfl elf32).1]
  simp only [beq_self_eq_true,ite_true,Option.map_some]
  have eq (b : Bool) : filterImports b = b := by cases b <;> rfl
  rw [eq]

#print axioms predicate
#print axioms firstScanNeeds
#print axioms chunked
#print axioms prepare
#print axioms firstScan
#print axioms needs
end LinkReference.Equivalence.DriverScanPrepareExtract
