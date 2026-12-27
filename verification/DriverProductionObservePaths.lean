import DriverWitness

/-! Three call sequences admitted by the driver table. The preparation
enters prepare_loaded and selection runs without a GC pipeline. In the
no-group branch of dedup_comdats, beside returns before dedup_linkonce
and followed_away finish the mask. The other forks run left to right,
as in the single-worker joins, with ordinary placement before scanning.

These proofs check paths. The results at the calls, and the conditions
for taking these branches in Rust, are separate obligations. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule
open DriverWitness (follow_within pick)

def beforeBind : List (Atom Call) :=
  [.call .openInputs true,.call .select true,.call .parse true,
   .call .globals true,.call .comdat true,.call .winners true,.call .classify true]

def bindFailure := beforeBind ++ [.call .bind false]

def beforeUndefined := beforeBind ++ [.call .bind true,.call .keepAll true]

def undefinedFailure := beforeUndefined ++ [.call .undefined false]

def success := beforeUndefined ++
  [.call .undefined true,.call .bin true,.call .references true,.call .place true,
   .call .scan true,.call .shape true,.call .frames true,.call .assign true,.call .settled true,
   .call .extent true,.call .contents true,.call .dynamic true,.call .unwind true,
   .call .tables true,.call .headers true,.call .identify true]

private theorem seen {r : Bool} : Fits (some r) r := fun _ h => Option.some.inj h.symm

private theorem wrap {n f g r xs} (path : ⟨[.enter g (some r)],r⟩ ∈ table f)
    (run : Within table n g r xs) : Within table (n+1) f r xs := by
  refine ⟨_,path,rfl,?_⟩
  rw [← List.append_nil xs]
  exact .enter seen run .nil

/-- Choosing the first successful word of prepare would use prepare_raw.
Fix the loaded branch explicitly, including the ordinary select call. -/
private theorem loaded : Within table 32 .prepare true [.call .select true,.call .parse true] := by
  apply wrap (g := .loaded) (by decide)
  apply wrap (g := .population) (by decide)
  exact follow_within (pick := pick) (by decide +kernel)

private theorem route {r : Bool} {es : List Step} {xs : List (Atom Call)}
    (path : ⟨.fork .comdat (some true) (.beside .off) (some true) :: es,r⟩ ∈
      table (.finish .off .nothing))
    (run : Runs (Within table 31) es xs) :
    Returns table .link r ([.call .openInputs true,.call .select true,.call .parse true,
      .call .globals true,.call .comdat true] ++ xs) := by
  let tail : List (Atom Call) := .call .globals true :: .call .comdat true :: xs
  have finish : Within table 32 (.finish .off .nothing) r tail := by
    refine ⟨_,path,rfl,?_⟩
    exact .fork (bs := [.call .comdat true]) (cs := [.call .globals true])
      (ds := [.call .globals true,.call .comdat true]) (as := xs)
      seen seen (follow_within (pick := pick) (by decide +kernel))
      (follow_within (pick := pick) (by decide +kernel)) (.right (.left .nil)) run
  let body : List (Atom Call) := .call .select true :: .call .parse true :: tail
  have expanded : Within table 33 .expandedRun r body := by
    refine ⟨⟨[.enter .prepare (some true),.enter (.finish .off .nothing) (some r)],r⟩,
      by cases r <;> decide,rfl,?_⟩
    refine .enter (as := tail) seen loaded ?_
    rw [← List.append_nil tail]
    exact .enter seen finish .nil
  have inner : Within table 35 .fullExpanded r body :=
    wrap (g := .expanded) (by cases r <;> decide)
      (wrap (g := .expandedRun) (by cases r <;> decide) expanded)
  have full : Within table 36 .full r (.call .openInputs true :: body) := by
    refine ⟨⟨[did .openInputs,.enter .fullExpanded (some r)],r⟩,by cases r <;> decide,rfl,?_⟩
    refine .call seen ?_
    rw [← List.append_nil body]
    exact .enter seen inner .nil
  exact ⟨39,wrap (g := .linkInner) (by cases r <;> decide)
    (wrap (g := .runFull) (by cases r <;> decide)
      (wrap (g := .full) (by cases r <;> decide) full))⟩

private theorem refusal {es : List Step} {xs : List (Atom Call)}
    (path : ⟨.fork (.resolve .off) (some true) (.classify .nothing) (some true) :: es,false⟩ ∈
      table (.run .off .nothing))
    (run : Runs (Within table 30) es xs) : Returns table .link false (beforeBind ++ xs) := by
  let stopped := Atom.call Call.winners true :: .call .classify true :: xs
  have failed : Within table 31 (.run .off .nothing) false stopped := by
    refine ⟨_,path,rfl,?_⟩
    exact .fork (bs := [.call .winners true]) (cs := [.call .classify true])
      (ds := [.call .winners true,.call .classify true]) (as := xs)
      seen seen (follow_within (pick := pick) (by decide +kernel))
      (follow_within (pick := pick) (by decide +kernel)) (.left (.right .nil)) run
  apply route (es := [.enter (.run .off .nothing) (some false)]) (xs := stopped) (by decide)
  rw [← List.append_nil stopped]
  exact .enter seen failed .nil

theorem returnsBind : Returns table .link false bindFailure ∧ Atom.foreign ∉ bindFailure := by
  refine ⟨refusal (es := [.enter .bind (some false)]) (xs := [.call .bind false])
    (by decide) ?_,by decide⟩
  refine .enter (bs := [.call Call.bind false]) (as := []) seen ?_ .nil
  exact ⟨⟨[.call .bind (some false)],false⟩,by decide,rfl,.call seen .nil⟩

theorem returnsUndefined :
    Returns table .link false undefinedFailure ∧ Atom.foreign ∉ undefinedFailure := by
  refine ⟨refusal (es := [.enter .bind (some true),did .keepAll,.call .undefined (some false)])
    (xs := [.call .bind true,.call .keepAll true,.call .undefined false])
    (by decide) ?_,by decide⟩
  refine .enter (bs := [.call Call.bind true]) (as := [.call Call.keepAll true,.call Call.undefined false])
    seen ?_ (.call seen (.call seen .nil))
  apply follow_within (pick := pick)
  decide +kernel

/-- With no dynamic payload, interpreter, IFUNC sections or unwind,
write_sections calls content_side directly. DriverPaths gives that call
the two empty writer events in the same word. -/
private def staticWriter : Fn → Path
  | .sections => ⟨[.enter .contentSide (some true),did .dynamic,did .unwind],true⟩
  | f => pick f

theorem returnsSuccess : Returns table .link true success ∧ Atom.foreign ∉ success := by
  let resolution : List (Atom Call) := [.call .winners true,.call .classify true,
    .call .bind true,.call .keepAll true,.call .undefined true]
  let layout : List (Atom Call) := [.call .bin true,.call .references true,.call .place true,
    .call .scan true,.call .shape true,.call .frames true,.call .assign true,.call .settled true]
  let writers : List (Atom Call) := [.call .extent true,.call .contents true,.call .dynamic true,
    .call .unwind true,.call .tables true,.call .headers true,.call .identify true]
  refine ⟨route (es := [.enter (.run .off .nothing) (some true),
    .enter (.layout .nothing) (some true),.enter .write (some true)])
    (xs := resolution ++ (layout ++ writers)) (by decide) ?_,by decide⟩
  refine .enter (bs := resolution) (as := layout ++ writers) seen
    (follow_within (pick := pick) (by decide +kernel)) ?_
  refine .enter (bs := layout) (as := writers) seen
    (follow_within (pick := pick) (by decide +kernel)) ?_
  rw [← List.append_nil writers]
  exact .enter seen (follow_within (pick := staticWriter) (by decide +kernel)) .nil

#print axioms returnsBind
#print axioms returnsUndefined
#print axioms returnsSuccess
end LinkReference.Equivalence.DriverProductionObserve
