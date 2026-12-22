import Lean
import LinkPatchEvidence
import LinkPatchGroupedReceipt
import LinkPatchGapValidation
import LinkPatchMixedProofs
import LinkPatchBodies
import LinkPatchRefreshProofs

open LinkPatch

-- Unordered, backwards and overlong protected intervals must fail
-- validation. Adjacent intervals and a fully protected copy are legal.
#guard !valid 8 0 [⟨4,5⟩,⟨1,2⟩]
#guard !valid 8 0 [⟨1,4⟩,⟨3,6⟩]
#guard !valid 8 0 [⟨2,1⟩]
#guard !valid 8 0 [⟨3,9⟩]
#guard valid 8 0 [⟨1,3⟩,⟨3,6⟩]
#guard (copies 0 [1,2,3,4] 0 [⟨0,4⟩]).isEmpty
#guard (copies 7 [1,2,3,4,5] 0 [⟨0,1⟩,⟨2,3⟩]).map (fun w => (w.offset,w.bytes)) ==
  [(8,[2]),(10,[4,5])]

-- Sorting can put the workers in any order. Even two fully
-- protected slices must not overlap. Empty jobs need no worker.
#guard Parallel.prepare 4 [⟨2,[1,2],[]⟩,⟨1,[],[]⟩,⟨0,[5,6],[]⟩]
#guard !Parallel.prepare 4 [⟨1,[1,2],[⟨0,2⟩]⟩,⟨0,[5,6],[⟨0,2⟩]⟩]
#guard !Parallel.prepare 4 [⟨3,[1,2],[]⟩]
#guard !Parallel.prepare 4 [⟨0,[256],[]⟩]
#guard !Parallel.prepare 4 [⟨0,[5,6],[⟨1,3⟩]⟩]

-- A pair of touching relocations reserves one interval. This also
-- covers reverse input order and a shorter overlapping range.
#guard ((Union.collect [⟨9,13⟩,⟨1,9⟩,⟨5,7⟩,⟨14,16⟩]).map (fun w => (w.start,w.stop))) ==
  [(1,13),(14,16)]
#guard Decision.decideFor (fun _ => 0)
  ⟨⟨0,[1,2,3,4,0],Union.collect [⟨1,3⟩,⟨3,4⟩]⟩,false⟩ == .window

private def cacheBytes : ByteArray := ⟨Array.replicate 24 0⟩
private def entry : Stored.Entry := ⟨"unit",0,0,cacheBytes⟩
#guard (Stored.patch cacheBytes [entry] [⟨8,1⟩,⟨16,2⟩]).isOk
#guard !(Stored.patch cacheBytes [entry] [⟨8,1⟩,⟨15,2⟩]).isOk
#guard !(Stored.patch cacheBytes [entry] [⟨17,1⟩]).isOk
#guard !(Stored.patch cacheBytes [entry] [⟨8,2^64⟩]).isOk

#guard Partition.work [⟨0,[1,2,3,4,5],[⟨1,3⟩,⟨3,4⟩]⟩] == 2
#guard Partition.neighbors [⟨0,[1,2],[]⟩,⟨2,[3],[]⟩]
#guard !Partition.neighbors [⟨1,[1,2],[]⟩,⟨2,[3],[]⟩]

-- Empty destinations are legal. A copied interval includes all its
-- protected holes when checking conflicts with another section.
private def candidate : Validation.Proposal := ⟨2,4,[7,4,8,3,6],1,[⟨1,3⟩]⟩
#guard ((candidate.check 6 6).map Copy.input) == some [4,8,3,6]
#guard (({candidate with src := 2} : Validation.Proposal).check 6 6).isNone
#guard (({candidate with base := 3} : Validation.Proposal).check 6 6).isNone
#guard (candidate.check 5 5).isNone
#guard (({candidate with windows := [⟨1,3⟩,⟨2,4⟩]} : Validation.Proposal).check 6 6).isNone
#guard (({candidate with windows := [⟨3,2⟩]} : Validation.Proposal).check 6 6).isNone
#guard (Validation.finishPlan Partition.arrange [candidate.copy,⟨3,[8],[]⟩]).isNone
#guard (Validation.finishPlan Partition.arrange [⟨6,[8],[]⟩,candidate.copy,⟨3,[],[]⟩]).isSome

-- Gaps reserve all four output bytes, but slice only the input ranges
-- that the comparison selected. Input and output progress independently.
private def validatePieces := Validation.Gaps.check candidate 6 6
#guard (validatePieces [⟨1,2,0⟩,⟨2,4,2⟩]).map (List.map fun w => (w.offset,w.bytes)) ==
  some [(2,[8]),(4,[3,6])]
#guard (validatePieces [⟨2,1,0⟩]).isNone
#guard (validatePieces [⟨1,3,3⟩]).isNone
#guard (validatePieces [⟨2,3,0⟩,⟨1,2,2⟩]).isNone
#guard (validatePieces [⟨0,1,2⟩,⟨1,2,2⟩]).isNone
#guard (validatePieces [⟨4,5,0⟩]).isNone
#guard (validatePieces [⟨6,6,0⟩]).isNone
#guard (validatePieces [⟨4,4,4⟩]).isSome
#guard (Validation.Gaps.check candidate 6 5 []).isNone

private def mixed := Mixed.program (fun _ => 0)
  [⟨⟨⟨2,[1,2,0,4,5],[⟨1,2⟩,⟨3,4⟩]⟩,false⟩,.output⟩,
   ⟨⟨⟨7,[8],[]⟩,true⟩,.output⟩]
#guard !(Mixed.pureWindows mixed)
#guard (Mixed.writes mixed).map (fun w => (w.offset,w.bytes)) == [(2,[1]),(6,[5]),(7,[8])]
#guard Mixed.dirty mixed == [(2,3),(6,7),(2,7),(2,7),(7,8),(7,8)]

private def groups := Grouped.capture 8 mixed
#guard groups.headers == [⟨true,2,7,2⟩,⟨false,7,8,1⟩]
#guard (Grouped.verify 8 mixed groups).isOk
#guard (Grouped.verify 8 mixed.reverse groups).isOk
#guard !(Grouped.verify 8 mixed {groups with headers := groups.headers.reverse}).isOk
#guard !(Grouped.verify 8 mixed {groups with headers := [⟨true,2,7,1⟩,⟨false,7,8,1⟩]}).isOk
#guard !(Grouped.verify 8 mixed {groups with headers := [⟨false,2,7,2⟩,⟨false,7,8,1⟩]}).isOk
#guard !(Grouped.verify 8 mixed {groups with headers := [⟨true,2,8,2⟩,⟨false,7,8,1⟩]}).isOk
#guard (Grouped.details 4 (mixed.map Grouped.pack)).intervals == Mixed.dirty mixed
#guard (Grouped.details 4 (mixed.map Grouped.pack)).copies == 3
#guard !(Grouped.details 4 (mixed.map Grouped.pack)).parallel

-- A protected byte does not participate in the final file, but the
-- prediction still accounts for its input and position.
private def ordered : List Copy := [⟨1,[2,3],[⟨0,1⟩]⟩,⟨4,[7,8],[]⟩]
#guard Queue.same ordered.reverse ordered
#guard (Queue.verify 6 ordered.reverse (Queue.encode 6 ordered)).toOption.isSome
#guard !(Queue.same ordered [⟨1,[8,3],[⟨0,1⟩]⟩,⟨4,[7,8],[]⟩])
#guard !(Queue.same ordered [⟨1,[2,3],[⟨1,2⟩]⟩,⟨4,[7,8],[]⟩])

-- Nine one-byte writes, with the last after the final window.
private def sample (code : Bool) : Decision.Source :=
  ⟨⟨0,List.replicate 17 1,(List.range 8).map fun i => ⟨2*i+1,2*i+2⟩⟩,code⟩

#guard Decision.decideFor (fun _ => 0) (sample false) == .window
#guard Decision.decideFor (fun _ => 1) (sample false) == .unchanged
#guard Decision.decideFor (fun i => if i = 0 then 1 else 0) (sample false) ==
  .gaps ((List.range 8).map fun i => ⟨2*i+2,[1]⟩)
#guard Decision.decideFor (fun i => if i = 0 then 1 else 0) (sample true) == .window

-- The mixed cache mode may skip on a hash match only when the gaps
-- themselves are unchanged. Protected bytes can differ from the object.
private def old := ByteArray.mk #[1,29,3,4,5]
private def body (used : Bool) : Selection.Body :=
  ⟨⟨⟨0,[1,0,3],[⟨1,2⟩]⟩,false⟩,.hashed used⟩
private def other : Selection.Body := ⟨⟨⟨3,[7,5],[]⟩,true⟩,.output⟩

#guard Selection.same [body true,other] [body true,other]
#guard !(Selection.same [body true,other] [other,body true])
#guard !(Selection.same [body true] [body false])
#guard !(Selection.same [body true] [⟨⟨⟨0,[1,0,3],[⟨1,2⟩]⟩,true⟩,.hashed true⟩])
#guard !(Selection.same [body true] [⟨⟨⟨0,[1,9,3],[⟨1,2⟩]⟩,false⟩,.hashed true⟩])
#guard !(Selection.same [body true] [⟨⟨⟨0,[1,0,3],[⟨2,3⟩]⟩,false⟩,.hashed true⟩])

#guard Selection.ready old [body true,other]
#guard !(Selection.ready old [{other with policy := .hashed true}])
#guard (Selection.requests (Relr.Elf.bytes old) [body true,other]).map Relr.Store.Write.offset == [3]
#guard (Selection.requests (Relr.Elf.bytes old) [body false,other]).map Relr.Store.Write.offset == [0,2,3]
#guard (List.range 5).map (Selection.projected (Relr.Elf.bytes old)
  [(body true).copy,other.copy]) == [1,29,3,7,5]

run_cmd do
  for name in [``LinkPatch.requirements, ``LinkPatch.outside, ``LinkPatch.execute,
      ``Partition.measure, ``Partition.workload, ``Partition.sorted, ``Partition.arranged, ``Partition.threshold,
      ``Parallel.active, ``Parallel.isolation, ``Parallel.events_eq, ``Parallel.complete,
      ``Parallel.total, ``Parallel.sound, ``Parallel.Result.produced, ``Parallel.Result.schedule,
      ``Parallel.Result.outside, ``Parallel.Result.byte,
      ``Decision.unchanged_iff, ``Decision.limited, ``Decision.trimmed, ``Decision.exact_queue,
      ``Union.exact, ``Union.nonempty, ``Union.separated,
      ``Stored.refreshed, ``Stored.checked, ``Stored.certified, ``Stored.fresh,
      ``Selection.same_iff, ``Selection.safe, ``Selection.execute, ``Selection.readback, ``Selection.repair, ``Selection.agreement,
      ``Selection.indexed_eq, ``Queue.permutation, ``Queue.branch, ``Queue.transfer, ``Queue.applied,
      ``Launch.selected, ``Launch.safe, ``Launch.submitted, ``Launch.bound, ``Launch.count,
      ``Mixed.selected, ``Mixed.safe, ``Mixed.windows, ``Mixed.bounded, ``Mixed.capacity, ``Mixed.uniform, ``Mixed.scheduled,
      ``Validation.Gaps.checked, ``Validation.Gaps.issued, ``Validation.Gaps.verified, ``Validation.Gaps.accepted,
      ``Validation.checked_iff, ``Validation.end_eq, ``Validation.scan_eq, ``Validation.verified,
      ``Validation.ready, ``Validation.neighbors_eq, ``Validation.accepted,
      ``Completion.dispatch, ``Completion.success, ``Completion.accepted, ``Completion.rollback,
      ``Completion.dependency, ``Settlement.publication, ``Settlement.committed, ``Settlement.aborted,
      ``Settlement.declined, ``Settlement.attempted, ``Settlement.withdrawal, ``Settlement.withdrawn,
      ``Receipt.states, ``Receipt.cache_exact, ``Receipt.agreed, ``Receipt.exact, ``Receipt.replayed,
      ``Grouped.recorded, ``Grouped.joined, ``Grouped.permutation, ``Grouped.lift, ``Grouped.flat,
      ``Grouped.expands, ``Grouped.matched, ``Grouped.applied, ``Grouped.combined, ``Grouped.replayed,
      ``Predict.extent, ``Predict.coverage, ``Predict.sound, ``Predict.fresh,
      ``Decision.exact, ``Decision.sound, ``Decision.Verified.byte, ``Decision.publication,
      ``LinkObjects.Observed.produced, ``LinkObjects.Observed.Produced.fast] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
