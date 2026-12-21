import Lean
import LinkPatchSchedule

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

run_cmd do
  for name in [``LinkPatch.requirements, ``LinkPatch.outside, ``LinkPatch.execute,
      ``Parallel.active, ``Parallel.isolation, ``Parallel.events_eq, ``Parallel.complete,
      ``Parallel.total, ``Parallel.sound, ``Parallel.Result.produced, ``Parallel.Result.schedule,
      ``Parallel.Result.outside, ``Parallel.Result.byte,
      ``LinkObjects.Observed.produced, ``LinkObjects.Observed.Produced.fast] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
