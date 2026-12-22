import LinkHistoryLookupResolution
import LinkHistoryLookupOwners
import Lean

/-! Exercise competing definitions and failures as well as layout
changes. None of these checks need a requested exit status. -/
namespace LinkHistoryLookup
open Relr.Dynamic

private def row (owner addr : Nat) (weak := false) : Symbol :=
  ⟨[owner],[65],addr,true,weak,0,none,false,false,false,false,false,false⟩

private def ref := {row 9 0 with defined := false}
private def weak := row 1 10 true
private def strong := row 2 20
private def other := {strong with name := [66]}
private def versioned := {strong with versionName := some [71]}
private def entry (s : Symbol) (size := 8) (info := 18) : Runtime.Entry :=
  ⟨s,⟨s.name,info,s.visibility,1,s.addr⟩,size⟩

#guard test [weak,other,strong] [row 1 30 true,row 2 40,other]
#guard !test [weak,strong] [strong,weak]
#guard !test [weak] [row 1 10]
#guard !test [strong] [{strong with visibility := 2}]
#guard !test [strong] [versioned]
#guard !test [versioned] [{versioned with hiddenVersion := true}]
#guard !test [versioned] [{versioned with legacy := true}]
#guard !test [versioned] [{versioned with noVersions := true}]
#guard !test [strong] [{strong with bindLocal := true}]
#guard !test [strong] [{strong with unique := true}]
#guard search false [weak,strong] ref == some weak
#guard search true [weak,strong] ref == some strong
#guard search false [versioned] ref == some versioned
#guard search false [versioned,versioned] ref == none
#guard search false [versioned,versioned] {ref with versionName := some [71]} == some versioned
#guard search false [weak,strong] {ref with owner := [2],symbolic := true} == some strong
#guard decide (Separated [entry strong,entry strong])
#guard !decide (Separated [entry strong,entry (row 2 100)])
#guard (decision false [entry strong,entry strong] ref).toOption.isNone
#guard (decision false [] ref).toOption == some none
#guard !agree [entry strong] [entry strong 9]
#guard !agree [entry strong] [entry strong 8 17]

private def tls : Tls.Module :=
  ⟨⟨#[11,17]⟩,[1],⟨7,0,0,2,4⟩,4,1,32,
    [⟨[65],22,0,1,0⟩,⟨[66],22,0,2,2⟩]⟩

#guard decide (Local.Same tls {tls with id := 2, delta := 40, defs := tls.defs.reverse})
#guard !decide (Local.Same tls {tls with file := ⟨#[11,19]⟩})
#guard !decide (Local.Same tls {tls with align := 8})
#guard !decide (Local.Same tls {tls with segment := {tls.segment with memsz := 3}})
#guard !decide (Local.Same tls {tls with defs := [⟨[65],22,0,1,1⟩,⟨[66],22,0,2,2⟩]})
#guard !decide (Local.Same tls {tls with defs := tls.defs.tail})
#guard (Tls.lookup [Local.place tls 3 88] [66]).map Local.key == some ⟨[66],3,0,2⟩

run_cmd do
  for name in [``complete,``Same.resolve,``Compatible.choose,``Pair.anyPlacement,``Pair.scope,
      ``scope,``Placed.unique,``Context.search,``Context.choose,``Context.typed,``Signature.memory,
      ``Signature.tlsLookup,``allocate,``Allocated.unique,``Storage.lookup] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryLookup
