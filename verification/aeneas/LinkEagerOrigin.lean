import LinkDefiningView
import LinkGlobalAssign

/-! Read a winning definition by the actual compact file and symbol
numbers carried by the Rust selector. No search by value, symbol
name or definition equality is needed for address assignment. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Defining
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

abbrev InputId := Direct.bald_input_types.InputSymbolId

def locate (r : Request) (j : Job) (id : InputId) : Option Winning.Row := do
  let idx ← (files j)[id.file.val]?
  let ms ← r.members.toOption
  let b ← (r.regular ++ ms)[idx]?
  let f ← (readInfoAs 8 1 b).toOption
  return ⟨idx,b,f,id.sym.val⟩

variable {r : Request} {j : Job} {d : Defn} {k : Nat}

theorem located_id (ready : prepare r = .ok j) (fits : FitsFiles j)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d) :
    ∃ id x, Defining.definition (Defining.symbol r j d) = .Section id ∧
      Winning.locate r d = some x ∧ locate r j id = some x := by
  obtain ⟨ms,idx,b,f,i,_,archive,member,read,hit,_,small,_⟩ :=
    Winning.fileRow ready win raw
  have selected : idx ∈ files j := by
    have eq := (Defining.located hit).1
    change idx = d.sectionId / LinkIndex.stride at eq
    rw [eq]; exact winner_file ready win raw
  obtain ⟨make,_,pos,num⟩ := identify fits selected small
  have made : originId r j d = ok (idOf j idx i) := by
    rw [originId,hit]; exact make
  obtain ⟨eq,nz⟩ := physical_symbol ready fits win raw made
  refine ⟨Defining.direct (idOf j idx i),_,?_,hit,?_⟩
  · rw [eq,Defining.definition,ite_eq_right nz]; rfl
  · simp [locate,Defining.direct,pos,archive,Except.toOption,member,read,num]

def fromId (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (id : InputId) : Result Destination :=
  match locate r j id with
  | none => fail .panic
  | some x => GlobalValue.fromRow mode j l x

theorem from_id (mode : GlobalValue.Mode) (l : Layout) (ready : prepare r = .ok j)
    (fits : FitsFiles j) (win : lookup j.source.input k = some d) (raw : Winning.physical d) :
    ∃ id, Defining.definition (Defining.symbol r j d) = .Section id ∧
      fromId mode r j l id = GlobalValue.assign mode r j l d := by
  obtain ⟨id,x,defn,hit,found⟩ := located_id ready fits win raw
  refine ⟨id,defn,?_⟩
  rw [fromId,found,GlobalValue.assign,ite_eq_left raw,hit]

end LinkReference.Eager
