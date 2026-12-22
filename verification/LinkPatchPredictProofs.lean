import LinkPatchPredict

/-! A prediction accounts for every ordinary contribution of every
changed file. Its physical fields have the same observations as a
fresh link of the current files, at the fresh link's own addresses. -/
namespace LinkPatch.Predict
open LinkObjects LinkPlan LinkReference Relr.Elf Selection

variable {before now : List ByteArray} {j : Job} {l : Layout} {hashed : Bool}
  {previous : ByteArray} {pred : Prediction}

def InScope (before now : List ByteArray) (j : Job) (l : Layout) (hashed : Bool)
    (bs : List Body) :=
  ∀ pair ∈ changes before now, ∀ p ∈ members j pair.2,
    ∃ b ∈ bs, body pair.1.1 pair.1.2 p hashed l = .ok b

theorem coverage {bs} (made : bodies before now j l hashed = .ok bs) :
    InScope before now j l hashed bs ∧
    ∀ b ∈ bs, ∃ pair ∈ changes before now, ∃ p ∈ members j pair.2,
      body pair.1.1 pair.1.2 p hashed l = .ok b := by
  obtain ⟨_,_,rest⟩ := bind_read made
  obtain ⟨groups,read,done⟩ := bind_read rest
  cases done
  constructor
  · intro pair mem p here
    obtain ⟨row,has,parsed⟩ := read_all read pair mem
    obtain ⟨b,hit,built⟩ := read_all parsed p here
    exact ⟨b,List.mem_flatten.mpr ⟨_,has,hit⟩,built⟩
  · intro b mem
    obtain ⟨row,has,hit⟩ := List.mem_flatten.mp mem
    obtain ⟨pair,input,parsed⟩ := (read_map read row).mp has
    exact ⟨pair,input,(read_map parsed b).mp hit⟩

def Represents (objects : List ByteArray) (file : ByteArray) :=
  ∃ j l, parseInputs objects [] false none = .ok j ∧ placements j file = .ok l ∧
    Implements j l file ∧ Unwind.Certified objects j l file

private theorem predecessor_sound {u} (made : predecessor before previous = .ok u) :
    Represents before previous := by
  obtain ⟨j,read,rest⟩ := bind_read made
  obtain ⟨l,pass,frames⟩ := bind_read rest
  obtain ⟨placed,valid⟩ := (auditImage_iff ..).mp pass
  exact ⟨j,l,read,placed,valid,Unwind.audit_sound frames⟩

theorem sound (made : predict previous before now hashed = .ok pred) :
    Represents before previous ∧
    parseInputs now [] false none = .ok pred.job ∧
    placements pred.job previous = .ok pred.native ∧
    bodies before now pred.job pred.native hashed = .ok pred.edits ∧
    placements pred.job pred.out = .ok pred.native ∧
    preflight previous pred.edits pred.job pred.native ∧
    Repair previous pred.edits pred.job pred.native pred.out ∧
    Implements pred.job pred.native pred.out ∧
    Unwind.Certified now pred.job pred.native pred.out := by
  obtain ⟨job,parsed,rest⟩ := bind_read made
  obtain ⟨native,placed,rest⟩ := bind_read rest
  obtain ⟨bs,parts,rest⟩ := bind_read rest
  obtain ⟨_,ok,rest⟩ := bind_read rest
  obtain ⟨_,prior,rest⟩ := bind_read rest
  have pass := LinkObjects.checked ok
  rw [indexed_eq] at pass
  obtain ⟨out,valid⟩ := repair pass
  rw [valid.wrote] at rest
  obtain ⟨after,found,rest⟩ := bind_read rest
  obtain ⟨_,same,rest⟩ := bind_read rest
  rw [of_decide_eq_true (LinkObjects.checked same)] at found
  obtain ⟨_,maps,rest⟩ := bind_read rest
  obtain ⟨_,unwind,done⟩ := bind_read rest
  cases done
  exact ⟨predecessor_sound prior,parsed,placed,parts,found,pass,valid,
    ⟨of_decide_eq_true (LinkObjects.checked maps),valid.valid⟩,
    Unwind.audit_sound unwind⟩

theorem fresh {ref compact} (made : predict previous before now hashed = .ok pred)
    (cold : Runtime.link (request now) = .ok ref)
    (validated : auditImage pred.job ref = .ok compact)
    (unwind : Unwind.audit now pred.job compact ref true = .ok ()) :
    Represents before previous ∧ Represents now pred.out ∧
    InScope before now pred.job pred.native hashed pred.edits ∧
    Relr.ByteStore.batch previous (requests (bytes previous) pred.edits) = some pred.out ∧
    Runtime.check (request now) ref ∧
    Unwind.Certified now pred.job pred.native pred.out ∧
    Unwind.Certified now pred.job compact ref true ∧
    Agree pred.job.source (observed pred.job.source pred.native pred.out)
      (observed pred.job.source compact ref) := by
  obtain ⟨prior,parsed,_,parts,placed,_,wrote,valid,frames⟩ := sound made
  exact ⟨prior,⟨_,_,parsed,placed,valid,frames⟩,(coverage parts).1,wrote.wrote,
    Runtime.link_correct cold,frames,Unwind.audit_sound unwind,
    agree valid.2 ((auditImage_iff ..).mp validated).2.2⟩

end LinkPatch.Predict
