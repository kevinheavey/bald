import LinkHistoryArchRecord

/-! Compare each publication in a history of direct RV64 links. Fast
paths start at the preceding image. A full relink can change layout or
relaxation choices and supplies the next base. A null hit has no plan. -/
namespace LinkHistoryArch
open LinkPlan LinkObjects LinkReference LinkPatch

inductive Action where
  | full
  | hit
  | patch (prior raw data : ByteArray)

structure Sample where
  first : ByteArray
  rest : List ByteArray
  action : Action
  file : ByteArray
  fresh : ByteArray

def prepare (s : Sample) : ResultOf Arch.InputPlan := do
  let files := s.first :: s.rest
  Arch.prepare (← RiscV.choose files true) files false {}

inductive Produced (last : Option ByteArray) (p : Arch.InputPlan) (obj : ByteArray) :
    Action → ByteArray → Layout → Prop where
  | full {file l} : Produced last p obj .full file l
  | hit {file l} : last = some file → Produced last p obj .hit file l
  | patch {old raw data r file l} :
      last = some old →
      parse old raw = .ok r →
      Matched p obj old raw r →
      Relax.Verified old data r.body file →
      r.body.src.base = (atId l r.index).file →
      Produced last p obj (.patch old raw data) file l

def Verified (last : Option ByteArray) (s : Sample) : Prop :=
  ∃ p j l, prepare s = .ok p ∧ Equivalent p s.file s.fresh j l ∧
    Produced last p s.first s.action s.file l

private def check (p : Arch.InputPlan) (s : Sample) (out : ByteArray) :
    ResultOf {l : Layout // out = s.file ∧ ∃ j, Equivalent p s.file s.fresh j l} := do
  match ok : compare p out with
  | .error e => throw e
  | .ok (l,ref) =>
    if fresh : ref.data = s.fresh.data then
      if published : out.data = s.file.data then
        return ⟨l,by
          have actual : out = s.file := congrArg ByteArray.mk published
          have built : ref = s.fresh := congrArg ByteArray.mk fresh
          rw [actual,built] at ok
          exact ⟨actual,sound ok⟩⟩
      throw "relaxed publication differs from candidate"
    throw "different fresh link"

private def produce (last : Option ByteArray) (p : Arch.InputPlan) (s : Sample) :
    ResultOf (PLift (∃ j l, Equivalent p s.file s.fresh j l ∧
      Produced last p s.first s.action s.file l)) := do
  match action : s.action with
  | .full =>
    let ⟨l,eq⟩ ← check p s s.file
    return ⟨by
      obtain ⟨_,j,h⟩ := eq
      exact ⟨j,l,h,by rw [action]; exact .full⟩⟩
  | .hit =>
    match prior : last with
    | none => throw "cache hit without predecessor"
    | some old =>
      let ⟨l,eq⟩ ← check p s old
      return ⟨by
        obtain ⟨same,j,h⟩ := eq
        exact ⟨j,l,h,by rw [action]; exact .hit (prior.trans (congrArg some same))⟩⟩
  | .patch old raw data =>
    if prior : last.map ByteArray.data = some old.data then
      match parsed : parse old raw with
      | .error e => throw e
      | .ok r =>
        match ok : validate p s.first old raw r with
        | .error e => throw e
        | .ok () =>
          match made : Relax.apply old data r.body with
          | .error e => throw e
          | .ok out =>
            let ⟨l,eq⟩ ← check p s out
            if base : r.body.src.base = (atId l r.index).file then
              return ⟨by
                obtain ⟨same,j,h⟩ := eq
                refine ⟨j,l,h,?_⟩
                rw [action]
                have actual : last = some old := by
                  cases last with
                  | none => cases prior
                  | some prev => exact congrArg some (congrArg ByteArray.mk (Option.some.inj prior))
                rw [same] at made
                exact .patch actual parsed (matched ok) (Relax.sound made) base⟩
            throw "wrong relaxed destination"
    throw "wrong relaxed predecessor"

def verify (last : Option ByteArray) (s : Sample) : ResultOf (PLift (Verified last s)) := do
  match ready : prepare s with
  | .error e => throw e
  | .ok p =>
    let ⟨ok⟩ ← produce last p s
    return ⟨by
      obtain ⟨j,l,h,made⟩ := ok
      exact ⟨p,j,l,ready,h,made⟩⟩

def advance (_last : Option ByteArray) (s : Sample) := some s.file

def replay : Option ByteArray → List Sample → ResultOf (Option ByteArray)
  | last, [] => .ok last
  | last, s :: ss => do
    let _ ← verify last s
    replay (advance last s) ss

theorem every_edit {initial final : Option ByteArray} {pre post : List Sample} {s : Sample}
    (ok : replay initial (pre ++ s :: post) = .ok final) :
    Verified (pre.foldl advance initial) s := by
  induction pre generalizing initial with
  | nil =>
    rw [List.nil_append,replay] at ok
    obtain ⟨⟨checked⟩,_,_⟩ := bind_read ok
    exact checked
  | cons a pre ih =>
    rw [List.cons_append,replay] at ok
    obtain ⟨_,_,tail⟩ := bind_read ok
    exact ih tail

end LinkHistoryArch
