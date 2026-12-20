import VariantStep

/-! The reference replay uses a list of signatures and the current
entry. It never stores a slot number. Compare the demand reported after
each symbol, and every saved row in order at the end of each prefix. -/
open Aeneas Aeneas.Std Result variants
namespace Wasm.Signature

structure Table where
  slots : Rows
  current : Option Entry

def project (v : Variants) : Table := ⟨rows v,main v⟩

def model : Table → List Symbol → List Bool × Table
  | t,[] => ([],t)
  | t,a::rest =>
    let previous := prior t.slots a.signature
    let next := selected t.current previous a.entry
    let (tail,last) := model ⟨revised t.slots t.current a,some next⟩ rest
    (demandAfter t.current previous a.entry :: tail,last)

def replay : Variants → List Symbol → Result (List Bool × Variants)
  | v,[] => ok ([],v)
  | v,a::rest => do
    let w ← add v a
    let wanted ← demand w
    let (tail,last) ← replay w rest
    ok (wanted::tail,last)

theorem history (v : Variants) (valid : Valid (rows v) v.primary) (events : List Symbol)
    (room : (rows v).length + events.length ≤ Std.Usize.max) :
    ∃ w, replay v events = ok ((model (project v) events).1,w) ∧
      project w = (model (project v) events).2 ∧ Valid (rows w) w.primary := by
  induction events generalizing v with
  | nil => exact ⟨v,rfl,rfl,valid⟩
  | cons a rest ih =>
    simp only [List.length_cons] at room
    obtain ⟨w,addEq,law⟩ := step v valid a (by omega)
    have left : (rows w).length + rest.length ≤ Std.Usize.max := by
      rw [law.length]
      split <;> omega
    obtain ⟨last,restEq,final,ok⟩ := ih w law.valid left
    have next : project w = ⟨revised (rows v) (main v) a,
        some (selected (main v) (prior (rows v) a.signature) a.entry)⟩ :=
      congrArg₂ Table.mk law.entries law.leader
    rw [next] at restEq final
    refine ⟨last,?_,?_,ok⟩
    · simp [replay,addEq,law.demand,restEq,model,project]
    · simpa [model,project] using final

theorem initial : ∃ v, new = ok v ∧ project v = ⟨[],none⟩ ∧
    Valid (rows v) v.primary ∧ demand v = ok false := by
  let v : Variants := ⟨alloc.vec.Vec.new Entry,0#usize⟩
  refine ⟨v,?_,?_,?_,?_⟩
  · simp [new,Variants.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.default.DefaultUsize.default,v]
    rfl
  · simp [project,main,rows,head,v]
  · constructor <;> simp [rows,v]
  · simp [observe,main,head,rows,v]

/-- X62, starting at the real default constructor. -/
theorem fresh (events : List Symbol) (room : events.length ≤ Std.Usize.max) :
    ∃ w, (do let v ← new; replay v events) = ok ((model ⟨[],none⟩ events).1,w) ∧
      project w = (model ⟨[],none⟩ events).2 ∧ Valid (rows w) w.primary := by
  obtain ⟨v,init,empty,valid,_⟩ := initial
  have slots : rows v = [] := congrArg Table.slots empty
  rw [init,bind_ok]
  simpa only [empty] using history v valid events (by simpa [slots] using room)

#print axioms history
#print axioms initial
#print axioms fresh

end Wasm.Signature
