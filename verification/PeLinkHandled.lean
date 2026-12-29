import PeLinkStages

/-! The exception handlers of i386, in terms of the table that Bald writes. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- **What Bald's table of handlers owes.** Its values are at `start`, and the fields of the load configuration lead there. -/
structure Registered (l : Link) (x : Output) (im : Image) (m : Memory) (values : List Nat) : Prop where
  /-- The program does not tell Windows that it has no handlers. -/
  asked : values ≠ [] → x.view.protections &&& 0x400 = 0
  /-- Each handler that an object registers is in the table, if it is in the image. -/
  all : ∀ a ∈ l.handlers im, a ∈ values
  /-- An older load configuration has no room for these fields. -/
  config : values ≠ [] → ∃ a n size, m.directory 10 = some (a,n) ∧ m.number a 4 = .ok size ∧ 72 ≤ size ∧
    ∃ start, m.pointer (a+64) = .ok (some start) ∧ m.number (a+68) 4 = .ok values.length ∧ ∀ (i : Nat) v, values[i]? = some v → m.number (start+4*i) 4 = .ok v

/-- **Windows accepts every handler** if the table is right. -/
theorem handled {l : Link} {x : Output} {im : Image} {b : ByteArray} {r : Runtime} {values : List Nat} (formed : Formed x r b) (machine : x.view.machine = l.options.machine)
    (h : Registered l x im (x.view.memory b) values) : l.Handled x im := by
  intro narrow _
  refine .inr (.inr (.inr fun a mem => ?_))
  have inside := h.all a mem
  have some_ : values ≠ [] := List.ne_nil_of_mem inside
  refine ⟨h.asked some_,?_⟩
  obtain ⟨c,n,size,dir,sized,room,start,first,many,rows⟩ := h.config some_
  obtain ⟨config,is,facts⟩ := formed.runtime.config c n dir
  have w : (x.view.memory b).width = 4 := by
    unfold Memory.width
    rw [show (x.view.memory b).machine = x.view.machine from rfl,machine,ite_eq_left narrow]
  obtain ⟨len,all⟩ := Memory.configAt_handlers facts.read w sized room first many
  have found : x.handlers = config.handlers.toList := by
    have := formed.read
    unfold output at this
    dsimp only at this
    cases hr : r.resources with
    | none =>
      rw [hr] at this
      obtain ⟨_,_,this⟩ := bind_ok.mp this
      have := congrArg Output.handlers (Except.ok.inj this)
      rw [← this]; simp [is]
    | some t =>
      rw [hr] at this
      obtain ⟨_,_,this⟩ := bind_ok.mp this
      have := congrArg Output.handlers (Except.ok.inj this)
      rw [← this]; simp [is]
  rw [found]
  obtain ⟨i,lt,e⟩ := List.getElem_of_mem inside
  have at_ := rows i a (by rw [List.getElem?_eq_getElem lt,e])
  have there : config.handlers[i]? = some config.handlers[i] := Array.getElem?_eq_getElem (by omega)
  have := all i _ there
  rw [at_] at this
  rw [Except.ok.inj this]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem _)

end PeLink.Meaning
