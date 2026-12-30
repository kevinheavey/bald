/-! What a link reads in turn: its objects, and the archive members with how many objects precede each. This says nothing about how they are read. -/
namespace WasmArrivals

/-- Something in the command: an object, a member that waits to be read, or one that the caller has read. -/
inductive Arrival (E L M : Type)
  | object (input : E)
  | waits (input : L)
  | member (read : M)

/-- **These are read as the objects `os`, after `n` others, and as the members `ms`, each with the number of objects before it.** -/
inductive Read {E L O M : Type} (object : E → O → Prop) (member : L → M → Prop) : List (Arrival E L M) → Nat → List O → List (M × Nat) → Prop
  | nil {n : Nat} : Read object member [] n [] []
  | object {e : E} {o : O} {A n os ms} (is : object e o) (more : Read object member A (n+1) os ms) : Read object member (.object e::A) n (o::os) ms
  | waits {l : L} {m : M} {A n os ms} (is : member l m) (more : Read object member A n os ms) : Read object member (.waits l::A) n os ((m,n)::ms)
  | member {m : M} {A n os ms} (more : Read object member A n os ms) : Read object member (.member m::A) n os ((m,n)::ms)

variable {E L O M : Type} {object : E → O → Prop} {member : L → M → Prop}

theorem Read.append {A B : List (Arrival E L M)} {n : Nat} {os os' : List O} {ms ms' : List (M × Nat)} (a : Read object member A n os ms)
    (b : Read object member B (n+os.length) os' ms') : Read object member (A++B) n (os++os') (ms++ms') := by
  induction a with
  | nil => exact b
  | object is _ ih => exact .object is (ih (by rwa [Nat.add_assoc,Nat.add_comm 1,← List.length_cons]))
  | waits is _ ih => exact .waits is (ih b)
  | member _ ih => exact .member (ih b)

end WasmArrivals
