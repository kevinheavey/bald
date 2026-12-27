import IncrementalElfApplyMir
import IncrementalElfMoveDirect
import PartialLoop

/-! Interpret the freed MIR slice against the translated mutable rooms
and Writes queue. The continuation receives the returned state only on
success. The list of put calls is an existential *output* of the proof. -/
open Aeneas Aeneas.Std Result bald_elf_replace_placed
open ReplacedLink (Layout Placed)
namespace IncrementalElf.Apply
open Moving (Queue Call Request Resolver Sends Plan decode erase place requests)

abbrev Kind := Nat → Nat → Option Nat
abbrev Freed := Std.U64 × Std.U64 × Bool
abbrev Stream := Slice Room → Queue → Result (core.result.Result Queue String)

variable {F N : Type} (inst : Resolver F) (ctx : F)

def done : Stream := fun rooms q => do
  let final ← finish ⟨rooms⟩ q
  ok (.Ok final)

def send (a : Std.U64) (s : Slice Std.U8) (next : Stream) : Stream := fun rooms q => do
  let (answer,rs,pending) ← put inst rooms ctx q a s
  match answer with
  | .Err msg => ok (.Err msg)
  | .Ok _ => next rs pending

/-- try_from(size).unwrap_or(0), followed by vec![fill; count]. -/
def repeated (n : Nat) (b : UInt8) : Slice Std.U8 :=
  if h : n ≤ Std.Usize.max then
    .from (List.replicate n ⟨b.toBitVec⟩) (by simpa using h)
  else .from [] (by simp)

def release (tree : Mir.Tree) (machine : Mir.Machine) (kind : Kind) (r : Freed) (next : Stream) : Stream :=
  match tree.eval r.2.2 (fun _ => Mir.clears (kind r.1.val r.2.1.val)) machine with
  | none => next
  | some b => send inst ctx r.1 (repeated r.2.1.val b) next

/-- Projection to the plain PROGBITS path, after filtering by live,
address and allocation. No applied relocations or verify entries. The
paired and executable validation calls can still reject the section. -/
structure Plain where
  address : Std.U64
  original : Option (Slice Std.U8)
  paired : Option String
  executable : Bool
  checkCode : Option String

def reject (msg : String) : Stream := fun _ _ => ok (.Err msg)

def sectionPut (s : Plain) (next : Stream) : Stream :=
  match s.original with
  | none => reject "a section is malformed"
  | some bytes =>
    match s.paired with
    | some msg => reject msg
    | none =>
      match if s.executable then s.checkCode else none with
      | some msg => reject msg
      | none => send inst ctx s.address bytes next

/-- Slice through finish. No slots, TLS writes, stubs, thunks or pads.
Inputs are in iterator order. The fold builds continuations, so the
first row runs first and a failed put prevents every later call. -/
def run (tree : Mir.Tree) (machine : Mir.Machine) (kind : Kind) (rows : List Freed) (sections : List Plain) :
    Stream :=
  rows.foldr (release inst ctx tree machine kind) (sections.foldr (sectionPut inst ctx) done)

/-- File offsets come from the containing room or the image mapping
on the outside path. No payload or call-order premise. -/
structure Located (rooms : List Room) (a : Std.U64) (offset : Nat) : Prop where
  inside : ∀ r ∈ rooms, PutBytes.Holds r a → r.offset.val + (a.val - r.start.val) = offset
  outside : (∀ r ∈ rooms, ¬PutBytes.Holds r a) →
    ∀ o, inst.call ctx a = ok (.Ok o) → o.val = offset

variable {inst ctx} {rooms : List Room}

theorem Located.home {a : Std.U64} {offset : Nat} (h : Located inst ctx rooms a offset) :
    ∀ k, PutBytes.Home inst ctx rooms a k → k = offset := by
  rintro k (⟨pre,r,post,eq,_,held,rfl⟩ | ⟨out,o,get,rfl⟩)
  · exact h.inside r (by rw [eq]; simp) held
  · exact h.outside out o get

/-- Input projection of plan.freed. -/
def Abandons (inst : Resolver F) (ctx : F) (rooms : List Room) (r : Freed) (p : Placed N UInt8) :=
  r.1.val = p.address ∧ r.2.1.val = p.stop - p.start ∧ r.2.2 = p.source.runs ∧
    Located inst ctx rooms r.1 p.start

/-- Section data from the original ELF, before the copy and the empty
relocation loop. Missing bytes are an error, never a successful return. -/
def Copies (inst : Resolver F) (ctx : F) (rooms : List Room) (s : Plain) (p : Placed N UInt8) :=
  s.address.val = p.address ∧ Located inst ctx rooms s.address p.start ∧
    ∀ b, s.original = some b → b.val.map decode = p.source.bytes

def Produces (inst : Resolver F) (ctx : F) (rooms : List Room) (work : Stream) (rs : List Request) : Prop :=
  ∀ initial q result, work initial q = ok (.Ok result) →
    ∃ calls last pending, List.Forall₂ (Sends inst ctx rooms) calls rs ∧
      PutBytes.Puts inst ctx calls (initial.val,q) (last.val,pending) ∧
      finish last pending = ok result

variable {next : Stream} {rest : List Request}

theorem sent {a : Std.U64} {s : Slice Std.U8} {r : Request} (one : Sends inst ctx rooms (a,s) r)
    (tail : Produces inst ctx rooms next rest) :
    Produces inst ctx rooms (send inst ctx a s next) (r :: rest) := by
  intro initial q result run
  obtain ⟨⟨answer,rs,pending⟩,call,h⟩ := PartialLoop.bound run
  cases answer with
  | Err e => cases ok_injective h
  | Ok _ =>
    obtain ⟨calls,last,final,matched,puts,finished⟩ := tail rs pending result h
    exact ⟨_,last,final,.cons one matched,.cons call puts,finished⟩

theorem rejected (msg : String) : Produces inst ctx rooms (reject msg) rest := by
  intro initial q result run
  cases ok_injective run

theorem plain {sections : List Plain} {fresh : List (Placed N UInt8)}
    (input : List.Forall₂ (Copies inst ctx rooms) sections fresh) :
    Produces inst ctx rooms (sections.foldr (sectionPut inst ctx) done) (fresh.map place) := by
  induction input with
  | nil =>
    intro initial q result ran
    obtain ⟨out,h,eq⟩ := PartialLoop.bound ran
    obtain rfl := core.result.Result.Ok.inj (ok_injective eq)
    exact ⟨[],⟨initial⟩,q,.nil,.nil,h⟩
  | @cons s p ss ps row _ ih =>
    simp only [List.foldr_cons,List.map_cons,sectionPut]
    split
    · exact rejected _
    next b get =>
      split
      · exact rejected _
      split
      · exact rejected _
      exact sent ⟨row.1,row.2.2 b get,row.2.1.home⟩ ih

theorem filled {r : Freed} {p : Placed N UInt8} {machine : Mir.Machine} {kind : Kind}
    (row : Abandons inst ctx rooms r p)
    (gate : (p.source.runs || Mir.clears (kind p.address (p.stop - p.start))) = true)
    (fits : p.stop - p.start ≤ Std.Usize.max)
    (tail : Produces inst ctx rooms next rest) :
    Produces inst ctx rooms (release inst ctx Mir.body machine kind r next) (erase (Mir.trap machine) p :: rest) := by
  obtain ⟨addr,len,exec,loc⟩ := row
  simp only [release,Mir.decision,addr,len,exec,gate,↓reduceIte]
  refine sent ⟨addr,?_,loc.home⟩ tail
  simp [repeated,fits,erase,decode]

theorem produced {new : Layout N UInt8} {gone fresh : List (Placed N UInt8)}
    {rows : List Freed} {sections : List Plain} {machine : Mir.Machine} {kind : Kind} {length : Nat}
    (plan : Plan new gone fresh (Mir.trap machine) (fun a n => Mir.clears (kind a n)) length)
    (bound : length ≤ Std.Usize.max)
    (oldRows : List.Forall₂ (Abandons inst ctx rooms) rows gone)
    (newRows : List.Forall₂ (Copies inst ctx rooms) sections fresh) :
    Produces inst ctx rooms (run inst ctx Mir.body machine kind rows sections) (requests (Mir.trap machine) gone fresh) := by
  have valid (p) (h : p ∈ gone) := And.intro (plan.gate p h) (plan.abandoned p h).2
  clear plan
  unfold run requests
  induction oldRows with
  | nil => exact plain newRows
  | @cons r p rs ps row _ ih =>
    have h := valid p List.mem_cons_self
    exact filled row h.1 (by have := h.2; omega) (ih fun x m => valid x (List.mem_cons_of_mem _ m))

#print axioms Located.home
#print axioms sent
#print axioms rejected
#print axioms plain
#print axioms filled
#print axioms produced
end IncrementalElf.Apply
