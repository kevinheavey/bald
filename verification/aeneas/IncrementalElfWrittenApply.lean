import IncrementalElfApplyOffset
import IncrementalElfJoinedStep

/-! One plain section and one forwarding slot. After the freed loop and
the plain section the singleton thunk loop calls Machine.thunk and put.
On success its continuation is definitionally the same send as for a
plain section with those bytes. This is a reduction of the stream, not
an assertion that the thunk was an input section. Other auxiliary
iterators and pads are empty. -/
open Aeneas Aeneas.Std Result IncrementalElf IncrementalElf.Apply
open bald_elf_replace_arch (Machine)
open bald_elf_replace_placed (Room)
open IncrementalElfNames (Spelling)
namespace IncrementalElfWritten

abbrev Piece := ReplacedLink.Placed Spelling UInt8
abbrev Layout := ReplacedLink.Layout Spelling UInt8

structure Job where
  old : Layout
  new : Layout
  kept : List Piece
  gone : List Piece
  body : Piece
  slot : Piece
  image : List Std.U8
  mode : Bool
  segments : List Segment
  err : Std.U64 → String
  rooms : Slice Room
  kind : Kind
  rows : List Freed
  section_ : Plain
  guarded : Bool
  pc : Std.U64
  target : Std.U64
  code : alloc.vec.Vec Std.U8

def Job.resolve (j : Job) := resolver j.mode j.segments j.err
def Job.fresh (j : Job) := [j.body,j.slot]
def Job.result (j : Job) (q : Moving.Queue) :=
  Production.publish j.new.zero j.new.stamp (Moving.file (Moving.ordered j.image q))

def forward (j : Job) : Stream := fun rooms q => do
  let answer ← Machine.thunk .X86_64 j.guarded j.pc j.target
  match answer with
  | .Err e => ok (.Err e)
  | .Ok v => send j.resolve () j.pc v.slice done rooms q

def stream (j : Job) : Stream :=
  j.rows.foldr (release j.resolve () Mir.body .x86 j.kind)
    (sectionPut j.resolve () j.section_ (forward j))

def packet (j : Job) : Plain := ⟨j.pc,some j.code.slice,none,true,none⟩

variable {j : Job} {q : Moving.Queue}

private theorem continued {inst : Moving.Resolver Unit} {a b next rs pending}
    (run : send inst () a b next rs pending = ok (.Ok q)) :
    ∃ rs' pending', next rs' pending' = ok (.Ok q) := by
  obtain ⟨⟨answer,rooms,writes⟩,_,h⟩ := PartialLoop.bound run
  cases answer with
  | Err => cases ok_injective h
  | Ok => exact ⟨rooms,writes,h⟩

private theorem released (rs : List Freed) (next : Stream) {rooms pending}
    (run : rs.foldr (release j.resolve () Mir.body .x86 j.kind) next rooms pending = ok (.Ok q)) :
    ∃ rooms' pending', next rooms' pending' = ok (.Ok q) := by
  induction rs generalizing rooms pending with
  | nil => exact ⟨rooms,pending,run⟩
  | cons r rs ih =>
    simp only [List.foldr_cons,release] at run
    cases pick : Mir.body.eval r.2.2 (fun _ => Mir.clears (j.kind r.1.val r.2.1.val)) .x86 <;>
      simp only [pick] at run
    · exact ih run
    · obtain ⟨_,_,tail⟩ := continued run
      exact ih tail

/-- Reach the actual thunk call through every successful prefix. Neither
missing input bytes nor a failed encoder can yield a completed queue. -/
theorem reached (ran : stream j j.rooms Moving.empty = ok (.Ok q)) :
    (∃ b, j.section_.original = some b) ∧
    ∃ v, Machine.thunk .X86_64 j.guarded j.pc j.target = ok (.Ok v) := by
  obtain ⟨_,_,plain⟩ := released (j := j) j.rows (sectionPut j.resolve () j.section_ (forward j)) ran
  unfold sectionPut at plain
  cases eq : j.section_.original with
  | none => rw [eq] at plain; cases ok_injective plain
  | some b =>
    rw [eq] at plain
    cases paired : j.section_.paired with
    | some => simp only [paired] at plain; cases ok_injective plain
    | none =>
      simp only [paired] at plain
      cases valid : (if j.section_.executable then j.section_.checkCode else none) with
      | some => rw [valid] at plain; cases ok_injective plain
      | none =>
          rw [valid] at plain
          obtain ⟨_,_,sent⟩ := continued plain
          obtain ⟨answer,call,h⟩ := PartialLoop.bound sent
          cases answer with
          | Err => cases ok_injective h
          | Ok v => exact ⟨⟨b,rfl⟩,v,call⟩

theorem reduce (made : Machine.thunk .X86_64 j.guarded j.pc j.target = ok (.Ok j.code)) :
    stream j = run j.resolve () Mir.body .x86 j.kind j.rows [j.section_,packet j] := by
  have h : forward j = sectionPut j.resolve () (packet j) done := by
    funext rooms pending
    simp [forward,made,sectionPut,packet]
  rw [stream,h]
  rfl

/-- Only entry addresses have to be stable. The implementation address
of a promoted function is allowed to move. -/
def Ledger (j : Job) (entry : Spelling → Std.U64) : Prop :=
  ∀ p ∈ j.kept, ∀ n ∈ p.source.reads, j.old.names n = (entry n).val ∧ j.new.names n = (entry n).val

structure Prepared (j : Job) : Prop where
  moves : ReplacedLink.Moves j.old j.new j.kept j.gone j.fresh
  free : ReplacedLink.Free j.new j.kept j.fresh
  plan : Moving.Plan j.new j.gone j.fresh (Mir.trap .x86) (fun a n => Mir.clears (j.kind a n)) j.image.length
  bound : j.image.length ≤ Std.Usize.max
  stamp : ∀ s ∈ j.new.stamp, s.stop ≤ j.image.length
  good : PutBytes.Good j.image.length j.rooms.val
  same : PutBytes.now j.image [] j.rooms.val = j.image
  sep : Separate j.rooms.val (Moving.requests (Mir.trap .x86) j.gone j.fresh)
  freed : List.Forall₂ (Abandons j.resolve () j.rooms.val) j.rows j.gone
  plain : Copies j.resolve () j.rooms.val j.section_ j.body
  home : Located j.resolve () j.rooms.val j.pc j.slot.start
  origin : j.pc.val = j.slot.address
  payload : j.slot.source.bytes = j.code.val.map Moving.decode
  code : ∀ v, Machine.thunk .X86_64 j.guarded j.pc j.target = ok (.Ok v) → v = j.code

/-- Pointwise file evidence, including every repeated byte. -/
def At (file : ByteArray) (start : Nat) (xs : List UInt8) : Prop :=
  ∀ i < xs.length, bytes file (start + i) = xs[i]?

structure Output (j : Job) (q : Moving.Queue) : Prop where
  made : Machine.thunk .X86_64 j.guarded j.pc j.target = ok (.Ok j.code)
  original : ∃ b, j.section_.original = some b ∧ b.val.map Moving.decode = j.body.source.bytes
  did : ReplacedLink.Did j.new j.gone j.fresh (bytes (Moving.file j.image))
    (bytes (Moving.file (Moving.ordered j.image q)))
  writes : Writes j.old j.new (Moving.file j.image) (j.result q)
  fresh : ∀ p ∈ j.fresh, At (j.result q) p.start p.source.bytes
  untouched : ∀ i, (∀ p ∈ j.gone, ¬p.Has i) → (∀ p ∈ j.fresh, ¬p.Has i) →
    (∀ s ∈ j.new.stamp, ¬(s.start ≤ i ∧ i < s.stop)) →
    bytes (j.result q) i = bytes (Moving.file j.image) i

theorem produce {entry} (h : Prepared j) (ledger : Ledger j entry)
    (ran : stream j j.rooms Moving.empty = ok (.Ok q)) : Output j q := by
  obtain ⟨⟨b,orig⟩,v,made⟩ := reached ran
  rw [h.code v made] at made
  rw [reduce made] at ran
  have follows : ReplacedLink.Follows j.old j.new j.kept := fun p mem n read =>
    (ledger p mem n read).2.trans (ledger p mem n read).1.symm
  have thunk : Copies j.resolve () j.rooms.val (packet j) j.slot := by
    refine ⟨h.origin,h.home,?_⟩
    intro b eq
    change some j.code.slice = some b at eq
    cases eq
    exact h.payload.symm
  obtain ⟨length,did,written,outside⟩ :=
    Apply.writes (initial := j.rooms) h.moves h.free follows h.plan h.bound h.stamp h.good h.same
      h.sep h.freed (.cons h.plain (.cons thunk .nil)) ran .logical
  refine ⟨made,⟨b,orig,h.plain.2.2 b orig⟩,did,written,?_,outside⟩
  intro p mem i lt
  have live := (h.plan.live p mem).2.2
  have hit : p.Has (p.start + i) := ⟨by omega,by omega⟩
  have fits : ∀ s ∈ j.new.stamp, s.stop ≤ (Moving.file (Moving.ordered j.image q)).data.size := by
    intro s hs
    simpa [Moving.file,length] using h.stamp s hs
  rw [Job.result,Production.publish_exact _ _ _ fits]
  have same : PatchedLink.stamped j.new.zero j.new.stamp (bytes (Moving.file (Moving.ordered j.image q)))
      (p.start + i) = bytes (Moving.file (Moving.ordered j.image q)) (p.start + i) := by
    cases eq : j.new.stamp with
    | none => rfl
    | some s =>
      have disjoint := h.free.stamp s eq p mem
      simp only [PatchedLink.stamped,ite_eq_right (show ¬(s.start ≤ p.start + i ∧ p.start + i < s.stop) by omega)]
  rw [same,did.wrote p mem _ hit]
  simp [PatchedLink.Written.byte,ReplacedLink.Placed.piece,lt,h.plan.plain p mem i lt]

#print axioms reached
#print axioms reduce
#print axioms produce
end IncrementalElfWritten
