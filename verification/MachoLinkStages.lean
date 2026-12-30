import MachoLinkClaim

/-! The claim about whole Mach-O links, cut into what each stage of a linker owes. See clanker-docs/macho-link-claim.md.

A linker selects files and definitions (`Link`), decides what stays, gives it addresses (`Image`) and writes the file. The last
step has parts that can be proved apart, such as `Cells`, `Bytes` and `Exports`. `right_iff` says that an image is right
exactly if all of them hold, so no stage has to show more than the claim needs. `join` puts the proofs of the stages together. -/
namespace MachoLink.Meaning
open CoreLink

/-- **Validity.** dyld, the kernel and the unwinder can read the file, and find `x` in it. -/
def Readable (x : Seen) (b : ByteArray) : Prop :=
  ∃ v c, Image.read b = .ok v ∧ MachoLink.Facts b v ∧ Runtime.Contents.Valid c b (v.pointers.toList.filter (·.stage == .start)) ∧ x = seen b v c

namespace Link
variable (l : Link)

/-- What the last step owes for the contents of the pieces, given their addresses. -/
structure Filling (x : Seen) (im : Image) : Prop where
  cells : l.Cells x im
  fields : l.Fields x im
  pointers : l.Pointers x im
  bytes : l.Bytes x im
  hinted : l.Hinted x im

/-- What it owes for the tables and load commands. -/
structure Describing (x : Seen) (im : Image) : Prop where
  unwinding : l.Unwinding x im
  starting : l.Starting x im
  exports : l.Exports x im
  asked : l.Asked x
  libraries : l.Libraries x

/-- All that the last step owes. It finds the addresses in `at_`, and still chooses what each field uses. -/
structure Written (kept : Nat → Prop) (at_ : Nat → Option Nat) (b : ByteArray) : Prop where
  image : ∃ x im, im.at = at_ ∧ Readable x b ∧ l.Places kept x.view.sections.toList im ∧ l.Filling x im ∧ l.Describing x im

/-- **Addresses**, as far as they can be right before there is a file. -/
structure Laid (kept : Nat → Prop) (at_ : Nat → Option Nat) : Prop where
  all : ∀ i, (at_ i).isSome = true ↔ kept i
  aligned : ∀ i a, at_ i = some a → let p := l.pieces.all[i]!; a%seat p = p.start%seat p
  apart : ∀ i j a c, at_ i = some a → at_ j = some c → i ≠ j → l.May i j a c

/-- **The stages say exactly what the claim does.** -/
theorem right_iff {b : ByteArray} :
    l.Right b ↔ l.Chosen ∧ ∃ kept at_, l.Keeps kept ∧ l.Laid kept at_ ∧ l.Written kept at_ b := by
  constructor
  · rintro ⟨v,c,im,read,facts,valid,e⟩
    refine ⟨e.chosen,_,im.at,e.keeps,⟨e.places.all,fun i a h => (e.places.placed i a h).aligned,e.places.apart⟩,
      ⟨seen b v c,im,rfl,⟨v,c,read,facts,valid,rfl⟩,e.places,⟨e.cells,e.fields,e.pointers,e.bytes,e.hinted⟩,
        ⟨e.unwinding,e.starting,e.exports,e.asked,e.libraries⟩⟩⟩
  · rintro ⟨chosen,kept,_,keeps,_,⟨_,im,rfl,⟨v,c,read,facts,valid,rfl⟩,places,f,d⟩⟩
    have same : (fun i => (im.at i).isSome = true) = kept := funext fun i => propext (places.all i)
    exact ⟨v,c,im,read,facts,valid,{
      chosen
      keeps := same ▸ keeps
      places := same ▸ places
      cells := f.cells, fields := f.fields, pointers := f.pointers, bytes := f.bytes, hinted := f.hinted
      unwinding := d.unwinding, starting := d.starting, exports := d.exports, asked := d.asked, libraries := d.libraries }⟩

end Link

/-! ## The join -/

/-- The four steps of a linker, with whatever records it passes from one to the next. -/
structure Pipeline (σ κ ι : Type) where
  select : Files → List String → Option σ
  mark : σ → Option κ
  place : σ → κ → Option ι
  write : σ → κ → ι → Option ByteArray

def Pipeline.link {σ κ ι : Type} (p : Pipeline σ κ ι) : Linker := fun files args => do
  let x ← p.select files args
  let y ← p.mark x
  p.write x y (← p.place x y)

/-- What those records stand for in the words of the claim. -/
structure Meanings (σ κ ι : Type) where
  selected : σ → Link → Prop
  kept : σ → κ → (Nat → Prop) → Prop
  placed : σ → κ → ι → (Nat → Option Nat) → Prop

/-- The Lean linker links the command, whichever way it selects files. Bald searches libraries that others only pass on last (`Rules.passedLast`). -/
def Links (files : Files) (args : List String) : Prop := ∀ rules : Rules, rules.lax = false → rules.passedLast = true → (reference rules files args).isSome

/-- What the owner of each stage has to prove, on the links that meet `on`. Each may use what the earlier stages have
established, and none needs to know how another is proved. -/
structure Pipeline.Correct {σ κ ι : Type} (p : Pipeline σ κ ι) (on excused : Files → List String → Prop) (means : Meanings σ κ ι) : Prop where
  selects : ∀ files args x, on files args → Asks true files args → p.select files args = some x →
    ∃ l, Selects true files args l ∧ l.Chosen ∧ means.selected x l
  refuses : ∀ files args, on files args → Asks true files args → (∀ l, Selects true files args l → l.Twice) → p.select files args = none
  marks : ∀ x l y, means.selected x l → p.mark x = some y → ∃ kept, means.kept x y kept ∧ l.Keeps kept
  places : ∀ x l y kept z, means.selected x l → means.kept x y kept → l.Keeps kept → p.place x y = some z →
    ∃ at_, means.placed x y z at_ ∧ l.Laid kept at_
  writes : ∀ x l y kept z at_ b, means.selected x l → means.kept x y kept → l.Keeps kept → means.placed x y z at_ → l.Laid kept at_ →
    p.write x y z = some b → l.Written kept at_ b
  /-- Each step succeeds if the Lean linker links the command. -/
  selecting : ∀ files args, on files args → Asks true files args → Links files args → (p.select files args).isSome ∨ excused files args
  marking : ∀ files args x, on files args → Asks true files args → Links files args → p.select files args = some x →
    (p.mark x).isSome ∨ excused files args
  placing : ∀ files args x y, on files args → Asks true files args → Links files args → p.select files args = some x →
    p.mark x = some y → (p.place x y).isSome ∨ excused files args
  writing : ∀ files args x y z, on files args → Asks true files args → Links files args → p.select files args = some x →
    p.mark x = some y → p.place x y = some z → (p.write x y z).isSome ∨ excused files args

/-- Proofs of the stages prove the claim. -/
theorem join {σ κ ι : Type} {p : Pipeline σ κ ι} {on excused means} (h : p.Correct on excused means) : EquivalentIf true on excused p.link where
  accepts files args here asks made := by
    by_cases ex : excused files args
    · exact .inr ex
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((h.selecting _ _ here asks made).resolve_right ex)
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ((h.marking _ _ _ here asks made hx).resolve_right ex)
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ((h.placing _ _ _ _ here asks made hx hy).resolve_right ex)
    exact .inl (by simpa [Pipeline.link,hx,hy,hz] using (h.writing _ _ _ _ _ here asks made hx hy hz).resolve_right ex)
  refuses files args here asks twice := by simp [Pipeline.link,h.refuses files args here asks twice]
  right files args b here asks ok := by
    simp only [Pipeline.link,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,hx,y,hy,z,hz,hb⟩ := ok
    obtain ⟨l,selected,chosen,hs⟩ := h.selects _ _ _ here asks hx
    obtain ⟨kept,hk,keeps⟩ := h.marks _ _ _ hs hy
    obtain ⟨at_,hi,laid⟩ := h.places _ _ _ _ _ hs hk keeps hz
    exact ⟨l,selected,l.right_iff.mpr ⟨chosen,kept,at_,keeps,laid,h.writes _ _ _ _ _ _ _ hs hk keeps hi laid hb⟩⟩

/-! ## The assumptions hold together -/

/-- An image with what it was linked from. -/
def with_ (b : Option ByteArray) (j : Result Job) : Option (Link × ByteArray) := do
  return (← (Link.make (← j.toOption)).toOption,← b)

private theorem with_some {b : Option ByteArray} {j : Result Job} {c i l} (hb : b = some c) (hj : j = .ok i) (hl : Link.make i = .ok l) :
    with_ b j = some (l,c) := by
  subst hb hj
  simp [with_,hl,Except.toOption]

private theorem with_image {b : Option ByteArray} {j : Result Job} {x} (h : with_ b j = some x) : b = some x.2 := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact hb

/-- The Lean linker cut into steps, though it does all of its work in the first. -/
def own : Pipeline (Link × ByteArray) Unit Unit where
  select files args := with_ (reference { passedLast := true } files args) (jobOf { lax := true, passedLast := true } files args)
  mark _ := some ()
  place _ _ := some ()
  write x _ _ := some x.2

def ownMeanings : Meanings (Link × ByteArray) Unit Unit where
  selected x l := x.1 = l ∧ l.Right x.2
  kept x _ kept := ∃ at_, x.1.Laid kept at_ ∧ x.1.Written kept at_ x.2
  placed x _ _ at_ := ∃ kept, x.1.Laid kept at_ ∧ x.1.Written kept at_ x.2

private theorem own_select {files : Files} {args : List String} {b : ByteArray} (ok : reference { passedLast := true } files args = some b) :
    ∃ l, own.select files args = some (l,b) ∧ Selects true files args l ∧ l.Right b := by
  obtain ⟨j,l,read,made,right⟩ := reference_job rfl ok
  exact ⟨l,with_some ok read made,⟨{ lax := true, passedLast := true },j,rfl,rfl,read,made⟩,right⟩

private theorem own_selected {files : Files} {args : List String} {x : Link × ByteArray} (ok : own.select files args = some x) :
    Selects true files args x.1 ∧ x.1.Right x.2 := by
  obtain ⟨l,again,selected,right⟩ := own_select (with_image ok)
  have same : x = (l,x.2) := Option.some.inj (ok.symm.trans again)
  have : x.1 = l := congrArg Prod.fst same
  exact this ▸ ⟨selected,right⟩

/-- All that `join` assumes can hold at once, on every link: the steps of `own` meet it. Those are made up, so this says nothing
about Bald's. -/
theorem own_correct : own.Correct (fun _ _ => True) (fun _ _ => False) ownMeanings where
  selects files args x _ _ ok := by
    obtain ⟨selected,right⟩ := own_selected ok
    exact ⟨x.1,selected,(x.1.right_iff.mp right).1,rfl,right⟩
  refuses files args _ _ twice := by
    cases ok : own.select files args with
    | none => rfl
    | some x =>
      obtain ⟨selected,right⟩ := own_selected ok
      exact absurd (twice _ selected) right.once
  marks x l y := by
    rintro ⟨rfl,right⟩ _
    obtain ⟨_,kept,at_,keeps,laid,written⟩ := x.1.right_iff.mp right
    exact ⟨kept,⟨at_,laid,written⟩,keeps⟩
  places x l y kept z := by
    rintro ⟨rfl,_⟩ ⟨at_,laid,written⟩ _ _
    exact ⟨at_,⟨kept,laid,written⟩,laid⟩
  writes x l y kept z at_ b := by
    rintro ⟨rfl,_⟩ _ _ ⟨old,before,written⟩ laid ok
    cases ok
    have : old = kept := funext fun i => propext ((before.all i).symm.trans (laid.all i))
    exact this ▸ written
  selecting files args _ _ links := by
    obtain ⟨b,ok⟩ := Option.isSome_iff_exists.mp (links { passedLast := true } rfl rfl)
    obtain ⟨l,made,_⟩ := own_select ok
    exact .inl (by simp [made])
  marking _ _ _ _ _ _ _ := .inl rfl
  placing _ _ _ _ _ _ _ _ _ := .inl rfl
  writing _ _ _ _ _ _ _ _ _ _ _ := .inl rfl

end MachoLink.Meaning
