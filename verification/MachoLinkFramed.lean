import MachoLinkCompact
import MachoLinkFrameRuns
import MachoLinkMeaning

/-! What the finished `__eh_frame` has to say of the functions of a link, and that it does if the records that a linker keeps there say what those of the objects do. -/
namespace MachoLink
open CoreLink
open MachoLink.Meaning (Link Seen Image)
open Runtime.Frames (nops)

namespace Bald

/-- **What the finished `__eh_frame` says**: only functions of the link, and what the claim asks of each that needs its record there. -/
structure Framed (l : Link) (x : Seen) (im : Image) (all : List Runtime.Frames.Record) : Prop where
  known : ∀ r ∈ all, ∀ g, r.frame = some g → ∃ f ∈ l.pieces.functions, f.length ≠ 0 ∧ g.stop = g.start+f.length ∧ im.spot (f.piece,f.offset) = some g.start
  /-- A function that has no rules anywhere has no record. -/
  bare : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame = none → f.encoding = 0 →
    ∀ r ∈ all, ∀ g, r.frame = some g → g.start ≠ start
  needed : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame.isSome = true → ∃ r ∈ all, ∃ g, r.frame = some g ∧ g.start = start
  same : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∀ k program, f.frame = some (k,program) →
    ∀ r ∈ all, ∀ g, r.frame = some g → g.start = start → Link.Padded program g.program ∧ g.lsda = f.lsda.bind im.spot ∧
      match f.personality, g.personality with
      | none, none => True
      | some s, some a => l.Cell x im s a
      | _, _ => False

end Bald

namespace Pieces

/-- What `readFrame` makes of a record. -/
structure Frames (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (z : FrameRecord) (g : Function) : Prop where
  place : x.of r (Resolved.symbolHome file f.symbols[z.function]!) = some g.place
  length : g.length = z.length
  personality : g.personality = z.personality.map (r.referent file)
  lsda : match z.lsda with
    | none => g.lsda = none
    | some i => ∃ p, x.of r (Resolved.symbolHome file f.symbols[i]!) = some p ∧ g.lsda = some p
  frame : ∃ k, g.frame = some (k,z.program)

theorem frame_read {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {z : FrameRecord} {g : Function} (run : readFrame x r file f z = .ok g) : Frames x r file f z g := by
  unfold readFrame at run
  simp only at run
  split at run
  case h_2 => cases run
  next piece offset place =>
  split at run
  case h_2 => cases run
  split at run
  · next none_ =>
    obtain ⟨_,e,run⟩ := bind_ok.mp run
    cases e; cases run
    exact ⟨place,rfl,rfl,by rw [none_],_,rfl⟩
  · next i some_ =>
    split at run
    · next p table =>
      obtain ⟨_,e,run⟩ := bind_ok.mp run
      cases e; cases run
      exact ⟨place,rfl,rfl,by rw [some_]; exact ⟨p,table,rfl⟩,_,rfl⟩
    · cases run

theorem compact_bare {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {a : Atom} {data : ByteArray} {g : Function} (run : readFunction x r file f a data = .ok (some g)) : g.frame = none := by
  unfold readFunction at run
  simp only at run
  repeat' first
    | (cases run; done)
    | (cases run; rfl)
    | obtain ⟨_,_,run⟩ := bind_ok.mp run
    | split at run

theorem mapM_each {α β : Type} {f : α → Result β} : ∀ {l : List α} {out : List β}, l.mapM f = .ok out → ∀ a ∈ l, ∃ b ∈ out, f a = .ok b
  | [], _, _, _, m => by cases m
  | a :: l, out, run, b, m => by
    rw [List.mapM_cons] at run
    obtain ⟨c,one,run⟩ := bind_ok.mp run
    obtain ⟨cs,more,run⟩ := bind_ok.mp run
    cases run
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨c,List.mem_cons_self,one⟩
    · obtain ⟨u,mu,is⟩ := mapM_each more b m
      exact ⟨u,List.mem_cons_of_mem _ mu,is⟩

/-- A record in `__eh_frame` is that of a function of the link, unless a compact one stands for it. -/
theorem frame_function {x : Pieces} {r : Resolved} (run : make r = .ok x) {file : Nat} {f : ObjectFile} (there : r.files[file]? = some f) {z : FrameRecord} (mem : z ∈ f.frames) :
    ∃ g, Frames x r file f z g ∧ (g ∈ x.functions ∨ ∃ y ∈ x.functions, y.place = g.place ∧ y.frame = none ∧ y.encoding ≠ 0) := by
  have lt := (Array.getElem?_eq_some_iff.mp there).1
  have own : r.files[file]! = f := by rw [getElem!_def,there]
  obtain ⟨parts,len,has,adds⟩ := made run
  obtain ⟨fs,hfs⟩ : ∃ fs, parts[file]? = some fs := ⟨_,List.getElem?_eq_getElem (by rw [len]; exact lt)⟩
  obtain ⟨compact,frames,join,hcompact,_,hframes⟩ := (adds file fs hfs).all
  rw [own] at join hcompact hframes
  have list : f.frames.toList.mapM (readFrame x r file f) = .ok frames.toList := by rw [← Array.toList_mapM,hframes]; rfl
  obtain ⟨g,mg,ran⟩ := mapM_each list z (by simpa using mem)
  have mg : g ∈ frames := by simpa using mg
  have inside : ∀ g ∈ fs, g ∈ x.functions := fun g m => (has g).mpr ⟨fs,List.mem_of_getElem? hfs,m⟩
  refine ⟨g,frame_read ran,?_⟩
  by_cases free : ∃ y ∈ compact, Stands f.arch frames y ∧ y.place = g.place
  case neg => exact .inl (inside g (((combined join).2 g).mpr (.inr ⟨mg,fun y my s e => free ⟨y,my,s,e⟩⟩)))
  · obtain ⟨y,my,stands,place⟩ := free
    obtain ⟨_,_,_,_,_,_,ran'⟩ := (hcompact y).mp my
    exact .inr ⟨y,inside y (((combined join).2 y).mpr (.inl ⟨my,stands⟩)),place,compact_bare ran',stands.2.resolve_right fun none => none g mg place.symm⟩

/-- A function with rules in `__eh_frame` has them from a record there. -/
theorem function_frame {x : Pieces} {r : Resolved} (run : make r = .ok x) {g : Function} (mem : g ∈ x.functions) (some_ : g.frame.isSome = true) :
    ∃ (file : Nat) (f : ObjectFile) (z : FrameRecord), r.files[file]? = some f ∧ z ∈ f.frames ∧ Frames x r file f z g := by
  obtain ⟨parts,len,has,adds⟩ := made run
  obtain ⟨fs,mfs,mg⟩ := (has g).mp mem
  obtain ⟨file,lt,rfl⟩ := List.mem_iff_getElem.mp mfs
  have lt' : file < r.files.size := by omega
  obtain ⟨compact,frames,join,hcompact,_,hframes⟩ := (adds file _ (List.getElem?_eq_getElem lt)).all
  have there : r.files[file]? = some r.files[file]! := by rw [getElem!_pos r.files file lt']; exact Array.getElem?_eq_getElem lt'
  generalize r.files[file]! = f at *
  rcases ((combined join).2 g).mp mg with ⟨mg,_⟩ | ⟨mg,_⟩
  · obtain ⟨_,_,_,_,_,_,ran⟩ := (hcompact g).mp mg
    rw [compact_bare ran] at some_; cases some_
  · have list : f.frames.toList.mapM (readFrame x r file f) = .ok frames.toList := by rw [← Array.toList_mapM,hframes]; rfl
    obtain ⟨z,mz,made_⟩ := from_mapM list g (by simpa using mg)
    exact ⟨file,f,z,there,by simpa using mz,frame_read made_⟩

end Pieces

namespace Bald
open Pieces (Frames)

/-- **What a linker owes about the records of `__eh_frame`.** `kept` are the records of the objects that it kept, and `places` says for each file where its symbols
are in the image. -/
structure Keeps (l : Link) (x : Seen) (im : Image) (all : List Runtime.Frames.Record) (kept : Nat → FrameRecord → Prop) (places : Nat → Frames.Places) : Prop where
  /-- The unwinder reads those and no others. -/
  only : ∀ r ∈ all, ∀ g, r.frame = some g → ∃ (file : Nat) (f : ObjectFile) (z : FrameRecord) (pad : Nat), l.job.resolved.files[file]? = some f ∧ z ∈ f.frames ∧ kept file z ∧
    g = (places file).frame z pad
  reads : ∀ (file : Nat) (f : ObjectFile) (z : FrameRecord), l.job.resolved.files[file]? = some f → z ∈ f.frames → kept file z → ∃ r ∈ all, ∃ pad, r.frame = some ((places file).frame z pad)
  /-- What a record that stays leads to is in the image. -/
  there : ∀ (file : Nat) (f : ObjectFile) (z : FrameRecord) (g : Function), l.job.resolved.files[file]? = some f → z ∈ f.frames → kept file z → Frames l.pieces l.job.resolved file f z g →
    0 < z.length ∧ im.spot g.place = some ((places file).at_ z.function) ∧ (∀ i p, z.lsda = some i → l.pieces.of l.job.resolved (Resolved.symbolHome file f.symbols[i]!) = some p →
      im.spot p = some ((places file).at_ i)) ∧ ∀ i, z.personality = some i → l.Cell x im (l.job.resolved.referent file i) ((places file).cell i)
  /-- The record of a function in the image stays, or that of the one which it was merged into. -/
  alive : ∀ (file : Nat) (f : ObjectFile) (z : FrameRecord) (g : Function), l.job.resolved.files[file]? = some f → z ∈ f.frames → Frames l.pieces l.job.resolved file f z g →
    g.length ≠ 0 → ∀ start ∈ im.spot g.place, ∃ (file' : Nat) (f' : ObjectFile) (z' : FrameRecord) (g' : Function), l.job.resolved.files[file']? = some f' ∧ z' ∈ f'.frames ∧ kept file' z' ∧
      Frames l.pieces l.job.resolved file' f' z' g' ∧ im.spot g'.place = some start

/-- **Functions at one address are the same to the unwinder.** -/
structure Twins (l : Link) (x : Seen) (im : Image) : Prop where
  alike : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot f.place, ∀ g ∈ l.pieces.functions, g.length ≠ 0 → im.spot g.place = some start →
    f.length = g.length ∧ f.frame.isSome = g.frame.isSome ∧ f.encoding = g.encoding ∧ (f.frame.isSome = true → f.frame.map (·.2) = g.frame.map (·.2) ∧ f.lsda.bind im.spot = g.lsda.bind im.spot ∧
      match f.personality, g.personality with
      | none, none => True
      | some r, some q => ∀ a, l.Cell x im q a → l.Cell x im r a
      | _, _ => False)
  /-- The compact record of a function and that in `__eh_frame` agree about its length. -/
  agree : ∀ (file : Nat) (f : ObjectFile) (z : FrameRecord) (g : Function), l.job.resolved.files[file]? = some f → z ∈ f.frames → Frames l.pieces l.job.resolved file f z g →
    ∀ y ∈ l.pieces.functions, y.frame = none → y.place = g.place → y.length = g.length

theorem padded_nops (p : ByteArray) (n : Nat) : Link.Padded p (p ++ nops n) := by
  refine ⟨by simp,?_,?_⟩
  · apply Runtime.Frames.ext_bytes
    · simp
    · intro i h
      have h : i < p.size := by simp only [ByteArray.size_extract] at h; omega
      rw [Runtime.Frames.bytes_extract _ (by omega) (by simp),Nat.zero_add,Runtime.Frames.bytes_append,ite_eq_left h]
  · refine List.all_eq_true.mpr fun i mem => ?_
    have low := (List.mem_range'_1.mp mem).1
    have : (p ++ nops n).get! i = 0 := UInt8.toNat_inj.mp (by
      rw [Runtime.Frames.get_bytes,Runtime.Frames.bytes_append,ite_eq_right (by omega),Runtime.Frames.nops_byte]; rfl)
    simp [this]

theorem framed {l : Link} {x : Seen} {im : Image} {all : List Runtime.Frames.Record} {kept : Nat → FrameRecord → Prop} {places : Nat → Frames.Places}
    (made : Pieces.make l.job.resolved = .ok l.pieces) (keeps : Keeps l x im all kept places) (twins : Twins l x im) : Framed l x im all := by
  -- The function of a record that the unwinder reads.
  have of_ : ∀ r ∈ all, ∀ g, r.frame = some g → ∃ (file : Nat) (f : ObjectFile) (z : FrameRecord) (pad : Nat) (u v : Function), l.job.resolved.files[file]? = some f ∧ z ∈ f.frames ∧ kept file z ∧
      g = (places file).frame z pad ∧ Frames l.pieces l.job.resolved file f z u ∧ 0 < z.length ∧ im.spot u.place = some g.start ∧ v ∈ l.pieces.functions ∧ v.place = u.place ∧
      v.length = z.length ∧ (v = u ∨ v.frame = none ∧ v.encoding ≠ 0) := by
    intro r mr g is
    obtain ⟨file,f,z,pad,hf,mz,stays,rfl⟩ := keeps.only r mr g is
    obtain ⟨u,says,has⟩ := Pieces.frame_function made hf mz
    obtain ⟨some_,spot,_,_⟩ := keeps.there file f z u hf mz stays says
    rcases has with mu | ⟨y,my,place,bare,rules⟩
    · exact ⟨file,f,z,pad,u,u,hf,mz,stays,rfl,says,some_,spot,mu,rfl,says.length,.inl rfl⟩
    · exact ⟨file,f,z,pad,u,y,hf,mz,stays,rfl,says,some_,spot,my,place,(twins.agree file f z u hf mz says y my bare place).trans says.length,.inr ⟨bare,rules⟩⟩
  refine ⟨fun r mr g is => ?_,fun f mf some_ start spot bare none_ r mr g is same => ?_,fun f mf some_ start spot framed => ?_,fun f mf some_ start spot k program is r mr g is' same => ?_⟩
  · obtain ⟨_,_,z,pad,u,v,_,_,_,rfl,_,some_,spot,mv,place,length,_⟩ := of_ r mr g is
    exact ⟨v,mv,by omega,by rw [length]; rfl,by change im.spot v.place = _; rw [place]; exact spot⟩
  · obtain ⟨_,_,z,pad,u,v,_,_,_,_,says,some',spot',mv,place,length,which⟩ := of_ r mr g is
    obtain ⟨-,frames,rules,-⟩ := twins.alike f mf some_ start spot v mv (by omega) (by rw [place,spot',same])
    obtain ⟨_,frame⟩ := says.frame
    rcases which with rfl | ⟨_,h⟩
    · rw [bare,frame] at frames; cases frames
    · exact h (by rw [← rules,none_])
  · obtain ⟨file,o,z,hf,mz,says⟩ := Pieces.function_frame made mf framed
    obtain ⟨file',f',z',g',hf',mz',stays,says',spot'⟩ := keeps.alive file o z f hf mz says some_ start spot
    obtain ⟨r,mr,pad,is⟩ := keeps.reads file' f' z' hf' mz' stays
    obtain ⟨_,at_,_⟩ := keeps.there file' f' z' g' hf' mz' stays says'
    exact ⟨r,mr,_,is,by rw [spot'] at at_; exact (Option.some.inj at_).symm⟩
  · obtain ⟨file,o,z,pad,u,v,hf,mz,stays,rfl,says,some',spot',mv,place,length,which⟩ := of_ r mr g is'
    obtain ⟨-,frames,-,alike⟩ := twins.alike f mf some_ start spot v mv (by omega) (by rw [place,spot',same])
    rcases which with rfl | ⟨none_,_⟩
    case inr => rw [is,none_] at frames; cases frames
    obtain ⟨programs,tables,persons⟩ := alike (by rw [is]; rfl)
    obtain ⟨_,frame⟩ := says.frame
    obtain ⟨_,_,table,cell⟩ := keeps.there file o z v hf mz stays says
    rw [is,frame] at programs
    cases programs
    refine ⟨padded_nops _ _,?_,?_⟩
    · rw [tables]
      have lsda := says.lsda
      cases some_ : z.lsda with
      | none => rw [some_] at lsda; simp only at lsda; rw [lsda]; simp [Frames.Places.frame,some_]
      | some i =>
        rw [some_] at lsda
        obtain ⟨p,home,is⟩ := lsda
        rw [is]
        simp only [Frames.Places.frame,some_,Option.map_some,Option.bind_some,table i p some_ home]
    · have person := says.personality
      cases some_ : z.personality with
      | none =>
        rw [some_] at person
        rw [person] at persons
        simp only [Frames.Places.frame,some_,Option.map_none]
        cases named : f.personality with
        | none => trivial
        | some q => rw [named] at persons; exact persons
      | some i =>
        rw [some_] at person
        rw [person] at persons
        simp only [Frames.Places.frame,some_,Option.map_some]
        cases named : f.personality with
        | none => rw [named] at persons; exact persons
        | some q => rw [named] at persons; exact persons _ (cell i some_)

#print axioms framed
end Bald
end MachoLink
