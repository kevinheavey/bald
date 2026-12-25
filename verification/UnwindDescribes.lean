import UnwindDelivers

/-! What the claim's list of the functions with unwind records says about each of them: its record and header are among those of its section, and the relocation at its
address names its code. -/
namespace SystemLink.Stages
open Std Relr Meaning

variable {p : Selection} {kept : Section → Bool} {ds : List Described}

/-- A function in the list. `rs` are the records of its section, and `x` is the relocation at the address. -/
structure Describes (p : Selection) (kept : Section → Bool) (d : Described) (rs : Array Frames.Record) (x : Reloc) (off : Nat) : Prop where
  record : d.record ∈ rs
  header : d.header ∈ rs
  owner : d.record.cie = some d.header.start
  first : d.header.cie = none
  subject : d.record.subject = .ok x
  place : p.link.place (p.link.key p.atoms[d.atom]!.file x.symbol) = .inside d.code.1 d.code.2 off
  offset : d.offset = off+x.addend
  stays : kept d.code = true
  encodes : Frames.encoding p.atoms[d.atom]!.data.data d.header.start = .ok d.encoding
  size : Frames.extent p.atoms[d.atom]!.data.data d.encoding (d.record.start+8) = .ok d.size
  some_ : d.size ≠ 0
  whole : Case.whole p.link.source.files[d.code.1]!.sections[d.code.2]! = true

theorem describes_in {i : Nat} {all : Array Frames.Record} : ∀ {rs : List Frames.Record} {hs : HashMap Nat Frames.Record} {ds : List Described}, describedIn p kept i hs rs = .ok ds →
    (∀ r ∈ rs, r ∈ all) → (∀ (s : Nat) h, hs[s]? = some h → h ∈ all ∧ h.start = s ∧ h.cie = none) → ∀ d ∈ ds, d.atom = i ∧ ∃ x off, Describes p kept d all x off
  | [], _, _, ok, _, _ => by simp only [describedIn,pure,Except.pure,Except.ok.injEq] at ok; subst ok; simp
  | r :: rest, hs, ds, ok, inside, known => by
    cases kind : r.cie with
    | none =>
      simp only [describedIn,kind] at ok
      refine describes_in ok (fun r m => inside r (List.mem_cons_of_mem _ m)) fun s h found => ?_
      rw [HashMap.getElem?_insert] at found
      split at found
      · rename_i same; cases found; exact ⟨inside _ List.mem_cons_self,by simpa using same,kind⟩
      · exact known s h found
    | some start =>
      obtain ⟨one,others,own,later,rfl⟩ := describedIn_cons kind ok
      intro d m
      rcases List.mem_append.mp m with m | m
      · simp only [describedIn,kind,bind,Except.bind,pure,Except.pure] at own
        split at own
        next h found =>
          obtain ⟨mh,isStart,first⟩ := known _ _ found
          cases sub : r.subject with
          | error => simp [sub] at own
          | ok x =>
            simp only [sub] at own
            split at own
            next f n off place =>
              split at own
              · cases own; cases m
              · rename_i stays
                split at own
                · cases own
                · rename_i enc encodes
                  split at own
                  · cases own
                  · rename_i size ext
                    split at own
                    · cases own
                    · rename_i u req
                      split at own
                      · cases own; cases m
                      · rename_i some_
                        cases own
                        obtain rfl := List.mem_singleton.mp m
                        refine ⟨rfl,x,off,inside _ List.mem_cons_self,mh,by rw [kind,isStart],first,sub,place,rfl,by simpa using stays,by rw [isStart]; exact encodes,ext,by simpa using some_,?_⟩
                        simp only [require] at req
                        split at req
                        · assumption
                        · cases req
            next => cases own; cases m
        next => cases own
      · exact describes_in later (fun r m => inside r (List.mem_cons_of_mem _ m)) known d m

/-- **Each function of the list has its record in a section of unwind data.** -/
theorem describes (all : described p kept = .ok ds) {d : Described} (m : d ∈ ds) : d.atom < p.atoms.size ∧ Frames.named p.atoms[d.atom]!.data = true ∧
    ∃ rs x off, Frames.records p.atoms[d.atom]!.data = .ok rs ∧ Describes p kept d rs x off := by
  have each : ∀ {f : Nat → Result (List Described)} {is : List Nat} {out : List (List Described)}, is.mapM f = .ok out → ∀ own ∈ out, ∃ i ∈ is, f i = .ok own := by
    intro f is
    induction is with
    | nil => intro _ ok i mem; cases ok; cases mem
    | cons j is ih =>
      intro out ok own mem
      rw [List.mapM_cons] at ok
      cases one : f j with
      | error => simp [one,bind,Except.bind] at ok
      | ok first =>
        cases others : is.mapM f with
        | error => simp [one,others,bind,Except.bind] at ok
        | ok rest =>
          simp only [one,others,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
          subst ok
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨j,List.mem_cons_self,one⟩
          · obtain ⟨i,at_,is⟩ := ih others own mem
            exact ⟨i,List.mem_cons_of_mem _ at_,is⟩
  unfold described at all
  simp only [bind,Except.bind] at all
  split at all
  next => cases all
  next out ok =>
    cases all
    obtain ⟨own,mem,there⟩ := List.mem_flatten.mp m
    obtain ⟨i,inside,run⟩ := each ok own mem
    split at run
    · cases run; cases there
    · rename_i named
      split at run
      next => cases run
      next rs read =>
        obtain ⟨atom,x,off,is⟩ := describes_in run (all := rs) (fun r m => by simpa using m) (fun s h found => by simp at found) d there
        subst atom
        exact ⟨List.mem_range.mp inside,by simpa using named,rs,x,off,read,is⟩

#print axioms describes
end SystemLink.Stages
