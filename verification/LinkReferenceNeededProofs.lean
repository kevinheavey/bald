import LinkReferenceSystemOrigin

/-! What the search for libraries behind other libraries finds on a disk. -/
namespace LinkReference.Needed
open CoreLink (Snapshot Disk Files)
open SystemLink (Machine SharedFile)
open LinkReference.System (snap_ok lift_ok read_ok)

/-- The file at this path is a shared library for the machine. -/
def Usable (disk : Files) (s : Search) (path name : String) : Prop :=
  ∃ b lib, disk.read path = some b ∧ SharedFile.read path name b = .ok lib ∧ lib.machine = s.machine

/-- This is the library at the path, but it goes by the name that asks for it. -/
def At (disk : Files) (s : Search) (path name : String) (lib : SharedFile) : Prop :=
  ∃ b own, disk.read path = some b ∧ SharedFile.read path name b = .ok own ∧ own.machine = s.machine ∧ lib = {own with soname := name}

/-- The library is in the first usable file for its name. -/
def Found (disk : Files) (s : Search) (user lib : SharedFile) : Prop :=
  ∃ before path after, places s user lib.soname = before ++ path::after ∧ (∀ p ∈ before, ¬Usable disk s p lib.soname) ∧
    At disk s path lib.soname lib

variable {disk : Files} {s : Search}

private def Says (disk : Files) (s : Search) (path name : String) : Option SharedFile → Prop
  | none => ¬Usable disk s path name
  | some lib => At disk s path name lib

private theorem read_exact {name path : String} {b : ByteArray} (found : disk.read path = some b) :
    Says disk s path name (read s name path b) := by
  unfold read
  split
  · rename_i own h
    split
    · rename_i same
      exact ⟨b,own,found,h,beq_iff_eq.mp same,rfl⟩
    · rename_i other
      rintro ⟨c,_,a,h',m⟩; rw [found] at a; cases a; rw [h] at h'; cases h'; exact other (beq_iff_eq.mpr m)
  · rename_i h
    rintro ⟨c,_,a,h',_⟩; rw [found] at a; cases a; rw [h] at h'; cases h'

private theorem load_exact {name path : String} {out : Option SharedFile} (ok : (load s name path : Snapshot _).run disk = .ok out) :
    Says disk s path name out := by
  unfold load at ok
  obtain ⟨there,present,ok⟩ := snap_ok.mp ok
  have here : there = (disk.read path).isSome := by
    change (if disk.known path then .ok (disk.read path).isSome else .error _ : CoreLink.Result Bool) = .ok there at present
    split at present <;> cases present
    rfl
  cases found : disk.read path with
  | none =>
    simp only [here,found,Option.isSome_none,Bool.false_eq_true,ite_false] at ok
    cases Except.ok.inj ok
    rintro ⟨b,_,h,_⟩; rw [found] at h; cases h
  | some b =>
    simp only [here,found,Option.isSome_some,ite_true] at ok
    obtain ⟨b',got,ok⟩ := snap_ok.mp ok
    have := read_ok got
    rw [found] at this; cases this
    cases Except.ok.inj ok
    exact read_exact found

private theorem first_exact {name : String} {paths : List String} {out : Option SharedFile}
    (ok : (first s name paths : Snapshot _).run disk = .ok out) :
    match out with
    | none => ∀ p ∈ paths, ¬Usable disk s p name
    | some lib => ∃ before path after, paths = before ++ path::after ∧ (∀ p ∈ before, ¬Usable disk s p name) ∧ At disk s path name lib := by
  induction paths with
  | nil => cases Except.ok.inj ok; simp
  | cons path paths ih =>
    unfold first at ok
    obtain ⟨one,loaded,ok⟩ := snap_ok.mp ok
    have here := load_exact loaded
    cases one with
    | some lib => cases Except.ok.inj ok; exact ⟨[],path,paths,rfl,by simp,here⟩
    | none =>
      have rest := ih ok
      cases out with
      | none => exact fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ here) (rest p)
      | some lib =>
        obtain ⟨before,q,after,eq,free,found⟩ := rest
        exact ⟨path::before,q,after,by rw [eq]; rfl,fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ here) (free p),found⟩

/-- The needs of these libraries that are met, or that no file meets. -/
private def Closed (disk : Files) (s : Search) (libs : List SharedFile) (rest : List (SharedFile × String)) : Prop :=
  ∀ user ∈ libs, ∀ n ∈ user.needed, (∃ l ∈ libs, l.soname = n) ∨ (∀ p ∈ places s user n, ¬Usable disk s p n) ∨ (user,n) ∈ rest

private theorem follow_exact {fuel : Nat} {known out : List SharedFile} {rest : List (SharedFile × String)}
    (asks : ∀ r ∈ rest, r.1 ∈ known ∧ r.2 ∈ r.1.needed) (closed : Closed disk s known rest)
    (ok : (follow s fuel known rest : Snapshot _).run disk = .ok out) :
    Closed disk s out [] ∧ ∃ more, out = known ++ more ∧ ∀ lib ∈ more, ∃ user ∈ out, lib.soname ∈ user.needed ∧ Found disk s user lib := by
  induction fuel generalizing known rest with
  | zero =>
    cases rest with
    | nil => cases Except.ok.inj ok; exact ⟨closed,[],by simp,by simp⟩
    | cons => cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from ok)
  | succ fuel ih =>
    cases rest with
    | nil => cases Except.ok.inj ok; exact ⟨closed,[],by simp,by simp⟩
    | cons r rest =>
      obtain ⟨user,name⟩ := r
      have asked := asks _ List.mem_cons_self
      have later : ∀ r ∈ rest, r.1 ∈ known ∧ r.2 ∈ r.1.needed := fun r h => asks r (List.mem_cons_of_mem _ h)
      -- What becomes of the first request.
      have drop : ((∃ l ∈ known, l.soname = name) ∨ ∀ p ∈ places s user name, ¬Usable disk s p name) → Closed disk s known rest := fun done u hu n hn => by
        rcases closed u hu n hn with a | a | a
        · exact .inl a
        · exact .inr (.inl a)
        · rcases List.mem_cons.mp a with eq | a
          · cases eq; exact done.imp id .inl
          · exact .inr (.inr a)
      unfold follow at ok
      split at ok
      · rename_i old
        obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp old
        exact ih later (drop (.inl ⟨l,hl,beq_iff_eq.mp eq⟩)) ok
      · obtain ⟨one,search,ok⟩ := snap_ok.mp ok
        have here := first_exact search
        cases one with
        | none => exact ih later (drop (.inr here)) ok
        | some lib =>
          obtain ⟨before,path,after,eq,free,found⟩ := here
          have named : lib.soname = name := by obtain ⟨_,_,_,_,_,rfl⟩ := found; rfl
          have grow : Closed disk s (known++[lib]) (rest ++ lib.needed.map (lib,·)) := fun u hu n hn => by
            rcases List.mem_append.mp hu with hu | hu
            · rcases closed u hu n hn with ⟨l,hl,e⟩ | a | a
              · exact .inl ⟨l,List.mem_append_left _ hl,e⟩
              · exact .inr (.inl a)
              · rcases List.mem_cons.mp a with e | a
                · cases e; exact .inl ⟨lib,by simp,named⟩
                · exact .inr (.inr (List.mem_append_left _ a))
            · cases List.mem_singleton.mp hu
              exact .inr (.inr (List.mem_append_right _ (List.mem_map_of_mem hn)))
          obtain ⟨done,more,all,why⟩ := ih (fun r h => by
            rcases List.mem_append.mp h with h | h
            · exact ⟨List.mem_append_left _ (later r h).1,(later r h).2⟩
            · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h; exact ⟨by simp,hn⟩) grow ok
          refine ⟨done,lib::more,by simp [all],fun l hl => ?_⟩
          rcases List.mem_cons.mp hl with rfl | hl
          · subst named
            exact ⟨user,by rw [all]; simp [asked.1],asked.2,before,path,after,eq,free,found⟩
          · exact why l hl

/-- Each library that the search finds is needed by a library of the command or by another one that it finds, and comes
from the first usable file for its name. Every other needed name is that of a known library, or no file has it. -/
theorem libraries_exact {known out : List SharedFile} (ok : (libraries s known : Snapshot _).run disk = .ok out) :
    (∀ lib ∈ out, ∃ user, (user ∈ known ∨ user ∈ out) ∧ lib.soname ∈ user.needed ∧ Found disk s user lib) ∧
    ∀ user, (user ∈ known ∨ user ∈ out) → ∀ n ∈ user.needed,
      (∃ l, (l ∈ known ∨ l ∈ out) ∧ l.soname = n) ∨ ∀ p ∈ places s user n, ¬Usable disk s p n := by
  obtain ⟨all,ran,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  obtain ⟨closed,more,rfl,why⟩ := follow_exact (rest := known.flatMap fun lib => lib.needed.map (lib,·)) (fun r hr => by
      obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
      exact ⟨hl,hn⟩) (fun u hu n hn => .inr (.inr (List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hn⟩))) ran
  rw [List.drop_left]
  refine ⟨fun lib hl => ?_,fun user hu n hn => ?_⟩
  · obtain ⟨u,hu,rest⟩ := why lib hl
    exact ⟨u,List.mem_append.mp hu,rest⟩
  · rcases closed user (List.mem_append.mpr hu) n hn with ⟨l,hl,e⟩ | a | a
    · exact .inl ⟨l,List.mem_append.mp hl,e⟩
    · exact .inr a
    · cases a

end LinkReference.Needed
