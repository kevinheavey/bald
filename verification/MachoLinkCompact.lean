import MachoLinkPieces

/-! The functions of a link and the compact records of its files belong together. -/
namespace MachoLink
open CoreLink Std Read
namespace Pieces

/-- A record whose function is nowhere. -/
theorem says_nothing {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {s : Section} {a : Atom} (size : a.size = 32)
    (fixups : a.fixups.toList = (s.fixups.toList.filter (Fixup.within (a.start,a.size))).map fun x => { x with offset := x.offset-a.start })
    (run : x.readFunction r file f a s.data = .ok none) : ∃ k v, s.Points f a.start k v ∧ x.locate r file k v = none := by
  unfold Pieces.readFunction at run
  simp only [find_shifted fixups (show 0 < a.size by omega),find_shifted fixups (show 16 < a.size by omega),find_shifted fixups (show 24 < a.size by omega)] at run
  cases f0 : s.at (a.start+0) with
  | none => rw [f0] at run; cases run
  | some y0 =>
  rw [f0] at run
  obtain ⟨p,place0,run⟩ := bind_ok.mp run
  obtain ⟨k0,v0,points0,locate0⟩ := placed f0 place0
  cases p with
  | none => exact ⟨k0,v0,points0,locate0⟩
  | some p =>
    exfalso
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases f2 : s.at (a.start+16) with
    | none =>
      rw [f2] at run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases f3 : s.at (a.start+24) with
      | none =>
        rw [f3] at run
        obtain ⟨_,z,run⟩ := bind_ok.mp run
        cases z
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases run
      | some y3 =>
        rw [f3] at run
        obtain ⟨p,_,run⟩ := bind_ok.mp run
        cases p with
        | none => obtain ⟨_,z,_⟩ := bind_ok.mp run; cases z
        | some p =>
          obtain ⟨_,z,run⟩ := bind_ok.mp run
          cases z
          obtain ⟨_,_,run⟩ := bind_ok.mp run
          cases run
    | some y2 =>
      rw [f2] at run
      simp only [Option.map_some] at run
      split at run
      · obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases f3 : s.at (a.start+24) with
        | none =>
          rw [f3] at run
          obtain ⟨_,z,run⟩ := bind_ok.mp run
          cases z
          obtain ⟨_,_,run⟩ := bind_ok.mp run
          cases run
        | some y3 =>
          rw [f3] at run
          obtain ⟨p,_,run⟩ := bind_ok.mp run
          cases p with
          | none => obtain ⟨_,z,_⟩ := bind_ok.mp run; cases z
          | some p =>
            obtain ⟨_,z,run⟩ := bind_ok.mp run
            cases z
            obtain ⟨_,_,run⟩ := bind_ok.mp run
            cases run
      · cases run

theorem from_mapM {α β : Type} {f : α → Result β} : ∀ {l : List α} {out : List β}, l.mapM f = .ok out → ∀ b ∈ out, ∃ a ∈ l.toArray, f a = .ok b
  | [], out, run, b, m => by rw [List.mapM_nil] at run; cases run; cases m
  | a :: l, out, run, b, m => by
    rw [List.mapM_cons] at run
    obtain ⟨c,one,run⟩ := bind_ok.mp run
    obtain ⟨cs,more,run⟩ := bind_ok.mp run
    cases run
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a,by simp,one⟩
    · obtain ⟨u,mu,is⟩ := from_mapM more b m
      exact ⟨u,by simp at mu ⊢; exact .inr mu,is⟩

theorem frame_some {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {z : FrameRecord} {g : Function} (run : readFrame x r file f z = .ok g) : g.length = z.length ∧ ∃ q, g.frame = some q := by
  unfold readFrame at run
  simp only at run
  split at run
  case h_2 => cases run
  split at run
  case h_2 => cases run
  split at run
  · obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; exact ⟨rfl,_,rfl⟩
  · split at run
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases run; exact ⟨rfl,_,rfl⟩
    · cases run

/-- What is assumed of the compact section `p` of a file. Compilers write one record for each function, about a place in a section. -/
structure Tidy (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) (p : Section) : Prop where
  plain : p.flags%256 = 0
  wide : ∀ y ∈ p.fixups, 0 < y.kind.width
  inside : ∀ i k v, p.Points f i k v → ∃ m off s, x.locate r file k v = some (m,off) ∧ (x.all[m]!).size ≠ 0 ∧ f.sections[k]? = some s ∧ v < s.address+s.size ∧ zeroFilled s.flags = false

/-- One compact record for a function of a file. -/
def Once (x : Pieces) (r : Resolved) (file : Nat) (f : ObjectFile) : Prop := ∀ (p q : Section) (i j : Nat) (y z : Function), p ∈ f.sections → q ∈ f.sections →
  isUnwind p = true → isUnwind q = true → i < p.size/32 → j < q.size/32 → x.Says r file f p (32*i) y → x.Says r file f q (32*j) z → y.place = z.place → y = z

/-- The atoms of a file's section. -/
theorem atoms_of {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} (there : r.files[file]? = some f) (laid : Laid x r file) {k : Nat} {p : Section} (hp : f.sections[k]? = some p) :
    ∃ rows, Read.divide f k p rows = .ok (x.atoms[file]!)[k]! := by
  have own : r.files[file]! = f := by rw [getElem!_def,there]
  obtain ⟨as,first,divide,has,-⟩ := laid.all
  rw [own] at divide
  obtain ⟨as',rows,hk,run⟩ := (divided_file divide).2 k p hp
  refine ⟨rows,?_⟩
  rw [getElem!_def (c := x.atoms),has]
  simp only
  rw [getElem!_def,hk]; exact run

/-- **Every compact record has its function in the link**: its own, or the one that `__eh_frame` describes at the same place. -/
theorem record_function {x : Pieces} {r : Resolved} (run : make r = .ok x) {file : Nat} {f : ObjectFile} (there : r.files[file]? = some f) (once : Once x r file f) {k : Nat} {p : Section}
    (hp : f.sections[k]? = some p) (unwind : isUnwind p = true) (all_tidy : ∀ q ∈ f.sections, isUnwind q = true → Tidy x r file f q) {j : Nat} (hj : j < p.size/32) :
    ∃ y, x.Says r file f p (32*j) y ∧ ∃ g ∈ x.functions, g.place = y.place ∧ ((g = y ∧ y.encoding/2^24 ≠ dwarfMode f.arch) ∨
      ((∃ z ∈ f.frames, readFrame x r file f z = .ok g) ∧ (y.encoding/2^24 = dwarfMode f.arch ∨ y.encoding = 0))) := by
  have tidy := all_tidy p (Array.mem_of_getElem? hp) unwind
  have lt := (Array.getElem?_eq_some_iff.mp there).1
  have own : r.files[file]! = f := by rw [getElem!_def,there]
  have sec : f.sections[k]! = p := by rw [getElem!_def,hp]
  have hk := (Array.getElem?_eq_some_iff.mp hp).1
  obtain ⟨parts,len,has,adds⟩ := made run
  obtain ⟨rows,divide⟩ := atoms_of there (laid run file lt) hp
  obtain ⟨fs,hfs⟩ : ∃ fs, parts[file]? = some fs := ⟨_,List.getElem?_eq_getElem (by rw [len]; exact lt)⟩
  obtain ⟨compact,frames,join,hcompact,reads,hframes⟩ := (adds file fs hfs).all
  rw [own] at join hcompact reads hframes
  obtain ⟨a,ma,start,size⟩ := (compact_atoms divide tidy.wide unwind tidy.plain).2.2 j hj
  obtain ⟨_,_,_,fixups⟩ := divided divide tidy.wide
  obtain ⟨o,ran⟩ := reads k hk (by rw [sec]; exact unwind) a ma (by omega)
  rw [sec] at ran
  cases o with
  | none =>
    obtain ⟨k',v,points,none_⟩ := says_nothing size (fixups a ma) ran
    obtain ⟨m,off,_,found,_⟩ := tidy.inside _ _ _ points
    rw [found] at none_; cases none_
  | some y =>
  have says := says size (fixups a ma) ran
  rw [start] at says
  have my : y ∈ compact := (hcompact y).mpr ⟨k,hk,by rw [sec]; exact unwind,a,ma,by omega,by rw [sec]; exact ran⟩
  refine ⟨y,says,?_⟩
  obtain ⟨sent,out⟩ := combined join
  have mem : ∀ g ∈ fs, g ∈ x.functions := fun g m => (has g).mpr ⟨fs,List.mem_of_getElem? hfs,m⟩
  by_cases stands : Stands f.arch frames y
  · exact ⟨y,mem y ((out y).mpr (.inl ⟨my,stands⟩)),rfl,.inl ⟨rfl,stands.1⟩⟩
  -- Then `__eh_frame` has it.
  have why : (y.encoding/2^24 = dwarfMode f.arch ∨ y.encoding = 0) ∧ ∃ g ∈ frames, g.place = y.place := by
    unfold Stands at stands
    by_cases d : y.encoding/2^24 = dwarfMode f.arch
    · exact ⟨.inl d,sent y my d⟩
    · by_cases z : y.encoding = 0
      · refine ⟨.inr z,?_⟩
        by_cases ex : ∃ g ∈ frames, g.place = y.place
        · exact ex
        · exact absurd ⟨d,.inr fun g m e => ex ⟨g,m,e⟩⟩ stands
      · exact absurd ⟨d,.inl z⟩ stands
  obtain ⟨why,g,mg,place⟩ := why
  have free : ∀ z ∈ compact, Stands f.arch frames z → z.place ≠ g.place := fun z mz s e => by
    obtain ⟨k',hk',u,b,mb,some_,ranz⟩ := (hcompact z).mp mz
    have hq : f.sections[k']? = some f.sections[k']! := by rw [getElem!_pos f.sections k' hk']; exact Array.getElem?_eq_getElem hk'
    have mq := Array.mem_of_getElem? hq
    have tidy' := all_tidy _ mq u
    obtain ⟨rows',divide'⟩ := atoms_of there (laid run file lt) hq
    obtain ⟨_,_,_,fixups'⟩ := divided divide' tidy'.wide
    obtain ⟨i,hi,start',size'⟩ := (compact_atoms divide' tidy'.wide u tidy'.plain).2.1 b mb some_
    have := once _ _ i j z y mq (Array.mem_of_getElem? hp) u unwind hi hj (start' ▸ Pieces.says size' (fixups' b mb) ranz) says (e.trans place)
    exact stands (this ▸ s)
  refine ⟨g,mem g ((out g).mpr (.inr ⟨mg,free⟩)),place,.inr ⟨?_,why⟩⟩
  have list : f.frames.toList.mapM (readFrame x r file f) = .ok frames.toList := by
    rw [← Array.toList_mapM,hframes]; rfl
  exact from_mapM list g (by simpa using mg)

/-- **Every function without a record in `__eh_frame` has a compact one.** -/
theorem function_record {x : Pieces} {r : Resolved} (run : make r = .ok x) (tidy : ∀ (file : Nat) (f : ObjectFile), r.files[file]? = some f → ∀ q ∈ f.sections, isUnwind q = true → Tidy x r file f q)
    {g : Function} (mg : g ∈ x.functions) (bare : g.frame = none) : ∃ (file : Nat) (f : ObjectFile) (k : Nat) (p : Section) (j : Nat), r.files[file]? = some f ∧ f.sections[k]? = some p ∧
      isUnwind p = true ∧ j < p.size/32 ∧ x.Says r file f p (32*j) g := by
  obtain ⟨parts,len,has,adds⟩ := made run
  obtain ⟨fs,mfs,mg⟩ := (has g).mp mg
  obtain ⟨file,lt,rfl⟩ := List.mem_iff_getElem.mp mfs
  have lt' : file < r.files.size := by omega
  obtain ⟨compact,frames,join,hcompact,_,hframes⟩ := (adds file _ (List.getElem?_eq_getElem lt)).all
  have there : r.files[file]? = some r.files[file]! := by rw [getElem!_pos r.files file lt']; exact Array.getElem?_eq_getElem lt'
  generalize r.files[file]! = f at *
  rcases ((combined join).2 g).mp mg with ⟨mg,_⟩ | ⟨mg,_⟩
  · obtain ⟨k,hk,u,a,ma,some_,ran⟩ := (hcompact g).mp mg
    have hp : f.sections[k]? = some f.sections[k]! := by rw [getElem!_pos f.sections k hk]; exact Array.getElem?_eq_getElem hk
    have tidy := tidy file f there _ (Array.mem_of_getElem? hp) u
    obtain ⟨rows,divide⟩ := atoms_of there (laid run file lt') hp
    obtain ⟨_,_,_,fixups⟩ := divided divide tidy.wide
    obtain ⟨j,hj,start,size⟩ := (compact_atoms divide tidy.wide u tidy.plain).2.1 a ma some_
    have says := Pieces.says size (fixups a ma) ran
    rw [start] at says
    exact ⟨file,f,k,_,j,there,hp,u,hj,says⟩
  · have list : f.frames.toList.mapM (readFrame x r file f) = .ok frames.toList := by
      rw [← Array.toList_mapM,hframes]; rfl
    obtain ⟨z,_,made_⟩ := from_mapM list g (by simpa using mg)
    obtain ⟨_,q,e⟩ := frame_some made_
    rw [e] at bare; cases bare

#print axioms record_function
#print axioms function_record
end Pieces
end MachoLink
