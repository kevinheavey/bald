import LinkReferenceSystem
import SystemLinkSelectProofs

/-! Where the files of a link come from. Each object that an archive supplies is
one of its members, in the order of the archive, and a file is a library only if
it says so. -/
namespace SystemLink
open Std
open CoreLink (bind_ok Snapshot Files Member Disk)
open Choosing (Pairs)

/-- The contents of a member are bytes of the archive. In a thin archive they are
a file that it names, or a member of an archive that it names. -/
inductive Held (files : Files) (b : ByteArray) (e : CoreLink.Archive.Entry) (data : ByteArray) : Prop
  | inside (p n : Nat) (own : e.data = some data) (low : e.offset+60 ≤ p) (high : p+n ≤ b.size) (eq : data = b.extract p (p+n))
  | file (path : String) (thin : e.data = none) (plain : e.inner = none) (read : files.read path = some data)
  | nested (path : String) (outer : ByteArray) (es : List CoreLink.Archive.Entry) (x : CoreLink.Archive.Entry) (thin : e.data = none) (inner : e.inner = some x.offset)
      (read : files.read path = some outer) (members : CoreLink.Archive.read outer = .ok es) (mem : x ∈ es) (eq : x.data = some data)

private theorem before_bytes {b : ByteArray} {stop : Nat} {es : List CoreLink.Archive.Entry} (h : CoreLink.Archive.Before b stop es) :
    ∀ e ∈ es, ∀ d, e.data = some d → ∃ p n, e.offset+60 ≤ p ∧ p+n ≤ b.size ∧ d = b.extract p (p+n) := by
  induction es generalizing stop with
  | nil => simp
  | cons x es ih =>
    intro e he d hd
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨p,n,a,c,eq⟩ := h.2.1 d hd
      exact ⟨p,n,a,by omega,eq⟩
    · exact ih h.2.2 e he d hd

private theorem run_bind {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β} :
    (x >>= f).run files = .ok y ↔ ∃ a, x.run files = .ok a ∧ (f a).run files = .ok y := bind_ok

private instance : LawfulMonad Snapshot := .mk'
  (id_map := fun x => by cases x with | mk run _ => simp only [Functor.map,Bind.bind]; congr 1; funext files; cases run files <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by simp only [Bind.bind]; congr 1; funext files; cases x.run files <;> rfl)

private theorem run_lift {α : Type} {r : CoreLink.Result α} {files : Files} {y : α} : (Disk.lift r : Snapshot α).run files = .ok y ↔ r = .ok y := by
  cases r with
  | ok => exact Iff.rfl
  | error => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩

private theorem run_label {α : Type} {path : String} {r : CoreLink.Result α} {y : α} : CoreLink.label path r = .ok y ↔ r = .ok y := by
  cases r with
  | ok => exact Iff.rfl
  | error => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩

private theorem run_read {path : String} {files : Files} {y : ByteArray} (ok : (Disk.read path : Snapshot ByteArray).run files = .ok y) :
    files.read path = some y := by
  change (if files.known path then (match files.read path with | some b => _ | none => _) else _) = _ at ok
  split at ok
  · split at ok
    · rename_i h; cases ok; exact h
    · cases ok
  · cases ok

theorem fetch_held {files : Files} {file dir : String} {b : ByteArray} {es : List CoreLink.Archive.Entry} {e : CoreLink.Archive.Entry} {m : Member}
    (read : CoreLink.Archive.read b = .ok es) (mem : e ∈ es)
    (ok : (CoreLink.Archive.fetch file dir e : Snapshot Member).run files = .ok m) : Held files b e m.data := by
  unfold CoreLink.Archive.fetch at ok
  dsimp only at ok
  cases own : e.data with
  | some d =>
    rw [own] at ok; cases ok
    obtain ⟨stop,h⟩ := CoreLink.Archive.read_exact read
    obtain ⟨p,n,low,high,eq⟩ := before_bytes h e (List.mem_reverse.mpr mem) d own
    exact .inside p n own low high eq
  | none =>
    rw [own] at ok
    obtain ⟨f,hf,ok⟩ := run_bind.mp ok
    have hf := run_read hf
    cases inner : e.inner with
    | none => rw [inner] at ok; cases ok; exact .file _ own inner hf
    | some p =>
      rw [inner] at ok
      obtain ⟨xs,hxs,ok⟩ := run_bind.mp ok
      have hxs := run_label.mp (run_lift.mp hxs)
      cases found : xs.find? (·.offset == p) with
      | none => rw [found] at ok; cases ok
      | some x =>
        rw [found] at ok
        cases data : x.data with
        | none => simp only [data] at ok; cases ok
        | some d =>
          simp only [data] at ok; cases ok
          have at_ : x.offset = p := by simpa using List.find?_some found
          exact .nested _ f xs x own (at_ ▸ inner) hf hxs (List.mem_of_find?_eq_some found) data

private theorem run_mapM {α β : Type} {f : α → Snapshot β} {files : Files} {r : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, (f x).run files = .ok y → r x y) → (xs.mapM f).run files = .ok ys → Pairs r xs ys
  | [], _, _, ok => by cases ok; exact .nil
  | x::xs, ys, each, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := run_bind.mp ok
    obtain ⟨zs,more,ok⟩ := run_bind.mp ok
    cases ok
    exact .cons (each x List.mem_cons_self y one) (run_mapM (fun x h => each x (List.mem_cons_of_mem _ h)) more)

private theorem result_mapM {α β : Type} {f : α → CoreLink.Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    Pairs (fun x y => f x = .ok y) xs ys
  | [], _, ok => by cases ok; exact .nil
  | x::xs, ys, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨zs,more,ok⟩ := bind_ok.mp ok
    cases ok
    exact .cons one (result_mapM more)

/-- The candidates of an archive are its ELF members, in the order of the
archive. Each is read from the bytes of its member, with the options that change names. -/
theorem archive_members {files : Files} {r : LinkReference.System.Reader} {path : String} {b : ByteArray} {whole : Bool} {i : Input}
    (ok : (LinkReference.System.openArchive r path b whole : Snapshot Input).run files = .ok i) :
    ∃ es ms objects, CoreLink.Archive.read b = .ok es ∧ Pairs (fun e (m : Member) => Held files b e m.data) es ms ∧ i = .archive objects.toArray whole ∧
      Pairs (fun (m : Member) f => Finish.edit r.finish r.options m.path (r.finish.excluded path) m.data = .ok f)
        (ms.filter fun m => isElf m.data) objects := by
  obtain ⟨ms,load,ok⟩ := run_bind.mp ok
  obtain ⟨fs,made,ok⟩ := run_bind.mp ok
  cases ok
  obtain ⟨es,read,load⟩ := run_bind.mp load
  have read := run_label.mp (run_lift.mp read)
  rw [Array.mapM_eq_mapM_toList,← bind_pure_comp] at load
  obtain ⟨ms',got,eq⟩ := run_bind.mp load
  cases eq
  exact ⟨es,ms',fs,read,run_mapM (fun e he m h => fetch_held (file := path) (dir := ((System.FilePath.mk path).parent.getD ".").toString) read he h) got,rfl,
    result_mapM (run_lift.mp made)⟩

/-- An object remembers its file. -/
theorem ObjectFile.read_bytes {path : String} {b : ByteArray} {f : ObjectFile} (ok : ObjectFile.read path b = .ok f) : f.path = path ∧ f.bytes = b := by
  have ok := run_label.mp ok
  cases h : ObjectFile.decode b with
  | error => rw [h] at ok; cases ok
  | ok => rw [h] at ok; cases ok; exact ⟨rfl,rfl⟩

/-! ## What can be a library -/

/-- A library is an ELF file of type ET_DYN without the flag of a PIE. Its
identity is its SONAME, or the name in the command if it has none or an empty one. -/
theorem SharedFile.read_exact {path name : String} {b : ByteArray} {l : SharedFile} (ok : SharedFile.read path name b = .ok l) :
    l.path = path ∧ Machine.ofFile b = some l.machine ∧ l.machine.read b 16 2 = 3 ∧ l.machine.read b 18 2 = l.machine.code ∧
      ∃ f dyn, l.machine.format.readInfo 3 l.machine.code b 11 = .ok f ∧ f.sections.toList.find? (·.kind == 6) = some dyn ∧
        (∀ t ∈ tags l.machine b dyn, t.1 = 0x6ffffffb → t.2 &&& 0x08000000 = 0) ∧
        ((∀ t ∈ tags l.machine b dyn, t.1 ≠ 14) ∧ l.soname = name ∨
          ∃ t ∈ tags l.machine b dyn, t.1 = 14 ∧ ∃ strings bytes, f.sections[dyn.link]? = some strings ∧
            Relr.Elf.Objects.nameAt b strings t.2 = .ok bytes ∧
              l.soname = if (CoreLink.ofLetters bytes).isEmpty then name else CoreLink.ofLetters bytes) := by
  have ok := run_label.mp ok
  cases hm : Machine.ofFile b with
  | none => rw [hm] at ok; cases ok
  | some m =>
    rw [hm] at ok
    obtain ⟨f,info,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨soname,needed,_⟩,ident,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨kind,machine⟩ := Relr.Elf.Format.readInfo_kind info
    refine ⟨rfl,rfl,kind,machine,f,?_⟩
    unfold identity at ident
    cases hd : f.sections.toList.find? (·.kind == 6) with
    | none => rw [hd] at ident; cases ident
    | some dyn =>
      rw [hd] at ident
      cases hs : f.sections[dyn.link]? with
      | none => simp only [hs] at ident; cases ident
      | some strings =>
        simp only [hs] at ident
        obtain ⟨_,_,ident⟩ := bind_ok.mp ident
        obtain ⟨_,shared,ident⟩ := bind_ok.mp ident
        obtain ⟨_,_,ident⟩ := bind_ok.mp ident
        obtain ⟨_,_,ident⟩ := bind_ok.mp ident
        refine ⟨dyn,info,rfl,fun t ht tag => ?_,?_⟩
        · have := List.all_eq_true.mp (CoreLink.require_ok.mp shared) t ht
          simpa [tag] using this
        · cases last : ((tags m b dyn).filter (·.1 == 14)).getLast? with
          | none =>
            rw [last] at ident; cases ident
            have none_ := List.getLast?_eq_none_iff.mp last
            exact .inl ⟨fun t ht tag => absurd (List.filter_eq_nil_iff.mp none_ t ht) (by simp [tag]),rfl⟩
          | some t =>
            rw [last] at ident
            obtain ⟨own,named,ident⟩ := bind_ok.mp ident
            cases ident
            obtain ⟨mem,tag⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
            obtain ⟨bytes,read,eq⟩ := bind_ok.mp named
            cases eq
            exact .inr ⟨t,mem,by simpa using tag,strings,bytes,hs,read,rfl⟩

end SystemLink
