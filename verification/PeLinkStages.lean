import PeLinkClaim

/-! The claim about whole PE links, cut into what each stage of a linker owes. See clanker-docs/pe-link-claim.md.

A linker selects files and definitions (`Link`), decides what stays (`Keeps`), gives everything an address (`Places`) and
writes the file. The last step has zones that can be proved apart, the fields of `Written`. `right_iff` says that a
file is right exactly if all of them hold, so no stage has to show more than the claim needs. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr

/-! ## What stays -/

/-- What a symbol stands for is there, if it is a place. -/
def Link.Referent.Kept (kept : Thing → Bool) : Referent → Prop
  | .place t _ => kept t = true
  | .imported t => kept t = true
  | .number _ => True

/-- A name of the command line stands for something that stays. -/
def Link.Named (l : Link) (kept : Thing → Bool) (name : String) : Prop :=
  ∃ t offset, l.named name = .ok (.place t offset) ∧ kept t = true

/-- **Liveness.** Everything that the kept things need is kept. More can be. -/
structure Keeps (l : Link) (kept : Thing → Bool) : Prop where
  entry : ∀ name, l.entry = some name → l.Named kept name
  exports : ∀ a ∈ l.asked, ∀ name, a.target = .inr name → l.Named kept name
  /-- The directories that the C runtime defines. -/
  directories : ∀ name ∈ l.directories, ∀ t offset,
    l.named name = .ok (.place t offset) → kept t = true
  /-- What a relocated field leads to. `lists` are fields that the linker fills in for itself. -/
  fields : ∀ f n s, kept (.part f n) = true → l.section? f n = some s → ∀ q ∈ s.fixups.toList, ∃ rule, l.rule? q = .ok rule ∧
    (rule.isSome = true → l.lists f q = false → ∃ to, l.referent f q.target = .ok to ∧ to.Kept kept)
  jumps : ∀ f, kept (.jump f) = true → kept (.slot f 0) = true
  /-- A DLL that is loaded late needs the function that loads it. -/
  late : ∀ f n library source, kept (.slot f n) = true → l.slotOf f n = some (library,source) →
    l.options.delayed.contains library = true → l.Named kept l.options.helper
  /-- Of the lists that the C runtime walks, all members stay or none. -/
  tables : ∀ t ∈ (l.tablesOf kept).toList, (∃ m ∈ t.2, kept (.part m.file m.number) = true) →
    ∀ m ∈ t.2, kept (.part m.file m.number) = true
  /-- So do the unwind records of the functions that stay. -/
  rows : ∃ x im rows, (∀ t, (im.at t).isSome = kept t) ∧ l.rows x im = .ok rows

/-! ## Addresses -/

/-- The members of a table follow each other from `a` on, as far as addresses tell. -/
def Link.Near (l : Link) (space : Bool) (a : Nat) : List (Member × Nat) → Prop
  | [] => True
  | (m,b) :: rest => (b = up (l.align m.section_) a ∨ space = true ∧ a ≤ b) ∧ l.Near space (b+m.section_.size) rest

/-- No other member of the table `name` can be between these. -/
def Link.Close (l : Link) (name : String) : List (Member × Nat) → Prop
  | [] => True
  | (m,a) :: rest => l.Near (l.spaced name) (a+m.section_.size) rest

/-- The members of one kind in a table are in order and next to each other. -/
structure Link.Ranked (l : Link) (im : Image) (name : String) (ms : List Member) (places : List (Member × Nat)) : Prop where
  known : ∀ p ∈ places, p.1.Among ms ∧ im.at (.part p.1.file p.1.number) = some p.2
  all : ∀ m ∈ ms, ∃ p ∈ places, p.1.file = m.file ∧ p.1.number = m.number ∧ im.at (.part m.file m.number) = some p.2
  ordered : (places.map (·.1)).Pairwise fun p q => l.kind name p.section_ = l.kind name q.section_ → l.before name p q = true
  near : ∀ kind, l.Close name (places.filter fun p => l.kind name p.1.section_ == kind)

/-- **Places.** Each kept thing has an address, and no two need the same memory. -/
structure Places (l : Link) (kept : Thing → Bool) (im : Image) : Prop where
  all : ∀ t, (im.at t).isSome = kept t
  aligned : ∀ f n a s, im.at (.part f n) = some a → l.section? f n = some s →
    ((l.pointer? f n).any fun slot => im.at slot == some a) = true ∨ l.align s ∣ a
  apart : (im.place.toList.filterMap (l.span? im) ++ im.jumps l.options.machine).Pairwise Compatible
  tables : ∀ t ∈ (l.tables im).toList, (∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true) → ∃ places, l.Ranked im t.1 t.2 places
  base : ∀ name a, im.at (.made name) = some a → (name = l.options.machine.decorate "__ImageBase" ∨ name = "__image_base__") → a = 0

/-! ## The file -/

/-- The bytes of a part: each field holds what its relocation gives, and every other byte is that of the input. -/
structure Copied (l : Link) (x : Output) (im : Image) (f n : Nat) (s : Section) (a : Nat) (d : ByteArray) : Prop where
  size : d.size = s.data.size
  fields : ∃ fs, l.fields x im f s = .ok fs ∧
    (wipe d (fs.map (·.span) ++ l.completed f n s)).data = (wipe s.data (fs.map (·.span) ++ l.completed f n s)).data ∧
    (fs.map (·.span)).Pairwise Apart ∧
    ∀ q ∈ fs, q.offset+q.rule.field.width ≤ d.size ∧ q.Holds x a (Elf.number d q.offset q.rule.field.width)

/-- **Contents.** Each section is at its address, with its fields filled in and the access that it needs. -/
def Contents (l : Link) (x : Output) (im : Image) : Prop :=
  ∀ f n a, im.at (.part f n) = some a → ((l.pointer? f n).any fun slot => im.at slot == some a) = true ∨
    ∃ s, l.section? f n = some s ∧ (s.size ≠ 0 → ∃ r d, x.Shows a s.size d r ∧ allows (l.flags s) r = true ∧ Copied l x im f n s a d) ∧
      (s.size = 0 → s.fixups.size = 0)

/-- `P` holds of every relocated field in the file, with the address of its section. -/
def Link.EachField (l : Link) (x : Output) (im : Image) (P : Nat → Field → Prop) : Prop :=
  ∀ f n a s fs, im.at (.part f n) = some a → ((l.pointer? f n).any fun slot => im.at slot == some a) = false →
    l.section? f n = some s → s.size ≠ 0 → l.fields x im f s = .ok fs → ∀ q ∈ fs, P a q

/-- **Base relocations.** If Windows moves the image it corrects exactly the fields that depend on where it is. -/
def Rebased (l : Link) (x : Output) (im : Image) : Prop := l.EachField x im fun a q => q.Moves x a

/-- **Corrections.** MinGW's startup code corrects the uses of a DLL's data that the inputs do not know to be such, once each.
The linker's own names say where it finds the list. -/
structure Corrected (l : Link) (x : Output) (im : Image) : Prop where
  listed : l.EachField x im fun a q => (q.correction.all fun slot => im.corrections.contains (slot,a+q.offset,8*q.rule.field.width)) = true
  made : ∀ name a, im.at (.made name) = some a → l.Made x im name a
  found : im.corrections ≠ [] → (im.at (.made (l.options.machine.decorate listStart))).isSome = true
  once : (im.corrections.map fun c => (c.2.1,c.2.2/8)).Pairwise Apart

/-- **Imports.** The loader or the first call fills each slot with what the import library says, and nothing else is imported. -/
structure Imported (l : Link) (x : Output) (im : Image) : Prop where
  slots : ∀ f n a, im.at (.slot f n) = some a → l.Placed x im (.slot f n) a
  jumps : ∀ f a, im.at (.jump f) = some a → l.Placed x im (.jump f) a
  invites : l.Invites x.view

/-- **Exceptions.** Windows finds the row of each function that has one, and accepts its handlers. Nothing that Windows or the startup
code writes, and no code with a row of its own, lies in the memory of a section. -/
structure Excepted (l : Link) (x : Output) (im : Image) : Prop where
  rows : ∃ rows, l.rows x im = .ok rows ∧ (∀ r ∈ rows, x.rows.contains r = true) ∧
    (im.place.toList.filterMap (l.span? im) ++ im.jumps x.view.machine ++ l.strays x im rows).Pairwise Compatible
  handled : l.Handled x im

/-- **Tables of the C runtime.** Lists of functions, the thread-local template and the load configuration. -/
structure Tabled (l : Link) (x : Output) (im : Image) : Prop where
  listed : ∀ t ∈ (l.tables im).toList, (∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true) → ∃ places, l.Listed x im t.1 t.2 places
  /-- Unless no loaded file has the directory for it, or that leaves out the data (`Link.within`). Then the program can't use them. -/
  threaded : l.threadless = false → ∀ p ∈ im.places ((l.tables im).getD ".tls" []), l.within ((l.tables im).getD ".tls" []) p.1 = true → l.Threaded x p
  threads : l.Directed x im 9 l.threads
  config : l.Directed x im 10 l.config ∨ l.unconfigured = true ∧ (x.view.directory 10).1 = 0

/-- **Exports.** They are the ones that were asked for. -/
structure Exported (l : Link) (x : Output) (im : Image) : Prop where
  all : ∀ a ∈ l.asked, ∃ e ∈ x.view.exports.toList, l.Serves im e a
  only : ∀ e ∈ x.view.exports.toList, l.Asked im e
  titled : l.Titled x

/-- **Resources.** They are those of the inputs. -/
def Resourced (l : Link) (x : Output) : Prop := ∃ all, l.resources = .ok all ∧ l.Stocks all x.resources

/-- **Headers.** They say what the command asks for. -/
structure Fronted (l : Link) (x : Output) (im : Image) : Prop where
  headed : l.Headed x
  guarded : l.Guarded x
  entry : match l.entry with
    | none => x.view.entry = none
    | some name => ∃ t offset, l.named name = .ok (.place t offset) ∧ (im.reach t offset).isSome = true ∧ im.reach t offset = x.view.entry

/-- **Well-formed.** Windows accepts the file, and `x` is what it finds there. -/
structure Formed (x : Output) (r : Runtime) (b : ByteArray) : Prop where
  sound : Sound b x.view
  runtime : RuntimeFacts (x.view.memory b) r
  unwind : x.view.unwind = r.functions
  tls : x.view.tls = r.tls
  read : output b x.view r = .ok x

/-- All that the last step owes, given the addresses. -/
structure Written (l : Link) (im : Image) (b : ByteArray) (x : Output) (r : Runtime) : Prop where
  contents : Contents l x im
  rebased : Rebased l x im
  corrected : Corrected l x im
  imported : Imported l x im
  excepted : Excepted l x im
  tabled : Tabled l x im
  exported : Exported l x im
  resourced : Resourced l x
  fronted : Fronted l x im
  /-- Where an incremental link moved a function, a jump is left. A fresh link has none. -/
  routed : ∀ p ∈ im.routes.toList, l.Routed x im p.1 p.2
  formed : Formed x r b

/-! ## The stages say exactly what the claim does -/

private theorem filterMapM_ok {f : α → Result (Option β)} : ∀ {xs : List α} {ys : List β}, xs.filterMapM f = .ok ys →
    ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _ => by simp
  | x :: xs, ys, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    have rest : ∃ zs, xs.filterMapM f = .ok zs := by
      cases y with
      | none => exact ⟨_,h⟩
      | some => obtain ⟨zs,hz,_⟩ := bind_ok.mp h; exact ⟨zs,hz⟩
    obtain ⟨zs,hz⟩ := rest
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,hy⟩
    · exact filterMapM_ok hz z mem

private theorem label_ok {reason : String} {r : Result α} {x : α} (h : label reason r = .ok x) : r = .ok x := by
  cases r with
  | error => cases h
  | ok => cases h; rfl

private theorem must_ok {o : Option α} {reason : String} {x : α} (h : must o reason = .ok x) : o = some x := by
  cases o <;> simp_all [must,Option.elim]

/-- What has an address stays, given that jumps are only left for sections that have one. -/
private theorem reach_kept {im : Image} (routed : ∀ p ∈ im.routes.toList, (im.at (.part p.1.1 p.1.2.1)).isSome = true) {t : Thing}
    {offset a : Nat} (h : im.reach t offset = some a) : (im.at t).isSome = true := by
  unfold Image.reach at h
  cases t with
  | part f n =>
    cases hr : im.routes[(f,n,offset)]? with
    | some j => exact routed (_,j) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hr)
    | none =>
      simp only [hr,HOrElse.hOrElse,OrElse.orElse,Option.orElse] at h
      cases ha : im.at (.part f n) <;> simp_all
  | _ => 
    simp only [HOrElse.hOrElse,OrElse.orElse,Option.orElse] at h
    cases ha : im.at _ <;> simp_all

private theorem target_kept {l : Link} {x : Output} {im : Image}
    (routed : ∀ p ∈ im.routes.toList, (im.at (.part p.1.1 p.1.2.1)).isSome = true) {f : Nat} {q : Fixup} {t}
    (h : l.target x im f q = .ok t) : ∃ to, l.referent f q.target = .ok to ∧ to.Kept fun t => (im.at t).isSome := by
  have step : ∀ {t offset a}, l.reach im f q.target t offset = some a → (im.at t).isSome = true := by
    intro t offset a h
    unfold Link.reach at h
    split at h
    · cases ha : im.at t <;> simp_all
    · exact reach_kept routed h
  obtain ⟨to,ht,h⟩ := bind_ok.mp h
  refine ⟨to,ht,?_⟩
  cases to with
  | number => trivial
  | place t offset =>
    obtain ⟨_,h,_⟩ := bind_ok.mp h
    obtain ⟨a,h,_⟩ := bind_ok.mp h
    exact step (must_ok h)
  | imported t =>
    obtain ⟨_,h,_⟩ := bind_ok.mp h
    obtain ⟨a,h,_⟩ := bind_ok.mp h
    exact step (must_ok h)

private theorem fields_kept {l : Link} {x : Output} {im : Image}
    (routed : ∀ p ∈ im.routes.toList, (im.at (.part p.1.1 p.1.2.1)).isSome = true) {f : Nat} {s : Section} {fs}
    (h : l.fields x im f s = .ok fs) : ∀ q ∈ s.fixups.toList, ∃ rule, l.rule? q = .ok rule ∧
      (rule.isSome = true → l.lists f q = false → ∃ to, l.referent f q.target = .ok to ∧ to.Kept fun t => (im.at t).isSome) := by
  intro q mem
  obtain ⟨y,hy⟩ := filterMapM_ok h q mem
  obtain ⟨rule,hr,hy⟩ := bind_ok.mp hy
  refine ⟨rule,hr,fun some_ no => ?_⟩
  cases rule with
  | none => cases some_
  | some rule =>
    simp only [no,Bool.false_eq_true,ite_false] at hy
    obtain ⟨_,ht,_⟩ := bind_ok.mp hy
    exact target_kept routed (label_ok ht)

/-- A pointer to imported data that is the import slot itself. -/
private theorem pointer_kept {l : Link} {im : Image} {f n a : Nat} {s : Section} (hs : l.section? f n = some s)
    (h : ((l.pointer? f n).any fun slot => im.at slot == some a) = true) : ∀ q ∈ s.fixups.toList, ∃ rule, l.rule? q = .ok rule ∧
      (rule.isSome = true → l.lists f q = false → ∃ to, l.referent f q.target = .ok to ∧ to.Kept fun t => (im.at t).isSome) := by
  cases hp : l.pointer? f n with
  | none => simp [hp] at h
  | some slot =>
    have there : (im.at slot).isSome = true := by simp [hp] at h; simp [h]
    unfold Link.pointer? at hp
    simp only [hs,Option.bind_eq_bind,Option.bind_some] at hp
    simp only [Option.bind_none] at hp
    split at hp <;> rename_i one
    · rename_i q
      split at hp
      · cases hp
      split at hp <;> rename_i rule
      · split at hp
        · cases hp
        split at hp <;> rename_i to
        · cases hp
          intro q' mem
          rw [one] at mem
          cases List.mem_singleton.mp mem
          cases hr : l.rule? q with
          | error => simp [hr,Except.toOption] at rule
          | ok => exact ⟨_,rfl,fun _ _ => ⟨_,to,there⟩⟩
        · cases hp
      · cases hp
    · cases hp

private theorem near {l : Link} {x : Output} {space : Bool} : ∀ {ps : List (Member × Nat)} {a : Nat}, l.Follows x space a ps → l.Near space a ps
  | [], _, _ => trivial
  | _ :: _, _, ⟨h,rest⟩ => ⟨h.imp id fun h => ⟨h.1,h.2.1⟩,near rest⟩

theorem right_iff {l : Link} {b : ByteArray} :
    Right l b ↔ ∃ kept im, Keeps l kept ∧ Places l kept im ∧ ∃ x r, Written l im b x r := by
  constructor
  · rintro ⟨x,r,im,h⟩
    have p := h.preserves
    have routed : ∀ p ∈ im.routes.toList, (im.at (.part p.1.1 p.1.2.1)).isSome = true := fun q mem => (p.routed q mem).2.1
    have placed := p.placed
    have machine : x.view.machine = l.options.machine := p.headed.machine
    refine ⟨fun t => (im.at t).isSome,im,?_,?_,x,r,?_⟩
    · exact {
        entry := fun name e => by
          have h := p.entry
          rw [e] at h
          obtain ⟨t,offset,h,there,_⟩ := h
          obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp there
          exact ⟨t,offset,h,reach_kept routed ha⟩
        exports := fun a mem name target => by
          obtain ⟨e,_,_,_,h⟩ := p.exported.1 a mem
          rw [target] at h
          simp only at h
          split at h
          · rename_i t offset named
            cases ha : im.reach t offset with
            | none => simp [ha] at h
            | some => exact ⟨t,offset,named,reach_kept routed ha⟩
          · cases h
        directories := fun name mem t offset named => by
          have step : ∀ i, l.Directed x im i name → (im.at t).isSome = true := by
            intro i h
            unfold Link.Directed at h
            rw [named] at h
            exact reach_kept routed h
          unfold Link.directories at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact step 9 p.threads
          · split at mem
            · cases mem
            · rename_i there
              obtain rfl := List.mem_singleton.mp mem
              exact step 10 (p.config.resolve_right fun h => there h.1)
        fields := fun f n s kept hs => by
          obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp kept
          obtain slot | ⟨s',hs',h⟩ := placed _ _ ha
          · exact pointer_kept hs slot
          cases hs.symm.trans hs'
          by_cases size : s.size = 0
          · simp [Array.eq_empty_of_size_eq_zero (h.empty size)]
          obtain ⟨_,_,_,_,_,_,hf,_⟩ := h.full size
          exact fields_kept routed hf
        jumps := fun f kept => by
          obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp kept
          obtain ⟨slot,h,_⟩ := placed _ _ ha
          simp [h]
        late := fun f n library source kept slot late => by
          obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp kept
          obtain ⟨library',source',slot',_,h⟩ := placed _ _ ha
          cases slot.symm.trans slot'
          obtain ⟨_,_,_,_,t,offset,named,h⟩ := h late
          exact ⟨t,offset,named,reach_kept routed h⟩
        tables := fun t mem some_ m hm => by
          obtain ⟨places,h⟩ := p.tables t mem some_
          obtain ⟨_,_,_,_,h⟩ := h.all m hm
          simp [h]
        rows := by
          obtain ⟨rows,h,_⟩ := p.rows
          exact ⟨x,im,rows,fun _ => rfl,h⟩ }
    · exact {
        all := fun _ => rfl
        aligned := fun f n a s ha hs => by
          refine (placed _ _ ha).imp id fun ⟨s',hs',h⟩ => ?_
          cases hs.symm.trans hs'
          exact h.aligned
        apart := by
          obtain ⟨_,_,_,h⟩ := p.rows
          exact machine ▸ (List.pairwise_append.mp h).1
        tables := fun t mem some_ => by
          obtain ⟨places,h⟩ := p.tables t mem some_
          refine ⟨places,h.known,h.all,h.ordered,?_⟩
          intro kind
          have follows := h.follows kind
          generalize places.filter _ = ps at follows
          cases ps with
          | nil => trivial
          | cons => exact near follows
        base := fun name a ha is => by
          have h := placed _ _ ha
          simp only [Link.Placed,Link.Made,is,ite_true] at h
          exact h }
    · exact {
        contents := fun f n a ha => by
          refine (placed _ _ ha).imp id fun ⟨s,hs,h⟩ => ⟨s,hs,fun full => ?_,h.empty⟩
          obtain ⟨r,d,shows,access,size,fs,hf,same,apart,each⟩ := h.full full
          exact ⟨r,d,shows,access,⟨size,fs,hf,same,apart,fun q mem => ⟨(each q mem).1,(each q mem).2.1⟩⟩⟩
        rebased := fun f n a s fs ha no hs full hf q mem => by
          obtain h | ⟨s',hs',h⟩ := placed _ _ ha
          · rw [h] at no; cases no
          cases hs.symm.trans hs'
          obtain ⟨_,_,_,_,_,fs',hf',_,_,each⟩ := h.full full
          cases hf.symm.trans hf'
          exact (each q mem).2.2.1
        corrected := {
          listed := fun f n a s fs ha no hs full hf q mem => by
            obtain h | ⟨s',hs',h⟩ := placed _ _ ha
            · rw [h] at no; cases no
            cases hs.symm.trans hs'
            obtain ⟨_,_,_,_,_,fs',hf',_,_,each⟩ := h.full full
            cases hf.symm.trans hf'
            exact (each q mem).2.2.2
          made := fun _ _ ha => placed _ _ ha
          found := p.corrected
          once := p.once }
        imported := ⟨fun _ _ _ ha => placed _ _ ha,fun _ _ ha => placed _ _ ha,h.invites⟩
        excepted := ⟨p.rows,p.handled⟩
        tabled := ⟨p.tables,p.threaded,p.threads,p.config⟩
        exported := ⟨p.exported.1,p.exported.2,p.titled⟩
        resourced := p.resources
        fronted := ⟨p.headed,p.guarded,p.entry⟩
        routed := p.routed
        formed := ⟨h.sound,h.runtime,h.unwind,h.tls,h.read⟩ }
  · rintro ⟨kept,im,_,places,x,r,w⟩
    refine ⟨x,r,im,w.formed.sound,w.formed.runtime,w.formed.unwind,w.formed.tls,w.formed.read,?_,w.imported.invites⟩
    exact {
      headed := w.fronted.headed
      guarded := w.fronted.guarded
      titled := w.exported.titled
      entry := w.fronted.entry
      placed := fun t a ha => by
        cases t with
        | slot f n => exact w.imported.slots f n a ha
        | jump f => exact w.imported.jumps f a ha
        | made name => exact w.corrected.made name a ha
        | part f n =>
          cases slot : (l.pointer? f n).any fun slot => im.at slot == some a with
          | true => exact .inl slot
          | false =>
            obtain h | ⟨s,hs,full,empty⟩ := w.contents f n a ha
            · rw [slot] at h; cases h
            refine .inr ⟨s,hs,(places.aligned f n a s ha hs).resolve_left (by simp [slot]),fun size => ?_,empty⟩
            obtain ⟨r,d,shows,access,same,fs,hf,wiped,apart,each⟩ := full size
            exact ⟨r,d,shows,access,same,fs,hf,wiped,apart,fun q mem => ⟨(each q mem).1,(each q mem).2,
              w.rebased f n a s fs ha slot hs size hf q mem,w.corrected.listed f n a s fs ha slot hs size hf q mem⟩⟩
      routed := w.routed
      corrected := w.corrected.found
      once := w.corrected.once
      rows := w.excepted.rows
      tables := w.tabled.listed
      threaded := w.tabled.threaded
      handled := w.excepted.handled
      threads := w.tabled.threads
      config := w.tabled.config
      resources := w.resourced
      exported := ⟨w.exported.all,w.exported.only⟩ }

/-! ## Leaving things out does not help -/

/-- What the command asks for leads to these, whatever a linker decides. -/
inductive Link.Needs (l : Link) : Thing → Prop
  | entry {name t offset} (asked : l.entry = some name) (is : l.named name = .ok (.place t offset)) : l.Needs t
  | «export» {a name t offset} (asked : a ∈ l.asked) (target : a.target = .inr name) (is : l.named name = .ok (.place t offset)) : l.Needs t
  | directory {name t offset} (asked : name ∈ l.directories)
      (is : l.named name = .ok (.place t offset)) : l.Needs t
  | field {f n s q rule t offset} (from_ : l.Needs (.part f n)) (section_ : l.section? f n = some s) (mem : q ∈ s.fixups.toList)
      (does : l.rule? q = .ok (some rule)) (own : l.lists f q = false) (is : l.referent f q.target = .ok (.place t offset)) : l.Needs t
  | slot {f} (from_ : l.Needs (.jump f)) : l.Needs (.slot f 0)

/-- All of it stays. -/
theorem Keeps.needs {l : Link} {kept : Thing → Bool} (h : Keeps l kept) {t : Thing} (needs : l.Needs t) : kept t = true := by
  induction needs with
  | entry asked is => obtain ⟨_,_,is',there⟩ := h.entry _ asked; cases is.symm.trans is'; exact there
  | «export» asked target is => obtain ⟨_,_,is',there⟩ := h.exports _ asked _ target; cases is.symm.trans is'; exact there
  | directory asked is => exact h.directories _ asked _ _ is
  | field _ section_ mem does own is ih =>
    obtain ⟨_,does',there⟩ := h.fields _ _ _ ih section_ _ mem
    cases does.symm.trans does'
    obtain ⟨_,is',there⟩ := there rfl own
    cases is.symm.trans is'
    exact there
  | slot _ ih => exact h.jumps _ ih

/-- Whatever the entry point, the exports and the directories lead to has an address in every right file, and with it its own bytes. -/
theorem Right.needs {l : Link} {b : ByteArray} (h : Right l b) : ∃ im x, Contents l x im ∧ ∀ t, l.Needs t → (im.at t).isSome = true := by
  obtain ⟨_,im,keeps,places,x,_,written⟩ := right_iff.mp h
  exact ⟨im,x,written.contents,fun t needs => (places.all t).trans (keeps.needs needs)⟩

/-- No file is right if the program needs a name that nothing defines, so a linker that meets the claim refuses it. -/
theorem undefined_refused {on excused bald} (h : EquivalentIf on excused bald) {c g f n s q rule reason} (here : on c) (asks : claim.asks c g)
    (needs : g.link.Needs (.part f n)) (section_ : g.link.section? f n = some s) (mem : q ∈ s.fixups.toList)
    (does : g.link.rule? q = .ok (some rule)) (own : g.link.lists f q = false) (none_ : g.link.referent f q.target = .error reason) :
    bald c = none := by
  cases made : bald c with
  | none => rfl
  | some b =>
    obtain ⟨_,_,keeps,_⟩ := right_iff.mp (h.right c g b here asks made)
    obtain ⟨_,does',there⟩ := keeps.fields _ _ _ (keeps.needs needs) section_ _ mem
    cases does.symm.trans does'
    obtain ⟨_,is,_⟩ := there rfl own
    cases none_.symm.trans is

/-! ## The join -/

/-- The stages of the claim. `Pipeline.join` proves it from what each of them owes. -/
def zones : Zones claim (Thing → Bool) Image where
  chosen g := g.clashes = none
  keeps g := Keeps g.link
  places g := Places g.link
  written g im b := ∃ x r, Written g.link im b x r
  exact_ _ _ _ := right_iff

/-- The stages can all hold at once. -/
theorem stages_hold : ∃ means, (whole (fun c => (selected c).toOption) reference).Correct zones (fun _ => True) (fun _ => False) means :=
  ⟨_,whole_correct reference_equivalent zones (fun c g asks => by simp [asks.1,Except.toOption]) fun c g _ asks ok => by
    obtain ⟨b,ok⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨g',read,no,_⟩ := reference_right ok
    cases asks.1.symm.trans read
    exact no⟩

end PeLink.Meaning
