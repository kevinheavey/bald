import MachoLinkBaldRuntime

/-! Which files with Bald's load commands dyld, the kernel and the unwinder can read (`Readable`), said of the numbers in these commands.

What the stage asks for comes from several parts of a linker. `Laid` is about the addresses of segments and sections, `Guarded`
about what a program may do with them, `Closed` about the places of tables
in `__LINKEDIT`, `Marked` about the header, and `Listed` about what the tables say. `readable` puts them together. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Loads
open CoreLink Tables Image MachoLink.Meaning

/-! ## Tables one behind the other -/

/-- Each range that isn't empty starts where the ones before it ended, or later. -/
def Follow : Nat → List (Nat × Nat) → Nat → Prop
  | a, [], e => a ≤ e
  | a, (p,n) :: l, e => n = 0 ∧ Follow a l e ∨ a ≤ p ∧ Follow (p+n) l e

theorem Follow.le : ∀ {l : List (Nat × Nat)} {a e : Nat}, Follow a l e → a ≤ e
  | [], _, _, h => h
  | (p,n) :: l, a, e, h => by
    rcases h with ⟨_,h⟩ | ⟨less,h⟩
    · exact h.le
    · have := h.le; omega

theorem Follow.inside : ∀ {l : List (Nat × Nat)} {a e : Nat}, Follow a l e → ∀ t ∈ l, t.2 = 0 ∨ a ≤ t.1 ∧ t.1+t.2 ≤ e
  | [], _, _, _, _, h => by cases h
  | (p,n) :: l, a, e, h, t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · rcases h with ⟨z,_⟩ | ⟨less,h⟩
      · exact .inl z
      · exact .inr ⟨less,h.le⟩
    · rcases h with ⟨_,h⟩ | ⟨less,h⟩
      · exact h.inside t ht
      · exact (h.inside t ht).imp_right fun x => ⟨by omega,x.2⟩

theorem Follow.apart : ∀ {l : List (Nat × Nat)} {a e : Nat}, Follow a l e → l.Pairwise fun x y => Apart x.1 x.2 y.1 y.2
  | [], _, _, _ => .nil
  | (p,n) :: l, a, e, h => by
    rcases h with ⟨z,h⟩ | ⟨_,h⟩
    · exact List.pairwise_cons.mpr ⟨fun _ _ => .inl z,h.apart⟩
    · exact List.pairwise_cons.mpr ⟨fun t ht => .inr ((h.inside t ht).imp_right fun x => .inl x.1),h.apart⟩

theorem Follow.raise : ∀ {l : List (Nat × Nat)} {a c e : Nat}, a ≤ c → Follow c l e → Follow a l e
  | [], _, _, _, less, h => Nat.le_trans less h
  | (_,_) :: _, _, _, _, less, h => h.imp (fun h => ⟨h.1,h.2.raise less⟩) fun h => ⟨Nat.le_trans less h.1,h.2⟩

/-- Tables that are left out change nothing for the others. -/
theorem Follow.sublist {l m : List (Nat × Nat)} (s : m.Sublist l) : ∀ {a e : Nat}, Follow a l e → Follow a m e := by
  induction s with
  | slnil => exact fun h => h
  | cons x _ ih =>
    intro a e h
    rcases h with ⟨_,h⟩ | ⟨less,h⟩
    · exact ih h
    · exact (ih h).raise (by omega)
  | cons_cons x _ ih => exact fun h => h.imp (fun h => ⟨h.1,ih h.2⟩) fun h => ⟨h.1,ih h.2⟩

/-- The same tables, though the empty ones may be elsewhere. -/
inductive Alike : List (Nat × Nat) → List (Nat × Nat) → Prop
  | nil : Alike [] []
  | cons {x y : Nat × Nat} {l m : List (Nat × Nat)} : y.2 = x.2 ∧ (x.2 ≠ 0 → y.1 = x.1) → Alike l m → Alike (x :: l) (y :: m)

theorem Follow.same {l m : List (Nat × Nat)} (s : Alike l m) : ∀ {a e : Nat}, Follow a l e → Follow a m e := by
  induction s with
  | nil => exact fun h => h
  | @cons x y l m h _ ih =>
    intro a e f
    by_cases z : x.2 = 0
    · refine .inl ⟨h.1.trans z,ih ?_⟩
      rcases f with ⟨_,f⟩ | ⟨less,f⟩
      · exact f
      · exact f.raise (by omega)
    · obtain ⟨less,f⟩ := f.resolve_left fun n => z n.1
      rw [show y = x from Prod.ext (h.2 z) h.1]
      exact .inr ⟨less,ih f⟩

namespace Commands
variable (c : Commands)

/-- The tables' places and sizes, in the order of the file. -/
def ordered : List (Nat × Nat) :=
  (match c.fixups with
    | .inl (a,b) => [a,b]
    | .inr [a,b,w,l,e] => [a,b,w,l,e]
    | .inr _ => []) ++
  [c.starts,c.data,(c.symbols.1,16*c.symbols.2.1),(c.kinds.2.2.2.1,4*c.kinds.2.2.2.2),(c.symbols.2.2.1,c.symbols.2.2.2)] ++ c.signature.toList

theorem ordered_perm : (c.tables.map fun t => (t.offset,t.size)).Perm c.ordered := by
  have middle (x : Option (Nat × Nat)) : ([(c.symbols.1,16*c.symbols.2.1),(c.symbols.2.2.1,c.symbols.2.2.2),(c.kinds.2.2.2.1,4*c.kinds.2.2.2.2),(c.starts.1,c.starts.2),
      (c.data.1,c.data.2)] ++ x.toList).Perm ([(c.starts.1,c.starts.2),(c.data.1,c.data.2),(c.symbols.1,16*c.symbols.2.1),(c.kinds.2.2.2.1,4*c.kinds.2.2.2.2),
        (c.symbols.2.2.1,c.symbols.2.2.2)] ++ x.toList) := by
    refine List.Perm.append_right _ ?_
    rw [List.perm_iff_count]
    intro t
    simp only [List.count_cons,List.count_nil]
    omega
  have back : (c.signature.toList.map fun s => ((⟨"code signature",s.1,s.2⟩ : Table).offset,(⟨"code signature",s.1,s.2⟩ : Table).size)) = c.signature.toList := by
    cases c.signature <;> rfl
  unfold tables ordered
  rw [List.map_append,List.map_append,List.map_map,List.append_assoc,List.append_assoc]
  refine List.Perm.append (List.Perm.of_eq ?_) ?_
  · split <;> rename_i e <;> simp [e]
  · exact (List.Perm.of_eq (congrArg _ back)).trans (middle _)

/-- The reader leaves out empty tables. -/
theorem listed_tables (arch : Arch) : (c.view arch).tables.toList = c.tables.filter (·.size != 0) := by
  show (c.tables.flatMap fun t => (kept t).toList).toArray.toList = _
  rw [List.toList_toArray]
  induction c.tables with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    unfold kept
    by_cases h : t.size = 0 <;> simp [h]

/-! ## What the parts of a linker owe -/

/-- A section is where its segment says, in memory and in the file. -/
structure Fitted (b : ByteArray) (headers : Nat) (s : Segment) (r : Row) : Prop where
  aligned : r.address%2^r.align = 0
  inside : Within r.address r.size s.address s.size
  file : if r.view.zero then r.offset = 0 ∧ zeros b (s.offset+(r.address-s.address)) (min r.size (s.stored-(r.address-s.address))) = true
    else r.size = 0 ∨ s.view.region.position r.address r.size = some r.offset ∧ headers ≤ r.offset

/-- **Addresses.** Segments and sections share nothing, start on pages, and are in the file. Layout owes this. -/
structure Laid (arch : Arch) (b : ByteArray) : Prop where
  memory : c.segments.Pairwise fun s t => Apart s.1.address s.1.size t.1.address t.1.size
  file : c.segments.Pairwise fun s t => Apart s.1.offset s.1.stored t.1.offset t.1.stored
  fits : ∀ s ∈ c.segments, s.1.stored ≤ s.1.size ∧ s.1.offset+s.1.stored ≤ b.size ∧ s.1.address+s.1.size ≤ 2^63
  paged : ∀ s ∈ c.segments, s.1.address%arch.page = 0 ∧ (s.1.stored ≠ 0 → s.1.offset%arch.page = 0)
  header : ∃ s ∈ c.segments, s.1.offset = 0 ∧ 32+(Loads.bytes c.loads).length ≤ s.1.stored ∧ bit s.1.protection 0 = true
  rows : ∀ s ∈ c.segments, ∀ r ∈ s.2, Fitted b (32+(Loads.bytes c.loads).length) s.1 r
  sections : (c.segments.flatMap (·.2)).Pairwise fun r t => Apart r.address r.size t.address t.size

/-- **Access.** What the kernel and dyld let a program do with its memory. -/
structure Guarded (arch : Arch) : Prop where
  /-- No segment starts with an access that it may not have, and none is writable code. -/
  access : ∀ s ∈ c.segments, (∀ k < 3, bit s.1.protection k = true → bit s.1.maximum k = true) ∧
    (arch ≠ .x64 → ¬(bit s.1.protection 1 = true ∧ bit s.1.protection 2 = true))
  null : c.kind = 2 → ∀ s ∈ c.segments, (bit s.1.protection 0 || bit s.1.protection 1 || bit s.1.protection 2) = true → arch.page ≤ s.1.address

/-- **Tables.** `__LINKEDIT` comes last, holds them one behind the other, and ends the file. -/
structure Closed (b : ByteArray) : Prop where
  last : ∃ s, c.segments.getLast? = some s ∧ titled s.1.title = "__LINKEDIT" ∧ s.1.protection = 1 ∧ s.1.offset+s.1.stored = b.size ∧
    Follow s.1.offset c.ordered b.size
  symbols : c.symbols.1 ≤ b.size

/-- **Flags.** The header says what else there is. -/
structure Marked : Prop where
  entry : c.main.isSome = decide (c.kind = 2) ∧ c.install.isSome = decide (c.kind = 6)
  linked : bit c.flags 2 = true
  moves : c.kind = 2 → bit c.flags 21 = true
  threads : ∀ s ∈ c.segments, ∀ r ∈ s.2, r.flags%256 = 0x13 → bit c.flags 23 = true
  passes : bit c.flags 20 = true → ∀ y ∈ c.libraries, y.loading ≠ .reexport

end Commands

/-- **What the tables say.** Whoever makes pointers, exports, stubs and symbols owes this. The words are those of `Facts`. -/
structure Listed (b : ByteArray) (v : View) : Prop where
  starts : ∀ e ∈ v.entry, v.Starts e
  initializers : ∀ a ∈ v.initializers.toList, v.runs a
  writable : ∀ p ∈ v.pointers.toList, ∃ s ∈ v.segments.toList, s.region.write = true ∧ (s.region.position p.address 8).isSome = true
  once : v.pointers.toList.Pairwise Pointer.Clear
  origins : ∀ p ∈ v.pointers.toList, v.Bound p
  deferred : ∀ p ∈ v.pointers.toList, v.Deferred b (· ∈ v.places) p
  exports : ∀ e ∈ v.exports.toList, v.Leads e.target
  symbols : ∀ s ∈ v.symbols.toList, v.Sits s.place
  offered : bit v.flags 2 = true → ∀ s ∈ v.offers, v.Offered (· ∈ v.answers) (· ∈ v.exports.toList.map (·.name)) s
  imported : ∀ p ∈ v.pointers.toList, p.Imported (· ∈ v.imports) (· ∈ v.names)
  slots : ∀ s ∈ v.slots, v.Filled b (· ∈ v.words) s
  stubs : ∀ s ∈ v.stubs, v.Jumps b (· ∈ v.signed) s
  callbacks : (∀ a ∈ v.callbacks, v.Ready b (· ∈ v.places.map (·.1)) a) ∧ ∀ p ∈ v.pointers.toList, p.address ∈ v.callbacks → v.Calls p
  weak : ((v.exports.any (·.weak)) = true → bit v.flags 15 = true) ∧
    ((v.pointers.any fun p => match p.word with | .bind .weak .. => true | _ => false) = true → bit v.flags 16 = true)

namespace Commands
variable {c : Commands}

theorem mem_rows {r : Row} : r ∈ c.segments.flatMap (·.2) ↔ ∃ s ∈ c.segments, r ∈ s.2 := List.mem_flatMap

theorem kind_zero (r : Row) : r.view.zero = Runtime.isZero r.view := by
  unfold OutputSection.zero Runtime.isZero Runtime.sectionType OutputSection.type
  simp only [List.mem_cons,List.not_mem_nil,or_false,Bool.decide_or,Bool.or_assoc]
  rfl

theorem Laid.again {arch : Arch} {b : ByteArray} (l : c.Laid arch b) (t : c.Closed b) : c.Again b where
  segments s hs := {
    file := ⟨(l.fits s hs).1,(l.fits s hs).2.1⟩
    sections := fun r hr => by
      have f := l.rows s hs r hr
      refine ⟨f.inside.1,f.inside.2,?_⟩
      have := f.file
      split at this
      · rename_i z; exact .inl (kind_zero r ▸ z)
      · exact .inr (this.imp_right (·.1)) }
  symbols := by
    obtain ⟨s,_,_,_,_,follow⟩ := t.last
    have := t.symbols
    rcases follow.inside (c.symbols.1,16*c.symbols.2.1) (by simp [ordered]) with z | z
    · simp only at z; omega
    · exact z.2
  mapped := by
    obtain ⟨s,hs,zero,long,_⟩ := l.header
    exact ⟨s,hs,zero,by omega⟩
  tables u hu := by
    obtain ⟨s,last,title,_,ends,follow⟩ := t.last
    refine (follow.inside u ?_).imp_right fun h => ⟨s,List.mem_of_getLast? last,title,h.1,by omega⟩
    unfold ordered
    rcases List.mem_cons.mp hu with rfl | hu
    · simp
    · simp only [List.mem_append]; exact .inr hu

theorem facts (g : c.Good) {arch : Arch} (arch_ : imageArch c.cpu c.subtype = some arch) {b : ByteArray} {v : View} (h : Holds b 0 c.bytes)
    (read : Image.read b = .ok v) (laid : c.Laid arch b) (guarded : c.Guarded arch) (closed : c.Closed b) (marked : c.Marked) (listed : Listed b v) : MachoLink.Facts b v := by
  have is := c.image g arch_ h read
  have segments : v.segments.toList = c.segments.map (·.1.view) := by rw [is]; exact List.toList_toArray
  have sections : v.sections.toList = (c.segments.flatMap (·.2)).map Row.view := by
    rw [is]; show (c.segments.flatMap fun s => s.2.map Row.view).toArray.toList = _
    rw [List.toList_toArray,List.map_flatMap]
  have tables : v.tables.toList = c.tables.filter (·.size != 0) := by rw [is]; exact c.listed_tables arch
  have arch' : v.arch = arch := by rw [is]; rfl
  have kind : v.kind = c.kind := by rw [is]; rfl
  have flags : v.flags = c.flags := by rw [is]; rfl
  have headers : v.headers = 32+(Loads.bytes c.loads).length := by rw [is]; rfl
  have loader : v.loader.isSome = c.main.isSome := by rw [is]; show (c.main.map _).isSome = _; simp
  have each {p : MachoLink.Segment → Prop} (h : ∀ s ∈ c.segments, p s.1.view) : ∀ s ∈ v.segments.toList, p s := by
    rw [segments]
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact h t ht
  obtain ⟨last,last_,title,protection,ends,follow⟩ := closed.last
  exact {
    memory := by rw [segments,List.pairwise_map]; exact laid.memory
    file := by rw [segments,List.pairwise_map]; exact laid.file
    fits := each laid.fits
    paged := by rw [arch']; exact each laid.paged
    access := by
      rw [arch']
      refine each fun s hs => ?_
      obtain ⟨may,code⟩ := guarded.access s hs
      exact ⟨may 0 (by decide),may 1 (by decide),may 2 (by decide),code⟩
    null := by rw [arch',kind]; exact fun k => each (guarded.null k)
    header := by
      obtain ⟨s,hs,h⟩ := laid.header
      rw [segments,headers]
      exact ⟨_,List.mem_map_of_mem hs,h⟩
    placed := by
      rw [sections]
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨s,hs,hr⟩ := mem_rows.mp hr
      have f := laid.rows s hs r hr
      refine ⟨f.aligned,s.1.view,by rw [segments]; exact List.mem_map_of_mem hs,?_,f.inside,?_⟩
      · exact ((g.segments s hs).2.2 r hr).2.2.1.symm
      · rw [headers]; exact f.file
    sections := by rw [sections,List.pairwise_map]; exact laid.sections
    last := by
      have back : v.segments.back? = some last.1.view := by
        rw [← Array.getLast?_toList,segments,List.getLast?_map,last_]; rfl
      unfold View.Closes
      rw [back]
      refine ⟨title,?_,?_,?_,ends,fun t ht => ?_⟩
      · show bit last.1.protection 0 = true; rw [protection]; decide
      · show bit last.1.protection 1 = false; rw [protection]; decide
      · show bit last.1.protection 2 = false; rw [protection]; decide
      · rw [tables,List.mem_filter] at ht
        have := follow.inside _ (c.ordered_perm.mem_iff.mp (List.mem_map_of_mem ht.1))
        have some_ : t.size ≠ 0 := by simpa using ht.2
        have := this.resolve_left some_
        exact ⟨this.1,by show _ ≤ last.1.offset+last.1.stored; rw [ends]; exact this.2⟩
    tables := by
      rw [tables]
      refine List.Pairwise.filter _ ?_
      have := (c.ordered_perm.pairwise_iff (R := fun x y => Apart x.1 x.2 y.1 y.2) (by unfold Apart; omega)).mpr follow.apart
      rwa [List.pairwise_map] at this
    entry := by
      rw [kind]
      have a : v.entry.isSome = c.main.isSome := by rw [is]; show (c.main.map _).isSome = _; simp
      have d : v.install.isSome = c.install.isSome := by rw [is]; show (c.install.map _).isSome = _; simp
      rw [a,d]; exact marked.entry
    threads := by
      rw [flags,← Array.any_toList,sections]
      intro h
      obtain ⟨i,hi,t⟩ := List.any_eq_true.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨s,hs,hr⟩ := mem_rows.mp hr
      exact marked.threads s hs r hr (show r.view.type = 0x13 by simpa using t)
    passes := by
      rw [flags]
      intro h d hd
      have : v.dependencies.toList = c.libraries.map fun y => (⟨Image.letters y.name,y.loading,y.current,y.compatibility⟩ : Dependency) := by
        rw [is]; exact List.toList_toArray
      rw [this] at hd
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
      exact marked.passes h y hy
    linked := by
      rw [flags,marked.linked,loader,marked.entry.1,kind]
      by_cases k : c.kind = 2 <;> simp [k]
    moves := by rw [flags,kind]; exact fun _ k _ => marked.moves k
    starts := listed.starts, initializers := listed.initializers, writable := listed.writable, once := listed.once, origins := listed.origins
    deferred := listed.deferred, exports := listed.exports, symbols := listed.symbols, offered := listed.offered, imported := listed.imported
    slots := listed.slots, stubs := listed.stubs, callbacks := listed.callbacks, weak := listed.weak }

/-- What the unwinder, debuggers and the kernel find in the tables, given the header that they see. -/
structure Used (r : Runtime.Contents) (b : ByteArray) (pointers : List Pointer) : Prop where
  unwind : Runtime.Unwinding b r.header pointers r.unwind
  starts : Runtime.Starts.Valid b r.header r.starts
  separated : ∀ x ∈ r.unwind, x.found.start < x.stop → x.found.encoding ≠ 0 → x.found.start ∈ r.starts
  threads : r.threads.Valid b r.header pointers
  signature : match r.header.signature, r.signature with
    | none, none => True
    | some blob, some d => d.Valid b r.header blob
    | _, _ => False

/-- **The file can be read**, and what is found in it is what its parts say. -/
theorem readable (g : c.Good) {arch : Arch} (arch_ : imageArch c.cpu c.subtype = some arch) {b : ByteArray} {v : View} (h : Holds b 0 c.bytes)
    (read : Image.read b = .ok v) (laid : c.Laid arch b) (guarded : c.Guarded arch) (closed : c.Closed b) (marked : c.Marked) (listed : Listed b v)
    {r : Runtime.Contents} (same : r.header = c.runtime arch b) (used : Used r b (v.pointers.toList.filter (·.stage == .start))) : Readable (seen b v r) b :=
  ⟨v,r,read,facts g arch_ h read laid guarded closed marked listed,
    { header := by rw [same]; exact c.runtime_read g arch_ h (laid.again closed)
      unwind := used.unwind, starts := used.starts, separated := .inr used.separated, threads := used.threads, signature := used.signature },rfl⟩

end Commands
end MachoLink.Loads
