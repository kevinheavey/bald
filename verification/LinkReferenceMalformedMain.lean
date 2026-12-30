import LinkReferenceRefusal

/-! Name the reasons for which an object counts as malformed, or is refused in LLD mode only. The tests
compare them with what the linkers refuse. -/
namespace LinkReference.Equivalence
open LinkObjects Relr.Elf Relr.Elf.Objects

def enclosed (b : ByteArray) (s : Section) : Bool :=
  s.size != 0 && bytes b s.start == 0 && bytes b (s.start+s.size-1) == 0

def restored (s : LinkEdit.Section) : Bool :=
  (s.flags &&& 0x800 != 0 || decide (12 ≤ s.data.size)) && match LinkFinish.expand s with
    | .ok t => decide (t.size ≤ 2^32) && (List.range 32).any fun n => t.align == 2^n
    | .error _ => false

/-- The rows of a table, if it relocates a loaded section. -/
def rowsOf (b : ByteArray) (f : FileInfo) (r : Section) : List LinkCrel.Record :=
  if r.kind == 4 then (List.range (r.size/24)).map fun i => StaticRelocations.row b (r.start+24*i)
  else match StaticRelocations.records b f r with
    | .ok rs => rs
    | .error _ => []

/-- Each reason and whether it holds. -/
def reasons (b : ByteArray) (f : FileInfo) : List (String × Bool) :=
  let all := f.sections.toList
  let tables := all.filter (·.relocations)
  [("huge",decide (2^32 - 1 ≤ b.size)),
   ("marked",bytes b 14 == 2 || bytes b 15 == 1),
   ("sectionNames",sectionNames b != 0 && f.sections[sectionNames b]?.any fun s => s.kind != 3 || !enclosed b s),
   ("nameless",sectionNames b == 0 && all.any fun s => headerField b s 0 4 != 0),
   ("unnamed",sectionNames b != 0 && f.sections[sectionNames b]?.any fun names => all.any fun s => decide (names.size ≤ headerField b s 0 4)),
   ("alignment",all.any fun s => headerField b s 48 8 != 0 && headerField b s 48 8 % 2^32 == 0),
   ("symbolNames",f.table != 0 && (f.sections[f.table]?.bind fun t => f.sections[t.link]?).any fun s =>
     s.size != 0 && !enclosed b s),
   ("mixed",f.table != 0 && !orderedBindings f),
   ("localCommon",f.symbols.toList.zipIdx.any fun (s,i) => i != 0 && s.binding == 0 && LinkIndex.isCommon s.sect),
   ("slim",(f.symbols.toList.any fun s => s.name == LinkReserved.ascii "__gnu_lto_slim") &&
     all.any fun t => LinkFinish.hasPrefix (label b f t) ".gnu.lto_"),
   ("order",all.any fun s => s.flags &&& 0x80 != 0 && decide (f.sections.size ≤ s.link)),
   ("target",tables.any fun r => r.info == 0 || f.sections[r.info]?.all unwritten),
   ("shared",tables.any fun r => tables.any fun s => r.index != s.index && r.info == s.info),
   ("unlinked",tables.any fun r => r.link != f.table),
   ("implicit",all.any fun r => r.kind == 9),
   ("stride",all.any fun r => r.kind == 4 && (r.stride != 24 || r.size % 24 != 0)),
   ("compact",all.any fun r => r.kind == crelKind && match StaticRelocations.records b f r with
     | .ok _ => false
     | .error _ => true),
   ("outside",all.any fun r => f.sections[r.info]?.any fun s => s.flags &&& 2 != 0 && (rowsOf b f r).any fun x =>
     decide (f.symbols.size ≤ x.symbol) || decide (s.size < x.offset)),
   ("signature",all.any fun g => g.kind == 17 && decide (4 ≤ g.size) && decide (f.symbols.size ≤ g.info)),
   ("member",all.any fun g => g.kind == 17 && (List.range (g.size/4-1)).any fun j =>
     let m := number b (g.start+4+4*j) 4
     m == 0 || decide (f.sections.size ≤ m)),
   ("contents",all.any fun s => let x := filled b s (label b f s); packed x && !restored x)]

private theorem enclosed_iff {b s} : enclosed b s = true ↔ Enclosed b s := by
  simp [enclosed,Enclosed,and_assoc]

private theorem restored_of {s} (h : Restored s) : restored s = true := by
  obtain ⟨head,t,run,size,n,lt,align⟩ := h
  simp only [restored,run,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,List.any_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨head,size,n,lt,align⟩

/-- Every reason that holds is one of the listed ones. -/
theorem reasons_sound {b f n} (h : (n,true) ∈ reasons b f) : Malformed b f := by
  simp only [reasons,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ |
    ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> replace h := h.symm
  · exact .huge (of_decide_eq_true h)
  · exact .marked (by simpa using h)
  · obtain ⟨some_,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,get,bad⟩ := (Option.any_eq_true ..).mp h
    refine .sectionNames (by simpa using some_) get ?_
    simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,enclosed_iff] at bad
    exact bad
  · obtain ⟨none_,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    exact .nameless (Array.mem_toList_iff.mp mem) (by simpa using none_) (by simpa using bad)
  · obtain ⟨some_,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨names,get,h⟩ := (Option.any_eq_true ..).mp h
    obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    exact .unnamed (Array.mem_toList_iff.mp mem) (by simpa using some_) get (of_decide_eq_true bad)
  · obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at bad
    exact .alignment (Array.mem_toList_iff.mp mem) bad.1 bad.2
  · obtain ⟨table,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,get,bad⟩ := (Option.any_eq_true ..).mp h
    obtain ⟨t,here,there⟩ := Option.bind_eq_some_iff.mp get
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,enclosed_iff] at bad
    exact .symbolNames (by simpa using table) here there bad.1 bad.2
  · simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at h
    exact .mixed h.1 h.2
  · obtain ⟨⟨s,i⟩,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at bad
    refine .localCommon ?_ bad.1.1 bad.1.2 bad.2
    rw [← Array.getElem?_toList]
    simpa using List.mem_zipIdx_iff_getElem?.mp mem
  · obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    obtain ⟨t,mem',named⟩ := List.any_eq_true.mp h'
    exact .slim (Array.mem_toList_iff.mp mem) (by simpa using bad) (Array.mem_toList_iff.mp mem') named
  · obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at bad
    exact .order (Array.mem_toList_iff.mp mem) bad.1 bad.2
  · obtain ⟨r,mem,bad⟩ := List.any_eq_true.mp h
    obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
    exact .target (Array.mem_toList_iff.mp mem) kind (by simpa using bad)
  · obtain ⟨r,mr,h⟩ := List.any_eq_true.mp h
    obtain ⟨s,ms,bad⟩ := List.any_eq_true.mp h
    obtain ⟨mr,kr⟩ := List.mem_filter.mp mr
    obtain ⟨ms,ks⟩ := List.mem_filter.mp ms
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at bad
    exact .shared (Array.mem_toList_iff.mp mr) (Array.mem_toList_iff.mp ms) bad.1 kr ks bad.2
  · obtain ⟨r,mem,bad⟩ := List.any_eq_true.mp h
    obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
    exact .unlinked (Array.mem_toList_iff.mp mem) kind (by simpa using bad)
  · obtain ⟨r,mem,bad⟩ := List.any_eq_true.mp h
    exact .implicit (Array.mem_toList_iff.mp mem) (by simpa using bad)
  · obtain ⟨r,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at bad
    exact .stride (Array.mem_toList_iff.mp mem) bad.1 bad.2
  · obtain ⟨r,mem,bad⟩ := List.any_eq_true.mp h
    obtain ⟨kind,bad⟩ := Bool.and_eq_true_iff.mp bad
    refine .compact (Array.mem_toList_iff.mp mem) (by simpa using kind) fun rs eq => ?_
    rw [eq] at bad
    cases bad
  · obtain ⟨r,mem,h⟩ := List.any_eq_true.mp h
    obtain ⟨s,get,h⟩ := (Option.any_eq_true ..).mp h
    obtain ⟨load,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,row,bad⟩ := List.any_eq_true.mp h
    refine .outside (Array.mem_toList_iff.mp mem) get (by simpa using load) ?_ row (by simpa using bad)
    unfold rowsOf at row ⊢
    split at row
    · rename_i kind
      exact .inl ⟨by simpa using kind,by simp [kind]⟩
    · rename_i kind
      right
      split at row
      · rename_i rs eq
        simp [kind,eq]
      · cases row
  · obtain ⟨g,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bad
    exact .signature (Array.mem_toList_iff.mp mem) bad.1.1 bad.1.2 bad.2
  · obtain ⟨g,mem,h⟩ := List.any_eq_true.mp h
    obtain ⟨kind,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨j,lt,bad⟩ := List.any_eq_true.mp h
    have lt := List.mem_range.mp lt
    exact .member (j := j) (Array.mem_toList_iff.mp mem) (by simpa using kind) (by omega) (by simpa using bad)
  · obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    obtain ⟨pack,bad⟩ := Bool.and_eq_true_iff.mp bad
    exact .contents (Array.mem_toList_iff.mp mem) pack fun good => by rw [restored_of good] at bad; cases bad

/-- A number is none of the powers of two below 4 GiB. -/
def odd (n : Nat) : Bool := (List.range 32).all fun k => n != 2^k

/-- What only LLD mode refuses. -/
def stricter (b : ByteArray) (f : FileInfo) : List (String × Bool) :=
  let all := f.sections.toList
  [("lld:alignment",all.any fun s => odd (headerField b s 48 8) && headerField b s 48 8 != 0),
   ("lld:binding",f.symbols.toList.any fun s => decide (3 ≤ s.binding) && decide (s.binding < 10)),
   ("lld:common",f.symbols.toList.any fun s => s.sect == LinkIndex.inputCommon && odd s.value),
   ("lld:versions",f.table == 0 && all.any fun s => s.kind == 0x6fffffff),
   ("lld:group",all.any fun g => g.kind == 17 && (g.stride != 4 || g.size % 4 != 0 || g.size == 0 || decide (1 < number b g.start 4)))]

private theorem odd_iff {n} (h : odd n = true) : ∀ k < 32, n ≠ 2^k := fun k lt => by
  simpa using List.all_eq_true.mp h k (List.mem_range.mpr lt)

theorem stricter_sound {b f n} (h : (n,true) ∈ stricter b f) : Refusal true b f := by
  simp only [stricter,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> replace h := h.symm
  · obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,bne_iff_ne] at bad
    exact .alignment rfl (Array.mem_toList_iff.mp mem) (odd_iff bad.1) bad.2
  · obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bad
    exact .binding rfl (Array.mem_toList_iff.mp mem) bad.1 bad.2
  · obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at bad
    exact .common rfl (Array.mem_toList_iff.mp mem) bad.1 (odd_iff bad.2)
  · obtain ⟨none_,h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s,mem,bad⟩ := List.any_eq_true.mp h
    exact .versions rfl (Array.mem_toList_iff.mp mem) (by simpa using none_) (by simpa using bad)
  · obtain ⟨g,mem,bad⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at bad
    exact .group rfl (Array.mem_toList_iff.mp mem) bad.1 (by simpa only [or_assoc] using bad.2)

def describe (b : ByteArray) : String := match readInfoAs 8 1 b with
  | .error e => "unread: " ++ e
  | .ok f => " ".intercalate ("read" :: ((reasons b f ++ stricter b f).filter (·.2)).map (·.1))

end LinkReference.Equivalence

/-- One line for each file that standard input names. -/
partial def main : IO Unit := do
  let line := (← (← IO.getStdin).getLine).trimAsciiEnd.toString
  if line.isEmpty then return
  IO.println (LinkReference.Equivalence.describe (← IO.FS.readBinFile line))
  main
