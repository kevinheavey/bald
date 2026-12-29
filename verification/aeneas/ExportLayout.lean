import ExportTables

/-! The layout of an export table. If its rows and strings follow one another as `Laid` says, every part has room and none overlaps, which the
proof of the writer in ExportTables takes for granted. -/
open Aeneas Aeneas.Std bald_pe_export
open PeParts ExportWrites
namespace ExportLayout
set_option linter.unusedSimpArgs false

/-- Strings with their zeros one after another, from `a` to `b`. -/
def Strung {T : Type} (off len : T → Nat) : Nat → List T → Nat → Prop
  | a, [], b => a = b
  | a, x :: xs, b => off x = a ∧ Strung off len (a+len x+1) xs b

section
variable {T : Type} {off len : T → Nat}

theorem Strung.le : ∀ {xs : List T} {a b : Nat}, Strung off len a xs b → a ≤ b
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, h => by have := Strung.le h.2; omega

theorem Strung.inside : ∀ {xs : List T} {a b : Nat}, Strung off len a xs b → ∀ x ∈ xs, a ≤ off x ∧ off x+len x+1 ≤ b
  | _ :: _, a, b, ⟨h,rest⟩, x, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · have := rest.le; omega
    · have := rest.inside x mem; omega

theorem Strung.apart : ∀ {xs : List T} {a b : Nat}, Strung off len a xs b → xs.Pairwise fun x y => off x+len x+1 ≤ off y
  | [], _, _, _ => .nil
  | x :: _, _, _, ⟨h,rest⟩ => List.pairwise_cons.mpr ⟨fun y mem => by have := rest.inside y mem; omega,rest.apart⟩

/-- One more string at the end. -/
theorem Strung.more {x : T} : ∀ {xs : List T} {a b : Nat}, Strung off len a xs b → off x = b → Strung off len a (xs ++ [x]) (b+len x+1)
  | [], _, _, h, e => ⟨e.trans h.symm,by cases h; rfl⟩
  | _ :: _, _, _, ⟨h,rest⟩, e => ⟨h,rest.more e⟩
end

variable {N : Type} (f : N → Slice Std.U8)

/-- The name of a forwarder and its place. -/
def forward? : Option (FunctionPlan N) → Option (bstr.bstring.BString × Std.U64)
  | some ⟨_,.Forward n off⟩ => some (n,off)
  | _ => none

/-- The rows and strings follow one another. The DLL's name is before them, as in LLD's tables, or last. -/
structure Laid (ed : Edata N) (first second last : Nat) : Prop where
  directory : ed.dir_off.val = 0
  library : (ed.dllname_off.val = 40 ∧ ed.eat_off.val = 40+ed.dllname.bytes.val.length+1 ∧ ed.size.val = last) ∨
    (ed.eat_off.val = 40 ∧ ed.dllname_off.val = last ∧ ed.size.val = last+ed.dllname.bytes.val.length+1)
  pointers : ed.nameptr_off.val = ed.eat_off.val+4*ed.functions.val.length
  ordinals : ed.ord_off.val = ed.nameptr_off.val+4*ed.names.val.length
  strings : first = ed.ord_off.val+2*ed.names.val.length
  names : Strung (·.name_off.val) (fun n => (f n.name).val.length) first ed.names.val second
  forwards : Strung (·.2.val) (·.1.bytes.val.length) second (ed.functions.val.filterMap forward?) last

variable {f} {ed : Edata N} {first second last : Nat}

private theorem forwarded {g : FunctionPlan N} {n off} (h : g.destination = .Forward n off) : forward? (some g) = some (n,off) := by
  cases g; cases h; rfl

theorem laid_room (h : Laid f ed first second last) {rva : Nat} (fits : rva+ed.size.val < 2^32) : Room f rva ed := by
  have := h.names.le
  have := h.forwards.le
  have := h.pointers
  have := h.ordinals
  have := h.strings
  have := h.directory
  have lib := h.library
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by unfold StringRoom; omega,fun n mem => ?_,fun g mem n off is => ?_⟩
  · have := h.names.inside n mem
    unfold StringRoom; omega
  · have := h.forwards.inside (n,off) (List.mem_filterMap.mpr ⟨_,mem,forwarded is⟩)
    unfold StringRoom; simp only at this; omega

private theorem string_in {off : Nat} {text : List Std.U8} {p : Part} (h : p ∈ stringParts off text) :
    off ≤ p.off ∧ p.off+p.bytes.length ≤ off+text.length+1 := by
  simp only [stringParts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp [PeBytes.raw_length]

private theorem string_clear (off : Nat) (text : List Std.U8) : (stringParts off text).Pairwise Clear := by
  simp [stringParts,Clear,PeBytes.raw_length]

private theorem counted {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) (i : Nat) :
    (xs.zipIdx i).Pairwise fun p q => p.2 < q.2 ∧ R p.1 q.1 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    have ⟨first,rest⟩ := List.pairwise_cons.mp h
    rw [List.zipIdx_cons,List.pairwise_cons]
    refine ⟨fun q mem => ?_,ih rest (i+1)⟩
    have := List.mem_zipIdx mem
    exact ⟨by simp only; omega,first _ (List.fst_mem_of_mem_zipIdx mem)⟩

private theorem forward_in {g : Option (FunctionPlan N)} {p : Part} (h : p ∈ forwardParts g) :
    ∃ n, forward? g = some n ∧ n.2.val ≤ p.off ∧ p.off+p.bytes.length ≤ n.2.val+n.1.bytes.val.length+1 := by
  cases g with
  | none => cases h
  | some g =>
    cases is : g.destination with
    | Local => simp [forwardParts,is] at h
    | Forward n off =>
      simp only [forwardParts,is] at h
      exact ⟨_,forwarded is,string_in h⟩

private theorem function_in {rva eat : Nat} {addresses : List Std.U32} {q : Option (FunctionPlan N) × Nat} {p : Part}
    (h : p ∈ functionParts rva eat addresses q) :
    (∃ n, forward? q.1 = some n ∧ n.2.val ≤ p.off ∧ p.off+p.bytes.length ≤ n.2.val+n.1.bytes.val.length+1) ∨
      p.off = eat+q.2*4 ∧ p.bytes.length = 4 := by
  rcases List.mem_append.mp h with h | h
  · exact .inl (forward_in h)
  · rw [List.mem_singleton.mp h]; exact .inr ⟨rfl,by simp⟩

private theorem name_in {rva pointers ordinals : Nat} {q : NamePlan N × Nat} {p : Part} (h : p ∈ nameParts f rva pointers ordinals q) :
    (p.off = pointers+q.2*4 ∧ p.bytes.length = 4) ∨ (p.off = ordinals+q.2*2 ∧ p.bytes.length = 2) ∨
      q.1.name_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ q.1.name_off.val+(f q.1.name).val.length+1 := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp
  · exact .inr (.inr (string_in h))

/-- **No two parts of the table overlap.** -/
theorem laid_clear (h : Laid f ed first second last) (rva : Nat) (addresses : List Std.U32) :
    (table f rva ed addresses).Pairwise Clear := by
  have l1 := h.names.le
  have l2 := h.forwards.le
  have ptr := h.pointers
  have ord := h.ordinals
  have str := h.strings
  have dir := h.directory
  have lib := h.library
  -- Where the parts of a row are.
  have row : ∀ q ∈ ed.functions.val.zipIdx, ∀ p ∈ functionParts rva ed.eat_off.val addresses q,
      second ≤ p.off ∧ p.off+p.bytes.length ≤ last ∨ ed.eat_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ ed.nameptr_off.val := by
    intro q mem p hp
    have low := List.mem_zipIdx mem
    rcases function_in hp with ⟨n,is,_⟩ | _
    · have := h.forwards.inside n (List.mem_filterMap.mpr ⟨_,List.fst_mem_of_mem_zipIdx mem,is⟩)
      omega
    · omega
  have label : ∀ q ∈ ed.names.val.zipIdx, ∀ p ∈ nameParts f rva ed.nameptr_off.val ed.ord_off.val q,
      ed.nameptr_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ second := by
    intro q mem p hp
    have low := List.mem_zipIdx mem
    have := h.names.inside q.1 (List.fst_mem_of_mem_zipIdx mem)
    rcases name_in hp with _ | _ | _ <;> omega
  have own : ∀ p ∈ stringParts ed.dllname_off.val ed.dllname.bytes.val, ed.dllname_off.val ≤ p.off ∧
      p.off+p.bytes.length ≤ ed.dllname_off.val+ed.dllname.bytes.val.length+1 := fun p hp => string_in hp
  have front : ∀ p ∈ directoryParts rva ed, p.off+p.bytes.length ≤ 40 := by
    intro p hp
    simp only [directoryParts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega
  unfold table ExportWrites.rows tail
  rw [List.pairwise_append,List.pairwise_append,List.pairwise_append,List.pairwise_flatMap,List.pairwise_flatMap]
  refine ⟨?_,⟨⟨fun q mem => ?_,?_⟩,⟨⟨fun q mem => ?_,?_⟩,string_clear _ _,?_⟩,?_⟩,?_⟩
  · simp [directoryParts,Clear]
  · -- One row of the address table.
    unfold functionParts
    rw [List.pairwise_append]
    refine ⟨?_,by simp,fun p hp r hr => ?_⟩
    · cases is : q.1 with
      | none => simp [forwardParts]
      | some g =>
        cases leads : g.destination with
        | Local => simp [forwardParts,leads]
        | Forward => simp only [forwardParts,leads]; exact string_clear _ _
    · obtain ⟨n,is,_⟩ := forward_in hp
      have := h.forwards.inside n (List.mem_filterMap.mpr ⟨_,List.fst_mem_of_mem_zipIdx mem,is⟩)
      have low := List.mem_zipIdx mem
      rw [List.mem_singleton.mp hr]
      simp only [Clear,PeLink.Tables.leBytes_length] at this ⊢
      omega
  · have order := List.pairwise_filterMap.mp h.forwards.apart
    refine (counted order 0).imp_of_mem fun {q r} mq mr ⟨less,strings⟩ p hp s hs => ?_
    have lq := List.mem_zipIdx mq
    have lr := List.mem_zipIdx mr
    unfold Clear
    rcases function_in hp with ⟨n,is,_⟩ | _ <;> rcases function_in hs with ⟨m,is',_⟩ | _
    · have := strings n is m is'; omega
    · have := h.forwards.inside n (List.mem_filterMap.mpr ⟨_,List.fst_mem_of_mem_zipIdx mq,is⟩)
      omega
    · have := h.forwards.inside m (List.mem_filterMap.mpr ⟨_,List.fst_mem_of_mem_zipIdx mr,is'⟩)
      omega
    · omega
  · -- One row of the name table.
    have := h.names.inside q.1 (List.fst_mem_of_mem_zipIdx mem)
    have low := List.mem_zipIdx mem
    unfold nameParts
    rw [List.pairwise_append]
    refine ⟨?_,string_clear _ _,fun p hp r hr => ?_⟩
    · simp only [List.pairwise_cons,List.mem_singleton,Clear,List.not_mem_nil,List.Pairwise.nil]
      simp; omega
    · have := string_in hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      unfold Clear
      rcases hp with rfl | rfl <;> simp only [PeLink.Tables.leBytes_length] <;> omega
  · refine (counted h.names.apart 0).imp_of_mem fun {q r} mq mr ⟨less,strings⟩ p hp s hs => ?_
    have lq := List.mem_zipIdx mq
    have lr := List.mem_zipIdx mr
    have := h.names.inside q.1 (List.fst_mem_of_mem_zipIdx mq)
    have := h.names.inside r.1 (List.fst_mem_of_mem_zipIdx mr)
    unfold Clear
    rcases name_in hp with _ | _ | _ <;> rcases name_in hs with _ | _ | _ <;> omega
  · intro p hp s hs
    obtain ⟨q,mem,hp⟩ := List.mem_flatMap.mp hp
    have := label q mem p hp
    have := own s hs
    unfold Clear; omega
  · intro p hp s hs
    obtain ⟨q,mem,hp⟩ := List.mem_flatMap.mp hp
    have := row q mem p hp
    unfold Clear
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨r,mem,hs⟩ := List.mem_flatMap.mp hs
      have := label r mem s hs; omega
    · have := own s hs; omega
  · intro p hp s hs
    have := front p hp
    unfold Clear
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨q,mem,hs⟩ := List.mem_flatMap.mp hs
      have := row q mem s hs; omega
    · rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨q,mem,hs⟩ := List.mem_flatMap.mp hs
        have := label q mem s hs; omega
      · have := own s hs; omega

#print axioms laid_room
#print axioms laid_clear
end ExportLayout
