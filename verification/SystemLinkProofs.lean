import SystemLink
import SystemLinkLowerProofs

/-! What follows from a successful link. The audit reads the finished
bytes, so none of these results assumes anything about the writer. -/
namespace SystemLink
open Std Relr Relr.Elf

/-- Every successful link has the meaning stated by `Facts`. -/
theorem link_sound {o : Options} {inputs : List Input} {b : ByteArray} (ok : link o inputs = .ok b) :
    ∃ x, prepare o inputs = .ok x ∧ Sound x b := by
  unfold link at ok
  cases px : prepare o inputs with
  | error => simp [px,Bind.bind,Except.bind] at ok
  | ok x =>
    simp only [px,Bind.bind,Except.bind] at ok
    cases pw : x.write with
    | error => simp [pw] at ok
    | ok out =>
      simp only [pw] at ok
      cases pa : x.audit out with
      | error => simp [pa] at ok
      | ok sound =>
        simp only [pa,pure,Except.pure,Except.ok.injEq] at ok
        subst ok
        exact ⟨x,rfl,sound.down⟩

/-- A byte that some relocation of the section writes. -/
def Relocated (rs : List Reloc) (j : Nat) : Prop :=
  ∃ r ∈ rs, ∃ k, rule r.code = some k ∧ r.offset ≤ j ∧ j < r.offset+k.width

private theorem get_set (d : ByteArray) (i j : Nat) (v : UInt8) (ne : i ≠ j) :
    (d.set! i v).data[j]? = d.data[j]? := by
  change (d.data.set! i v)[j]? = d.data[j]?
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne]

private theorem wipe (is : List Nat) (d : ByteArray) (off j : Nat) (out : ∀ i ∈ is, off+i ≠ j) :
    (is.foldl (fun d i => d.set! (off+i) 0) d).data[j]? = d.data[j]? := by
  induction is generalizing d with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,ih _ fun n hn => out n (List.mem_cons_of_mem _ hn)]
    exact get_set _ _ _ _ (out i List.mem_cons_self)

theorem clear_outside (rs : List Reloc) (d : ByteArray) (j : Nat) (out : ¬Relocated rs j) :
    (clear d rs).data[j]? = d.data[j]? := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    have rest : ¬Relocated rs j := fun ⟨q,hq,h⟩ => out ⟨q,List.mem_cons_of_mem _ hq,h⟩
    unfold clear at ih ⊢
    rw [List.foldl_cons,ih _ rest]
    cases h : rule r.code with
    | none => rfl
    | some k =>
      apply wipe
      intro i hi e
      have := List.mem_range.mp hi
      exact out ⟨r,List.mem_cons_self,k,h,by omega,by omega⟩

/-- Each input byte that no relocation covers reaches the file unchanged,
at the position the loader maps to the address of its section. -/
theorem byte_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) {i j : Nat}
    (hi : i < x.plan.atoms.size) (stored : (x.plan.atoms[i]!).data.zero = false)
    (nonempty : (x.plan.atoms[i]!).data.size ≠ 0)
    (out : ¬Relocated (x.plan.atoms[i]!).data.relocs.toList j) :
    ∃ p, v.offset b x.layout.atoms[i]! (x.plan.atoms[i]!).data.size = some p ∧
      (b.extract p (p+(x.plan.atoms[i]!).data.size)).data[j]? = (x.plan.atoms[i]!).data.data.data[j]? := by
  have row := h.copied i (List.mem_range.mpr hi)
  have size : ((x.plan.atoms[i]!).data.size == 0) = false := by simpa using nonempty
  simp only [stored,size,Bool.and_false,Bool.false_eq_true,Bool.or_self,ite_false] at row
  obtain ⟨p,mem,same⟩ := row
  refine ⟨p,mem,?_⟩
  rw [← clear_outside _ _ _ out,same,clear_outside _ _ _ out]

private theorem separate_after {spans : List (Nat × Nat)} : ∀ {low : Nat}, separate low spans = true →
    (∀ s ∈ spans, low ≤ s.1) ∧ spans.Pairwise fun s t => s.1+s.2 ≤ t.1 := by
  induction spans with
  | nil => intro low _; exact ⟨by simp,.nil⟩
  | cons s rest ih =>
    intro low h
    obtain ⟨a,n⟩ := s
    simp only [separate,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨far,pairs⟩ := ih h.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨far,pairs⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · have := far t ht
      omega

/-- No two parts of the image overlap in memory. -/
theorem spans_apart {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) :
    x.spans.Pairwise fun s t => s.1+s.2 ≤ t.1 := (separate_after h.apart).2

/-- Looking up a name in either hash table yields exactly the rows
which define it. -/
theorem lookup_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) :
    ∃ tables, Dynamic.HashIndex.decode b v.segments v.tags = .ok (x.tables.rows.size,tables) ∧ tables ≠ [] ∧
      ∀ t ∈ tables, ∀ name i,
        i ∈ t.candidates (x.tables.rows.toList.map fun r => letters r.name)
            ((List.range x.tables.rows.size).filter fun i => x.tables.rows[i]!.defined) name ↔
          (i < x.tables.rows.size ∧ x.tables.rows[i]!.defined = true) ∧
            (x.tables.rows.toList.map fun r => letters r.name)[i]? = some name := by
  obtain ⟨_,tables,decoded,nonempty,exact⟩ := Dynamic.hashes_exact h.hashed
  refine ⟨tables,by simpa using decoded,nonempty,fun t ht name i => ?_⟩
  rw [exact t ht name i]
  simp

/-- Run-time addresses that agree with the loader. A symbol bound inside
the file moves with it. A loader-bound one is what the loader finds.
When this file publishes a PLT entry or copy for the name, that is
the definition found, as the executable comes first in the scope. -/
structure Bound (x : Image) (c : View.Choice) (address : Key → Nat) : Prop where
  inside : ∀ k, x.plan.dynamic k = false →
    address k = (if x.plan.moves k then c.bias else 0) + x.symbol k
  found : ∀ k row, x.plan.dynamic k = true → x.tables.rowOf[k]? = some row → address k = c.find row
  own : ∀ k, x.plan.dynamic k = true → x.symbol k ≠ 0 →
    address k = (if x.plan.options.kind.pic then c.bias else 0) + x.symbol k

private theorem target_exact {x : Image} {c : View.Choice} {address : Key → Nat} (ok : Bound x c address)
    {k : Key} (row : x.plan.dynamic k = true → (x.tables.rowOf[k]?).isSome = true) (a : Int) :
    ((x.target k a).eval c : Int) = (address k+a) % 2^64 := by
  unfold Image.target
  split
  next d =>
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (row d)
    rw [hi,ok.found k i d hi]
    simp only [Option.getD_some,View.Word.eval]
    omega
  next d =>
    have := ok.inside k (by simpa using d)
    split <;> rename_i m <;> simp only [m,ite_true,Bool.false_eq_true,ite_false] at this <;>
      simp only [View.Word.eval] <;> omega

theorem denotes_exact {x : Image} {c : View.Choice} {address : Key → Nat} (ok : Bound x c address)
    {w : Option View.Word} {k : Key} {a : Int} (h : x.denotes w k a) :
    ∃ n, w = some n ∧ (n.eval c : Int) = (address k+a) % 2^64 := by
  rcases h with ⟨eq,row⟩ | ⟨some_,eq⟩
  · exact ⟨_,eq,target_exact ok row a⟩
  refine ⟨_,eq,?_⟩
  unfold Image.here
  cases d : x.plan.dynamic k with
  | true =>
    have := ok.own k d some_
    cases p : x.plan.options.kind.pic <;> simp only [p,ite_true,Bool.false_eq_true,ite_false] at this <;>
      simp only [Bool.true_or,Bool.and_true,ite_true,Bool.false_eq_true,ite_false,View.Word.eval] <;> omega
  | false =>
    have := ok.inside k d
    cases m : x.plan.moves k with
    | true =>
      have p : x.plan.options.kind.pic = true := by
        unfold Plan.moves at m
        simp only [Bool.and_eq_true] at m
        exact m.1
      simp only [m,ite_true] at this
      simp only [p,Bool.false_or,Bool.and_true,ite_true,View.Word.eval]
      omega
    | false =>
      simp only [m,Bool.false_eq_true,ite_false] at this
      simp only [Bool.or_self,Bool.and_false,Bool.false_eq_true,ite_false,View.Word.eval]
      omega

/-- After loading, each pointer in the inputs holds S + A for the
run-time address of its symbol, wherever the loader puts the image. -/
theorem pointer_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v)
    {c : View.Choice} {address : Key → Nat} (ok : Bound x c address) {f : Image.Field}
    (mem : f ∈ x.fields) (kind : f.rule.value = .address) (wide : f.rule.width = 8) :
    ∃ n, v.word b f.addr = some n ∧ (n.eval c : Int) = (address (x.fieldKey f)+f.reloc.addend) % 2^64 :=
  denotes_exact ok (h.words f (Array.mem_toList_iff.mpr mem) kind wide)

/-- After loading, each address entry of the GOT holds the run-time
address of its symbol. -/
theorem slot_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v)
    {c : View.Choice} {address : Key → Nat} (ok : Bound x c address) {k : Key} {n : Nat}
    (mem : (Slot.address,k,n) ∈ x.plan.slots) :
    ∃ w, v.word b (x.word n) = some w ∧ (w.eval c : Int) = (address k+0) % 2^64 :=
  denotes_exact ok (h.slots _ (Array.mem_toList_iff.mpr mem) rfl)

/-- Once bound, a PLT entry jumps to the loader's choice of function. -/
theorem call_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v)
    {c : View.Choice} {address : Key → Nat} (ok : Bound x c address) {k : Key} {n : Nat}
    (mem : (k,n) ∈ x.plan.calls.toList.zipIdx) :
    ∃ w, v.word b (x.jumpSlot n) = some w ∧ (w.eval c : Int) = (address k+0) % 2^64 := by
  obtain ⟨_,row,eq⟩ := h.jumps _ mem
  exact ⟨_,eq,target_exact ok (fun _ => row) 0⟩

/-- A program without a loader imports nothing, and its startup code
meets only relative and indirect-function relocations. -/
theorem alone_closed {x : Image} {b : ByteArray} {v : View} (h : Facts x b v)
    (alone : x.plan.options.alone = true) {e : Entry} (mem : e ∈ v.entries) :
    (e.code = 8 ∨ e.code = 37) ∧ e.row = 0 ∧ (∀ t ∈ v.tags, t.1 ≠ 1) ∧ v.interp = none :=
  ⟨((h.alone alone).2.2 e mem).1,((h.alone alone).2.2 e mem).2,(h.alone alone).2.1,(h.alone alone).1⟩

/-- Where each thread-local symbol lives at run time, in agreement with
the loader: its module, its offset in the block of that module, and its
offset from the thread pointer if the block is at a fixed distance. -/
structure Threaded (x : Image) (c : View.Choice) (module block thread : Key → Nat) : Prop where
  own : ∀ k, x.plan.dynamic k = false →
    module k = (if x.plan.shared then c.module 0 else 1) ∧
    (block k : Int) = ((x.symbol k : Int)-x.layout.template) % 2^64 ∧
    (thread k : Int) % 2^64 = (if x.plan.shared then (c.thread 0 : Int)+((x.symbol k : Int)-x.layout.template)
      else (x.symbol k : Int)-x.layout.thread) % 2^64
  found : ∀ k row, x.plan.dynamic k = true → x.tables.rowOf[k]? = some row →
    module k = c.module row ∧ block k = c.block row ∧ thread k = c.thread row

/-- The argument of `__tls_get_addr` names the module and offset of the
symbol, whichever module defines it. -/
theorem general_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) {c : View.Choice}
    {module block thread : Key → Nat} (ok : Threaded x c module block thread) {k : Key} {n : Nat}
    (mem : (Slot.general,k,n) ∈ x.plan.slots) :
    ∃ m o, v.word b (x.word n) = some m ∧ v.word b (x.word (n+1)) = some o ∧
      m.eval c = module k % 2^64 ∧ o.eval c = block k % 2^64 := by
  obtain ⟨row,words⟩ := h.threads _ (Array.mem_toList_iff.mpr mem) (by simp) (by simp)
  simp only at row words
  cases d : x.plan.dynamic k with
  | true =>
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (row (by simp) d)
    obtain ⟨hm,hb,_⟩ := ok.found k i d hi
    simp only [Image.threadWords,d,ite_true,hi,Option.getD_some,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons] at words
    exact ⟨_,_,words.1,words.2.1,by simp [View.Word.eval,hm],by simp [View.Word.eval,hb]⟩
  | false =>
    obtain ⟨hm,hb,_⟩ := ok.own k d
    simp only [Image.threadWords,d,Bool.false_eq_true,ite_false,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons] at words
    refine ⟨_,_,words.1,words.2.1,?_,?_⟩
    · rw [hm]
      cases x.plan.shared <;> simp [View.Word.eval]
    · simp only [View.Word.eval]
      omega

/-- An initial-exec entry holds the distance of the symbol from the
thread pointer. -/
theorem thread_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v) {c : View.Choice}
    {module block thread : Key → Nat} (ok : Threaded x c module block thread) {k : Key} {n : Nat}
    (mem : (Slot.threadOffset,k,n) ∈ x.plan.slots) :
    ∃ w, v.word b (x.word n) = some w ∧ w.eval c = thread k % 2^64 := by
  obtain ⟨row,words⟩ := h.threads _ (Array.mem_toList_iff.mpr mem) (by simp) (by simp)
  simp only [Image.threadWords,List.zipIdx_cons,List.zipIdx_nil,List.forall_mem_cons] at row words
  refine ⟨_,words.1,?_⟩
  cases d : x.plan.dynamic k with
  | true =>
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (row (by simp) d)
    simp [View.Word.eval,hi,(ok.found k i d hi).2.2]
  | false =>
    have ht := (ok.own k d).2.2
    cases s : x.plan.shared <;>
      simp only [s,Bool.false_eq_true,ite_false,ite_true] at ht ⊢ <;> simp only [View.Word.eval] <;> omega

/-- An unwinder stopped anywhere from the start of a function up to the
next one in the table finds a frame description from the inputs for
that function. -/
theorem unwind_exact {x : Image} {b : ByteArray} {v : View} (h : Facts x b v)
    (made : (x.layout.find? ".eh_frame_hdr").isSome = true) :
    ∃ t fs, v.unwind b = some t ∧ x.frames = .ok fs ∧ t.1 = x.layout.addr ".eh_frame" ∧
      ∀ f ∈ fs, f.size ≠ 0 → ∀ pc, f.code ≤ pc → (∀ row ∈ t.2, row.1 ≤ f.code ∨ pc < row.1) →
        ∃ g ∈ fs, g.code = f.code ∧ g.size ≠ 0 ∧ Unwind.lookup t.2 pc = (g.code,g.record) := by
  obtain ⟨t,ht,fs,hf,start,some_,order,all⟩ := h.unwind made
  refine ⟨t,fs,ht,?_,start,?_⟩
  · cases e : x.frames with
    | error => simp [e,Except.toOption] at hf
    | ok a =>
      simp only [e,Except.toOption,Option.mem_def,Option.some.injEq] at hf
      rw [hf]
  · intro f mem size pc le near
    have hit := Array.all_eq_true'.mp all f mem
    simp only [beq_iff_eq,Bool.or_eq_true,size,false_or,Bool.and_eq_true,Option.any_eq_true,bne_iff_ne,
      Option.bind_eq_some_iff] at hit
    obtain ⟨first,g,⟨_,_,at_⟩,⟨code,big⟩,same⟩ := hit
    refine ⟨g,Array.mem_of_getElem? at_,code,big,?_⟩
    rw [Unwind.lookup_spec order some_ first le near]
    exact Prod.ext (first.trans code.symm) same.symm

end SystemLink
