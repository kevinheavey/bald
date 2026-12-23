import SectionSpans
import JobSlots

/-! The whole copy schedule: whatever the split of the files into chunks, every copy lands in the slot that a
serial walk over the sections and then the files gives it. -/
open Aeneas Aeneas.Std Result
namespace bald_output_build
set_option linter.unusedSimpArgs false

/-! ### The schedule's steps, composed as `build_jobs` composes them -/

abbrev Staged := alloc.vec.Vec StagedJob × Table

def stageFiles (n : Std.Usize) : List (List Input) → Result (List Staged)
  | [] => ok []
  | file :: files => do
    let zero ← alloc.vec.from_elem_global core.clone.CloneU32 0#u32 n
    let one ← stage file (alloc.vec.Vec.new StagedJob) zero.slice
    let rest ← stageFiles n files
    ok (one :: rest)

def sumTables : List Table → Table → Result Table
  | [], t => ok t
  | c :: cs, t => do
    let t ← add_counts t c
    sumTables cs t

def stageChunks (n : Std.Usize) : List (List (List Input)) → Result (List (List Staged × Table))
  | [] => ok []
  | chunk :: chunks => do
    let files ← stageFiles n chunk
    let zero ← alloc.vec.from_elem_global core.clone.CloneU32 0#u32 n
    let total ← sumTables (files.map (·.2)) zero.slice
    let rest ← stageChunks n chunks
    ok ((files,total) :: rest)

def startFiles (n : Std.Usize) : List Staged → Table → Result (List Staged)
  | [], _ => ok []
  | (jobs,counts) :: files, base => do
    let zero ← alloc.vec.from_elem_global core.clone.CloneU32 0#u32 n
    let (row,base) ← file_starts zero.slice base counts
    let rest ← startFiles n files base
    ok ((jobs,row) :: rest)

def startChunks (n : Std.Usize) : List (List Staged × Table) → Table → Result (List Staged)
  | [], _ => ok []
  | (files,total) :: chunks, base => do
    let (start,base) ← chunk_start base total
    let one ← startFiles n files start.slice
    let rest ← startChunks n chunks base
    ok (one ++ rest)

/-- Each file's jobs with the slots it starts from, the spans and the number of jobs. -/
def schedule {T : Type} (inst : core.ops.function.Fn T Std.U32 Std.U64) (offset : T) (n : Std.Usize)
    (chunks : List (List (List Input))) : Result (List Staged × alloc.vec.Vec Span × Std.Usize) := do
  let staged ← stageChunks n chunks
  let zero ← alloc.vec.from_elem_global core.clone.CloneU32 0#u32 n
  let totals ← sumTables (staged.map (·.2)) zero.slice
  let (spans,base,total) ← section_spans inst totals offset
  let files ← startChunks n staged base.slice
  ok (files,spans,total)

/-! ### The serial order -/

abbrev Tag := (Nat × Nat) × Nat

/-- The jobs of all files in order: file, place in the file's list, and output section. -/
def tags : Nat → List (List (Nat × Nat)) → List Tag
  | _, [] => []
  | file, keys :: rest => keys.zipIdx.map (fun x => ((file,x.2),x.1.2)) ++ tags (file + 1) rest

/-- One output section after another, each with its jobs in file order. -/
def serial (order : List Nat) (all : List Tag) : List Tag := order.flatMap fun s => all.filter (·.2 = s)

theorem serial_at (order : List Nat) (pre post : List Tag) (x : Tag) (g : Nat → Nat)
    (hg : ∀ s, g s = (pre ++ x :: post).countP (·.2 = s)) (mem : x.2 ∈ order) :
    (serial order (pre ++ x :: post))[before g order x.2 + pre.countP (·.2 = x.2)]? = some x := by
  induction order with
  | nil => simp at mem
  | cons t order ih =>
    have len : ((pre ++ x :: post).filter (·.2 = t)).length = g t := by rw [hg,List.countP_eq_length_filter]
    unfold serial at ih ⊢
    rw [List.flatMap_cons,before]
    by_cases e : t = x.2
    · subst e
      rw [List.countP_eq_length_filter,List.filter_append]
      simp
    · have mem : x.2 ∈ order := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd h.symm e
        · exact h
      simp only [e,ite_false]
      rw [List.getElem?_append_right (by omega),len,← ih mem]
      congr 1; omega

theorem slots_are_serial (order : List Nat) (g : Nat → Nat) (list : List StagedJob) : ∀ (pre post own : List Tag) (f : Nat → Nat),
    own.map (·.2) = list.map (·.outsec.val) → (∀ s, g s = (pre ++ own ++ post).countP (·.2 = s)) →
    (∀ s, 0 < g s → s ∈ order) → (∀ s, 0 < g s → f s = before g order s + pre.countP (·.2 = s)) →
    (slots f list).map (fun x => (serial order (pre ++ own ++ post))[x.1]?) = own.map some := by
  induction list with
  | nil => intro pre post own f same _ _ _; simp at same; subst same; rfl
  | cons j list ih =>
    intro pre post own f same hg mem hf
    cases own with
    | nil => simp at same
    | cons x own =>
      obtain ⟨sec,same⟩ := List.cons.inj same
      have shape : pre ++ x :: own ++ post = (pre ++ [x]) ++ own ++ post := by simp
      have shape' : pre ++ x :: own ++ post = pre ++ x :: (own ++ post) := by simp
      have busy : 0 < g x.2 := by rw [hg,List.countP_pos_iff]; exact ⟨x,by simp,by simp⟩
      rw [slots,List.map_cons,List.map_cons]
      congr 1
      · simp only [← sec]
        rw [hf _ busy,shape']
        exact serial_at order pre (own ++ post) x g (fun s => by rw [hg,shape']) (mem _ busy)
      · rw [shape]
        refine ih (pre ++ [x]) post own _ same (fun s => by rw [hg,shape]) mem (fun s hs => ?_)
        rw [List.countP_append]
        by_cases e : s = x.2
        · subst e; simp [← sec,hf _ hs]; omega
        · have e' : ¬ x.2 = s := fun h => e h.symm
          simp [← sec,e,e',hf _ hs]

/-! ### The steps' results -/

/-- Files whose jobs are `keys` and that start where the jobs before them end. -/
def Started (n : Nat) : (Nat → Nat) → List (List (Nat × Nat)) → List Staged → Prop
  | _, [], [] => True
  | f, keys :: rest, (jobs_,row) :: files =>
    jobs_.val.map StagedJob.key = keys ∧ Holds row n f ∧ Started n (fun s => f s + jobs keys s) rest files
  | _, _, _ => False

/-- Files with their jobs and counts. -/
def Counted (n : Nat) : List (List (Nat × Nat)) → List Staged → Prop
  | [], [] => True
  | keys :: rest, (jobs_,counts) :: files =>
    jobs_.val.map StagedJob.key = keys ∧ Holds counts n (jobs keys) ∧ Counted n rest files
  | _, _ => False

theorem jobs_append (a b : List (Nat × Nat)) (s : Nat) : jobs (a ++ b) s = jobs a s + jobs b s := List.countP_append

theorem Started.append {n : Nat} (ks : List (List (Nat × Nat))) : ∀ {f : Nat → Nat} {ks' fs fs'}, Started n f ks fs →
    Started n (fun s => f s + jobs ks.flatten s) ks' fs' → Started n f (ks ++ ks') (fs ++ fs') := by
  induction ks with
  | nil =>
    intro f ks' fs fs' h g
    cases fs with
    | nil => simpa [jobs] using g
    | cons => exact h.elim
  | cons k ks ih =>
    intro f ks' fs fs' h g
    cases fs with
    | nil => exact h.elim
    | cons a fs =>
      refine ⟨h.1,h.2.1,ih h.2.2 ?_⟩
      simpa [jobs_append,Nat.add_assoc] using g

theorem jobs_le (keys : List (Nat × Nat)) (s : Nat) : jobs keys s ≤ keys.length := List.countP_le_length

/-- Inputs that the schedule can take: known sections, 32-bit indices and lists that fit in memory. -/
def Valid (n : Nat) (file : List Input) : Prop :=
  file.length ≤ Std.Usize.max ∧ ∀ e ∈ file, e.target.val < n ∧ e.index.val ≤ Std.U32.max

theorem files_staged (n : Std.Usize) (files : List (List Input)) (valid : ∀ f ∈ files, Valid n.val f)
    (room : (files.map copies).flatten.length ≤ Std.U32.max) :
    ∃ out, stageFiles n files = ok out ∧ Counted n.val (files.map copies) out := by
  induction files with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons file files ih =>
    have one := List.forall_mem_cons.mp valid
    simp only [List.map_cons,List.flatten_cons,List.length_append] at room
    obtain ⟨z,zr,hz⟩ := zeros n
    obtain ⟨v,c,run,keys,hc⟩ := staged file (alloc.vec.Vec.new StagedJob) z.slice n.val _ hz one.1.2 (by simpa using one.1.1)
      (fun s => by have := jobs_le (copies file) s; omega)
    obtain ⟨out,rest,are⟩ := ih one.2 (by omega)
    refine ⟨(v,c) :: out,?_,by simpa using keys,hc.congr fun _ _ => by simp,are⟩
    exact (Straight.pass zr _).trans ((Straight.pass run _).trans (Straight.pass rest _))

theorem tables_sum (n : Nat) (ks : List (List (Nat × Nat))) : ∀ (files : List Staged) (t : Table) (f : Nat → Nat), Counted n ks files →
    Holds t n f → (∀ s, f s + jobs ks.flatten s ≤ Std.U32.max) →
    ∃ out, sumTables (files.map (·.2)) t = ok out ∧ Holds out n (fun s => f s + jobs ks.flatten s) := by
  induction ks with
  | nil =>
    intro files t f h ht _
    cases files with
    | nil => exact ⟨t,rfl,by simpa [jobs] using ht⟩
    | cons => exact h.elim
  | cons k ks ih =>
    intro files t f h ht room
    cases files with
    | nil => exact h.elim
    | cons a files =>
      simp only [List.flatten_cons,jobs_append] at room ⊢
      obtain ⟨u,run,hu⟩ := counts_add t a.2 n f (jobs k) ht h.2.1 (fun s _ => by have := room s; omega)
      obtain ⟨out,rest,ho⟩ := ih files u _ h.2.2 hu (fun s => by have := room s; omega)
      exact ⟨out,(Straight.pass run _).trans rest,by simpa [Nat.add_assoc] using ho⟩

/-- Chunks of files with their jobs, their counts and the chunk's sum. -/
def Summed (n : Nat) : List (List (List (Nat × Nat))) → List (List Staged × Table) → Prop
  | [], [] => True
  | ks :: rest, (files,total) :: chunks => Counted n ks files ∧ Holds total n (jobs ks.flatten) ∧ Summed n rest chunks
  | _, _ => False

theorem chunks_staged (n : Std.Usize) (chunks : List (List (List Input))) (valid : ∀ c ∈ chunks, ∀ f ∈ c, Valid n.val f)
    (room : ((chunks.map (·.map copies)).flatten).flatten.length ≤ Std.U32.max) :
    ∃ out, stageChunks n chunks = ok out ∧ Summed n.val (chunks.map (·.map copies)) out := by
  induction chunks with
  | nil => exact ⟨[],rfl,trivial⟩
  | cons chunk chunks ih =>
    have one := List.forall_mem_cons.mp valid
    simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.length_append] at room
    obtain ⟨files,run,are⟩ := files_staged n chunk one.1 (by omega)
    obtain ⟨z,zr,hz⟩ := zeros n
    obtain ⟨t,sum,ht⟩ := tables_sum n.val _ files z.slice _ are hz (fun s => by have := jobs_le (chunk.map copies).flatten s; omega)
    obtain ⟨out,rest,all⟩ := ih one.2 (by omega)
    refine ⟨(files,t) :: out,?_,are,ht.congr fun _ _ => by simp,all⟩
    exact (Straight.pass run _).trans ((Straight.pass zr _).trans ((Straight.pass sum _).trans (Straight.pass rest _)))

theorem totals_sum (n : Nat) (cs : List (List (List (Nat × Nat)))) : ∀ (chunks : List (List Staged × Table)) (t : Table) (f : Nat → Nat),
    Summed n cs chunks → Holds t n f → (∀ s, f s + jobs cs.flatten.flatten s ≤ Std.U32.max) →
    ∃ out, sumTables (chunks.map (·.2)) t = ok out ∧ Holds out n (fun s => f s + jobs cs.flatten.flatten s) := by
  induction cs with
  | nil =>
    intro chunks t f h ht _
    cases chunks with
    | nil => exact ⟨t,rfl,by simpa [jobs] using ht⟩
    | cons => exact h.elim
  | cons c cs ih =>
    intro chunks t f h ht room
    cases chunks with
    | nil => exact h.elim
    | cons a chunks =>
      simp only [List.flatten_cons,List.flatten_append,jobs_append] at room ⊢
      obtain ⟨u,run,hu⟩ := counts_add t a.2 n f (jobs c.flatten) ht h.2.1 (fun s _ => by have := room s; omega)
      obtain ⟨out,rest,ho⟩ := ih chunks u _ h.2.2 hu (fun s => by have := room s; omega)
      exact ⟨out,(Straight.pass run _).trans rest,by simpa [Nat.add_assoc] using ho⟩

theorem files_start (n : Std.Usize) (ks : List (List (Nat × Nat))) : ∀ (files : List Staged) (b : Table) (f : Nat → Nat),
    Counted n.val ks files → Holds b n.val f → (∀ s < n.val, f s + jobs ks.flatten s ≤ Std.U32.max) →
    ∃ out, startFiles n files b = ok out ∧ Started n.val f ks out := by
  induction ks with
  | nil =>
    intro files b f h _ _
    cases files with
    | nil => exact ⟨[],rfl,trivial⟩
    | cons => exact h.elim
  | cons k ks ih =>
    intro files b f h hb room
    cases files with
    | nil => exact h.elim
    | cons a files =>
      simp only [List.flatten_cons,jobs_append] at room
      obtain ⟨z,zr,hz⟩ := zeros n
      obtain ⟨row,d,run,hr,hd⟩ := file_begins z.slice b a.2 n.val f (jobs k) hz.size hb h.2.1 (fun s l => by have := room s l; omega)
      obtain ⟨out,rest,are⟩ := ih files d _ h.2.2 hd (fun s l => by have := room s l; omega)
      refine ⟨(a.1,row) :: out,?_,h.1,hr,are⟩
      exact (Straight.pass zr _).trans ((Straight.pass run _).trans (Straight.pass rest _))

theorem chunks_start (n : Std.Usize) (cs : List (List (List (Nat × Nat)))) : ∀ (chunks : List (List Staged × Table)) (b : Table) (f : Nat → Nat),
    Summed n.val cs chunks → Holds b n.val f → (∀ s < n.val, f s + jobs cs.flatten.flatten s ≤ Std.U32.max) →
    ∃ out, startChunks n chunks b = ok out ∧ Started n.val f cs.flatten out := by
  induction cs with
  | nil =>
    intro chunks b f h _ _
    cases chunks with
    | nil => exact ⟨[],rfl,trivial⟩
    | cons => exact h.elim
  | cons c cs ih =>
    intro chunks b f h hb room
    cases chunks with
    | nil => exact h.elim
    | cons a chunks =>
      simp only [List.flatten_cons,List.flatten_append,jobs_append] at room
      obtain ⟨start,d,run,hs,hd⟩ := chunk_begins b a.2 n.val f (jobs c.flatten) hb h.2.1 (fun s l => by have := room s l; omega)
      obtain ⟨one,first,are⟩ := files_start n c a.1 start.slice f h.1 hs (fun s l => by have := room s l; omega)
      obtain ⟨out,rest,all⟩ := ih chunks d _ h.2.2 hd (fun s l => by have := room s l; omega)
      refine ⟨one ++ out,?_,are.append c all⟩
      exact (Straight.pass run _).trans ((Straight.pass first _).trans (Straight.pass rest _))

/-! ### Every file's copies land in the serial order -/

/-- Scattering a file passes on each of its jobs once, in order, each with the slot where the serial order has it. -/
def Lands (order : List Nat) (all : List Tag) (own : List Tag) (keys : List (Nat × Nat)) (file : Staged) : Prop :=
  ∃ (given : List (Std.Usize × StagedJob)) (cursors : Table),
    given.map (·.2.key) = keys ∧ given.map (fun x => (serial order all)[x.1.val]?) = own.map some ∧
    ∀ (T : Type) (inst : core.ops.function.FnMut T (Std.Usize × StagedJob) Unit) (emit : T),
      scatter_file inst file.1.slice file.2 emit = (deliver inst given emit >>= fun _ => ok cursors)

theorem slots_keys (list : List StagedJob) : ∀ f, (slots f list).map (·.2) = list.map StagedJob.key := by
  induction list with
  | nil => intro f; rfl
  | cons j list ih => intro f; simp [slots,ih]

def AllLand (order : List Nat) (all : List Tag) : Nat → List (List (Nat × Nat)) → List Staged → Prop
  | _, [], [] => True
  | i, keys :: rest, file :: files =>
    Lands order all (keys.zipIdx.map fun x => ((i,x.2),x.1.2)) keys file ∧ AllLand order all (i + 1) rest files
  | _, _, _ => False

theorem tags_count (ks : List (List (Nat × Nat))) (s : Nat) : ∀ i, (tags i ks).countP (·.2 = s) = jobs ks.flatten s := by
  induction ks with
  | nil => intro i; rfl
  | cons k ks ih =>
    intro i
    rw [tags,List.countP_append,ih,List.flatten_cons,jobs_append,List.countP_map]
    congr 1
    have := List.countP_map (p := fun x : Nat × Nat => decide (x.2 = s)) (f := Prod.fst) (l := k.zipIdx)
    rw [List.zipIdx_map_fst] at this
    rw [jobs,this]; rfl

theorem all_land (n : Nat) (order : List Nat) (g : Nat → Nat) (ks : List (List (Nat × Nat))) : ∀ (i : Nat) (files : List Staged) (pre : List Tag) (f : Nat → Nat),
    Started n f ks files → (∀ s, g s = (pre ++ tags i ks).countP (·.2 = s)) → (∀ s, 0 < g s → s ∈ order) →
    (∀ s, 0 < g s → f s = before g order s + pre.countP (·.2 = s)) → (∀ k ∈ ks, ∀ x ∈ k, x.2 < n) →
    (∀ s, f s + jobs ks.flatten s ≤ Std.U32.max) → AllLand order (pre ++ tags i ks) i ks files := by
  induction ks with
  | nil =>
    intro i files pre f h _ _ _ _ _
    cases files with
    | nil => trivial
    | cons => exact h.elim
  | cons k ks ih =>
    intro i files pre f h hg mem hf inside room
    cases files with
    | nil => exact h.elim
    | cons a files =>
      obtain ⟨own,row,rest⟩ := h
      have one := List.forall_mem_cons.mp inside
      simp only [List.flatten_cons,jobs_append] at room
      have shape : pre ++ tags i (k :: ks) = pre ++ (k.zipIdx.map fun x => ((i,x.2),x.1.2)) ++ tags (i + 1) ks := by
        rw [tags,List.append_assoc]
      have secs : (k.zipIdx.map fun x : (Nat × Nat) × Nat => (((i,x.2),x.1.2) : Tag)).map (·.2) = a.1.val.map (·.outsec.val) := by
        rw [List.map_map]
        have : (k.zipIdx.map Prod.fst).map (·.2) = k.map (·.2) := by rw [List.zipIdx_map_fst]
        rw [List.map_map] at this
        refine this.trans ?_
        rw [← own,List.map_map]; rfl
      have count (s : Nat) : a.1.val.countP (·.outsec.val = s) = jobs k s := by rw [jobs,← own,List.countP_map]; rfl
      constructor
      · obtain ⟨given,cur,are,run⟩ := scattered a.1.slice a.2 n f row
          (fun j m => by have := one.1 j.key (own ▸ List.mem_map_of_mem m); exact this)
          (fun s => by have := room s; have := count s; change f s + a.1.val.countP _ ≤ _; omega)
        refine ⟨given,cur,?_,?_,run⟩
        · have := congrArg (List.map Prod.snd) are
          rw [slots_keys,List.map_map] at this
          exact this.trans own
        · have := congrArg (List.map fun x : Nat × (Nat × Nat) => (serial order (pre ++ tags i (k :: ks)))[x.1]?) are
          rw [List.map_map] at this
          refine this.trans ?_
          rw [shape]
          exact slots_are_serial order g a.1.val pre _ _ f secs (fun s => by rw [hg,shape]) mem hf
      · rw [shape]
        refine ih (i + 1) files _ _ rest (fun s => by rw [hg,shape]) mem (fun s hs => ?_) one.2 (fun s => by have := room s; omega)
        have : (k.zipIdx.map fun x : (Nat × Nat) × Nat => (((i,x.2),x.1.2) : Tag)).countP (·.2 = s) = jobs k s := by
          have := tags_count [k] s i
          simpa [tags] using this
        rw [List.countP_append,this,hf s hs,Nat.add_assoc]

theorem sum_jobs (n : Nat) (keys : List (Nat × Nat)) (inside : ∀ x ∈ keys, x.2 < n) :
    ((List.range n).map (jobs keys)).sum = keys.length := by
  induction keys with
  | nil =>
    change _ = 0
    rw [List.sum_eq_zero_iff]
    simp [jobs]
  | cons x keys ih =>
    have one := List.forall_mem_cons.mp inside
    have hit : ∀ n, x.2 < n → ((List.range n).map fun s => if x.2 = s then 1 else 0).sum = 1 := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n more =>
        intro h
        rw [List.range_succ,List.map_append,List.sum_append]
        by_cases e : x.2 = n
        · have none_ : ((List.range n).map fun s => if x.2 = s then 1 else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro y m
            obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
            have := List.mem_range.mp ms
            simp [show ¬ x.2 = s by omega]
          rw [none_]; simp [e]
        · rw [more (by omega)]; simp [e]
    have split : (List.range n).map (jobs (x :: keys)) = (List.range n).map fun s => jobs keys s + if x.2 = s then 1 else 0 := by
      apply List.map_congr_left; intro s _; simp [jobs,List.countP_cons]
    rw [split,List.sum_map_add,ih one.2,hit n one.1,List.length_cons]

theorem before_le (g : Nat → Nat) (order : List Nat) (s : Nat) (mem : s ∈ order) : before g order s + g s ≤ (order.map g).sum := by
  induction order with
  | nil => simp at mem
  | cons t order ih =>
    rw [before,List.map_cons,List.sum_cons]
    by_cases e : t = s
    · subst e; simp
    · have := ih (by rcases List.mem_cons.mp mem with h | h; · exact absurd h.symm e
                     · exact h)
      simp only [e,ite_false]; omega

/-- However the files are split into chunks, the schedule gives consecutive spans to the output sections in file order,
one for each section with a copy, and every copy with bytes lands in the slot where a serial walk has it. -/
theorem schedule_is_the_serial_order {T : Type} (inst : core.ops.function.Fn T Std.U32 Std.U64) (offset : T) (place : Std.U32 → Std.U64)
    (gives : ∀ s, inst.call offset s = ok (place s)) (n : Std.Usize) (small : n.val ≤ 2 ^ 32) (chunks : List (List (List Input)))
    (valid : ∀ c ∈ chunks, ∀ f ∈ c, Valid n.val f) (room : (chunks.flatten.map copies).flatten.length ≤ Std.U32.max) :
    ∃ (order : List Std.U32) (files : List Staged) (spans : alloc.vec.Vec Span) (total : Std.Usize),
      schedule inst offset n chunks = ok (files,spans,total) ∧
      order.Pairwise (fun a b => (place a).val ≤ (place b).val) ∧
      (order.map (·.val)).Perm ((List.range n.val).filter fun s => 0 < jobs (chunks.flatten.map copies).flatten s) ∧
      spans.val.map Span.key = layout (jobs (chunks.flatten.map copies).flatten) (order.map (·.val)) 0 ∧
      total.val = (chunks.flatten.map copies).flatten.length ∧
      AllLand (order.map (·.val)) (tags 0 (chunks.flatten.map copies)) 0 (chunks.flatten.map copies) files := by
  have flat : (chunks.map (·.map copies)).flatten = chunks.flatten.map copies := by rw [List.map_flatten]
  obtain ⟨staged_,run,are⟩ := chunks_staged n chunks valid (by rw [flat]; exact room)
  obtain ⟨z,zr,hz⟩ := zeros n
  have top (s : Nat) : jobs (chunks.flatten.map copies).flatten s ≤ Std.U32.max := Nat.le_trans (jobs_le _ s) room
  obtain ⟨totals,sum,ht⟩ := totals_sum n.val _ staged_ z.slice _ are hz (fun s => by rw [flat]; have := top s; omega)
  rw [flat] at ht
  have ht := ht.congr (g := jobs (chunks.flatten.map copies).flatten) (fun _ _ => by simp)
  have inside : ∀ k ∈ chunks.flatten.map copies, ∀ x ∈ k, x.2 < n.val := by
    intro k mk x mx
    obtain ⟨file,mf,rfl⟩ := List.mem_map.mp mk
    obtain ⟨chunk,mc,mf⟩ := List.mem_flatten.mp mf
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mx
    exact ((valid chunk mc file mf).2 e (List.mem_filter.mp me).1).1
  have all : ((List.range n.val).map (jobs (chunks.flatten.map copies).flatten)).sum = (chunks.flatten.map copies).flatten.length :=
    sum_jobs n.val _ (fun x m => by obtain ⟨k,mk,mx⟩ := List.mem_flatten.mp m; exact inside k mk x mx)
  obtain ⟨order,spans,base,total,laid,perm,sorted,keys,hb,tv⟩ := spans_follow_file_offsets inst offset place gives totals n.val _ ht small
    (by rw [all]; exact room)
  have busy : ∀ s, 0 < jobs (chunks.flatten.map copies).flatten s → s ∈ order.map (·.val) := by
    intro s hs
    refine perm.mem_iff.mpr (List.mem_filter.mpr ⟨?_,by simpa using hs⟩)
    obtain ⟨x,mx,e⟩ := List.countP_pos_iff.mp hs
    obtain ⟨k,mk,mx⟩ := List.mem_flatten.mp mx
    have := inside k mk x mx
    simp at e ⊢; omega
  have fits : ∀ s, (if s ∈ order.map (·.val) then before (jobs (chunks.flatten.map copies).flatten) (order.map (·.val)) s else 0) +
      jobs (chunks.flatten.map copies).flatten s ≤ Std.U32.max := by
    intro s
    split
    · rename_i m
      refine Nat.le_trans (before_le _ _ s m) ?_
      rw [(perm.map _).sum_eq,sum_kept,all]; exact room
    · have := top s; omega
  obtain ⟨files,start,started⟩ := chunks_start n _ staged_ base.slice _ are hb (fun s _ => by rw [flat]; exact fits s)
  rw [flat] at started
  refine ⟨order,files,spans,total,?_,sorted,perm,keys,tv.trans all,?_⟩
  · unfold schedule
    exact (Straight.pass run _).trans ((Straight.pass zr _).trans ((Straight.pass sum _).trans ((Straight.pass laid _).trans (Straight.pass start _))))
  · have := all_land n.val (order.map (·.val)) (jobs (chunks.flatten.map copies).flatten) _ 0 files [] _ started
      (fun s => by rw [List.nil_append,tags_count]) busy (fun s hs => by simp only [busy s hs,ite_true]; simp) inside fits
    simpa using this

#print axioms schedule_is_the_serial_order
end bald_output_build
