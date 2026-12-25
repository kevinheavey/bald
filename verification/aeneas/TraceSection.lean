import TraceNext

/-! Bald reads all tables for stack traces in a section, and keeps the rows that the claim keeps. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable TraceKeep TraceNext
open SystemLink (Machine)
namespace TraceSection
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

theorem same_bytes {n : Std.Usize} (a b : Array Std.U8 n) (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok false) : a = b := by
  have each : ∀ xs ys : List Std.U8, xs.length = ys.length →
      List.allM (fun (x, y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (¬ b)) (List.zip xs ys) = ok (decide (xs = ys)) := by
    intro xs
    induction xs with
    | nil => intro ys long; cases ys with
      | nil => rfl
      | cons => cases long
    | cons x xs ih =>
      intro ys long
      cases ys with
      | nil => cases long
      | cons y ys =>
        have := ih ys (by simpa using long)
        by_cases e : x = y <;> simp_all [List.allM]
        rfl
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq at h
  rw [ite_eq_left (by simp)] at h
  replace h := peel (each a.val b.val (by simp)) h
  have h : a.val = b.val := by simpa using h
  exact (Aeneas.Std.Array.eq_iff _ _).mpr h

theorem sites_same {front : Nat} : ∀ {fs : List Fde} {ws : List SystemLink.Traces.Row}, List.Forall₂ (Fits front) fs ws → fs.map (·.at.val) = ws.map (·.site)
  | _,_,.nil => rfl
  | _,_,.cons fit rest => by rw [List.map_cons,List.map_cons,sites_same rest,fit.site]

theorem joined {α β : Type} {R : α → β → Prop} : ∀ {ps qs : List α} {bs ds : List β}, List.Forall₂ R ps bs → List.Forall₂ R qs ds → List.Forall₂ R (ps++qs) (bs++ds)
  | _,_,_,_,.nil,h => h
  | _,_,_,_,.cons one rest,h => .cons one (joined rest h)

theorem go_end {m : Machine} {b : ByteArray} {p : Nat} (none_ : SystemLink.Traces.skip b (b.size-p) p = b.size) (fuel : Nat) : SystemLink.Traces.tables.go m b fuel p = .ok [] := by
  cases fuel with
  | zero => rfl
  | succ n => simp [SystemLink.Traces.tables.go,none_]; rfl

theorem go_next {m : Machine} {b : ByteArray} {p s : Nat} (at_ : SystemLink.Traces.skip b (b.size-p) p = s) (inside : s < b.size) (even : s%8 = 0)
    {t : SystemLink.Traces.Table} (reads : SystemLink.Traces.table m b s b.size = some t) {fuel : Nat} {ts} (rest : SystemLink.Traces.tables.go m b fuel t.stop = .ok ts) :
    SystemLink.Traces.tables.go m b (fuel+1) p = .ok (t::ts) := by
  simp [SystemLink.Traces.tables.go,at_,Nat.not_le.mpr inside,even,reads,rest]

/-- What Bald has from a section is what the claim has. -/
structure Whole (version front fileId index : Nat) (own : bald_input_types.InputSectionId) (known : Array Std.U8 3#usize) (big : Bool) (fp : Bool) (new : List Fde)
    (ts : List SystemLink.Traces.Table) (kss : List (List SystemLink.Traces.Kept)) (input : Input) : Prop where
  rows : List.Forall₂ (Holds front fileId index own) new kss.flatten
  abi : input.abi = known
  pointers : input.frame_pointer = (fp && ts.all (·.pointers))
  each : ∀ t ∈ ts, t.version = version ∧ t.abi = known.val.map (·.val)
  big : input.big_endian = big
  version : input.version = if version = 3 then .V3 else .V2

theorem section_loop {m : Machine} {version front fileId index : Nat} {object placements relocation} {f : SystemLink.ObjectFile} {live : Nat → Bool} {all : List Rela} {r : Reader}
    {stride : Std.Usize} (shape : Shape version stride front) (same : Same m version object placements relocation f index live all) (order : m.format.big = r.big_endian)
    (room : (file r).size+2^40 ≤ Std.Usize.max) {own : bald_input_types.InputSectionId} {abi : Array Std.U8 3#usize} {input : Input} :
    ∀ (n : Nat) (stop : Std.Usize) (relas : Relas) (fdes : alloc.vec.Vec Fde) (fp : Bool) (before rs : List Rela), (file r).size-stop.val < n →
      Left relas rs → all = before++rs → (∀ p ∈ before, p.r_offset.val < stop.val) →
      loop (fun (x : Relas × Std.Usize × alloc.vec.Vec Fde × Bool) => tables_loop.body stride object r own placements r.big_endian relocation abi x.1 x.2.1 x.2.2.1 x.2.2.2)
        (relas,stop,fdes,fp) = ok (.Ok input) →
      ∃ ts kss new, (∀ fuel, (file r).size-stop.val ≤ fuel → SystemLink.Traces.tables.go m (file r) fuel stop.val = .ok ts) ∧
        ts.mapM (SystemLink.Traces.keep m fileId index f live) = .ok kss ∧ input.fdes.val = fdes.val++new ∧ Whole version front fileId index own abi r.big_endian fp new ts kss input := by
  intro n
  induction n with
  | zero => intro stop _ _ _ _ _ h; omega
  | succ n ih =>
  intro stop relas fdes fp before rs measure_ left whole small ran
  rcases round ran with body | ⟨⟨relas2,stop2,fdes2,fp2⟩,body,rest⟩ <;> unfold tables_loop.body at body <;> obtain ⟨o,next,body⟩ := bound body
  all_goals
    rcases asked body fun _ => broken with ⟨_,no⟩ | ⟨o,is,body'⟩
    · cases no
    subst is; clear body; rename' body' => body
    obtain ⟨le,skips,place⟩ := next_ok room next
    cases o
  · -- No further table.
    rw [show (none.map (fun s : Std.Usize => s.val)).getD (file r).size = (file r).size from rfl] at skips
    refine ⟨[],[],[],fun fuel _ => go_end skips fuel,rfl,?_⟩
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> rw [v3_index] at body <;> dsimp only at body
    · rw [ite_eq_right (by decide)] at body
      cases ok_inj body
      exact ⟨by simp,.nil,rfl,by simp,by simp,rfl,rfl⟩
    · rw [ite_eq_left rfl] at body
      cases ok_inj body
      exact ⟨by simp,.nil,rfl,by simp,by simp,rfl,rfl⟩
  · rename_i start
    exfalso
    obtain ⟨o,_,body'⟩ := bound body
    rcases asked body' fun _ => broken with ⟨_,no⟩ | ⟨⟨t,e⟩,is,rest'⟩
    · cases no
    clear body'; rename' rest' => body'
    obtain ⟨b,_,body'⟩ := bound body'
    cases b
    case true =>
      rw [ite_eq_left rfl] at body'
      obtain ⟨_,_,body'⟩ := bound body'
      cases ok_inj body'
    case false =>
      rw [ite_eq_right (by decide)] at body'
      obtain ⟨⟨_,_,_⟩,_,body'⟩ := bound body'
      rcases asked body' fun _ => broken with ⟨_,no⟩ | ⟨_,is,body'⟩
      · cases no
      · cases ok_inj body'
  · exfalso
    dsimp only at body
    split at body <;> cases ok_inj body
  · rename_i start
    obtain ⟨ahead,inside,even⟩ := place start rfl
    have skips : SystemLink.Traces.skip (file r) ((file r).size-stop.val) stop.val = start.val := skips
    obtain ⟨o,read,body'⟩ := bound body
    rcases asked body' fun _ => broken with ⟨_,no⟩ | ⟨⟨t,e⟩,is,rest'⟩
    · cases no
    clear body'; rename' rest' => body'
    subst is
    obtain ⟨w,reads,kind,ends,abis,pointers,fits,spots⟩ := table_ok (m := m) order room shape (by omega) read
    obtain ⟨b,test,body'⟩ := bound body'
    cases b
    case true =>
      rw [ite_eq_left rfl] at body'
      obtain ⟨_,_,body'⟩ := bound body'
      cases ok_inj body'
    rw [ite_eq_right (by decide)] at body'
    have equal := same_bytes _ _ test
    obtain ⟨⟨res,relas3,fdes3⟩,kept,body'⟩ := bound body'
    rcases asked body' fun _ => broken with ⟨_,no⟩ | ⟨_,is,rest'⟩
    · cases no
    clear body'; rename' rest' => body'
    subst is
    cases ok_inj body'
    have maps := sites_same fits
    have sites : ∀ x ∈ t.fdes.val, start.val+28 ≤ x.at.val ∧ x.at.val < stop2.val := by
      intro x mem
      have : x.at.val ∈ w.rows.map (·.site) := by rw [← maps]; exact List.mem_map_of_mem (f := fun x : Fde => x.at.val) mem
      obtain ⟨y,own_,is⟩ := List.mem_map.mp this
      rw [← is,← ends]
      exact ⟨spots.low y own_,spots.high y own_⟩
    have ordered : t.fdes.val.Pairwise (·.at.val < ·.at.val) := by
      have := (List.pairwise_map (f := fun r : SystemLink.Traces.Row => r.site)).mpr spots.order
      rw [← maps] at this
      exact List.pairwise_map.mp this
    have ahead : stop.val ≤ start.val := ahead
    have long := spots.long
    rw [ends] at long
    obtain ⟨before',rs',new,ks,left',whole',small',grown,keeps,holds⟩ := keep_ok (fileId := fileId) same kind fits left whole small
      (fun x mem => by have := (sites x mem).1; omega) ordered kept
    obtain ⟨ts,kss,new',reads',keeps',grown',rest'⟩ := ih stop2 relas2 fdes2 _ before' rs' (by omega) left' whole' (small' stop2.val (by omega) fun x mem => (sites x mem).2) rest
    refine ⟨w::ts,ks::kss,new++new',?_,?_,by rw [grown',grown,List.append_assoc],?_⟩
    · intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel => exact go_next skips inside even reads (by rw [ends]; exact reads' fuel (by omega))
    · rw [List.mapM_cons,keeps,keeps']; rfl
    · refine ⟨by rw [List.flatten_cons]; exact joined holds rest'.rows,rest'.abi,?_,?_,rest'.big,rest'.version⟩
      · rw [rest'.pointers,List.all_cons,pointers,Bool.and_assoc]
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨kind,by rw [abis,equal]⟩
        · exact rest'.each x mem

theorem byte_small (b : ByteArray) (p : Nat) : Relr.Elf.bytes b p < 256 := by
  unfold Relr.Elf.bytes; split
  · exact UInt8.toNat_lt _
  · decide

/-- A table begins with a byte that isn't zero. -/
theorem table_begins {m : Machine} {b : ByteArray} {p room : Nat} {t : SystemLink.Traces.Table} (reads : SystemLink.Traces.table m b p room = some t) :
    Relr.Elf.bytes b p ≠ 0 := by
  unfold SystemLink.Traces.table at reads
  obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp reads
  have magic : m.read b p 2 = 0xdee2 := by
    simp only [guard] at test
    split at test
    · rename_i h; simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h; exact h.2
    · cases test
  intro zero
  have next := byte_small b (p+1)
  unfold SystemLink.Machine.read Relr.Elf.Format.number at magic
  split at magic
  · simp only [Relr.Elf.bigNumber,zero] at magic; omega
  · simp [Relr.Elf.number,Relr.Store.read,Relr.value,List.range_succ,zero] at magic; omega

/-- Bald reads the tables of a section that the claim's reader finds, and keeps the same rows of each. -/
theorem tables_ok {m : Machine} {version front fileId index : Nat} {object placements relocation} {f : SystemLink.ObjectFile} {live : Nat → Bool} {all : List Rela} {r : Reader}
    {stride : Std.Usize} (shape : Shape version stride front) (same : Same m version object placements relocation f index live all) (order : m.format.big = r.big_endian)
    (room : (file r).size+2^40 ≤ Std.Usize.max) {own : bald_input_types.InputSectionId} {relas : Relas} (left : Left relas all) {input : Input}
    (ran : tables stride object own placements r relocation relas = ok (.Ok input)) :
    ∃ ts kss, SystemLink.Traces.tables m (file r) = .ok ts ∧ ts ≠ [] ∧ ts.mapM (SystemLink.Traces.keep m fileId index f live) = .ok kss ∧
      Whole version front fileId index own input.abi r.big_endian true input.fdes.val ts kss input := by
  unfold tables at ran
  obtain ⟨o,read,rest⟩ := bound ran
  obtain ⟨⟨t,e⟩,is,ran'⟩ := tried rest fun _ => residual_err
  clear ran rest
  subst is
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨w,reads,kind,ends,abis,pointers,fits,spots⟩ := table_ok (m := m) order room shape (by omega) read
  obtain ⟨⟨res,relas2,fdes2⟩,kept,rest⟩ := bound ran'
  obtain ⟨_,is,ran⟩ := tried rest fun _ => residual_err
  clear ran' rest
  subst is
  have maps := sites_same fits
  have high : ∀ x ∈ t.fdes.val, x.at.val < e.val := by
    intro x mem
    have : x.at.val ∈ w.rows.map (·.site) := by rw [← maps]; exact List.mem_map_of_mem (f := fun x : Fde => x.at.val) mem
    obtain ⟨y,own_,is⟩ := List.mem_map.mp this
    rw [← is,← ends]
    exact spots.high y own_
  have ordered : t.fdes.val.Pairwise (·.at.val < ·.at.val) := by
    have := (List.pairwise_map (f := fun r : SystemLink.Traces.Row => r.site)).mpr spots.order
    rw [← maps] at this
    exact List.pairwise_map.mp this
  have long := spots.long
  rw [ends,zero] at long
  obtain ⟨before',rs',new,ks,left',whole',small',grown,keeps,holds⟩ := keep_ok (fileId := fileId) (before := []) (low := 0) same kind fits left rfl (by simp)
    (fun _ _ => Nat.zero_le _) ordered kept
  unfold tables_loop at ran
  obtain ⟨ts,kss,new',reads',keeps',grown',rest'⟩ := section_loop (fileId := fileId) shape same order room ((file r).size+1) e relas2 fdes2 _ before' rs' (by omega) left' whole'
    (small' e.val (by omega) high) ran
  have grown : fdes2.val = new := by rw [grown]; simp
  have begins := table_begins reads
  rw [zero] at reads begins
  have size : 0 < (file r).size := by
    apply Nat.pos_of_ne_zero; intro none_; apply begins; simp [Relr.Elf.bytes,none_]
  refine ⟨w::ts,ks::kss,?_,by simp,by rw [List.mapM_cons,keeps,keeps']; rfl,?_⟩
  · unfold SystemLink.Traces.tables
    obtain ⟨k,is⟩ : ∃ k, (file r).size = k+1 := ⟨(file r).size-1,by omega⟩
    have := go_next (m := m) (fuel := k) (p := 0) (skip_to ⟨Nat.le_refl 0,fun q lo hi => absurd hi (Nat.not_lt_zero q)⟩ size begins) size rfl reads
      (by rw [ends]; exact reads' k (by omega))
    rw [← is] at this; exact this
  · refine ⟨by rw [grown',grown,List.flatten_cons]; exact joined holds rest'.rows,rfl,?_,?_,rest'.big,rest'.version⟩
    · rw [rest'.pointers,List.all_cons,pointers,Bool.true_and]
    · intro x mem
      rw [rest'.abi]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨kind,abis⟩
      · exact rest'.each x mem

#print axioms section_loop
#print axioms tables_ok
end TraceSection
