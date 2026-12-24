import LinkReferenceSequenceProofs
import LinkReferenceArchives
import LinkReferenceReading

/-! The stages of the reference, with files that keep one number for the whole
command. The reference reads the files of a stage again, so the number of a
file changes from one stage to the next. Here each file has a second number
that stays. The searches of a stage are then `Passes` over these files, and those of
a command are `Links`. -/
namespace LinkReference.Sequence
open LinkObjects LinkResolve Relr.Elf LinkReference.Targets

/-- A reading of a static link: `.reference`, or `.runtime` for files with
unwind tables or thread-local data. -/
class Plain (mode : ReadMode) : Prop where
  static : Targets.Static mode

instance : Plain .reference := ⟨.inl rfl⟩
instance : Plain .runtime := ⟨.inr rfl⟩

variable {mode : ReadMode} [Plain mode]
set_option linter.unusedSectionVars false

/-- What the reader makes of these bytes under this number. -/
def Reading (mode : ReadMode) (n : Nat) (b : ByteArray) (o : Object) : Prop :=
  ∃ f md, Objects.readInfoAs 8 1 b = .ok f ∧ catalogue n b mode f = .ok md ∧ o = md.object

theorem Reading.slot {n b o} (h : Reading mode n b o) : o.fileSlot = some n := by
  obtain ⟨_,_,read,cat,rfl⟩ := h
  exact (catalogued Plain.static read cat).2

theorem Reading.index {n b u} (ok : indexUnit n b mode = .ok u) : Reading mode n b u.object := by
  obtain ⟨f,read,more⟩ := bind_read ok
  obtain ⟨md,cat,e⟩ := bind_read more
  cases e
  exact ⟨f,md,read,cat,rfl⟩

/-- Consecutive files. -/
def Rows (mode : ReadMode) (base : Nat) (files : List ByteArray) (os : List Object) : Prop :=
  files.length = os.length ∧ ∀ (k : Nat) b o, files[k]? = some b → os[k]? = some o → Reading mode (base+k) b o

private theorem mapM_each {α β : Type} {f : α → ResultOf β} {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    xs.length = ys.length ∧ ∀ (k : Nat) x y, xs[k]? = some x → ys[k]? = some y → f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,more⟩ := bind_read ok
    obtain ⟨ys',rest,e⟩ := bind_read more
    cases e
    obtain ⟨len,each⟩ := ih rest
    refine ⟨by simp [len],fun k a b ha hb => ?_⟩
    cases k with
    | zero => cases ha; cases hb; exact one
    | succ k => exact each k a b ha hb

theorem declarations_rows {base : Nat} {files : List ByteArray} {os : List Object}
    (ok : Mixed.declarations indexUnit mode base files = .ok os) : Rows mode base files os := by
  obtain ⟨len,each⟩ := mapM_each ok
  refine ⟨by simpa using len,fun k b o hb ho => ?_⟩
  have row : files.indexed[k]? = some (k,b) := by
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hb
    refine List.getElem?_eq_some_iff.mpr ⟨by simpa using lt,?_⟩
    rw [List.getElem_indexed,e]
  have run := each k _ _ row ho
  dsimp only at run
  obtain ⟨u,read,e⟩ : ∃ u, indexUnit (base+k) b mode = .ok u ∧ u.object = o := by
    cases h : indexUnit (base+k) b mode with
    | error => rw [h] at run; cases run
    | ok u => rw [h] at run; cases run; exact ⟨u,rfl,rfl⟩
  exact e ▸ Reading.index read

theorem Rows.slots {base : Nat} {files : List ByteArray} {os : List Object} (h : Rows mode base files os) :
    os.map Object.fileSlot = (List.range' base files.length).map some := by
  refine List.ext_getElem (by simp [h.1]) fun k h1 h2 => ?_
  have lt : k < os.length := by simpa using h1
  have := (h.2 k _ _ (List.getElem?_eq_getElem (h.1 ▸ lt)) (List.getElem?_eq_getElem lt)).slot
  simpa using this

private theorem some_nodup (a n : Nat) : ((List.range' a n).map some).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp List.nodup_range').imp fun ne e => ne (Option.some.inj e)

theorem Rows.append {base : Nat} {fs gs : List ByteArray} {os ps : List Object} (a : Rows mode base fs os) (b : Rows mode (base+fs.length) gs ps) :
    Rows mode base (fs ++ gs) (os ++ ps) := by
  refine ⟨by simp [a.1,b.1],fun k x o hx ho => ?_⟩
  by_cases lt : k < fs.length
  · rw [List.getElem?_append_left lt] at hx
    rw [List.getElem?_append_left (a.1 ▸ lt)] at ho
    exact a.2 k x o hx ho
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hx
    rw [List.getElem?_append_right (by rw [← a.1]; exact Nat.le_of_not_lt lt)] at ho
    have := b.2 _ x o hx (a.1 ▸ ho)
    rwa [show base + fs.length + (k - fs.length) = base + k by omega] at this

/-- An input that is loaded in any case. -/
def Item.named : Item → Bool
  | .required _ => true
  | .library _ => false

/-- The batches of a group without another group in it. -/
theorem catalogue_rows {base : Nat} {items : List Item} {ts : List (Tree Mixed.Batch)}
    (ok : Mixed.catalogue indexUnit mode base (items.map .leaf) = .ok ts) :
    ∃ bs : List Mixed.Batch, ts = bs.map .leaf ∧ Mixed.files ts = bs.flatMap Mixed.Batch.files ∧
      Rows mode base (bs.flatMap Mixed.Batch.files) (bs.flatMap Mixed.Batch.rows) ∧ bs.map Mixed.Batch.required = items.map Item.named := by
  induction items generalizing base ts with
  | nil =>
    cases ok
    exact ⟨[],rfl,rfl,⟨rfl,by simp⟩,rfl⟩
  | cons item items ih =>
    rw [List.map_cons,Mixed.catalogue] at ok
    obtain ⟨t,first,more⟩ := bind_read ok
    obtain ⟨rest,tail,e⟩ := bind_read more
    cases e
    rw [Mixed.one] at first
    obtain ⟨b,batch,e⟩ := bind_read first
    cases e
    obtain ⟨kind,files,rows,decl,rfl,which⟩ : ∃ kind files rows, Mixed.declarations indexUnit mode base files = .ok rows ∧
        b = ⟨kind,files,rows⟩ ∧ kind = item.named := by
      unfold Mixed.batch at batch
      cases item with
      | required x | library x =>
        obtain ⟨files,_,more⟩ := bind_read batch
        obtain ⟨_,e,more⟩ := bind_read more
        cases e
        obtain ⟨rows,decl,e⟩ := bind_read more
        cases e
        exact ⟨_,files,rows,decl,rfl,rfl⟩
    have here := declarations_rows decl
    have own : Mixed.files [Tree.leaf (Mixed.Batch.mk kind files rows)] = files := by simp [Mixed.files,Tree.leavesAll,Tree.leaves]
    rw [own] at tail
    obtain ⟨bs,rfl,all,after,kinds⟩ := ih tail
    refine ⟨⟨kind,files,rows⟩ :: bs,rfl,?_,by simpa using here.append after,?_⟩
    · rw [List.flatMap_cons,← all]
      simp [Mixed.files,Tree.leavesAll,Tree.leaves]
    · rw [List.map_cons,List.map_cons,kinds]
      exact congrArg (· :: _) which

/-- A file with the number that it keeps for the whole command. -/
def numbered (o : Object) (n : Nat) : Object := {o with fileSlot := some n}

/-- These objects are the files, with numbers below `limit`. -/
def Kept (mode : ReadMode) (limit : Nat) (files : List ByteArray) (os : List Object) : Prop :=
  files.length = os.length ∧ (os.map Object.fileSlot).Nodup ∧
    ∀ (k : Nat) b o, files[k]? = some b → os[k]? = some o → ∃ m n p, m < limit ∧ Reading mode n b p ∧ o = numbered p m

private theorem Reading.sight {n m b o p} (a : Reading mode n b o) (c : Reading mode m b p) : o.sight = p.sight ∧ o.Clean ∧ p.Clean := by
  obtain ⟨f,_,read,h,rfl⟩ := a
  obtain ⟨g,_,read',h',rfl⟩ := c
  rw [read] at read'
  cases read'
  exact ⟨catalogue_same Plain.static read h h',catalogue_clean Plain.static read h,catalogue_clean Plain.static read h'⟩

private theorem numbered_sight (o : Object) (m : Nat) : (numbered o m).sight = o.sight := rfl
private theorem numbered_clean {o : Object} (h : o.Clean) (m : Nat) : (numbered o m).Clean := ⟨h.refs,h.commons⟩

/-- The number that lasts, for a file of a stage that starts at `base`. -/
def lasting (base limit : Nat) (o : Object) : Object := numbered o (o.fileSlot.getD 0 - base + limit)

/-- A stage, with the numbers that last. -/
def unit (base limit : Nat) (bs : List Mixed.Batch) : List Shelf := bs.map fun b => ⟨b.required,b.rows.map (lasting base limit)⟩

/-- The stage in its own numbers does what `Passes` does in the lasting ones. -/
theorem stage_passes {command : Object} (none_ : command.fileSlot = none) (clean : command.Clean) {reg : List ByteArray} {regular gs : List Object}
    (read : Rows mode 0 reg regular) {limit : Nat} (kept : Kept mode limit reg gs) {bs : List Mixed.Batch}
    (rows : Rows mode reg.length (bs.flatMap Mixed.Batch.files) (bs.flatMap Mixed.Batch.rows)) {added : List ByteArray}
    {result : List Object}
    (searched : (bs.flatMap Mixed.Batch.rows).Nodup → (∀ o ∈ command :: regular, o ∉ bs.flatMap Mixed.Batch.rows) →
      Passes (bs.map Mixed.Batch.shelf) true (command :: regular) result)
    (copies : Copies reg.length (bs.flatMap Mixed.Batch.files) (result.drop (regular.length+1)) added) :
    ∃ new : List Object, Passes (unit reg.length limit bs) true (command :: gs) (command :: gs ++ new) ∧
      Kept mode (limit + (bs.flatMap Mixed.Batch.files).length) (reg ++ added) (gs ++ new) := by
  let φ := lasting reg.length limit
  let mark : Object → Object × Object := fun o => (o,φ o)
  let live := (command,command) :: regular.zip gs
  let all := live ++ (bs.flatMap Mixed.Batch.rows).map mark
  let bs₂ : List Shelf₂ := bs.map fun b => ⟨b.required,b.rows.map mark⟩
  have sizes : regular.length = gs.length := read.1.symm.trans kept.1
  have regularAt {i : Nat} {o : Object} (h : regular[i]? = some o) : ∃ b, reg[i]? = some b ∧ Reading mode i b o := by
    have lt : i < reg.length := by rw [read.1]; exact (List.getElem?_eq_some_iff.mp h).1
    exact ⟨_,List.getElem?_eq_getElem lt,by simpa using read.2 i _ o (List.getElem?_eq_getElem lt) h⟩
  have rowAt {o : Object} (h : o ∈ bs.flatMap Mixed.Batch.rows) : ∃ k b, (bs.flatMap Mixed.Batch.files)[k]? = some b ∧ Reading mode (reg.length+k) b o := by
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp h
    have lt : k < (bs.flatMap Mixed.Batch.files).length := by rw [rows.1]; exact hk
    exact ⟨k,_,List.getElem?_eq_getElem lt,rows.2 k _ o (List.getElem?_eq_getElem lt) (List.getElem?_eq_some_iff.mpr ⟨hk,e⟩)⟩
  have marked {k b o} (h : Reading mode (reg.length+k) b o) : φ o = numbered o (k+limit) := by
    simp only [φ,lasting,h.slot,Option.getD_some,Nat.add_sub_cancel_left]
  -- No number twice, on either side.
  have firsts : live.map Prod.fst = command :: regular := by
    simp only [live,List.map_cons,List.map_fst_zip (Nat.le_of_eq sizes)]
  have seconds : live.map Prod.snd = command :: gs := by
    simp only [live,List.map_cons,List.map_snd_zip (Nat.le_of_eq sizes.symm)]
  have slots₁ : (all.map fun z => z.1.fileSlot).Nodup := by
    have e : (all.map fun z => z.1.fileSlot) = none :: (List.range' 0 (reg.length + (bs.flatMap Mixed.Batch.files).length)).map some := by
      have h1 : (live.map fun z => z.1.fileSlot) = (live.map Prod.fst).map Object.fileSlot := by rw [List.map_map]; rfl
      have h2 : (((bs.flatMap Mixed.Batch.rows).map mark).map fun z => z.1.fileSlot) = (bs.flatMap Mixed.Batch.rows).map Object.fileSlot := by
        rw [List.map_map]; rfl
      rw [show all = live ++ (bs.flatMap Mixed.Batch.rows).map mark from rfl,List.map_append,h1,h2,firsts,List.map_cons,none_,read.slots,rows.slots,
        List.cons_append,← List.map_append]
      congr 2
      have := List.range'_append_1 (s := 0) (m := reg.length) (n := (bs.flatMap Mixed.Batch.files).length)
      simpa using this
    rw [e]
    exact List.nodup_cons.mpr ⟨by simp,some_nodup _ _⟩
  have slots₂ : (all.map fun z => z.2.fileSlot).Nodup := by
    have e : (all.map fun z => z.2.fileSlot) = none :: (gs.map Object.fileSlot ++ (List.range' limit (bs.flatMap Mixed.Batch.files).length).map some) := by
      have h1 : (live.map fun z => z.2.fileSlot) = (live.map Prod.snd).map Object.fileSlot := by rw [List.map_map]; rfl
      have h2 : (((bs.flatMap Mixed.Batch.rows).map mark).map fun z => z.2.fileSlot) = (List.range' limit (bs.flatMap Mixed.Batch.files).length).map some := by
        rw [List.map_map]
        refine List.ext_getElem (by simp [rows.1]) fun k h1 h2 => ?_
        have lt : k < (bs.flatMap Mixed.Batch.rows).length := by simpa using h1
        have := marked (rows.2 k _ _ (List.getElem?_eq_getElem (rows.1 ▸ lt)) (List.getElem?_eq_getElem lt))
        rw [List.getElem_map,List.getElem_map,List.getElem_range']
        show (φ _).fileSlot = _
        rw [this]
        show some (k+limit) = some (limit+1*k)
        rw [Nat.one_mul,Nat.add_comm]
      rw [show all = live ++ (bs.flatMap Mixed.Batch.rows).map mark from rfl,List.map_append,h1,h2,seconds,List.map_cons,none_,List.cons_append]
    have low : ∀ x ∈ gs.map Object.fileSlot, ∃ m, m < limit ∧ x = some m := by
      intro x m
      obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
      obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp mo
      obtain ⟨m,_,p,lt,_,e⟩ := kept.2.2 k _ o (List.getElem?_eq_getElem (kept.1 ▸ hk)) (List.getElem?_eq_some_iff.mpr ⟨hk,e⟩)
      exact ⟨m,lt,by rw [e]; rfl⟩
    rw [e]
    refine List.nodup_cons.mpr ⟨fun m => ?_,List.nodup_append.mpr ⟨kept.2.1,some_nodup _ _,fun x hx y hy e => ?_⟩⟩
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨_,_,e⟩ := low _ m; cases e
      · simp at m
    · obtain ⟨m,lt,e1⟩ := low x hx
      obtain ⟨n,hn,e2⟩ := List.mem_map.mp hy
      rw [e1,← e2] at e
      cases e
      have := List.mem_range'_1.mp hn
      omega
  have paired : Paired all := by
    refine ⟨fun z m => ?_,nodup_of_map (f := Object.fileSlot) (by rw [List.map_map]; exact slots₁),
      nodup_of_map (f := Object.fileSlot) (by rw [List.map_map]; exact slots₂)⟩
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨rfl,clean,clean⟩
      · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
        have h := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
        obtain ⟨h1,h2⟩ := List.getElem?_zip_eq_some.mp h
        obtain ⟨b,hb,one⟩ := regularAt h1
        obtain ⟨m,n,p,_,two,e⟩ := kept.2.2 i b _ hb h2
        obtain ⟨s,c1,c2⟩ := one.sight two
        rw [e]
        exact ⟨s,c1,numbered_clean c2 m⟩
    · obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
      obtain ⟨k,b,_,h⟩ := rowAt mo
      obtain ⟨_,c,_⟩ := h.sight h
      exact ⟨rfl,c,numbered_clean c _⟩
  have onceAll : all.Nodup := nodup_of_map slots₁
  have rowsOnce := (List.nodup_append.mp onceAll).2.1
  have flat₂ : bs₂.flatMap Shelf₂.rows = (bs.flatMap Mixed.Batch.rows).map mark := by
    simp only [bs₂,List.flatMap_map,List.map_flatMap]
  have onceRows : (bs.flatMap Mixed.Batch.rows).Nodup := nodup_of_map rowsOnce
  have passes := searched onceRows (fun o mo mr => by
    have h1 : (o,φ o) ∈ all := List.mem_append_right _ (List.mem_map_of_mem mr)
    rw [← firsts] at mo
    obtain ⟨z,mz,e⟩ := List.mem_map.mp mo
    have := inj paired.left z (List.mem_append_left _ mz) _ h1 e
    exact (List.nodup_append.mp onceAll).2.2 z mz _ (List.mem_map_of_mem mr) this)
  have ones : bs.map Mixed.Batch.shelf = bs₂.map Shelf₂.one := by
    simp only [bs₂,List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp,Mixed.Batch.shelf,Shelf₂.one,List.map_map]
    congr 1
    exact (List.map_id _).symm
  have twos : unit reg.length limit bs = bs₂.map Shelf₂.two := by
    simp only [bs₂,List.map_map,unit]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp,Shelf₂.two,List.map_map]
    rfl
  rw [ones] at passes
  have liveFrom : From all live := ⟨fun z m => List.mem_append_left _ m,(List.nodup_append.mp onceAll).1⟩
  have shelfFrom : ∀ b ∈ bs₂, From all b.rows := by
    intro b m
    refine ⟨fun z mz => List.mem_append_right _ (flat₂ ▸ List.mem_flatMap.mpr ⟨b,m,mz⟩),?_⟩
    have := rowsOnce
    rw [← flat₂] at this
    exact (List.pairwise_flatMap.mp this).1 b m
  obtain ⟨ws,w,e1,passes₂⟩ := passes.pairs paired shelfFrom (by rw [flat₂]; exact rowsOnce) liveFrom firsts.symm (fun _ b m _ z mz ml =>
    (List.nodup_append.mp onceAll).2.2 z ml z (flat₂ ▸ List.mem_flatMap.mpr ⟨b,m,mz⟩) rfl)
  obtain ⟨more,grown⟩ := passes.prefix_
  have front : ws.take live.length = live := by
    refine map_inj paired.left (fun z m => w.sub z (List.mem_of_mem_take m)) liveFrom.sub ?_
    have len : live.length = (command :: regular).length := by rw [← firsts,List.length_map]
    rw [List.map_take,← e1,grown,len,List.take_left,firsts]
  have parts : ws = live ++ ws.drop live.length := by
    conv => lhs; rw [← List.take_append_drop live.length ws,front]
  have rest₁ : result.drop (regular.length+1) = (ws.drop live.length).map Prod.fst := by
    have len : live.length = regular.length + 1 := by have := congrArg List.length firsts; simpa using this
    rw [e1,List.map_drop,len]
  refine ⟨(ws.drop live.length).map Prod.snd,?_,?_⟩
  · rw [twos,← seconds,← List.map_append,← parts]
    exact passes₂
  · rw [rest₁] at copies
    have total : ((gs ++ (ws.drop live.length).map Prod.snd).map Object.fileSlot).Sublist (ws.map fun z => z.2.fileSlot) := by
      have : (ws.map fun z => z.2.fileSlot) = (ws.map Prod.snd).map Object.fileSlot := by rw [List.map_map]; rfl
      rw [this]
      refine List.Sublist.map _ ?_
      conv => rhs; rw [parts,List.map_append,seconds]
      exact .cons _ (.refl _)
    have sizeNew : added.length = (ws.drop live.length).length := by
      have : ∀ {os : List Object} {bs' : List ByteArray}, Copies reg.length (bs.flatMap Mixed.Batch.files) os bs' → bs'.length = os.length := by
        intro os bs' h
        induction h with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simpa using this copies
    refine ⟨by simp [kept.1,sizeNew],(nodup_map slots₂ w).sublist total,fun k b o hb ho => ?_⟩
    by_cases lt : k < reg.length
    · rw [List.getElem?_append_left lt] at hb
      rw [List.getElem?_append_left (kept.1 ▸ lt)] at ho
      obtain ⟨m,n,p,h,rest⟩ := kept.2.2 k b o hb ho
      exact ⟨m,n,p,by omega,rest⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hb
      rw [List.getElem?_append_right (by rw [← kept.1]; exact Nat.le_of_not_lt lt),← kept.1,List.getElem?_map] at ho
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ho
      obtain ⟨q,hq,n,slot,hit⟩ := copies.backed hb
      rw [List.getElem?_map,hz] at hq
      cases hq
      have mz : z ∈ ws.drop live.length := List.mem_of_getElem? hz
      have za := w.sub z (List.mem_of_mem_drop mz)
      rcases List.mem_append.mp za with early | row
      · -- The files from before have smaller numbers in this stage.
        have : z.1 ∈ command :: regular := by rw [← firsts]; exact List.mem_map_of_mem early
        rcases List.mem_cons.mp this with e | m
        · rw [e,none_] at slot; cases slot
        · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
          obtain ⟨b',hb',one⟩ := regularAt (List.getElem?_eq_some_iff.mpr ⟨hi,e⟩)
          rw [one.slot] at slot
          have := (List.getElem?_eq_some_iff.mp hb').1
          cases slot
          omega
      · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp row
        obtain ⟨j,b',hj,one⟩ := rowAt mx
        have same : j = n := by
          have := one.slot.symm.trans slot
          simp only [Option.some.injEq] at this
          omega
        subst same
        rw [hj] at hit
        cases hit
        have := (List.getElem?_eq_some_iff.mp hj).1
        exact ⟨j+limit,_,x,by omega,one,marked one⟩

/-- One archive on its own is searched once. -/
theorem search_passes {live rows : List Object} (apart : ∀ o ∈ live, o ∉ rows) : Passes [⟨false,rows⟩] true live (select ⟨live,rows,.gnu⟩) := by
  classical
  have first : round true live [⟨false,rows⟩] = select ⟨live,rows,.gnu⟩ := by
    have : rows.filter (fun o => decide (o ∉ live)) = rows := List.filter_eq_self.mpr fun o m => by simpa using fun h => apart o h m
    simp only [round,List.foldl_cons,List.foldl_nil,look,Bool.false_eq_true,ite_false,this]
  refine .more ?_
  rw [first]
  refine .stop ?_
  have settled := ((select_exact ⟨live,rows,.gnu⟩ _).mp rfl).run.settled
  simp only [round,List.foldl_cons,List.foldl_nil,look,Bool.false_eq_true,ite_false]
  exact select_settled fun d ask hard o m offer => settled d ask hard o (List.mem_append_right _ (List.mem_filter.mp m).1) offer

/-- Named files are loaded. -/
theorem named_passes (live rows : List Object) : Passes [⟨true,rows⟩] true live (live ++ rows) :=
  .more (.stop rfl)

/-- Bytes that the reference can read. -/
def Readable (mode : ReadMode) (files : List ByteArray) : Prop := ∀ b ∈ files, ∃ n o, Reading mode n b o

/-- Files with lasting numbers. -/
def Holds (mode : ReadMode) (files : List ByteArray) (os : List Object) : Prop :=
  files.length = os.length ∧ ∀ (k : Nat) b o, files[k]? = some b → os[k]? = some o → ∃ m n p, Reading mode n b p ∧ o = numbered p m

private theorem Kept.more {limit : Nat} {reg files : List ByteArray} {gs : List Object} (kept : Kept mode limit reg gs) (readable : Readable mode files) :
    ∃ new, Holds mode files new ∧ Kept mode (limit+files.length) (reg ++ files) (gs ++ new) := by
  induction files generalizing limit reg gs with
  | nil => exact ⟨[],⟨rfl,by simp⟩,by simpa using kept⟩
  | cons b files ih =>
    obtain ⟨n,p,read⟩ := readable b (by simp)
    have next : Kept mode (limit+1) (reg ++ [b]) (gs ++ [numbered p limit]) := by
      refine ⟨by simp [kept.1],?_,fun k c o hc ho => ?_⟩
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨kept.2.1,by simp,fun x hx y hy e => ?_⟩
        obtain ⟨o,mo,rfl⟩ := List.mem_map.mp hx
        obtain ⟨k,hk,at_⟩ := List.mem_iff_getElem.mp mo
        obtain ⟨m,_,q,lt,_,e'⟩ := kept.2.2 k _ o (List.getElem?_eq_getElem (kept.1 ▸ hk)) (List.getElem?_eq_some_iff.mpr ⟨hk,at_⟩)
        have hy : y = some limit := by simpa [numbered] using hy
        rw [e',hy] at e
        simp only [numbered,Option.some.injEq] at e
        omega
      · by_cases lt : k < reg.length
        · rw [List.getElem?_append_left lt] at hc
          rw [List.getElem?_append_left (kept.1 ▸ lt)] at ho
          obtain ⟨m,n,q,h,rest⟩ := kept.2.2 k c o hc ho
          exact ⟨m,n,q,by omega,rest⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hc
          rw [List.getElem?_append_right (by rw [← kept.1]; exact Nat.le_of_not_lt lt),← kept.1] at ho
          obtain ⟨z,e⟩ : ∃ z, k - reg.length = z := ⟨_,rfl⟩
          rw [e] at hc ho
          cases z with
          | zero => cases hc; cases ho; exact ⟨limit,n,p,by omega,read,rfl⟩
          | succ z => simp at hc
    obtain ⟨new,holds,all⟩ := ih next fun c m => readable c (by simp [m])
    refine ⟨numbered p limit :: new,⟨by simp [holds.1],fun k c o hc ho => ?_⟩,?_⟩
    · cases k with
      | zero => cases hc; cases ho; exact ⟨limit,n,p,read,rfl⟩
      | succ k => exact holds.2 k c o hc ho
    · simpa [Nat.add_assoc,Nat.add_comm 1] using all

private theorem Rows.holds {base limit : Nat} {files : List ByteArray} {os : List Object} (h : Rows mode base files os) :
    Holds mode files (os.map (lasting base limit)) := by
  refine ⟨by simp [h.1],fun k b o hb ho => ?_⟩
  rw [List.getElem?_map] at ho
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ho
  exact ⟨_,_,p,h.2 k b p hb hp,rfl⟩

private theorem extra_command (opt : LinkOptions) : opt.extra mode = [opt.command] := by
  rcases (Plain.static : Targets.Static mode) with rfl | rfl <;> rfl

/-- What the reader of a whole request makes of its files. -/
theorem sources_rows {reg files : List ByteArray} {opt : LinkOptions} {i : Input} {parts absolute}
    (decoded : decodeWith reg files opt mode = .ok (i,parts,absolute)) :
    ∃ regular, i.regular = opt.command :: regular ∧ Rows mode 0 reg regular ∧ Rows mode reg.length files i.archive ∧ i.mode = opt.archiveMode := by
  obtain ⟨units,loaded,more⟩ := bind_read decoded
  obtain ⟨_,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,e⟩ := bind_read more
  cases e
  obtain ⟨len,each⟩ := mapM_each mapped
  rw [List.indexed_length,List.length_append] at len
  have get {n b o} (hb : (reg ++ files)[n]? = some b) (ho : (units.map UnitFile.object)[n]? = some o) : Reading mode n b o := by
    rw [List.getElem?_map] at ho
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ho
    have row : (reg ++ files).indexed[n]? = some (n,b) := by
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hb
      exact List.getElem?_eq_some_iff.mpr ⟨by simpa using lt,by rw [List.getElem_indexed,e]⟩
    obtain ⟨f,md,read,cat,e,_⟩ := input_facts (each n _ u row hu)
    exact ⟨f,md,read,cat,e⟩
  refine ⟨(units.map UnitFile.object).take reg.length,?_,⟨by simp; omega,fun k b o hb ho => ?_⟩,
    ⟨by simp only [unitInput,List.length_drop,List.length_map]; omega,fun k b o hb ho => ?_⟩,rfl⟩
  · simp only [unitInput,extra_command,List.singleton_append]
  · have lt := (List.getElem?_eq_some_iff.mp hb).1
    rw [List.getElem?_take_of_lt lt] at ho
    simpa using get (by rw [List.getElem?_append_left lt]; exact hb) ho
  · simp only [unitInput,List.getElem?_drop] at ho
    exact get (by rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]; exact hb) ho

/-- The members that a search picks can be found by their numbers. -/
private theorem picked_copies {reg files : List ByteArray} {os picked : List Object} (rows : Rows mode reg.length files os) (all : ∀ o ∈ picked, o ∈ os) :
    ∃ added, Copies reg.length files picked added := by
  induction picked with
  | nil => exact ⟨[],.nil⟩
  | cons o picked ih =>
    obtain ⟨bs,copied⟩ := ih fun x h => all x (List.mem_cons_of_mem _ h)
    obtain ⟨n,hn,e⟩ := List.mem_iff_getElem.mp (all o List.mem_cons_self)
    have fits : n < files.length := by rw [rows.1]; exact hn
    exact ⟨files[n] :: bs,.cons ⟨n,(rows.2 n _ o (List.getElem?_eq_getElem fits) (List.getElem?_eq_some_iff.mpr ⟨hn,e⟩)).slot,List.getElem?_eq_getElem fits⟩ copied⟩

/-- Two lists with corresponding items. -/
inductive Each {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : Each P [] []
  | cons {a b as bs} : P a b → Each P as bs → Each P (a :: as) (b :: bs)

/-- The unit of visits for a stage. -/
def UnitOf (mode : ReadMode) : Stage → List Shelf → Prop
  | .required xs, u => ∃ base files os, Whole.expand base xs mode = .ok files ∧ Holds mode files os ∧ u = [⟨true,os⟩]
  | .group libs, u => ∃ base files os, archiveGroup base libs mode = .ok files ∧ Holds mode files os ∧ u = [⟨false,os⟩]
  | .mixed items, u => ∃ base limit bs, Mixed.catalogue indexUnit mode base items = .ok (bs.map .leaf) ∧
      Rows mode base (bs.flatMap Mixed.Batch.files) (bs.flatMap Mixed.Batch.rows) ∧ u = unit base limit bs

/-- The order of GNU ld, and no group in another. -/
def Flat : Stage → Prop
  | .mixed items => ∃ xs : List Item, items = xs.map .leaf
  | _ => True

/-- The archives of the last stage. -/
private theorem group_passes {command : Object} (none_ : command.fileSlot = none) (clean : command.Clean) {opt : LinkOptions} (ld : opt.archiveMode = .gnu)
    (same : opt.command = command) {reg files added : List ByteArray} {i : Input} {picked gs : List Object} {parts absolute}
    (decoded : decodeWith reg files opt mode = .ok (i,parts,absolute)) (trace : i.extraction (i.regular ++ picked)) (copies : Copies reg.length files picked added) {limit : Nat}
    (kept : Kept mode limit reg gs) : ∃ os new, Holds mode files os ∧ Passes [⟨false,os⟩] true (command :: gs) (command :: gs ++ new) ∧
      Kept mode (limit + files.length) (reg ++ added) (gs ++ new) := by
  obtain ⟨regular,front,first,rows,gnu⟩ := sources_rows decoded
  subst same
  have result : select i = opt.command :: regular ++ picked := by rw [← front]; exact (select_exact i _).mpr trace
  have whole : i = ⟨opt.command :: regular,i.archive,.gnu⟩ := by
    obtain ⟨a,b,c⟩ := i
    simp only at front gnu
    rw [front,gnu,ld]
  obtain ⟨new,passes,all⟩ := stage_passes none_ clean first kept (bs := [⟨false,files,i.archive⟩]) (by simpa using rows) (result := select i)
    (added := added) (fun _ apart => by
      have := search_passes (live := opt.command :: regular) (rows := i.archive) (by simpa using apart)
      rw [← whole] at this
      exact this) (by
      rw [result]
      have : (opt.command :: regular ++ picked).drop (regular.length+1) = picked := by
        rw [show regular.length + 1 = (opt.command :: regular).length by simp,List.drop_left]
      rw [this]
      simpa using copies)
  exact ⟨_,new,rows.holds (limit := limit),by simpa [unit] using passes,by simpa using all⟩

/-- The names that the command asks for. -/
theorem command_clean (opt : LinkOptions) : opt.command.Clean := by
  constructor
  · intro r m
    have m : r ∈ (opt.start :: opt.forced).map fun n => Ref.mk (key n.bytes) false := by simpa [Object.refs,LinkOptions.command] using m
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp m
    exact public_key n.small
  · intro x m common
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
    cases common

private theorem lower_preserves {opt : LinkOptions} {gc : Bool} {stages : List Stage} : ∀ {reg : List ByteArray} {r : Request},
    lower opt gc reg stages mode = .ok r → ∃ tail, r.regular = reg ++ tail := by
  induction stages with
  | nil => intro reg r ok; cases ok; exact ⟨[],by simp⟩
  | cons s rest ih =>
    intro reg r ok
    cases s with
    | required xs | mixed xs =>
      rw [lower] at ok
      obtain ⟨more,_,ok⟩ := bind_read ok
      obtain ⟨tail,e⟩ := ih ok
      exact ⟨more ++ tail,by rw [e,List.append_assoc]⟩
    | group libs =>
      cases rest with
      | nil => cases ok; exact ⟨[],by simp⟩
      | cons next rest =>
        rw [lower] at ok
        obtain ⟨pulled,found,ok⟩ := bind_read ok
        obtain ⟨tail,e⟩ := ih ok
        obtain ⟨files,_,more⟩ := bind_read found
        obtain ⟨⟨i,_,_⟩,_,more⟩ := bind_read more
        obtain ⟨_,_,more⟩ := bind_read more
        obtain ⟨added,_,e'⟩ := bind_read more
        cases e'
        exact ⟨added ++ tail,by rw [e,List.append_assoc]⟩

/-- The stages up to the last one. The files of the request are read at the end. -/
theorem lower_links {opt : LinkOptions} (ld : opt.archiveMode = .gnu) (clean : opt.command.Clean) {gc : Bool} {stages : List Stage} :
    ∀ {reg : List ByteArray} {r : Request}, lower opt gc reg stages mode = .ok r → (∀ s ∈ stages, Flat s) → Readable mode r.regular →
    ∀ {limit : Nat} {gs : List Object}, Kept mode limit reg gs → ∃ front last us limit' gs', stages = front ++ last ∧
      Each (UnitOf mode) front us ∧ Links (opt.command :: gs) us (opt.command :: gs') ∧ Kept mode limit' r.regular gs' ∧
        ((last = [] ∧ r.archives = []) ∨ last = [.group r.archives]) := by
  have none_ : opt.command.fileSlot = none := rfl
  induction stages with
  | nil =>
    intro reg r ok _ _ limit gs kept
    cases ok
    exact ⟨[],[],[],_,_,rfl,.nil,.done,kept,.inl ⟨rfl,rfl⟩⟩
  | cons s rest ih =>
    intro reg r ok flat readable limit gs kept
    cases s with
    | required xs =>
      rw [lower] at ok
      obtain ⟨files,expanded,ok⟩ := bind_read ok
      obtain ⟨tail,e⟩ := lower_preserves ok
      obtain ⟨new,holds,kept'⟩ := kept.more (files := files) fun b m => readable b (by rw [e]; simp [m])
      obtain ⟨front,last,us,limit',gs',split,units,links,done,which⟩ := ih ok (fun s m => flat s (by simp [m])) readable kept'
      exact ⟨_ :: front,last,_ :: us,limit',gs',by rw [split]; rfl,.cons (show UnitOf mode (.required xs) [⟨true,new⟩] from ⟨_,files,new,expanded,holds,rfl⟩) units,
        .unit (named_passes _ new) links,done,which⟩
    | mixed items =>
      rw [lower] at ok
      obtain ⟨added,found,next⟩ := bind_read ok
      obtain ⟨regular,decl,found⟩ := bind_read found
      obtain ⟨ts,cat,found⟩ := bind_read found
      have copies := copies_exact.mp found
      obtain ⟨xs,rfl⟩ := flat (.mixed items) (by simp)
      obtain ⟨bs,rfl,files,rows,_⟩ := catalogue_rows cat
      have first := declarations_rows decl
      simp only [ld,files,id,extra_command,List.singleton_append,List.length_cons] at copies
      obtain ⟨new,passes,kept'⟩ := stage_passes none_ clean first kept rows (fun once apart => Mixed.finish_passes once apart) copies
      obtain ⟨front,last,us,limit',gs',split,units,links,done,which⟩ := ih next (fun s m => flat s (by simp [m])) readable kept'
      exact ⟨_ :: front,last,_ :: us,limit',gs',by rw [split]; rfl,.cons (show UnitOf mode (.mixed _) (unit reg.length limit bs) from ⟨_,limit,bs,cat,rows,rfl⟩) units,
        .unit passes links,done,which⟩
    | group libs =>
      cases rest with
      | nil =>
        cases ok
        exact ⟨[],_,[],_,_,rfl,.nil,.done,kept,.inr rfl⟩
      | cons next rest =>
        rw [lower] at ok
        obtain ⟨pulled,found,ok⟩ := bind_read ok
        obtain ⟨files,group,found⟩ := bind_read found
        obtain ⟨⟨i,parts,absolute⟩,decoded,found⟩ := bind_read found
        obtain ⟨_,_,found⟩ := bind_read found
        obtain ⟨added,bytes,e⟩ := bind_read found
        cases e
        obtain ⟨chosen,e,_⟩ := suffix ((select_exact i _).mp rfl)
        have copies : Copies reg.length files chosen added := by
          refine copies_exact.mp ?_
          rw [e,List.drop_left] at bytes
          exact bytes
        obtain ⟨os,new,holds,passes,kept'⟩ := group_passes none_ clean ld rfl decoded ((select_exact i _).mp e) copies kept
        obtain ⟨front,last,us,limit',gs',split,units,links,done,which⟩ := ih ok (fun s m => flat s (by simp [m])) readable kept'
        exact ⟨_ :: front,last,_ :: us,limit',gs',by rw [split]; rfl,.cons (show UnitOf mode (.group libs) [⟨false,os⟩] from ⟨_,files,os,group,holds,rfl⟩) units,
          .unit passes links,done,which⟩

private theorem Links.snoc {live mid result : List Object} {us : List (List Shelf)} {u : List Shelf} (a : Links live us mid) (b : Passes u true mid result) :
    Links live (us ++ [u]) result := by
  induction a with
  | done => exact .unit b .done
  | unit p _ ih => exact .unit p (ih b)

private theorem Each.snoc {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β} {a : α} {b : β} (h : Each P as bs) (one : P a b) :
    Each P (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons one .nil
  | cons p _ ih => exact .cons p ih

/-- The files that a command of the reference selects are those that the
searches of its units load, in the same order. Each unit has the files of one
stage. The numbers of the files last for the whole command. -/
theorem command_links {opt : LinkOptions} (ld : opt.archiveMode = .gnu) {gc : Bool} {stages : List Stage} {r : Request}
    (run : lower opt gc [] stages mode = .ok r) (flat : ∀ s ∈ stages, Flat s) {files : List ByteArray}
    (members : archiveGroup r.regular.length r.archives mode = .ok files) {i parts absolute}
    (decoded : decodeWith r.regular files opt mode = .ok (i,parts,absolute)) :
    ∃ us limit gs added picked, Each (UnitOf mode) stages us ∧ Links [opt.command] us (opt.command :: gs) ∧ select i = i.regular ++ picked ∧
      Copies r.regular.length files picked added ∧ Kept mode limit (r.regular ++ added) gs := by
  have clean := command_clean opt
  obtain ⟨regular,front_,first,rows,_⟩ := sources_rows decoded
  have readable : Readable mode r.regular := fun b m => by
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp m
    have lt : k < regular.length := first.1 ▸ hk
    exact ⟨_,_,first.2 k b _ (List.getElem?_eq_some_iff.mpr ⟨hk,e⟩) (List.getElem?_eq_getElem lt)⟩
  obtain ⟨front,last,us,limit,gs,rfl,units,links,kept,which⟩ := lower_links ld clean run flat readable (limit := 0) (gs := []) ⟨rfl,by simp,by simp⟩
  obtain ⟨picked,e,all⟩ := suffix ((select_exact i _).mp rfl)
  obtain ⟨added,copies⟩ := picked_copies rows all
  rcases which with ⟨rfl,none⟩ | rfl
  · have empty : files = [] := by
      rw [none] at members
      cases members
      rfl
    have nothing : i.archive = [] := List.eq_nil_of_length_eq_zero (by rw [← rows.1,empty]; rfl)
    have : picked = [] := by
      cases picked with
      | nil => rfl
      | cons o _ => have := all o (by simp); rw [nothing] at this; cases this
    subst this
    cases copies
    exact ⟨us,limit,gs,[],[],by simpa using units,links,e,.nil,by simpa using kept⟩
  · obtain ⟨os,new,holds,passes,kept'⟩ := group_passes rfl clean ld rfl decoded ((select_exact i _).mp e) copies kept
    exact ⟨us ++ [[⟨false,os⟩]],_,gs ++ new,added,picked,units.snoc (show UnitOf mode (.group r.archives) _ from ⟨_,files,os,members,holds,rfl⟩),
      Links.snoc links passes,e,copies,kept'⟩

#print axioms command_links
#print axioms stage_passes
end LinkReference.Sequence
