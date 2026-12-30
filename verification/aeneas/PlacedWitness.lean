import ArrangeWitness
import SharedCommand

/-! The assumptions about Bald's layout can hold together, addresses included. For the link of `LinkShared`, `ArrangeWitness` has the sections that
stage 83 makes. Here come the plan and the addresses that stages 84 and 85 can give them. -/
open Aeneas Aeneas.Std Result
namespace PlacedWitness
noncomputable section
open LinkObjects LinkReference LinkPlan BaldStage LinkShared SharedObjects ArrangeWitness
open LinkResolve hiding Common Demand
open bald_output_apply_types
open BinDelivers hiding Part
set_option maxRecDepth 100000

/-! ## Jobs that no plan changes -/

/-- The source has the blocks of the parts, as a job without unwind records does. -/
def Whole (j : Job) : Prop := j.source.blocks = j.parts.map Part.block ∧ j.source.gc = false

theorem store_same {j : Job} {ids : List Nat} (whole : Whole j) (unique : (j.parts.map (·.block.id)).Nodup)
    (none_ : ∀ p ∈ j.parts, p.zeroFill = true → p.block.id ∉ ids) : Named.store j ids = j := by
  unfold Named.store
  split
  · rfl
  have same : j.parts.map (Named.stored ids) = j.parts := (List.map_congr_left fun p mp => by
    unfold Named.stored
    split
    · rename_i h
      simp only [Bool.and_eq_true,List.contains_iff_mem] at h
      exact absurd h.2 (none_ p mp h.1)
    · rfl).trans (List.map_id _)
  have found : (j.source.blocks.map fun b => ((j.parts.map Part.block).find? (·.id == b.id)).getD b) = j.source.blocks := (List.map_congr_left fun b mb => by
    cases h : (j.parts.map Part.block).find? (·.id == b.id) with
    | none => rfl
    | some c =>
      have mc := List.mem_of_find?_eq_some h
      have eq : c.id = b.id := by simpa using List.find?_some h
      rw [whole.1] at mb
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mb
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mc
      rw [one_part unique mq mp eq]; rfl).trans (List.map_id _)
  dsimp only
  rw [same,found]

theorem physical_same {j : Job} (whole : Whole j) : Sharing.physical j [] = j := by
  have all_ : j.parts.filter (fun p => !([] : List Nat).contains p.block.id) = j.parts := List.filter_eq_self.mpr fun _ _ => rfl
  unfold Sharing.physical
  simp only [List.map_nil]
  rw [all_,← whole.1,← whole.2]

/-! ## The plan -/

/-- Where an input goes: its output section, and its offset there. -/
def seat : Nat → Nat × Nat := seatOf out fun k => pieces meant (mine k) (tail k)

def offsets : List Nat := [0,0,0,1,1,8]

section
variable {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
  (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts)
include knows scanned every

theorem rows_ : Rows demand [] sections match_ binding t out fun k => pieces meant (mine k) (tail k) := by
  have contents : LinkReference.Equivalence.Contents demand [first,second] := ⟨[],rfl,rfl⟩
  have separate_ : LinkReference.Equivalence.Separate demand.request.gc [first,second] t.job.source.input := by rw [(program knows.selects).2.2]; exact separate contents
  have inside {n} (low : n < 6) : part n low ∈ t.job.parts ++ t.tls := List.mem_append_left _ (every _ (List.getElem_mem _))
  refine BinDelivers.rows_of_delivered ((ran knows.selects).delivered knows scanned contents separate_ ?_)
  exact places (P := fun a => BinDelivers.Loaded a → meant a ∉ t.job.parts ++ t.tls → (meant a).size = 0 ∨ (meant a).flags &&& 5 = 0 ∨
      demand.request.gc = true ∧ LinkObjects.startup (meant a).name (meant a).flags = false)
    (fun _ no => absurd (inside (by decide)) no) (fun _ no => absurd (inside (by decide)) no) (fun _ no => absurd (inside (by decide)) no)
    (fun _ no => absurd (inside (by decide)) no) (fun _ no => absurd (inside (by decide)) no) (fun _ _ => .inl ghost.2.2.2.1)

theorem seats : seat 1 = (0,0) ∧ seat 2 = (1,0) ∧ seat 3 = (2,0) ∧ seat 8589934593 = (0,1) ∧ seat 8589934594 = (1,1) ∧ seat 863288492018 = (2,8) := by
  have R := rows_ knows scanned every
  obtain ⟨h0,h1,h2,_⟩ := held_
  obtain ⟨o0,o1,o2,o3,o4,o5,_⟩ := outs
  have find {p : Part} {s : Shape} {k n : Nat} (has : Has p s) (o : out p.block.id = k)
      (at_ : ((.input s.id,⟨max 1 s.align,s.size⟩),n) ∈ slotted (pieces meant (mine k) (tail k))) : seat s.id = (k,n) := by
    have := R.seat (p := p) (n := n) (by rw [o,cargo_ has]; exact at_)
    rw [o,has.1] at this
    exact this
  have a0 := find (n := 0) p0 o0 (by rw [h0]; exact List.mem_of_getElem? (i := 0) rfl)
  have a1 := find (n := 0) p1 o1 (by rw [h1]; exact List.mem_of_getElem? (i := 0) rfl)
  have a2 := find (n := 0) p2 o2 (by rw [h2]; exact List.mem_of_getElem? (i := 0) rfl)
  have a3 := find (n := 1) p3 o3 (by rw [h0]; exact List.mem_of_getElem? (i := 1) rfl)
  have a4 := find (n := 1) p4 o4 (by rw [h1]; exact List.mem_of_getElem? (i := 1) rfl)
  have a5 := find (n := 8) p5 o5 (by rw [h2]; exact List.mem_of_getElem? (i := 2) rfl)
  exact ⟨a0,a1,a2,a3,a4,a5⟩
end

/-- Nothing is merged, and the file stores no zeros of `.bss`. -/
def plan (t : Target) : Plan := ⟨storedOf sections t seat,joinedOf sections t seat,[],[],seat⟩

theorem undivided (t : Target) (id : Nat) : ¬(plan t).divided id := fun ⟨_,no,_⟩ => nomatch no

/-! ## The addresses -/

def outputs_ : List bald_layout_merge_types.OutputSection := [
  {output text 6#u64 1#u32 1#u64 2#u64 with addr := 4198400#u64, offset := 4096#u64},
  {output data 3#u64 1#u32 1#u64 2#u64 with addr := 4202496#u64, offset := 8192#u64},
  {output zeros 3#u64 8#u32 8#u64 16#u64 with addr := 4202504#u64, offset := 8194#u64}]

/-- One segment for the code, one for the data. -/
def addresses : Addresses where
  outputs := outputs_
  segments := [⟨5#u32,0#usize,0#usize,4198400#u64,4198400#u64,4096#u64,2#u64,2#u64,4096#u64⟩,
    ⟨6#u32,0#usize,0#usize,4202496#u64,4202496#u64,8192#u64,2#u64,24#u64,4096#u64⟩]
  page := 4096
  tls := none
  index := none
  headers := 176
  finish := 8194
  values := fun file sym => match file,sym with | 0,1 => 4198400 | 0,2 => 4202512 | 1,1 => 4198401 | _,_ => 0
  entry := 4198400

theorem headers_ : addresses.loads = [⟨⟨1,4096,4198400,2,2⟩,5,4096,4198400⟩,⟨⟨1,8192,4202496,2,24⟩,6,4096,4202496⟩] := by decide +kernel

/-- What holds for the three output sections holds for all. -/
theorem each_output {P : Nat → bald_layout_merge_types.OutputSection → Prop} (h0 : P 0 outputs_[0]) (h1 : P 1 outputs_[1]) (h2 : P 2 outputs_[2]) :
    ∀ (k : Nat) o, addresses.outputs[k]? = some o → P k o := fun k o at_ => by
  match k with
  | 0 => cases at_; exact h0
  | 1 => cases at_; exact h1
  | 2 => cases at_; exact h2
  | k + 3 => cases at_

/-- The addresses of the parts. -/
def spots_ : List Nat := [4198400,4202496,4202504,4198401,4202497,4202512]

section
variable {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
  (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts)
include knows

theorem job_of : ∃ c j, Named.Resolves demand.request c j ∧ t = ⟨Named.unframed j,none,fun l ps => Named.Placed c j l ps ∧
    ∀ p ∈ j.parts, p.block.unwind = true → ∀ y ∈ l, y.id ≠ p.block.id⟩ := by
  cases knows.selects with
  | runtime mode _ => cases mode
  | ordinary _ resolves => exact ⟨_,_,resolves,rfl⟩

theorem still_ : t.runtime = none ∧ t.tls = [] ∧ Whole t.job := by
  obtain ⟨c,j,_,rfl⟩ := job_of knows
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem inside {p : Part} (mp : p ∈ t.job.parts) : p ∈ decoded.2.1 := (program knows.selects).1 p (List.mem_append_left _ mp)

theorem placed_ {l : Layout} {ps : List LinkReference.Program} : t.placed l ps := by
  obtain ⟨c,j,resolves,rfl⟩ := job_of knows
  obtain ⟨no,none_,_⟩ := (choiceless resolves).1
  refine ⟨⟨?_,?_,?_⟩,fun p mp wind => ?_⟩
  · rw [no]; exact fun _ h => nomatch h
  · rw [no]; exact fun _ h => nomatch h
  · rw [none_]; exact fun _ h => nomatch h
  · have h := plain p ((inner resolves).1 p mp)
    simp [simple,wind] at h

include scanned

theorem unique_ : (t.job.parts.map (·.block.id)).Nodup := by
  have h := unique_parts scanned
  rwa [(still_ knows).2.1,List.append_nil] at h

include every

theorem cut_ : (plan t).cut t = t.job ∧ (plan t).parts t = t.job.parts ∧ ∀ b, (plan t).code t b = t.job ∧ (plan t).whole t b = t.job := by
  obtain ⟨none_,_,whole⟩ := still_ knows
  have unique := unique_ knows scanned
  have cut : (plan t).cut t = t.job := by
    show Frames.Audit.cut (Named.store t.job (storedOf sections t seat)) [] = t.job
    refine (show Frames.Audit.cut _ [] = _ from rfl).trans (store_same whole unique fun p mp zero here => ?_)
    obtain ⟨o,at_,kind⟩ := (picked (unique_parts scanned) (List.mem_append_left _ mp)).mp here
    obtain ⟨_,_,s2,_,_,s5⟩ := seats knows scanned every
    rcases parted (inside knows mp) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p0.2.2.2.2.2.1] at zero; cases zero
    · rw [p1.2.2.2.2.2.1] at zero; cases zero
    · rw [p2.1,s2] at at_; cases at_; exact kind rfl
    · rw [p3.2.2.2.2.2.1] at zero; cases zero
    · rw [p4.2.2.2.2.2.1] at zero; cases zero
    · rw [p5.1,s5] at at_; cases at_; exact kind rfl
  refine ⟨cut,?_,fun b => ?_⟩
  · unfold Plan.parts Plan.tls; rw [cut,none_]; exact List.append_nil _
  · unfold Plan.code Plan.whole; rw [none_]; exact ⟨cut,cut⟩

theorem merged : Merged sections match_ binding t (plan t) := by
  obtain ⟨cut,parts,both⟩ := cut_ knows scanned every
  obtain ⟨none_,tls,whole⟩ := still_ knows
  have no {id} (h : (plan t).divided id) {P : Prop} : P := absurd h (undivided t id)
  refine {
    divides := .inl rfl
    tabled := fun file sec p n _ at_ h => absurd h (unmerged at_)
    fresh := fun _ no => nomatch no
    follows := fun _ h => by rw [none_] at h; cases h
    spots := fun _ _ h => no h
    fits := fun _ _ h => no h
    pooled := fun _ _ h => no h
    apart := fun _ _ _ _ _ _ _ h => no h
    hosts := fun _ _ _ _ _ h => no h
    copies := fun b a ma => ?_
    distinct := ?_
    covered := fun b j mj => ?_ }
  · rw [(both b).1] at ma ⊢
    exact ⟨a,by show a ∈ sites (Sharing.physical t.job []).source _; rw [physical_same whole]; exact ma,.inl rfl⟩
  · have h := all_unique scanned.covered
    rw [tls,List.append_nil] at h
    rw [parts,cut]; exact h
  · have h := scanned.covered
    rw [tls,List.append_nil] at h
    unfold Target.all at h
    rw [none_] at h
    rw [parts,cut]
    simp only [List.mem_cons,List.not_mem_nil,or_false,both b,or_self] at mj
    rw [mj]; exact h

theorem arranged : Arranged demand [] sections match_ binding t (plan t) := by
  have binned := binned_of_rows (rows_ knows scanned every)
  exact arranged_of_binned binned scanned (binned.mixes scanned fun p mp _ => copied (List.mem_append_left _ mp)) rfl (fun _ _ => ⟨rfl,.rfl⟩) (merged knows scanned every)

/-! ## Where the parts are -/

theorem where_ : ∀ p ∈ t.job.parts, ∃ n, ∃ low : n < 6, p = part n low ∧ ((plan t).base addresses p).address = spots_[n] ∧
    (seat p.block.id).1 = [0,1,2,0,1,2][n]'low := by
  obtain ⟨s0,s1,s2,s3,s4,s5⟩ := seats knows scanned every
  have find {p : Part} {s : Shape} (has : Has p s) {k n : Nat} (at_ : seat s.id = (k,n)) (o) (there : addresses.outputs[k]? = some o) :
      ((plan t).base addresses p).address = o.addr.val + n ∧ (seat p.block.id).1 = k := by
    have at_ : seat p.block.id = (k,n) := by rw [has.1]; exact at_
    refine ⟨?_,by rw [at_]⟩
    unfold Plan.base
    rw [show (plan t).place p.block.id = (k,n) from at_]
    dsimp only
    rw [there]
  intro p mp
  rcases parted (inside knows mp) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by decide,rfl,find p0 s0 _ rfl⟩
  · exact ⟨1,by decide,rfl,find p1 s1 _ rfl⟩
  · exact ⟨2,by decide,rfl,find p2 s2 _ rfl⟩
  · exact ⟨3,by decide,rfl,find p3 s3 _ rfl⟩
  · exact ⟨4,by decide,rfl,find p4 s4 _ rfl⟩
  · exact ⟨5,by decide,rfl,find p5 s5 _ rfl⟩

/-- The layout gives a part its address, and any other number the address zero. -/
theorem at_part {p : Part} (mp : p ∈ t.job.parts) : (atId ((plan t).layout addresses t) p.block.id).address = ((plan t).base addresses p).address := by
  obtain ⟨cut,parts,_⟩ := cut_ knows scanned every
  unfold Plan.layout atId
  rw [parts,List.find?_append,List.find?_map]
  cases h : t.job.parts.find? ((fun b : Base => b.id == p.block.id) ∘ (plan t).base addresses) with
  | none =>
    have := List.find?_eq_none.mp h p mp
    exact absurd (by unfold Function.comp Plan.base; split <;> simp) this
  | some q =>
    have eq := List.find?_some h
    have eq : q.block.id = p.block.id := by unfold Function.comp Plan.base at eq; split at eq <;> simpa using eq
    rw [one_part (unique_ knows scanned) (List.mem_of_find?_eq_some h) mp eq]; rfl

theorem at_other {id : Nat} (no : ∀ p ∈ decoded.2.1, p.block.id ≠ id) : (atId ((plan t).layout addresses t) id).address = 0 := by
  obtain ⟨cut,parts,_⟩ := cut_ knows scanned every
  unfold Plan.layout atId
  rw [parts,cut,List.find?_append]
  have none_ : (t.job.parts.map ((plan t).base addresses)).find? (·.id == id) = none := by
    rw [List.find?_map,Option.map_eq_none_iff,List.find?_eq_none]
    intro p mp h
    refine no p (inside knows mp) ?_
    unfold Function.comp Plan.base at h; split at h <;> simpa using h
  rw [none_,Option.none_or]
  cases h : t.job.absoluteBases.find? (·.id == id) with
  | none => rfl
  | some b =>
    have mb := List.mem_of_find?_eq_some h
    unfold Job.absoluteBases at mb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
    rfl

/-- The address of a definition in one of the parts. -/
theorem value_ (n : Nat) (low : n < 6) {d : Defn} (id : d.sectionId = (part n low).block.id) (v : d.value = 0) :
    LinkPlan.target ((plan t).layout addresses t) d = spots_[n] := by
  have mp : part n low ∈ t.job.parts := every _ (List.getElem_mem _)
  obtain ⟨m,small,same,at_,_⟩ := where_ knows scanned every _ mp
  have : n = m := by
    have h := congrArg (fun p : Part => shape p) same
    simp only [shaped] at h
    revert h
    interval_cases n <;> interval_cases m <;> simp [shapes]
  subst this
  unfold LinkPlan.target
  rw [id,v,at_part knows scanned every mp,at_]; rfl

/-! ## The names -/

omit knows scanned every in
/-- A symbol of one of the files is the one that the reference reads there. -/
theorem row_of {f k : Nat} {v : Relr.Elf.Objects.Symbol} (use : SameUse demand [first,second] match_ f k v) :
    (f = 0 ∧ info₁.symbols[k]? = some v) ∨ (f = 1 ∧ info₂.symbols[k]? = some v) := by
  obtain ⟨files,old,new,a,g,n,⟨ms,group,rfl⟩,raw,slot,at_,_,readg,_,row⟩ := use.intro
  cases group
  match f with
  | 0 => cases slot; cases at_; exact .inl ⟨rfl,Except.ok.inj (readg.symm.trans read₁.1) ▸ row⟩
  | 1 => cases slot; cases at_; exact .inr ⟨rfl,Except.ok.inj (readg.symm.trans read₂.1) ▸ row⟩
  | f + 2 => simp at raw

omit knows scanned every in
theorem null_ {u : Parsed Unit} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {xs : List (List Nat)} (reads : Reads u b f) (all_ : spelt f = ([],0) :: xs.map (·,1))
    (zero : u.file.symbols.val[0]? = some null) {k : Nat} {v} (at_ : f.symbols[k]? = some v) (l : v.binding = 0) : k = 0 ∧ v.sect = 0 ∧ v.value = 0 := by
  have h : (([],0) :: xs.map (·,1))[k]? = some (v.name,v.binding) := by
    rw [← all_,spelt,List.getElem?_map,Array.getElem?_toList,at_]; rfl
  have k0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.getElem?_cons_succ,List.getElem?_map] at h
      obtain ⟨_,_,is⟩ := Option.map_eq_some_iff.mp h
      rw [l] at is
      simp at is
  subst k0
  have same := reads.symbols.2 0 _ _ zero at_
  obtain ⟨n,k,n0,run,is⟩ := same.sect
  obtain ⟨k',run',is'⟩ := ReadsCheck.sect (u := u.file) (n := n) (x := null) (by rw [n0]; exact zero) (by decide)
  obtain rfl : k = k' := by simpa using run.symm.trans run'
  have : k.val = 0 := is'
  refine ⟨rfl,?_,same.value.symm⟩
  rw [this] at is
  have index0 : index null 0 = 0 := by decide
  rw [index0] at is
  split at is
  · exact absurd is (by decide)
  · exact is.symm

omit knows scanned every in
theorem local_ {f k : Nat} {v : Relr.Elf.Objects.Symbol} (use : SameUse demand [first,second] match_ f k v) (l : v.binding = 0) :
    f < 2 ∧ k = 0 ∧ v.sect = 0 ∧ v.value = 0 := by
  have both := both_read
  unfold SameReading at both
  simp only [List.forall₂_cons,List.Forall₂.nil,and_true] at both
  rcases row_of use with ⟨rfl,at_⟩ | ⟨rfl,at_⟩
  · exact ⟨by decide,null_ (xs := [LinkReserved.ascii "_start",joint]) (both.1 _ read₁.1) symbols₁ rfl at_ l⟩
  · exact ⟨by decide,null_ (xs := [LinkReserved.ascii "f"]) (both.2 _ read₂.1) symbols₂ rfl at_ l⟩

omit knows scanned every in
/-- The linker defines no names, so its options stay as the command has them. -/
theorem offers_ {opt : LinkOptions} (h : Offers demand binding.Own opt) : ∃ hidden, opt = {demand.request.options with hidden} := by
  cases h with
  | plain => exact ⟨demand.request.options.hidden,rfl⟩
  | chosen _ resolves => rw [(choiceless resolves).1.2.2]; exact ⟨demand.request.options.hidden,rfl⟩
  | supplied h =>
    obtain ⟨defs,hidden,rfl,_,own⟩ := h
    have none_ : defs = [] := by
      cases defs with
      | nil => rfl
      | cons a _ =>
        obtain ⟨g,here,def_,_⟩ := (own a.name.bytes).mpr ⟨a,List.mem_cons_self ..,rfl⟩
        simp only [binding,List.mem_cons,List.not_mem_nil,or_false] at here
        rcases here with rfl | rfl | rfl <;> cases def_
    subst none_
    exact ⟨hidden,rfl⟩

theorem entry_ : addresses.entry = LinkPlan.target ((plan t).layout addresses t) t.job.start := by
  obtain ⟨opt,i,ps,offers,_,rfl,_,_,_,start,win,begins,_⟩ := knows.world
  obtain ⟨hidden,rfl⟩ := offers_ offers
  obtain ⟨d,found,id,v,_⟩ := winner names.1
  rw [(program knows.selects).2.2] at win
  have win : oracle decoded.1 (key (LinkReserved.ascii "_start")) = some start := by
    have named : demand.request.options.start.bytes = LinkReserved.ascii "_start" := by decide
    rw [← lookup_oracle,← named]; simpa [winners] using win
  cases found.symm.trans win
  rw [begins,value_ knows scanned every 0 (by decide) (id.trans p0.1.symm) v]; rfl

omit knows scanned every in
theorem address_ {c : Defn} {n : Nat} (h : (plan t).address ((plan t).layout addresses t) c = some n) : n = LinkPlan.target ((plan t).layout addresses t) c := by
  unfold Plan.address at h
  rw [show Entities.divided (plan t).entries c.sectionId = false from rfl] at h
  simp only [Bool.false_eq_true,ite_false] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

omit knows scanned every in
theorem numbers_ : ∀ p ∈ decoded.2.1, p.block.id ≠ 0 ∧ p.block.id ≠ 8589934592 := by
  intro p mp
  rcases by_number mp with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> decide

theorem values_ {f k : Nat} {v} (use : SameUse demand [first,second] match_ f k v) {c : Defn}
    (means : if v.binding = 0 then c.sectionId = v.sect + LinkIndex.stride * match_.slots.getD f 0 ∧ c.value = v.value
      else t.Uses v.name ∧ oracle t.job.source.input (key v.name) = some c)
    {n} (is : (plan t).address ((plan t).layout addresses t) c = some n) : addresses.values f k = n := by
  rw [address_ is]
  by_cases l : v.binding = 0
  · rw [ite_eq_left l] at means
    obtain ⟨small,rfl,s0,v0⟩ := local_ use l
    unfold LinkPlan.target
    rw [means.2,v0,means.1,s0]
    match f with
    | 0 => rw [show 0 + LinkIndex.stride * match_.slots.getD 0 0 = 0 from rfl,at_other knows scanned every fun p mp => (numbers_ p mp).1]; rfl
    | 1 => rw [show 0 + LinkIndex.stride * match_.slots.getD 1 0 = 8589934592 from rfl,at_other knows scanned every fun p mp => (numbers_ p mp).2]; rfl
    | f + 2 => omega
  · rw [ite_eq_right l,(program knows.selects).2.2] at means
    obtain ⟨w0,w1,w2⟩ := names
    rcases uses use l with ⟨rfl,rfl,named⟩ | ⟨rfl,rfl,named⟩ | ⟨rfl,rfl,named⟩ <;> rw [named] at means
    · obtain ⟨d,found,id,v,_⟩ := winner w0
      cases found.symm.trans means.2
      rw [value_ knows scanned every 0 (by decide) (id.trans p0.1.symm) v]; rfl
    · obtain ⟨d,found,id,v,_⟩ := winner w1
      cases found.symm.trans means.2
      rw [value_ knows scanned every 5 (by decide) (id.trans p5.1.symm) v]; rfl
    · obtain ⟨d,found,id,v,_⟩ := winner w2
      cases found.symm.trans means.2
      rw [value_ knows scanned every 3 (by decide) (id.trans p3.1.symm) v]; rfl

theorem compact_ (b) : LinkReference.Equivalence.Compact demand ((plan t).whole t b) ((plan t).layout addresses t) addresses.loads addresses.block := by
  rw [((cut_ knows scanned every).2.2 b).2]
  have wide : 2^20 ≤ LinkReference.Equivalence.room demand t.job := by unfold LinkReference.Equivalence.room; omega
  refine ⟨2^22,Nat.le_refl _,fun p mp => ?_,?_,fun _ no => nomatch no⟩
  · rw [at_part knows scanned every mp]
    obtain ⟨n,low,rfl,at_,_⟩ := where_ knows scanned every p mp
    have size := (facts n low).2.2.2.1
    have each : ∀ n (low : n < 6), shapes[n].size ≤ 8 ∧ 2^22 ≤ spots_[n]'low ∧ spots_[n]'low ≤ 4202512 := by decide
    have each := each n low
    rw [at_]; omega
  · rw [headers_]
    intro h mh _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mh
    rcases mh with rfl | rfl <;> dsimp only <;> omega

/-- **Everything that stage 85 promises about addresses.** -/
theorem addressed : Addressed demand [first,second] match_ sections addresses t (plan t) := by
  obtain ⟨cut,parts,both⟩ := cut_ knows scanned every
  obtain ⟨none_,tls,whole⟩ := still_ knows
  have where_ := where_ knows scanned every
  have value_ := value_ knows scanned every
  have k3 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) {n : Nat} (low : n < 6) : P ([0,1,2,0,1,2][n]'low) := by
    interval_cases n <;> assumption
  -- What an output section needs, for each of them.
  have on {P : bald_layout_merge_types.OutputSection → Prop} (h0 : P outputs_[0]) (h1 : P outputs_[1]) (h2 : P outputs_[2]) :
      ∀ (k : Nat) o, addresses.outputs[k]? = some o → P o := each_output (P := fun _ => P) h0 h1 h2
  have code : (⟨⟨1,4096,4198400,2,2⟩,5,4096,4198400⟩ : LinkReference.Program) ∈ addresses.loads := by rw [headers_]; simp
  have data_ : (⟨⟨1,8192,4202496,2,24⟩,6,4096,4202496⟩ : LinkReference.Program) ∈ addresses.loads := by rw [headers_]; simp
  have loads {P : LinkReference.Program → Prop} (h0 : P ⟨⟨1,4096,4198400,2,2⟩,5,4096,4198400⟩) (h1 : P ⟨⟨1,8192,4202496,2,24⟩,6,4096,4202496⟩) :
      ∀ h ∈ addresses.loads, P h := by
    rw [headers_]; intro h mh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mh
    rcases mh with rfl | rfl <;> assumption
  have zone (k i : Nat) (z : Zone addresses k i) : k = 0 ∧ 4096 ≤ i ∧ i < 4098 ∨ k = 1 ∧ 8192 ≤ i ∧ i < 8194 := by
    obtain ⟨o,at_,kind,_,lo,hi⟩ := z
    revert kind lo hi
    exact each_output (P := fun k o => o.sh_type.val ≠ 8 → o.offset.val ≤ i → i < o.offset.val + o.size.val → k = 0 ∧ 4096 ≤ i ∧ i < 4098 ∨ k = 1 ∧ 8192 ≤ i ∧ i < 8194)
      (fun _ lo hi => .inl ⟨rfl,lo,hi⟩) (fun _ lo hi => .inr ⟨rfl,lo,hi⟩) (fun no _ _ => absurd rfl no) k o at_
  exact {
    same := ⟨rfl,fun k o o' h h' => by
      match k with
      | 0 => cases h; cases h'; exact ⟨rfl,rfl,Nat.le_refl _,Nat.dvd_refl _⟩
      | 1 => cases h; cases h'; exact ⟨rfl,rfl,Nat.le_refl _,Nat.dvd_refl _⟩
      | 2 => cases h; cases h'; exact ⟨rfl,rfl,Nat.le_refl _,Nat.dvd_refl _⟩
      | k + 3 => cases h⟩
    aligned := fun p _ o at_ => on (P := fun o => o.addr.val % max 1 o.align.val = 0 ∧ o.addr.val + o.size.val < 2^47)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) _ o at_
    carried := fun p _ _ o at_ => Exists.imp (fun _ h => ⟨mem_roles h.1,h.2⟩) <| on (P := fun o => ∃ h ∈ addresses.loads, Carries o h)
      ⟨_,code,by decide +kernel,by decide +kernel,fun _ => by decide +kernel,fun h => absurd h (by decide +kernel)⟩
      ⟨_,data_,by decide +kernel,by decide +kernel,fun _ => by decide +kernel,fun h => absurd h (by decide +kernel)⟩
      ⟨_,data_,by decide +kernel,by decide +kernel,fun h => absurd rfl h,fun _ => by decide +kernel⟩ _ o at_
    apart := fun p _ q _ ne o o' h h' => by
      have all_ : ∀ k k' : Nat, k ≠ k' → ∀ o o', addresses.outputs[k]? = some o → addresses.outputs[k']? = some o' →
          o.addr.val + o.size.val ≤ o'.addr.val ∨ o'.addr.val + o'.size.val ≤ o.addr.val := fun k k' ne o o' h h' => by
        match k, k' with
        | 0, 0 => exact absurd rfl ne
        | 1, 1 => exact absurd rfl ne
        | 2, 2 => exact absurd rfl ne
        | 0, 1 => cases h; cases h'; decide +kernel
        | 0, 2 => cases h; cases h'; decide +kernel
        | 1, 0 => cases h; cases h'; decide +kernel
        | 1, 2 => cases h; cases h'; decide +kernel
        | 2, 0 => cases h; cases h'; decide +kernel
        | 2, 1 => cases h; cases h'; decide +kernel
        | k + 3, _ => cases h
        | 0, k + 3 => cases h'
        | 1, k + 3 => cases h'
        | 2, k + 3 => cases h'
      exact all_ _ _ ne o o' h h'
    files := fun k i z => by
      have h := zone k i z
      refine ⟨by show 176 ≤ i; omega,by show i < 8194; omega,fun n ne z' => ?_⟩
      have h' := zone n i z'
      omega
    segments := loads ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl⟩ ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl⟩
    extent := loads (by decide) (by decide)
    framed := fun _ no => nomatch no
    thread := fun _ no => nomatch no
    order := by rw [headers_]; decide +kernel
    placed := placed_ knows
    ordinary := fun _ => rfl
    template := fun _ h => by rw [none_] at h; cases h
    linked := by
      rw [cut]
      intro p mp o mo
      have h := plain p (inside knows mp)
      simp only [simple,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
      rw [h.2] at mo; cases mo
    values := fun f k v use c means n is => values_ knows scanned every use means is
    missing := fun f k v use global_ _ no => by
      obtain ⟨w0,w1,w2⟩ := names
      rw [(program knows.selects).2.2] at no
      rcases uses use global_ with ⟨_,_,named⟩ | ⟨_,_,named⟩ | ⟨_,_,named⟩ <;> rw [named] at no
      · obtain ⟨d,found,_⟩ := winner w0; cases found.symm.trans no
      · obtain ⟨d,found,_⟩ := winner w1; cases found.symm.trans no
      · obtain ⟨d,found,_⟩ := winner w2; cases found.symm.trans no
    entry := by rw [cut]; exact entry_ knows scanned every
    compact := compact_ knows scanned every _ }

end

/-! ## The stages -/

theorem hidden_same (reg arc : List ByteArray) (o : LinkOptions) (hidden mode) : decodeWith reg arc {o with hidden} mode = decodeWith reg arc o mode := rfl

theorem one_reading {opt i ps} (offers : Offers demand binding.Own opt) (read : Decoded demand opt i ps) : i = decoded.1 ∧ ps = decoded.2.1 := by
  obtain ⟨hidden,rfl⟩ := offers_ offers
  obtain ⟨ms,a,members,read⟩ := read
  cases members
  have same := Except.ok.inj (decodes.symm.trans ((hidden_same ..).symm.trans read))
  exact ⟨(congrArg Prod.fst same).symm,(congrArg (·.2.1) same).symm⟩

def origin : bald_input_origin.Origin := ⟨0#u32,0#u32,0#u32⟩

/-- Stages that give these results for this link. -/
def stages : Stages Unit where
  look := ⟨fun _ => 0,fun _ => 0⟩
  arguments _ _ := some (settings,SharedCommand.files_)
  extract _ _ _ := some [(first,origin),(second,origin)]
  parse b := if b.1.size = 568 then some one else some two
  bind _ _ := some binding
  live _ _ _ := some fun _ _ => true
  scan _ := some 0
  unwind _ := some []
  arrange _ _ _ := some sections
  assign _ _ := some addresses
  extent _ _ _ := none
  apply _ _ _ _ := none
  rewrite _ _ _ _ := none
  headers _ _ _ _ := none
  identify _ _ := none

def program_ : Program Unit := ⟨settings,files,binding,fun _ _ => true⟩

theorem understood : Understood stages LinkShared.Run.files LinkShared.Run.args demand SharedCommand.files_ [first,second] match_ program_ where
  asks := LinkShared.Run.asks
  readable := ⟨_,_,[],_,rfl,decodes⟩
  ran := by
    have parsed : ([(first,origin),(second,origin)].mapM stages.parse) = some [one,two] := by simp [stages,sizes]
    unfold Stages.inputs
    show (do let us ← [(first,origin),(second,origin)].mapM stages.parse; some (⟨settings,us,binding,fun _ _ => true⟩ : Program Unit)) = _
    rw [parsed]; rfl
  arguments := SharedCommand.arguments
  extracted i ps read := by obtain ⟨rfl,rfl⟩ := one_reading .plain read; exact same_files
  read := both_read
  bound opt i ps offers read := by
    obtain ⟨rfl,rfl⟩ := one_reading offers read
    refine ⟨same_files,bound.names,fun _ g mem weak => ?_,bound.own,bound.groups⟩
    simp only [program_,binding,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rcases weak with h | h <;> cases h
  owns c _ _ found := fun a mem => by
    have same := Named.Choice.definitions c demand.request
    rw [(choiceless found).1.2.2] at same
    rw [show c.added = [] by simpa using same] at mem
    cases mem
  live opt i ps offers read := ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl,fun gc => nomatch gc⟩

/-- **The assumptions of stages 87 to 89 hold together for this link**: the reference and Bald's stages agree about the command, the objects, the names,
the sections and the addresses. -/
theorem placed_at {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
    (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts) : Placed stages LinkShared.Run.files LinkShared.Run.args demand SharedCommand.files_ [first,second] match_ program_ [] sections addresses t (plan t) := by
  exact ⟨understood,by
    obtain ⟨b,ran_⟩ := LinkShared.Run.linked
    unfold Linked LinkReference.Equivalence.freestanding
    rw [ran_]; rfl,⟨0,rfl,rfl,rfl,rfl⟩,⟨knows,scanned,arranged knows scanned every,merged knows scanned every⟩,addressed knows scanned every⟩

theorem placed : ∃ t, Placed stages LinkShared.Run.files LinkShared.Run.args demand SharedCommand.files_ [first,second] match_ program_ [] sections addresses t (plan t) := by
  obtain ⟨t,knows,scanned,every⟩ := known
  exact ⟨t,placed_at knows scanned every⟩

#print axioms merged
#print axioms arranged
#print axioms addressed
#print axioms understood
#print axioms placed
end
end PlacedWitness
