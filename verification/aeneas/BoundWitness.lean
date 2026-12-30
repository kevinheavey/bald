import ArrangeWitness
import ArrangeArrays
import LinkBound

/-! The object of `LinkBound`, for which the linker defines `__init_array_start`: between the two names of its section `.init_array`, Bald's binners have exactly the inputs that the
reference means. The output has two sections, `.text` and `.init_array`. -/
open Aeneas Aeneas.Std Result
namespace BoundWitness
open LinkObjects LinkReference LinkPlan BaldStage
open LinkShared (Shape shape simple header described)
open ArrangeWitness (letters text output binned row titled header_row Has)
open LinkResolve hiding Common Demand
open bald_output_apply_types
open BinDelivers hiding Part
open StoreInput StoreLink StoreGnu
set_option maxRecDepth 100000

def array : Slice Std.U8 := letters ".init_array"

/-- The two inputs with their output sections and offsets. -/
def all : List StoreInput.Place := [(⟨text,6#u64,6#u64,1#u32,1#u32,0#u64,1#u64,11#u64,(0,1),0,by decide,rfl⟩,0,0),(⟨array,3#u64,3#u64,14#u32,14#u32,0#u64,8#u64,8#u64,(0,2),3,by decide,rfl⟩,1,0)]
def last : bald_layout_bin_serial.bald_layout_script_types.OutSecs :=
  ⟨false,.from [binned text 6#u64 1#u32 11#u64,{binned array 3#u64 14#u32 8#u64 with align := 8#u64}] (by simp; scalar_tac),[],⟨[]⟩⟩

theorem laid : Laid gnu last all := by
  refine laid_of_holds ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · intro k s at_
    match k with
    | 0 => cases at_; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | 1 => cases at_; refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | k + 2 => simp [last] at at_

def sections : Sections where
  outputs := [output text 6#u64 1#u32 1#u64 11#u64,output array 3#u64 14#u32 8#u64 8#u64]
  placements := fun file sec => match file,sec with
    | 0,1 => some (row 4294967295#u32 0#u64) | 0,2 => some (row 4294967294#u32 0#u64)
    | _,_ => none
  merges := []
  pools := fun _ => []
  commons := []
  frames := []
  note := none
  metadata := []

def match_ : Match := ⟨[0],none,fun _ s => s,fun _ s => s⟩
def binding : Binding Unit := ⟨[],[],fun _ _ => false⟩
def out (id : Nat) : Nat := if id = 1 then 0 else 1
def tail (_ : Nat) : List Tail := []
def mine (k : Nat) : List StoreInput.Place := all.filter (·.2.1 == k)
def spot (p : Part) : Nat × Nat := (p.block.id / LinkIndex.stride,p.block.id % LinkIndex.stride)

/-- The program that the reference selects has these two parts. -/
structure Shown (t : Target) (code data : Part) : Prop where
  parts : t.job.parts = [code,data]
  tls : t.tls = []
  first : Has code ⟨1,LinkReserved.ascii ".text",6,11,1,false,some 0⟩
  second : Has data ⟨2,LinkReserved.ascii ".init_array",3,8,8,false,some 0⟩
  notes : code.note = false ∧ data.note = false

def meant (code data : Part) (a : StoreInput.Place) : Part := if a.2.1 = 0 then code else data

theorem both {P : StoreInput.Place → Prop} (one : P all[0]) (two : P all[1]) : ∀ x ∈ all, P x := by
  intro x m
  have m : x ∈ [all[0],all[1]] := m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> assumption

theorem in_all {k : Nat} {a : StoreInput.Place} (ma : a ∈ mine k) : a ∈ all ∧ a.2.1 = k := by
  obtain ⟨ma,eq⟩ := List.mem_filter.mp ma
  exact ⟨ma,beq_iff_eq.mp eq⟩

theorem all_loaded : ∀ a ∈ all, Loaded a := both rfl rfl

theorem unmerged {file sec pl n} (h : sections.placements file sec = some pl) : pl.checked_merge_map ≠ .ok (some n) := by
  have : pl.out_sec ≠ bald_output_apply_types.bald_layout_placement.PlacementTarget.MERGE := by
    simp only [sections] at h
    split at h <;> cases h <;> decide +kernel
  unfold bald_output_apply_types.bald_layout_placement.Placement.checked_merge_map
  simp [this]

section
variable {t : Target} {code data : Part} (S : Shown t code data)
include S

omit S in
theorem copied {p : Part} (mp : p ∈ t.job.parts ++ t.tls) : Copied sections match_ t p := ⟨mp,fun _ _ _ _ _ at_ h => absurd h (unmerged at_)⟩

theorem either {p : Part} (mp : p ∈ t.job.parts ++ t.tls) : p = code ∨ p = data := by
  rw [S.parts,S.tls] at mp; simpa using mp

theorem outs : out code.block.id = 0 ∧ out data.block.id = 1 := by rw [S.first.1,S.second.1]; decide

theorem homes : ∀ a ∈ all, out (meant code data a).block.id = a.2.1 := both (outs S).1 (outs S).2

/-- The binners store both parts. -/
theorem stored {p : Part} (mp : p ∈ t.job.parts ++ t.tls) : ∃ a ∈ all, Loaded a ∧ meant code data a = p := by
  rcases either S mp with rfl | rfl
  · exact ⟨all[0],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩
  · exact ⟨all[1],List.getElem_mem _,all_loaded _ (List.getElem_mem _),rfl⟩

omit S in
theorem cargo_ {p : Part} {s : Shape} (h : Has p s) : BaldStage.cargo p = (.input s.id,⟨max 1 s.align,s.size⟩) := by
  obtain ⟨a,_,_,b,c,_⟩ := h
  unfold BaldStage.cargo; rw [a,b,c]

theorem held_ : pieces (meant code data) (mine 0) (tail 0) = [(.input 1,⟨1,11⟩)] ∧ pieces (meant code data) (mine 1) (tail 1) = [(.input 2,⟨8,8⟩)] ∧
    ∀ k, pieces (meant code data) (mine (k+2)) (tail (k+2)) = [] := by
  refine ⟨?_,?_,fun k => ?_⟩
  · show [BaldStage.cargo code] = _
    rw [cargo_ S.first]; rfl
  · show [BaldStage.cargo data] = _
    rw [cargo_ S.second]; rfl
  · simp [pieces,mine,all,tail]

theorem means : ∀ a ∈ all, Loaded a → BinRows.Means a.1 (meant code data a) := by
  have one : OutputNames.bytes text = LinkReserved.ascii ".text" ∧ OutputNames.bytes array = LinkReserved.ascii ".init_array" ∧
      Named.outputName (OutputNames.bytes text) = OutputNames.bytes text ∧ Named.outputName (OutputNames.bytes array) = OutputNames.bytes array := by decide +kernel
  obtain ⟨a,b,c,d⟩ := one
  refine both (fun _ => ?_) fun _ => ?_
  · obtain ⟨_,n,f,z,al,e,_⟩ := S.first
    exact ⟨by rw [show meant code data all[0] = code from rfl,n]; exact a ▸ titled text c,rfl,f.symm,by rw [show meant code data all[0] = code from rfl,f]; decide,
      by rw [show meant code data all[0] = code from rfl,e]; decide,by rw [show meant code data all[0] = code from rfl,S.notes.1]; decide,
      by rw [show meant code data all[0] = code from rfl,al]; rfl,z.symm⟩
  · obtain ⟨_,n,f,z,al,e,_⟩ := S.second
    exact ⟨by rw [show meant code data all[1] = data from rfl,n]; exact b ▸ titled array d,rfl,f.symm,by rw [show meant code data all[1] = data from rfl,f]; decide,
      by rw [show meant code data all[1] = data from rfl,e]; decide,by rw [show meant code data all[1] = data from rfl,S.notes.2]; decide,
      by rw [show meant code data all[1] = data from rfl,al]; rfl,z.symm⟩

theorem uncommon {p : Part} (mp : p ∈ t.job.parts ++ t.tls) : ¬BinDelivers.Common p := by
  unfold BinDelivers.Common
  rcases either S mp with rfl | rfl
  · rw [S.first.2.2.2.2.2.2]; simp
  · rw [S.second.2.2.2.2.2.2]; simp

theorem kept (d : BaldStage.Demand) : Kept d [] sections match_ binding t out last all (meant code data) mine tail where
  laid := laid
  means := means S
  level := fun a ma c mc _ _ => all_loaded c mc
  numbers := fun a ma c mc _ _ => by rw [homes S a ma,homes S c mc]
  whole_ := fun p c => .inl (stored S c.1)
  made := fun a ma la => by
    have here : ∃ o, sections.outputs[a.2.1]? = some o ∧ ∃ s, last.secs.val[a.2.1]? = some s ∧ max 1 s.align.val ∣ max 1 o.align.val ∧ (o.sh_type.val = 8 ↔ s.sh_type.val = 8) ∧ o.flags = s.flags := by
      revert a
      exact both (fun _ => ⟨_,rfl,_,rfl,by decide +kernel,by decide +kernel,rfl⟩) fun _ => ⟨_,rfl,_,rfl,by decide +kernel,by decide +kernel,rfl⟩
    obtain ⟨o,here,s,there,align,kind,flags⟩ := here
    have none_ {i : Nat} (h : s.flags.val.testBit i = true ∨ ∃ q ∈ t.job.parts, (∀ a ∈ all, Loaded a → meant code data a ≠ q) ∧
        (∃ c ∈ all, Loaded c ∧ c.2.1 = a.2.1 ∧ out (meant code data c).block.id = out q.block.id) ∧ q.flags.testBit i = true) : o.flags.val.testBit i = true := by
      rcases h with yes | ⟨q,mq,no,_⟩
      · exact flags ▸ yes
      · obtain ⟨a,ma,la,eq⟩ := stored S (List.mem_append_left _ mq)
        exact absurd eq (no a ma la)
    refine ⟨o,by rw [homes S a ma]; exact here,by rw [homes S a ma]; exact .refl _,⟨s,there,align,kind,fun i _ => ⟨fun yes => .inl (flags ▸ yes),none_⟩⟩,fun s' there' i _ => ?_⟩
    obtain rfl := Option.some.inj (there.symm.trans there')
    exact ⟨fun yes => .inl (flags ▸ yes),none_⟩
  members := fun k a ma => by
    obtain ⟨mem,eq⟩ := in_all ma; subst eq
    exact ⟨mem,all_loaded a mem,homes S a mem⟩
  room := fun k o at_ => by
    obtain ⟨h0,h1,_⟩ := held_ S
    match k with
    | 0 => cases at_; rw [h0]; exact ⟨by decide +kernel,fun x mx => nomatch mx⟩
    | 1 => cases at_; rw [h1]; exact ⟨by decide +kernel,fun x mx => nomatch mx⟩
    | k + 2 => simp [sections] at at_
  tails := fun k x mx => nomatch mx
  once := fun k => by
    obtain ⟨h0,h1,h2⟩ := held_ S
    match k with
    | 0 => rw [h0]; simp
    | 1 => rw [h1]; simp
    | k + 2 => rw [h2]; exact .nil
  added := fun p c no => by
    obtain ⟨a,ma,la,eq⟩ := stored S c.1
    exact absurd eq (no a ma la)
  small := fun p mp c => absurd c (uncommon S (List.mem_append_left _ mp))
  commons := fun p mp c => absurd c (uncommon S (List.mem_append_left _ mp))
  others := fun p mp q mq none_ _ _ => by
    rcases none_ with no | no
    · obtain ⟨a,ma,la,eq⟩ := stored S (List.mem_append_left _ mp); exact absurd eq (no a ma la)
    · obtain ⟨a,ma,la,eq⟩ := stored S (List.mem_append_left _ mq); exact absurd eq (no a ma la)
  near := fun p mp _ gone => by
    obtain ⟨a,ma,la,eq⟩ := stored S (List.mem_append_left _ mp); exact absurd eq (gone a ma la)
  lanes := fun p mp => by rw [S.tls] at mp; cases mp
  pools := fun k r mr => nomatch mr
  generated := fun p _ _ => ⟨by simp [sections],by simp [sections],fun h => nomatch h⟩
  merging := fun k h => absurd rfl h
  notes := fun k mk => nomatch mk
  rooms := .nil
  whole := fun p mp _ => ⟨by
    unfold Lone
    rcases either S (List.mem_append_left _ mp) with rfl | rfl
    · rw [S.first.2.2.1]; decide
    · rw [S.second.2.2.1]; decide,copied (List.mem_append_left _ mp)⟩

/-! ## What the rest of stage 83 has to say -/

theorem spots : spot code = (0,1) ∧ spot data = (0,2) := by unfold spot LinkIndex.stride; rw [S.first.1,S.second.1]; decide

/-- The section of the object behind each part. -/
theorem real : ∃ f, Relr.Elf.Objects.readInfoAs 8 1 LinkBound.object = .ok f ∧
    ∀ a ∈ all, ∃ j, spot (meant code data a) = (0,j) ∧ (meant code data a).block.id = j ∧ j < 2^32 ∧ header LinkBound.object f j =
      some ⟨j,true,(meant code data a).flags,(meant code data a).size,(meant code data a).zeroFill,(meant code data a).name⟩ := by
  obtain ⟨f,read,one,two⟩ := LinkBound.reading
  obtain ⟨i,n,fl,z,_,e,_⟩ := S.first
  obtain ⟨i',n',fl',z',_,e',_⟩ := S.second
  refine ⟨f,read,both ⟨1,(spots S).1,i,by decide,?_⟩ ⟨2,(spots S).2,i',by decide,?_⟩⟩
  · show _ = some (⟨1,true,code.flags,code.size,code.zeroFill,code.name⟩ : LinkShared.Header)
    rw [n,fl,z,e]; exact one
  · show _ = some (⟨2,true,data.flags,data.size,data.zeroFill,data.name⟩ : LinkShared.Header)
    rw [n',fl',z',e']; exact two

/-- **What the binners do with this link.** -/
def ran (files_ : (select t.job.source.input).map (·.fileSlot) = [none,some 0]) : ArrangeClaims.Ran LinkBound.demand [LinkBound.object] [] sections match_ binding t where
  out := out
  last := last
  all := all
  meant := meant code data
  mine := mine
  tail := tail
  spot := spot
  stands := fun a ma _ => by
    obtain ⟨f,read,each⟩ := real S
    obtain ⟨j,at_,id,low,row⟩ := each a ma
    obtain ⟨s,_,ms,_,_,index,lasts,_⟩ := header_row row
    rw [at_]
    exact ⟨id,low,_,f,s,rfl,read,ms,index,lasts⟩
  visited := by
    have h : (all.map fun a => spot (meant code data a)).Pairwise ConstructorOrder.earlier := by
      show [spot code,spot data].Pairwise _
      rw [(spots S).1,(spots S).2]; unfold ConstructorOrder.earlier; decide
    exact (List.pairwise_map.mp h).imp fun h _ _ => h
  described := fun files contents a ma _ => by
    obtain ⟨f,read,each⟩ := real S
    obtain ⟨j,at_,id,low,row⟩ := each a ma
    obtain ⟨s,st,ms,strings,named,index,_,flags,size,zero⟩ := header_row row
    obtain ⟨_,members,rfl⟩ := contents
    cases members
    exact ⟨0,_,f,s,st,by rw [files_]; simp,rfl,read,ms,strings,by rw [index]; exact id,named,flags,size,zero⟩
  own := fun a ma _ r mr eq => by
    have ids : code.block.id ≠ data.block.id := by rw [S.first.1,S.second.1]; decide
    revert eq
    refine both (P := fun a => r.block.id = (meant code data a).block.id → meant code data a = r) (fun eq => ?_) (fun eq => ?_) a ma
    · rcases either S mr with rfl | rfl
      · rfl
      · exact absurd eq.symm ids
    · rcases either S mr with rfl | rfl
      · exact absurd eq ids
      · rfl
  wanted := fun a ma _ => by
    refine both (P := fun a => (meant code data a).flags &&& 0x80000000 = 0 ∧ LinkObjects.isUnwind (meant code data a).name = false ∧ _ = false) ⟨?_,?_,rfl⟩ ⟨?_,?_,rfl⟩ a ma
    · show code.flags &&& _ = 0; rw [S.first.2.2.1]; decide
    · show LinkObjects.isUnwind code.name = false; rw [S.first.2.1]; decide +kernel
    · show data.flags &&& _ = 0; rw [S.second.2.2.1]; decide
    · show LinkObjects.isUnwind data.name = false; rw [S.second.2.1]; decide +kernel
  kept := kept S _
  rows := fun k => .inl ⟨fun a ma => by rw [(in_all ma).2]; rfl,fun a ma => by
    obtain ⟨m,rfl⟩ := in_all ma
    exact both (P := fun a => TableRows.Row sections match_ (meant code data a) a.2.1 a.2.2) ⟨0,1,_,by decide,S.first.1,rfl,rfl,rfl⟩ ⟨0,2,_,by decide,S.second.1,rfl,rfl,rfl⟩ a m⟩
  small := fun p _ => by unfold out; split <;> decide
  blocks := fun k => ⟨[],[],[],rfl,fun e me => by simp at me,fun q n mq => by simp at mq⟩
  zeros := fun p mp _ => copied (List.mem_append_left _ mp)
  held := fun p mp _ => by
    obtain ⟨a,ma,_,rfl⟩ := stored S (List.mem_append_left _ mp)
    exact ⟨a,List.mem_filter.mpr ⟨ma,by rw [homes S a ma]; simp⟩,rfl⟩
  sorted := fun _ p mp _ => by
    rcases either S (List.mem_append_left _ mp) with rfl | rfl
    · rw [(outs S).1]; exact List.pairwise_singleton _ _
    · rw [(outs S).2]; exact List.pairwise_singleton _ _
  unsorted := fun k a ma _ => by rw [(in_all ma).2]; rfl

theorem delivered (files_ : (select t.job.source.input).map (·.fileSlot) = [none,some 0]) :
    Delivered LinkBound.demand [] sections match_ binding t out last all (meant code data) mine tail where
  toKept := kept S _
  spare := fun a ma _ gone => by
    refine absurd ?_ gone
    rw [S.parts]
    exact List.mem_append_left _ (both (P := fun a => meant code data a ∈ [code,data]) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) a ma)
  usual := fun a ma _ o at_ => .inr fun q mq same _ => by
    rw [homes S a ma] at at_ same
    rcases either S (List.mem_append_left _ mq) with rfl | rfl
    · rw [(outs S).1] at same; rw [← same] at at_; cases at_
      unfold partPermissions; rw [S.first.2.2.1]; decide +kernel
    · rw [(outs S).2] at same; rw [← same] at at_; cases at_
      unfold partPermissions; rw [S.second.2.2.1]; decide +kernel
  meets := fun p mp q mq => by
    have names : Named.outputName code.name ≠ Named.outputName data.name := by rw [S.first.2.1,S.second.2.1]; decide +kernel
    have self (p : Part) : Named.together p p = true := by simp [Named.together]
    rcases either S (List.mem_append_left _ mp) with rfl | rfl <;> rcases either S (List.mem_append_left _ mq) with rfl | rfl
    · exact iff_of_true rfl (self _)
    · refine iff_of_false (by rw [(outs S).1,(outs S).2]; decide) (by simp [Named.together,names.symm])
    · refine iff_of_false (by rw [(outs S).1,(outs S).2]; decide) (by simp [Named.together,names])
    · exact iff_of_true rfl (self _)
  alone := fun a _ _ mt => by rw [S.tls] at mt; cases mt
  threads := fun p mp => by rw [S.tls] at mp; cases mp
  lodges := fun p c o at_ => by
    unfold BaldStage.Lodges
    rcases either S c.1 with rfl | rfl
    · rw [(outs S).1] at at_; cases at_; rw [S.first.2.2.1]; decide +kernel
    · rw [(outs S).2] at at_; cases at_; rw [S.second.2.2.1]; decide +kernel
  tables := TableRows.tables (ran S files_).small (fun k => ((ran S files_).rows k).elim (fun h => TableRows.rows_binned (ran S files_).kept h.1 h.2) id) fun _ _ _ _ mq => nomatch mq
  arrays := fun _ p mp some_ q mq same first => by
    have no : LinkArrays.family code.name = none := by rw [S.first.2.1]; decide +kernel
    have p_ : p = data := (either S (List.mem_append_left _ mp)).resolve_left fun h => by rw [h,no] at some_; cases some_
    have q_ : q = data := (either S (List.mem_append_left _ mq)).resolve_left fun h => by rw [← same,h,no] at some_; cases some_
    subst p_; subst q_
    exfalso
    rcases first with h | ⟨_,h,_⟩
    · exact Nat.lt_irrefl _ h
    · simp [Order.before] at h
  routines := fun n mn => by
    have none_ : ∀ p ∈ t.job.parts, (LinkObjects.startup p.name p.flags && p.name == n) = false := fun p mp => by
      have other : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, (LinkReserved.ascii ".text" == n) = false ∧ (LinkReserved.ascii ".init_array" == n) = false := by decide +kernel
      rcases either S (List.mem_append_left _ mp) with rfl | rfl
      · rw [S.first.2.1,(other n mn).1,Bool.and_false]
      · rw [S.second.2.1,(other n mn).2,Bool.and_false]
    have empty_ : t.job.parts.filter (fun p => LinkObjects.startup p.name p.flags && p.name == n) = [] :=
      List.filter_eq_nil_iff.mpr fun p mp h => by rw [none_ p mp] at h; cases h
    exact ⟨[],by rw [empty_]; exact .refl _,.nil,fun x mx => nomatch mx⟩
end

/-! ## The two theorems -/

theorem example_bound : ∃ (j : Job) (t : Target) (x : SectionBounds.Binding) (R : ArrangeClaims.Ran LinkBound.demand [LinkBound.object] [] sections match_ binding t) (p : Part),
    Named.Resolves LinkBound.demand.request LinkBound.choice j ∧ x ∈ LinkBound.choice.bounds ∧ x.edge.name.bytes = LinkReserved.ascii "__init_array_start" ∧ p ∈ j.parts ∧ 0 < p.size ∧
      (R.counted 1).Perm (j.parts.filter fun q => x.edge.ids.contains q.block.id) ∧ (R.counted 1).Perm (Named.leading (j.parts.filter fun q => x.edge.ids.contains q.block.id)) := by
  obtain ⟨j,resolved,reach,files_,sound⟩ := LinkBound.resolves
  simp only [LinkBound.reached,Bool.and_eq_true,beq_iff_eq] at reach
  obtain ⟨⟨covered,shapes⟩,simple_⟩ := reach
  let t : Target := ⟨Named.unframed j,none,fun _ _ => True⟩
  obtain ⟨code,data,parts,one,two⟩ : ∃ code data, (Named.unframed j).parts = [code,data] ∧ shape code = LinkBound.shapes[0] ∧ shape data = LinkBound.shapes[1] := by
    match e : (Named.unframed j).parts with
    | [] => rw [e] at shapes; simp [LinkBound.shapes] at shapes
    | [_] => rw [e] at shapes; simp [LinkBound.shapes] at shapes
    | [a,b] =>
      rw [e] at shapes
      simp only [List.map_cons,List.map_nil,LinkBound.shapes,List.cons.injEq,and_true] at shapes
      exact ⟨a,b,rfl,shapes.1,shapes.2⟩
    | _ :: _ :: _ :: _ => rw [e] at shapes; simp [LinkBound.shapes] at shapes
  have has {p : Part} {s : Shape} (h : shape p = s) : Has p s := by subst h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have quiet (p : Part) (mp : p ∈ (Named.unframed j).parts) : p.note = false := by
    have h := List.all_eq_true.mp simple_ p mp
    simp only [simple,Bool.and_eq_true,Bool.not_eq_true'] at h
    exact h.1.1
  have S : Shown t code data := ⟨parts,rfl,has one,has two,quiet _ (by rw [parts]; simp),quiet _ (by rw [parts]; simp)⟩
  have scanned : Scanned t := ⟨sound,covered,fun _ no => nomatch no⟩
  have D := delivered S files_
  have numbers : ∀ q ∈ t.job.parts, Order.numbered q.name = true := fun q mq => by
    rcases either S (List.mem_append_left _ mq) with rfl | rfl
    · rw [S.first.2.1]; decide +kernel
    · rw [S.second.2.1]; decide +kernel
  have bound : SectionBounds.trial LinkBound.edge ∈ LinkBound.choice.bounds := List.mem_singleton.mpr rfl
  have small : (SectionBounds.trial LinkBound.edge).edge.secName ≠ LinkReserved.ascii "LARGE_COMMON" := by decide +kernel
  have mem : data ∈ t.job.parts := by rw [S.parts]; simp
  have here : (ran S files_).out data.block.id = 1 := (outs S).2
  have whole := (ran S files_).array_inputs scanned D rfl resolved rfl bound (f := .init) (by decide +kernel) numbers mem (by rw [S.second.2.1]; decide +kernel)
  rw [here] at whole
  obtain ⟨-,same⟩ := RowFollows.bound_ids resolved rfl bound small numbers
  have first : (j.parts.filter fun q => (SectionBounds.trial LinkBound.edge).edge.ids.contains q.block.id).head? = some data := by
    rw [← same,parts]
    simp [SectionBounds.trial,LinkBound.edge,S.first.1,S.second.1]
  have leads := (ran S files_).ordinary scanned D rfl resolved rfl bound small numbers first here (fun q mq _ _ => ⟨copied (List.mem_append_left _ mq),fun no => nomatch no⟩)
    (g := ⟨[],[],[],[],BaldStage.seatOf out fun l => pieces (meant code data) (mine l) (tail l)⟩) (fun a ma gone => by
      obtain ⟨m,-⟩ := in_all (show a ∈ mine 1 from ma)
      refine absurd ?_ gone
      rw [S.parts]
      exact both (P := fun a => meant code data a ∈ [code,data]) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) a m) (fun x mx => nomatch mx) (fun _ _ _ => rfl) rfl
  exact ⟨j,t,_,ran S files_,data,resolved,bound,rfl,(List.mem_filter.mp mem).1,by rw [S.second.2.2.2.1]; decide,whole,leads.1⟩


#print axioms laid
#print axioms delivered
#print axioms example_bound
end BoundWitness
