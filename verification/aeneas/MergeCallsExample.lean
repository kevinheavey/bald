import MergeFilesExample
import FinishWitness

/-! The object of MergeStageExample through all three functions to `Merged`. Everything that `merged_of_calls` assumes holds for it, given that the calls return, which
the checker runs. -/
namespace bald_layout_bin_merge_finish.Together
open Aeneas Aeneas.Std Result
open BaldStage LinkObjects LinkReference MergeStageExample
open LinkPlan hiding place
open _root_.bald_layout_bin_merge_dedup (Bytes GoodScan Cut NoCollision before place startOf fragment)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage FragScan MergeInputId)
open _root_.bald_layout_bin_merge_names (Reads Room Header)
open FinishSample (vec slice look_finds)
open Constants (matching binding)
set_option maxRecDepth 4096

local instance : bald_output_apply_types.Foreign Unit := ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

theorem list_vec {α : Type} (l : List α) (h) : (vec l h).val = l := by simp [vec]
theorem list_slice {α : Type} (l : List α) (h) : (slice l h).val = l := by simp [slice]

/-! ## From one translation to the next -/

theorem all_val {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : (all_ f v).val = v.val.map f := by simp [all_]
theorem all_slice_val {α β : Type} (f : α → β) (v : Slice α) : (all_slice f v).val = v.val.map f := by simp [all_slice]

theorem names_same (n : _root_.bald_layout_bin_merge_names.MergeNames) : _root_.bald_layout_bin_merge_names.SameNames n (names_out n) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp [names_out,all_val]⟩

theorem dedup_same {n : Std.Usize} (d : _root_.bald_layout_bin_merge_dedup.PreDedupN n) : SameHanded d (dedup_out d) := by
  refine ⟨rfl,?_,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_⟩ <;> simp [dedup_out,all_val,all_slice_val,Function.comp_def]

/-! ## What the scan made -/

def stage : FragStage := ⟨0#u64,0#u64,1#u32⟩
def shard (_ : FragStage) : Nat := 0
def shape (_ : Nat) : Bool × Nat := (false,1)

theorem two {P : Nat → FragStage → Prop} (zero : P 0 stage) (one : P 1 stage) : ∀ (k : Nat) (f : FragStage), [stage,stage][k]? = some f → P k f
  | 0, _, h => by cases h; exact zero
  | 1, _, h => by cases h; exact one
  | _+2, _, h => by simp at h

theorem stages {f : FragStage} (mf : f ∈ [stage,stage]) : f = stage := by simpa using mf

theorem made (k : Std.U32) : FragScan.new stage.h stage.h2 k stage.len = ok ⟨0#u64,1#u64,k⟩ := by
  unfold FragScan.new _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core.FragScan.identity
  rw [_root_.bald_layout_bin_merge_dedup.order_long]
  simp only [lift,bind_ok]
  refine congrArg (fun i => ok (FragScan.mk 0#u64 i k)) (a₂ := 1#u64) ?_
  decide +kernel

theorem good : GoodScan scan [stage,stage] shard where
  size := rfl
  records := rfl
  small := by decide
  total := by decide
  shards _ _ := Nat.zero_lt_succ _
  entry := two ⟨32#u16,rfl,by decide⟩ ⟨32#u16,rfl,by decide⟩
  long := by simp [scan,list_slice]; decide
  record := two ⟨0#u32,⟨0#u64,1#u64,0#u32⟩,0#u32,rfl,rfl,made _,rfl⟩ ⟨0#u32,⟨0#u64,1#u64,1#u32⟩,1#u32,rfl,rfl,made _,rfl⟩
  ends f mf := by obtain rfl := stages mf; exact ⟨0#u32,2#u32,rfl,rfl,rfl⟩
  runs s lt := by
    change s+1 < 3 at lt
    match s, lt with
    | 0, _ => exact ⟨0#u32,2#u32,rfl,rfl,rfl,by decide⟩
    | 1, _ => exact ⟨2#u32,2#u32,rfl,rfl,rfl,by decide⟩

theorem cut : Cut (σ := Unit) data.val false 1 false [stage,stage] data.val.length := by
  refine ⟨rfl,?_⟩
  exact two ⟨⟨by decide,by decide,rfl,rfl,rfl⟩,slice [42#u8],rfl,rfl,rfl⟩ ⟨⟨by decide,by decide,rfl,rfl,rfl⟩,slice [42#u8],rfl,rfl,rfl⟩

theorem sole {hs : List Header} (long : hs.length = names_in.merge_inputs.val.length) (reads : Reads names_in 0 hs) : hs = [header] := by
  match hs, long with
  | [h], _ =>
    obtain ⟨_,_,ran⟩ := reads 0 h rfl
    have := Result.ok_injective ran
    cases this
    rfl

theorem place_self : place self = 0 := rfl

theorem first {α : Type} {P : Nat → α → Prop} {a : α} (zero : P 0 a) : ∀ (i : Nat) (x : α), [a][i]? = some x → P i x
  | 0, _, h => by cases h; exact zero
  | _+1, _, h => by simp at h

theorem reps : scans.representatives.val = [self] := list_vec [self] (by decide)

theorem scanned_ : Scanned_ (τ := Unit) names_in [header] scans shard 2 shape (fun _ => false) where
  count := rfl
  reps := rfl
  back := by rw [reps]; exact first (Nat.le_refl 0)
  fixed i r r' h h' := by
    rw [reps] at h h'
    have a : r ∈ [self] := List.mem_of_getElem? h
    have b : r' ∈ [self] := List.mem_of_getElem? h'
    rw [List.mem_singleton.mp a,List.mem_singleton.mp b]
  headers h mh := by
    rw [List.mem_singleton.mp mh]
    exact ⟨⟨0,rfl⟩,by decide,by simp only [header,data,list_slice]; decide,rfl⟩
  cut o h mine at_ := by
    rw [reps] at mine
    rw [show o = self from List.mem_singleton.mp (List.mem_of_getElem? mine)] at at_ ⊢
    cases at_
    exact ⟨scan,[stage,stage],2#usize,rfl,good,fun _ _ => Nat.zero_lt_succ _,cut,rfl,rfl⟩
  alike i r h h' hr hi hj := by
    rw [reps] at hr
    rw [show h = header from List.mem_singleton.mp (List.mem_of_getElem? hi),show h' = header from List.mem_singleton.mp (List.mem_of_getElem? hj)]
  hashed _ no := by cases no

/-- Both strings are the same, so no two different ones share a hash. -/
theorem free (owners : List MergeInputId) (names) (one : ∀ b, Used (τ := Unit) names shape (fun _ => false) owners b → b = [42#u8]) : NoCollision (σ := Unit) (Used (τ := Unit) names shape (fun _ => false) owners) :=
  fun _ a b ha hb _ _ _ => (one a ha).trans (one b hb).symm

theorem bind_ok_ {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (do let x ← m; f x) = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  exact PartialLoop.bound h

theorem right_ok {α : Type} {r : core.result.Result α anyhow.Error} {x : α} (h : right r = ok x) : r = .Ok x := by
  cases r with
  | Ok y => exact congrArg _ (Result.ok_injective h)
  | Err e => simp [right] at h

/-! ## The finished layout -/

/-- Each section as `finish_merge_dedup` leaves it, loaded and with contents. -/
def output (t : bald_layout_merge_types.OutputSection) : bald_output_apply_types.bald_layout_merge_types.OutputSection :=
  ⟨t.name,2#u64,1#u32,none,t.align,t.size,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

def sections (merge : bald_layout_placement.merge.MergeRows) (out : bald_layout_script_types.OutSecs) : Sections := { Constants.sections with
  outputs := out.secs.val.map output
  merges := merge.maps.val.map deliveredMap
  pools := fun i => match out.secs.val[i]? with | some t => [(0,t.size.val)] | none => [] }

theorem constant {st : List FragStage} {k : Nat} {f : FragStage} (one : f.len.val = 1) (inside : startOf st k + f.len.val ≤ data.val.length) : fragment data st k f = [42#u8] := by
  have is : data.val = [42#u8,42#u8] := list_slice [42#u8,42#u8] (by decide)
  unfold fragment
  rw [is,one] at inside ⊢
  have : startOf st k + 1 ≤ 2 := inside
  have : startOf st k = 0 ∨ startOf st k = 1 := by omega
  rcases this with eq | eq <;> rw [eq] <;> rfl

theorem output_flags (t) : (output t).flags.val = 2 := rfl
theorem output_type (t) : (output t).sh_type.val = 1 := rfl

/-! ## What holds after both routes -/

/-- The link of the reference, as in `Constants.ordinary_merged`, and what the calls of `finish_merge_dedup` need and leave. -/
structure Rest (SHARDS : Std.Usize) {n : Std.Usize} (pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n) (merge : bald_layout_placement.merge.MergeRows)
    (out : bald_layout_script_types.OutSecs) (t : Target) : Prop where
  sel : Selects demand t
  scanned : Scanned t
  tidy : ¬Strays (sections merge out) matching t
  accepted : AcceptedInputs context.merge_inputs.val matching t (fun _ => 18)
  mixes : Mixes t []
  fine : Aligned before.secs.val
  small : ∀ x ∈ before.secs.val, x.size.val ≤ 1
  ready : Routes SHARDS pd context.merge_inputs.val.length → Ready SHARDS .alone pd context places
  laid : ∀ osec (regions : Nat → Array Region SHARDS) (bases : Nat → Array Std.U64 SHARDS) (first size : Nat → Nat), Whole pd before.secs.val out.secs.val merge.maps.val osec regions bases first size →
    (∀ (i : Nat) (o : bald_layout_merge_types.OutputSectionId) (x : bald_layout_merge_types.OutputSection), osec[i]? = some o → out.secs.val[o.val]? = some x → ∃ q, (sections merge out).outputs[o.val]? = some q ∧ x.size.val ≤ q.size.val ∧
      q.align.val = x.align.val ∧ q.sh_type.val ≠ 8 ∧ (x.flags.val.testBit 1 = true → q.flags.val.testBit 1 = true) ∧ LinkObjects.isTls q.flags.val = false) ∧
    ∀ i o, osec[i]? = some o → ∃ r ∈ (sections merge out).pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2
  once : ∀ (j j' : Nat) (x x' : bald_input_types.InputSectionId), context.merge_inputs.val[j]? = some x → context.merge_inputs.val[j']? = some x' → x.file.val < matching.slots.length → x'.file.val < matching.slots.length →
    matching.section x.file.val x.section.val = matching.section x'.file.val x'.section.val → j = j'
  parts : ∀ (j : Nat) (x : bald_input_types.InputSectionId), context.merge_inputs.val[j]? = some x → x.file.val < matching.slots.length → ∀ p ∈ t.job.parts, p.block.id = matching.section x.file.val x.section.val →
    PartAt [self] [header] shape j p ∧ ∀ (a : bald_layout_merge_types.FragMap) q, merge.maps.val[j]? = some a → (sections merge out).outputs[a.1.val]? = some q → Shown t.job.parts p q.flags.val

theorem inputs_ : context.merge_inputs.val = [Constants.input] := list_vec [Constants.input] (by decide)
theorem places_ : places.val = Constants.places := by simp only [places,list_slice]; rfl

/-- The header is that of the section in the file. -/
theorem from_file : FromFiles [Files.object] [MergeStageExample.object] context.merge_inputs.val [header] [self] shape := by
  obtain ⟨f,s,got,is,merges,bytes⟩ := Files.is_section
  rw [inputs_]
  refine ⟨by simp,?_,?_⟩
  · intro j x H hx hH
    match j, hx, hH with
    | 0, hx, hH =>
      cases hx
      cases hH
      exact ⟨f,s,Files.object,Files.constants,got,is,rfl,merges,by rw [bytes]; exact list_slice [42#u8,42#u8] (by decide),rfl,rfl,rfl⟩
  · intro j r H hr hH
    match j, hr, hH with
    | 0, hr, hH => cases hr; cases hH; exact ⟨header,rfl,rfl,rfl,rfl⟩

theorem rest (SHARDS : Std.Usize) {n : Std.Usize} (wide : n.val = SHARDS.val + 1) (pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n) (merge out) : ∃ t, Rest SHARDS pd merge out t := by
  obtain ⟨j,read_,resolves,sound,check,read,ran,files,usual⟩ := MergeStageExample.ordinary_read
  let t : Target := ⟨Named.unframed j,none,fun l ps => Named.Placed {} j l ps ∧ ∀ p ∈ j.parts, p.block.unwind = true → ∀ y ∈ l, y.id ≠ p.block.id⟩
  simp only [MergeStageExample.checked,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,beq_iff_eq] at check
  obtain ⟨⟨cover,_⟩,all_⟩ := check
  have shaped (p : Part) (mp : p ∈ t.job.parts) (id : p.block.id = 3) : matchesPart p = true := by
    simpa [id] using (all_ p mp).2
  have sees : Sees SharedObjects.settings demand [MergeStageExample.object] matching t := Files.seen read ran files
  refine ⟨t,.ordinary rfl resolves,⟨sound,cover,fun _ no => nomatch no⟩,?_,?_,(fun _ _ no => nomatch no),?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨p,mp,a,ma,_,found,_⟩
    have mp : p ∈ t.job.parts := by simpa [t,Target.tls] using mp
    have none_ := (all_ p mp).1 a ma
    rw [Option.isNone_iff_eq_none.mp none_] at found
    cases found
  · rw [inputs_]
    refine ⟨fun _ _ => ⟨1,[42,42],by decide,by decide,by decide,by decide,fun no => absurd rfl no⟩,?_⟩
    intro x mx _ p mp id
    cases List.mem_singleton.mp mx
    have h := shaped p (by simpa [t,Target.tls] using mp) id
    simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1.1.1.1
  · intro x mx
    rw [show before.secs.val = [FinishSample.section_ FinishSample.r 1#u64 6#u64] from list_vec [_] (by decide)] at mx
    rw [List.mem_singleton.mp mx]; exact ⟨0,rfl⟩
  · intro x mx
    rw [show before.secs.val = [FinishSample.section_ FinishSample.r 1#u64 6#u64] from list_vec [_] (by decide)] at mx
    rw [List.mem_singleton.mp mx]; decide
  · intro routes
    refine ⟨wide,.ret (fun _ no => (by cases no)),fun _ _ => ⟨_,rfl⟩,⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ _ => ⟨_,rfl⟩,routes,?_,?_⟩
    · rw [inputs_,places_]; exact Constants.delivery.listed
    · intro file mf p mp
      rw [places_] at mf
      rw [List.mem_singleton.mp mf] at mp
      simp only [list_slice,List.mem_cons,List.not_mem_nil,or_false] at mp
      rcases mp with rfl | rfl | rfl | rfl <;> decide
  · intro osec regions bases first size whole
    refine ⟨fun i o x io hx => ⟨output x,by simp [sections,hx],Nat.le_refl _,rfl,by rw [output_type]; decide,fun _ => by rw [output_flags]; rfl,by rw [output_flags]; rfl⟩,fun i o io => ?_⟩
    have lt : i < pd.names.val.length := by rw [← whole.count]; exact (List.getElem?_eq_some_iff.mp io).1
    obtain ⟨o',x,_,_,h1,h2,_,_,_,_,_,h3⟩ := whole.found i _ (List.getElem?_eq_getElem lt)
    rw [io] at h1
    cases h1
    exact ⟨(0,x.size.val),by simp [sections,h2],Nat.zero_le _,by simpa using h3⟩
  · intro j j' x x' h h' _ _ eq
    exact once_of_files sees from_file (by rw [inputs_]; rfl) h h' eq
  · intro i x hx _ p mp id
    have known : PartAt [self] [header] shape i p := by
      have same : p ∈ read_.2.1 := Files.kept ran p mp
      refine parts_of_files sees Files.reading from_file (by rw [inputs_]; rfl) rfl hx mp id ⟨(usual p same).1,(usual p same).2,.inr ⟨0,?_⟩⟩
      rw [inputs_] at hx
      match i, hx with
      | 0, hx =>
      cases hx
      have h := shaped p mp id
      simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1.1.1.2
    refine ⟨known,fun a q ha hq => .inl ?_⟩
    rw [inputs_] at hx
    match i, hx with
    | 0, hx =>
    cases hx
    have h := shaped p mp id
    simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at h
    simp only [sections,List.getElem?_map,Option.map_eq_some_iff] at hq
    obtain ⟨_,_,rfl⟩ := hq
    unfold partPermissions
    rw [h.1.1.1.1.1,output_flags]
    rfl

/-! ## `merge_names` -/

theorem headers : ∀ hs, hs.length = names_in.merge_inputs.val.length → Reads names_in 0 hs → hs = [header] := fun _ => sole

/-- `n` is the number of constants that `merge_names` is told of. -/
theorem room (n : Std.Usize) (_ : n.val < 2^20) : Room { names_in with fragments := slice [n] (by rw [List.length_singleton]; scalar_tac) } 0 1 := by
  intro hs few reads
  match hs, few with
  | [], _ => exact ⟨Nat.zero_le _,Nat.zero_lt_succ _⟩
  | [h], _ =>
    obtain rfl : h = header := by have := sole (hs := [h]) rfl reads; simpa using this
    have : n.val ≤ Std.Usize.max := by scalar_tac
    exact ⟨this,show 2 < 2^64 by decide⟩

/-- Every constant of the link is 42. -/
theorem fortytwo {n1 : _root_.bald_layout_bin_merge_names.MergeNames} (bytes : n1.merge_data.val = [data]) {hash2 : Nat → Bool} {owners : List MergeInputId} :
    ∀ b, Used (τ := Unit) (names_out n1) shape hash2 owners b → b = [42#u8] := by
  rintro b ⟨id,_,st,k,f,c,hf,rfl⟩
  obtain ⟨⟨some_,inside,_,_,one⟩,_⟩ := c.pieces k f hf
  have one : f.len.val = 1 := one
  unfold _root_.bald_layout_bin_merge_dedup.bytesIn at inside ⊢
  rw [_root_.bald_layout_bin_merge_dedup.read_vec,show (names_out n1).merge_data.val = [data] from bytes] at inside ⊢
  generalize place id = n at inside ⊢
  match n, inside with
  | 0, inside => exact constant one inside
  | _+1, inside =>
    have : startOf st k + f.len.val ≤ 0 := inside
    omega

/-- **From the bytes of the object to `Merged`.** The three functions run on its merge input, and what they return places the entries of the reference. -/
theorem merged {merge out} (run : calls = ok (merge,out)) : ∃ t g, Selects demand t ∧ Scanned t ∧ Merged (sections merge out) matching binding t g ∧
    Seated (sections merge out) matching t g := by
  unfold calls at run
  obtain ⟨n0,run1,run⟩ := bind_ok_ run
  obtain ⟨n1,ok1,run⟩ := bind_ok_ run
  obtain ⟨d0,run2,run⟩ := bind_ok_ run
  obtain ⟨d1,ok2,run⟩ := bind_ok_ run
  obtain ⟨_,ok4,run⟩ := bind_ok_ run
  obtain ⟨⟨r,x,y,out'⟩,run3,run⟩ := bind_ok_ run
  obtain ⟨⟨merge',many,plan⟩,ok3,run⟩ := bind_ok_ run
  cases Result.ok_injective run
  obtain rfl := right_ok ok1
  obtain rfl := right_ok ok2
  obtain rfl := right_ok ok3
  clear run ok1 ok2 ok3
  clear * - run1 run2 ok4 run3
  have finished : d1.deferred.val.all (!·) = true ∧ d1.frag_tables.val.length ≤ d1.deferred.val.length := by
    unfold massert at ok4
    split at ok4
    · assumption
    · simp at ok4
  obtain ⟨t,h⟩ := rest 2#usize rfl (dedup_out d1) merge' out'
  have room : Room names_in 0 names_in.merge_inputs.val.length := room 2#usize (by decide)
  refine Exists.elim (merged_of_calls (τ := Unit) (d := demand) (T := fun _ => True) (most := 1) (g := shard) (shape := shape) (hash2 := fun _ => false) h.sel h.scanned h.tidy
    (inp := names_in) run1 (by decide) room (by decide) (names_same _) run2 (fun hs long reads => by rw [headers hs long reads]; exact scanned_) (fun starts _ => free _ _ (fortytwo ?_))
    (dedup_same _) context (placements := places) look_finds look_finds (fun _ _ => .ret rfl)
    (fun x mx => by have := List.all_eq_true.mp finished.1 x mx; simpa using this) finished.2 trivial (by decide) h.fine h.small (by decide) (by rw [inputs_]; rfl) h.ready run3
    (by rw [inputs_,places_]; exact ⟨Constants.delivery.members,Constants.delivery.saved⟩) rfl h.accepted h.laid h.once
    (fun hs long reads => by rw [headers hs long reads,reps]; exact h.parts) binding h.mixes [] (fun _ => (1,0))) fun g ⟨_,_,merged,seated⟩ => ⟨t,g,h.sel,h.scanned,merged,seated⟩
  obtain ⟨hs,rows,named⟩ := _root_.bald_layout_bin_merge_names.names_read .alone names_in.storage names_in.files names_in.merge_inputs names_in.naming names_in.representatives names_in.fragments (by decide) room _ run1 _ rfl
  rw [named.merge_data,headers hs named.size named.reads]; rfl

#print axioms merged
end bald_layout_bin_merge_finish.Together
