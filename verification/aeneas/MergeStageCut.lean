import BaldStageTables
import MergeStageFinish
import FinishSample
import MergeStageExample
import MergeStage
import BaldStageBytes

/-! From the scan of a section of Bald's file to the reference's part. Bald may only divide
sections that the reference would divide, too. -/
namespace BaldStage
set_option linter.unusedSimpArgs false
open LinkObjects LinkPlan LinkReference LinkResolve
open Relr.Elf Relr.Elf.Objects
open bald_layout_bin_merge_dedup (startOf)
open bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_layout_bin_merge_dedup.Foreign τ]

/-- What `is_mergeable` says of a section that it accepts (`mergeable_exact` in MergeEligible), as far as the stage needs it. -/
structure Accepted (flags unit : Nat) (data : List Nat) : Prop where
  merge : flags &&& 16 ≠ 0
  plain : flags &&& 0x481 = 0
  some_ : 0 < unit
  size : 0 < data.length ∧ data.length % unit = 0
  ends : flags &&& 32 ≠ 0 → ∀ b ∈ data.drop (data.length - unit), b = 0

theorem only_alloc {x : Nat} (plain : x &&& 0x481 = 0) (loaded : x &&& 2 ≠ 0) : x &&& 3 = 2 ∧ x &&& 0x480 = 0 := by
  have part (y : Nat) (within : 0x481 &&& y = y) : x &&& y = 0 := by
    rw [← within,← Nat.and_assoc,plain,Nat.zero_and]
  have two : x &&& 2 = 2 := by
    have := Nat.and_two_pow x 1
    cases h : x.testBit 1 <;> simp [h] at this <;> omega
  refine ⟨?_,part _ (by decide)⟩
  rw [show 3 = 1 ||| 2 from rfl,Nat.and_or_distrib_left,part 1 (by decide),two]
  rfl

/-- The reference may divide the part of an accepted section. -/
theorem eligible_of_accepted {p : Part} {data : List Nat} (accepted : Accepted p.flags p.stride data)
    (bytes : p.block.sites.map Site.addend = data.map fun b : Nat => (b : Int)) (size : data.length = p.size) (loaded : p.flags &&& 2 ≠ 0)
    (full : p.zeroFill = false) (frame : p.block.unwind = false) (bare : ∀ a ∈ p.block.sites, a.kind = .literal ∧ a.key = none) :
    Sharing.eligible p = true := by
  obtain ⟨alloc,rest⟩ := only_alloc accepted.plain loaded
  have some_ := accepted.size
  rw [size] at some_
  have zeros : p.flags &&& 32 = 0 ∨ Sharing.terminated p = true := by
    by_cases strings : p.flags &&& 32 = 0
    · exact .inl strings
    right
    unfold Sharing.terminated
    refine List.all_eq_true.mpr fun a ma => ?_
    have : a.addend ∈ (p.block.sites.map Site.addend).drop (p.size - p.stride) := by
      rw [← List.map_drop]; exact List.mem_map_of_mem ma
    rw [bytes,← List.map_drop,← size] at this
    obtain ⟨b,mb,eq⟩ := List.mem_map.mp this
    rw [accepted.ends strings b mb] at eq
    simp [← eq]
  unfold Sharing.eligible
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,Option.isNone_iff_eq_none]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨accepted.merge,alloc⟩,full⟩,frame⟩,accepted.some_⟩,some_.1⟩,some_.2⟩,bare⟩,rest⟩,zeros⟩

/-- The field `cut` of `Computed` for one section. Its scan gave the fragments `st`, and its table has a row for each. -/
theorem cut_of_scan {idx : Nat} {place symbol : Nat → Nat} {p : Part} {data got : Aeneas.Std.Slice Aeneas.Std.U8} {new : ByteArray}
    {h : bald_output_apply_types.bald_elf_abi.Shdr} {f g : FileInfo} {s : Relr.Elf.Objects.Section} {wrap : List ByteArray}
    (moved : Edited.Moved wrap (bytesOf data) new f g place symbol) (read : readInfoAs 8 1 new = .ok g)
    (from_ : Sourced idx new p) (here : s ∈ f.sections.toList) (last : Edited.lasting s = true) (id : p.block.id = place s.index + LinkIndex.stride * idx)
    (same : SameSection h s) (named : Edited.unwinds (bytesOf data) f s = false) (group : s.kind ≠ 17)
    (alone : ∀ r ∈ f.sections.toList, r.relocations = true → r.info ≠ s.index)
    (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length) (ran : bald_output_apply_types.bald_input_types.stored data h = .ok got)
    (loaded : p.flags &&& 2 ≠ 0) (full : p.zeroFill = false) (frame : p.block.unwind = false)
    (accepted : Accepted h.sh_flags.val h.sh_entsize.val (got.val.map (·.val)))
    {fr : Fragments} {st : List FragStage} {hash2 : Bool}
    (cut : bald_layout_bin_merge_dedup.Cut got.val (h.sh_flags.val &&& 32 != 0) h.sh_entsize.val hash2 st got.val.length)
    (count : fr.entries.length = st.length)
    (rows : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row, fr.entries[k]? = some row ∧ row.in_off.val = startOf st k ∧ row.len.val = f.len.val) :
    CutUp (τ := τ) p fr got st hash2 := by
  have bare := moved_bare moved read from_ here last id alone
  obtain ⟨bytes,size,flags,stride⟩ := moved_bytes moved read from_ here last id same named group alone inside full (fun a ma => (bare a ma).1) ran
  rw [flags,stride] at cut accepted
  refine ⟨eligible_of_accepted accepted ?_ (by simpa using size) loaded full frame bare,bytes,size,cut,count,rows⟩
  rw [bytes,List.map_map]
  rfl

/-- Parts in the thread-local template have the flag for it. -/
theorem tls_flags {d : Demand} {t : Target} (selects : Selects d t) : ∀ p ∈ t.tls, p.flags &&& 0x400 ≠ 0 := by
  intro p mp
  cases selects with
  | ordinary => cases mp
  | runtime _ ran =>
    unfold Frames.Audit.prepare at ran
    obtain ⟨⟨j,files⟩,_,ran⟩ := bind_read ran
    dsimp only at ran
    simp only [List.partition_eq_filter_filter] at ran
    split at ran <;>
    · obtain ⟨_,_,ran⟩ := bind_read ran
      obtain ⟨_,_,ran⟩ := bind_read ran
      cases ran
      have := (List.mem_filter.mp mp).2
      simpa [isTls] using this

/-- The field `tables` of `Computed`. A row that names a table belongs to a section with the flags of an accepted one,
and the table is in the list. -/
theorem tables_of_accepted {d : Demand} {s : Sections} {m : Match} {t : Target} (selects : Selects d t)
    (accepted : ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
      s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) → p.flags &&& 0x481 = 0 ∧ n.val < s.merges.length) :
    ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
      s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) → p ∈ t.job.parts ∧ ∃ fr, HasTable s m p.block.id fr := by
  intro p mp file sec pl n here id row map
  obtain ⟨plain,listed⟩ := accepted p mp file sec pl n here id row map
  refine ⟨?_,_,file,sec,pl,n,here,id,row,map,List.getElem?_eq_getElem listed⟩
  rcases List.mem_append.mp mp with mp | mp
  · exact mp
  · refine absurd ?_ (tls_flags selects p mp)
    rw [show 0x400 = 0x481 &&& 0x400 from rfl,← Nat.and_assoc,plain,Nat.zero_and]

#print axioms tables_of_accepted
#print axioms eligible_of_accepted
#print axioms cut_of_scan
end BaldStage

namespace bald_layout_bin_merge_finish
open BaldStage LinkReference
open Aeneas.Std (Slice)
open PartialLoop
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
open bald_layout_merge_types (FragMap)

/-- Copy a finished map into the representation read by the output stage. The two
translations use different structures for the same Rust row. -/
def deliveredMap (a : FragMap) : Fragments :=
  ⟨a.1, (a.2.1.toList.flatMap fun rows => rows.val).map fun r =>
    ⟨r.in_off,r.out_off,r.len,r.owned,r.shard⟩⟩

/-- What survives from input collection through finish. Membership is by file
and section only. In particular it says nothing about a table number. -/
structure Collected (s : Sections) (inputs : List InputSectionId) (places : List (Slice Placement)) : Prop where
  members : ∀ file sec pl, s.placements file sec = some pl → pl.out_sec.val = 2 →
    ∃ x ∈ inputs, x.file.val = file ∧ x.section.val = sec
  saved : ∀ x ∈ inputs, ∀ file p, places[x.file.val]? = some file → file.val[x.section.val]? = some p →
    p.out_sec.val = 2 → ∀ pl, s.placements x.file.val x.section.val = some pl → pl.offset = p.offset

structure MergeDelivery (s : Sections) (inputs : List InputSectionId) (places : List (Slice Placement))
    (maps : List FragMap) : Prop extends Collected s inputs places where
  listed : Listed inputs places
  count : maps.length = inputs.length
  maps_ : s.merges = maps.map deliveredMap

/-- On success the translated finish supplies both index invariants. The
remaining delivery obligation is copying the maps into the final layout. -/
theorem finish_delivers {υ : Type} [Foreign υ] [Calls υ]
    {T : bald_layout_script_types.OutSecs → Prop} {shards offsets : Aeneas.Std.Usize} (par : bald_par.Par)
    (pd : bald_layout_bin_merge_dedup.PreDedupN offsets) (context : MergeDedupContext (σ := υ))
    (out : bald_layout_script_types.OutSecs) (placements : Slice (Slice Placement)) {most : Nat}
    (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := υ)))
    (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := υ)))
    (still : ∀ osec sections, Ends (take_small_data context.files context.naming osec sections) fun r => r = (none,sections))
    (handed : Handed T shards pd out most) (ready : Ready shards par pd context placements) :
    Ends (finish_merge_dedup shards par pd context out placements) fun r => ∀ merge many plan, r.1 = .Ok (merge,many,plan) →
      ∀ s : Sections, Collected s context.merge_inputs.val placements.val → s.merges = merge.maps.val.map deliveredMap →
        MergeDelivery s context.merge_inputs.val placements.val merge.maps.val ∧
        ∃ osec regions bases first size, Whole pd out.secs.val r.2.2.1.secs.val merge.maps.val osec (shards := shards) regions bases first size := by
  refine (finish_ends par pd context out placements plain default_ still handed ready).imp ?_
  intro r post merge many plan success s collected copied
  obtain ⟨_,count,whole⟩ := post merge many plan success
  exact ⟨⟨collected,ready.listed,count,copied⟩,whole⟩

#print axioms finish_delivers

variable {s : Sections} {inputs : List InputSectionId} {places : List (Slice Placement)} {maps : List FragMap}
    {m : BaldStage.Match} {t : Target} {d : BaldStage.Demand}

/-- The placement names the input's own slot, even when a different input
supplied its representative table. -/
theorem MergeDelivery.lookup (h : MergeDelivery s inputs places maps) {file sec : Nat}
    {pl : bald_output_apply_types.bald_layout_placement.Placement}
    {n : bald_output_apply_types.bald_layout_merge_types.MergeMapId}
    (row : s.placements file sec = some pl) (read : pl.checked_merge_map = .ok (some n)) :
    ∃ x a, inputs[n.val]? = some x ∧ x.file.val = file ∧ x.section.val = sec ∧
      maps[n.val]? = some a ∧ s.merges[n.val]? = some (deliveredMap a) := by
  obtain ⟨r,run,decode⟩ := bald_output_apply_types.merge_exact pl
  rw [read] at run
  obtain ⟨tag,offset⟩ := (decode n).mp (returned run).symm
  obtain ⟨x,mx,rfl,rfl⟩ := h.members _ _ pl row tag
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mx
  obtain ⟨_,f,p,hf,hp,two,index⟩ := h.listed i x at_
  rw [h.saved x mx f p hf hp two pl row,index] at offset
  have lt : i < maps.length := by rw [h.count]; exact (List.getElem?_eq_some_iff.mp at_).1
  rw [offset]
  refine ⟨x,maps[i],at_,rfl,rfl,List.getElem?_eq_getElem lt,?_⟩
  rw [h.maps_,List.getElem?_map,List.getElem?_eq_getElem lt]
  rfl

/-- Acceptance concerns Bald's input sections. Flag preservation concerns
the edited parts of the reference, including any in the TLS template. -/
structure AcceptedInputs (inputs : List InputSectionId) (m : BaldStage.Match) (t : Target)
    (flags : InputSectionId → Nat) : Prop where
  accepted : ∀ x ∈ inputs, ∃ unit data, Accepted (flags x) unit data
  same : ∀ x ∈ inputs, x.file.val < m.slots.length → ∀ p ∈ t.job.parts ++ t.tls,
    p.block.id = m.section x.file.val x.section.val → p.flags = flags x

/-- The edited copy preserves flags even before we know that the part is
ordinary. Unlike the byte comparison, this needs no facts about relocations. -/
theorem accepted_of_moved {headers : InputSectionId → bald_output_apply_types.bald_elf_abi.Shdr}
    (ok : ∀ x ∈ inputs, ∃ data, Accepted (headers x).sh_flags.val (headers x).sh_entsize.val data)
    (files : ∀ x ∈ inputs, x.file.val < m.slots.length →
      ∃ b new f g wrap, ∃ sec : Relr.Elf.Objects.Section,
        Edited.Moved wrap b new f g (m.place x.file.val) (m.symbol x.file.val) ∧
        Relr.Elf.Objects.readInfoAs 8 1 new = .ok g ∧ sec ∈ f.sections.toList ∧ Edited.lasting sec = true ∧
        sec.index = x.section.val ∧ SameSection (headers x) sec ∧
        ∀ p ∈ t.job.parts ++ t.tls, p.block.id = m.section x.file.val x.section.val →
          LinkObjects.Sourced (m.slots.getD x.file.val 0) new p) :
    AcceptedInputs inputs m t (fun x => (headers x).sh_flags.val) := by
  refine ⟨fun x mx => ⟨_,ok x mx⟩,?_⟩
  intro x mx lt p mp id
  obtain ⟨_,_,f,g,_,sec,moved,read,here,last,index,same,src⟩ := files x mx lt
  obtain ⟨u,there,at_,keep⟩ := moved.kept sec here last
  have mu : u ∈ g.sections.toList := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [← eq]; exact Array.getElem_mem_toList lt
  obtain ⟨_,v,read',mv,id',flags,_⟩ := (src p mp id).source
  rw [read] at read'
  cases read'
  unfold BaldStage.Match.section at id
  rw [index] at at_
  obtain rfl : u = v := Edited.read_single read mu mv (by rw [at_]; omega)
  simp only [Edited.keeps,Bool.and_eq_true,beq_iff_eq] at keep
  exact flags.trans (keep.1.1.1.2.trans same.flags.symm)

#print axioms accepted_of_moved

variable {flags : InputSectionId → Nat}

theorem MergeDelivery.tables (h : MergeDelivery s inputs places maps) (selects : Selects d t)
    (ok : AcceptedInputs inputs m t flags) :
    ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
      s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) →
      p ∈ t.job.parts ∧ ∃ fr, HasTable s m p.block.id fr := by
  apply tables_of_accepted selects
  intro p mp file sec pl n here id row read
  obtain ⟨x,a,hx,rfl,rfl,_,ha⟩ := h.lookup row read
  have mx := List.mem_of_getElem? hx
  obtain ⟨_,_,acc⟩ := ok.accepted x mx
  rw [ok.same x mx here p mp id]
  exact ⟨acc.plain,(List.getElem?_eq_some_iff.mp ha).1⟩

/-- Recover the actual input and finished map for per-input scan and shard proofs. -/
theorem MergeDelivery.source (h : MergeDelivery s inputs places maps) {id fr} (has : HasTable s m id fr) :
    ∃ i : Nat, ∃ x : InputSectionId, ∃ a : FragMap, inputs[i]? = some x ∧ maps[i]? = some a ∧ x.file.val < m.slots.length ∧
      id = m.section x.file.val x.section.val ∧ fr = deliveredMap a := by
  obtain ⟨file,sec,pl,n,here,eq,row,read,at_⟩ := has
  obtain ⟨x,a,hx,rfl,rfl,ha,got⟩ := h.lookup row read
  exact ⟨_,x,a,hx,ha,here,eq,Option.some.inj (at_.symm.trans got)⟩

#print axioms MergeDelivery.lookup
#print axioms MergeDelivery.tables
#print axioms MergeDelivery.source

open Aeneas Aeneas.Std
open _root_.bald_layout_bin_merge_dedup (Bytes Distinct Owned fragment)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)
open bald_layout_merge_types (OutputSectionId)
variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_layout_bin_merge_dedup.Foreign τ]

/-- Check the scan and shard facts once per delivered map. For a whole
link, membership and the two translations of the placements then suffice
to use them for every table the reference can see. -/
theorem merged_of_delivery {ids : List Nat} (selects : Selects d t)
    (scanned : Scanned t) (tidy : ¬Strays s m t) (h : MergeDelivery s inputs places maps)
    (accepted : AcceptedInputs inputs m t flags)
    {K : Type} {stands : K → Bytes → Prop} (distinct : Distinct stands)
    {shards : Std.Usize} {osec : List OutputSectionId} {kept : Nat → Nat → List (Owned K)} {regions : Nat → Array Region shards}
    {bases : Nat → Array Std.U64 shards} {first size : Nat → Nat} (names : Names s osec kept regions bases first size)
    (data : Nat → Slice Std.U8) (scan : Nat → List FragStage) (hash2 : Nat → Bool)
    (each : ∀ (j : Nat) (x : InputSectionId) (a : FragMap), inputs[j]? = some x → maps[j]? = some a →
      x.file.val < m.slots.length → ∀ p ∈ t.job.parts, p.block.id = m.section x.file.val x.section.val →
      let fr := deliveredMap a
      CutUp (τ := τ) p fr (data p.block.id) (scan p.block.id) (hash2 p.block.id) ∧
      ∃ i o out, osec[i]? = some o ∧ o.val = fr.output.val ∧ s.outputs[o.val]? = some out ∧
        out.flags.val.testBit 1 = true ∧ Shown t.job.parts p out.flags.val ∧ (∃ k, max 1 p.alignment = 2^k) ∧ max 1 p.alignment ≤ max 1 out.align.val ∧
        ∀ (k : Nat) (f : FragStage) (row : BaldStage.Row), (scan p.block.id)[k]? = some f → fr.entries[k]? = some row →
          Rested stands (kept i) (regions i) (bases i) (max 1 p.alignment) (fragment (data p.block.id) (scan p.block.id) k f) row)
    (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat) (place : Nat → Nat × Nat) :
    ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧
      Merged s m b t g ∧ Seated s m t g := by
  have cut : ∀ p ∈ t.job.parts, ∀ fr, HasTable s m p.block.id fr →
      CutUp (τ := τ) p fr (data p.block.id) (scan p.block.id) (hash2 p.block.id) := by
    intro p mp fr has
    obtain ⟨j,x,a,hx,ha,lt,id,rfl⟩ := h.source has
    exact (each j x a hx ha lt p mp id).1
  refine Exists.elim (rests_of_names distinct names data scan hash2 cut ?_) fun pool rests =>
    merged_of_computed selects scanned tidy (τ := τ)
      ⟨data,scan,hash2,pool,h.tables selects accepted,cut,rests⟩ b mixes joined place
  intro p mp fr has
  obtain ⟨j,x,a,hx,ha,lt,id,rfl⟩ := h.source has
  exact (each j x a hx ha lt p mp id).2

#print axioms merged_of_delivery
end bald_layout_bin_merge_finish

namespace bald_layout_bin_merge_finish.Constants
open Aeneas Aeneas.Std Result
open BaldStage LinkObjects LinkReference MergeStageExample
open _root_.bald_layout_bin_merge_dedup (Bytes Owned)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (FragStage)
open FinishSample (slice)
open bald_layout_merge_types (FragMap)
set_option maxRecDepth 4096

/-- The scan compares constants by bytes. Its externally supplied hashes need only
return consistently. Neither hash is used to justify sharing. -/
local instance : _root_.bald_layout_bin_merge_dedup.Foreign Unit :=
  ⟨Slice Std.U8,Unit,fun s => ok (UScalar.cast .U32 (Slice.len s)),fun s => ok s,fun _ => ok 0#u64,fun _ => ok 0#u64⟩

local instance : bald_output_apply_types.Foreign Unit :=
  ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

def matching : BaldStage.Match := ⟨[0],none,fun _ i => i,fun _ i => i⟩
def input : bald_input_types.InputSectionId := ⟨0#u32,3#u32⟩
def places : List (Slice bald_layout_placement.Placement) :=
  [slice [⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩,⟨4294967294#u32,0#u64⟩,⟨2#u32,0#u64⟩]]

/-- Both constants go to byte zero. Only the first owns the byte. -/
def table : FragMap :=
  (0#u32,some (slice [⟨0#u32,0#u32,1#u32,true,0#u8⟩,⟨1#u32,0#u32,1#u32,false,0#u8⟩]),true)

def output (n : List Std.U8) (flags align : Std.U64) (h : n.length ≤ 8 := by decide) :
    bald_output_apply_types.bald_layout_merge_types.OutputSection :=
  ⟨.from n (by scalar_tac),flags,1#u32,none,align,1#u64,0#u64,0#u64,0#u64,0#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

def sections : Sections where
  outputs := [output [46#u8,114#u8,111#u8,100#u8,97#u8,116#u8,97#u8] 2#u64 1#u64,
    output [46#u8,116#u8,101#u8,120#u8,116#u8] 6#u64 4#u64]
  placements := fun file sec => if file = 0 ∧ sec = 3 then some ⟨2#u32,0#u64⟩ else
    if file = 0 ∧ sec = 2 then some ⟨4294967294#u32,0#u64⟩ else none
  merges := [deliveredMap table]
  pools := fun i => if i = 0 then [(0,1)] else []
  commons := []
  frames := []
  note := none
  metadata := []

theorem delivery : MergeDelivery sections [input] places [table] where
  listed i x at_ := by
    cases i with
    | zero => cases at_; exact ⟨by decide,_,⟨2#u32,0#u64⟩,rfl,rfl,rfl,rfl⟩
    | succ => simp at at_
  members file sec pl row tag := by
    simp only [sections] at row
    split at row
    · rename_i h
      exact ⟨input,by simp,h.1.symm,h.2.symm⟩
    split at row <;> cases row
    contradiction
  saved x mx f p hf hp _ pl row := by
    cases List.mem_singleton.mp mx
    cases hf
    cases hp
    cases row
    rfl
  count := rfl
  maps_ := rfl

def regions : Array Region 1#usize := Array.make 1#usize [(1#u64,1#u64)]
def bases : Array Std.U64 1#usize := Array.make 1#usize [0#u64]
def kept : Nat → List (Owned Bytes)
  | 0 => [⟨[42#u8],1,0⟩]
  | _ => []

theorem names : Names sections [0#u32] (fun _ => kept) (fun _ => regions) (fun _ => bases) (fun _ => 0) (fun _ => 1) where
  apart i j _ _ a b _ := by
    have := (List.getElem?_eq_some_iff.mp a).1
    have := (List.getElem?_eq_some_iff.mp b).1
    simp_all
  books _ _ sh := by
    cases sh with
    | zero => exact ⟨Nat.le_refl 1,trivial⟩
    | succ => trivial
  pow _ _ r mr := by
    change r ∈ [(1#u64,1#u64)] at mr
    cases List.mem_singleton.mp mr
    exact ⟨0,rfl⟩
  laid _ _ := by
    refine ⟨by decide,?_,?_⟩
    · intro sh r lt at_
      change sh < 1 at lt
      obtain rfl : sh = 0 := by omega
      cases at_
      exact ⟨0#u64,rfl,fun _ => rfl,fun _ => ⟨by decide,rfl,by decide⟩⟩
    · intro sh next _ _ _ _ lt small
      change next < 1 at small
      omega
  output i o at_ := by
    cases i with
    | zero => cases at_; exact ⟨_,rfl,by decide,⟨0,rfl⟩,by decide,rfl⟩
    | succ => simp at at_
  range i o at_ := by
    cases i with
    | zero => cases at_; exact ⟨(0,1),List.mem_singleton_self _,by decide,by decide⟩
    | succ => simp at at_

def data : Slice Std.U8 := slice [42#u8,42#u8]
def stage : FragStage := ⟨0#u64,0#u64,1#u32⟩

theorem cut {p : Part} (h : matchesPart p = true) :
    CutUp (τ := Unit) p (deliveredMap table) data [stage,stage] false := by
  simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨flags,_⟩,size⟩,stride⟩,plain⟩,bytes⟩ := h
  refine ⟨plain,bytes,size.symm,?_,rfl,?_⟩
  · rw [flags,stride]
    refine ⟨rfl,?_⟩
    intro k f at_
    match k with
    | 0 => cases at_; exact ⟨⟨by decide,by decide,rfl,rfl,rfl⟩,slice [42#u8],rfl,rfl,rfl⟩
    | 1 => cases at_; exact ⟨⟨by decide,by decide,rfl,rfl,rfl⟩,slice [42#u8],rfl,rfl,rfl⟩
    | k+2 => simp at at_
  · intro k f at_
    match k with
    | 0 => cases at_; exact ⟨_,rfl,rfl,rfl⟩
    | 1 => cases at_; exact ⟨_,rfl,rfl,rfl⟩
    | k+2 => simp at at_

private theorem rests (k : Nat) (f : FragStage) (row : BaldStage.Row)
    (at_ : [stage,stage][k]? = some f) (here : (deliveredMap table).entries[k]? = some row) :
    Rested Eq kept regions bases 1 (_root_.bald_layout_bin_merge_dedup.fragment data [stage,stage] k f) row := by
  match k with
  | 0 | 1 =>
    cases at_
    cases here
    exact ⟨0,(1#u64,1#u64),0#u64,0,rfl,by decide,
      ⟨⟨[42#u8],1,0⟩,List.mem_singleton_self _,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  | k+2 => simp at at_

/-- The link has no relocation fields, so the binding does not affect the result. -/
def binding : Binding Unit := ⟨[],[],fun _ _ => false⟩

/-- Distinct spans of the input occupy the same byte of the output. -/
def SharedByte (g : BaldStage.Plan) : Prop :=
  ∃ a ∈ g.entries, ∃ b ∈ g.entries, a ≠ b ∧ a.owner = 3 ∧ b.owner = 3 ∧
    a.span = ⟨0,1⟩ ∧ b.span = ⟨1,2⟩ ∧ g.place a.id = (0,0) ∧ g.place b.id = (0,0)

private theorem shared {t : Target} {g : BaldStage.Plan} (seated : Seated sections matching t g)
    (p : Part) (mp : p ∈ t.job.parts) (id : p.block.id = 3) (shape : matchesPart p = true) : SharedByte g := by
  let pl : bald_output_apply_types.bald_layout_placement.Placement := ⟨2#u32,0#u64⟩
  obtain ⟨r,ran,is⟩ := bald_output_apply_types.merge_exact pl
  rw [(is 0#u32).mpr ⟨rfl,rfl⟩] at ran
  have here : HasTable sections matching p.block.id (deliveredMap table) :=
    ⟨0,3,pl,0#u32,by decide,id,rfl,ran,rfl⟩
  have c := cut shape
  have mt : MergeTable sections matching p (deliveredMap table) := ⟨here,c.some_,c.tiles,c.units⟩
  have atByte (i : Nat) (lt : i < 2) :
      ∃ e ∈ g.entries, e.owner = 3 ∧ e.span = ⟨i,i+1⟩ ∧ g.place e.id = (0,0) := by
    have size : p.size = 2 := by
      simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at shape
      exact shape.1.1.1.2
    obtain ⟨e,me,owner,covers⟩ := seated.cover p mp ⟨_,mt⟩ i (by omega)
    obtain ⟨_,_,fr,f,tab,mf,span,_,place⟩ := seated.seats e me
    obtain ⟨j,x,a,_,ha,_,_,rfl⟩ := delivery.source tab.here
    have ma := List.mem_of_getElem? ha
    cases List.mem_singleton.mp ma
    refine ⟨e,me,owner.trans id,?_⟩
    rw [← span] at covers ⊢
    change f ∈ [⟨0#u32,0#u32,1#u32,true,0#u8⟩,⟨1#u32,0#u32,1#u32,false,0#u8⟩] at mf
    rcases List.mem_cons.mp mf with rfl | mf
    · change (decide (0 ≤ i) && decide (i < 1)) = true at covers
      simp at covers
      obtain rfl : i = 0 := by omega
      exact ⟨rfl,place⟩
    · cases List.mem_singleton.mp mf
      change (decide (1 ≤ i) && decide (i < 2)) = true at covers
      simp at covers
      obtain rfl : i = 1 := by omega
      exact ⟨rfl,place⟩
  obtain ⟨a,ma,oa,sa,pa⟩ := atByte 0 (by decide)
  obtain ⟨b,mb,ob,sb,pb⟩ := atByte 1 (by decide)
  refine ⟨a,ma,b,mb,?_,oa,ob,sa,sb,pa,pb⟩
  rintro rfl
  rw [sa] at sb
  cases sb

/-- The two entries cannot both be physical copies. Otherwise the
non-overlap condition on hosts would separate their output bytes. -/
theorem SharedByte.alias {t : Target} {g : BaldStage.Plan} (both : SharedByte g)
    (merged : Merged sections matching binding t g) (stored : g.stored = [])
    (p : Part) (mp : p ∈ t.job.parts) (id : p.block.id = 3) : g.aliases ≠ [] := by
  obtain ⟨a,ma,b,mb,ne,oa,ob,sa,sb,pa,pb⟩ := both
  let xs := g.entries.filter (·.owner == p.block.id)
  have ha : a ∈ xs := List.mem_filter.mpr ⟨ma,beq_iff_eq.mpr (oa.trans id.symm)⟩
  have hb : b ∈ xs := List.mem_filter.mpr ⟨mb,beq_iff_eq.mpr (ob.trans id.symm)⟩
  have some_ : xs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem ha)
  have cut_ : g.cut t = Entities.lower t.job g.entries := by
    unfold BaldStage.Plan.cut Frames.Audit.cut
    rw [stored,ite_eq_right (fun h => List.ne_nil_of_mem ma (List.isEmpty_iff.mp h))]
    rfl
  let r := LinkPlan.oracle t.job.source.input
  let part := fun e : Entities.Entry => e.part p (p.block.sites.map (Entities.move r g.entries))
  have pieces : Entities.parts r g.entries p = xs.map part := by
    unfold Entities.parts
    exact ite_eq_right (by rw [show (g.entries.filter (·.owner == p.block.id)).isEmpty = false from some_]; decide)
  have inside (e : Entities.Entry) (me : e ∈ xs) : part e ∈ (g.cut t).parts := by
    rw [cut_]
    refine List.mem_flatMap.mpr ⟨p,mp,?_⟩
    rw [pieces]
    exact List.mem_map_of_mem me
  have unique : (g.cut t).parts.Pairwise fun u v => u.block.id ≠ v.block.id :=
    (List.pairwise_append.mp (List.pairwise_map.mp (List.nodup_append.mp merged.distinct).1)).1
  rw [cut_] at unique
  have order := (List.pairwise_flatMap.mp unique).1 p mp
  change (Entities.parts r g.entries p).Pairwise _ at order
  rw [pieces,List.pairwise_map] at order
  have diff : a.id ≠ b.id := by
    rcases Entities.pair_cases order ha hb with eq | ab | ba
    · exact absurd eq ne
    · exact ab
    · exact Ne.symm ba
  intro none_
  have apart := merged.hosts _ (inside a ha) _ (inside b hb) diff
    ⟨a,ma,rfl⟩ ⟨b,mb,rfl⟩ (by simp [none_]) (by simp [none_])
  change Clear (g.place a.id) a.span.length (g.place b.id) b.span.length at apart
  rw [pa,pb,sa,sb] at apart
  exact absurd (apart rfl) (by decide)

/-- One ordinary link with a real divided section, two input entries and
one shared output byte. The layout and scan are explicit witnesses. -/
theorem ordinary_merged : ∃ t g, Selects demand t ∧ Scanned t ∧ Merged sections matching binding t g ∧
    Seated sections matching t g ∧ g.entries ≠ [] ∧ SharedByte g ∧ g.aliases ≠ [] := by
  obtain ⟨j,resolves,sound,check⟩ := MergeStageExample.ordinary
  let t : Target := ⟨Named.unframed j,none,fun l ps => Named.Placed {} j l ps ∧
    ∀ p ∈ j.parts, p.block.unwind = true → ∀ y ∈ l, y.id ≠ p.block.id⟩
  have sel : Selects demand t := .ordinary rfl resolves
  simp only [MergeStageExample.checked,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,beq_iff_eq] at check
  obtain ⟨⟨cover,⟨q,mq,eq⟩⟩,all_⟩ := check
  have scanned : Scanned t := ⟨sound,cover,fun _ no => nomatch no⟩
  have tidy : ¬Strays sections matching t := by
    rintro ⟨p,mp,a,ma,_,found,_⟩
    have mp : p ∈ t.job.parts := by simpa [t,Target.tls] using mp
    have none_ := (all_ p mp).1 a ma
    rw [Option.isNone_iff_eq_none.mp none_] at found
    cases found
  have shape (p : Part) (mp : p ∈ t.job.parts) (id : p.block.id = 3) : matchesPart p = true := by
    simpa [id] using (all_ p mp).2
  have acc : AcceptedInputs [input] matching t (fun _ => 18) := by
    refine ⟨fun _ _ => ⟨1,[42,42],by decide,by decide,by decide,by decide,fun no => absurd rfl no⟩,?_⟩
    intro x mx _ p mp id
    cases List.mem_singleton.mp mx
    have h := shape p (by simpa [t,Target.tls] using mp) id
    simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.1.1.1.1
  have mixes : Mixes t [] := fun _ _ no => nomatch no
  obtain ⟨g,stored,_,merged,seated⟩ := merged_of_delivery (τ := Unit) sel scanned tidy delivery acc
    (stands := Eq) (fun _ _ _ a b => a.symm.trans b) names (fun _ => data) (fun _ => [stage,stage]) (fun _ => false)
    (by
      intro i x a hx ha _ p mp id
      cases i with
      | succ => simp at hx
      | zero =>
        cases hx
        cases ha
        have h := shape p mp id
        refine ⟨cut h,0,0#u32,_,rfl,rfl,rfl,?_⟩
        simp only [matchesPart,Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨flags,align⟩,_⟩,_⟩,_⟩,_⟩ := h
        rw [align]
        exact ⟨rfl,.inl (by unfold partPermissions; rw [flags]; rfl),⟨0,rfl⟩,by decide,rests⟩)
    binding mixes [] (fun _ => (1,0))
  have both := shared seated q mq eq (shape q mq eq)
  refine ⟨t,g,sel,scanned,merged,seated,?_,both,both.alias merged stored q mq eq⟩
  obtain ⟨a,ma,_⟩ := both
  exact List.ne_nil_of_mem ma

#print axioms delivery
#print axioms names
#print axioms cut
#print axioms SharedByte.alias
#print axioms ordinary_merged
end bald_layout_bin_merge_finish.Constants
