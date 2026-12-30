import MergeStageRuns
import MergeStageHeaders
import MergeGroupedRows

/-! `Merged` for the calls of `merge_names`, `dedup_named` or `dedup_grouped`, and `finish_merge_dedup`, one after another. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_merge_types (OutputSectionId OutputSection FragMap)
open bald_layout_script_types (OutSecs)
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
open _root_.bald_layout_bin_merge_names (NameInputs Header Named SameNames Reads Room keyOfH traitOfH placeOf Key)
open _root_.bald_layout_bin_merge_dedup (Bytes Distinct NoCollision RouteLeaves GoodScan Cuts_ Cut bytesIn place fragment)
open _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_core (DedupScans FragStage MergeInputId)
open LinkReference BaldStage LinkObjects
open LinkPlan hiding place

variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [_root_.bald_layout_bin_merge_dedup.Foreign τ]
  {ν : Type} [_root_.bald_layout_bin_merge_names.Foreign ν] [_root_.bald_layout_bin_merge_names.ForeignCalls ν] {υ : Type} [Foreign υ] [Calls υ]

/-- What the scans made of the merge inputs with these headers. `shape` says of an input whether it has strings, and the size of its units. -/
structure Scanned_ {n : Std.Usize} (inp : NameInputs (σ := ν)) (hs : List Header) (scans : DedupScans n) (g : FragStage → Nat) (shards : Nat) (shape : Nat → Bool × Nat) (hash2 : Nat → Bool) : Prop where
  count : scans.representatives.val.length = hs.length
  reps : inp.representatives.val.map placeOf = scans.representatives.val.map place
  /-- An input comes after its representative, which represents itself. -/
  back : ∀ (i : Nat) (r : MergeInputId), scans.representatives.val[i]? = some r → place r ≤ i
  fixed : ∀ (i : Nat) (r r' : MergeInputId), scans.representatives.val[i]? = some r → scans.representatives.val[place r]? = some r' → place r' = place r
  headers : ∀ h ∈ hs, Fit h
  cut : ∀ (o : MergeInputId) (h : Header), scans.representatives.val[place o]? = some o → hs[place o]? = some h → ∃ sec st f, scans.sections.val[place o]? = some sec ∧ GoodScan sec st g ∧
    (∀ f ∈ st, g f < shards) ∧ Cut (σ := τ) h.data.val (shape (place o)).1 (shape (place o)).2 (hash2 (place o)) st h.data.val.length ∧ inp.fragments.val[place o]? = some f ∧ f.val = sec.frags.val.length
  /-- Sections share a table only under one name. -/
  alike : ∀ (i : Nat) (r : MergeInputId) (h h' : Header), scans.representatives.val[i]? = some r → hs[i]? = some h → hs[place r]? = some h' → keyOfH h' = keyOfH h
  /-- `hash2` says which scans have second hashes. -/
  hashed : ∀ i, scans.hashed2 = true → hash2 i = true

/-- The reference's part is merge input `j`. -/
structure PartAt (representatives : List MergeInputId) (hs : List Header) (shape : Nat → Bool × Nat) (j : Nat) (p : Part) : Prop where
  plain : Sharing.eligible p = true
  same : ∃ r h h', representatives[j]? = some r ∧ hs[j]? = some h ∧ hs[place r]? = some h' ∧ h.meta.flags.val.testBit 1 = true ∧ h'.align.val = max 1 p.alignment ∧
    p.block.sites.map Site.addend = h'.data.val.map (fun b => (b.val : Int)) ∧ h'.data.val.length = p.size ∧ shape (place r) = (p.flags &&& 32 != 0,p.stride)

/-- `finish_merge_dedup`, after either route. -/
theorem merged_of_route {s : Sections} {m : Match} {t : Target} {d : Demand} {ids : List Nat} {flags : InputSectionId → Nat} (selects : Selects d t) (scanned : Scanned t) (tidy : ¬Strays s m t)
    {hs : List Header} {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} (knows : Knows hs names) (fit : ∀ h ∈ hs, Fit h) {representatives : List MergeInputId}
    (alike : ∀ (i : Nat) (r : MergeInputId) (h : Header), representatives[i]? = some r → hs[i]? = some h → ∃ h', hs[place r]? = some h' ∧ keyOfH h' = keyOfH h) (every : representatives.length = hs.length)
    {par3 : bald_par.Par} {SHARDS n : Std.Usize} {dd : _root_.bald_layout_bin_merge_dedup.PreDedupN n} {g : FragStage → Nat} {shape : Nat → Bool × Nat} {hash2 : Nat → Bool}
    (made : RouteLeaves SHARDS.val representatives names dd g (CutOf (τ := τ) names shape hash2) (Used (τ := τ) names shape hash2 dd.frag_table_sections.val))
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} (same2 : SameHanded dd pd) {T : OutSecs → Prop} (context : MergeDedupContext (σ := υ)) {out out' : OutSecs}
    {placements : Slice (Slice Placement)} {most : Nat} (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := υ))) (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := υ)))
    (still : ∀ osec sections, Ends (take_small_data context.files context.naming osec sections) fun r => r = (none,sections))
    (now : ∀ x ∈ dd.deferred.val, x = false) (covered : dd.frag_tables.val.length ≤ dd.deferred.val.length)
    (handed : Handed T SHARDS pd out most) (ready : Ready SHARDS par3 pd context placements)
    {merge many plan x y} (run3 : finish_merge_dedup SHARDS par3 pd context out placements = ok (.Ok (merge,many,plan),x,y,out'))
    -- The finished layout
    (collected : Collected s context.merge_inputs.val placements.val) (copied : s.merges = merge.maps.val.map deliveredMap) (accepted : AcceptedInputs context.merge_inputs.val m t flags)
    (laid : ∀ (osec : List OutputSectionId) (regions : Nat → Array Region SHARDS) (bases : Nat → Array Std.U64 SHARDS) (first size : Nat → Nat), Whole pd out.secs.val out'.secs.val merge.maps.val osec regions bases first size →
      (∀ (i : Nat) (o : OutputSectionId) (t : OutputSection), osec[i]? = some o → out'.secs.val[o.val]? = some t → ∃ q, s.outputs[o.val]? = some q ∧ t.size.val ≤ q.size.val ∧
        q.align.val = t.align.val ∧ q.sh_type.val ≠ 8 ∧ (t.flags.val.testBit 1 = true → q.flags.val.testBit 1 = true) ∧ LinkObjects.isTls q.flags.val = false) ∧
      ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2)
    -- The parts of the reference. Each input has its own.
    (once : ∀ (j j' : Nat) (x x' : InputSectionId), context.merge_inputs.val[j]? = some x → context.merge_inputs.val[j']? = some x' → x.file.val < m.slots.length → x'.file.val < m.slots.length →
      m.section x.file.val x.section.val = m.section x'.file.val x'.section.val → j = j')
    (parts : ∀ (j : Nat) (x : InputSectionId), context.merge_inputs.val[j]? = some x → x.file.val < m.slots.length →
      ∀ p ∈ t.job.parts, p.block.id = m.section x.file.val x.section.val → PartAt representatives hs shape j p ∧
        ∀ (a : FragMap) q, merge.maps.val[j]? = some a → s.outputs[a.1.val]? = some q → Shown t.job.parts p q.flags.val)
    (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat) (place_ : Nat → Nat × Nat) :
    ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place_ id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g ∧ Seated s m t g := by
  have share (i : Nat) (r : MergeInputId) (hr : representatives[i]? = some r) : names.sec_ni.val[place r]? = names.sec_ni.val[i]? := by
    have hi := List.getElem?_eq_getElem (show i < hs.length by rw [← every]; exact (List.getElem?_eq_some_iff.mp hr).1)
    obtain ⟨h',hj,key⟩ := alike i r _ hr hi
    exact knows.share i _ _ h' hi hj key
  have ends := finish_delivers par3 pd context out placements plain default_ still handed ready
  obtain ⟨res,ran,post⟩ := ends
  rw [run3] at ran
  obtain rfl := Result.ok_injective ran
  obtain ⟨delivery,osec,regions,bases,first,size,whole⟩ := post merge many plan rfl s collected copied
  obtain ⟨final,range⟩ := laid _ _ _ _ _ whole
  refine merged_of_results selects scanned tidy delivery accepted same2 shape hash2 made now covered whole share (knows.powers fit) final range once (fun j x hx lt p mp id => ?_) b mixes joined place_
  obtain ⟨⟨plain,r,h,h',e1,e2,e3,e4,e5,e6,e7,e8⟩,shown⟩ := parts j x hx lt p mp id
  obtain ⟨data_,align_⟩ := knows.header e3
  exact ⟨⟨plain,⟨r,_,e1,align_,e5,by rw [data_]; exact e6,by rw [data_]; exact e7,e8⟩,knows.loaded j h e2 e4⟩,shown⟩

/-- **The three functions of a link with merged sections give `Merged`.** Each translation has its own copy of what one function hands to the next (`SameNames`, `SameHanded`). -/
theorem merged_of_calls {s : Sections} {m : Match} {t : Target} {d : Demand} {ids : List Nat} {flags : InputSectionId → Nat} (selects : Selects d t) (scanned : Scanned t) (tidy : ¬Strays s m t)
    -- `merge_names`
    {par1 par2 par3 : bald_par.Par} {inp : NameInputs (σ := ν)} {n1 : _root_.bald_layout_bin_merge_names.MergeNames}
    (run1 : _root_.bald_layout_bin_merge_names.merge_names par1 inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments = ok (.Ok n1))
    (few : inp.merge_inputs.val.length + 1 < 2^32) (room : Room inp 0 inp.merge_inputs.val.length)
    -- `dedup_named`
    {SHARDS n : Std.Usize} (wide : n.val = SHARDS.val + 1) {storage : _root_.bald_layout_bin_merge_dedup.bald_input_storage.LinkStorage} {scans : DedupScans n}
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} (same1 : SameNames n1 names) {dd : _root_.bald_layout_bin_merge_dedup.PreDedupN n}
    (run2 : _root_.bald_layout_bin_merge_dedup.dedup_named SHARDS par2 storage scans names = ok (.Ok dd))
    {g : FragStage → Nat} {shape : Nat → Bool × Nat} {hash2 : Nat → Bool} (scans_ : ∀ hs, hs.length = inp.merge_inputs.val.length → Reads inp 0 hs → Scanned_ (τ := τ) inp hs scans g SHARDS.val shape hash2)
    (free : ∀ starts, ¬ _root_.bald_layout_bin_merge_dedup.Bytewise SHARDS storage scans names dd starts → NoCollision (σ := τ) (Used (τ := τ) names shape hash2 dd.frag_table_sections.val))
    -- `finish_merge_dedup`
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN n} (same2 : SameHanded dd pd) {T : OutSecs → Prop} (context : MergeDedupContext (σ := υ)) {out out' : OutSecs}
    {placements : Slice (Slice Placement)} {most : Nat} (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := υ))) (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := υ)))
    (still : ∀ osec sections, Ends (take_small_data context.files context.naming osec sections) fun r => r = (none,sections))
    (now : ∀ x ∈ dd.deferred.val, x = false) (covered : dd.frag_tables.val.length ≤ dd.deferred.val.length)
    (table : T out) (space : out.secs.val.length + inp.merge_inputs.val.length + 1 < 2^32) (fine : Aligned out.secs.val) (small : ∀ x ∈ out.secs.val, x.size.val ≤ most) (bound : most < 2^62)
    (inputs_ : context.merge_inputs.val.length = inp.merge_inputs.val.length) (ready : Routes SHARDS pd context.merge_inputs.val.length → Ready SHARDS par3 pd context placements)
    {merge many plan x y} (run3 : finish_merge_dedup SHARDS par3 pd context out placements = ok (.Ok (merge,many,plan),x,y,out'))
    -- The finished layout
    (collected : Collected s context.merge_inputs.val placements.val) (copied : s.merges = merge.maps.val.map deliveredMap) (accepted : AcceptedInputs context.merge_inputs.val m t flags)
    (laid : ∀ (osec : List OutputSectionId) (regions : Nat → Array Region SHARDS) (bases : Nat → Array Std.U64 SHARDS) (first size : Nat → Nat), Whole pd out.secs.val out'.secs.val merge.maps.val osec regions bases first size →
      (∀ (i : Nat) (o : OutputSectionId) (t : OutputSection), osec[i]? = some o → out'.secs.val[o.val]? = some t → ∃ q, s.outputs[o.val]? = some q ∧ t.size.val ≤ q.size.val ∧
        q.align.val = t.align.val ∧ q.sh_type.val ≠ 8 ∧ (t.flags.val.testBit 1 = true → q.flags.val.testBit 1 = true) ∧ LinkObjects.isTls q.flags.val = false) ∧
      ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2)
    -- The parts of the reference. Each input has its own.
    (once : ∀ (j j' : Nat) (x x' : InputSectionId), context.merge_inputs.val[j]? = some x → context.merge_inputs.val[j']? = some x' → x.file.val < m.slots.length → x'.file.val < m.slots.length →
      m.section x.file.val x.section.val = m.section x'.file.val x'.section.val → j = j')
    (parts : ∀ hs, hs.length = inp.merge_inputs.val.length → Reads inp 0 hs → ∀ (j : Nat) (x : InputSectionId), context.merge_inputs.val[j]? = some x → x.file.val < m.slots.length →
      ∀ p ∈ t.job.parts, p.block.id = m.section x.file.val x.section.val → PartAt scans.representatives.val hs shape j p ∧
        ∀ (a : FragMap) q, merge.maps.val[j]? = some a → s.outputs[a.1.val]? = some q → Shown t.job.parts p q.flags.val)
    (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat) (place_ : Nat → Nat × Nat) :
    ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place_ id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g ∧ Seated s m t g := by
  obtain ⟨hs,rows,named⟩ := _root_.bald_layout_bin_merge_names.names_read par1 inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments (by omega) room _ run1 _ rfl
  have long : hs.length = inp.merge_inputs.val.length := named.size
  have sc := scans_ hs long named.reads
  have knows := knows_of_named named same1 sc.headers
  have headers (o : MergeInputId) (mine : scans.representatives.val[place o]? = some o) : ∃ h, hs[place o]? = some h :=
    ⟨_,List.getElem?_eq_getElem (by rw [← sc.count]; exact (List.getElem?_eq_some_iff.mp mine).1)⟩
  have fit : ∀ tables owners, _root_.bald_layout_bin_merge_dedup.Numbered scans.representatives.val scans.representatives.val.length tables owners → _root_.bald_layout_bin_merge_dedup.NamesFit scans names g owners :=
    fun tables owners numbered => _root_.bald_layout_bin_merge_names.fit_of_named named same1 room numbered sc.count sc.reps (fun h mh => ⟨(sc.headers h mh).1,(sc.headers h mh).2.1⟩) fun o mo h at_ => by
      obtain ⟨sec,st,f,h1,h2,_,h4,h5,h6⟩ := sc.cut o h (numbered.below o mo).2 at_
      refine ⟨sec,st,f,h1,h2,fun f mf => ?_,Nat.le_of_eq h4.total,h5,h6⟩
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mf
      exact (h4.pieces k f hk).1.some_
  obtain ⟨starts,slots,made⟩ := _root_.bald_layout_bin_merge_dedup.named_sound par2 storage scans names g wide (by rw [sc.count,long]; exact few) sc.fixed sc.back fit _ run2 _ rfl
  have mine (o : MergeInputId) (mo : o ∈ dd.frag_table_sections.val) := made.numbered.below o mo
  have cut : Cuts_ scans g dd.frag_table_sections.val SHARDS.val (CutOf (τ := τ) names shape hash2) := fun o mo => by
    obtain ⟨h,at_⟩ := headers o (mine o mo).2
    obtain ⟨sec,st,f,h1,h2,h3,h4,_⟩ := sc.cut o h (mine o mo).2 at_
    exact ⟨sec,st,h1,h2,h3,by unfold CutOf; rw [(knows.header at_).1]; exact h4⟩
  have whole_ (id : MergeInputId) (st : List FragStage) (c : CutOf (τ := τ) names shape hash2 id st) : _root_.bald_layout_bin_merge_dedup.Fragments_ (σ := τ) scans names id st := ⟨_,_,_,c,sc.hashed _⟩
  have bytes : ∀ id ∈ dd.frag_table_sections.val, (bytesIn names.merge_data.deref (place id)).val ≠ [] := fun o mo => by
    obtain ⟨h,at_⟩ := headers o (mine o mo).2
    rw [(knows.header at_).1]
    exact (sc.headers h (List.mem_of_getElem? at_)).2.2.1
  have alike (i : Nat) (r : MergeInputId) (h : Header) (hr : scans.representatives.val[i]? = some r) (hi : hs[i]? = some h) : ∃ h', hs[place r]? = some h' ∧ keyOfH h' = keyOfH h := by
    have hj := List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (sc.back i r hr) (List.getElem?_eq_some_iff.mp hi).1)
    exact ⟨_,hj,sc.alike i r h _ hr hi hj⟩
  have share (i : Nat) (r : MergeInputId) (hr : scans.representatives.val[i]? = some r) : names.sec_ni.val[place r]? = names.sec_ni.val[i]? := by
    have hi := List.getElem?_eq_getElem (show i < hs.length by rw [← sc.count]; exact (List.getElem?_eq_some_iff.mp hr).1)
    obtain ⟨h',hj,key⟩ := alike i r _ hr hi
    exact knows.share i _ _ h' hi hj key
  have handed := handed_of_deduped (T := T) (out := out) (most := most) same2 wide made slots (fit _ _ made.numbered) cut whole_ bytes knows.metadata knows.aligns
    knows.differ knows.flat knows.pow now covered table (by have := knows.few; omega) fine small bound (knows.powers sc.headers)
  have routes := routes_of_deduped same2 wide made slots (fit _ _ made.numbered) cut whole_ bytes now covered (by rw [knows.size,sc.count]) knows.known share
  exact merged_of_route selects scanned tidy knows sc.headers alike sc.count (_root_.bald_layout_bin_merge_dedup.leaves_of_deduped wide made slots (fit _ _ made.numbered) cut whole_ (free starts))
    same2 context plain default_ still now covered handed (ready (by rw [inputs_,← long,← sc.count]; exact routes)) run3 collected copied accepted laid once (parts hs long named.reads) b mixes joined place_

/-- What the grouped route needs of the merge inputs with these headers. They have less than 128 MiB, and `prescan_grouped` checks that. `scans` has the strings and constants of each. -/
structure Grouped_ (hs : List Header) (files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))) (ids : Slice _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId)
    (scans : Nat → List FragStage) (shape : Nat → Bool × Nat) : Prop where
  headers : ∀ h ∈ hs, Fit h ∧ h.align.val < 2^32
  count : ids.val.length = hs.length
  each : ∀ (i : Nat) (h : Header), hs[i]? = some h → ∃ id strings unit, ids.val[i]? = some id ∧ _root_.bald_layout_bin_merge_dedup.Mergeable files id h.data strings unit ∧ shape i = (strings,unit.val) ∧
    Cut (σ := τ) h.data.val strings unit.val true (scans i) h.data.val.length ∧ ∃ z, _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.section_size files id = ok z ∧ z.val < 2^32
  bytes : (hs.map (·.data.val.length)).sum < 2^27

/-- No two of these strings have the same two hashes of 64 bits and the same length. -/
def Apart (used : Bytes → Prop) : Prop := Distinct fun k b => _root_.bald_layout_bin_merge_dedup.PairOf (σ := τ) k b ∧ used b

/-- **The same for a giant link**, whose strings `scan` and `dedup_grouped` take in groups of inputs. -/
theorem merged_of_grouped_calls {s : Sections} {m : Match} {t : Target} {d : Demand} {ids : List Nat} {flags : InputSectionId → Nat} (selects : Selects d t) (scanned : Scanned t) (tidy : ¬Strays s m t)
    -- `merge_names`
    {par1 par2 par3 par4 : bald_par.Par} {inp : NameInputs (σ := ν)} {n1 : _root_.bald_layout_bin_merge_names.MergeNames}
    (run1 : _root_.bald_layout_bin_merge_names.merge_names par1 inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments = ok (.Ok n1))
    (few : inp.merge_inputs.val.length + 1 < 2^32) (room : Room inp 0 inp.merge_inputs.val.length)
    -- `scan` and `dedup_grouped`
    (hashable : _root_.bald_layout_bin_merge_dedup.Hashable (σ := τ)) {files : Slice (_root_.bald_layout_bin_merge_dedup.bald_input_types.ObjectFile (σ := τ))}
    {taken : Slice _root_.bald_layout_bin_merge_dedup.bald_input_types.InputSectionId} {grouped : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.Grouped}
    (run2 : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_grouped.scan par2 files taken = ok (.Ok (some grouped)))
    {storage : _root_.bald_layout_bin_merge_dedup.bald_input_storage.LinkStorage} {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} (same1 : SameNames n1 names)
    {representatives : alloc.vec.Vec MergeInputId} (every : representatives.val.length = taken.val.length) (self : ∀ (i : Nat) (r : MergeInputId), representatives.val[i]? = some r → place r = i)
    {dd : _root_.bald_layout_bin_merge_dedup.PreDedupN 33#usize} (run2' : _root_.bald_layout_bin_merge_dedup.dedup_grouped par4 storage grouped names representatives = ok (some dd))
    {scans : Nat → List FragStage} {shape : Nat → Bool × Nat} (groups_ : ∀ hs, hs.length = inp.merge_inputs.val.length → Reads inp 0 hs → Grouped_ (τ := τ) hs files taken scans shape)
    (free : Apart (τ := τ) (Used (τ := τ) names shape (fun _ => true) representatives.val)) {SHARDS : Std.Usize} (thirty : SHARDS.val = 32)
    -- `finish_merge_dedup`
    {pd : bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.PreDedupN 33#usize} (same2 : SameHanded dd pd) {T : OutSecs → Prop} (context : MergeDedupContext (σ := υ)) {out out' : OutSecs}
    {placements : Slice (Slice Placement)} {most : Nat} (plain : Finds T (bald_layout_script_types.OutSecs.get_sec (σ := υ))) (default_ : Finds T (bald_layout_script_types.OutSecs.get_default_sec (σ := υ)))
    (still : ∀ osec sections, Ends (take_small_data context.files context.naming osec sections) fun r => r = (none,sections))
    (table : T out) (space : out.secs.val.length + inp.merge_inputs.val.length + 1 < 2^32) (fine : Aligned out.secs.val) (small : ∀ x ∈ out.secs.val, x.size.val ≤ most) (bound : most < 2^62)
    (inputs_ : context.merge_inputs.val.length = inp.merge_inputs.val.length) (ready : Routes SHARDS pd context.merge_inputs.val.length → Ready SHARDS par3 pd context placements)
    {merge many plan x y} (run3 : finish_merge_dedup SHARDS par3 pd context out placements = ok (.Ok (merge,many,plan),x,y,out'))
    -- The finished layout
    (collected : Collected s context.merge_inputs.val placements.val) (copied : s.merges = merge.maps.val.map deliveredMap) (accepted : AcceptedInputs context.merge_inputs.val m t flags)
    (laid : ∀ (osec : List OutputSectionId) (regions : Nat → Array Region SHARDS) (bases : Nat → Array Std.U64 SHARDS) (first size : Nat → Nat), Whole pd out.secs.val out'.secs.val merge.maps.val osec regions bases first size →
      (∀ (i : Nat) (o : OutputSectionId) (t : OutputSection), osec[i]? = some o → out'.secs.val[o.val]? = some t → ∃ q, s.outputs[o.val]? = some q ∧ t.size.val ≤ q.size.val ∧
        q.align.val = t.align.val ∧ q.sh_type.val ≠ 8 ∧ (t.flags.val.testBit 1 = true → q.flags.val.testBit 1 = true) ∧ LinkObjects.isTls q.flags.val = false) ∧
      ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2)
    -- The parts of the reference. Each input has its own.
    (once : ∀ (j j' : Nat) (x x' : InputSectionId), context.merge_inputs.val[j]? = some x → context.merge_inputs.val[j']? = some x' → x.file.val < m.slots.length → x'.file.val < m.slots.length →
      m.section x.file.val x.section.val = m.section x'.file.val x'.section.val → j = j')
    (parts : ∀ hs, hs.length = inp.merge_inputs.val.length → Reads inp 0 hs → ∀ (j : Nat) (x : InputSectionId), context.merge_inputs.val[j]? = some x → x.file.val < m.slots.length →
      ∀ p ∈ t.job.parts, p.block.id = m.section x.file.val x.section.val → PartAt representatives.val hs shape j p ∧
        ∀ (a : FragMap) q, merge.maps.val[j]? = some a → s.outputs[a.1.val]? = some q → Shown t.job.parts p q.flags.val)
    (b : Binding σ) (mixes : Mixes t ids) (joined : List Nat) (place_ : Nat → Nat × Nat) :
    ∃ g : Plan, g.stored = ids ∧ (∀ id, ¬g.divided id → g.place id = place_ id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g ∧ Seated s m t g := by
  obtain ⟨hs,rows,named⟩ := _root_.bald_layout_bin_merge_names.names_read par1 inp.storage inp.files inp.merge_inputs inp.naming inp.representatives inp.fragments (by omega) room _ run1 _ rfl
  have long : hs.length = inp.merge_inputs.val.length := named.size
  have sc := groups_ hs long named.reads
  have fit : ∀ h ∈ hs, Fit h := fun h mh => (sc.headers h mh).1
  have knows := knows_of_named named same1 fit
  have lt : taken.val.length < 2^32 - 1 := by rw [sc.count]; omega
  -- The names' numbers, as `dedup_grouped` has them
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  let index : Slice Std.U32 := .from (names.sec_ni.val.map fun q => (q : Std.U32)) (by rw [List.length_map]; exact names.sec_ni.property)
  have indexed : index.val.map (·.val) = names.sec_ni.val.map (·.val) := by simp [index]
  let size (i : Nat) : Nat := (bytesIn names.merge_data.deref i).val.length
  have at_ (i : Nat) (li : i < taken.val.length) : ∃ h, hs[i]? = some h := ⟨_,List.getElem?_eq_getElem (by rw [← sc.count]; exact li)⟩
  have total : _root_.bald_layout_bin_merge_dedup.bytesFrom size 0 taken.val.length < 2^27 := by
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg List.sum ?_)) sc.bytes
    rw [sc.count]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map,List.getElem?_map]
    by_cases li : i < hs.length
    · rw [List.getElem?_range li,List.getElem?_eq_getElem li]
      simp only [Option.map_some,Nat.zero_add,size,(knows.header (List.getElem?_eq_getElem li)).1]
    · rw [List.getElem?_eq_none (by simpa using li),List.getElem?_eq_none (by simpa using li)]; rfl
  have low : ∀ al ∈ names.sec_align.val, al.val < 2^32 := fun a ma => by
    rw [knows.sec_align] at ma
    obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ma
    exact (sc.headers h mh).2
  have many : index.val.length = taken.val.length := by
    have := congrArg List.length indexed
    simp only [List.length_map] at this
    rw [this,knows.size,sc.count]
  have of_vec {α : Type} {v : alloc.vec.Vec α} {k : Nat} (eq : v.val.length = k) : v.deref.val.length = k := by rw [_root_.bald_layout_bin_merge_dedup.read_vec]; exact eq
  have m : _root_.bald_layout_bin_merge_dedup.Merging files taken ⟨index,names.sec_align.deref,names.merge_data.deref⟩ scans size := by
    refine ⟨fun i li => ?_,fun i s hs_ => ?_,many,of_vec (by rw [knows.sec_align,List.length_map,sc.count]),of_vec (by rw [knows.datas,List.length_map,sc.count]),lt,by simpa only [_root_.bald_layout_bin_merge_dedup.read_vec] using knows.powers fit,fun i li => ?_⟩
    · obtain ⟨h,hi⟩ := at_ i li
      obtain ⟨id,strings,unit,h1,h2,_,h4,_⟩ := sc.each i h hi
      exact ⟨id,h.data,strings,unit,h1,by rw [_root_.bald_layout_bin_merge_dedup.read_vec,knows.datas,List.getElem?_map,hi]; rfl,h2,by simp only [size,(knows.header hi).1],h4⟩
    · obtain ⟨h,hi⟩ := at_ i (List.getElem?_eq_some_iff.mp hs_).1
      obtain ⟨id,_,_,h1,_,_,_,z,h5⟩ := sc.each i h hi
      rw [hs_] at h1
      cases h1
      exact ⟨z,h5⟩
    · have : size i ≤ _root_.bald_layout_bin_merge_dedup.bytesFrom size 0 taken.val.length := by
        have := List.single_le_sum (l := (List.range taken.val.length).map fun j => size (0 + j)) (fun _ _ => Nat.zero_le _) (size i) (List.mem_map.mpr ⟨i,List.mem_range.mpr li,by rw [Nat.zero_add]⟩)
        exact this
      omega
  have groups := _root_.bald_layout_bin_merge_dedup.dedup_grouped_sound hashable par2 par4 storage files taken names representatives index indexed every scans size m total low knows.counts _ run2 _ rfl _ run2' _ rfl
  have every' : representatives.val.length = hs.length := by rw [every,sc.count]
  have filled : ∀ data ∈ names.merge_data.val, data.val ≠ [] := fun d md => by
    rw [knows.datas] at md
    obtain ⟨h,mh,rfl⟩ := List.mem_map.mp md
    exact (fit h mh).2.2.1
  have made := _root_.bald_layout_bin_merge_dedup.leaves_of_groups m groups every self indexed knows.known (fun i li => by
      obtain ⟨h,hi⟩ := at_ i li
      obtain ⟨ni,most,h1,h2,h3⟩ := knows.most i h hi
      exact ⟨h.align,ni,most,(knows.header hi).2,h1,h2,h3⟩)
    (P := CutOf (τ := τ) names shape fun _ => true) (fun i r hr => by
      obtain ⟨h,hi⟩ := at_ i (by rw [← every]; exact (List.getElem?_eq_some_iff.mp hr).1)
      obtain ⟨_,_,_,_,_,h3,h4,_⟩ := sc.each i h hi
      unfold CutOf
      rw [self i r hr,(knows.header hi).1,h3]
      exact h4) (used := Used (τ := τ) names shape (fun _ => true) dd.frag_table_sections.val) (by rw [groups.sections]; exact free)
  have handed := handed_of_grouped (T := T) (out := out) (most := most) thirty m same2 groups every self indexed knows.known low filled knows.metadata knows.aligns knows.differ knows.flat knows.pow
    table (by have := knows.few; omega) fine small bound
  have routes := routes_of_grouped thirty m same2 groups every self indexed knows.known filled
  have held : dd.frag_tables.val.length = representatives.val.length := by obtain ⟨_,routed,_⟩ := groups.rows; exact routed.many
  exact merged_of_route selects scanned tidy knows fit (fun i r h hr hi => ⟨h,by rw [self i r hr]; exact hi,rfl⟩) every' (SHARDS := SHARDS) (by rw [thirty]; exact made)
    same2 context plain default_ still (fun x mx => by rw [groups.now] at mx; exact (List.mem_replicate.mp mx).2) (by rw [groups.now,held,List.length_replicate]) handed
    (ready (by rw [inputs_,← long,← sc.count]; exact routes)) run3 collected copied accepted laid once (parts hs long named.reads) b mixes joined place_

#print axioms merged_of_calls
#print axioms merged_of_grouped_calls
end bald_layout_bin_merge_finish
