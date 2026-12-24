import MergeDeduped

/-! The rows of the tables that `dedup_named` or `finish_merge_dedup` expands. Each row of a table has the place where its shard keeps the
bytes of the fragment, relative to the base of the shard. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard bald_layout_merge_types
variable {σ : Type} [Foreign σ]

/-- Table `j` belongs to this section, with this scan, name, alignment and start. -/
structure TableAt {n : Std.Usize} (i : ShardInputs n) (names j : Nat) (id : MergeInputId) (sec : ScanSec n) (first : Std.Usize) (ni : MergeNameId) (align : Std.U64) : Prop where
  owner : i.tables.val[j]? = some id
  scan : i.scans.val[place id]? = some sec
  start : i.starts.val[j]? = some first
  name_ : i.names.val[place id]? = some ni
  known : ni.val < names
  align_ : i.aligns.val[place id]? = some align

/-- What the shards keep of each name, and the word of each fragment. -/
theorem left_rests {K : Type} {n : Std.Usize} {i : ShardInputs n} {shards : List ShardDedup} {words : List Nat} {limit count names total : Nat}
    {Place : Share → Owned K → FragScan → Nat → Bool → Prop} (left : Left shards i words limit Place count names) (small : count ≤ Std.Usize.max)
    (tops : ∀ s ∈ shards, ∀ top ∈ s.sizes.val, top.val < limit) (tabled : Tabled i count total) :
    ∃ kept : Nat → Nat → List (Owned K),
      (∀ sh < count, ∃ s, shards[sh]? = some s ∧ s.sizes.val.length = names ∧ s.aligns.val.length = names ∧
        ∀ (v : Nat) (top : Std.U64), s.sizes.val[v]? = some top → Book (kept sh v) top.val) ∧
      ∀ (j : Nat) (id : MergeInputId) (sec : ScanSec n) (first : Std.Usize) (ni : MergeNameId) (align : Std.U64), TableAt i names j id sec first ni align →
        ∀ (st : List FragStage) (g : FragStage → Nat), GoodScan sec st g → (∀ f ∈ st, g f < count) →
          (∀ f ∈ st, ∃ s most, shards[g f]? = some s ∧ s.aligns.val[ni.val]? = some most ∧ align.val ≤ most.val) ∧
          ∀ (P : Owned K → FragScan → Nat → Bool → Prop) (Q : Nat → FragStage → Nat → List (Owned K) → Prop), Rule sec st g P Q →
            (∀ x : Share, x.section.val = place id → x.long = sec.long → x.align = align → Place x = P) →
            ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∀ (w : Nat) (off : Std.U32), sec.offsets.val[g f]? = some off →
              words[first.val + (off.val + before g st (g f) k)]? = some w → Q k f w (kept (g f) ni.val) := by
  obtain ⟨size,left⟩ := left
  have one (sh : Nat) : ∃ (s : ShardDedup) (cost : Nat → Nat), ∀ us : Std.Usize, us.val = sh → sh < count → shards[sh]? = some s ∧ s.sizes.val.length = names ∧
      s.aligns.val.length = names ∧ Upto (M := Unit) i us words limit cost Place (fun _ _ _ => True) i.tables.val.length s.sizes.val s.aligns.val () := by
    by_cases lt : sh < count
    · obtain ⟨u,rfl⟩ : ∃ u : Std.Usize, u.val = sh := ⟨Usize.ofNatCore sh (by scalar_tac),by simp⟩
      obtain ⟨s,cost,h⟩ := left u lt
      refine ⟨s,cost,fun us eq _ => ?_⟩
      obtain rfl : us = u := UScalar.eq_of_val_eq eq
      exact h
    · exact ⟨⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,none⟩,fun _ => 0,fun _ _ lt' => absurd lt' lt⟩
  choose shard cost all using one
  have us (sh : Nat) (lt : sh < count) : ∃ us : Std.Usize, us.val = sh := ⟨Usize.ofNatCore sh (by scalar_tac),by simp⟩
  let s : Shards i words limit Place (fun (_ : Unit) _ _ => True) count :=
    { state := fun _ => (), ends := fun sh => (shard sh).sizes.val, aligns := fun sh => (shard sh).aligns.val, cost := cost
      each := fun sh lt => (all sh.val sh rfl lt).2.2.2
      fits := fun sh lt top mem => by
        obtain ⟨u,eq⟩ := us sh lt
        exact tops _ (List.mem_of_getElem? (all sh u eq lt).1) top mem }
  obtain ⟨kept,books,rest⟩ := shares_rest small s
  obtain ⟨share,takes,_⟩ := tabled_shares tabled small
  refine ⟨kept,fun sh lt => ?_,fun j id sec first ni align at_ st g good within => ⟨fun f mf => ?_,fun P Q rule same k f here w off offset word => ?_⟩⟩
  · obtain ⟨u,eq⟩ := us sh lt
    obtain ⟨h1,h2,h3,_⟩ := all sh u eq lt
    exact ⟨_,h1,h2,h3,fun v top here => books sh lt v top here⟩
  all_goals
    have inside : j < i.tables.val.length := (List.getElem?_eq_some_iff.mp at_.owner).1
    have mine (sh : Std.Usize) (lt : sh.val < count) : Takes i sh j (share sh.val j) ∧ (share sh.val j).output = ni.val ∧ (share sh.val j).section.val = place id ∧
        (share sh.val j).align = align := by
      have t := takes sh lt j inside
      have keep := t
      obtain ⟨id',first',off',ni',h1,h2,h3,h4,h5,h6,h7,h8⟩ := t
      rw [at_.owner] at h1; cases h1
      rw [h2,at_.name_] at h6; cases h6
      rw [h2,at_.align_] at h8
      exact ⟨keep,h7,h2,(Option.some.inj h8).symm⟩
  · have lt := within f mf
    obtain ⟨u,eq⟩ := us (g f) lt
    obtain ⟨t,out,_,al⟩ := mine u (by omega)
    obtain ⟨h1,_,_,up⟩ := all (g f) u eq lt
    obtain ⟨id',sec',first',a,b,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := share_inside t
    rw [at_.owner] at h2; cases h2
    rw [at_.scan] at h3; cases h3
    obtain ⟨off,next,o1,o2,o3⟩ := good.ends f mf
    rw [eq] at h5 h6
    rw [o1] at h5; cases h5
    rw [o2] at h6; cases h6
    obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mf
    have some_ := before_lt' (g := g) here
    have filled : (share u.val j).own.val ≠ [] := by
      intro no
      rw [no] at h11
      simp only [List.length_nil] at h11
      omega
    obtain ⟨most,m1,m2⟩ := up.align j inside _ t filled
    rw [out] at m1
    exact ⟨_,most,h1,m1,by rw [← al]; exact m2⟩
  · refine section_rests s rest good small within rule inside at_.owner at_.scan at_.start (fun sh lt => ?_) k f here w off offset word
    obtain ⟨t,out,sec_,al⟩ := mine sh lt
    obtain ⟨_,_,_,_,_,h2,h3,_,_,_,_,_,_,_,_,h12⟩ := share_inside t
    rw [at_.owner] at h2; cases h2
    rw [at_.scan] at h3; cases h3
    refine ⟨_,t,out,same _ sec_ h12 al,?_⟩
    have known : ni.val < (shard sh.val).sizes.val.length := by rw [(all sh.val sh rfl lt).2.1]; exact at_.known
    exact ⟨_,List.getElem?_eq_getElem known⟩

/-- A window reads the same words as the whole. -/
theorem window_reads {α : Type} (value : α → Nat) {all w : List α} {starts : List Std.Usize} {j : Nat} {first : Std.Usize} (window : ResultsOf all starts j w)
    (start : starts[j]? = some first) (r : Nat) (t : α) (at_ : w[r]? = some t) : (all.map value)[first.val + r]? = some (value t) := by
  obtain ⟨a,b,h1,_,rfl⟩ := window
  rw [start] at h1; cases h1
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_take] at lt
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop] at at_
  rw [List.getElem?_map,at_]
  rfl

/-- The rows of a table of the exact route. The finish adds the base of the shard to each. -/
theorem exact_rows {n : Std.Usize} {storage : bald_input_storage.LinkStorage} {scans : List (ScanSec n)} {exact : List ExactResult} {starts : List Std.Usize} {j : Nat}
    {id : MergeInputId} {t : Slice MergeFrag} (made : FromExact storage scans exact starts j id t) {sec : ScanSec n} (scan : scans[place id]? = some sec)
    {first : Std.Usize} (start : starts[j]? = some first) {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g) {Q : Nat → FragStage → Nat → Prop}
    (rest : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∀ (w : Nat) (off : Std.U32), sec.offsets.val[g f]? = some off →
      (exact.map (·.1.val))[first.val + (off.val + before g st (g f) k)]? = some w →
        ∃ (out : Nat) (owned : Bool), w = out + (if owned then 2^32 else 0) ∧ out < 2^32 ∧ Q k f out) :
    t.val.length = st.length ∧ ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row out, t.val[k]? = some row ∧ RowAt st g k f row 0 out ∧ Q k f out := by
  obtain ⟨sec',w,h1,window,ran⟩ := made
  rw [scan] at h1; cases h1
  obtain ⟨long,rows⟩ := expand_sound _ storage sec st g good w _ t ran
  refine ⟨long,fun k f at_ => ?_⟩
  obtain ⟨row,here,of⟩ := rows k f at_
  obtain ⟨out,q,place⟩ := exact_row (by have := good.shards f (List.mem_of_getElem? at_); omega) of
    (fun r t at_ => window_reads (fun x : ExactResult => x.1.val) window start r t at_) (rest k f at_)
  exact ⟨row,out,here,place,q⟩

theorem rebased_base {shards : Std.Usize} (o : OrderedFrag) (word : Std.U32) (bases : Array Std.U32 shards) :
    Gives (rebased o word bases) fun _ => ∃ base, bases.val[o.shard.val]? = some base := by
  unfold rebased
  simp only [result_owned,lift,bind_ok]
  refine Gives.step fun base base_ => fun _ _ => ⟨base,?_⟩
  exact at_array base base_

/-- The rows of a table of the hashed route, which has the bases of its shards already. -/
theorem hashed_rows {n shards : Std.Usize} {bases : Array Std.U32 shards} {storage : bald_input_storage.LinkStorage} {scans : List (ScanSec n)} {results : List Std.U32}
    {starts : List Std.Usize} {j : Nat} {id : MergeInputId} {t : Slice MergeFrag} (made : FromHashed bases storage scans results starts j id t) {sec : ScanSec n}
    (scan : scans[place id]? = some sec) {first : Std.Usize} (start : starts[j]? = some first) {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    {Q : Nat → FragStage → Nat → Prop}
    (rest : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∀ (w : Nat) (off : Std.U32), sec.offsets.val[g f]? = some off →
      (results.map (·.val))[first.val + (off.val + before g st (g f) k)]? = some w →
        ∃ (out : Nat) (owned : Bool), w = out + (if owned then 2^31 else 0) ∧ out < 2^31 ∧ Q k f out)
    (room : ∀ (k : Nat) (f : FragStage) (base : Std.U32), st[k]? = some f → bases.val[g f]? = some base → ∀ out, Q k f out → out + base.val < 2^32) :
    t.val.length = st.length ∧ ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ (row : MergeFrag) (base : Std.U32) (out : Nat), t.val[k]? = some row ∧
      bases.val[g f]? = some base ∧ RowAt st g k f row base.val out ∧ Q k f out := by
  obtain ⟨sec',w,h1,window,ran⟩ := made
  rw [scan] at h1; cases h1
  unfold expand_results at ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound (m := massert _) ran
  obtain ⟨long,rows⟩ := expand_sound _ storage sec st g good w _ t ran
  refine ⟨long,fun k f at_ => ?_⟩
  obtain ⟨row,here,of⟩ := rows k f at_
  obtain ⟨base,here'⟩ : ∃ base, bases.val[g f]? = some base := by
    obtain ⟨o,t,off,run,_,shard,_⟩ := of
    obtain ⟨base,is⟩ := rebased_base o t bases row run
    exact ⟨base,by rw [← shard]; exact is⟩
  obtain ⟨out,q,place⟩ := hashed_row (by have := good.shards f (List.mem_of_getElem? at_); omega) of
    (fun r t at_ => window_reads (fun x : Std.U32 => x.val) window start r t at_) (rest k f at_) here' (room k f base at_ here')
  exact ⟨row,base,out,here,here',place,q⟩

/-- The exact route: every row lies where its shard keeps the same bytes. -/
theorem exact_named {n : Std.Usize} {i : ShardInputs n} {shards : List ShardDedup} {exact : List ExactResult} {count names total : Nat} {data : Slice (Slice Std.U8)}
    (left : Left shards i (exact.map (·.1.val)) (2^32) (fun x => PlacedExact (bytesIn data x.section.val) x.long x.align.val) count names)
    (small : count ≤ Std.Usize.max) (tops : ∀ s ∈ shards, ∀ top ∈ s.sizes.val, top.val < 2^32) (tabled : Tabled i count total) :
    ∃ kept : Nat → Nat → List (Owned Bytes),
      (∀ sh < count, ∃ s, shards[sh]? = some s ∧ s.sizes.val.length = names ∧ s.aligns.val.length = names ∧
        ∀ (v : Nat) (top : Std.U64), s.sizes.val[v]? = some top → Book (kept sh v) top.val) ∧
      ∀ (j : Nat) (id : MergeInputId) (sec : ScanSec n) (first : Std.Usize) (ni : MergeNameId) (align : Std.U64), TableAt i names j id sec first ni align →
        ∀ (st : List FragStage) (g : FragStage → Nat), GoodScan sec st g → (∀ f ∈ st, g f < count) → (∀ f ∈ st, 0 < f.len.val) →
          (∀ f ∈ st, ∃ s most, shards[g f]? = some s ∧ s.aligns.val[ni.val]? = some most ∧ align.val ≤ most.val) ∧
          ∀ (storage : bald_input_storage.LinkStorage) (t : Slice MergeFrag), FromExact storage i.scans.val exact i.starts.val j id t →
            t.val.length = st.length ∧ ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row out, t.val[k]? = some row ∧ RowAt st g k f row 0 out ∧
              Rests (fun k b => k = b) (kept (g f) ni.val) align.val (fragment (bytesIn data (place id)) st k f) out := by
  obtain ⟨kept,books,all⟩ := left_rests left small tops tabled
  refine ⟨kept,books,fun j id sec first ni align at_ st g good within filled => ?_⟩
  obtain ⟨aligned,rest⟩ := all j id sec first ni align at_ st g good within
  refine ⟨aligned,fun storage t made => exact_rows made at_.scan at_.start good fun k f here w off offset word => ?_⟩
  exact rest _ _ (exact_rule good filled (bytesIn data (place id)) align.val) (fun x a b c => by rw [a,b,c]) k f here w off offset word

/-- The hashed route: the same, for a table with any bases that leave room for the shards. The bases of a table that is expanded
early are zero. -/
theorem hashed_named {n : Std.Usize} {i : ShardInputs n} {shards : List ShardDedup} {results : List Std.U32} {count names total : Nat} {data : Slice (Slice Std.U8)}
    {scanned : Bool} (left : Left shards i (results.map (·.val)) (2^31+1) (fun x => Placed scanned (bytesIn data x.section.val) x.long x.align.val) count names)
    (small : count ≤ Std.Usize.max) (tops : ∀ s ∈ shards, ∀ top ∈ s.sizes.val, top.val < 2^31+1) (tabled : Tabled i count total) :
    ∃ kept : Nat → Nat → List (Owned Hashes),
      (∀ sh < count, ∃ s, shards[sh]? = some s ∧ s.sizes.val.length = names ∧ s.aligns.val.length = names ∧
        ∀ (v : Nat) (top : Std.U64), s.sizes.val[v]? = some top → Book (kept sh v) top.val) ∧
      ∀ (j : Nat) (id : MergeInputId) (sec : ScanSec n) (first : Std.Usize) (ni : MergeNameId) (align : Std.U64), TableAt i names j id sec first ni align →
        ∀ (st : List FragStage) (g : FragStage → Nat), GoodScan sec st g → (∀ f ∈ st, g f < count) →
          ∀ (strings hash2 : Bool) (u : Nat), Cut (bytesIn data (place id)).val strings u hash2 st (bytesIn data (place id)).val.length → (scanned = true → hash2 = true) →
          (∀ f ∈ st, ∃ s most, shards[g f]? = some s ∧ s.aligns.val[ni.val]? = some most ∧ align.val ≤ most.val) ∧
          ∀ (m : Std.Usize) (bases : Array Std.U32 m) (storage : bald_input_storage.LinkStorage) (t : Slice MergeFrag),
            FromHashed bases storage i.scans.val results i.starts.val j id t →
            (∀ (sh : Nat) (s : ShardDedup) (top : Std.U64) (base : Std.U32), shards[sh]? = some s → s.sizes.val[ni.val]? = some top → bases.val[sh]? = some base →
              top.val + base.val < 2^32) →
            t.val.length = st.length ∧ ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ (row : MergeFrag) (base : Std.U32) (out : Nat), t.val[k]? = some row ∧
              bases.val[g f]? = some base ∧ RowAt st g k f row base.val out ∧
              Rests HashOf (kept (g f) ni.val) align.val (fragment (bytesIn data (place id)) st k f) out := by
  obtain ⟨kept,books,all⟩ := left_rests left small tops tabled
  refine ⟨kept,books,fun j id sec first ni align at_ st g good within strings hash2 u cut both => ?_⟩
  obtain ⟨aligned,rest⟩ := all j id sec first ni align at_ st g good within
  refine ⟨aligned,fun m bases storage t made room => hashed_rows made at_.scan at_.start good (fun k f here w off offset word => ?_) fun k f base here is out rests => ?_⟩
  · exact rest _ _ (hashed_rule good (bytesIn data (place id)) cut both align.val) (fun x a b c => by rw [a,b,c]) k f here w off offset word
  · obtain ⟨s,h1,h2,_,book⟩ := books (g f) (within f (List.mem_of_getElem? here))
    have known : ni.val < s.sizes.val.length := by rw [h2]; exact at_.known
    have := rests.below (book _ _ (List.getElem?_eq_getElem known))
    have := room _ s _ base h1 (List.getElem?_eq_getElem known) is
    omega

#print axioms exact_named
#print axioms hashed_named
#print axioms left_rests
#print axioms exact_rows
#print axioms hashed_rows
end bald_layout_bin_merge_dedup
