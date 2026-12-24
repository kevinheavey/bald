import MergeShard
import MergeExpand

/-! From the shards of all merged sections back to one section. The result of
each fragment names its place among what its shard keeps, and the section's
table has that place. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_shard bald_layout_merge_types
variable {σ : Type} [Foreign σ]

/-- What `merge_shard` leaves in each shard (`merge_shard_sound`), and the limit that Bald checks. -/
structure Shards {M K : Type} {n : Std.Usize} (i : ShardInputs n) (words : List Nat) (limit : Nat)
    (Place : Share → Owned K → FragScan → Nat → Bool → Prop) (Holds : M → Nat → List (Owned K) → Prop) (count : Nat) where
  state : Nat → M
  ends : Nat → List Std.U64
  aligns : Nat → List Std.U64
  cost : Nat → Nat → Nat
  each : ∀ sh : Std.Usize, sh.val < count →
    Upto i sh words limit (cost sh.val) Place Holds i.tables.val.length (ends sh.val) (aligns sh.val) (state sh.val)
  fits : ∀ sh < count, ∀ top ∈ ends sh, top.val < limit

theorem shares_rest {M K : Type} {n : Std.Usize} {i : ShardInputs n} {words : List Nat} {limit count : Nat}
    {Place : Share → Owned K → FragScan → Nat → Bool → Prop} {Holds : M → Nat → List (Owned K) → Prop}
    (small : count ≤ Std.Usize.max) (s : Shards i words limit Place Holds count) : ∃ kept : Nat → Nat → List (Owned K),
      (∀ sh < count, ∀ (v : Nat) (top : Std.U64), (s.ends sh)[v]? = some top → Book (kept sh v) top.val) ∧
      ∀ sh : Std.Usize, sh.val < count → ∀ (j : Nat) (x : Share), j < i.tables.val.length → Takes i sh j x → (∃ top, (s.ends sh.val)[x.output]? = some top) →
        Found (Place x) x.own.val (words.drop x.start) (kept sh.val x.output) := by
  have one (sh v : Nat) : ∃ kept : List (Owned K), ∀ us : Std.Usize, us.val = sh → sh < count → ∀ top, (s.ends sh)[v]? = some top →
      Book kept top.val ∧ ∀ j < i.tables.val.length, ∀ x, Takes i us j x → x.output = v → Found (Place x) x.own.val (words.drop x.start) kept := by
    by_cases lt : sh < count
    · cases here : (s.ends sh)[v]? with
      | none => exact ⟨[],fun _ _ _ top no => by simp at no⟩
      | some top =>
        let us : Std.Usize := Usize.ofNatCore sh (by scalar_tac)
        have val : us.val = sh := by simp [us]
        have up := s.each us (by rw [val]; exact lt)
        rw [val] at up
        obtain ⟨kept,book,_,all⟩ := up.found v top here (s.fits sh lt top (List.mem_of_getElem? here))
        refine ⟨kept,fun us' eq _ top' eq' => ?_⟩
        cases eq'
        obtain rfl : us' = us := UScalar.eq_of_val_eq (eq.trans val.symm)
        exact ⟨book,all⟩
    · exact ⟨[],fun _ _ lt' => absurd lt' lt⟩
  choose kept all using one
  refine ⟨kept,fun sh lt v top here => ?_,fun sh lt j x inside takes ⟨top,here⟩ => ?_⟩
  · exact (all sh v (Usize.ofNatCore sh (by scalar_tac)) (by simp) lt top here).1
  · exact (all sh.val x.output sh rfl lt top here).2 j inside x takes rfl

/-- A shard's fragments lie between two offsets of the scan. -/
theorem shard_part_sound {n : Std.Usize} (scans : Slice (ScanSec n)) (sec sh : Std.Usize) :
    Gives (shard_part scans sec sh) fun r => ∃ (s : ScanSec n) (off next : Std.U32), scans.val[sec.val]? = some s ∧ s.offsets.val[sh.val]? = some off ∧
      s.offsets.val[sh.val + 1]? = some next ∧ off.val ≤ next.val ∧ next.val ≤ s.frags.val.length ∧
      r.1.val = (s.frags.val.drop off.val).take (next.val - off.val) ∧ r.2.1 = s.long ∧ r.2.2.val = off.val := by
  unfold shard_part ScanSec.shard
  refine Gives.step fun s s_ => ?_
  have s_ := at_slice s s_
  refine Gives.step fun own own_ => ?_
  obtain ⟨off,off_,own_⟩ := bound own_
  have off_ := at_array off off_
  simp only [lift,bind_ok] at own_
  have own_ : ∃ next : Std.U32, s.offsets.val[sh.val + 1]? = some next ∧ core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice FragScan) s.frags {start := UScalar.cast .Usize off, «end» := UScalar.cast .Usize next} = ok own := by
    have inside : sh.val + 1 ≤ Std.Usize.max := by
      by_contra no
      have := (List.getElem?_eq_some_iff.mp off_).1
      have := s.offsets.property
      scalar_tac
    obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize sh 1#usize (by simpa using inside)
    simp only [run,wraps,bind_ok] at own_
    obtain ⟨next,next_,own_⟩ := bound own_
    have next_ := at_array next next_
    rw [sum] at next_
    exact ⟨next,next_,own_⟩
  obtain ⟨next,next_,own_⟩ := own_
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at own_
  split at own_
  swap
  · simp at own_
  rename_i fits
  have fits : off.val ≤ next.val ∧ next.val ≤ s.frags.val.length := by simpa [UScalar.le_equiv,small_size] using fits
  have own_ := (show _ = own by simpa using own_)
  refine Gives.step fun again same => ?_
  have same := at_array again same
  rw [off_] at same
  cases same
  simp only [lift,bind_ok]
  refine Gives.ret ⟨s,off,next,s_,off_,next_,fits.1,fits.2,?_,rfl,small_size off⟩
  dsimp only
  rw [← own_]
  simp only [Slice.from_val,List.slice,small_size]

/-- What a result says about its fragment. `tag` marks the fragment that owns the place. -/
def Placed_ {K : Type} (stands : K → Bytes → Prop) (tag limit align : Nat) (bytes : Bytes) (w : Nat) (kept : List (Owned K)) : Prop :=
  ∃ (out : Nat) (owned : Bool), w = out + (if owned then tag else 0) ∧ out < limit ∧ Rests stands kept align bytes out

/-- `exact_rests` and `hashed_rests` for one section: from the results of its shards to those of its fragments. -/
def Rule {K : Type} {n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (P : Owned K → FragScan → Nat → Bool → Prop)
    (Q : Nat → FragStage → Nat → List (Owned K) → Prop) : Prop :=
  ∀ (words : List Nat) (after : Nat → List (Owned K)), (∀ f ∈ st, ∃ own out, Sliced sec st g words (g f) own out ∧ Found P own out (after (g f))) →
    ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∀ (w : Nat) (off : Std.U32), sec.offsets.val[g f]? = some off →
      words[off.val + before g st (g f) k]? = some w → Q k f w (after (g f))

theorem section_rests {M K : Type} {n : Std.Usize} {i : ShardInputs n} {words : List Nat} {limit count : Nat}
    {Place : Share → Owned K → FragScan → Nat → Bool → Prop} {Holds : M → Nat → List (Owned K) → Prop} (s : Shards i words limit Place Holds count)
    {kept : Nat → Nat → List (Owned K)} (rest : ∀ sh : Std.Usize, sh.val < count → ∀ (j : Nat) (x : Share), j < i.tables.val.length → Takes i sh j x →
      (∃ top, (s.ends sh.val)[x.output]? = some top) → Found (Place x) x.own.val (words.drop x.start) (kept sh.val x.output))
    {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g) (small : count ≤ Std.Usize.max) (shards : ∀ f ∈ st, g f < count)
    {P : Owned K → FragScan → Nat → Bool → Prop} {Q : Nat → FragStage → Nat → List (Owned K) → Prop} (rule : Rule sec st g P Q)
    {j v : Nat} {first : Std.Usize} {id : MergeInputId} (inside : j < i.tables.val.length) (id_ : i.tables.val[j]? = some id)
    (scan_ : i.scans.val[place id]? = some sec) (first_ : i.starts.val[j]? = some first)
    (takes : ∀ sh : Std.Usize, sh.val < count → ∃ x, Takes i sh j x ∧ x.output = v ∧ Place x = P ∧ ∃ top, (s.ends sh.val)[v]? = some top)
    (k : Nat) (f : FragStage) (at_ : st[k]? = some f) (w : Nat) (off : Std.U32) (offset : sec.offsets.val[g f]? = some off)
    (word : words[first.val + (off.val + before g st (g f) k)]? = some w) : Q k f w (kept (g f) v) := by
  refine rule (words.drop first.val) (fun sh => kept sh v) (fun f mf => ?_) k f at_ w off offset (by rw [List.getElem?_drop]; exact word)
  have lt := shards f mf
  let us : Std.Usize := Usize.ofNatCore (g f) (by scalar_tac)
  have val : us.val = g f := by simp [us]
  obtain ⟨x,t,out,same,top⟩ := takes us (by omega)
  have found := rest us (by omega) j x inside t (by rw [out]; exact top)
  obtain ⟨id',first',offset',_,h1,h2,h3,h4,h5,_⟩ := t
  rw [id_] at h1; cases h1
  rw [first_] at h4; cases h4
  obtain ⟨s',a,b,p1,p2,p3,le,most,own,long,offs⟩ := shard_part_sound _ _ _ _ h3
  rw [h2,scan_] at p1; cases p1
  rw [val] at p2 p3
  refine ⟨_,_,sliced good (words.drop first.val) mf p2 p3 most,?_⟩
  rw [← own,← same,← val,← out]
  intro c r w' one two
  refine found c r w' one ?_
  have lt' := (List.getElem?_eq_some_iff.mp two).1
  rw [List.length_take] at lt'
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,List.getElem?_drop] at two
  rw [List.getElem?_drop,h5,← two]
  congr 1
  dsimp only at offs
  omega

/-- The rule for tables that compare bytes. -/
theorem exact_rule {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (filled : ∀ f ∈ st, 0 < f.len.val) (data : Slice Std.U8) (align : Nat) :
    Rule sec st g (PlacedExact data sec.long align) fun k f w kept => Placed_ (fun k b => k = b) (2^32) (2^32) align (fragment data st k f) w kept := by
  intro words after found k f at_ w off offset word
  exact exact_rests good filled data align words after found k f at_ w off offset word

theorem hashed_rule {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    (data : Slice Std.U8) {strings hash2 scanned : Bool} {u : Nat} (cut : Cut data.val strings u hash2 st data.val.length)
    (both : scanned = true → hash2 = true) (align : Nat) :
    Rule sec st g (Placed scanned data sec.long align) fun k f w kept => Placed_ HashOf (2^31) (2^31) align (fragment data st k f) w kept := by
  intro words after found k f at_ w off offset word
  exact hashed_rests good data cut both align words after found k f at_ w off offset word

/-! ## The rows of the section's table -/

/-- Row k of a table starts and ends as fragment k does, and lies `out` bytes behind the shard's base. -/
structure RowAt (st : List FragStage) (g : FragStage → Nat) (k : Nat) (f : FragStage) (row : MergeFrag) (base out : Nat) : Prop where
  start : row.in_off.val = startOf st k
  length : row.len = f.len
  shard : row.shard.val = g f
  place : row.out_off.val = out + base

theorem rebased_shard {shards : Std.Usize} (o : OrderedFrag) (word : Std.U32) (bases : Array Std.U32 shards) (small : o.shard.val < 256) :
    Gives (rebased o word bases) fun row => row.shard.val = o.shard.val := by
  unfold rebased
  simp only [result_owned,lift,bind_ok]
  refine Gives.step fun _ _ => ?_
  try refine Gives.step (m := (_ + _ : Result _)) fun _ _ => ?_
  refine Gives.ret ?_
  dsimp only
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

/-- A table that is expanded with the bases of its shards, or with zeros. -/
theorem hashed_row {n shards : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} {results : List Std.U32}
    {bases : Array Std.U32 shards} {k : Nat} {f : FragStage} {row : MergeFrag} (few : g f < 256)
    (made : RowOf sec st g results (fun o t => rebased o t bases) k f row) {words : List Nat} {first : Nat}
    (same : ∀ (r : Nat) (t : Std.U32), results[r]? = some t → words[first + r]? = some t.val)
    {Q : Nat → Prop} (rest : ∀ (w : Nat) (off : Std.U32), sec.offsets.val[g f]? = some off → words[first + (off.val + before g st (g f) k)]? = some w →
      ∃ (out : Nat) (owned : Bool), w = out + (if owned then 2^31 else 0) ∧ out < 2^31 ∧ Q out)
    {base : Std.U32} (at_ : bases.val[g f]? = some base) (room : ∀ out, Q out → out + base.val < 2^32) :
    ∃ out, Q out ∧ RowAt st g k f row base.val out := by
  obtain ⟨o,t,off,run,here,shard,start,length,offset,record⟩ := made
  obtain ⟨out,owned,tag,small,q⟩ := rest t.val off offset (by rw [← record]; exact same _ t here)
  obtain ⟨a,b,c,_⟩ := rebased_sound o t bases out owned small tag base (by rw [shard]; exact at_) (room out q) row run
  exact ⟨out,q,by rw [a]; exact start,by rw [b]; exact length,(rebased_shard o t bases (by omega) row run).trans shard,c⟩

/-- A table of exact results. The caller adds the bases. -/
theorem exact_row {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} {results : List ExactResult}
    {k : Nat} {f : FragStage} {row : MergeFrag} (few : g f < 256) (made : RowOf sec st g results (fun o t => exact_fragment o t) k f row)
    {words : List Nat} {first : Nat} (same : ∀ (r : Nat) (t : ExactResult), results[r]? = some t → words[first + r]? = some t.1.val)
    {Q : Nat → Prop} (rest : ∀ (w : Nat) (off : Std.U32), sec.offsets.val[g f]? = some off → words[first + (off.val + before g st (g f) k)]? = some w →
      ∃ (out : Nat) (owned : Bool), w = out + (if owned then 2^32 else 0) ∧ out < 2^32 ∧ Q out) :
    ∃ out, Q out ∧ RowAt st g k f row 0 out := by
  obtain ⟨o,t,off,run,here,shard,start,length,offset,record⟩ := made
  obtain ⟨out,owned,tag,small,q⟩ := rest t.1.val off offset (by rw [← record]; exact same _ t here)
  obtain ⟨a,b,c,_,d⟩ := exact_sound o t out owned small tag (by omega) row run
  exact ⟨out,q,by rw [a]; exact start,by rw [b]; exact length,d.trans shard,c⟩

#print axioms shares_rest
#print axioms section_rests
#print axioms exact_rule
#print axioms hashed_rule
#print axioms hashed_row
#print axioms exact_row
end bald_layout_bin_merge_dedup
