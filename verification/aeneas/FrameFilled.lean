import FrameBody
import FrameLists

/-! From what `write_eh_frame` leaves in the file ([FrameBody](FrameBody.lean)) to what the claim reads from it: the records one after another up to an end mark,
each back to its header, and the search table with their rows in order. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case)
open SystemLink.Frames (Piece Laid total Step)
open SystemLink.Stages (Back Backs Held Span spans ordered Disjoint Described Listing Filled Header Starts lists_of_filled)
open FrameCopied (Region)
open FrameBody (Frag Rows numbers)
namespace FrameFilled

/-- The records that the writer left, each at its place in the file and in memory. -/
def Parts (c : Case) (base p : Nat) (S : Frag → List Std.U8 → Prop) (frags : List Frag) : Prop :=
  ∀ f ∈ frags, ∃ o, S f o ∧ o.length = f.len.val ∧ Region c (base+f.out_off.val) (p+f.out_off.val) o

/-- Record `f` is what the claim calls `x`: what `S` says about its bytes and those of the other records gives a header or a description. -/
structure Record (c : Case) (base p : Nat) (S : Frag → List Std.U8 → Prop) (new : Frag → Rows) (frags : List Frag) (f : Frag) (x : Piece) : Prop where
  size : x.size = f.len.val
  step : Parts c base p S frags → Step c.bytes p base (p+f.out_off.val) x ∧ Back c.bytes p (p+f.out_off.val) x
  rows : numbers (new f) = (spans [x]).map Span.row
  fixed : c.constant (base+f.out_off.val) f.len.val 4 = true

/-- The records lie one after another from the start of the section on. -/
def Lined : Nat → List Frag → Prop
  | _, [] => True
  | n, f :: fs => f.out_off.val = n ∧ Lined (n+f.len.val) fs

theorem lined_at {c : Case} {base p : Nat} {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {all : List Frag} : ∀ {fs : List Frag} {xs : List Piece} {n : Nat}, Lined n fs →
    List.Forall₂ (Record c base p S new all) fs xs → ∀ i (h : i < fs.length), fs[i].out_off.val = n+total (xs.take i)
  | f :: fs, x :: xs, n, lined, .cons r rest, 0, _ => by simpa [total] using lined.1
  | f :: fs, x :: xs, n, lined, .cons r rest, i+1, h => by
    have := lined_at lined.2 rest i (by simpa using h)
    simp only [List.getElem_cons_succ,this,List.take_succ_cons,total,List.map_cons,List.sum_cons,r.size]; omega

theorem rows_of {c : Case} {base p : Nat} {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {all : List Frag} : ∀ {fs : List Frag} {xs : List Piece},
    List.Forall₂ (Record c base p S new all) fs xs → numbers (fs.flatMap new) = (spans xs).map Span.row
  | _, _, .nil => rfl
  | f :: fs, x :: xs, .cons r rest => by
    have split : spans (x :: xs) = spans [x] ++ spans xs := SystemLink.Stages.spans_append [x] xs
    rw [split,List.map_append,← r.rows,← rows_of rest]
    simp [numbers]

/-- The table that the writer sorted has the rows of `ordered`. -/
theorem table_ordered {xs : List Piece} {table rows : Rows} (is : numbers rows = (spans xs).map Span.row)
    (perm : table.Perm rows) (strict : table.Pairwise fun a b => a.1.val < b.1.val) : numbers table = (ordered (spans xs)).map Span.row := by
  have sorted : ((ordered (spans xs)).map Span.row).Pairwise fun a b => a.1 ≤ b.1 := by
    rw [List.pairwise_map]
    exact (List.pairwise_mergeSort (le := fun s t : Span => decide (s.code ≤ t.code)) (fun a b c x y => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (spans xs)).imp fun h => by simpa [Span.row] using h
  have mine : (numbers table).Pairwise fun a b => a.1 < b.1 := by unfold numbers; rw [List.pairwise_map]; exact strict
  have same : (numbers table).Perm ((ordered (spans xs)).map Span.row) :=
    ((perm.map _).trans (.of_eq is)).trans ((List.mergeSort_perm _ _).map _).symm
  refine same.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) (fun a b ma mb h k => ?_) (mine.imp Nat.le_of_lt) sorted
  by_contra ne
  have mb' := same.mem_iff.mpr mb
  have : ∀ {l : List SystemLink.Unwind.Row}, l.Pairwise (fun a b => a.1 < b.1) → a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
    intro l pl ha hb e
    induction l with
    | nil => cases ha
    | cons y l ih =>
      rw [List.pairwise_cons] at pl
      rcases List.mem_cons.mp ha with e1 | ha' <;> rcases List.mem_cons.mp hb with e2 | hb'
      · rw [e1,e2]
      · have := pl.1 _ hb'; rw [← e1] at this; omega
      · have := pl.1 _ ha'; rw [← e2] at this; omega
      · exact ih pl.2 ha' hb'
  exact ne (this mine ma mb' (Nat.le_antisymm h k))

/-- **The section is what the claim reads.** `region` says that the loader maps the section where the file has it. -/
theorem filled {c : Case} {base p : Nat} {body : List Std.U8} (region : Region c base p body) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {frags : List Frag} {xs : List Piece}
    (records : List.Forall₂ (Record c base p S new frags) frags xs) (lined : Lined 0 frags) (length : body.length = total xs+4)
    (bytes : ∀ f ∈ frags, S f ((body.drop f.out_off.val).take f.len.val)) (mark : ∀ k, total xs ≤ k → k < body.length → body[k]? = some 0#u8) :
    Laid c.bytes p base p xs ∧ Backs c.bytes p p xs ∧ Held c base p (total xs+4) ∧ Parts c base p S frags := by
  have count := records.length_eq
  have at_ (i : Nat) (h : i < frags.length) : frags[i].out_off.val = total (xs.take i) := by simpa using lined_at lined records i h
  have each (i : Nat) (h : i < frags.length) : Record c base p S new frags frags[i] (xs[i]'(by omega)) := by
    have := (List.forall₂_iff_get.mp records).2 i h (by omega)
    simpa using this
  have inside (i : Nat) (h : i < frags.length) : frags[i].out_off.val+frags[i].len.val ≤ total xs := by
    have split := congrArg total (List.take_append_drop i xs)
    have one : total (xs[i]'(by omega) :: xs.drop (i+1)) = (xs[i]'(by omega)).size+total (xs.drop (i+1)) := by unfold total; rw [List.map_cons,List.sum_cons]
    rw [List.drop_eq_getElem_cons (by omega),SystemLink.Stages.total_append,one] at split
    rw [at_ i h,← (each i h).size]; omega
  have parts : Parts c base p S frags := by
    intro f m
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
    have := inside i h
    exact ⟨_,bytes _ m,by rw [List.length_take,List.length_drop]; omega,FrameLists.part region (by omega) (each i h).fixed⟩
  have both (i : Nat) (h : i < xs.length) : Step c.bytes p base (p+total (xs.take i)) xs[i] ∧ Back c.bytes p (p+total (xs.take i)) xs[i] := by
    rw [← at_ i (by omega)]; exact (each i (by omega)).step parts
  have whole := SystemLink.Stages.near_inside (region.near 0 body.length (by omega))
  refine ⟨SystemLink.Frames.laid_of_steps xs p (fun i h => (both i h).1) ?_ (by omega),SystemLink.Stages.backs_of_each xs p fun i h => (both i h).2,length ▸ region.held,parts⟩
  have zeros : (body.drop (total xs)).take 4 = [0#u8,0#u8,0#u8,0#u8] := by
    refine List.ext_getElem (by simp; omega) fun k h h' => ?_
    have small : k < 4 := by simpa using h'
    have := mark (total xs+k) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at this
    simp only [List.getElem_take,List.getElem_drop,this]
    match k, small with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rw [region.reads _ 4 (by omega),zeros]; rfl

/-- What the finished file does with the two sections, beside holding the bytes: the loader maps `.eh_frame` where `Region` says, and the program header for
the search table names `.eh_frame_hdr`. -/
structure Mapped (c : Case) (base p size hdr at_ rows : Nat) : Prop where
  near : ∀ k m, k+m ≤ size → c.near (base+k) m = some (p+k)
  still : ∀ k m, k+m ≤ size → c.file.still (base+k) m = true
  fixed : c.constant base size 4 = true
  machine : c.view.machine = .x86
  header : c.options.frameHeader = true → ∃ s, c.view.segments.find? (·.kind == 0x6474e550) = some s ∧ s.vaddr = hdr ∧ c.near s.vaddr s.filesz = some at_ ∧ 12+8*rows ≤ s.filesz

section
open FrameSections (bytes place)
open FrameStored (IsFile)
open bald_output_apply_eh (write_eh_frame)
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]

/-- **After `write_eh_frame`, the condition of the claim holds**, if each record is what the claim calls it (`Record`). `list` says at which addresses the
records of the inputs are, and `has` that they are among those of the section. -/
theorem filled_lists {par : bald_par.Par} {cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := σ)} {preserve : Bool} {out image : FrameSections.Image}
    {files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := σ))} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)}
    {osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := σ)} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (given : FrameBody.Given par cache out files layout osec hdr c) {S : Frag → List Std.U8 → Prop} {new : Frag → Rows} {wrong : Frag → Prop} {own : List Frag}
    (asked : FrameBody.Asked layout c own S new wrong) (owned : FrameBody.Own layout osec c.layout.eh.frags.val own S new)
    (low : osec.addr.val+layout.eh.base.val < 2^63 ∧ hdr.addr.val+4 < 2^63 ∧ ∀ r ∈ (c.layout.eh.frags.val ++ own).flatMap new, r.1.val < 2^63 ∧ r.2.val < 2^63)
    (ran : write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) {cs : Case} (file : IsFile cs.bytes (bytes image))
    (mapped : Mapped cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) layout.eh.size.val hdr.addr.val (place hdr) layout.eh.fde_count.val)
    {xs : List Piece} (records : List.Forall₂ (Record cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) S new (c.layout.eh.frags.val ++ own)) (c.layout.eh.frags.val ++ own) xs)
    (lined : Lined 0 (c.layout.eh.frags.val ++ own)) (length : layout.eh.size.val = total xs+4) (disjoint : Disjoint (spans xs)) {l : Listing} {ds : List Described}
    (list : l.length = ds.length) (written_ : Parts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) S (c.layout.eh.frags.val ++ own) → ∀ x ∈ ds.zip l, Listing.written cs x.1 x.2 = true)
    (has : ∀ x ∈ ds.zip l, ∃ code, Listing.codeOf cs x.1 = some code ∧ ⟨code,x.1.size,x.2⟩ ∈ spans xs)
    (starts : cs.options.static = true → ∀ x ∈ cs.present, SystemLink.Frames.named (cs.data x.1) = true →
      Starts cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) xs (ds.zip l) x.1 x.2) : l.Lists cs ds := by
  obtain ⟨body,table,size,holds,each,zeros,perm,strict,tabled,_,_⟩ := FrameBody.body_written given asked owned low ran
  have region : Region cs (osec.addr.val+layout.eh.base.val) (place osec+layout.eh.base.val) body :=
    ⟨fun k m le => mapped.near k m (by omega),fun k m le => mapped.still k m (by omega),
      fun k lt => file _ _ (holds k _ (List.getElem?_eq_getElem lt)),by rw [size]; exact mapped.fixed⟩
  have count := records.length_eq
  have at_ (i : Nat) (h : i < (c.layout.eh.frags.val ++ own).length) : ((c.layout.eh.frags.val ++ own)[i]).out_off.val = total (xs.take i) := by simpa using lined_at lined records i h
  obtain ⟨laid,backs,held,parts⟩ := filled region records lined (by omega) each fun k ge lt => zeros k (by omega) fun f m inside => by
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
    have r := (List.forall₂_iff_get.mp records).2 i h (by omega)
    simp only [List.get_eq_getElem] at r
    have split := congrArg total (List.take_append_drop i xs)
    have one : total (xs[i]'(by omega) :: xs.drop (i+1)) = (xs[i]'(by omega)).size+total (xs.drop (i+1)) := by unfold total; rw [List.map_cons,List.sum_cons]
    rw [List.drop_eq_getElem_cons (by omega),SystemLink.Stages.total_append,one,r.size] at split
    have := at_ i h
    omega
  have rows := rows_of records
  have many : (spans xs).length = layout.eh.fde_count.val := by
    rw [← asked.count]; simpa [numbers] using (congrArg List.length rows).symm
  refine lists_of_filled list ⟨laid,backs,held,disjoint,written_ parts,has⟩ (fun wanted => ?_) starts
  obtain ⟨s,segment,isHdr,near,room⟩ := mapped.header wanted
  refine ⟨mapped.machine,s,_,osec.addr.val+layout.eh.base.val,segment,near,by rw [many]; exact room,?_⟩
  rw [isHdr,← table_ordered rows perm strict]
  exact tabled _ file
end

#print axioms filled_lists
#print axioms filled
#print axioms table_ordered
end FrameFilled
