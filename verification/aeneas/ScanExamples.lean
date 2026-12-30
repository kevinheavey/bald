import DrainWitness
import TableWitness
import PairWitness
import TableWrites
import SeedRun
import PairLoads
import ScanHides

/-! The theorems about single steps of the archive search, applied to the small links of `ScanWitness` and `PairWitness`. So their assumptions
hold together. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served Place demands)

namespace ScanWitness
open DrainRun bald_resolve_extract_pipeline.bald_resolve_lazy_table

/-- `members_exact` for the first link: the archive member with name 1 is loaded, the other isn't. -/
theorem drained_members : giver ∈ [user, giver] ∧ other ∉ [user, giver] :=
  ⟨(drains_loads links (i := 2) (o := giver) rfl).mpr rfl, fun h => by
    have := (drains_loads links (i := 1) (o := other) rfl).mp h
    simp [flags] at this⟩

/-- The three files lie as in the command. -/
theorem laid : ScanStarts.Laid order.rank.val.length (fun _ => 4) archive spot where
  order i j hi hj := by
    rcases three_ hi with rfl | rfl | rfl <;> rcases three_ hj with rfl | rfl | rfl <;> simp [spot, Place.Lt]
  unit i j hi hj := by
    rcases three_ hi with rfl | rfl | rfl <;> rcases three_ hj with rfl | rfl | rfl <;> simp [spot]
  shelf i hi _ := by
    have : i = 0 ∨ i = 1 := by have : i + 1 < 3 := hi; omega
    rcases this with rfl | rfl
    · simp [archive, spot]
    · exact ⟨fun _ => rfl, fun _ => ⟨_, rfl, rfl⟩⟩
where
  three_ {i : Nat} (h : i < order.rank.val.length) : i = 0 ∨ i = 1 ∨ i = 2 := by have : i < 3 := h; omega

theorem placed_again : ScanVisits.Placed order (fun _ => 2) spot :=
  ScanSeat.placed_exact order_built laid fun i h => by rcases laid.three_ h with rfl | rfl | rfl <;> decide
theorem rows_there : ScanGrouped.Rows order := ScanSeat.order_rows order_built laid
theorem rows_again : ScanVisits.startOf order 2 = ScanVisits.startOf order 1 := ScanSeat.archive_rows order_built (by decide : 1 ≤ 2) (Nat.le_refl 2) (by decide) (first_.2.1.trans first_.2.2.symm)
theorem seated_again : Seated archives units place :=
  ScanSeat.seated_exact (pl := spot) order_built laid seated.members (built 0#u8 0#u8).within fun i o h => seat.file i o h

/-- The lookup of name 1 finds its entry. -/
theorem looked_up : bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.entry searched (0#u64) (1#u64) (1#usize) = ok (archives.entry 1) := by
  obtain ⟨r, run⟩ : ∃ r, bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.entry searched (0#u64) (1#u64) (1#usize) = ok r := by
    have zero : (UScalar.cast .Usize (0#u64) : Std.Usize) &&& searched.shard_mask = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp [searched])
    have shard : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) searched.shards (0#usize) = ok (part.shard.names.map TableLookup.moved) := by
      rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize, searched, vec]
    unfold bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.entry
    simp only [looks.lit 1 _ rfl, bind_ok, ite_true]
    unfold bald_resolve_extract_pipeline.bald_resolve_lazy_table.LazyTable.probe
    simp only [lift, bind_ok, zero, shard]
    have found := TableLookup.find_exact (1#u64) (1#usize) (1#u32) rfl part.shard.names
    generalize (part.shard.names.find? _).map _ = o at found
    cases o with
    | none => exact ⟨none, (Straight.pass found _).trans rfl⟩
    | some x => exact ⟨some ⟨x.ordinal, ()⟩, (Straight.pass found _).trans ((Straight.pass (x := (⟨x.ordinal, ()⟩ : EntryRef)) rfl _).trans rfl)⟩
  rw [run, TableLookup.lookup_exact looks 1 (n := 1#usize) rfl run]

/-- At the start, the queued reference of the named file still wants its member. -/
theorem still_wanted : ∃ i : Std.Usize, ask.wanted (table 0#u8 0#u8) (flags false false) = ok (some i) ∧ i.val = 2 := by
  have open_ : ¬Served [user] slot.demand := by rintro ⟨o, ho, x, hx, -⟩; cases List.mem_singleton.mp ho; cases hx
  obtain ⟨res, run, what, none_⟩ := DrainChoice.choice_exact (t := table 0#u8 0#u8) (e := ask) (live := [user]) (d := slot.demand) (starts_at.bytes 1 ask rfl) rfl rfl rfl (.inl rfl) rfl
    (m := mem 3#u32) rfl (flags false false) (by decide) (fun h => absurd h (by simp [flags, ProviderPick.number, mem])) fun h => (open_ h).elim
  rcases what with rfl | ⟨i, rfl, e⟩
  · exact (open_ (none_.mp rfl)).elim
  · exact ⟨i, run, e⟩

/-- A strong definition of name 1 raises its byte from 0 to 3. -/
theorem raised_byte : ∃ last : Std.U8, TableWrites.Writes [.StrongDef spelt] 0#u8 last ∧ last.val = 3 ∧ last.val = SeedNeeds.strongest [user, giver] 1 := by
  obtain ⟨r, run, three⟩ := TableWrites.promotion_exact 3 (by decide) (0#u8)
  have w : TableWrites.Writes [.StrongDef spelt] 0#u8 (r.getD 0#u8) := .raise (d := .Real) rfl run .done
  exact ⟨_, w, three, TableWrites.loaded_exact (live := [user]) (o := giver) (k := 1) w (by decide +kernel) (xs := [some (define 1)]) (.cons ⟨_, rfl, by decide⟩ .nil) (by decide)⟩

/-- `link_exact` for the first link: the reference of the named file is kept, and the drain loads the member with the name. -/
theorem seeded_link {o : Object} : o ∈ [user, giver] ↔ o ∈ [user] ++ [giver] := by
  obtain ⟨-, -, s', -, -, -, -, -, after⟩ := loads
  have unmet : ¬Served [user] slot.demand := by rintro ⟨o, ho, x, hx, -⟩; cases List.mem_singleton.mp ho; cases hx
  have stands : Stands archives [] place slot :=
    ⟨.inr ⟨0#usize, rfl⟩, rfl, rfl, rfl, .inl rfl, ⟨rfl, rfl⟩, ⟨mem 3#u32, rfl, by rw [gives_slot]; rfl⟩, fun h => by cases h⟩
  have kept : SeedRun.Kept (table 0#u8 0#u8) [slot] [slot] := by
    obtain ⟨b, run, why⟩ := SeedNeeds.keeps_exact (live := [user]) (d := slot.demand) (starts_at.bytes 1 ask rfl) rfl (fun _ => rfl) (fun h => by rcases h with h | h <;> cases h)
    cases why.mpr unmet
    exact .keep run .nil
  have drain : Drain archives [] [user] [slot] (fun _ => none) ([user] ++ [giver]) := by
    obtain ⟨i, run, e⟩ := still_wanted
    have single {k} (h : Several archives k) : False := by
      obtain ⟨e, he, many⟩ := h
      rw [(plain_entry he).1] at many; cases many
    refine .load (mid := fun _ => none) (next := fun _ => none) (more := []) (o := giver) starts_at run (by rw [e]; rfl) (.inr (ahead (i := 2) rfl rfl)) (fun h => (single h).elim) (fun _ _ => rfl)
      (fun _ => .inl rfl) (fun _ h => (single h).elim) after ?_ (by simpa using .done)
    rw [hard_giver]; exact .nil
  refine SeedRun.link_exact (command [giver] fun y h => ?_) seated (fun _ _ h => (plain_entry h).2) (built _ _) rfl starts_at (qs := [slot]) (ks := [slot]) (fun q h => ?_) (fun p mp d md _ _ => ?_)
    kept (fun _ => rfl) drain links o
  · cases List.mem_singleton.mp h; exact (seated.members _).mpr ⟨2, rfl⟩
  · cases List.mem_singleton.mp h; exact ⟨stands, seed.user, seed.ask, seed.hard⟩
  · cases List.mem_singleton.mp mp
    rw [show demands .gnu [ScanWitness.user] = [slot.demand] by decide +kernel] at md
    exact ⟨slot, by simp, rfl, (List.mem_singleton.mp md).symm⟩
end ScanWitness

namespace PairWitness
open ProviderPick
open ScanWitness (mem)

/-- Input 1 asks for name 2, which one member has. -/
theorem queued_two : ∃ res, bald_resolve_extract_queue.QueueEntry.from_member (table 0#u8 0#u8) two 1#usize (flags false false false) false = ok res ∧ ∃ q, res = some q ∧ MemberReference.Plain q two (mem 4#u32) false := by
  obtain ⟨res, run, h | ⟨-, q, h⟩⟩ := MemberReference.queued_only (t := table 0#u8 0#u8) (e := two) (r := 1#usize) (meta_ := ⟨mem 4#u32, some (mem 4#u32)⟩) (flags false false false) false
    (by simp [ProviderPick.stored, table, ScanWitness.vec, label, ScanWitness.nameRef, two]) (by decide) (by decide) (by decide) rfl
  · simp [flags, number, mem] at h
  · exact ⟨res, run, q, h⟩

/-- A reference of the named file to name 1, which two archives have, is queued for one of their members. -/
theorem queued_one : ∃ m q, bald_resolve_extract_queue.QueueEntry.from_member (table 0#u8 0#u8) one 0#usize (flags false false false) false = ok (some q) ∧
    MemberReference.Plain q one m false ∧ (m = mem 2#u32 ∨ m = mem 3#u32) := by
  obtain ⟨m, ⟨p, hp, e⟩, -, res, run, what⟩ := MemberReference.queued_first (t := table 0#u8 0#u8) (ready 0#u8 0#u8) rfl (e := one) (meta_ := ⟨mem 2#u32, some (mem 2#u32)⟩)
    (by simp [ProviderPick.stored, table, ScanWitness.vec, label, ScanWitness.nameRef, one]) (by decide) (by decide) 0#usize (by decide) (ps := providers)
    (by simp [ProviderPick.row, table, label, ScanWitness.nameRef, one]) (by simp [providers]) (by
      intro p hp
      simp only [providers, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide) (flags false false false) (by simp [flags]) false rfl
  have two : m = mem 2#u32 ∨ m = mem 3#u32 := by
    simp only [providers, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl e.symm
    · exact .inr e.symm
  rcases what with ⟨loaded, -⟩ | ⟨-, q, rfl, plain⟩
  · rcases two with rfl | rfl <;> simp [flags, number, mem] at loaded
  · exact ⟨m, q, run, plain, two⟩

/-- Both have a strong definition, so one of the two is found for a tentative one. -/
theorem strong_one : ∃ m, (table 0#u8 0#u8).pick_strong one 0#usize = ok (some m) := by
  obtain ⟨res, run, h⟩ := ProviderPick.pick_upgrade (t := table 0#u8 0#u8) (ready 0#u8 0#u8) (e := one) (by decide) 0#usize (by decide) (ps := providers)
    (by simp [ProviderPick.row, table, label, ScanWitness.nameRef, one]) (by
      intro p hp m
      simp only [providers, Slice.from_val, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rintro ⟨⟩ <;> decide)
  cases res with
  | some m => exact ⟨m, run⟩
  | none => cases h ⟨mem 2#u32, some (mem 2#u32)⟩ (by simp [providers])

/-- Only the library, which is the last input, notes name 2. So it is the first named file with it. -/
theorem first_two : ScanLate.First archives [] named place 2 (some 4#usize) :=
  ScanLate.first_files seated (fun o m _ => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨0, rfl⟩
    · cases List.mem_singleton.mp m; exact ⟨4, rfl⟩) (files := [false, false, false, false, true]) (notes := id) (fun i f at_ => by
    match i with
    | 0 => cases at_; exact ⟨nofun, fun ⟨g, h, _, _, x, hx, _⟩ => by cases h; cases hx⟩
    | 1 => cases at_; exact ⟨nofun, fun ⟨g, h, m, _⟩ => by cases h; exact absurd m (by decide)⟩
    | 2 => cases at_; exact ⟨nofun, fun ⟨g, h, m, _⟩ => by cases h; exact absurd m (by decide)⟩
    | 3 => cases at_; exact ⟨nofun, fun ⟨g, h, m, _⟩ => by cases h; exact absurd m (by decide)⟩
    | 4 => cases at_; exact ⟨fun _ => ⟨lib, rfl, by simp, by simp, ScanWitness.define 2, by simp [lib, ScanWitness.object], rfl⟩, fun _ => rfl⟩
    | _ + 5 => simp at at_) (fun i o h => by rcases files h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) rfl

/-- GNU ld comes from input 1 to input 3, which has name 2, before it reads the library. So `hides` has to say no. -/
theorem library_later : ¬ScanReach.ReadFirst (ProviderPick.scan order) 4 3 1 := fun h =>
  unhidden (o := near) ((lazy_iff _).mpr (.inl rfl)) (d := ⟨near, ⟨2, false⟩, false⟩) (by rw [hards.1]; exact List.mem_singleton.mpr rfl)
    ((ScanLate.hid_exact seated (built 0#u8 0#u8).within rfl first_two (j := 1) (m := 3) rfl (by rw [picks_last]; rfl) (fun g mg out u =>
      (command [] (by simp)).differ mg out ((lazy_iff _).mpr (.inl rfl)) u)).mpr ⟨4#usize, rfl, h⟩)

/-- A member that the scan has loaded has its flag at the end. -/
theorem near_loaded : ∃ s' : Kept, ∃ i, archives.member i = some near ∧ s'.flags.val[i]? = some true := by
  obtain ⟨-, -, s', -, -, -, -, -, at_⟩ := pair_loads
  exact ⟨s', ScanReplay.rounds_used (members := members) (names := ScanWitness.names) (lists := none) (m := ()) (rename := ()) (definitions := nothing) (raise := raise)
    (.nil (t := table 3#u8 3#u8) (s := s')) seated at_ near (by simp) ((lazy_iff _).mpr (.inl rfl))⟩
end PairWitness
