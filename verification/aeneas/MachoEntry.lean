import MachoRelocWorld
import MachoLinkBaldCells

/-! **Where a program starts.** `entry_addr` finds the program's own definition of its entry point, or the stub for that of another image. -/
open Aeneas Aeneas.Std Result bald_macho_reloc
open MachoLink.Meaning (Link Image Seen)
open MachoLink.Bald (Sense)
namespace MachoEntry
open MachoTargets hiding entry_is
open MachoRelocWorld MachoRelocLookups

/-- `T` and `stubs` have the entry point `e` of the claim's link, whose number is `id`: its definition is where the image has it, or else its stub leads there. -/
structure Knows (T : bald_macho_reloc_target.RelocTargetContext) (stubs : bald_macho_name_map.NameMap Std.U64) (l : Link) (s : Seen) (im : Image) (e : String)
    (id : bald_macho_names.NameId) : Prop where
  globals : Filed T.globals
  stubs : Filed stubs
  own : ∀ d, lookup T id = some d → ∃ a, Put T d a ∧ l.address im s.view.base (l.job.resolved.named e) = some a
  other : lookup T id = none → ∀ t, entry stubs id = some t → l.Leads s im (l.job.resolved.named e) 3 t.val

/-- **The entry point.** Without a result, Bald refuses the link. That is so only if the name has neither a definition nor a stub. -/
theorem entry_right {T : bald_macho_reloc_target.RelocTargetContext} {stubs : bald_macho_name_map.NameMap Std.U64} {l : Link} {s : Seen} {im : Image} {e : String}
    {id : bald_macho_names.NameId} (knows : Knows T stubs l s im e id) :
    ∃ t, bald_macho_reloc_target.entry_addr T.out_secs T.placements T.objects T.globals stubs id = ok t ∧
      (∀ a, t = some a → l.Enters s im (l.job.resolved.named e) a.val) ∧ (t = none → lookup T id = none ∧ entry stubs id = none) := by
  unfold bald_macho_reloc_target.entry_addr
  rw [lookup_is knows.globals,bind_ok]
  cases has : lookup T id with
  | none =>
    rw [MachoTargets.entry_is knows.stubs]
    refine ⟨entry stubs id,?_,fun a h => .inr (knows.other has a h),fun h => ⟨rfl,h⟩⟩
    cases entry stubs id <;> rfl
  | some d =>
    obtain ⟨a,put,there⟩ := knows.own d has
    obtain ⟨u,run,is⟩ := finals put
    refine ⟨some u,by simp [run],?_,nofun⟩
    rintro _ ⟨⟩
    exact .inl (is ▸ there)
#print axioms entry_right

/-- For another image's symbol, it doesn't matter by which name it is asked for. -/
theorem leads_outside {l : Link} {s : Seen} {im : Image} {r : MachoLink.Referent} {p : MachoLink.Provider} (home : l.job.resolved.home r = .outside p) {via : Option String} :
    ∀ {n t : Nat}, l.Leads s im r n t via → l.Leads s im r n t
  | 0, _, h => h.elim
  | n+1, t, h => by
    have cell {c : Nat} (h : l.Late s im r c via) : l.Late s im r c := by
      unfold Link.Late Link.Cell Link.asks at h ⊢
      rw [home] at h ⊢
      cases r with
      | global _ => exact h
      | own f k =>
        have no : l.address im s.view.base (.own f k) = none := by
          unfold Link.address Link.resolve; rw [home]; rfl
        simp only [no] at h ⊢; exact h
    unfold Link.Leads at h ⊢
    rcases h with ⟨h,_⟩ | ⟨a,ha,c,hc,plain,h⟩ | ⟨a,ha,u,hu,arch,h⟩ | ⟨u,hu,h⟩
    · unfold Link.address Link.resolve at h; rw [home] at h; cases h
    · exact .inr (.inl ⟨a,ha,c,hc,plain,cell h⟩)
    · exact .inr (.inr (.inl ⟨a,ha,u,hu,arch,leads_outside home h⟩))
    · exact .inr (.inr (.inr ⟨u,hu,leads_outside home h⟩))

variable {C : RelocContext} {w : World} {id : bald_macho_names.NameId}

/-- The tables of the link have what `entry_right` asks for, if liveness has kept the entry point. An absolute symbol is no place to start. -/
theorem knows_of (tables : Tables C w) (cells : Cells C w) (written : w.given.Written w.sel w.l w.seen w.im) {h : Sense} (sense : w.sel.names (w.text id) = some h)
    (is : h.Is w.sel w.l (w.l.job.resolved.home (w.l.job.resolved.named (w.text id)))) (code : ∀ v, h ≠ .number v) (plain : ∀ n, h ≠ .selector n)
    (kept : (w.l.address w.im w.seen.view.base (w.l.job.resolved.named (w.text id))).isSome = true ∨ ∃ origin, h = .import_ origin) :
    Knows (targets C) C.imports.stub w.l w.seen w.im (w.text id) id where
  globals := tables.tidy.globals
  stubs := tables.tidy.stub
  own d has := by
    have table := tables.globals id
    rw [has] at table
    obtain ⟨h',same,stands⟩ := table
    cases sense.symm.trans same
    rcases kept with kept | ⟨origin,rfl⟩
    swap
    · cases d <;> exact stands.elim
    obtain ⟨a,there⟩ := Option.isSome_iff_exists.mp kept
    rw [there]
    unfold Link.address at there
    cases known : w.l.resolve w.im w.seen.view.base {} (w.l.job.resolved.named (w.text id)) with
    | none => rw [known] at there; cases there
    | some r =>
      rw [known] at there
      obtain ⟨-,-,-,-,home⟩ := MachoLink.Bald.resolve_is known
      have lands {n : Nat} (put : Put (targets C) d n) (at_ : r.home = .image (n : Nat)) : ∃ b, Put (targets C) d b ∧ some a = some b := by
        simp only [Option.map_some,at_] at there
        exact ⟨n,put,by rw [← there]; simp⟩
      cases h with
      | place object address =>
        obtain ⟨g,k,obj',is⟩ := is
        cases d with
        | «Section» o' q v =>
          obtain ⟨rfl,rfl⟩ := stands
          rw [is] at home
          obtain ⟨j,offset,b,of_,at_,is,-⟩ := home
          exact lands (tables.places _ _ _ _ _ _ _ _ obj' (tables.symbols _ _ _ _ has) of_ at_) is
        | _ => exact stands.elim
      | common called =>
        cases d with
        | Common u =>
          obtain ⟨j,listed,at_⟩ := stands
          rw [show _ = _ from is] at home
          obtain ⟨j',offset,b,of_,there',is,-⟩ := home
          simp only [MachoLink.Pieces.of,listed,Option.map_some,Option.some.injEq,Prod.mk.injEq] at of_
          obtain ⟨rfl,rfl⟩ := of_
          exact lands (show _ = _ from (at_ b there').symm) is
        | _ => exact stands.elim
      | header =>
        cases d with
        | Common u =>
          rw [show _ = _ from is] at home
          exact lands (show _ = _ from (show u.val = _ from stands).symm) home.1
        | _ => exact stands.elim
      | number n => exact absurd rfl (code n)
      | selector n => exact absurd rfl (plain n)
      | import_ origin => cases d <;> exact stands.elim
  other has t at_ := by
    have table := tables.globals id
    rw [has] at table
    rcases table h sense with ⟨origin,rfl⟩ | ⟨n,rfl⟩
    swap
    · exact absurd rfl (plain n)
    obtain ⟨p,home,-⟩ := is
    refine leads_outside home (written.stubs _ _ ?_)
    rw [cells.stub,if_pos ⟨origin,sense⟩,at_]; rfl

end MachoEntry
