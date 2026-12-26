import IfuncShares
import OriginWitness
/-! Two objects for which `link_gathers` and `link_shares` say something: the first calls an IFUNC by its global name `g`, and the code of the second computes
the address of the name `f` that only this object knows. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
namespace IfuncSlots
open MapLooks IfuncOrigins IfuncOrigins.Example
open bald_got_key (GotTarget)
namespace Example

/-- A scan without notes. -/
def silent : bald_reloc_scan.ScanResult := ⟨none,.new _,none,false,false,false,.new _,none,.new _,.new _,false,false,0#u8,false,false,.new _,none⟩

def caller : bald_reloc_scan.ScanResult := {silent with ifunc_targets := .from [g] (by simp; scalar_tac)}
def taker : bald_reloc_scan.ScanResult := {silent with ifunc_targets := .from [f] (by simp; scalar_tac), canonical_ifuncs := some (.from [f] (by simp; scalar_tac))}
def both : Slice bald_reloc_scan.ScanResult := .from [caller,taker] (by simp; scalar_tac)

/-- A program at a fixed address in GNU mode on x86-64. -/
def fixed : stubs.Uses := ⟨false,false,true,false⟩

/-- The names, and that the chain of `g` leads to the symbol of `f`. -/
def led : origins.Origins (σ := World) := ⟨names,⟨[(0#u32,some ⟨0#u32,0#u32⟩)]⟩⟩

theorem led_right : Right led := by
  intro id s x
  by_cases e : id = 0#u32
  · subst e
    obtain rfl : some ⟨0#u32,0#u32⟩ = s := by simpa [led,look] using x
    exact origin_g
  · simp [led,look,e] at x

end Example
open Example

/-- **The assumptions of `link_gathers` and `link_shares` hold together.** Both names have one stub, and it is the address of both, though the first object
never asks for the address. -/
theorem link_holds (flags : Slice Std.U8) : ∃ longest flags' t own c, stubs.gather both (files,led) fixed flags empty ⟨[]⟩ = ok (some longest,flags',t,own) ∧ stubs.share_marked t both own = ok c ∧
    look t.slots f ≠ none ∧ look t.slots f = look t.slots g ∧ f ∈ c.keys ∧ g ∈ c.keys := by
  have uses_f : taker.ifunc_targets.val = [f] := by simp [taker]
  have uses_g : caller.ifunc_targets.val = [g] := by simp [caller]
  have mf : taker ∈ both.val := by simp [both]
  have mg : caller ∈ both.val := by simp [both]
  have each_ (P : bald_reloc_scan.ScanResult → Prop) (a : P caller) (b : P taker) : ∀ s ∈ both.val, P s := by
    intro s mem
    have : s = caller ∨ s = taker := by simpa [both] using mem
    rcases this with rfl | rfl <;> assumption
  have direct_f : direct taker = [f] := by simp [direct,taker]
  have direct_g : direct caller = [] := rfl
  obtain ⟨longest,flags',t,own,run,h⟩ := link_gathers led led_right files both fixed flags place (by simp [total,both,uses_f,uses_g])
    (each_ _ (by rw [uses_g]; simp only [List.mem_singleton]; rintro k rfl; exact place_g.trans (by simp [place])) (by rw [uses_f]; simp only [List.mem_singleton]; rintro k rfl; exact place_f.trans (by simp [place])))
    (each_ _ (by simp [direct_g]) (by simp [direct_f,f]))
  obtain ⟨places,sh⟩ := h.shares
  have first (k) : k ∈ own.keys ↔ ∃ s ∈ both.val, k ∈ direct s := by
    rw [h.noted.own]
    simp [fixed]
  obtain ⟨c,share,all,same⟩ := link_shares t sh.stubs both own (each_ _ (by simp [direct_g]) (by rw [direct_f]; exact fun k m => ⟨taker,mf,by rwa [uses_f]⟩)) first h.all
    (by have := h.entries; simp only [total,both,Slice.from_val,List.map_cons,List.map_nil,uses_f,uses_g,List.sum_cons,List.sum_nil,List.length_singleton] at this; scalar_tac)
  have one : look t.slots f = look t.slots g :=
    sh.one (.inr ⟨(0#u32,some 1#u32,0#u64),by simp [place],by simp [place]⟩) (h.all taker mf f (by simp [uses_f])) (h.all caller mg g (by simp [uses_g]))
  have mine : f ∈ c.keys := all taker mf f (by simp [direct_f])
  exact ⟨longest,flags',t,own,c,run,share,h.all taker mf f (by simp [uses_f]),one,mine,(same taker mf f (by simp [uses_f]) caller mg g (by simp [uses_g]) one).1 mine⟩
#print axioms link_holds
end IfuncSlots
