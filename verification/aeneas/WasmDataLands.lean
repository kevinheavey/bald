import WasmDataPlaced

/-! Data segments go to memory that is there (`Limited.data`). -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Lands origin?)
namespace WasmDataPlaced
open WasmSegment (Entry Joined chunk)

/-- **Every stored segment ends where the inputs do**, in a module with fixed addresses. Layout knows that end: the heap starts behind it. -/
theorem static_lands {m : WasmLink.Module} {es : List Entry} {os : List Output} (joined : Joined es os) {wide : Bool} {ps : List WasmData.Piece}
    (fits : ∀ p ∈ ps, WasmData.Fits wide p) (section_ : m.data = (ps.map (data wide)).toArray)
    (same : (ps.filterMap fun p => p.1.map fun a => (a.val, p.2.val)) = (os.filter (·.runtime.index.isSome)).map chunk)
    {stop : Nat} (inside : ∀ e ∈ es, e.chunk.stop ≤ stop) :
    ∀ d ∈ m.data, d.placement = .passive ∨ Lands m (fun _ => stop) d.bytes.size d.placement := by
  intro d mem
  rw [section_] at mem
  obtain ⟨p, here, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
  obtain ⟨address, body⟩ := p
  cases address with
  | none => exact .inl rfl
  | some a =>
    have stored : (a.val, body.val) ∈ (os.filter (·.runtime.index.isSome)).map chunk := same ▸ List.mem_filterMap.mpr ⟨_, here, rfl⟩
    obtain ⟨o, from_, is⟩ := List.mem_map.mp stored
    have last := joined.stop stop inside o (List.mem_filter.mp from_).1
    rw [is] at last
    refine .inr ⟨0, _, a.val, rfl, WasmLink.Meaning.origin_constant ?_, ?_⟩
    · unfold WasmData.constant
      cases wide with
      | true => exact WasmLink.Meaning.constant_wide (by scalar_tac)
      | false => exact WasmLink.Meaning.constant_narrow ((fits _ here).2 rfl a rfl)
    · show a.val+(LinkBytes.bytes body.val).size ≤ stop
      rw [LinkBytes.bytes_size]
      exact last

/-- **The segment with all data of a movable module** fits in what the loader reserves, if `dylink.0` asks for `stop` bytes. -/
theorem movable_lands {m : WasmLink.Module} {base : Nat} (low : base < 2^32) {kind} (global : WasmLink.Meaning.importedGlobal? m base = some ⟨kind, 0⟩)
    {before after : List (List Std.U8)} {all : Option (List Std.U8)} (section_ : m.data = (before.map passive ++ all.toList.map (based base) ++ after.map passive).toArray)
    {stop : Nat} (long : ∀ b, all = some b → b.length ≤ stop) :
    ∀ d ∈ m.data, d.placement = .passive ∨ Lands m (fun _ => stop) d.bytes.size d.placement := by
  intro d mem
  rw [section_] at mem
  simp only [List.mem_toArray, List.mem_append, List.mem_map, Option.mem_toList] at mem
  rcases mem with (⟨_, _, rfl⟩ | ⟨b, h, rfl⟩) | ⟨_, _, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨0, _, 0, rfl, WasmLink.Meaning.origin_base low global, ?_⟩
    show 0+(LinkBytes.bytes b).size ≤ stop
    rw [LinkBytes.bytes_size, Nat.zero_add]
    exact long b h
  · exact .inl rfl

#print axioms static_lands
#print axioms movable_lands
end WasmDataPlaced
