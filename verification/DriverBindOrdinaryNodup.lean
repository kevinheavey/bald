import SystemLinkOfferProofs

/-! With one spelling per definition, the offers are a subsequence of
the symbol table in row order. A single row cannot collide with itself. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open CoreLink SystemLink

theorem orderedSymbols (a : ObjectFile) (s : Std.HashSet Nat)
    (plain : ∀ y ∈ a.symbols, definedNames y.name = [y.name]) :
    ((a.summary s).offers.toList.map Offer.symbol).Sublist
      (List.range' 1 (a.symbols.size - 1)) := by
  unfold ObjectFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    (r.1.toList.map Offer.symbol).Sublist is)
  · exact .refl _
  intro before i after r split h
  have skip := h.trans (List.sublist_append_left before [i])
  by_cases localRow : a.symbols[i]!.binding = 0
  · exact ⟨r,by simp [localRow],skip⟩
  by_cases undef : a.symbols[i]!.location = .undefined
  · exact ⟨(r.1,r.2.push ⟨referenceName a.symbols[i]!.name,i,
      a.symbols[i]!.binding != 2,a.symbols[i]!.binding != 2⟩),
      by simp [localRow,undef],skip⟩
  by_cases lost : a.loses s a.symbols[i]! = false
  · have mem : i ∈ List.range' 1 (a.symbols.size - 1) := by rw [split]; simp
    simp only [List.mem_range'_1] at mem
    have lt : i < a.symbols.size := by omega
    have names := plain a.symbols[i]! (by rw [getElem!_pos a.symbols i lt]; exact Array.getElem_mem _)
    refine ⟨(r.1.push ⟨a.symbols[i]!.name,i,a.symbols[i]!.claim⟩,r.2),
      by simp [localRow,undef,lost,names,InputSymbol.claim],?_⟩
    simpa only [Array.toList_push,List.map_append,List.map_cons,List.map_nil] using
      h.append (List.Sublist.refl [i])
  · exact ⟨r,by simp [localRow,undef,lost],skip⟩

theorem nodup (a : ObjectFile) (s : Std.HashSet Nat)
    (plain : ∀ y ∈ a.symbols, definedNames y.name = [y.name]) :
    (a.summary s).offers.toList.Nodup :=
  List.Pairwise.of_map (S := (· ≠ ·)) Offer.symbol (fun _ _ ne eq => ne (congrArg Offer.symbol eq))
    (List.Nodup.sublist (orderedSymbols a s plain) List.nodup_range')

#print axioms nodup
end LinkReference.Equivalence.DriverBindOrdinary
