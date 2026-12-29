import DriverComdatPrepExtract
import DriverComdatPrepSites

/-! Exercise every fast-path guard. Make each alternative observable,
including an allocated mask whose follower drops one more section. -/
namespace LinkReference.Equivalence.DriverComdatPrep.Controls

private def branches : Branches Header Unit where
  grouped _ := .error ()
  legacy us _ := List.replicate us.length (some [true,false])
  followers _ _ := ([true,true],none,true)
  orphans _ _ changed := changed.map (·,7)

private def ordinary : Header := ⟨0,0xfff7,true⟩
private def legacy : Header := {ordinary with features := 8}

example : dedup id branches [ordinary,ordinary] = .ok ⟨[none,none],[none,none],[]⟩ := rfl

example : dedup id branches [ordinary,{ordinary with groups := 1}] = .error () := rfl

example : dedup id branches [ordinary,legacy] =
    .ok ⟨[some [true,true],some [true,true]],[none,none],[(0,7),(1,7)]⟩ := rfl

example : finish id branches [ordinary,ordinary] [none,some [true,false]] =
    ⟨[none,some [true,true]],[none,none],[(1,7)]⟩ := rfl

example : dedup id branches [{legacy with mayFollow := false}] =
    .ok ⟨[some [true,false]],[none],[]⟩ := rfl

example :
    let ms := [none,some [false,true]]
    kept ms 1 0 = true ∧ kept ms 1 1 = false ∧ kept ms 1 2 = true ∧
    kept ms 0 1 = true ∧ kept ms 2 1 = true := by decide

example : (summary [default,{(default : SystemLink.Contribution) with name := ".gnu.linkonce.t.key"}] 0).testBit 3 = true := by
  rw [legacyBit]
  decide +kernel

example : (summary [{(default : SystemLink.Contribution) with name := ".gnu.linkonce"}] 0).testBit 3 = false := by
  rw [legacyBit]
  decide +kernel

example : ¬ Plain legacy := by simp [Plain,legacy,Nat.testBit]

end LinkReference.Equivalence.DriverComdatPrep.Controls
