import MachoAliases

/-! Aliases that come before what they stand for. -/
open Aeneas Aeneas.Std Result bald_macho_aliases
namespace MachoAliasCases

def few {α} (l : List α) (h : l.length ≤ 64 := by decide) : Slice α := .from l (by have : 64 ≤ Std.Usize.max := by scalar_tac
                                                                                   omega)

def meanings : settle.Meanings (List (Nat × Nat)) Std.Usize where
  follow w a r := match w.lookup r.val with
    | some m => ok (true,(a.val,m) :: w)
    | none => ok (false,w)

/-- Each waiting alias, after the name that it waits for. -/
def waiting : settle.Waiting (List (Nat × Std.Usize)) Std.Usize where
  wait w r i := ok (w ++ [(r.val,i)])
  resume w n q := do
    let q ← (w.filter (·.1 == n.val)).foldlM (fun q x => q.push x.2) q
    ok (w.filter (·.1 != n.val),q)

/-- Name 0 means 7. What names 1 and 2 mean in the end, and which aliases wait for what. -/
def settled (aliases : List (Std.Usize × Std.Usize)) (h : aliases.length ≤ 64 := by decide) : Option (List (Option Nat) × List (Nat × Nat)) :=
  match (settle.settle core.marker.CopyUsize meanings waiting (few aliases h) ⟨few [0#usize,1#usize]⟩ [(0,7)] []).match with
  | .ok (m,w) => some ([m.lookup 1,m.lookup 2],w.map fun x => (x.1,x.2.val))
  | _ => none

/-- 2 stands for 1, and then 1 for 0. -/
def AliasAhead := settled [(1#usize,2#usize),(0#usize,1#usize)]
/-- Each stands for the other. -/
def AliasLoop := settled [(1#usize,2#usize),(2#usize,1#usize)]
end MachoAliasCases
