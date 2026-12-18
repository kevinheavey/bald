import LinkBindingMir

open LinkBinding.Mir

-- One row for each ordinary transition in link_binding_probe.rs.
def main : IO Unit := do
  for prior in [Rank.undef, Rank.weak, Rank.strong] do
    for bits in [:64] do
      let bit := fun (k : Nat) => bits &&& k != 0
      let u := select prior (bit 1) (bit 2) (bit 4) (bit 8) (bit 16) (bit 32)
      let diag := u.collision.map (fun b => b.toNat + 1) |>.getD 0
      let values := [u.incoming.toNat, u.rank, u.unique, u.displaced.toNat, u.queried.toNat, diag]
      IO.println (String.intercalate " " (values.map toString))
