def core.option.Option.Insts.AnyhowContextTNever.context_mut {T : Type} {C : Type} (inst : core.fmt.Display C) (o : Option T) (c : C) :
    Result ((core.result.Result T anyhow.Error) × ((core.result.Result T anyhow.Error) → Option T)) := do
  let r ← core.option.Option.Insts.AnyhowContextTNever.context inst o c
  ok (r,fun r => match r with | .Ok x => some x | .Err _ => o)

def got.address_slots
  (output : bald_parallel_write.image.ImageMut)
  («section» : core.ops.range.Range Std.Usize) (first : Std.U64)
  (count : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) anyhow.Error) ×
    (core.result.Result (Slice Std.U8) anyhow.Error →
    bald_parallel_write.image.ImageMut))
  := do
  let r ← core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from first
  let r1 ←
    core.result.Result.map_err
      got.address_slots.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError
      r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← lift (Usize.checked_add «section».start val)
    let r2 ←
      core.option.Option.Insts.AnyhowContextTNever.context
        (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o (toStr
        "GOT entry range overflows usize")
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o1 ← lift (Usize.checked_mul count 8#usize)
      let o2 ←
        core.option.Option.and_then
          got.address_slots.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize
          o1 val1
      let r3 ←
        core.option.Option.Insts.AnyhowContextTNever.context
          (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o2 (toStr
          "GOT entry range overflows usize")
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if val2 > «section».end
        then
          let a ←
            core.fmt.Arguments.from_str (toStr
              "GOT entry range exceeds its output section")
          let error ← anyhow.__private.format_err a
          let back :=
            fun (r4 : core.result.Result (Slice Std.U8) anyhow.Error) =>
              ({ bytes := { output.bytes with borrow := () } } :
              bald_parallel_write.image.ImageMut)
          ok (core.result.Result.Err error, back)
        else
          let (o3, get_mut_back) ←
            bald_parallel_write.image.ImageMut.get_mut
              { bytes := { output.bytes with borrow := () } }
              { start := val1, «end» := val2 }
          let (r4, context_back) ←
            core.option.Option.Insts.AnyhowContextTNever.context_mut
              (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o3 (toStr
              "GOT entry range exceeds the image")
          let back := fun r5 => let o4 := context_back r5
                                get_mut_back o4
          ok (r4, back)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Slice Std.U8) (core.convert.FromSame anyhow.Error) residual
        let back :=
          fun (r5 : core.result.Result (Slice Std.U8) anyhow.Error) =>
            ({ bytes := { output.bytes with borrow := () } } :
            bald_parallel_write.image.ImageMut)
        ok (r4, back)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Slice Std.U8) (core.convert.FromSame anyhow.Error) residual
      let back :=
        fun (r4 : core.result.Result (Slice Std.U8) anyhow.Error) =>
          ({ bytes := { output.bytes with borrow := () } } :
          bald_parallel_write.image.ImageMut)
      ok (r3, back)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Slice Std.U8) (core.convert.FromSame anyhow.Error) residual
    let back :=
      fun (r3 : core.result.Result (Slice Std.U8) anyhow.Error) =>
        ({ bytes := { output.bytes with borrow := () } } :
        bald_parallel_write.image.ImageMut)
    ok (r2, back)

