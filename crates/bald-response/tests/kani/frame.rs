// Exact frame transition for the sources in read_fixture. The expansion
// loop uses this contract only at the two entry states checked below.
// The frame harness independently runs expand_response for each of them.
fn frame(args: &mut Arguments, argument: Span, depth: usize) -> Result<Option<(Vec<Span>, usize)>> {
    assert!(!args.gnu_response && !args.native_argv && !args.pe_frontend && args.isolated.is_none());
    same_bytes(args.program().unwrap().as_encoded_bytes(), b"ld.lld");
    same_spans(&args.expanded, &[Span::buffer(0, 0, 1)]);
    let case = usize::from(args.buffers[0].as_bytes()[2] - b'0');
    same_bytes(args.buffers[0].as_bytes(), ["a@0z", "a@1z", "a@2z", "a@3z", "a@4z"][case].as_bytes());
    const OUTER: [&str; 4] = ["@n r\0", "@e r\0", "\\@m r\0", "\\@n r\0"];
    let escaped = matches!(case, 2 | 3);
    let marker = if escaped { Span::decoded(0, 2) } else { Span::buffer(1, 0, 2) };
    if depth == 0 {
        assert!(args.quoting == Quoting::Undecided && args.buffers.len() == 1 && args.decoded.is_empty());
        same_span(argument, Span::buffer(0, 1, 3));
        if case == 4 {
            args.expanded.push(argument);
            return Ok(None);
        }
        args.quoting = Quoting::Posix;
        args.buffers.push(OUTER[case].into());
        if escaped {
            args.decoded.extend_from_slice(if case == 2 { b"@m" } else { b"@n" });
        }
        let tail = 3 + usize::from(escaped);
        return Ok(Some((vec![marker, Span::buffer(1, tail, tail + 1)], 1)));
    }
    assert!(depth == 1 && args.quoting == Quoting::Posix && args.buffers.len() == 2);
    same_bytes(args.buffers[1].as_bytes(), OUTER[case].as_bytes());
    let decoded: &[u8] = match case {
        2 => b"@m",
        3 => b"@n",
        _ => b"",
    };
    assert!(args.decoded == decoded);
    same_span(argument, marker);
    if case == 2 {
        args.expanded.push(argument);
        return Ok(None);
    }
    if case == 1 {
        args.buffers.push("\0".into());
        return Ok(Some((Vec::new(), 2)));
    }
    args.buffers.push("x y\0".into());
    Ok(Some((vec![Span::buffer(2, 0, 1), Span::buffer(2, 2, 3)], 2)))
}
