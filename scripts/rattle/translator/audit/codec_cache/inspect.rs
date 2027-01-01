        if mode == 2 {
            let n = number(&mut src);
            let pos = number(&mut src);
            let room = number(&mut src);
            inspect(&mut out, minimum, record, n, pos, room);
            continue;
        }
