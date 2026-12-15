// Exercise the same signed, wrapping and boolean branches as script expressions.
use bald_script_operators::{BinOp, align_n, alignment, eval};
fn main() {
    let operators = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Mod,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::AndAnd,
        BinOp::OrOr,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Gt,
        BinOp::Le,
        BinOp::Ge,
    ];
    let inputs = [0u64, 1, 3, 63, 64, 4096, i64::MAX as u64, 1u64 << 63, u64::MAX - 3, u64::MAX];
    for lld in [false, true] {
        for x in inputs {
            for y in inputs {
                print!("{} {x} {y} {} {}", u8::from(lld), align_n(x, y), u8::from(alignment(y, lld).is_ok()));
                for op in operators {
                    let got = if lld { eval::<true>(op, x, y) } else { eval::<false>(op, x, y) };
                    match got {
                        Ok(value) => print!(" {value}"),
                        Err(_) => print!(" err"),
                    }
                }
                println!();
            }
        }
    }
}
