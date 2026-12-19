use super::{State, send_tokens};
use std::io::ErrorKind;

// Any three previously read bytes, an idle suffix sized by the gate, and
// at most one outstanding blocking read. The helper must finish before
// shutdown drains the remaining bytes. Check positions even for duplicates.
#[kani::proof]
#[kani::unwind(6)]
fn cancellation_returns_the_exact_bytes() {
    let bytes: [u8; 4] = kani::any();
    let (held, idle): (usize, usize) = kani::any();
    kani::assume(held <= 3 && idle <= held);
    let late: bool = kani::any();
    let mut state = State { tokens: Vec::with_capacity(4), ..State::default() };
    for &byte in &bytes[..held] {
        state.record(byte);
    }
    let batch = state.detach(idle);
    state.stopped = true;
    if late {
        state.record(bytes[held]);
    }
    let final_batch = state.drain();
    let remaining = held - idle;
    assert!(batch.len() == idle);
    assert!(final_batch.len() == remaining + usize::from(late));
    assert!(state.tokens.is_empty() && state.drain().is_empty());
    assert!(state.peak == held.max(final_batch.len()));

    let mut sent = 0;
    for part in [&batch, &final_batch] {
        send_tokens(
            part,
            |token| {
                let index = if sent < idle {
                    remaining + sent
                } else if sent < held {
                    sent - idle
                } else {
                    held
                };
                assert!(token == bytes[index]);
                sent += 1;
                Ok(())
            },
            || unreachable!(),
        );
    }
    assert!(sent == held + usize::from(late));
    kani::cover!(sent == 0, "empty cancellation");
    kani::cover!(held == 3 && idle == 0 && late, "late fourth byte");
    kani::cover!(held == 3 && idle == 3 && !late, "all returned while idle");
    kani::cover!(held == 3 && idle == 2 && late && bytes[0] == bytes[3], "equal bytes in separate reads");
}

// Each retryable failure leaves the byte with the sender. After the
// symbolic prefix all writes succeed, so that the retry loop terminates.
#[kani::proof]
#[kani::unwind(7)]
fn transient_errors_retry_only_the_unsent_byte() {
    let bytes: [u8; 3] = kani::any();
    let attempts: [u8; 4] = kani::any();
    let mut calls = 0;
    let mut waits = 0;
    let mut sent = 0;
    let mut interrupted = false;
    let mut blocked = false;
    send_tokens(
        &bytes,
        |token| {
            assert!(token == bytes[sent]);
            let outcome = attempts.get(calls).copied().unwrap_or(0);
            calls += 1;
            match outcome {
                1 => {
                    interrupted = true;
                    Err(ErrorKind::Interrupted)
                }
                2 => {
                    blocked = true;
                    Err(ErrorKind::WouldBlock)
                }
                _ => {
                    sent += 1;
                    Ok(())
                }
            }
        },
        || waits += 1,
    );
    assert!(sent == bytes.len());
    assert!(calls == sent + waits);
    kani::cover!(waits == 0, "all successful");
    kani::cover!(waits == 4 && interrupted && blocked, "both failures on one byte");
    kani::cover!(attempts == [0, 0, 1, 2], "both failures on last byte");
}
