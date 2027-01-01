//! Check the selected alloc's generic Cow Clone implementation before
//! moving its operations onto the view's owner. Cloning an owned
//! payload via its vector could choose different capacity and reuse.
//!
//! The verifier follows the edges from START_BLOCK. Each arm must
//! account for all its statements, moves, dispatches and drops. A
//! different optimization, including extra inlining, needs review.
