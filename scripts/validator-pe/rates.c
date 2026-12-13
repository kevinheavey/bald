// The middle function can fold into either neighbor or stand alone.
int low(int x) { return x + 1; }
int middle(int x) { return x + BIAS; }
int high(int x) { return x + 2; }

// This cycle has two associative unwind records per function. A single
// call from a constructor decides whether the whole cycle is live.
__declspec(noinline) int odd(int);
__declspec(noinline) int even(int x) {
    return x > 0 ? 1 + odd(x - 1) : BASE;
}
__declspec(noinline) int odd(int x) {
    return x > 0 ? 2 + even(x - 1) : BASE;
}
