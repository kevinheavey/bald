#include <pthread.h>

extern "C" int rust_bridge(int);
extern "C" int rust_leaf(int);
extern "C" int catch_rust(int);
extern "C" int rust_drops();

static thread_local volatile int drops = 7;
struct Guard {
    ~Guard() { drops = drops + 1; }
};

extern "C" int cpp_leaf(int fail) {
    Guard inner;
    if (fail) throw 37;
    return 18;
}

extern "C" int cpp_bridge(int fail) {
    Guard middle;
    return rust_leaf(fail) + 1;
}

static int catch_cpp(int fail) {
    try {
        return rust_bridge(fail);
    } catch (int value) {
        return value;
    }
}

static void *exercise(void *token) {
    if (drops != 7 || rust_drops() != 13) return nullptr;
    if (catch_cpp(0) != 19 || drops != 8 || rust_drops() != 14) return nullptr;
    if (catch_cpp(1) != 37 || drops != 9 || rust_drops() != 15) return nullptr;
    if (catch_rust(0) != 21 || drops != 10 || rust_drops() != 16) return nullptr;
    if (catch_rust(1) != 42 || drops != 11 || rust_drops() != 17) return nullptr;
    return token;
}

int main() {
    pthread_t thread;
    if (pthread_create(&thread, nullptr, exercise, &thread)) return 1;
    if (exercise(&thread) != &thread) return 2;
    void *ret;
    if (pthread_join(thread, &ret) || ret != &thread) return 3;
    return drops == 11 && rust_drops() == 17 ? 42 : 4;
}
