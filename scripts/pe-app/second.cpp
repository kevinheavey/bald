extern "C" int state;
#ifdef OVERRIDE
extern "C" int config() { return 3; }
#else
extern "C" int config();
#endif

#ifdef RATES
extern "C" {
int low(int);
int middle(int);
int high(int);
int even(int);
}
#endif

struct Next {
    Next() {
        state = 4 * state + config();
#ifdef RATES
        state += 4 * (middle(5) - low(5)) + high(5) - 7;
#ifdef LIVE
        state += even(2) - 3;
#endif
#endif
    }
};
static Next second;
