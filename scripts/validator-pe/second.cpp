extern "C" int state;
#ifdef OVERRIDE
extern "C" int config() { return 3; }
#else
extern "C" int config();
#endif

struct Next {
    Next() { state = 4 * state + config(); }
};
static Next second;
